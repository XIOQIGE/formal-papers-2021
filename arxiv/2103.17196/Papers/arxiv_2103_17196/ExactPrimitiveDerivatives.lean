module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nail A. Gumerov, Ramani Duraiswami,
   "Analytical computation of boundary integrals for the Helmholtz equation in three
   dimensions", arXiv:2103.17196v1, https://arxiv.org/abs/2103.17196. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2103_17196.PrimitivesAndDerivatives

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Integral-Form Partial Derivatives of the Primitive $H(x, y', z')$

Formalizes the exact integral-form partial derivatives of the Helmholtz line-integral primitive
$H(x, y', z')$ of Eq. `(4)` in Nail A. Gumerov and Ramani Duraiswami,
*Analytical computation of boundary integrals for the Helmholtz equation in three dimensions*,
`arXiv:2103.17196v1` (`BEM_Helmholtz_integrals.tex`, lines 239–296).

Main declarations:
* `exactDxH`, `exactDy'H`, `exactDz'H`, `exactDxy'H`, `exactDy'2H`, `exactDz'y'H`:
  exact integral-form first and second partial derivatives of `exactPrimitiveH` (Eq. `(4)`).
* `hasDerivAt_exactPrimitiveH_x`, `hasDerivAt_exactPrimitiveH_y'`, `hasDerivAt_exactPrimitiveH_z'`,
  `hasDerivAt_exactDxH_y'`, `hasDerivAt_exactDy'H_y'`, `hasDerivAt_exactDz'H_y'`: exact partial
  derivative identities for $k \ne 0$ and $z' \ne 0$.
* `exactDxH_eq_seriesDxH`, `exactDxy'H_eq_seriesDxy'H`, `exactPrimitiveH_zero_z` and companions:
  correspondence with Eq. `(H4.6)` and $z' = 0$ vanishing (Eq. `(H4.9)`).
-/

public section

namespace Papers.arxiv_2103_17196

open Real Filter Topology MeasureTheory

/-! ### Exact integral-form partial derivatives of $H(x, y', z')$ -/

/-- Exact first partial derivative $\frac{\partial H}{\partial x} = -z' T$ of Eq. `(4)`. -/
@[expose] noncomputable def exactDxH (k x y' z' : ℝ) : ℂ :=
  -(z' : ℂ) * auxT k x y' z'

theorem exactDxH_def (k x y' z' : ℝ) :
    exactDxH k x y' z' = -(z' : ℂ) * auxT k x y' z' :=
  rfl

/-- Exact first partial derivative $\frac{\partial H}{\partial y'}$ in integral form (Eq. `(4)`). -/
@[expose] noncomputable def exactDy'H (k x y' z' : ℝ) : ℂ :=
  auxR k x y' z' -
    ((y' : ℂ) / (4 * (Real.pi : ℂ))) *
      ∫ t in (0 : ℝ)..x,
        ((z' : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ))) /
          ((r3D t y' z' : ℂ) * ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2))

theorem exactDy'H_def (k x y' z' : ℝ) :
    exactDy'H k x y' z' =
      auxR k x y' z' -
        ((y' : ℂ) / (4 * (Real.pi : ℂ))) *
          ∫ t in (0 : ℝ)..x,
            ((z' : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ))) /
              ((r3D t y' z' : ℂ) * ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)) :=
  rfl

/-- Exact first partial derivative $\frac{\partial H}{\partial z'}$ in integral form (Eq. `(4)`). -/
@[expose] noncomputable def exactDz'H (k x y' z' : ℝ) : ℂ :=
  (x : ℂ) * auxT k x y' z' -
    (1 / (4 * (Real.pi : ℂ))) *
      ∫ t in (0 : ℝ)..x,
        Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) / (r3D t y' z' : ℂ)

theorem exactDz'H_def (k x y' z' : ℝ) :
    exactDz'H k x y' z' =
      (x : ℂ) * auxT k x y' z' -
        (1 / (4 * (Real.pi : ℂ))) *
          ∫ t in (0 : ℝ)..x,
            Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) / (r3D t y' z' : ℂ) :=
  rfl

/-- Exact mixed second partial derivative $\frac{\partial^2 H}{\partial x \partial y'} = -z' P$. -/
@[expose] noncomputable def exactDxy'H (k x y' z' : ℝ) : ℂ :=
  -(z' : ℂ) * auxP k x y' z'

theorem exactDxy'H_def (k x y' z' : ℝ) :
    exactDxy'H k x y' z' = -(z' : ℂ) * auxP k x y' z' :=
  rfl

/-- Exact second partial derivative $\frac{\partial^2 H}{\partial y'^2}$ in integral form. -/
@[expose] noncomputable def exactDy'2H (k x y' z' : ℝ) : ℂ :=
  -(k : ℂ) ^ 2 * exactPrimitiveH k x y' z' +
    ((z' : ℂ) / (4 * (Real.pi : ℂ))) *
      ∫ t in (0 : ℝ)..x,
        (Complex.I * (k : ℂ) / (r3D t y' z' : ℂ) ^ 2 - 1 / (r3D t y' z' : ℂ) ^ 3) *
          Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ))

theorem exactDy'2H_def (k x y' z' : ℝ) :
    exactDy'2H k x y' z' =
      -(k : ℂ) ^ 2 * exactPrimitiveH k x y' z' +
        ((z' : ℂ) / (4 * (Real.pi : ℂ))) *
          ∫ t in (0 : ℝ)..x,
            (Complex.I * (k : ℂ) / (r3D t y' z' : ℂ) ^ 2 - 1 / (r3D t y' z' : ℂ) ^ 3) *
              Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) :=
  rfl

/-- Exact mixed second partial derivative $\frac{\partial^2 H}{\partial z' \partial y'}$. -/
@[expose] noncomputable def exactDz'y'H (k x y' z' : ℝ) : ℂ :=
  (x : ℂ) * auxP k x y' z' -
    ((y' : ℂ) / (4 * (Real.pi : ℂ))) *
      ∫ t in (0 : ℝ)..x,
        (Complex.I * (k : ℂ) / (r3D t y' z' : ℂ) ^ 2 - 1 / (r3D t y' z' : ℂ) ^ 3) *
          Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ))

theorem exactDz'y'H_def (k x y' z' : ℝ) :
    exactDz'y'H k x y' z' =
      (x : ℂ) * auxP k x y' z' -
        ((y' : ℂ) / (4 * (Real.pi : ℂ))) *
          ∫ t in (0 : ℝ)..x,
            (Complex.I * (k : ℂ) / (r3D t y' z' : ℂ) ^ 2 - 1 / (r3D t y' z' : ℂ) ^ 3) *
              Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) :=
  rfl

/-! ### Series correspondence and $z' = 0$ vanishing -/

/-- The exact $x$-derivative equals `seriesDxH` (Eq. `(H4.6)`). -/
theorem exactDxH_eq_seriesDxH (k x y' z' : ℝ) :
    exactDxH k x y' z' = seriesDxH k x y' z' := rfl

/-- The exact $(x, y')$-derivative equals `seriesDxy'H` (Eq. `(H4.6)`). -/
theorem exactDxy'H_eq_seriesDxy'H (k x y' z' : ℝ) :
    exactDxy'H k x y' z' = seriesDxy'H k x y' z' := rfl

/-- Exact primitive $H(x, y', 0) = 0$ when $z' = 0$ (Eq. `(H4.9)`). -/
@[simp] theorem exactPrimitiveH_zero_z (k x y' : ℝ) : exactPrimitiveH k x y' 0 = 0 := by
  rw [exactPrimitiveH_def]
  simp

/-- Exact $x$-derivative vanishes when $z' = 0$ (Eq. `(H4.9)`). -/
@[simp] theorem exactDxH_zero_z (k x y' : ℝ) : exactDxH k x y' 0 = 0 := by
  rw [exactDxH_def]
  simp

/-- Exact $y'$-derivative vanishes when $z' = 0$ (Eq. `(H4.9)`). -/
@[simp] theorem exactDy'H_zero_z (k x y' : ℝ) : exactDy'H k x y' 0 = 0 := by
  rw [exactDy'H_def]
  simp

/-- Exact $(x, y')$-derivative vanishes when $z' = 0$ (Eq. `(H4.9)`). -/
@[simp] theorem exactDxy'H_zero_z (k x y' : ℝ) : exactDxy'H k x y' 0 = 0 := by
  rw [exactDxy'H_def]
  simp

/-- Exact $y'^2$-derivative vanishes when $z' = 0$ (Eq. `(H4.9)`). -/
@[simp] theorem exactDy'2H_zero_z (k x y' : ℝ) : exactDy'2H k x y' 0 = 0 := by
  rw [exactDy'2H_def]
  simp

private lemma r3D_zero_z (x y' : ℝ) : r3D x y' 0 = rAux x |y'| := by
  rw [r3D_eq_rAux]
  simp [Real.sqrt_sq_eq_abs]

/-- Closed-form formula for $\frac{\partial H}{\partial z'}(x, y', 0)$ when $z' = 0$
(Eq. `(H4.9)`). -/
theorem exactDz'H_zero_z (k x y' : ℝ) :
    exactDz'H k x y' 0 =
      (x : ℂ) * auxT k x y' 0 -
        (1 / (4 * (Real.pi : ℂ))) *
          ∫ t in (0 : ℝ)..x,
            Complex.exp (Complex.I * (k : ℂ) * (rAux t |y'| : ℂ)) / (rAux t |y'| : ℂ) := by
  rw [exactDz'H_def]
  congr 2
  exact intervalIntegral.integral_congr (fun t _ ↦ by rw [r3D_zero_z])

/-- Closed-form formula for $\frac{\partial^2 H}{\partial z' \partial y'}(x, y', 0)$ when $z' = 0$
(Eq. `(H4.9)`). -/
theorem exactDz'y'H_zero_z (k x y' : ℝ) :
    exactDz'y'H k x y' 0 =
      (x : ℂ) * auxP k x y' 0 -
        ((y' : ℂ) / (4 * (Real.pi : ℂ))) *
          ∫ t in (0 : ℝ)..x,
            (Complex.I * (k : ℂ) / (rAux t |y'| : ℂ) ^ 2 - 1 / (rAux t |y'| : ℂ) ^ 3) *
              Complex.exp (Complex.I * (k : ℂ) * (rAux t |y'| : ℂ)) := by
  rw [exactDz'y'H_def]
  congr 2
  exact intervalIntegral.integral_congr (fun t _ ↦ by rw [r3D_zero_z])

/-! ### Continuity and pointwise differentiation helpers -/

private lemma hasDerivAt_r3D_y' (t y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    HasDerivAt (fun y ↦ r3D t y z') (y' / r3D t y' z') y' := by
  have hne : t ^ 2 + y' ^ 2 + z' ^ 2 ≠ 0 := by
    linarith [sq_nonneg t, sq_nonneg y', sq_pos_of_ne_zero hz]
  have h1 : HasDerivAt (fun y ↦ t ^ 2 + y ^ 2 + z' ^ 2) (2 * y') y' := by
    simpa using (((hasDerivAt_id y').pow 2).const_add (t ^ 2)).add_const (z' ^ 2)
  refine (h1.sqrt hne).congr_deriv ?_; rw [r3D_def]; field_simp

private lemma hasDerivAt_r3D_z' (t y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    HasDerivAt (fun z ↦ r3D t y' z) (z' / r3D t y' z') z' := by
  have hne : t ^ 2 + y' ^ 2 + z' ^ 2 ≠ 0 := by
    linarith [sq_nonneg t, sq_nonneg y', sq_pos_of_ne_zero hz]
  have h1 : HasDerivAt (fun z ↦ t ^ 2 + y' ^ 2 + z ^ 2) (2 * z') z' := by
    simpa using ((hasDerivAt_id z').pow 2).const_add (t ^ 2 + y' ^ 2)
  refine (h1.sqrt hne).congr_deriv ?_; rw [r3D_def]; field_simp

private lemma continuous_r3D_y'_prod (z' : ℝ) : Continuous (fun p : ℝ × ℝ ↦ r3D p.2 p.1 z') := by
  simp_rw [r3D_def]; fun_prop

private lemma continuous_r3D_z'_prod (y' : ℝ) : Continuous (fun p : ℝ × ℝ ↦ r3D p.2 y' p.1) := by
  simp_rw [r3D_def]; fun_prop

private lemma c_t_sq_add_z_sq_ne_zero (t : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    (t : ℂ) ^ 2 + (z' : ℂ) ^ 2 ≠ 0 :=
  mod_cast (show t ^ 2 + z' ^ 2 ≠ 0 by linarith [sq_nonneg t, sq_pos_of_ne_zero hz])

private lemma c_r3D_ne_zero (t y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) : (r3D t y' z' : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (r3D_ne_zero_of_z_ne_zero t y' hz)

private lemma c_four_pi_ne_zero : (4 * (Real.pi : ℂ)) ≠ 0 :=
  mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

private lemma hasDerivAt_cexp_r3D_y' (k t y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (r3D t u z' : ℂ)))
      (Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) *
        (Complex.I * (k : ℂ) * ((y' / r3D t y' z' : ℝ) : ℂ))) y' :=
  (((hasDerivAt_r3D_y' t y' hz).ofReal_comp).const_mul (Complex.I * (k : ℂ))).cexp

private lemma hasDerivAt_cexp_y (k y' : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (u : ℂ)))
      (Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ)) * (Complex.I * (k : ℂ))) y' := by
  have hyc : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 y' := by simpa using (hasDerivAt_id y').ofReal_comp
  simpa using (hyc.const_mul (Complex.I * (k : ℂ))).cexp

private lemma continuous_ker3_y'_prod (k : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    Continuous (fun q : ℝ × ℝ ↦
      (Complex.I * (k : ℂ) / (r3D q.2 q.1 z' : ℂ) ^ 2 - 1 / (r3D q.2 q.1 z' : ℂ) ^ 3) *
        Complex.exp (Complex.I * (k : ℂ) * (r3D q.2 q.1 z' : ℂ))) := by
  have hr := Complex.continuous_ofReal.comp (continuous_r3D_y'_prod z')
  exact ((continuous_const.div₀ (hr.fun_pow 2)
      (fun q ↦ pow_ne_zero 2 (c_r3D_ne_zero q.2 q.1 hz))).fun_sub
    (continuous_const.div₀ (hr.fun_pow 3)
      (fun q ↦ pow_ne_zero 3 (c_r3D_ne_zero q.2 q.1 hz)))).fun_mul
    (continuous_const.fun_mul hr).cexp

private lemma hasDerivAt_auxT_y' (k x y' z' : ℝ) (hk : k ≠ 0) (hz : z' ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ auxT k x y z') (auxP k x y' z') y' := by
  have hsub := ((hasDerivAt_cexp_r3D_y' k x y' hz).fun_sub (hasDerivAt_cexp_y k y')).div_const
    ((x : ℂ) ^ 2 + (z' : ℂ) ^ 2)
  refine (hsub.const_mul (1 / (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ)))).congr_deriv ?_
  have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have h4pi := c_four_pi_ne_zero; have hI := Complex.I_ne_zero
  have hxz := c_t_sq_add_z_sq_ne_zero x hz; have hrc := c_r3D_ne_zero x y' hz
  rw [auxP_def]; push_cast; field_simp

private lemma auxR_eq_integral (k x y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    auxR k x y' z' = ((z' : ℂ) / (4 * (Real.pi : ℂ))) *
      ∫ t in (0 : ℝ)..x,
        Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ)) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2) := by
  have hz_c : (z' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  have hfun : (fun t : ℝ ↦
        Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ)) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)) =
      fun t : ℝ ↦ (Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ)) / (z' : ℂ)) *
        (((z' * r3D t y' z' ^ (0 : ℤ) / (t ^ 2 + z' ^ 2) : ℝ) : ℂ)) := by
    ext t; simp only [zpow_zero, mul_one]; push_cast; field_simp
  rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral_r3D_div 0 0 x y' hz, integralK_zero 0 y' hz]
  simp only [zero_div, Real.arctan_zero, mul_zero, sub_zero]; rw [auxR_def]; field_simp

private lemma hasDerivAt_auxR_y' (k x y' z' : ℝ) (hz : z' ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ auxR k x y z') (Complex.I * (k : ℂ) * auxR k x y' z') y' := by
  rw [show (fun y : ℝ ↦ auxR k x y z') = fun y : ℝ ↦
      ((1 / (4 * (Real.pi : ℂ))) * (integralK 0 x y' z' : ℂ)) *
        Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) from
    funext fun y ↦ by rw [auxR_def, integralK_zero x y hz, integralK_zero x y' hz]; ring]
  refine ((hasDerivAt_cexp_y k y').const_mul
    ((1 / (4 * (Real.pi : ℂ))) * (integralK 0 x y' z' : ℂ))).congr_deriv ?_
  rw [auxR_def]; ring

private lemma hasDerivAt_intervalIntegral_of_continuousOn
    (F F' : ℝ → ℝ → ℂ) (x p₀ δ : ℝ) (hδ : 0 < δ)
    (hF_cont : ContinuousOn (fun q : ℝ × ℝ ↦ F q.1 q.2) (Metric.closedBall p₀ δ ×ˢ Set.uIcc 0 x))
    (hF'_cont : ContinuousOn (fun q : ℝ × ℝ ↦ F' q.1 q.2) (Metric.closedBall p₀ δ ×ˢ Set.uIcc 0 x))
    (hdiff : ∀ p ∈ Metric.ball p₀ δ, ∀ t ∈ Set.uIcc 0 x, HasDerivAt (F · t) (F' p t) p) :
    HasDerivAt (fun p : ℝ ↦ ∫ t in (0 : ℝ)..x, F p t) (∫ t in (0 : ℝ)..x, F' p₀ t) p₀ := by
  obtain ⟨B, hB⟩ :=
    ((isCompact_closedBall p₀ δ).prod isCompact_uIcc).exists_bound_of_continuousOn hF'_cont
  have hball_nhds : Metric.ball p₀ δ ∈ 𝓝 p₀ := Metric.ball_mem_nhds p₀ hδ
  have hF_meas : ∀ᶠ p in 𝓝 p₀, AEStronglyMeasurable (F p) (volume.restrict (Set.uIoc 0 x)) := by
    filter_upwards [hball_nhds] with p hp
    exact ((hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht ↦ ⟨Metric.ball_subset_closedBall hp, ht⟩)).mono
      Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hF_int : IntervalIntegrable (F p₀) volume 0 x :=
    (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht ↦ ⟨Metric.mem_closedBall_self hδ.le, ht⟩)).intervalIntegrable
  have hF'_meas : AEStronglyMeasurable (F' p₀) (volume.restrict (Set.uIoc 0 x)) :=
    ((hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht ↦ ⟨Metric.mem_closedBall_self hδ.le, ht⟩)).mono
      Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hball_nhds hF_meas
    hF_int hF'_meas (Filter.Eventually.of_forall (fun t ht p hp ↦
      hB (p, t) ⟨Metric.ball_subset_closedBall hp, Set.uIoc_subset_uIcc ht⟩))
    intervalIntegrable_const
    (Filter.Eventually.of_forall (fun t ht p hp ↦ hdiff p hp t (Set.uIoc_subset_uIcc ht)))).2

private noncomputable def zDivTerm (k y' a t z : ℝ) : ℂ :=
  ((Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z : ℂ)) -
      Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ))) +
      (a : ℂ) * Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z : ℂ)) *
        (((a / r3D t y' z : ℝ) : ℂ))) / ((t : ℂ) ^ 2 + (z : ℂ) ^ 2) -
    (2 * (a : ℂ) ^ 2 * (Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z : ℂ)) -
      Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ)))) / ((t : ℂ) ^ 2 + (z : ℂ) ^ 2) ^ 2

private lemma continuousOn_zDivTerm {α : Type*} [TopologicalSpace α] (k y' : ℝ)
    (a t z : α → ℝ) (s : Set α) (ha : ContinuousOn a s) (ht : ContinuousOn t s)
    (hz : ContinuousOn z s) (hz_ne : ∀ q ∈ s, z q ≠ 0) :
    ContinuousOn (fun q ↦ zDivTerm k y' (a q) (t q) (z q)) s := by
  have hr_r : ContinuousOn (fun q ↦ r3D (t q) y' (z q)) s := by
    simpa only [r3D_def, Pi.pow_apply, Pi.add_apply] using
      (((ht.pow 2).add continuousOn_const).add (hz.pow 2)).sqrt
  have hr : ContinuousOn (fun q ↦ (r3D (t q) y' (z q) : ℂ)) s :=
    Complex.continuous_ofReal.continuousOn.comp hr_r (fun _ _ ↦ Set.mem_univ _)
  have haC : ContinuousOn (fun q ↦ (a q : ℂ)) s :=
    Complex.continuous_ofReal.continuousOn.comp ha (fun _ _ ↦ Set.mem_univ _)
  have hD : ContinuousOn (fun q ↦ (t q : ℂ) ^ 2 + (z q : ℂ) ^ 2) s :=
    ((Complex.continuous_ofReal.continuousOn.comp ht (fun _ _ ↦ Set.mem_univ _)).fun_pow
      2).fun_add
      ((Complex.continuous_ofReal.continuousOn.comp hz (fun _ _ ↦ Set.mem_univ _)).fun_pow 2)
  have hD_ne : ∀ q ∈ s, (t q : ℂ) ^ 2 + (z q : ℂ) ^ 2 ≠ 0 :=
    fun q hq ↦ c_t_sq_add_z_sq_ne_zero (t q) (hz_ne q hq)
  have hr_ne : ∀ q ∈ s, r3D (t q) y' (z q) ≠ 0 :=
    fun q hq ↦ r3D_ne_zero_of_z_ne_zero (t q) y' (hz_ne q hq)
  have hexp :
      ContinuousOn (fun q ↦ Complex.exp (Complex.I * (k : ℂ) * (r3D (t q) y' (z q) : ℂ))) s :=
    (continuousOn_const.fun_mul hr).cexp
  have hdiff : ContinuousOn (fun q ↦ Complex.exp (Complex.I * (k : ℂ) * (r3D (t q) y' (z q) : ℂ)) -
      Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ))) s := hexp.fun_sub continuousOn_const
  have hr_div : ContinuousOn (fun q ↦ ((a q / r3D (t q) y' (z q) : ℝ) : ℂ)) s :=
    Complex.continuous_ofReal.continuousOn.comp (ha.div₀ hr_r hr_ne) (fun _ _ ↦ Set.mem_univ _)
  simp only [zDivTerm]
  exact ((hdiff.fun_add ((((haC.fun_mul continuousOn_const).fun_mul
    (continuousOn_const : ContinuousOn (fun _ ↦ (k : ℂ)) s)).fun_mul hexp).fun_mul hr_div)).div₀
    hD hD_ne).fun_sub (((continuousOn_const.fun_mul (haC.fun_pow 2)).fun_mul hdiff).div₀
    (hD.fun_pow 2) (fun q hq ↦ pow_ne_zero 2 (hD_ne q hq)))

private lemma div_identity_z_t (k t y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    zDivTerm k y' z' t z' + zDivTerm k y' t t z' =
      Complex.I * (k : ℂ) *
        (Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) / (r3D t y' z' : ℂ)) := by
  have hD := c_t_sq_add_z_sq_ne_zero t hz; have hr := c_r3D_ne_zero t y' hz
  simp only [zDivTerm]; push_cast; field_simp; ring

/-! ### Exact partial derivatives of $H(x, y', z')$ (Eq. `(4)`) -/

/-- Exact $x$-derivative of `exactPrimitiveH` for $z' \ne 0$:
$\frac{\partial H}{\partial x} = -z' T(x, y', z')$. -/
theorem hasDerivAt_exactPrimitiveH_x (k x y' z' : ℝ) (hz : z' ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ exactPrimitiveH k t y' z') (exactDxH k x y' z') x := by
  rw [funext (fun t ↦ exactPrimitiveH_def k t y' z')]
  let g : ℝ → ℂ := fun t ↦ (Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) -
      Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ))) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)
  have hcont : Continuous g := by
    have hr := Complex.continuous_ofReal.comp (continuous_r3D_x y' z')
    exact (((continuous_const.fun_mul hr).cexp).fun_sub continuous_const).div₀
      ((Complex.continuous_ofReal.fun_pow 2).fun_add continuous_const)
      (fun t ↦ c_t_sq_add_z_sq_ne_zero t hz)
  refine ((intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).const_mul
    (-(z' : ℂ) / (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ)))).congr_deriv ?_
  rw [exactDxH_def, auxT_def]; dsimp only [g]; ring

/-- Exact $y'$-derivative of `exactPrimitiveH` for $k \ne 0$ and $z' \ne 0$:
$\frac{\partial H}{\partial y'} = R(x, y', z') -
\frac{y'}{4\pi}\int_0^x \frac{z' e^{ikr(t, y', z')}}{r(t^2 + z'^2)}\,dt$. -/
theorem hasDerivAt_exactPrimitiveH_y' (k x y' z' : ℝ) (hk : k ≠ 0) (hz : z' ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ exactPrimitiveH k x y z') (exactDy'H k x y' z') y' := by
  let F : ℝ → ℝ → ℂ := fun y t ↦ (Complex.exp (Complex.I * (k : ℂ) * (r3D t y z' : ℂ)) -
      Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)
  let F' : ℝ → ℝ → ℂ := fun y t ↦ (Complex.I * (k : ℂ) *
      (((y / r3D t y z' : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r3D t y z' : ℂ)) -
        Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)))) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)
  have hr := continuous_r3D_y'_prod z'
  have hrC := Complex.continuous_ofReal.comp hr
  have hyC := Complex.continuous_ofReal.comp (continuous_fst : Continuous (fun q : ℝ × ℝ ↦ q.1))
  have hden : Continuous (fun q : ℝ × ℝ ↦ (q.2 : ℂ) ^ 2 + (z' : ℂ) ^ 2) :=
    ((Complex.continuous_ofReal.comp continuous_snd).fun_pow 2).fun_add continuous_const
  have hF_cont :
      ContinuousOn (fun q : ℝ × ℝ ↦ F q.1 q.2) (Metric.closedBall y' 1 ×ˢ Set.uIcc 0 x) :=
    (((continuous_const.fun_mul hrC).cexp).fun_sub (continuous_const.fun_mul hyC).cexp).div₀ hden
      (fun q ↦ c_t_sq_add_z_sq_ne_zero q.2 hz) |>.continuousOn
  have hF'_cont :
      ContinuousOn (fun q : ℝ × ℝ ↦ F' q.1 q.2) (Metric.closedBall y' 1 ×ˢ Set.uIcc 0 x) :=
    (continuous_const.fun_mul (((Complex.continuous_ofReal.comp (continuous_fst.div₀ hr
      (fun q ↦ r3D_ne_zero_of_z_ne_zero q.2 q.1 hz))).fun_mul
      (continuous_const.fun_mul hrC).cexp).fun_sub
      (continuous_const.fun_mul hyC).cexp)).div₀ hden
      (fun q ↦ c_t_sq_add_z_sq_ne_zero q.2 hz) |>.continuousOn
  have hdiff : ∀ y ∈ Metric.ball y' 1, ∀ t ∈ Set.uIcc 0 x, HasDerivAt (F · t) (F' y t) y :=
    fun y _ t _ ↦ by
      refine (((hasDerivAt_cexp_r3D_y' k t y hz).fun_sub (hasDerivAt_cexp_y k y)).div_const
        ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)).congr_deriv ?_; simp only [F']; ring
  rw [funext (fun y ↦ exactPrimitiveH_def k x y z')]
  refine ((hasDerivAt_intervalIntegral_of_continuousOn F F' x y' 1 one_pos hF_cont hF'_cont
    hdiff).const_mul (-(z' : ℂ) / (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ)))).congr_deriv ?_
  let g₁ : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) /
      ((r3D t y' z' : ℂ) * ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2))
  let g₂ : ℝ → ℂ := fun t ↦
    Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ)) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)
  have hr₁ := Complex.continuous_ofReal.comp (continuous_r3D_x y' z')
  have hd₁ : Continuous (fun t : ℝ ↦ (t : ℂ) ^ 2 + (z' : ℂ) ^ 2) :=
    (Complex.continuous_ofReal.fun_pow 2).fun_add continuous_const
  have hg₁_i : IntervalIntegrable g₁ volume 0 x :=
    (((continuous_const.fun_mul hr₁).cexp).div₀ (hr₁.fun_mul hd₁)
      (fun t ↦ mul_ne_zero (c_r3D_ne_zero t y' hz)
        (c_t_sq_add_z_sq_ne_zero t hz))).intervalIntegrable 0 x
  have hg₂_i : IntervalIntegrable g₂ volume 0 x :=
    (continuous_const.div₀ hd₁ (fun t ↦ c_t_sq_add_z_sq_ne_zero t hz)).intervalIntegrable 0 x
  have hF'_eq :
      (fun t : ℝ ↦ F' y' t) = fun t : ℝ ↦ (Complex.I * (k : ℂ)) * ((y' : ℂ) * g₁ t - g₂ t) := by
    ext t; have hr_ne := c_r3D_ne_zero t y' hz; have htz_ne := c_t_sq_add_z_sq_ne_zero t hz
    simp only [F', g₁, g₂]; push_cast; field_simp
  have hconst_int : (∫ t in (0 : ℝ)..x, F' y' t) =
      Complex.I * (k : ℂ) * ((y' : ℂ) * (∫ t in (0 : ℝ)..x, g₁ t) - ∫ t in (0 : ℝ)..x, g₂ t) := by
    rw [hF'_eq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hg₁_i.const_mul (y' : ℂ)) hg₂_i,
      intervalIntegral.integral_const_mul]
  have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hI := Complex.I_ne_zero; have h4pi := c_four_pi_ne_zero
  rw [exactDy'H_def]; simp_rw [mul_div_assoc]
  rw [intervalIntegral.integral_const_mul, auxR_eq_integral k x y' hz, hconst_int]
  change _ = ((z' : ℂ) / (4 * (Real.pi : ℂ))) * (∫ t in (0 : ℝ)..x, g₂ t) -
    ((y' : ℂ) / (4 * (Real.pi : ℂ))) * ((z' : ℂ) * ∫ t in (0 : ℝ)..x, g₁ t)
  field_simp; ring

/-- Exact $z'$-derivative of `exactPrimitiveH` for $k \ne 0$ and $z' \ne 0$:
$\frac{\partial H}{\partial z'} = x T(x, y', z') -
\frac{1}{4\pi}\int_0^x \frac{e^{ikr(t, y', z')}}{r(t, y', z')}\,dt$. -/
theorem hasDerivAt_exactPrimitiveH_z' (k x y' z' : ℝ) (hk : k ≠ 0) (hz : z' ≠ 0) :
    HasDerivAt (fun z : ℝ ↦ exactPrimitiveH k x y' z) (exactDz'H k x y' z') z' := by
  let δ : ℝ := |z'| / 2; have hδ : 0 < δ := half_pos (abs_pos.mpr hz)
  have hz_ball : ∀ z ∈ Metric.closedBall z' δ, z ≠ 0 := fun z hzmem h0 ↦ by
    have hdist : |z - z'| ≤ |z'| / 2 := by simpa [δ, Real.dist_eq] using hzmem
    rw [h0, zero_sub, abs_neg] at hdist; linarith [abs_pos.mpr hz]
  let F : ℝ → ℝ → ℂ := fun z t ↦ (z : ℂ) * (Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z : ℂ)) -
      Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ))) / ((t : ℂ) ^ 2 + (z : ℂ) ^ 2)
  let F' : ℝ → ℝ → ℂ := fun z t ↦ zDivTerm k y' z t z
  have hrC := Complex.continuous_ofReal.comp (continuous_r3D_z'_prod y')
  have hF_cont :
      ContinuousOn (fun q : ℝ × ℝ ↦ F q.1 q.2) (Metric.closedBall z' δ ×ˢ Set.uIcc 0 x) :=
    (((Complex.continuous_ofReal.comp continuous_fst).continuousOn.fun_mul
      ((continuousOn_const.fun_mul hrC.continuousOn).cexp.fun_sub continuousOn_const)).div₀
      (((Complex.continuous_ofReal.comp continuous_snd).continuousOn.fun_pow 2).fun_add
        ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.fun_pow 2))
      (fun q hq ↦ c_t_sq_add_z_sq_ne_zero q.2 (hz_ball q.1 hq.1)))
  have hF'_cont :
      ContinuousOn (fun q : ℝ × ℝ ↦ F' q.1 q.2) (Metric.closedBall z' δ ×ˢ Set.uIcc 0 x) :=
    continuousOn_zDivTerm k y' Prod.fst Prod.snd Prod.fst _
      continuousOn_fst continuousOn_snd continuousOn_fst (fun q hq ↦ hz_ball q.1 hq.1)
  have hdiff : ∀ z ∈ Metric.ball z' δ, ∀ t ∈ Set.uIcc 0 x, HasDerivAt (F · t) (F' z t) z :=
    fun z hzmem t _ ↦ by
      have hz0 : z ≠ 0 := hz_ball z (Metric.ball_subset_closedBall hzmem)
      have hE :=
        ((hasDerivAt_r3D_z' t y' hz0).ofReal_comp.const_mul (Complex.I * (k : ℂ))).cexp.sub_const
          (Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ)))
      have hid : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 z := by
        simpa using (hasDerivAt_id z).ofReal_comp
      have hden : HasDerivAt (fun u : ℝ ↦ (t : ℂ) ^ 2 + (u : ℂ) ^ 2) (2 * (z : ℂ)) z := by
        simpa using (hid.pow 2).const_add ((t : ℂ) ^ 2)
      refine ((hid.fun_mul hE).div hden (c_t_sq_add_z_sq_ne_zero t hz0)).congr_deriv ?_
      simp only [F', zDivTerm, one_mul]; field_simp
  rw [show (fun z : ℝ ↦ exactPrimitiveH k x y' z) =
      fun z : ℝ ↦ (-1 / (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) * ∫ t in (0 : ℝ)..x, F z t from
    funext fun z ↦ by
      rw [exactPrimitiveH_def]
      simp_rw [F, mul_div_assoc, intervalIntegral.integral_const_mul]; ring]
  refine ((hasDerivAt_intervalIntegral_of_continuousOn F F' x z' δ hδ hF_cont hF'_cont
    hdiff).const_mul (-1 / (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ)))).congr_deriv ?_
  let G : ℝ → ℂ := fun t ↦ (t : ℂ) * (Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) -
      Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ))) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)
  let Ft : ℝ → ℂ := fun t ↦ zDivTerm k y' t t z'
  have hG_deriv : ∀ t ∈ Set.uIcc 0 x, HasDerivAt G (Ft t) t := fun t _ ↦ by
    have hE :=
      ((hasDerivAt_r3D_x t y' hz).ofReal_comp.const_mul (Complex.I * (k : ℂ))).cexp.sub_const
        (Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ)))
    have hid : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := by simpa using (hasDerivAt_id t).ofReal_comp
    have hden : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ 2 + (z' : ℂ) ^ 2) (2 * (t : ℂ)) t := by
      simpa using (hid.pow 2).add_const ((z' : ℂ) ^ 2)
    refine ((hid.fun_mul hE).div hden (c_t_sq_add_z_sq_ne_zero t hz)).congr_deriv ?_
    simp only [Ft, zDivTerm, one_mul]; field_simp
  have hFt_cont : ContinuousOn Ft (Set.uIcc 0 x) := continuousOn_zDivTerm k y' id id (fun _ ↦ z')
    (Set.uIcc 0 x) continuousOn_id continuousOn_id continuousOn_const (fun _ _ ↦ hz)
  have hFz_add : (∫ t in (0 : ℝ)..x, F' z' t) + (∫ t in (0 : ℝ)..x, Ft t) =
      Complex.I * (k : ℂ) *
        ∫ t in (0 : ℝ)..x, Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) /
          (r3D t y' z' : ℂ) := by
    have hF'_int : IntervalIntegrable (F' z') volume 0 x :=
      (hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht ↦ ⟨Metric.mem_closedBall_self hδ.le, ht⟩)).intervalIntegrable
    rw [← intervalIntegral.integral_add hF'_int hFt_cont.intervalIntegrable,
      funext (fun t ↦ div_identity_z_t k t y' hz), intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hFt_cont.intervalIntegrable,
    show G 0 = 0 by simp [G], sub_zero] at hFz_add
  have hFz_eq : (∫ t in (0 : ℝ)..x, F' z' t) = Complex.I * (k : ℂ) * (∫ t in (0 : ℝ)..x,
      Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) / (r3D t y' z' : ℂ)) - G x := by
    linear_combination hFz_add
  have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have h4pi := c_four_pi_ne_zero; have hI := Complex.I_ne_zero
  rw [hFz_eq, exactDz'H_def, auxT_def]; dsimp only [G]; field_simp; ring

/-! ### Exact $y'$-derivatives of the first-order primitives -/

/-- Exact $y'$-derivative of `exactDxH` for $k \ne 0$ and $z' \ne 0$:
$\frac{\partial}{\partial y'}\left(\frac{\partial H}{\partial x}\right) = -z' P(x, y', z')$. -/
theorem hasDerivAt_exactDxH_y' (k x y' z' : ℝ) (hk : k ≠ 0) (hz : z' ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ exactDxH k x y z') (exactDxy'H k x y' z') y' :=
  (hasDerivAt_auxT_y' k x y' z' hk hz).const_mul (-(z' : ℂ))

private noncomputable def dy'H_g2 (k y' z' t : ℝ) : ℂ :=
  (Complex.I * (k : ℂ) / (r3D t y' z' : ℂ) ^ 2 - 1 / (r3D t y' z' : ℂ) ^ 3) *
    Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ))

private lemma dy'H_g2_def (k y' z' t : ℝ) : dy'H_g2 k y' z' t =
    (Complex.I * (k : ℂ) / (r3D t y' z' : ℂ) ^ 2 - 1 / (r3D t y' z' : ℂ) ^ 3) *
      Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) := rfl

private lemma continuous_dy'H_g2_y'_prod (k : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    Continuous (fun q : ℝ × ℝ ↦ dy'H_g2 k q.1 z' q.2) :=
  continuous_ker3_y'_prod k hz

private lemma continuous_dy'H_g2 (k y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    Continuous (dy'H_g2 k y' z') :=
  (continuous_dy'H_g2_y'_prod k hz).comp₂ continuous_const continuous_id

private lemma intervalIntegrable_dy'H_g2 (k x y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    IntervalIntegrable (dy'H_g2 k y' z') volume 0 x :=
  (continuous_dy'H_g2 k y' hz).intervalIntegrable 0 x

private lemma hasDerivAt_dy'H_int (k x y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ ∫ t in (0 : ℝ)..x,
        ((z' : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r3D t y z' : ℂ))) /
          ((r3D t y z' : ℂ) * ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)))
      (∫ t in (0 : ℝ)..x, ((z' : ℂ) * (y' : ℂ) * dy'H_g2 k y' z' t) /
        ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)) y' := by
  let F : ℝ → ℝ → ℂ := fun y t ↦ ((z' : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r3D t y z' : ℂ))) /
      ((r3D t y z' : ℂ) * ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2))
  let F' : ℝ → ℝ → ℂ := fun y t ↦
    ((z' : ℂ) * (y : ℂ) * dy'H_g2 k y z' t) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)
  have hr := Complex.continuous_ofReal.comp (continuous_r3D_y'_prod z')
  have hden : Continuous (fun q : ℝ × ℝ ↦ (q.2 : ℂ) ^ 2 + (z' : ℂ) ^ 2) :=
    ((Complex.continuous_ofReal.comp continuous_snd).fun_pow 2).fun_add continuous_const
  have hF_cont :
      ContinuousOn (fun q : ℝ × ℝ ↦ F q.1 q.2) (Metric.closedBall y' 1 ×ˢ Set.uIcc 0 x) :=
    ((continuous_const.fun_mul (continuous_const.fun_mul hr).cexp).div₀ (hr.fun_mul hden)
      (fun q ↦ mul_ne_zero (c_r3D_ne_zero q.2 q.1 hz)
        (c_t_sq_add_z_sq_ne_zero q.2 hz))).continuousOn
  have hF'_cont :
      ContinuousOn (fun q : ℝ × ℝ ↦ F' q.1 q.2) (Metric.closedBall y' 1 ×ˢ Set.uIcc 0 x) :=
    (((continuous_const.fun_mul (Complex.continuous_ofReal.comp continuous_fst)).fun_mul
      (continuous_dy'H_g2_y'_prod k hz)).div₀ hden
      (fun q ↦ c_t_sq_add_z_sq_ne_zero q.2 hz)).continuousOn
  have hdiff : ∀ y ∈ Metric.ball y' 1, ∀ t ∈ Set.uIcc 0 x, HasDerivAt (F · t) (F' y t) y :=
    fun y _ t _ ↦ by
      have hr_d := (hasDerivAt_r3D_y' t y hz).ofReal_comp
      have hden_ne := mul_ne_zero (c_r3D_ne_zero t y hz) (c_t_sq_add_z_sq_ne_zero t hz)
      refine (((hasDerivAt_cexp_r3D_y' k t y hz).const_mul (z' : ℂ)).div
        (hr_d.mul_const ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)) hden_ne).congr_deriv ?_
      have hr_ne := c_r3D_ne_zero t y hz; have hD_ne := c_t_sq_add_z_sq_ne_zero t hz
      simp only [F', dy'H_g2]; push_cast; field_simp
  exact hasDerivAt_intervalIntegral_of_continuousOn F F' x y' 1 one_pos hF_cont hF'_cont hdiff

private lemma dy'H_int_combo_eq (k x y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    -((∫ t in (0 : ℝ)..x, ((z' : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ))) /
          ((r3D t y' z' : ℂ) * ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2))) +
      (y' : ℂ) * ∫ t in (0 : ℝ)..x,
        ((z' : ℂ) * (y' : ℂ) * dy'H_g2 k y' z' t) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)) =
      -(Complex.I * (k : ℂ) * (z' : ℂ)) * (∫ t in (0 : ℝ)..x,
        Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)) +
        (z' : ℂ) * ∫ t in (0 : ℝ)..x, dy'H_g2 k y' z' t := by
  have hr := Complex.continuous_ofReal.comp (continuous_r3D_x y' z')
  have hd : Continuous (fun t : ℝ ↦ (t : ℂ) ^ 2 + (z' : ℂ) ^ 2) :=
    (Complex.continuous_ofReal.fun_pow 2).fun_add continuous_const
  have hf1 : IntervalIntegrable (fun t : ℝ ↦
      ((z' : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ))) /
        ((r3D t y' z' : ℂ) * ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2))) volume 0 x :=
    ((continuous_const.fun_mul (continuous_const.fun_mul hr).cexp).div₀ (hr.fun_mul hd)
      (fun t ↦ mul_ne_zero (c_r3D_ne_zero t y' hz)
        (c_t_sq_add_z_sq_ne_zero t hz))).intervalIntegrable 0 x
  have hf2 : IntervalIntegrable (fun t : ℝ ↦
      ((z' : ℂ) * (y' : ℂ) * dy'H_g2 k y' z' t) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)) volume 0 x :=
    ((continuous_const.fun_mul (continuous_dy'H_g2 k y' hz)).div₀ hd
      (fun t ↦ c_t_sq_add_z_sq_ne_zero t hz)).intervalIntegrable 0 x
  have hg1 : IntervalIntegrable (fun t : ℝ ↦ Complex.exp
      (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)) volume 0 x :=
    ((continuous_const.fun_mul hr).cexp.div₀ hd
      (fun t ↦ c_t_sq_add_z_sq_ne_zero t hz)).intervalIntegrable 0 x
  rw [← intervalIntegral.integral_const_mul (y' : ℂ),
    ← intervalIntegral.integral_add hf1 (hf2.const_mul (y' : ℂ)), ← intervalIntegral.integral_neg]
  have hpt : ∀ t : ℝ,
      -(((z' : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ))) /
          ((r3D t y' z' : ℂ) * ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)) +
        (y' : ℂ) * (((z' : ℂ) * (y' : ℂ) * dy'H_g2 k y' z' t) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2))) =
      -(Complex.I * (k : ℂ) * (z' : ℂ)) *
          (Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)) +
        (z' : ℂ) * dy'H_g2 k y' z' t := fun t ↦ by
    have hr_ne := c_r3D_ne_zero t y' hz; have hD_ne := c_t_sq_add_z_sq_ne_zero t hz
    have hr_sq : (r3D t y' z' : ℂ) ^ 2 = ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2) + (y' : ℂ) ^ 2 := by
      have h : (r3D t y' z' : ℂ) ^ 2 = (t : ℂ) ^ 2 + (y' : ℂ) ^ 2 + (z' : ℂ) ^ 2 := by
        exact_mod_cast r3D_sq t y' z'
      linear_combination h
    have hr2 : (r3D t y' z' : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hr_ne
    have hr3 : (r3D t y' z' : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 hr_ne
    dsimp only [dy'H_g2]; field_simp
    rw [show (r3D t y' z' : ℂ) ^ 3 = (r3D t y' z' : ℂ) * (r3D t y' z' : ℂ) ^ 2 by ring, hr_sq]
    ring
  rw [intervalIntegral.integral_congr (fun t _ ↦ hpt t),
    intervalIntegral.integral_add (hg1.const_mul _)
      ((intervalIntegrable_dy'H_g2 k x y' hz).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Exact $y'$-derivative of `exactDy'H` for $k \ne 0$ and $z' \ne 0$:
$\frac{\partial^2 H}{\partial y'^2} = -k^2 H + \frac{z'}{4\pi}\int_0^x
\left(\frac{ik}{r^2} - \frac{1}{r^3}\right)e^{ikr}\,dt$. -/
theorem hasDerivAt_exactDy'H_y' (k x y' z' : ℝ) (hk : k ≠ 0) (hz : z' ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ exactDy'H k x y z') (exactDy'2H k x y' z') y' := by
  rw [funext (fun y ↦ exactDy'H_def k x y z')]
  have hy4pi :
      HasDerivAt (fun y : ℝ ↦ (y : ℂ) / (4 * (Real.pi : ℂ))) (1 / (4 * (Real.pi : ℂ))) y' := by
    simpa using ((hasDerivAt_id y').ofReal_comp).div_const (4 * (Real.pi : ℂ))
  refine ((hasDerivAt_auxR_y' k x y' z' hz).sub
    (hy4pi.fun_mul (hasDerivAt_dy'H_int k x y' hz))).congr_deriv ?_
  have hr := Complex.continuous_ofReal.comp (continuous_r3D_x y' z')
  have hden : Continuous (fun t : ℝ ↦ (t : ℂ) ^ 2 + (z' : ℂ) ^ 2) :=
    (Complex.continuous_ofReal.fun_pow 2).fun_add continuous_const
  have hJ₁_int : IntervalIntegrable (fun t : ℝ ↦ Complex.exp
      (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)) volume 0 x :=
    ((continuous_const.fun_mul hr).cexp.div₀ hden
      (fun t ↦ c_t_sq_add_z_sq_ne_zero t hz)).intervalIntegrable 0 x
  have hJ₂_int : IntervalIntegrable (fun t : ℝ ↦ Complex.exp
      (Complex.I * (k : ℂ) * (y' : ℂ)) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)) volume 0 x :=
    (continuous_const.div₀ hden (fun t ↦ c_t_sq_add_z_sq_ne_zero t hz)).intervalIntegrable 0 x
  have hprimH : exactPrimitiveH k x y' z' =
      (-(z' : ℂ) / (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) *
        ((∫ t in (0 : ℝ)..x,
            Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)) -
          ∫ t in (0 : ℝ)..x,
            Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ)) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)) := by
    rw [exactPrimitiveH_def, show (fun t : ℝ ↦
        (Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) -
          Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ))) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)) =
      fun t : ℝ ↦
        Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2) -
        Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ)) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2) from
        funext fun t ↦ by ring,
      intervalIntegral.integral_sub hJ₁_int hJ₂_int]
  have h_rearrange : ∀ a b c : ℂ,
      a - ((1 / (4 * (Real.pi : ℂ))) * b + ((y' : ℂ) / (4 * (Real.pi : ℂ))) * c) =
        a + (1 / (4 * (Real.pi : ℂ))) * (-(b + (y' : ℂ) * c)) := fun _ _ _ ↦ by ring
  rw [h_rearrange, dy'H_int_combo_eq k x y' hz, auxR_eq_integral k x y' hz, exactDy'2H_def, hprimH]
  simp_rw [dy'H_g2_def]
  have h4pi := c_four_pi_ne_zero; have hI := Complex.I_ne_zero
  have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  rw [show ∀ a : ℂ, -(k : ℂ) ^ 2 * (-(z' : ℂ) / (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * a) =
      (((k : ℂ) * (z' : ℂ)) / (4 * (Real.pi : ℂ) * Complex.I)) * a from fun a ↦ by
    rw [← mul_assoc, mul_div_assoc',
      show -(k : ℂ) ^ 2 * -(z' : ℂ) = ((k : ℂ) * (z' : ℂ)) * (k : ℂ) by ring,
      mul_div_mul_right _ _ hk_c]]
  field_simp; ring_nf; simp [Complex.I_sq]; ring

/-- Exact $y'$-derivative of `exactDz'H` for $k \ne 0$ and $z' \ne 0$:
$\frac{\partial^2 H}{\partial z' \partial y'} = x P(x, y', z') -
\frac{y'}{4\pi}\int_0^x \left(\frac{ik}{r^2} - \frac{1}{r^3}\right)e^{ikr}\,dt$. -/
theorem hasDerivAt_exactDz'H_y' (k x y' z' : ℝ) (hk : k ≠ 0) (hz : z' ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ exactDz'H k x y z') (exactDz'y'H k x y' z') y' := by
  rw [funext (fun y ↦ exactDz'H_def k x y z')]
  let F : ℝ → ℝ → ℂ := fun y t ↦
    Complex.exp (Complex.I * (k : ℂ) * (r3D t y z' : ℂ)) / (r3D t y z' : ℂ)
  let F' : ℝ → ℝ → ℂ := fun y t ↦ (y : ℂ) * dy'H_g2 k y z' t
  have hr := Complex.continuous_ofReal.comp (continuous_r3D_y'_prod z')
  have hF_cont :
      ContinuousOn (fun q : ℝ × ℝ ↦ F q.1 q.2) (Metric.closedBall y' 1 ×ˢ Set.uIcc 0 x) :=
    ((continuous_const.fun_mul hr).cexp.div₀ hr (fun q ↦ c_r3D_ne_zero q.2 q.1 hz)).continuousOn
  have hF'_cont :
      ContinuousOn (fun q : ℝ × ℝ ↦ F' q.1 q.2) (Metric.closedBall y' 1 ×ˢ Set.uIcc 0 x) :=
    ((Complex.continuous_ofReal.comp continuous_fst).fun_mul
      (continuous_dy'H_g2_y'_prod k hz)).continuousOn
  have hdiff : ∀ y ∈ Metric.ball y' 1, ∀ t ∈ Set.uIcc 0 x, HasDerivAt (F · t) (F' y t) y :=
    fun y _ t _ ↦ by
      have hr_d := (hasDerivAt_r3D_y' t y hz).ofReal_comp; have hr_ne := c_r3D_ne_zero t y hz
      refine ((hasDerivAt_cexp_r3D_y' k t y hz).div hr_d hr_ne).congr_deriv ?_
      simp only [F', dy'H_g2]; push_cast; field_simp
  refine (((hasDerivAt_auxT_y' k x y' z' hk hz).const_mul (x : ℂ)).sub
    ((hasDerivAt_intervalIntegral_of_continuousOn F F' x y' 1 one_pos hF_cont hF'_cont
      hdiff).const_mul (1 / (4 * (Real.pi : ℂ))))).congr_deriv ?_
  rw [exactDz'y'H_def]; dsimp only [F', dy'H_g2]; rw [intervalIntegral.integral_const_mul]
  simp_rw [mul_assoc]; ring

end Papers.arxiv_2103_17196
