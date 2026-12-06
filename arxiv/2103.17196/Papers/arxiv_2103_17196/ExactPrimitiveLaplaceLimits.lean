module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nail A. Gumerov, Ramani Duraiswami,
   "Analytical computation of boundary integrals for the Helmholtz equation in three
   dimensions", arXiv:2103.17196v1, https://arxiv.org/abs/2103.17196. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2103_17196.ExactPrimitiveDerivatives

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Laplace $k \to 0$ Limits of the Exact Primitives and Partial Derivatives

Formalizes the $k \to 0$ Laplace limits of the exact integral-form primitive `exactPrimitiveH`
and its six partial derivatives `exactDxH`, `exactDy'H`, `exactDz'H`, `exactDxy'H`, `exactDy'2H`,
and `exactDz'y'H` (Eq. `(21)`), for Nail A. Gumerov and Ramani Duraiswami,
*Analytical computation of boundary integrals for the Helmholtz equation in three dimensions*,
`arXiv:2103.17196v1`
(`BEM_Helmholtz_integrals.tex`, lines 305–328).

Main declarations:
* `tendsto_exactDxH_zero`, `tendsto_exactDxy'H_zero`: Laplace limits of `exactDxH` and
  `exactDxy'H`.
* `tendsto_exactPrimitiveH_sub_zero`, `tendsto_exactPrimitiveH_zero`,
  `not_tendsto_exactPrimitiveH_sub_plus_sign`: Laplace limits of `exactPrimitiveH`
  (repaired Eq. `(21)`) and direct limit refutation of the printed $+k_1$ sign.
* `tendsto_exactDy'H_zero`, `tendsto_exactDz'H_sub_zero`, `tendsto_exactDz'H_zero`,
  `tendsto_exactDy'2H_zero`, `tendsto_exactDz'y'H_zero`: Laplace limits of the remaining exact
  first and second partial derivatives.
-/

public section

namespace Papers.arxiv_2103_17196

open Real Filter Topology MeasureTheory

/-! ### Local dominated-convergence and arithmetic helpers -/

private lemma hyz_of_z_ne_zero (y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) : y' ^ 2 + z' ^ 2 ≠ 0 := by
  linarith [sq_nonneg y', sq_pos_of_ne_zero hz]

private lemma c_t_sq_add_z_sq_ne_zero (t : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    (t : ℂ) ^ 2 + (z' : ℂ) ^ 2 ≠ 0 :=
  mod_cast (show t ^ 2 + z' ^ 2 ≠ 0 by linarith [sq_nonneg t, sq_pos_of_ne_zero hz])

private lemma r3D_pos_of_hyz (t : ℝ) {y' z' : ℝ} (hyz : y' ^ 2 + z' ^ 2 ≠ 0) :
    0 < r3D t y' z' := by
  rw [r3D_def, Real.sqrt_pos]
  have hyz_pos : 0 < y' ^ 2 + z' ^ 2 := lt_of_le_of_ne (by positivity) hyz.symm
  linarith [sq_nonneg t]

private lemma r3D_ne_zero_of_hyz (t : ℝ) {y' z' : ℝ} (hyz : y' ^ 2 + z' ^ 2 ≠ 0) :
    r3D t y' z' ≠ 0 :=
  (r3D_pos_of_hyz t hyz).ne'

private lemma c_r3D_ne_zero_of_hyz (t : ℝ) {y' z' : ℝ} (hyz : y' ^ 2 + z' ^ 2 ≠ 0) :
    (r3D t y' z' : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (r3D_ne_zero_of_hyz t hyz)

private lemma sqrt_hyz_ne_zero {y' z' : ℝ} (hyz : y' ^ 2 + z' ^ 2 ≠ 0) :
    Real.sqrt (y' ^ 2 + z' ^ 2) ≠ 0 :=
  Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (by positivity) hyz.symm)

private lemma c_four_pi_ne_zero : (4 * (Real.pi : ℂ)) ≠ 0 :=
  mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

private noncomputable def dy'H_g2 (k y' z' t : ℝ) : ℂ :=
  (Complex.I * (k : ℂ) / (r3D t y' z' : ℂ) ^ 2 - 1 / (r3D t y' z' : ℂ) ^ 3) *
    Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ))

private lemma dy'H_g2_def (k y' z' t : ℝ) : dy'H_g2 k y' z' t =
    (Complex.I * (k : ℂ) / (r3D t y' z' : ℂ) ^ 2 - 1 / (r3D t y' z' : ℂ) ^ 3) *
      Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) := rfl

private lemma continuous_dy'H_g2 (k : ℝ) {y' z' : ℝ} (hyz : y' ^ 2 + z' ^ 2 ≠ 0) :
    Continuous (dy'H_g2 k y' z') := by
  have hr := Complex.continuous_ofReal.comp (continuous_r3D_x y' z')
  exact ((continuous_const.div₀ (hr.fun_pow 2)
      (fun t ↦ pow_ne_zero 2 (c_r3D_ne_zero_of_hyz t hyz))).fun_sub
    (continuous_const.div₀ (hr.fun_pow 3)
      (fun t ↦ pow_ne_zero 3 (c_r3D_ne_zero_of_hyz t hyz)))).fun_mul
    (continuous_const.fun_mul hr).cexp

/-! ### Laplace $k \to 0$ limits of exact primitives and derivatives -/

private lemma tendsto_intervalIntegral_of_dominated {F : ℝ → ℝ → ℂ} {f : ℝ → ℂ}
    (bound : ℝ → ℝ) (x : ℝ)
    (hF_meas : ∀ᶠ k in nhdsWithin (0 : ℝ) ({0}ᶜ : Set ℝ),
      AEStronglyMeasurable (F k) (volume.restrict (Set.uIoc 0 x)))
    (h_bound : ∀ᶠ k in nhdsWithin (0 : ℝ) ({0}ᶜ : Set ℝ),
      ∀ᵐ t ∂(volume.restrict (Set.uIoc 0 x)), ‖F k t‖ ≤ bound t)
    (bound_int : IntervalIntegrable bound volume 0 x)
    (h_lim : ∀ᵐ t ∂(volume.restrict (Set.uIoc 0 x)),
      Tendsto (fun k : ℝ ↦ F k t) (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds (f t))) :
    Tendsto (fun k : ℝ ↦ ∫ t in (0 : ℝ)..x, F k t)
      (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds (∫ t in (0 : ℝ)..x, f t)) := by
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  have hdom := MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound
    bound_int.def' h_lim
  rcases le_or_gt 0 x with hx | hx
  · simp only [hx, ↓reduceIte, one_smul]; exact hdom
  · simp only [not_le.mpr hx, ↓reduceIte, neg_smul, one_smul]; exact hdom.neg

private lemma norm_cexp_I_mul_real (k r : ℝ) :
    ‖Complex.exp (Complex.I * (k : ℂ) * (r : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, show (Complex.I * (k : ℂ) * (r : ℂ)).re = 0 by simp, Real.exp_zero]

private lemma norm_cexp_sub_cexp_div_I_mul_le (k a b : ℝ) :
    ‖(Complex.exp (Complex.I * (k : ℂ) * (a : ℂ)) -
        Complex.exp (Complex.I * (k : ℂ) * (b : ℂ))) / (Complex.I * (k : ℂ))‖ ≤ |a - b| := by
  by_cases hk : k = 0
  · subst hk; simp
  · let G : ℝ → ℂ := fun θ ↦
      Complex.exp (Complex.I * (k : ℂ) * ((b + θ * (a - b) : ℝ) : ℂ)) / (Complex.I * (k : ℂ))
    have hG_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G
        (Complex.exp (Complex.I * (k : ℂ) * ((b + θ * (a - b) : ℝ) : ℂ)) *
          ((a - b : ℝ) : ℂ)) θ := fun θ _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ b + s * (a - b)) (a - b) θ := by
        simpa using ((hasDerivAt_id θ).mul_const (a - b)).const_add b
      refine (((hlin.ofReal_comp).const_mul (Complex.I * (k : ℂ))).cexp.div_const
        (Complex.I * (k : ℂ))).congr_deriv ?_
      have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
      have hI := Complex.I_ne_zero; field_simp
    have hG_cont : ContinuousOn (fun θ : ℝ ↦
        Complex.exp (Complex.I * (k : ℂ) * ((b + θ * (a - b) : ℝ) : ℂ)) *
          ((a - b : ℝ) : ℂ)) (Set.uIcc 0 1) :=
      (((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.add (continuous_id.mul continuous_const)))).cexp).mul
        continuous_const).continuousOn
    have hslope : (Complex.exp (Complex.I * (k : ℂ) * (a : ℂ)) -
          Complex.exp (Complex.I * (k : ℂ) * (b : ℂ))) / (Complex.I * (k : ℂ)) =
        ∫ θ in (0 : ℝ)..1,
          Complex.exp (Complex.I * (k : ℂ) * ((b + θ * (a - b) : ℝ) : ℂ)) * ((a - b : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hG_cont.intervalIntegrable,
        show G 1 = Complex.exp (Complex.I * (k : ℂ) * (a : ℂ)) / (Complex.I * (k : ℂ)) by simp [G],
        show G 0 = Complex.exp (Complex.I * (k : ℂ) * (b : ℂ)) / (Complex.I * (k : ℂ)) by simp [G],
        sub_div]
    rw [hslope]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := |a - b|) fun θ _ ↦ ?_).trans_eq (by simp)
    rw [norm_mul, norm_cexp_I_mul_real, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Laplace $k \to 0$ limit of `exactDxH` (Eq. `(H9)`):
$\lim_{k \to 0} \frac{\partial H}{\partial x}(k; x, y', z') =
-\frac{z'}{4\pi} \frac{r - y'}{x^2 + z'^2}$. -/
theorem tendsto_exactDxH_zero (x y' z' : ℝ) :
    Tendsto (fun k : ℝ ↦ exactDxH k x y' z') (nhdsWithin 0 {0}ᶜ) (nhds (laplaceDxH x y' z' : ℂ)) :=
  tendsto_seriesDxH_zero x y' z'

/-- Laplace $k \to 0$ limit of `exactDxy'H` (Eq. `(H9)`):
$\lim_{k \to 0} \frac{\partial^2 H}{\partial x \partial y'}(k; x, y', z') =
-\frac{z'}{4\pi(x^2 + z'^2)}\left(\frac{y'}{r} - 1\right)$. -/
theorem tendsto_exactDxy'H_zero (x y' z' : ℝ) :
    Tendsto (fun k : ℝ ↦ exactDxy'H k x y' z') (nhdsWithin 0 {0}ᶜ)
      (nhds (laplaceDxy'H x y' z' : ℂ)) :=
  tendsto_seriesDxy'H_zero x y' z'

private lemma tendsto_cexp_r3D_zero (t y' z' : ℝ) :
    Tendsto (fun k : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)))
      (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds 1) := by
  have h : Continuous (fun k : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ))) :=
    ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).cexp
  simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))

private lemma tendsto_intervalIntegral_cont {F : ℝ → ℝ → ℂ} {f : ℝ → ℂ}
    (bound : ℝ → ℝ) (x : ℝ) (hF_cont : ∀ k : ℝ, Continuous (F k))
    (h_bound : ∀ᶠ k in nhdsWithin (0 : ℝ) ({0}ᶜ : Set ℝ), ∀ t : ℝ, ‖F k t‖ ≤ bound t)
    (bound_cont : Continuous bound)
    (h_lim : ∀ t : ℝ, Tendsto (fun k : ℝ ↦ F k t) (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds (f t))) :
    Tendsto (fun k : ℝ ↦ ∫ t in (0 : ℝ)..x, F k t)
      (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds (∫ t in (0 : ℝ)..x, f t)) :=
  tendsto_intervalIntegral_of_dominated bound x
    (Filter.Eventually.of_forall fun k ↦ (hF_cont k).aestronglyMeasurable)
    (h_bound.mono fun _ hk ↦ Filter.Eventually.of_forall hk)
    (bound_cont.intervalIntegrable 0 x) (Filter.Eventually.of_forall h_lim)

/-- Laplace $k \to 0$ difference limit of `exactPrimitiveH`:
$\lim_{k \to 0} \bigl(H(k; x_2, y', z') - H(k; x_1, y', z')\bigr) =
H_{\mathrm{Lap}}(x_2, y', z') - H_{\mathrm{Lap}}(x_1, y', z')$. -/
theorem tendsto_exactPrimitiveH_sub_zero (x₁ x₂ y' z' : ℝ) :
    Tendsto (fun k : ℝ ↦ exactPrimitiveH k x₂ y' z' - exactPrimitiveH k x₁ y' z')
      (nhdsWithin 0 {0}ᶜ) (nhds ((laplaceH x₂ y' z' - laplaceH x₁ y' z' : ℝ) : ℂ)) := by
  by_cases hz : z' = 0
  · subst hz
    simp only [exactPrimitiveH_zero_z, sub_self, laplaceH_def, integralK_zero_z, mul_zero,
      zero_div, Complex.ofReal_zero]
    exact tendsto_const_nhds
  · let F : ℝ → ℝ → ℂ := fun k t ↦
      ((Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) -
          Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ))) / (Complex.I * (k : ℂ))) /
        ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)
    let f : ℝ → ℂ := fun t ↦ ((r3D t y' z' : ℂ) - (y' : ℂ)) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)
    have hrC := Complex.continuous_ofReal.comp (continuous_r3D_x y' z')
    have hdC : Continuous (fun t : ℝ ↦ (t : ℂ) ^ 2 + (z' : ℂ) ^ 2) :=
      (Complex.continuous_ofReal.pow 2).add continuous_const
    let bound : ℝ → ℝ := fun t ↦ |r3D t y' z' - y'| / (t ^ 2 + z' ^ 2)
    have hint : ∀ x : ℝ, Tendsto (fun k : ℝ ↦ ∫ t in (0 : ℝ)..x, F k t)
        (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds (∫ t in (0 : ℝ)..x, f t)) := fun x ↦
      tendsto_intervalIntegral_cont (F := F) (f := f) bound x
        (fun k ↦ (((continuous_const.mul hrC).cexp.sub continuous_const).div_const _).div hdC
          (fun t ↦ c_t_sq_add_z_sq_ne_zero t hz))
        (Filter.Eventually.of_forall fun k t ↦ by
          have hden : 0 < t ^ 2 + z' ^ 2 := by linarith [sq_nonneg t, sq_pos_of_ne_zero hz]
          dsimp only [F, bound]
          rw [norm_div, show ‖(t : ℂ) ^ 2 + (z' : ℂ) ^ 2‖ = t ^ 2 + z' ^ 2 by
            rw [show (t : ℂ) ^ 2 + (z' : ℂ) ^ 2 = ((t ^ 2 + z' ^ 2 : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_of_nonneg hden.le]]
          exact div_le_div_of_nonneg_right
            (norm_cexp_sub_cexp_div_I_mul_le k (r3D t y' z') y') hden.le)
        (((continuous_r3D_x y' z').sub continuous_const).abs.div
          ((continuous_id.pow 2).add continuous_const)
          (fun t ↦ by linarith [sq_nonneg t, sq_pos_of_ne_zero hz]))
        (fun t ↦ (tendsto_cexp_sub_cexp_div_I_mul (r3D t y' z') y').div_const _)
    have hH_eq : ∀ {k : ℝ}, k ≠ 0 → ∀ x : ℝ, exactPrimitiveH k x y' z' =
        (-(z' : ℂ) / (4 * (Real.pi : ℂ))) * ∫ t in (0 : ℝ)..x, F k t := fun {k} hk0 x ↦ by
      rw [exactPrimitiveH_def, show (fun t : ℝ ↦
          (Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) -
            Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ))) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)) =
        fun t : ℝ ↦ (Complex.I * (k : ℂ)) * F k t from funext fun t ↦ by
          dsimp only [F]; have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0
          have hI := Complex.I_ne_zero; have htz := c_t_sq_add_z_sq_ne_zero t hz; field_simp,
        intervalIntegral.integral_const_mul]
      have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0
      have hI := Complex.I_ne_zero; have h4pi := c_four_pi_ne_zero; field_simp
    have hsub : Tendsto (fun k : ℝ ↦ exactPrimitiveH k x₂ y' z' - exactPrimitiveH k x₁ y' z')
        (nhdsWithin 0 {0}ᶜ) (nhds ((-(z' : ℂ) / (4 * (Real.pi : ℂ))) *
          ((∫ t in (0 : ℝ)..x₂, f t) - ∫ t in (0 : ℝ)..x₁, f t))) :=
      (((hint x₂).sub (hint x₁)).const_mul (-(z' : ℂ) / (4 * (Real.pi : ℂ)))).congr'
        (eventually_nhdsWithin_of_forall fun k hk0 ↦ by
          dsimp only; rw [hH_eq hk0 x₂, hH_eq hk0 x₁]; ring)
    have hf_sub : ∀ x : ℝ, (-(z' : ℂ) / (4 * (Real.pi : ℂ))) * (∫ t in (0 : ℝ)..x, f t) =
        ((laplaceH x y' z' - laplaceH 0 y' z' : ℝ) : ℂ) := fun x ↦ by
      have hd_r : Continuous (fun t : ℝ ↦ t ^ 2 + z' ^ 2) :=
        (continuous_id.pow 2).add continuous_const
      have hd_nz : ∀ t : ℝ, t ^ 2 + z' ^ 2 ≠ 0 :=
        fun t ↦ by linarith [sq_nonneg t, sq_pos_of_ne_zero hz]
      have h1_i : IntervalIntegrable (fun t : ℝ ↦
          ((y' * (z' * r3D t y' z' ^ (0 : ℤ) / (t ^ 2 + z' ^ 2)) : ℝ) : ℂ)) volume 0 x :=
        (Complex.continuous_ofReal.comp (continuous_const.mul ((continuous_const.mul
          ((continuous_r3D_x y' z').zpow₀ 0 (fun _ ↦ Or.inr (le_refl 0)))).div hd_r
          hd_nz))).intervalIntegrable 0 x
      have h2_i : IntervalIntegrable (fun t : ℝ ↦
          ((z' * r3D t y' z' ^ (1 : ℤ) / (t ^ 2 + z' ^ 2) : ℝ) : ℂ)) volume 0 x :=
        (Complex.continuous_ofReal.comp ((continuous_const.mul ((continuous_r3D_x y' z').zpow₀ 1
          (fun _ ↦ Or.inr zero_le_one))).div hd_r hd_nz)).intervalIntegrable 0 x
      have hsplit : (fun t : ℝ ↦ -(z' : ℂ) * f t) = fun t : ℝ ↦
          ((y' * (z' * r3D t y' z' ^ (0 : ℤ) / (t ^ 2 + z' ^ 2)) : ℝ) : ℂ) -
            ((z' * r3D t y' z' ^ (1 : ℤ) / (t ^ 2 + z' ^ 2) : ℝ) : ℂ) := by
        ext t; dsimp only [f]; have htz := c_t_sq_add_z_sq_ne_zero t hz
        simp only [zpow_zero, mul_one, zpow_one]; push_cast; field_simp; ring
      rw [show (-(z' : ℂ) / (4 * (Real.pi : ℂ))) * (∫ t in (0 : ℝ)..x, f t) =
          (1 / (4 * (Real.pi : ℂ))) * (∫ t in (0 : ℝ)..x, -(z' : ℂ) * f t) by
          rw [intervalIntegral.integral_const_mul]; ring,
        hsplit, intervalIntegral.integral_sub h1_i h2_i,
        show (∫ t in (0 : ℝ)..x, ((y' * (z' * r3D t y' z' ^ (0 : ℤ) / (t ^ 2 + z' ^ 2)) : ℝ) : ℂ)) =
          ((y' * (integralK 0 x y' z' - integralK 0 0 y' z') : ℝ) : ℂ) by
          simp_rw [Complex.ofReal_mul, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_ofReal, intervalIntegral_r3D_div 0 0 x y' hz],
        show (∫ t in (0 : ℝ)..x, ((z' * r3D t y' z' ^ (1 : ℤ) / (t ^ 2 + z' ^ 2) : ℝ) : ℂ)) =
          ((integralK 1 x y' z' - integralK 1 0 y' z' : ℝ) : ℂ) by
          rw [intervalIntegral.integral_ofReal, intervalIntegral_r3D_div 1 0 x y' hz],
        laplaceH_def x, laplaceH_def 0]
      push_cast; ring
    have hlim_eq :
        (-(z' : ℂ) / (4 * (Real.pi : ℂ))) * ((∫ t in (0 : ℝ)..x₂, f t) - ∫ t in (0 : ℝ)..x₁, f t) =
          ((laplaceH x₂ y' z' - laplaceH x₁ y' z' : ℝ) : ℂ) := by
      rw [mul_sub, hf_sub x₂, hf_sub x₁]; push_cast; ring
    exact hlim_eq ▸ hsub

/-- Laplace $k \to 0$ limit of `exactPrimitiveH` (repaired Eq. `(21)`):
$\lim_{k \to 0} H(k; x, y', z') = H_{\mathrm{Lap}}(x, y', z') - H_{\mathrm{Lap}}(0, y', z')$. -/
theorem tendsto_exactPrimitiveH_zero (x y' z' : ℝ) :
    Tendsto (fun k : ℝ ↦ exactPrimitiveH k x y' z') (nhdsWithin 0 {0}ᶜ)
      (nhds ((laplaceH x y' z' - laplaceH 0 y' z' : ℝ) : ℂ)) := by
  simpa [show ∀ k : ℝ, exactPrimitiveH k 0 y' z' = 0 from fun k ↦ by rw [exactPrimitiveH_def]; simp]
    using tendsto_exactPrimitiveH_sub_zero 0 x y' z'

/-- Direct limit refutation of the printed $+k_1$ sign in Eq. `(21)`
(`BEM_Helmholtz_integrals.tex:310`) for exact primitive differences on $[0, 1]$ at
$(y', z') = (1, 1)$. -/
theorem not_tendsto_exactPrimitiveH_sub_plus_sign :
    ¬ Tendsto (fun k : ℝ ↦ exactPrimitiveH k 1 1 1 - exactPrimitiveH k 0 1 1)
      (nhdsWithin 0 {0}ᶜ)
      (nhds ((((1 * integralK 0 1 1 1 + integralK 1 1 1 1) -
        (1 * integralK 0 0 1 1 + integralK 1 0 1 1)) / (4 * Real.pi) : ℝ) : ℂ)) := by
  intro h
  have heq := Complex.ofReal_injective
    (tendsto_nhds_unique h (tendsto_exactPrimitiveH_sub_zero 0 1 1 1))
  rw [laplaceH_def, laplaceH_def] at heq
  have hr1 : r3D 1 1 1 = Real.sqrt 3 := by rw [r3D_def]; norm_num
  have hr0 : r3D 0 1 1 = Real.sqrt 2 := by rw [r3D_def]; norm_num
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have harc : 0 < Real.arctan (1 / Real.sqrt 3) := Real.arctan_pos.mpr (by positivity)
  have h23 : Real.sqrt 2 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlog : Real.log (Real.sqrt 2) < Real.log (Real.sqrt 3 + 1) :=
    Real.log_lt_log h2 (by linarith)
  have hdiff : 0 < integralK 1 1 1 1 - integralK 1 0 1 1 := by
    rw [integralK_one 1 1 one_ne_zero, integralK_one 0 1 one_ne_zero, hr1, hr0]
    simp only [sign_pos zero_lt_one, SignType.coe_one, one_mul, mul_zero, zero_div,
      Real.arctan_zero, add_zero, abs_one, mul_one,
      abs_of_pos (by linarith : 0 < Real.sqrt 3 + 1), abs_of_pos h2]
    linarith
  have h4pi : (4 * Real.pi) ≠ 0 := by positivity
  have hmul := congrArg (· * (4 * Real.pi)) heq
  field_simp at hmul
  linarith

/-- Laplace $k \to 0$ limit of `exactDy'H` (Eq. `(H9)`):
$\lim_{k \to 0} \frac{\partial H}{\partial y'}(k; x, y', z') =
\frac{k_0(x; y', z') - y' k_{-1}(x; y', z')}{4\pi}$. -/
theorem tendsto_exactDy'H_zero (x y' z' : ℝ) :
    Tendsto (fun k : ℝ ↦ exactDy'H k x y' z') (nhdsWithin 0 {0}ᶜ)
      (nhds (laplaceDy'H x y' z' : ℂ)) := by
  by_cases hz : z' = 0
  · subst hz
    simp only [exactDy'H_zero_z, laplaceDy'H_def, integralK_zero_z, mul_zero, sub_self, zero_div,
      Complex.ofReal_zero]
    exact tendsto_const_nhds
  · have hyz := hyz_of_z_ne_zero y' hz
    let F : ℝ → ℝ → ℂ := fun k t ↦
      ((z' : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ))) /
        ((r3D t y' z' : ℂ) * ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2))
    let f : ℝ → ℂ := fun t ↦ (z' : ℂ) / ((r3D t y' z' : ℂ) * ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2))
    have hrC := Complex.continuous_ofReal.comp (continuous_r3D_x y' z')
    have hdC : Continuous (fun t : ℝ ↦ (t : ℂ) ^ 2 + (z' : ℂ) ^ 2) :=
      (Complex.continuous_ofReal.pow 2).add continuous_const
    let bound : ℝ → ℝ := fun t ↦ |z'| / (r3D t y' z' * (t ^ 2 + z' ^ 2))
    have hint : Tendsto (fun k : ℝ ↦ ∫ t in (0 : ℝ)..x, F k t)
        (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds (∫ t in (0 : ℝ)..x, f t)) :=
      tendsto_intervalIntegral_cont (F := F) (f := f) bound x
        (fun k ↦ (continuous_const.fun_mul (continuous_const.fun_mul hrC).cexp).div₀
          (hrC.fun_mul hdC)
          (fun t ↦ mul_ne_zero (c_r3D_ne_zero_of_hyz t hyz) (c_t_sq_add_z_sq_ne_zero t hz)))
        (Filter.Eventually.of_forall fun k t ↦ by
          have hr := r3D_pos_of_hyz t hyz
          have hD : 0 < t ^ 2 + z' ^ 2 := by linarith [sq_nonneg t, sq_pos_of_ne_zero hz]
          dsimp only [F, bound]
          rw [norm_div, norm_mul, norm_cexp_I_mul_real, mul_one, Complex.norm_real,
            Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
            show (t : ℂ) ^ 2 + (z' : ℂ) ^ 2 = ((t ^ 2 + z' ^ 2 : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg hD.le])
        (continuous_const.div
          ((continuous_r3D_x y' z').mul ((continuous_id.pow 2).add continuous_const))
          (fun t ↦ mul_ne_zero (r3D_ne_zero_of_hyz t hyz)
            (by linarith [sq_nonneg t, sq_pos_of_ne_zero hz])))
        (fun t ↦ by
          simpa [F, f] using ((tendsto_cexp_r3D_zero t y' z').const_mul (z' : ℂ)).div_const _)
    have hauxR : Tendsto (fun k : ℝ ↦ auxR k x y' z') (nhdsWithin 0 ({0}ᶜ : Set ℝ))
        (nhds ((1 / (4 * (Real.pi : ℂ))) * (integralK 0 x y' z' : ℂ))) := by
      have hcont : Continuous (fun k : ℝ ↦ auxR k x y' z') := by simp only [auxR_def]; fun_prop
      simpa [auxR_def] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have htot := hauxR.sub (hint.const_mul ((y' : ℂ) / (4 * (Real.pi : ℂ))))
    rw [show (fun k : ℝ ↦ auxR k x y' z' -
          ((y' : ℂ) / (4 * (Real.pi : ℂ))) * ∫ t in (0 : ℝ)..x, F k t) =
        fun k ↦ exactDy'H k x y' z' from funext (fun k ↦ (exactDy'H_def k x y' z').symm)] at htot
    have hf_int :
        (∫ t in (0 : ℝ)..x, f t) =
          ((integralK (-1) x y' z' - integralK (-1) 0 y' z' : ℝ) : ℂ) := by
      have hfun : f = fun t : ℝ ↦ ((z' * r3D t y' z' ^ (-1 : ℤ) / (t ^ 2 + z' ^ 2) : ℝ) : ℂ) := by
        ext t; dsimp only [f]
        have hr_ne := c_r3D_ne_zero_of_hyz t hyz; have htz := c_t_sq_add_z_sq_ne_zero t hz
        rw [zpow_neg_one]; push_cast; field_simp
      rw [hfun, intervalIntegral.integral_ofReal, intervalIntegral_r3D_div (-1) 0 x y' hz]
    have hf_eq : (1 / (4 * (Real.pi : ℂ))) * (integralK 0 x y' z' : ℂ) -
          ((y' : ℂ) / (4 * (Real.pi : ℂ))) * ∫ t in (0 : ℝ)..x, f t =
          (laplaceDy'H x y' z' : ℂ) := by
      rw [hf_int, laplaceDy'H_def]
      by_cases hy0 : y' = 0
      · subst hy0; push_cast; ring
      · rw [show integralK (-1) 0 y' z' = 0 from by rw [integralK_neg_one 0 hy0 z']; simp, sub_zero]
        push_cast; ring
    rwa [hf_eq] at htot

/-- Laplace $k \to 0$ difference limit of `exactDz'H`:
$\lim_{k \to 0} \bigl(\frac{\partial H}{\partial z'}(k; x_2, y', z') -
\frac{\partial H}{\partial z'}(k; x_1, y', z')\bigr) =
\frac{\partial H}{\partial z'}\big|_{\mathrm{Lap}}(x_2, y', z') -
\frac{\partial H}{\partial z'}\big|_{\mathrm{Lap}}(x_1, y', z')$ for $y'^2 + z'^2 \ne 0$. -/
theorem tendsto_exactDz'H_sub_zero (x₁ x₂ y' z' : ℝ) (hyz : y' ^ 2 + z' ^ 2 ≠ 0) :
    Tendsto (fun k : ℝ ↦ exactDz'H k x₂ y' z' - exactDz'H k x₁ y' z')
      (nhdsWithin 0 {0}ᶜ) (nhds ((laplaceDz'H x₂ y' z' - laplaceDz'H x₁ y' z' : ℝ) : ℂ)) := by
  let F : ℝ → ℝ → ℂ := fun k t ↦
    Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) / (r3D t y' z' : ℂ)
  let f : ℝ → ℂ := fun t ↦ 1 / (r3D t y' z' : ℂ)
  have hrC := Complex.continuous_ofReal.comp (continuous_r3D_x y' z')
  let bound : ℝ → ℝ := fun t ↦ 1 / r3D t y' z'
  have hint : ∀ x : ℝ, Tendsto (fun k : ℝ ↦ ∫ t in (0 : ℝ)..x, F k t)
      (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds (∫ t in (0 : ℝ)..x, f t)) := fun x ↦
    tendsto_intervalIntegral_cont (F := F) (f := f) bound x
      (fun k ↦ (continuous_const.mul hrC).cexp.div hrC (fun t ↦ c_r3D_ne_zero_of_hyz t hyz))
      (Filter.Eventually.of_forall fun k t ↦ by
        have hr := r3D_pos_of_hyz t hyz; dsimp only [F, bound]
        rw [norm_div, norm_cexp_I_mul_real, Complex.norm_real, Real.norm_of_nonneg hr.le])
      (continuous_const.div (continuous_r3D_x y' z') (fun t ↦ r3D_ne_zero_of_hyz t hyz))
      (fun t ↦ by simpa [F, f] using (tendsto_cexp_r3D_zero t y' z').div_const _)
  have hsub := (((tendsto_auxT_zero x₂ y' z').const_mul (x₂ : ℂ)).sub
    ((hint x₂).const_mul (1 / (4 * (Real.pi : ℂ))))).sub
    (((tendsto_auxT_zero x₁ y' z').const_mul (x₁ : ℂ)).sub
      ((hint x₁).const_mul (1 / (4 * (Real.pi : ℂ)))))
  rw [show (fun k : ℝ ↦
      ((x₂ : ℂ) * auxT k x₂ y' z' - (1 / (4 * (Real.pi : ℂ))) * ∫ t in (0 : ℝ)..x₂, F k t) -
      ((x₁ : ℂ) * auxT k x₁ y' z' - (1 / (4 * (Real.pi : ℂ))) * ∫ t in (0 : ℝ)..x₁, F k t)) =
    fun k ↦ exactDz'H k x₂ y' z' - exactDz'H k x₁ y' z' from
      funext (fun k ↦ by rw [exactDz'H_def k x₂ y' z', exactDz'H_def k x₁ y' z'])] at hsub
  have hf_int : ∀ x : ℝ, (∫ t in (0 : ℝ)..x, f t) =
      ((integralI (-1) x (Real.sqrt (y' ^ 2 + z' ^ 2)) -
          integralI (-1) 0 (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℝ) : ℂ) := fun x ↦ by
    have ha : Real.sqrt (y' ^ 2 + z' ^ 2) ≠ 0 := sqrt_hyz_ne_zero hyz
    have hfun : f = fun t : ℝ ↦ ((rAux t (Real.sqrt (y' ^ 2 + z' ^ 2)) ^ (-1 : ℤ) : ℝ) : ℂ) := by
      ext t; dsimp only [f]; rw [← r3D_eq_rAux, zpow_neg_one, one_div]; push_cast; rfl
    rw [hfun, intervalIntegral.integral_ofReal, intervalIntegral_rAux_zpow (-1) 0 x ha]
  rwa [show ((x₂ : ℂ) * ((1 / (4 * (Real.pi : ℂ))) *
          (((r3D x₂ y' z' : ℂ) - (y' : ℂ)) / ((x₂ : ℂ) ^ 2 + (z' : ℂ) ^ 2))) -
        (1 / (4 * (Real.pi : ℂ))) * ∫ t in (0 : ℝ)..x₂, f t) -
      ((x₁ : ℂ) * ((1 / (4 * (Real.pi : ℂ))) *
          (((r3D x₁ y' z' : ℂ) - (y' : ℂ)) / ((x₁ : ℂ) ^ 2 + (z' : ℂ) ^ 2))) -
        (1 / (4 * (Real.pi : ℂ))) * ∫ t in (0 : ℝ)..x₁, f t) =
      ((laplaceDz'H x₂ y' z' - laplaceDz'H x₁ y' z' : ℝ) : ℂ) from by
    rw [hf_int x₂, hf_int x₁, laplaceDz'H_def x₂ y' z', laplaceDz'H_def x₁ y' z']
    push_cast; ring] at hsub

/-- Laplace $k \to 0$ limit of `exactDz'H` (Eq. `(H9)`):
$\lim_{k \to 0} \frac{\partial H}{\partial z'}(k; x, y', z') =
\frac{\partial H}{\partial z'}\big|_{\mathrm{Lap}}(x, y', z') -
\frac{\partial H}{\partial z'}\big|_{\mathrm{Lap}}(0, y', z')$ for $y'^2 + z'^2 \ne 0$. -/
theorem tendsto_exactDz'H_zero (x y' z' : ℝ) (hyz : y' ^ 2 + z' ^ 2 ≠ 0) :
    Tendsto (fun k : ℝ ↦ exactDz'H k x y' z') (nhdsWithin 0 {0}ᶜ)
      (nhds ((laplaceDz'H x y' z' - laplaceDz'H 0 y' z' : ℝ) : ℂ)) := by
  simpa [show ∀ k : ℝ, exactDz'H k 0 y' z' = 0 from fun k ↦ by rw [exactDz'H_def]; simp]
    using tendsto_exactDz'H_sub_zero 0 x y' z' hyz

private lemma tendsto_dy'H_g2_integral (x : ℝ) {y' z' : ℝ} (hyz : y' ^ 2 + z' ^ 2 ≠ 0) :
    Tendsto (fun k : ℝ ↦ ∫ t in (0 : ℝ)..x, dy'H_g2 k y' z' t) (nhdsWithin 0 {0}ᶜ)
      (nhds (-((integralI (-3) x (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℝ) : ℂ))) := by
  let f : ℝ → ℂ := fun t ↦ -(1 / (r3D t y' z' : ℂ) ^ 3)
  let bound : ℝ → ℝ := fun t ↦ 1 / r3D t y' z' ^ 2 + 1 / r3D t y' z' ^ 3
  have hbound_cont : Continuous bound := by
    have hr := continuous_r3D_x y' z'
    exact (continuous_const.div (hr.pow 2)
        (fun t ↦ pow_ne_zero 2 (r3D_ne_zero_of_hyz t hyz))).add
      (continuous_const.div (hr.pow 3)
        (fun t ↦ pow_ne_zero 3 (r3D_ne_zero_of_hyz t hyz)))
  have h_bound :
      ∀ᶠ k in nhdsWithin (0 : ℝ) ({0}ᶜ : Set ℝ), ∀ t : ℝ, ‖dy'H_g2 k y' z' t‖ ≤ bound t := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with k hk t
    have hk_abs : |k| ≤ 1 := (by simpa [Real.dist_eq] using hk : |k| < 1).le
    rw [dy'H_g2_def, norm_mul, norm_cexp_I_mul_real, mul_one]
    have hr := r3D_pos_of_hyz t hyz
    have h1 : ‖Complex.I * (k : ℂ) / (r3D t y' z' : ℂ) ^ 2‖ ≤ 1 / r3D t y' z' ^ 2 := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact div_le_div_of_nonneg_right hk_abs (sq_nonneg _)
    have h2 : ‖(1 : ℂ) / (r3D t y' z' : ℂ) ^ 3‖ = 1 / r3D t y' z' ^ 3 := by
      rw [norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (norm_sub_le _ _).trans (add_le_add h1 h2.le)
  have hint : Tendsto (fun k : ℝ ↦ ∫ t in (0 : ℝ)..x, dy'H_g2 k y' z' t)
      (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds (∫ t in (0 : ℝ)..x, f t)) :=
    tendsto_intervalIntegral_cont (F := fun k t ↦ dy'H_g2 k y' z' t) (f := f) bound x
      (fun k ↦ continuous_dy'H_g2 k hyz) h_bound hbound_cont (fun t ↦ by
        have hcont : Continuous (fun k : ℝ ↦ dy'H_g2 k y' z' t) := by
          simp only [dy'H_g2_def]; fun_prop
        simpa [dy'H_g2_def, f] using
          (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ))))
  have hf_int :
      (∫ t in (0 : ℝ)..x, f t) = -((integralI (-3) x (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℝ) : ℂ) := by
    have ha : Real.sqrt (y' ^ 2 + z' ^ 2) ≠ 0 := sqrt_hyz_ne_zero hyz
    have hfun : f = fun t : ℝ ↦ -((rAux t (Real.sqrt (y' ^ 2 + z' ^ 2)) ^ (-3 : ℤ) : ℝ) : ℂ) := by
      ext t; dsimp only [f]
      rw [← r3D_eq_rAux, show (-3 : ℤ) = -(3 : ℕ) from rfl, zpow_neg, zpow_natCast]
      push_cast; ring
    have hi0 : integralI (-3) 0 (Real.sqrt (y' ^ 2 + z' ^ 2)) = 0 := by
      rw [integralI_neg_three 0 ha]; simp
    rw [hfun, intervalIntegral.integral_neg, intervalIntegral.integral_ofReal,
      intervalIntegral_rAux_zpow (-3) 0 x ha, hi0, sub_zero]
  rwa [hf_int] at hint

/-- Laplace $k \to 0$ limit of `exactDy'2H` (Eq. `(H9)`):
$\lim_{k \to 0} \frac{\partial^2 H}{\partial y'^2}(k; x, y', z') =
-\frac{z' i_{-3}(x; \sqrt{y'^2 + z'^2})}{4\pi}$. -/
theorem tendsto_exactDy'2H_zero (x y' z' : ℝ) :
    Tendsto (fun k : ℝ ↦ exactDy'2H k x y' z') (nhdsWithin 0 {0}ᶜ)
      (nhds (laplaceDy'2H x y' z' : ℂ)) := by
  by_cases hz : z' = 0
  · subst hz
    simp only [exactDy'2H_zero_z, laplaceDy'2H_def, zero_mul, neg_zero, zero_div,
      Complex.ofReal_zero]
    exact tendsto_const_nhds
  · have hyz := hyz_of_z_ne_zero y' hz
    have hk2 : Tendsto (fun k : ℝ ↦ -(k : ℂ) ^ 2) (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds 0) := by
      have hcont : Continuous (fun k : ℝ ↦ -(k : ℂ) ^ 2) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    have h1 := hk2.mul (tendsto_exactPrimitiveH_zero x y' z'); rw [zero_mul] at h1
    have htot :=
      h1.add ((tendsto_dy'H_g2_integral x hyz).const_mul ((z' : ℂ) / (4 * (Real.pi : ℂ))))
    rw [show (fun k : ℝ ↦ -(k : ℂ) ^ 2 * exactPrimitiveH k x y' z' +
        ((z' : ℂ) / (4 * (Real.pi : ℂ))) * ∫ t in (0 : ℝ)..x, dy'H_g2 k y' z' t) =
      fun k ↦ exactDy'2H k x y' z' from funext (fun k ↦ (exactDy'2H_def k x y' z').symm),
      show 0 + ((z' : ℂ) / (4 * (Real.pi : ℂ))) *
        (-((integralI (-3) x (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℝ) : ℂ)) =
      (laplaceDy'2H x y' z' : ℂ) from by rw [laplaceDy'2H_def]; push_cast; ring] at htot
    exact htot

/-- Laplace $k \to 0$ limit of `exactDz'y'H` (Eq. `(H9)`):
$\lim_{k \to 0} \frac{\partial^2 H}{\partial z' \partial y'}(k; x, y', z') =
\frac{x}{4\pi(x^2 + z'^2)}\left(\frac{y'}{r} - 1\right) +
\frac{y' i_{-3}(x; \sqrt{y'^2 + z'^2})}{4\pi}$ for $y'^2 + z'^2 \ne 0$. -/
theorem tendsto_exactDz'y'H_zero (x y' z' : ℝ) (hyz : y' ^ 2 + z' ^ 2 ≠ 0) :
    Tendsto (fun k : ℝ ↦ exactDz'y'H k x y' z') (nhdsWithin 0 {0}ᶜ)
      (nhds (laplaceDz'y'H x y' z' : ℂ)) := by
  have htot := ((tendsto_auxP_zero x y' z').const_mul (x : ℂ)).sub
    ((tendsto_dy'H_g2_integral x hyz).const_mul ((y' : ℂ) / (4 * (Real.pi : ℂ))))
  rw [show (fun k : ℝ ↦ (x : ℂ) * auxP k x y' z' -
      ((y' : ℂ) / (4 * (Real.pi : ℂ))) * ∫ t in (0 : ℝ)..x, dy'H_g2 k y' z' t) =
    fun k ↦ exactDz'y'H k x y' z' from funext (fun k ↦ (exactDz'y'H_def k x y' z').symm),
    show (x : ℂ) * ((1 / (4 * (Real.pi : ℂ))) * (1 / ((x : ℂ) ^ 2 + (z' : ℂ) ^ 2)) *
      ((y' : ℂ) / (r3D x y' z' : ℂ) - 1)) -
      ((y' : ℂ) / (4 * (Real.pi : ℂ))) *
        (-((integralI (-3) x (Real.sqrt (y' ^ 2 + z' ^ 2)) : ℝ) : ℂ)) =
    (laplaceDz'y'H x y' z' : ℂ) from by rw [laplaceDz'y'H_def]; push_cast; ring] at htot
  exact htot

end Papers.arxiv_2103_17196
