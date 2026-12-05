module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqing Kou, Aurelio Hurtado-de-Mendoza,
   Saumitra Joshi, Soledad Le Clainche, Esteban Ferrer, "Eigensolution analysis of immersed
   boundary method based on volume penalization: applications to high-order schemes",
   arXiv:2107.10155 (v1), https://arxiv.org/abs/2107.10155, DOI:
   https://doi.org/10.1016/j.jcp.2021.110817. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.StreamVorticity
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Viscous Volume Penalization and Two-Dimensional Navier–Stokes Cylinder Benchmark

Formalization of Sections 4.2–4.3 of Jiaqing Kou, Aurelio Hurtado-de-Mendoza, Saumitra Joshi,
Soledad Le Clainche, and Esteban Ferrer, *Eigensolution analysis of immersed boundary method based
on volume penalization: applications to high-order schemes* (`arXiv:2107.10155v1`,
`ms.tex`, lines 537–721).

## Main declarations

All declarations live in `namespace Papers.arxiv_2107_10155`:

* **Viscous volume-penalized 1D advection**: `viscousPenalizedAdvectionResidual`,
  `dampedViscousSolidWave`, `viscousPenalizedAdvectionResidual_dampedViscousSolidWave`,
  `norm_dampedViscousSolidWave`, `norm_dampedViscousSolidWave_lt_inviscid`,
  `norm_dampedViscousSolidWave_lt_one`, `logDeriv_dampedViscousSolidWave_time`.
* **Discrete mean squared error**: `discreteMSE`, `discreteMSE_nonneg`, `discreteMSE_eq_zero_iff`,
  `discreteMSE_zero_exact`, `discreteMSE_triangle_le`.
* **Two-dimensional compressible Navier–Stokes IBM source terms and Fourier symbols**:
  `nsMomentumSource`, `nsEnergySource`, `nsMomentumSource_zero_at_wall`,
  `nsEnergySource_nonpos_of_zero_wall`, `anisotropicViscositySymbol`, `isotropicLaplacianSymbol`,
  `curriedPartialXX_add_curriedPartialXY_planeWave`,
  `curriedPartialXX_add_curriedPartialYX_planeWave`, `curriedLaplacian2D_planeWave`,
  `anisotropicViscositySymbol_pos_witness`, `nsMomentumSource_planeWave_pos_witness`,
  `isotropicLaplacianSymbol_nonpos`.
* **Two-dimensional solid ratio, viscosity scaling laws, and circular cylinder benchmark**:
  `solidRatio2D`, `viscosityScalingPredictor`, `cylinderDomain2D`, `cylinderSolid2D`,
  `solidRatio2D_nonneg`, `solidRatio2D_le_one`, `cylinderSolid2D_subset_cylinderDomain2D`,
  `volume_real_cylinderDomain2D`, `volume_real_cylinderSolid2D`, `solidRatio2D_cylinder`,
  `solidRatio2D_cylinder_bounds`, `viscosityScalingPredictor_cylinder_eq`,
  `viscosityScalingPredictor_cylinder_bounds`, `viscosityScalingPredictor_inversion`,
  `viscosityScalingPredictor_p4_lt_p23`.

## Source correspondence

* Section 4.2, Eq. (25) (lines 537–542): `viscousPenalizedAdvectionResidual`,
  `dampedViscousSolidWave`, `viscousPenalizedAdvectionResidual_dampedViscousSolidWave`,
  `norm_dampedViscousSolidWave`, `norm_dampedViscousSolidWave_lt_inviscid`,
  `norm_dampedViscousSolidWave_lt_one`, `logDeriv_dampedViscousSolidWave_time`.
* Section 4.2, Eq. (26) (lines 637–641): `discreteMSE`, `discreteMSE_nonneg`,
  `discreteMSE_eq_zero_iff`, `discreteMSE_zero_exact`, `discreteMSE_triangle_le`.
* Section 4.2, empirical viscosity scaling laws (line 660): `viscosityScalingPredictor`,
  `viscosityScalingPredictor_inversion`, `viscosityScalingPredictor_p4_lt_p23`.
* Section 4.3, Eq. (27) (``, lines 662–675): `nsMomentumSource`,
  `nsMomentumSource_zero_at_wall`, `anisotropicViscositySymbol`, `isotropicLaplacianSymbol`,
  `curriedPartialXX_add_curriedPartialXY_planeWave`,
  `curriedPartialXX_add_curriedPartialYX_planeWave`, `curriedLaplacian2D_planeWave`,
  `anisotropicViscositySymbol_pos_witness`, `nsMomentumSource_planeWave_pos_witness`,
  `isotropicLaplacianSymbol_nonpos`.
* Section 4.3, Eq. (28) (``, lines 676–683): `nsEnergySource`,
  `nsEnergySource_nonpos_of_zero_wall`.
* Section 4.3, Eq. (29) (``, lines 684–721): `solidRatio2D`, `cylinderDomain2D`,
  `cylinderSolid2D`, `solidRatio2D_nonneg`, `solidRatio2D_le_one`,
  `cylinderSolid2D_subset_cylinderDomain2D`, `volume_real_cylinderDomain2D`,
  `volume_real_cylinderSolid2D`, `solidRatio2D_cylinder`, `solidRatio2D_cylinder_bounds`,
  `viscosityScalingPredictor_cylinder_eq`, `viscosityScalingPredictor_cylinder_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_10155

/-! ### Viscous Volume-Penalized 1D Advection -/

section ViscousAdvection

/-- Residual of the one-dimensional viscous volume-penalized advection equation
$\partial_t u + c\,\partial_x u + (\chi/\eta)\,u - \chi\,\eta_v\,\partial_{xx} u$ evaluated at
$(x, t) \in \mathbb{R}^2$. -/
noncomputable def viscousPenalizedAdvectionResidual
    (c η ηv : ℝ) (χ : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun t' ↦ u x t') t + (c : ℂ) * deriv (fun x' ↦ u x' t) x +
    ((χ x t / η : ℝ) : ℂ) * u x t -
    ((χ x t * ηv : ℝ) : ℂ) * deriv (fun x' ↦ deriv (fun s ↦ u s t) x') x

/-- Function-level unfolding of `viscousPenalizedAdvectionResidual`. -/
theorem viscousPenalizedAdvectionResidual_def
    (c η ηv : ℝ) (χ : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℂ) :
    viscousPenalizedAdvectionResidual c η ηv χ u = fun x t ↦
      deriv (fun t' ↦ u x t') t + (c : ℂ) * deriv (fun x' ↦ u x' t) x +
        ((χ x t / η : ℝ) : ℂ) * u x t -
        ((χ x t * ηv : ℝ) : ℂ) * deriv (fun x' ↦ deriv (fun s ↦ u s t) x') x :=
  rfl

/-- Pointwise evaluation of `viscousPenalizedAdvectionResidual`. -/
@[simp, grind =]
theorem viscousPenalizedAdvectionResidual_apply
    (c η ηv : ℝ) (χ : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    viscousPenalizedAdvectionResidual c η ηv χ u x t =
      deriv (fun t' ↦ u x t') t + (c : ℂ) * deriv (fun x' ↦ u x' t) x +
        ((χ x t / η : ℝ) : ℂ) * u x t -
        ((χ x t * ηv : ℝ) : ℂ) * deriv (fun x' ↦ deriv (fun s ↦ u s t) x') x :=
  rfl

/-- Exact damped Fourier plane-wave solution inside the penalized viscous solid region:
$\exp\bigl(i (k x - (c k - i (\eta^{-1} + \eta_v k^2)) t)\bigr)$. -/
noncomputable def dampedViscousSolidWave (k c η ηv x t : ℝ) : ℂ :=
  Complex.exp
    (Complex.I *
      ((k : ℂ) * x - ((c * k : ℂ) - Complex.I * ((η⁻¹ + ηv * k ^ 2 : ℝ) : ℂ)) * t))

/-- Function-level unfolding of `dampedViscousSolidWave`. -/
theorem dampedViscousSolidWave_def (k c η ηv : ℝ) :
    dampedViscousSolidWave k c η ηv = fun x t : ℝ ↦
      Complex.exp
        (Complex.I *
          ((k : ℂ) * x - ((c * k : ℂ) - Complex.I * ((η⁻¹ + ηv * k ^ 2 : ℝ) : ℂ)) * t)) :=
  rfl

/-- Pointwise evaluation of `dampedViscousSolidWave`. -/
@[simp, grind =]
theorem dampedViscousSolidWave_apply (k c η ηv x t : ℝ) :
    dampedViscousSolidWave k c η ηv x t =
      Complex.exp
        (Complex.I *
          ((k : ℂ) * x - ((c * k : ℂ) - Complex.I * ((η⁻¹ + ηv * k ^ 2 : ℝ) : ℂ)) * t)) :=
  rfl

private lemma hasDerivAt_dampedViscousSolidWave_time (k c η ηv x t : ℝ) :
    HasDerivAt (fun t' ↦ dampedViscousSolidWave k c η ηv x t')
      (dampedViscousSolidWave k c η ηv x t *
        (-(Complex.I * ((c * k : ℂ) - Complex.I * ((η⁻¹ + ηv * k ^ 2 : ℝ) : ℂ))))) t := by
  have harg :
      HasDerivAt
        (fun t' : ℝ ↦
          Complex.I *
            ((k : ℂ) * x -
              ((c * k : ℂ) - Complex.I * ((η⁻¹ + ηv * k ^ 2 : ℝ) : ℂ)) * (t' : ℂ)))
        (-(Complex.I * ((c * k : ℂ) - Complex.I * ((η⁻¹ + ηv * k ^ 2 : ℝ) : ℂ)))) t := by
    have ht := (hasDerivAt_id t).ofReal_comp
    have hmul := ht.const_mul ((c * k : ℂ) - Complex.I * ((η⁻¹ + ηv * k ^ 2 : ℝ) : ℂ))
    have hsub := (hasDerivAt_const t ((k : ℂ) * x)).sub hmul
    exact (hsub.const_mul Complex.I).congr_deriv
      (by simp only [Complex.ofReal_one, mul_one, zero_sub]; ring)
  simpa [dampedViscousSolidWave_apply] using harg.cexp

private lemma hasDerivAt_dampedViscousSolidWave_space (k c η ηv x t : ℝ) :
    HasDerivAt (fun x' ↦ dampedViscousSolidWave k c η ηv x' t)
      (dampedViscousSolidWave k c η ηv x t * (Complex.I * k)) x := by
  have harg :
      HasDerivAt
        (fun x' : ℝ ↦
          Complex.I *
            ((k : ℂ) * (x' : ℂ) -
              ((c * k : ℂ) - Complex.I * ((η⁻¹ + ηv * k ^ 2 : ℝ) : ℂ)) * t))
        (Complex.I * k) x := by
    have hx := (hasDerivAt_id x).ofReal_comp
    have hmul := hx.const_mul (k : ℂ)
    have hsub := hmul.sub_const
      (((c * k : ℂ) - Complex.I * ((η⁻¹ + ηv * k ^ 2 : ℝ) : ℂ)) * t)
    simpa [mul_one] using hsub.const_mul Complex.I
  simpa [dampedViscousSolidWave_apply] using harg.cexp

/-- Inside the solid mask $\chi(x, t) = 1$ with $\eta \neq 0$, `dampedViscousSolidWave` satisfies
the viscous volume-penalized advection equation with zero residual. -/
theorem viscousPenalizedAdvectionResidual_dampedViscousSolidWave
    {c η ηv : ℝ} (hη : η ≠ 0) {χ : ℝ → ℝ → ℝ} {k x t : ℝ} (hχ : χ x t = 1) :
    viscousPenalizedAdvectionResidual c η ηv χ (dampedViscousSolidWave k c η ηv) x t = 0 := by
  have ht :
      deriv (fun t' ↦ dampedViscousSolidWave k c η ηv x t') t =
        dampedViscousSolidWave k c η ηv x t *
          (-(Complex.I * ((c * k : ℂ) - Complex.I * ((η⁻¹ + ηv * k ^ 2 : ℝ) : ℂ)))) :=
    (hasDerivAt_dampedViscousSolidWave_time k c η ηv x t).deriv
  have hx :
      deriv (fun x' ↦ dampedViscousSolidWave k c η ηv x' t) x =
        dampedViscousSolidWave k c η ηv x t * (Complex.I * k) :=
    (hasDerivAt_dampedViscousSolidWave_space k c η ηv x t).deriv
  have hxx :
      deriv (fun x' ↦ deriv (fun s ↦ dampedViscousSolidWave k c η ηv s t) x') x =
        dampedViscousSolidWave k c η ηv x t * (Complex.I * k) * (Complex.I * k) := by
    have hfn :
        (fun x' ↦ deriv (fun s ↦ dampedViscousSolidWave k c η ηv s t) x') =
          fun x' ↦ dampedViscousSolidWave k c η ηv x' t * (Complex.I * k) := by
      ext x'
      exact (hasDerivAt_dampedViscousSolidWave_space k c η ηv x' t).deriv
    rw [hfn]
    exact ((hasDerivAt_dampedViscousSolidWave_space k c η ηv x t).mul_const (Complex.I * k)).deriv
  have hmul :
      (η : ℂ) *
          viscousPenalizedAdvectionResidual c η ηv χ (dampedViscousSolidWave k c η ηv) x t =
        0 := by
    rw [viscousPenalizedAdvectionResidual_apply, hχ, ht, hx, hxx]
    have hη_div : (η : ℂ) * ((1 / η : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hη, Complex.ofReal_one]
    have hη_inv :
        (η : ℂ) * ((η⁻¹ + ηv * k ^ 2 : ℝ) : ℂ) = 1 + (η : ℂ) * ((ηv * k ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, mul_add, mul_inv_cancel₀ hη, Complex.ofReal_add,
        Complex.ofReal_one, Complex.ofReal_mul]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc
      (η : ℂ) *
          (dampedViscousSolidWave k c η ηv x t *
              (-(Complex.I * ((c * k : ℂ) - Complex.I * ((η⁻¹ + ηv * k ^ 2 : ℝ) : ℂ)))) +
            (c : ℂ) * (dampedViscousSolidWave k c η ηv x t * (Complex.I * k)) +
            ((1 / η : ℝ) : ℂ) * dampedViscousSolidWave k c η ηv x t -
            ((1 * ηv : ℝ) : ℂ) *
              (dampedViscousSolidWave k c η ηv x t * (Complex.I * k) * (Complex.I * k)))
        = dampedViscousSolidWave k c η ηv x t *
            (-Complex.I * (c * k : ℂ) * η +
              Complex.I ^ 2 * ((η : ℂ) * ((η⁻¹ + ηv * k ^ 2 : ℝ) : ℂ)) +
              (c : ℂ) * (Complex.I * k) * η +
              ((η : ℂ) * ((1 / η : ℝ) : ℂ)) -
              (η : ℂ) * ((1 * ηv : ℝ) : ℂ) * (Complex.I ^ 2 * k ^ 2)) := by ring
      _ = dampedViscousSolidWave k c η ηv x t *
            (-Complex.I * (c * k : ℂ) * η - (1 + (η : ℂ) * ((ηv * k ^ 2 : ℝ) : ℂ)) +
              (c : ℂ) * (Complex.I * k) * η + 1 +
              (η : ℂ) * ((ηv * k ^ 2 : ℝ) : ℂ)) := by
          rw [hI2, hη_inv, hη_div]
          simp only [one_mul, Complex.ofReal_mul, Complex.ofReal_pow]
          ring
      _ = 0 := by ring
  exact (mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr hη)

/-- The temporal logarithmic derivative of `dampedViscousSolidWave` equals the constant
complex growth rate $-(\eta^{-1} + \eta_v k^2) - i c k$. -/
theorem logDeriv_dampedViscousSolidWave_time (k c η ηv x t : ℝ) :
    logDeriv (fun t' ↦ dampedViscousSolidWave k c η ηv x t') t =
      -((η⁻¹ + ηv * k ^ 2 : ℝ) : ℂ) - Complex.I * (c * k : ℂ) := by
  rw [logDeriv_apply, (hasDerivAt_dampedViscousSolidWave_time k c η ηv x t).deriv]
  have hne : dampedViscousSolidWave k c η ηv x t ≠ 0 := by
    rw [dampedViscousSolidWave_apply]
    exact Complex.exp_ne_zero _
  rw [mul_div_cancel_left₀ _ hne]
  ring_nf
  rw [show Complex.I ^ 2 = -1 by exact Complex.I_sq]
  ring

/-- Modulus of `dampedViscousSolidWave`:
$\|u(x, t)\| = \exp\bigl(-(\eta^{-1} + \eta_v k^2) t\bigr)$. -/
theorem norm_dampedViscousSolidWave (k c η ηv x t : ℝ) :
    ‖dampedViscousSolidWave k c η ηv x t‖ = Real.exp (-(η⁻¹ + ηv * k ^ 2) * t) := by
  rw [dampedViscousSolidWave_apply, Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_sub, mul_zero, sub_zero,
    Complex.mul_im]
  ring

/-- For positive artificial viscosity $\eta_v > 0$, nonzero wavenumber $k \neq 0$, and positive
time $t > 0$, the viscous solid wave decays strictly faster than the inviscid ($\eta_v = 0$)
penalized wave. -/
theorem norm_dampedViscousSolidWave_lt_inviscid
    {k c η ηv x t : ℝ} (hηv : 0 < ηv) (hk : k ≠ 0) (ht : 0 < t) :
    ‖dampedViscousSolidWave k c η ηv x t‖ < ‖dampedViscousSolidWave k c η 0 x t‖ := by
  rw [norm_dampedViscousSolidWave, norm_dampedViscousSolidWave]
  apply Real.exp_lt_exp.mpr
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hdamp : 0 < ηv * k ^ 2 := mul_pos hηv hk2
  nlinarith

/-- For positive penalization $\eta > 0$, nonnegative artificial viscosity $\eta_v \ge 0$, and
positive time $t > 0$, the damped solid wave has modulus strictly less than $1$. -/
theorem norm_dampedViscousSolidWave_lt_one
    {k c η ηv x t : ℝ} (hη : 0 < η) (hηv : 0 ≤ ηv) (ht : 0 < t) :
    ‖dampedViscousSolidWave k c η ηv x t‖ < 1 := by
  rw [norm_dampedViscousSolidWave, Real.exp_lt_one_iff]
  have hpos : 0 < η⁻¹ + ηv * k ^ 2 := add_pos_of_pos_of_nonneg (inv_pos.mpr hη) (by positivity)
  nlinarith

end ViscousAdvection

/-! ### Discrete Mean Squared Error -/

section DiscreteMSE

/-- Discrete root-mean-square error of `u` against `uExact` across `L` sample points `pts`:
$\sqrt{\frac{1}{L}\sum_{i=1}^L (u(x_i) - u^{\mathrm{exact}}(x_i))^2}$. -/
noncomputable def discreteMSE {L : ℕ} (u uExact : ℝ → ℝ) (pts : Fin L → ℝ) : ℝ :=
  Real.sqrt ((∑ i : Fin L, (u (pts i) - uExact (pts i)) ^ 2) / L)

/-- Function-level unfolding of `discreteMSE`. -/
theorem discreteMSE_def {L : ℕ} (u uExact : ℝ → ℝ) :
    discreteMSE u uExact =
      fun pts : Fin L → ℝ ↦ Real.sqrt ((∑ i : Fin L, (u (pts i) - uExact (pts i)) ^ 2) / L) :=
  rfl

/-- Pointwise evaluation of `discreteMSE`. -/
@[simp, grind =]
theorem discreteMSE_apply {L : ℕ} (u uExact : ℝ → ℝ) (pts : Fin L → ℝ) :
    discreteMSE u uExact pts = Real.sqrt ((∑ i : Fin L, (u (pts i) - uExact (pts i)) ^ 2) / L) :=
  rfl

/-- `discreteMSE` is always nonnegative. -/
theorem discreteMSE_nonneg {L : ℕ} (u uExact : ℝ → ℝ) (pts : Fin L → ℝ) :
    0 ≤ discreteMSE u uExact pts :=
  Real.sqrt_nonneg _

/-- For `0 < L`, `discreteMSE u uExact pts = 0` holds if and only if `u` and `uExact` agree at
every sample point `pts i`. -/
theorem discreteMSE_eq_zero_iff {L : ℕ} (hL : 0 < L) (u uExact : ℝ → ℝ) (pts : Fin L → ℝ) :
    discreteMSE u uExact pts = 0 ↔ ∀ i : Fin L, u (pts i) = uExact (pts i) := by
  rw [discreteMSE_apply]
  have hsum : 0 ≤ ∑ i : Fin L, (u (pts i) - uExact (pts i)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [Real.sqrt_eq_zero (div_nonneg hsum hLpos.le), div_eq_zero_iff, or_iff_left hLpos.ne']
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [sub_eq_zero]

/-- Specialization of `discreteMSE` to a zero target solution `uExact = 0`. -/
theorem discreteMSE_zero_exact {L : ℕ} (u : ℝ → ℝ) (pts : Fin L → ℝ) :
    discreteMSE u 0 pts = Real.sqrt ((∑ i : Fin L, u (pts i) ^ 2) / L) := by
  simp [discreteMSE_apply]

/-- Triangle inequality for `discreteMSE`: for any functions `u, v, w : ℝ → ℝ` and sample points
`pts`, `discreteMSE u w pts ≤ discreteMSE u v pts + discreteMSE v w pts`. -/
theorem discreteMSE_triangle_le {L : ℕ} (u v w : ℝ → ℝ) (pts : Fin L → ℝ) :
    discreteMSE u w pts ≤ discreteMSE u v pts + discreteMSE v w pts := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [discreteMSE_apply]
  rw [discreteMSE_apply, discreteMSE_apply, discreteMSE_apply]
  set a : Fin L → ℝ := fun i ↦ u (pts i) - v (pts i)
  set b : Fin L → ℝ := fun i ↦ v (pts i) - w (pts i)
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hsumA : 0 ≤ ∑ i : Fin L, a i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsumB : 0 ≤ ∑ i : Fin L, b i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs :
      (∑ i : Fin L, a i * b i) ^ 2 ≤ (∑ i : Fin L, a i ^ 2) * (∑ i : Fin L, b i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hdot :
      ∑ i : Fin L, a i * b i ≤ Real.sqrt ((∑ i : Fin L, a i ^ 2) * (∑ i : Fin L, b i ^ 2)) :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt hcs)
  have hsq :
      (∑ i : Fin L, (u (pts i) - w (pts i)) ^ 2) / L ≤
        (Real.sqrt ((∑ i : Fin L, a i ^ 2) / L) + Real.sqrt ((∑ i : Fin L, b i ^ 2) / L)) ^ 2 := by
    have heq :
        ∑ i : Fin L, (u (pts i) - w (pts i)) ^ 2 =
          ∑ i : Fin L, a i ^ 2 + 2 * ∑ i : Fin L, a i * b i + ∑ i : Fin L, b i ^ 2 := by
      have hterm :
          ∀ i : Fin L, (u (pts i) - w (pts i)) ^ 2 = a i ^ 2 + 2 * (a i * b i) + b i ^ 2 := by
        intro i
        dsimp [a, b]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.mul_sum]
    have hsqrtMul :
        Real.sqrt ((∑ i : Fin L, a i ^ 2) / L) * Real.sqrt ((∑ i : Fin L, b i ^ 2) / L) =
          Real.sqrt ((∑ i : Fin L, a i ^ 2) * (∑ i : Fin L, b i ^ 2)) / L := by
      rw [← Real.sqrt_mul (div_nonneg hsumA hLpos.le), div_mul_div_comm, ← sq,
        Real.sqrt_div (mul_nonneg hsumA hsumB), Real.sqrt_sq hLpos.le]
    rw [add_sq, Real.sq_sqrt (div_nonneg hsumA hLpos.le),
      Real.sq_sqrt (div_nonneg hsumB hLpos.le), heq]
    have hdiv :
        (∑ i : Fin L, a i ^ 2 + 2 * ∑ i : Fin L, a i * b i + ∑ i : Fin L, b i ^ 2) / L ≤
          (∑ i : Fin L, a i ^ 2) / L +
            2 * (Real.sqrt ((∑ i : Fin L, a i ^ 2) * (∑ i : Fin L, b i ^ 2)) / L) +
            (∑ i : Fin L, b i ^ 2) / L := by
      rw [add_div, add_div, mul_div_assoc]
      gcongr
    linarith [hsqrtMul]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

end DiscreteMSE

/-! ### 2D Navier–Stokes IBM Source Terms and Fourier Symbols -/

section NavierStokesIBM

/-- Viscous volume-penalization momentum source term $\bm{S}_1$ for the two-dimensional
compressible Navier–Stokes equations:
$$\bigl(\tfrac{\chi}{\eta}(\rho u_s - \rho u)
+ \rho \chi \eta_v (\partial_{xx} u + \partial_{xy} u),\;
\tfrac{\chi}{\eta}(\rho v_s - \rho v)
+ \rho \chi \eta_v (\partial_{xx} v + \partial_{yx} v)\bigr).$$ -/
noncomputable def nsMomentumSource
    (χ η ηv ρ : ℝ) (u v : ℝ → ℝ → ℝ) (u_s v_s x y : ℝ) : ℝ × ℝ :=
  ((χ / η) * (ρ * u_s - ρ * u x y) +
    ρ * χ * ηv * (curriedPartialXX u x y + curriedPartialXY u x y),
   (χ / η) * (ρ * v_s - ρ * v x y) +
    ρ * χ * ηv * (curriedPartialXX v x y + curriedPartialYX v x y))

/-- Function-level unfolding of `nsMomentumSource`. -/
theorem nsMomentumSource_def (χ η ηv ρ : ℝ) (u v : ℝ → ℝ → ℝ) (u_s v_s : ℝ) :
    nsMomentumSource χ η ηv ρ u v u_s v_s = fun x y ↦
      ((χ / η) * (ρ * u_s - ρ * u x y) +
        ρ * χ * ηv * (curriedPartialXX u x y + curriedPartialXY u x y),
       (χ / η) * (ρ * v_s - ρ * v x y) +
        ρ * χ * ηv * (curriedPartialXX v x y + curriedPartialYX v x y)) :=
  rfl

/-- Pointwise evaluation of `nsMomentumSource`. -/
@[simp, grind =]
theorem nsMomentumSource_apply
    (χ η ηv ρ : ℝ) (u v : ℝ → ℝ → ℝ) (u_s v_s x y : ℝ) :
    nsMomentumSource χ η ηv ρ u v u_s v_s x y =
      ((χ / η) * (ρ * u_s - ρ * u x y) +
        ρ * χ * ηv * (curriedPartialXX u x y + curriedPartialXY u x y),
       (χ / η) * (ρ * v_s - ρ * v x y) +
        ρ * χ * ηv * (curriedPartialXX v x y + curriedPartialYX v x y)) :=
  rfl

/-- Volume-penalization energy source term $S_2$:
$\frac{\chi}{\eta}\bigl(\frac{\rho}{2}(u_s^2 + v_s^2) - \frac{\rho}{2}(u^2 + v^2)\bigr)$. -/
noncomputable def nsEnergySource (χ η ρ u v u_s v_s : ℝ) : ℝ :=
  (χ / η) * ((ρ / 2) * (u_s ^ 2 + v_s ^ 2) - (ρ / 2) * (u ^ 2 + v ^ 2))

/-- Function-level unfolding of `nsEnergySource`. -/
theorem nsEnergySource_def (χ η ρ u v : ℝ) :
    nsEnergySource χ η ρ u v = fun u_s v_s ↦
      (χ / η) * ((ρ / 2) * (u_s ^ 2 + v_s ^ 2) - (ρ / 2) * (u ^ 2 + v ^ 2)) :=
  rfl

/-- Pointwise evaluation of `nsEnergySource`. -/
@[simp, grind =]
theorem nsEnergySource_apply (χ η ρ u v u_s v_s : ℝ) :
    nsEnergySource χ η ρ u v u_s v_s =
      (χ / η) * ((ρ / 2) * (u_s ^ 2 + v_s ^ 2) - (ρ / 2) * (u ^ 2 + v ^ 2)) :=
  rfl

/-- When the velocity fields vanish identically and the target solid velocity is zero,
`nsMomentumSource` vanishes identically. -/
theorem nsMomentumSource_zero_at_wall (χ η ηv ρ x y : ℝ) :
    nsMomentumSource χ η ηv ρ (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0 x y = (0, 0) := by
  simp [nsMomentumSource_apply]

/-- For a stationary no-slip wall ($u_s = v_s = 0$) with nonnegative mask $\chi \ge 0$, positive
penalization $\eta > 0$, and nonnegative density $\rho \ge 0$, the energy source `nsEnergySource`
is nonpositive. -/
theorem nsEnergySource_nonpos_of_zero_wall {χ η ρ u v : ℝ}
    (hχ : 0 ≤ χ) (hη : 0 < η) (hρ : 0 ≤ ρ) :
    nsEnergySource χ η ρ u v 0 0 ≤ 0 := by
  rw [nsEnergySource_apply]
  have h1 : 0 ≤ χ / η := div_nonneg hχ hη.le
  have h2 : (ρ / 2) * ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) - (ρ / 2) * (u ^ 2 + v ^ 2) ≤ 0 := by
    have hke : 0 ≤ (ρ / 2) * (u ^ 2 + v ^ 2) := by positivity
    linarith
  exact mul_nonpos_of_nonneg_of_nonpos h1 h2

/-- Fourier symbol $-(\xi^2 + \xi\eta)$ of the anisotropic second-order operator
$\partial_{xx} + \partial_{xy}$ (and $\partial_{xx} + \partial_{yx}$) appearing in the viscous
momentum source term. -/
noncomputable def anisotropicViscositySymbol (ξ η : ℝ) : ℝ := -(ξ ^ 2 + ξ * η)

/-- Function-level unfolding of `anisotropicViscositySymbol`. -/
theorem anisotropicViscositySymbol_def :
    anisotropicViscositySymbol = fun ξ η ↦ -(ξ ^ 2 + ξ * η) :=
  rfl

/-- Pointwise evaluation of `anisotropicViscositySymbol`. -/
@[simp, grind =]
theorem anisotropicViscositySymbol_apply (ξ η : ℝ) :
    anisotropicViscositySymbol ξ η = -(ξ ^ 2 + ξ * η) :=
  rfl

/-- Fourier symbol $-(\xi^2 + \eta^2)$ of the isotropic two-dimensional Laplacian
$\Delta = \partial_{xx} + \partial_{yy}$. -/
noncomputable def isotropicLaplacianSymbol (ξ η : ℝ) : ℝ := -(ξ ^ 2 + η ^ 2)

/-- Function-level unfolding of `isotropicLaplacianSymbol`. -/
theorem isotropicLaplacianSymbol_def :
    isotropicLaplacianSymbol = fun ξ η ↦ -(ξ ^ 2 + η ^ 2) :=
  rfl

/-- Pointwise evaluation of `isotropicLaplacianSymbol`. -/
@[simp, grind =]
theorem isotropicLaplacianSymbol_apply (ξ η : ℝ) :
    isotropicLaplacianSymbol ξ η = -(ξ ^ 2 + η ^ 2) :=
  rfl

private lemma curriedPartialX_cos_planeWave (ξ η x y : ℝ) :
    curriedPartialX (fun x' y' ↦ Real.cos (ξ * x' + η * y')) x y =
      -ξ * Real.sin (ξ * x + η * y) := by
  apply curriedPartialX_eq_of_hasDerivAt
  have harg : HasDerivAt (fun x' ↦ ξ * x' + η * y) ξ x := by
    simpa [mul_one, add_zero] using ((hasDerivAt_id x).const_mul ξ).add_const (η * y)
  simpa [mul_comm, neg_mul] using harg.cos

private lemma curriedPartialY_cos_planeWave (ξ η x y : ℝ) :
    curriedPartialY (fun x' y' ↦ Real.cos (ξ * x' + η * y')) x y =
      -η * Real.sin (ξ * x + η * y) := by
  apply curriedPartialY_eq_of_hasDerivAt
  have harg : HasDerivAt (fun y' ↦ ξ * x + η * y') η y := by
    simpa [mul_one, zero_add] using ((hasDerivAt_id y).const_mul η).const_add (ξ * x)
  simpa [mul_comm, neg_mul] using harg.cos

private lemma curriedPartialXX_cos_planeWave (ξ η x y : ℝ) :
    curriedPartialXX (fun x' y' ↦ Real.cos (ξ * x' + η * y')) x y =
      -(ξ ^ 2) * Real.cos (ξ * x + η * y) := by
  rw [← curriedPartialX_curriedPartialX]
  apply curriedPartialX_eq_of_hasDerivAt
  have hfn :
      (fun x' ↦ curriedPartialX (fun s t ↦ Real.cos (ξ * s + η * t)) x' y) =
        fun x' ↦ -ξ * Real.sin (ξ * x' + η * y) := by
    ext x'
    exact curriedPartialX_cos_planeWave ξ η x' y
  have harg : HasDerivAt (fun x' ↦ ξ * x' + η * y) ξ x := by
    simpa [mul_one, add_zero] using ((hasDerivAt_id x).const_mul ξ).add_const (η * y)
  have hd : HasDerivAt (fun x' ↦ -ξ * Real.sin (ξ * x' + η * y))
      (-(ξ ^ 2) * Real.cos (ξ * x + η * y)) x := by
    convert (harg.sin).const_mul (-ξ) using 1
    ring
  exact hfn ▸ hd

private lemma curriedPartialXY_cos_planeWave (ξ η x y : ℝ) :
    curriedPartialXY (fun x' y' ↦ Real.cos (ξ * x' + η * y')) x y =
      -(ξ * η) * Real.cos (ξ * x + η * y) := by
  rw [← curriedPartialX_curriedPartialY]
  apply curriedPartialX_eq_of_hasDerivAt
  have hfn :
      (fun x' ↦ curriedPartialY (fun s t ↦ Real.cos (ξ * s + η * t)) x' y) =
        fun x' ↦ -η * Real.sin (ξ * x' + η * y) := by
    ext x'
    exact curriedPartialY_cos_planeWave ξ η x' y
  have harg : HasDerivAt (fun x' ↦ ξ * x' + η * y) ξ x := by
    simpa [mul_one, add_zero] using ((hasDerivAt_id x).const_mul ξ).add_const (η * y)
  have hd : HasDerivAt (fun x' ↦ -η * Real.sin (ξ * x' + η * y))
      (-(ξ * η) * Real.cos (ξ * x + η * y)) x := by
    convert (harg.sin).const_mul (-η) using 1
    ring
  exact hfn ▸ hd

private lemma curriedPartialYX_cos_planeWave (ξ η x y : ℝ) :
    curriedPartialYX (fun x' y' ↦ Real.cos (ξ * x' + η * y')) x y =
      -(ξ * η) * Real.cos (ξ * x + η * y) := by
  rw [← curriedPartialY_curriedPartialX]
  apply curriedPartialY_eq_of_hasDerivAt
  have hfn :
      (fun y' ↦ curriedPartialX (fun s t ↦ Real.cos (ξ * s + η * t)) x y') =
        fun y' ↦ -ξ * Real.sin (ξ * x + η * y') := by
    ext y'
    exact curriedPartialX_cos_planeWave ξ η x y'
  have harg : HasDerivAt (fun y' ↦ ξ * x + η * y') η y := by
    simpa [mul_one, zero_add] using ((hasDerivAt_id y).const_mul η).const_add (ξ * x)
  have hd : HasDerivAt (fun y' ↦ -ξ * Real.sin (ξ * x + η * y'))
      (-(ξ * η) * Real.cos (ξ * x + η * y)) y := by
    convert (harg.sin).const_mul (-ξ) using 1
    ring
  exact hfn ▸ hd

/-- Action of $\partial_{xx} + \partial_{xy}$ on $(x, y) \mapsto \cos(\xi x + \eta y)$ yields
the anisotropic Fourier multiplier `anisotropicViscositySymbol ξ η`. -/
theorem curriedPartialXX_add_curriedPartialXY_planeWave (ξ η x y : ℝ) :
    curriedPartialXX (fun x' y' ↦ Real.cos (ξ * x' + η * y')) x y +
      curriedPartialXY (fun x' y' ↦ Real.cos (ξ * x' + η * y')) x y =
      anisotropicViscositySymbol ξ η * Real.cos (ξ * x + η * y) := by
  rw [curriedPartialXX_cos_planeWave, curriedPartialXY_cos_planeWave,
    anisotropicViscositySymbol_apply]
  ring

/-- Action of $\partial_{xx} + \partial_{yx}$ on $(x, y) \mapsto \cos(\xi x + \eta y)$ also
yields the anisotropic Fourier multiplier `anisotropicViscositySymbol ξ η`. -/
theorem curriedPartialXX_add_curriedPartialYX_planeWave (ξ η x y : ℝ) :
    curriedPartialXX (fun x' y' ↦ Real.cos (ξ * x' + η * y')) x y +
      curriedPartialYX (fun x' y' ↦ Real.cos (ξ * x' + η * y')) x y =
      anisotropicViscositySymbol ξ η * Real.cos (ξ * x + η * y) := by
  rw [curriedPartialXX_cos_planeWave, curriedPartialYX_cos_planeWave,
    anisotropicViscositySymbol_apply]
  ring

/-- Action of the planar Laplacian `curriedLaplacian2D` on $(x, y) \mapsto \cos(\xi x + \eta y)$
yields the isotropic Fourier multiplier `isotropicLaplacianSymbol ξ η`. -/
theorem curriedLaplacian2D_planeWave (ξ η x y : ℝ) :
    curriedLaplacian2D (fun x' y' ↦ Real.cos (ξ * x' + η * y')) x y =
      isotropicLaplacianSymbol ξ η * Real.cos (ξ * x + η * y) := by
  have hx :
      ∀ x', HasDerivAt (fun s ↦ Real.cos (ξ * s + η * y)) (-ξ * Real.sin (ξ * x' + η * y)) x' := by
    intro x'
    have harg : HasDerivAt (fun s ↦ ξ * s + η * y) ξ x' := by
      simpa [mul_one, add_zero] using ((hasDerivAt_id x').const_mul ξ).add_const (η * y)
    simpa [mul_comm, neg_mul] using harg.cos
  have hy :
      ∀ y', HasDerivAt (fun t ↦ Real.cos (ξ * x + η * t)) (-η * Real.sin (ξ * x + η * y')) y' := by
    intro y'
    have harg : HasDerivAt (fun t ↦ ξ * x + η * t) η y' := by
      simpa [mul_one, zero_add] using ((hasDerivAt_id y').const_mul η).const_add (ξ * x)
    simpa [mul_comm, neg_mul] using harg.cos
  have hxx :
      HasDerivAt (fun x' ↦ -ξ * Real.sin (ξ * x' + η * y))
        (-(ξ ^ 2) * Real.cos (ξ * x + η * y)) x := by
    have harg : HasDerivAt (fun x' ↦ ξ * x' + η * y) ξ x := by
      simpa [mul_one, add_zero] using ((hasDerivAt_id x).const_mul ξ).add_const (η * y)
    convert (harg.sin).const_mul (-ξ) using 1
    ring
  have hyy :
      HasDerivAt (fun y' ↦ -η * Real.sin (ξ * x + η * y'))
        (-(η ^ 2) * Real.cos (ξ * x + η * y)) y := by
    have harg : HasDerivAt (fun y' ↦ ξ * x + η * y') η y := by
      simpa [mul_one, zero_add] using ((hasDerivAt_id y).const_mul η).const_add (ξ * x)
    convert (harg.sin).const_mul (-η) using 1
    ring
  rw [curriedLaplacian2D_eq_of_hasDerivAt hx hy hxx hyy, isotropicLaplacianSymbol_apply]
  ring

/-- Indefiniteness witness for the anisotropic symbol: at $(\xi, \eta) = (1, -2)$,
`anisotropicViscositySymbol 1 (-2) = 1 > 0`. -/
theorem anisotropicViscositySymbol_pos_witness :
    anisotropicViscositySymbol 1 (-2) = 1 ∧ 0 < anisotropicViscositySymbol 1 (-2) := by
  simp only [anisotropicViscositySymbol_apply]
  norm_num

/-- Evaluating `nsMomentumSource` at $(0, 0)$ with zero wall target velocity on the shifted plane
wave $(x, y) \mapsto \cos(x - 2y) - 1$ (which vanishes at $(0, 0)$) yields the anti-dissipative
viscous forcing $(\rho \chi \eta_v, \rho \chi \eta_v)$, which is strictly positive in both
components whenever $\rho > 0$, $\chi > 0$, and $\eta_v > 0$. -/
theorem nsMomentumSource_planeWave_pos_witness (χ η ηv ρ : ℝ) :
    nsMomentumSource χ η ηv ρ
        (fun x y ↦ Real.cos (1 * x + (-2) * y) - 1)
        (fun x y ↦ Real.cos (1 * x + (-2) * y) - 1) 0 0 0 0 =
      (ρ * χ * ηv, ρ * χ * ηv) := by
  let f : ℝ → ℝ → ℝ := fun x y ↦ Real.cos (1 * x + (-2) * y) - 1
  have hfX : ∀ x y, curriedPartialX f x y = -1 * Real.sin (1 * x + (-2) * y) := by
    intro x y
    apply curriedPartialX_eq_of_hasDerivAt
    have harg : HasDerivAt (fun s ↦ 1 * s + (-2) * y) 1 x := by
      simpa [mul_one, add_zero] using ((hasDerivAt_id x).const_mul (1 : ℝ)).add_const ((-2) * y)
    simpa [f, mul_comm, neg_mul] using (harg.cos.sub_const (1 : ℝ))
  have hfY : ∀ x y, curriedPartialY f x y = -(-2) * Real.sin (1 * x + (-2) * y) := by
    intro x y
    apply curriedPartialY_eq_of_hasDerivAt
    have harg : HasDerivAt (fun t ↦ 1 * x + (-2) * t) (-2) y := by
      simpa [mul_one, zero_add] using ((hasDerivAt_id y).const_mul (-2 : ℝ)).const_add (1 * x)
    simpa [f, mul_comm, neg_mul] using (harg.cos.sub_const (1 : ℝ))
  have hfXX : curriedPartialXX f 0 0 = -1 := by
    rw [← curriedPartialX_curriedPartialX]
    apply curriedPartialX_eq_of_hasDerivAt
    rw [show (fun x' ↦ curriedPartialX f x' 0) = fun x' ↦ -1 * Real.sin (1 * x' + (-2) * 0) by
      ext x'; exact hfX x' 0]
    have harg : HasDerivAt (fun x' ↦ 1 * x' + (-2) * (0 : ℝ)) 1 0 := by
      simpa [mul_one, add_zero] using
        ((hasDerivAt_id (0 : ℝ)).const_mul (1 : ℝ)).add_const ((-2) * (0 : ℝ))
    simpa using (harg.sin).const_mul (-1 : ℝ)
  have hfXY : curriedPartialXY f 0 0 = 2 := by
    rw [← curriedPartialX_curriedPartialY]
    apply curriedPartialX_eq_of_hasDerivAt
    rw [show (fun x' ↦ curriedPartialY f x' 0) = fun x' ↦ -(-2) * Real.sin (1 * x' + (-2) * 0) by
      ext x'; exact hfY x' 0]
    have harg : HasDerivAt (fun x' ↦ 1 * x' + (-2) * (0 : ℝ)) 1 0 := by
      simpa [mul_one, add_zero] using
        ((hasDerivAt_id (0 : ℝ)).const_mul (1 : ℝ)).add_const ((-2) * (0 : ℝ))
    simpa using (harg.sin).const_mul (2 : ℝ)
  have hfYX : curriedPartialYX f 0 0 = 2 := by
    rw [← curriedPartialY_curriedPartialX]
    apply curriedPartialY_eq_of_hasDerivAt
    rw [show (fun y' ↦ curriedPartialX f 0 y') = fun y' ↦ -1 * Real.sin (1 * 0 + (-2) * y') by
      ext y'; exact hfX 0 y']
    have harg : HasDerivAt (fun y' ↦ 1 * (0 : ℝ) + (-2) * y') (-2) 0 := by
      simpa [mul_one, zero_add] using
        ((hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)).const_add (1 * (0 : ℝ))
    simpa using (harg.sin).const_mul (-1 : ℝ)
  rw [nsMomentumSource_apply]
  change ((χ / η) * (ρ * 0 - ρ * f 0 0) +
      ρ * χ * ηv * (curriedPartialXX f 0 0 + curriedPartialXY f 0 0),
    (χ / η) * (ρ * 0 - ρ * f 0 0) +
      ρ * χ * ηv * (curriedPartialXX f 0 0 + curriedPartialYX f 0 0)) = _
  have hf00 : f 0 0 = 0 := by simp [f]
  rw [hf00, hfXX, hfXY, hfYX]
  ring_nf

/-- By contrast, the Fourier symbol of the isotropic two-dimensional Laplacian is always
nonpositive: `isotropicLaplacianSymbol ξ η ≤ 0` for all $\xi, \eta \in \mathbb{R}$. -/
theorem isotropicLaplacianSymbol_nonpos (ξ η : ℝ) :
    isotropicLaplacianSymbol ξ η ≤ 0 := by
  rw [isotropicLaplacianSymbol_apply]
  linarith [sq_nonneg ξ, sq_nonneg η]

end NavierStokesIBM

/-! ### 2D Solid Ratio, Scaling Laws, and Cylinder Benchmark -/

section CylinderBenchmark

/-- Two-dimensional solid ratio $r = \sqrt{S_{\mathrm{solid}} / S_{\mathrm{domain}}}$,
measuring the square root of the ratio of solid area to total computational domain area in
$\mathbb{C} \simeq \mathbb{R}^2$. -/
noncomputable def solidRatio2D (Ωsolid Ωdomain : Set ℂ) : ℝ :=
  Real.sqrt (MeasureTheory.volume.real Ωsolid / MeasureTheory.volume.real Ωdomain)

/-- Function-level unfolding of `solidRatio2D`. -/
theorem solidRatio2D_def :
    solidRatio2D = fun Ωsolid Ωdomain : Set ℂ ↦
      Real.sqrt (MeasureTheory.volume.real Ωsolid / MeasureTheory.volume.real Ωdomain) :=
  rfl

/-- Pointwise evaluation of `solidRatio2D`. -/
@[simp, grind =]
theorem solidRatio2D_apply (Ωsolid Ωdomain : Set ℂ) :
    solidRatio2D Ωsolid Ωdomain =
      Real.sqrt (MeasureTheory.volume.real Ωsolid / MeasureTheory.volume.real Ωdomain) :=
  rfl

/-- Empirical scaling predictor $\eta_{v,\mathrm{opt}} = \kappa\,r^2 / \eta$ for the optimal
artificial viscosity parameter from solid ratio $r$, penalization parameter $\eta$, and empirical
polynomial-order constant $\kappa$ ($\kappa = 0.09$ for $P = 2, 3$ and $\kappa = 0.05$ for
$P = 4$). -/
noncomputable def viscosityScalingPredictor (r η κ : ℝ) : ℝ := κ * r ^ 2 / η

/-- Function-level unfolding of `viscosityScalingPredictor`. -/
theorem viscosityScalingPredictor_def :
    viscosityScalingPredictor = fun r η κ ↦ κ * r ^ 2 / η :=
  rfl

/-- Pointwise evaluation of `viscosityScalingPredictor`. -/
@[simp, grind =]
theorem viscosityScalingPredictor_apply (r η κ : ℝ) :
    viscosityScalingPredictor r η κ = κ * r ^ 2 / η :=
  rfl

/-- Recovering the dimensionless scaling ratio $\eta\,\eta_{v,\mathrm{opt}} / r^2 = \kappa$ when
$r \neq 0$ and $\eta \neq 0$. -/
theorem viscosityScalingPredictor_inversion {r η : ℝ} (hr : r ≠ 0) (hη : η ≠ 0) (κ : ℝ) :
    η * viscosityScalingPredictor r η κ / r ^ 2 = κ := by
  rw [viscosityScalingPredictor_apply]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  field_simp [hr2, hη]

/-- For nonzero solid ratio $r \neq 0$ and positive penalization $\eta > 0$, the fourth-order
predictor ($\kappa = 0.05$) is strictly smaller than the quadratic/cubic predictor
($\kappa = 0.09$). -/
theorem viscosityScalingPredictor_p4_lt_p23 {r η : ℝ} (hr : r ≠ 0) (hη : 0 < η) :
    viscosityScalingPredictor r η 0.05 < viscosityScalingPredictor r η 0.09 := by
  rw [viscosityScalingPredictor_apply, viscosityScalingPredictor_apply]
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by norm_num) hr2) hη

/-- Computational rectangular domain $[-30D, 50D] \times [-30D, 30D] \subset \mathbb{C}$ for the
two-dimensional flow past a circular cylinder of diameter $D$. -/
def cylinderDomain2D (D : ℝ) : Set ℂ :=
  {z : ℂ | z.re ∈ Set.Icc (-30 * D) (50 * D) ∧ z.im ∈ Set.Icc (-30 * D) (30 * D)}

/-- Function-level unfolding of `cylinderDomain2D`. -/
theorem cylinderDomain2D_def (D : ℝ) :
    cylinderDomain2D D =
      {z : ℂ | z.re ∈ Set.Icc (-30 * D) (50 * D) ∧ z.im ∈ Set.Icc (-30 * D) (30 * D)} :=
  rfl

/-- Membership characterization for `cylinderDomain2D`. -/
@[simp, grind =]
theorem mem_cylinderDomain2D_iff (D : ℝ) (z : ℂ) :
    z ∈ cylinderDomain2D D ↔
      z.re ∈ Set.Icc (-30 * D) (50 * D) ∧ z.im ∈ Set.Icc (-30 * D) (30 * D) :=
  Iff.rfl

/-- Circular cylinder solid body $\{z \in \mathbb{C} : |z| \le D / 2\}$ of diameter $D$ centered
at the origin. -/
noncomputable def cylinderSolid2D (D : ℝ) : Set ℂ := Metric.closedBall (0 : ℂ) (D / 2)

/-- Function-level unfolding of `cylinderSolid2D`. -/
theorem cylinderSolid2D_def (D : ℝ) :
    cylinderSolid2D D = Metric.closedBall (0 : ℂ) (D / 2) :=
  rfl

/-- Membership characterization for `cylinderSolid2D`. -/
@[simp, grind =]
theorem mem_cylinderSolid2D_iff (D : ℝ) (z : ℂ) :
    z ∈ cylinderSolid2D D ↔ ‖z‖ ≤ D / 2 := by
  rw [cylinderSolid2D_def, Metric.mem_closedBall, dist_zero_right]

/-- `solidRatio2D` is always nonnegative. -/
theorem solidRatio2D_nonneg (Ωsolid Ωdomain : Set ℂ) :
    0 ≤ solidRatio2D Ωsolid Ωdomain :=
  Real.sqrt_nonneg _

/-- Whenever $\Omega_{\mathrm{solid}} \subseteq \Omega_{\mathrm{domain}}$ with measurable solid
subset and finite positive domain area, `solidRatio2D Ωsolid Ωdomain ≤ 1`. -/
theorem solidRatio2D_le_one {Ωsolid Ωdomain : Set ℂ}
    (hsub : Ωsolid ⊆ Ωdomain) (hmeas : MeasurableSet Ωsolid)
    (hfin : MeasureTheory.volume Ωdomain ≠ ⊤)
    (hpos : 0 < MeasureTheory.volume.real Ωdomain) :
    solidRatio2D Ωsolid Ωdomain ≤ 1 := by
  have hdecomp :
      MeasureTheory.volume.real (Ωdomain ∩ Ωsolid) +
          MeasureTheory.volume.real (Ωdomain \ Ωsolid) =
        MeasureTheory.volume.real Ωdomain :=
    MeasureTheory.measureReal_inter_add_sdiff hmeas hfin
  rw [Set.inter_eq_right.mpr hsub] at hdecomp
  have hle : MeasureTheory.volume.real Ωsolid ≤ MeasureTheory.volume.real Ωdomain := by
    linarith [MeasureTheory.measureReal_nonneg (μ := MeasureTheory.volume) (s := Ωdomain \ Ωsolid)]
  rw [solidRatio2D_apply, Real.sqrt_le_one]
  exact div_le_one_of_le₀ hle hpos.le

/-- For $D \ge 0$, the circular cylinder solid of diameter $D$ is contained inside the rectangular
computational domain $[-30D, 50D] \times [-30D, 30D]$. -/
theorem cylinderSolid2D_subset_cylinderDomain2D {D : ℝ} (hD : 0 ≤ D) :
    cylinderSolid2D D ⊆ cylinderDomain2D D := by
  intro z hz
  rw [mem_cylinderSolid2D_iff] at hz
  rw [mem_cylinderDomain2D_iff]
  have hre : |z.re| ≤ D / 2 := (Complex.abs_re_le_norm z).trans hz
  have him : |z.im| ≤ D / 2 := (Complex.abs_im_le_norm z).trans hz
  rw [abs_le] at hre him
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Exact planar area of `cylinderDomain2D D`: $80D \cdot 60D = 4800\,D^2$ for $D > 0$. -/
theorem volume_real_cylinderDomain2D {D : ℝ} (hD : 0 < D) :
    MeasureTheory.volume.real (cylinderDomain2D D) = 4800 * D ^ 2 := by
  have hpre :
      cylinderDomain2D D =
        Complex.measurableEquivRealProd ⁻¹'
          (Set.Icc (-30 * D) (50 * D) ×ˢ Set.Icc (-30 * D) (30 * D)) := by
    ext z
    rw [mem_cylinderDomain2D_iff, Set.mem_preimage, Set.mem_prod,
      Complex.measurableEquivRealProd_apply]
  have hmeas :
      MeasurableSet (Set.Icc (-30 * D) (50 * D) ×ˢ Set.Icc (-30 * D) (30 * D)) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hvol :
      MeasureTheory.volume (cylinderDomain2D D) =
        MeasureTheory.volume
          (Set.Icc (-30 * D) (50 * D) ×ˢ Set.Icc (-30 * D) (30 * D)) := by
    rw [hpre]
    exact Complex.volume_preserving_equiv_real_prod.measure_preimage hmeas.nullMeasurableSet
  rw [MeasureTheory.Measure.real, hvol, MeasureTheory.Measure.volume_eq_prod ℝ ℝ,
    ← MeasureTheory.measureReal_def, MeasureTheory.measureReal_prod_prod,
    MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
    Real.volume_Icc, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  ring

/-- Exact planar area of `cylinderSolid2D D`: $\pi (D/2)^2 = \pi D^2 / 4$ for $D > 0$. -/
theorem volume_real_cylinderSolid2D {D : ℝ} (hD : 0 < D) :
    MeasureTheory.volume.real (cylinderSolid2D D) = Real.pi * D ^ 2 / 4 := by
  rw [MeasureTheory.Measure.real, cylinderSolid2D_def, Complex.volume_closedBall,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith),
    ENNReal.coe_toReal, NNReal.coe_real_pi]
  ring

/-- Exact scale-invariant two-dimensional solid ratio for the circular cylinder benchmark:
$r = \sqrt{\pi / 19200}$ for all $D > 0$. -/
theorem solidRatio2D_cylinder {D : ℝ} (hD : 0 < D) :
    solidRatio2D (cylinderSolid2D D) (cylinderDomain2D D) = Real.sqrt (Real.pi / 19200) := by
  rw [solidRatio2D_apply, volume_real_cylinderSolid2D hD, volume_real_cylinderDomain2D hD]
  congr 1
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD.ne'
  field_simp [hD2]
  norm_num

/-- Numerical enclosure $0.0127 < r < 0.0129$ for the cylinder solid ratio
$r = \sqrt{\pi / 19200}$ ($D > 0$). -/
theorem solidRatio2D_cylinder_bounds {D : ℝ} (hD : 0 < D) :
    0.0127 < solidRatio2D (cylinderSolid2D D) (cylinderDomain2D D) ∧
      solidRatio2D (cylinderSolid2D D) (cylinderDomain2D D) < 0.0129 := by
  rw [solidRatio2D_cylinder hD]
  have hlo : (0.0127 : ℝ) ^ 2 < Real.pi / 19200 := by
    have hpi := Real.pi_gt_d4
    linarith
  have hhi : Real.pi / 19200 < (0.0129 : ℝ) ^ 2 := by
    have hpi := Real.pi_lt_d4
    linarith
  refine ⟨?_, ?_⟩
  · exact (Real.lt_sqrt (by norm_num)).mpr hlo
  · exact (Real.sqrt_lt' (by norm_num)).mpr hhi

/-- Exact cylinder benchmark scaling formula
$\kappa r^2 / \eta = \kappa \pi / (19200\,\eta)$ for $D > 0$. -/
theorem viscosityScalingPredictor_cylinder_eq {D : ℝ} (hD : 0 < D) (η κ : ℝ) :
    viscosityScalingPredictor (solidRatio2D (cylinderSolid2D D) (cylinderDomain2D D)) η κ =
      κ * Real.pi / (19200 * η) := by
  rw [viscosityScalingPredictor_apply, solidRatio2D_cylinder hD,
    Real.sq_sqrt (div_nonneg Real.pi_pos.le (by norm_num))]
  ring

/-- Verified cylinder benchmark predictions for $\kappa = 0.09$ ($P = 2$):
at $\eta = 10^{-3}$, the predictor equals $3\pi/640 \in (0.014, 0.016)$;
at $\eta = 10^{-2}$, it lies in $(0.0014, 0.0016)$; and
at $\eta = 2 \times 10^{-4}$, it lies in $(0.070, 0.075)$. -/
theorem viscosityScalingPredictor_cylinder_bounds {D : ℝ} (hD : 0 < D) :
    viscosityScalingPredictor
        (solidRatio2D (cylinderSolid2D D) (cylinderDomain2D D)) 1e-3 0.09 =
        3 * Real.pi / 640 ∧
      viscosityScalingPredictor
        (solidRatio2D (cylinderSolid2D D) (cylinderDomain2D D)) 1e-3 0.09 ∈
        Set.Ioo 0.014 0.016 ∧
      viscosityScalingPredictor
        (solidRatio2D (cylinderSolid2D D) (cylinderDomain2D D)) 1e-2 0.09 ∈
        Set.Ioo 0.0014 0.0016 ∧
      viscosityScalingPredictor
        (solidRatio2D (cylinderSolid2D D) (cylinderDomain2D D)) 2e-4 0.09 ∈
        Set.Ioo 0.070 0.075 := by
  have hpiLo := Real.pi_gt_d4
  have hpiHi := Real.pi_lt_d4
  have heq1 :
      viscosityScalingPredictor
          (solidRatio2D (cylinderSolid2D D) (cylinderDomain2D D)) 1e-3 0.09 =
        3 * Real.pi / 640 := by
    rw [viscosityScalingPredictor_cylinder_eq hD]
    ring
  have heq2 :
      viscosityScalingPredictor
          (solidRatio2D (cylinderSolid2D D) (cylinderDomain2D D)) 1e-2 0.09 =
        3 * Real.pi / 6400 := by
    rw [viscosityScalingPredictor_cylinder_eq hD]
    ring
  have heq3 :
      viscosityScalingPredictor
          (solidRatio2D (cylinderSolid2D D) (cylinderDomain2D D)) 2e-4 0.09 =
        3 * Real.pi / 128 := by
    rw [viscosityScalingPredictor_cylinder_eq hD]
    ring
  refine ⟨heq1, ?_, ?_, ?_⟩
  · rw [heq1, Set.mem_Ioo]
    constructor <;> linarith
  · rw [heq2, Set.mem_Ioo]
    constructor <;> linarith
  · rw [heq3, Set.mem_Ioo]
    constructor <;> linarith

end CylinderBenchmark

end Papers.arxiv_2107_10155
