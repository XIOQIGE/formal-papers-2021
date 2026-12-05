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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# One-Dimensional Advection Equation and Volume-Penalized Immersed Boundary Model

Formalization of the continuous governing equations, analytical harmonic and damped solid wave
solutions, and penalization/discretization error decomposition from Section 2.1–2.2 of Jiaqing Kou,
Aurelio Hurtado-de-Mendoza, Saumitra Joshi, Soledad Le Clainche, and Esteban Ferrer,
*Eigensolution analysis of immersed boundary method based on volume penalization: applications to
high-order schemes* (`arXiv:2107.10155v1`, `ms.tex`, lines 141–194).

## Main declarations

All declarations live in `namespace Papers.arxiv_2107_10155`:

* **One-dimensional linear advection equation and harmonic waves (Section 2.1)**:
  - `advectionFlux`, `advectionResidual`, `advectionResidual_eq_add_deriv_flux`.
  - `harmonicWave`, `harmonicWave_at_zero`, `norm_harmonicWave`, `hasDerivAt_harmonicWave_time`,
    `hasDerivAt_harmonicWave_space`, `advectionResidual_harmonicWave`,
    `advectionResidual_harmonicWave_eq_zero_iff`, `harmonicWave_bloch_shift`,
    `harmonicWave_periodic_of_int`.
* **Volume penalization, solid mask, and damped solid waves (Section 2.2)**:
  - `solidMask`, `timeSolidMask`, `solidMask_mem`, `solidMask_notMem`, `solidMask_nonneg`,
    `solidMask_le_one`, `solidMask_sq`.
  - `penalizedAdvectionResidual`, `solidAdvectionResidual`,
    `penalizedAdvectionResidual_eq_advectionResidual_of_notMem`,
    `penalizedAdvectionResidual_eq_solidAdvectionResidual_of_mem`.
  - `dampedSolidWave`, `dampedSolidWave_eq_exp_mul_harmonicWave`,
    `hasDerivAt_dampedSolidWave_time`, `hasDerivAt_dampedSolidWave_space`,
    `solidAdvectionResidual_dampedSolidWave`, `norm_dampedSolidWave`,
    `norm_dampedSolidWave_strictAnti`, `norm_dampedSolidWave_strictAntiOn`,
    `tendsto_norm_dampedSolidWave_atTop`, `tendsto_norm_dampedSolidWave_eta_nhdsWithin_zero`.
* **Total error decomposition and convergence rates (Section 2.2)**:
  - `totalError_triangle_le`, `tendsto_totalError_of_rates`.
* **Non-vacuity witnesses**:
  - `witness_harmonicWave_advection`, `witness_dampedSolidWave_decay`,
    `witness_totalError_convergence`.

## Source correspondence

* `ms.tex` (`arXiv:2107.10155v1`, Section 2.1–2.2, lines 141–194):
  - Eq. (1) (advection equation with flux $f = c u$): `advectionFlux`, `advectionResidual`,
    `advectionResidual_eq_add_deriv_flux`.
  - Eq. (2) (harmonic wave solution $u(x, t) = \exp[i(k x - \omega t)]$ with $\omega = c k$):
    `harmonicWave`, `harmonicWave_at_zero`, `hasDerivAt_harmonicWave_time`,
    `hasDerivAt_harmonicWave_space`, `advectionResidual_harmonicWave`, `harmonicWave_bloch_shift`,
    `harmonicWave_periodic_of_int`.
  - Eq. (3) (mask function $\chi$): `solidMask`, `timeSolidMask`, `solidMask_mem`,
    `solidMask_notMem`, `solidMask_nonneg`, `solidMask_le_one`, `solidMask_sq`.
  - Eq. (4) (penalized advection equation): `penalizedAdvectionResidual`,
    `penalizedAdvectionResidual_eq_advectionResidual_of_notMem`,
    `penalizedAdvectionResidual_eq_solidAdvectionResidual_of_mem`.
  - Eq. (5) (governing equation inside the solid with $u_s = 0$): `solidAdvectionResidual`.
  - Eq. (6) (``, damped solid wave): `dampedSolidWave`,
    `dampedSolidWave_eq_exp_mul_harmonicWave`, `hasDerivAt_dampedSolidWave_time`,
    `hasDerivAt_dampedSolidWave_space`, `solidAdvectionResidual_dampedSolidWave`,
    `norm_dampedSolidWave`, `norm_dampedSolidWave_strictAntiOn`,
    `tendsto_norm_dampedSolidWave_atTop`, `tendsto_norm_dampedSolidWave_eta_nhdsWithin_zero`.
  - Eq. (7) (penalization and discretization triangle inequality): `totalError_triangle_le`.
  - Eqs. (8)–(9) (algebraic decay rates $\eta^\alpha$ and $N^{-\beta}$):
    `tendsto_totalError_of_rates`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2107_10155

/-! ### Linear advection equation and harmonic plane waves -/

section LinearAdvection

/-- Advective flux `f(x, t) = c * u(x, t)` for constant advection speed `c`. -/
def advectionFlux (c : ℝ) (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  (c : ℂ) * u x t

/-- Definitional equality for `advectionFlux`. -/
theorem advectionFlux_def (c : ℝ) (u : ℝ → ℝ → ℂ) :
    advectionFlux c u = fun x t ↦ (c : ℂ) * u x t := rfl

/-- Pointwise evaluation formula for `advectionFlux`. -/
@[simp, grind =]
theorem advectionFlux_apply (c : ℝ) (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    advectionFlux c u x t = (c : ℂ) * u x t := rfl

/-- Residual `∂ₜ u + c ∂ₓ u` of the one-dimensional linear advection equation with speed `c`
evaluated at `(x, t)`. -/
noncomputable def advectionResidual (c : ℝ) (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun t' ↦ u x t') t + (c : ℂ) * deriv (fun x' ↦ u x' t) x

/-- Definitional equality for `advectionResidual`. -/
theorem advectionResidual_def (c : ℝ) (u : ℝ → ℝ → ℂ) :
    advectionResidual c u = fun x t ↦
      deriv (fun t' ↦ u x t') t + (c : ℂ) * deriv (fun x' ↦ u x' t) x := rfl

/-- Pointwise evaluation formula for `advectionResidual`. -/
@[simp, grind =]
theorem advectionResidual_apply (c : ℝ) (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    advectionResidual c u x t =
      deriv (fun t' ↦ u x t') t + (c : ℂ) * deriv (fun x' ↦ u x' t) x := rfl

/-- Equivalence between `advectionResidual` and the conservative form `∂ₜ u + ∂ₓ (c u)` when `u`
is spatially differentiable at `x`. -/
theorem advectionResidual_eq_add_deriv_flux {c : ℝ} {u : ℝ → ℝ → ℂ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun x' ↦ u x' t) x) :
    advectionResidual c u x t =
      deriv (fun t' ↦ u x t') t + deriv (fun x' ↦ advectionFlux c u x' t) x := by
  simp only [advectionResidual_apply, advectionFlux_def]
  rw [deriv_const_mul (c : ℂ) hu]

/-- Harmonic plane wave `u(x, t) = exp(i (k x - ω t))` with wavenumber `k` and angular frequency
`ω`. -/
noncomputable def harmonicWave (k ω x t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((k : ℂ) * x - ω * t))

/-- Definitional equality for `harmonicWave`. -/
theorem harmonicWave_def (k ω : ℝ) :
    harmonicWave k ω = fun x t : ℝ ↦ Complex.exp (Complex.I * ((k : ℂ) * x - ω * t)) := rfl

/-- Pointwise evaluation formula for `harmonicWave`. -/
@[simp, grind =]
theorem harmonicWave_apply (k ω x t : ℝ) :
    harmonicWave k ω x t = Complex.exp (Complex.I * ((k : ℂ) * x - ω * t)) := rfl

/-- Initial condition `u(x, 0) = exp(i k x)` for `harmonicWave`. -/
theorem harmonicWave_at_zero (k ω x : ℝ) :
    harmonicWave k ω x 0 = Complex.exp (Complex.I * ((k : ℂ) * x)) := by
  simp [harmonicWave_apply]

/-- Every `harmonicWave` has unit modulus `‖u(x, t)‖ = 1`. -/
theorem norm_harmonicWave (k ω x t : ℝ) : ‖harmonicWave k ω x t‖ = 1 := by
  rw [harmonicWave_apply]
  have hcast : Complex.I * ((k : ℂ) * x - ω * t) = Complex.I * ((k * x - ω * t : ℝ) : ℂ) := by
    congr 1
    push_cast
    ring
  rw [hcast, Complex.norm_exp_I_mul_ofReal]

private lemma hasDerivAt_ofReal (x : ℝ) : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) (1 : ℂ) x := by
  simpa using (hasDerivAt_id x).smul_const (1 : ℂ)

/-- Time derivative of `harmonicWave k ω x` at `t`: `∂ₜ u = -i ω u`. -/
theorem hasDerivAt_harmonicWave_time (k ω x t : ℝ) :
    HasDerivAt (fun t' ↦ harmonicWave k ω x t')
      (-(Complex.I * (ω : ℂ)) * harmonicWave k ω x t) t := by
  simp only [harmonicWave_def]
  have hlin : HasDerivAt (fun t' : ℝ ↦ Complex.I * ((k : ℂ) * x - ω * t'))
      (-(Complex.I * (ω : ℂ))) t := by
    have h1 := ((hasDerivAt_const t ((k : ℂ) * x)).sub
      ((hasDerivAt_const t (ω : ℂ)).mul (hasDerivAt_ofReal t))).const_mul Complex.I
    convert h1 using 1
    ring
  convert hlin.cexp using 1
  ring

/-- Spatial derivative of `harmonicWave k ω · t` at `x`: `∂ₓ u = i k u`. -/
theorem hasDerivAt_harmonicWave_space (k ω x t : ℝ) :
    HasDerivAt (fun x' ↦ harmonicWave k ω x' t)
      ((Complex.I * (k : ℂ)) * harmonicWave k ω x t) x := by
  simp only [harmonicWave_def]
  have hlin : HasDerivAt (fun x' : ℝ ↦ Complex.I * ((k : ℂ) * x' - ω * t))
      (Complex.I * (k : ℂ)) x := by
    have h1 := (((hasDerivAt_const x (k : ℂ)).mul (hasDerivAt_ofReal x)).sub
      (hasDerivAt_const x ((ω * t : ℝ) : ℂ))).const_mul Complex.I
    convert h1 using 1
    · ext x'; push_cast; rfl
    · ring
  convert hlin.cexp using 1
  ring

/-- Dispersion relation: `harmonicWave k ω` solves the advection equation when `ω = c * k`. -/
theorem advectionResidual_harmonicWave {c k ω : ℝ} (hω : ω = c * k) (x t : ℝ) :
    advectionResidual c (harmonicWave k ω) x t = 0 := by
  rw [advectionResidual_apply, (hasDerivAt_harmonicWave_time k ω x t).deriv,
    (hasDerivAt_harmonicWave_space k ω x t).deriv, hω]
  push_cast
  ring

/-- Characterization of the dispersion relation: `advectionResidual c (harmonicWave k ω) x t = 0`
if and only if `ω = c * k`. -/
theorem advectionResidual_harmonicWave_eq_zero_iff (c k ω x t : ℝ) :
    advectionResidual c (harmonicWave k ω) x t = 0 ↔ ω = c * k := by
  rw [advectionResidual_apply, (hasDerivAt_harmonicWave_time k ω x t).deriv,
    (hasDerivAt_harmonicWave_space k ω x t).deriv]
  have hfac : -(Complex.I * (ω : ℂ)) * harmonicWave k ω x t +
      (c : ℂ) * ((Complex.I * (k : ℂ)) * harmonicWave k ω x t) =
      Complex.I * ((c : ℂ) * (k : ℂ) - (ω : ℂ)) * harmonicWave k ω x t := by
    ring
  rw [hfac, mul_eq_zero]
  have hexp : harmonicWave k ω x t ≠ 0 := by
    rw [harmonicWave_apply]
    exact Complex.exp_ne_zero _
  simp only [hexp, or_false, mul_eq_zero, Complex.I_ne_zero, false_or, sub_eq_zero]
  constructor
  · intro h
    exact Complex.ofReal_injective (by simpa [eq_comm] using h)
  · intro h
    rw [h]
    push_cast
    rfl

/-- Spatial Bloch shift identity for `harmonicWave` under translation by `L`. -/
theorem harmonicWave_bloch_shift (k ω x L t : ℝ) :
    harmonicWave k ω (x + L) t =
      Complex.exp (Complex.I * ((k : ℂ) * L)) * harmonicWave k ω x t := by
  simp only [harmonicWave_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Spatial periodicity of `harmonicWave k ω` with period `L` whenever `k * L` is an integer
multiple of `2 * π`. -/
theorem harmonicWave_periodic_of_int {k ω x L t : ℝ} {m : ℤ} (hm : k * L = 2 * Real.pi * m) :
    harmonicWave k ω (x + L) t = harmonicWave k ω x t := by
  rw [harmonicWave_bloch_shift]
  have harg : Complex.I * ((k : ℂ) * L) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    have hmc : ((k * L : ℝ) : ℂ) = ((2 * Real.pi * m : ℝ) : ℂ) := congrArg Complex.ofReal hm
    push_cast at hmc
    calc
      Complex.I * ((k : ℂ) * L) = Complex.I * ((k : ℂ) * (L : ℂ)) := by rfl
      _ = Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ)) := by rw [hmc]
      _ = (m : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [harg, Complex.exp_int_mul_two_pi_mul_I, one_mul]

end LinearAdvection

/-! ### Volume penalization mask, penalized advection PDE, and damped solid waves -/

section VolumePenalization

/-- Solid-region indicator mask `χ(x) = 1` if `x ∈ Ωs` and `0` otherwise. -/
noncomputable def solidMask (Ωs : Set ℝ) (x : ℝ) : ℝ :=
  Ωs.indicator (fun _ ↦ 1) x

/-- Definitional equality for `solidMask`. -/
theorem solidMask_def (Ωs : Set ℝ) :
    solidMask Ωs = Ωs.indicator (fun _ ↦ 1) := rfl

/-- Conditional evaluation formula for `solidMask`. -/
theorem solidMask_apply (Ωs : Set ℝ) (x : ℝ) [Decidable (x ∈ Ωs)] :
    solidMask Ωs x = if x ∈ Ωs then 1 else 0 :=
  Set.indicator_apply Ωs (fun _ ↦ 1) x

/-- Inside the solid region (`x ∈ Ωs`), `solidMask Ωs x = 1`. -/
@[simp, grind =]
theorem solidMask_mem {Ωs : Set ℝ} {x : ℝ} (hx : x ∈ Ωs) : solidMask Ωs x = 1 :=
  Set.indicator_of_mem hx _

/-- Outside the solid region (`x ∉ Ωs`), `solidMask Ωs x = 0`. -/
@[simp, grind =]
theorem solidMask_notMem {Ωs : Set ℝ} {x : ℝ} (hx : x ∉ Ωs) : solidMask Ωs x = 0 :=
  Set.indicator_of_notMem hx _

/-- Dichotomy for `solidMask`: every value is either `0` or `1`. -/
theorem solidMask_eq_zero_or_one (Ωs : Set ℝ) (x : ℝ) :
    solidMask Ωs x = 0 ∨ solidMask Ωs x = 1 := by
  by_cases hx : x ∈ Ωs
  · exact Or.inr (solidMask_mem hx)
  · exact Or.inl (solidMask_notMem hx)

/-- Nonnegativity of `solidMask`. -/
theorem solidMask_nonneg (Ωs : Set ℝ) (x : ℝ) : 0 ≤ solidMask Ωs x := by
  rcases solidMask_eq_zero_or_one Ωs x with h | h <;> simp [h]

/-- Upper bound `solidMask Ωs x ≤ 1`. -/
theorem solidMask_le_one (Ωs : Set ℝ) (x : ℝ) : solidMask Ωs x ≤ 1 := by
  rcases solidMask_eq_zero_or_one Ωs x with h | h <;> simp [h]

/-- Idempotence of `solidMask`: `(solidMask Ωs x) ^ 2 = solidMask Ωs x`. -/
@[simp, grind =]
theorem solidMask_sq (Ωs : Set ℝ) (x : ℝ) : (solidMask Ωs x) ^ 2 = solidMask Ωs x := by
  rcases solidMask_eq_zero_or_one Ωs x with h | h <;> simp [h]

/-- Time-dependent solid mask `χ(x, t) = solidMask (Ωs t) x` for moving or stationary solid
regions `Ωs : ℝ → Set ℝ`. -/
noncomputable def timeSolidMask (Ωs : ℝ → Set ℝ) (x t : ℝ) : ℝ :=
  solidMask (Ωs t) x

/-- Definitional equality for `timeSolidMask`. -/
theorem timeSolidMask_def (Ωs : ℝ → Set ℝ) :
    timeSolidMask Ωs = fun x t ↦ solidMask (Ωs t) x := rfl

/-- Pointwise evaluation formula for `timeSolidMask`. -/
@[simp, grind =]
theorem timeSolidMask_apply (Ωs : ℝ → Set ℝ) (x t : ℝ) :
    timeSolidMask Ωs x t = solidMask (Ωs t) x := rfl

/-- Residual of the volume-penalized advection equation
`∂ₜ u + c ∂ₓ u + (χ / η) (u - u_s)` with penalization parameter `η`, mask `χ`, and target solid
state `u_s`. -/
noncomputable def penalizedAdvectionResidual (c η : ℝ) (u_s : ℝ → ℝ → ℂ) (χ : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  advectionResidual c u x t + ((χ x t / η : ℝ) : ℂ) * (u x t - u_s x t)

/-- Definitional equality for `penalizedAdvectionResidual`. -/
theorem penalizedAdvectionResidual_def (c η : ℝ) (u_s : ℝ → ℝ → ℂ) (χ : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℂ) :
    penalizedAdvectionResidual c η u_s χ u = fun x t ↦
      advectionResidual c u x t + ((χ x t / η : ℝ) : ℂ) * (u x t - u_s x t) := rfl

/-- Pointwise evaluation formula for `penalizedAdvectionResidual`. -/
@[simp, grind =]
theorem penalizedAdvectionResidual_apply (c η : ℝ) (u_s : ℝ → ℝ → ℂ) (χ : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    penalizedAdvectionResidual c η u_s χ u x t =
      advectionResidual c u x t + ((χ x t / η : ℝ) : ℂ) * (u x t - u_s x t) := rfl

/-- Residual `∂ₜ u + c ∂ₓ u + η⁻¹ u` inside a no-slip solid (`χ = 1`, `u_s = 0`). -/
noncomputable def solidAdvectionResidual (c η : ℝ) (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  advectionResidual c u x t + ((η⁻¹ : ℝ) : ℂ) * u x t

/-- Definitional equality for `solidAdvectionResidual`. -/
theorem solidAdvectionResidual_def (c η : ℝ) (u : ℝ → ℝ → ℂ) :
    solidAdvectionResidual c η u = fun x t ↦
      advectionResidual c u x t + ((η⁻¹ : ℝ) : ℂ) * u x t := rfl

/-- Pointwise evaluation formula for `solidAdvectionResidual`. -/
@[simp, grind =]
theorem solidAdvectionResidual_apply (c η : ℝ) (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    solidAdvectionResidual c η u x t =
      advectionResidual c u x t + ((η⁻¹ : ℝ) : ℂ) * u x t := rfl

/-- Outside the solid region (`x ∉ Ωs t`), the penalized advection residual reduces to the
unpenalized `advectionResidual`. -/
theorem penalizedAdvectionResidual_eq_advectionResidual_of_notMem {c η : ℝ}
    {u_s : ℝ → ℝ → ℂ} {Ωs : ℝ → Set ℝ} {u : ℝ → ℝ → ℂ} {x t : ℝ} (hx : x ∉ Ωs t) :
    penalizedAdvectionResidual c η u_s (timeSolidMask Ωs) u x t = advectionResidual c u x t := by
  simp [penalizedAdvectionResidual_apply, hx]

/-- Inside the solid region (`x ∈ Ωs t`) with zero target solid state (`u_s x t = 0`), the
penalized advection residual reduces to `solidAdvectionResidual`. -/
theorem penalizedAdvectionResidual_eq_solidAdvectionResidual_of_mem {c η : ℝ}
    {Ωs : ℝ → Set ℝ} {u_s u : ℝ → ℝ → ℂ} {x t : ℝ} (hx : x ∈ Ωs t) (hu_s : u_s x t = 0) :
    penalizedAdvectionResidual c η u_s (timeSolidMask Ωs) u x t =
      solidAdvectionResidual c η u x t := by
  simp [penalizedAdvectionResidual_apply, solidAdvectionResidual_apply, hx, hu_s]

/-- Analytical damped wave solution `u(x, t) = exp(i (k x - (c k - i / η) t))` inside a no-slip
solid region. -/
noncomputable def dampedSolidWave (k c η x t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((k : ℂ) * x - ((c * k : ℂ) - Complex.I / (η : ℂ)) * t))

/-- Definitional equality for `dampedSolidWave`. -/
theorem dampedSolidWave_def (k c η : ℝ) :
    dampedSolidWave k c η = fun x t : ℝ ↦
      Complex.exp (Complex.I * ((k : ℂ) * x - ((c * k : ℂ) - Complex.I / (η : ℂ)) * t)) := rfl

/-- Pointwise evaluation formula for `dampedSolidWave`. -/
@[simp, grind =]
theorem dampedSolidWave_apply (k c η x t : ℝ) :
    dampedSolidWave k c η x t =
      Complex.exp (Complex.I * ((k : ℂ) * x - ((c * k : ℂ) - Complex.I / (η : ℂ)) * t)) := rfl

/-- Factorization of `dampedSolidWave` as exponential damping `exp(-t / η)` times the advection
harmonic wave `harmonicWave k (c * k)` for `η ≠ 0`. -/
theorem dampedSolidWave_eq_exp_mul_harmonicWave {k c η : ℝ} (hη : η ≠ 0) (x t : ℝ) :
    dampedSolidWave k c η x t = (Real.exp (-t / η) : ℂ) * harmonicWave k (c * k) x t := by
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  rw [dampedSolidWave_apply, harmonicWave_apply, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp [hηc]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Time derivative of `dampedSolidWave k c η x` at `t`. -/
theorem hasDerivAt_dampedSolidWave_time (k c η x t : ℝ) :
    HasDerivAt (fun t' ↦ dampedSolidWave k c η x t')
      (-(Complex.I * ((c * k : ℂ) - Complex.I / (η : ℂ))) * dampedSolidWave k c η x t) t := by
  simp only [dampedSolidWave_def]
  have hlin : HasDerivAt
      (fun t' : ℝ ↦ Complex.I * ((k : ℂ) * x - ((c * k : ℂ) - Complex.I / (η : ℂ)) * t'))
      (-(Complex.I * ((c * k : ℂ) - Complex.I / (η : ℂ)))) t := by
    have h1 := ((hasDerivAt_const t ((k : ℂ) * x)).sub
      ((hasDerivAt_const t ((c * k : ℂ) - Complex.I / (η : ℂ))).mul
        (hasDerivAt_ofReal t))).const_mul Complex.I
    convert h1 using 1
    ring
  convert hlin.cexp using 1
  ring

/-- Spatial derivative of `dampedSolidWave k c η · t` at `x`. -/
theorem hasDerivAt_dampedSolidWave_space (k c η x t : ℝ) :
    HasDerivAt (fun x' ↦ dampedSolidWave k c η x' t)
      ((Complex.I * (k : ℂ)) * dampedSolidWave k c η x t) x := by
  simp only [dampedSolidWave_def]
  have hlin : HasDerivAt
      (fun x' : ℝ ↦ Complex.I * ((k : ℂ) * x' - ((c * k : ℂ) - Complex.I / (η : ℂ)) * t))
      (Complex.I * (k : ℂ)) x := by
    have h1 := (((hasDerivAt_const x (k : ℂ)).mul (hasDerivAt_ofReal x)).sub
      (hasDerivAt_const x (((c * k : ℂ) - Complex.I / (η : ℂ)) * t))).const_mul Complex.I
    convert h1 using 1
    ring
  convert hlin.cexp using 1
  ring

/-- For `η ≠ 0`, `dampedSolidWave k c η` satisfies the solid-region penalized advection equation
`solidAdvectionResidual c η (dampedSolidWave k c η) x t = 0`. -/
theorem solidAdvectionResidual_dampedSolidWave {k c η : ℝ} (hη : η ≠ 0) (x t : ℝ) :
    solidAdvectionResidual c η (dampedSolidWave k c η) x t = 0 := by
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  rw [solidAdvectionResidual_apply, advectionResidual_apply,
    (hasDerivAt_dampedSolidWave_time k c η x t).deriv,
    (hasDerivAt_dampedSolidWave_space k c η x t).deriv]
  have hfac : -(Complex.I * ((c * k : ℂ) - Complex.I / (η : ℂ))) * dampedSolidWave k c η x t +
      (c : ℂ) * ((Complex.I * (k : ℂ)) * dampedSolidWave k c η x t) +
      ((η⁻¹ : ℝ) : ℂ) * dampedSolidWave k c η x t =
      (-(Complex.I * ((c * k : ℂ) - Complex.I / (η : ℂ))) +
        (c : ℂ) * (Complex.I * (k : ℂ)) + ((η⁻¹ : ℝ) : ℂ)) * dampedSolidWave k c η x t := by
    ring
  rw [hfac]
  have hcoeff : -(Complex.I * ((c * k : ℂ) - Complex.I / (η : ℂ))) +
      (c : ℂ) * (Complex.I * (k : ℂ)) + ((η⁻¹ : ℝ) : ℂ) = 0 := by
    push_cast
    field_simp [hηc]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [hcoeff, zero_mul]

/-- Amplitude formula `‖dampedSolidWave k c η x t‖ = Real.exp (-t / η)` for `η ≠ 0`. -/
theorem norm_dampedSolidWave {k c η : ℝ} (hη : η ≠ 0) (x t : ℝ) :
    ‖dampedSolidWave k c η x t‖ = Real.exp (-t / η) := by
  rw [dampedSolidWave_eq_exp_mul_harmonicWave hη, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, norm_harmonicWave, mul_one]

/-- For positive penalization parameter `0 < η`, the amplitude `t ↦ ‖dampedSolidWave k c η x t‖`
is strictly decreasing on `ℝ`. -/
theorem norm_dampedSolidWave_strictAnti {k c η : ℝ} (hη : 0 < η) (x : ℝ) :
    StrictAnti (fun t ↦ ‖dampedSolidWave k c η x t‖) := by
  intro t₁ t₂ ht
  dsimp only
  rw [norm_dampedSolidWave hη.ne' x t₁, norm_dampedSolidWave hη.ne' x t₂, Real.exp_lt_exp]
  exact div_lt_div_of_pos_right (neg_lt_neg ht) hη

/-- For positive penalization parameter `0 < η`, the amplitude `t ↦ ‖dampedSolidWave k c η x t‖`
is strictly decreasing on every set `s : Set ℝ`. -/
theorem norm_dampedSolidWave_strictAntiOn {k c η : ℝ} (hη : 0 < η) (x : ℝ) (s : Set ℝ) :
    StrictAntiOn (fun t ↦ ‖dampedSolidWave k c η x t‖) s :=
  (norm_dampedSolidWave_strictAnti hη x).strictAntiOn s

/-- Temporal asymptotic decay: for `0 < η`, `‖dampedSolidWave k c η x t‖ → 0` as `t → ∞`. -/
theorem tendsto_norm_dampedSolidWave_atTop {k c η : ℝ} (hη : 0 < η) (x : ℝ) :
    Filter.Tendsto (fun t ↦ ‖dampedSolidWave k c η x t‖) Filter.atTop (𝓝 0) := by
  have heq : (fun t ↦ ‖dampedSolidWave k c η x t‖) = fun t ↦ Real.exp (-t / η) :=
    funext fun t ↦ norm_dampedSolidWave hη.ne' x t
  rw [heq]
  have hbot : Filter.Tendsto (fun t : ℝ ↦ -t / η) Filter.atTop Filter.atBot := by
    have hmul : Filter.Tendsto (fun t : ℝ ↦ (-(η⁻¹)) * t) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (inv_pos.mpr hη)) Filter.tendsto_id
    convert hmul using 1
    ext t
    ring
  exact Real.tendsto_exp_atBot.comp hbot

/-- Penalization limit at positive time: for `0 < t`, `‖dampedSolidWave k c η x t‖ → 0` as
`η → 0⁺`. -/
theorem tendsto_norm_dampedSolidWave_eta_nhdsWithin_zero {k c : ℝ} (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Filter.Tendsto (fun η ↦ ‖dampedSolidWave k c η x t‖) (𝓝[>] 0) (𝓝 0) := by
  have hev : (fun η ↦ ‖dampedSolidWave k c η x t‖) =ᶠ[𝓝[>] 0] fun η ↦ Real.exp (-t / η) := by
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    exact norm_dampedSolidWave hη.ne' x t
  refine (Real.tendsto_exp_atBot.comp ?_).congr' hev.symm
  have hinv : Filter.Tendsto (fun η : ℝ ↦ (-t) * η⁻¹) (𝓝[>] 0) Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ht) tendsto_inv_nhdsGT_zero
  convert hinv using 1
  ext η
  ring

end VolumePenalization

/-! ### Total error decomposition and convergence rates -/

section ErrorDecomposition

/-- Triangle inequality decomposing the total error `‖uExact - uEtaN‖` into the penalization error
`‖uExact - uEtaExact‖` and the discretization error `‖uEtaExact - uEtaN‖`. -/
theorem totalError_triangle_le {E : Type*} [NormedAddCommGroup E]
    (uExact uEtaExact uEtaN : E) :
    ‖uExact - uEtaN‖ ≤ ‖uExact - uEtaExact‖ + ‖uEtaExact - uEtaN‖ :=
  norm_sub_le_norm_sub_add_norm_sub uExact uEtaExact uEtaN

/-- Convergence of the total error to `0` as `(η, N) → (0⁺, ∞)` when the penalization error
decays as `C₁ * η ^ α` (`α > 0`) and the discretization error decays as `C₂ * N ^ (-β)`
(`β > 0`). -/
theorem tendsto_totalError_of_rates {E : Type*} [NormedAddCommGroup E]
    {uExact : E} {uEta : ℝ → E} {uNum : ℝ → ℕ → E} {C₁ C₂ α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hpen : ∀ᶠ η in 𝓝[>] 0, ‖uExact - uEta η‖ ≤ C₁ * η ^ α)
    (hdisc : ∀ᶠ p : ℝ × ℕ in (𝓝[>] 0) ×ˢ Filter.atTop,
      ‖uEta p.1 - uNum p.1 p.2‖ ≤ C₂ * (p.2 : ℝ) ^ (-β)) :
    Filter.Tendsto (fun p : ℝ × ℕ ↦ ‖uExact - uNum p.1 p.2‖)
      ((𝓝[>] 0) ×ˢ Filter.atTop) (𝓝 0) := by
  have hpen_tend : Filter.Tendsto (fun η : ℝ ↦ C₁ * η ^ α) (𝓝[>] 0) (𝓝 0) := by
    have hrpow : Filter.Tendsto (fun η : ℝ ↦ η ^ α) (𝓝[>] 0) (𝓝 0) := by
      have hc : Filter.Tendsto (fun η : ℝ ↦ η ^ α) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ α)) :=
        ((Real.continuous_rpow_const hα.le).continuousAt (x := 0)).tendsto.mono_left
          nhdsWithin_le_nhds
      simpa [Real.zero_rpow hα.ne'] using hc
    simpa [mul_zero] using hrpow.const_mul C₁
  have hdisc_tend : Filter.Tendsto (fun N : ℕ ↦ C₂ * (N : ℝ) ^ (-β)) Filter.atTop (𝓝 0) := by
    have hrpow : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-β)) Filter.atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hβ).comp tendsto_natCast_atTop_atTop
    simpa [mul_zero] using hrpow.const_mul C₂
  have hsum_tend : Filter.Tendsto (fun p : ℝ × ℕ ↦ C₁ * p.1 ^ α + C₂ * (p.2 : ℝ) ^ (-β))
      ((𝓝[>] 0) ×ˢ Filter.atTop) (𝓝 0) := by
    have h1 : Filter.Tendsto (fun p : ℝ × ℕ ↦ C₁ * p.1 ^ α)
        ((𝓝[>] 0) ×ˢ Filter.atTop) (𝓝 0) :=
      hpen_tend.comp Filter.tendsto_fst
    have h2 : Filter.Tendsto (fun p : ℝ × ℕ ↦ C₂ * (p.2 : ℝ) ^ (-β))
        ((𝓝[>] 0) ×ˢ Filter.atTop) (𝓝 0) :=
      hdisc_tend.comp Filter.tendsto_snd
    simpa using h1.add h2
  have hbound : ∀ᶠ p : ℝ × ℕ in (𝓝[>] 0) ×ˢ Filter.atTop,
      ‖uExact - uNum p.1 p.2‖ ≤ C₁ * p.1 ^ α + C₂ * (p.2 : ℝ) ^ (-β) := by
    have hpen_prod : ∀ᶠ p : ℝ × ℕ in (𝓝[>] 0) ×ˢ Filter.atTop,
        ‖uExact - uEta p.1‖ ≤ C₁ * p.1 ^ α := Filter.tendsto_fst.eventually hpen
    filter_upwards [hpen_prod, hdisc] with p hp1 hp2
    exact (totalError_triangle_le uExact (uEta p.1) (uNum p.1 p.2)).trans (add_le_add hp1 hp2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound

end ErrorDecomposition

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for `harmonicWave` solving the advection equation at `c = 2`,
`k = 3`, `ω = 6`, `(x, t) = (1, 1)`, paired with a non-solution check at `ω = 5`. -/
theorem witness_harmonicWave_advection :
    harmonicWave 3 6 1 0 = Complex.exp (Complex.I * 3) ∧
      advectionResidual 2 (harmonicWave 3 6) 1 1 = 0 ∧
      ‖harmonicWave 3 6 1 1‖ = 1 ∧
      advectionResidual 2 (harmonicWave 3 5) 1 1 ≠ 0 := by
  refine ⟨?_, ?_, norm_harmonicWave 3 6 1 1, ?_⟩
  · rw [harmonicWave_at_zero]
    push_cast
    norm_num
  · exact advectionResidual_harmonicWave (by norm_num) 1 1
  · intro h
    rw [advectionResidual_harmonicWave_eq_zero_iff] at h
    norm_num at h

/-- Concrete non-vacuity witness for `dampedSolidWave` inside the solid region `Ωs(t) = [0, 1]`
with `c = 2`, `k = 3`, `η = 1 / 2`, verifying the penalized PDE and strict temporal decay. -/
theorem witness_dampedSolidWave_decay :
    let Ωs : ℝ → Set ℝ := fun _ ↦ Set.Icc 0 1
    penalizedAdvectionResidual 2 (1 / 2) 0 (timeSolidMask Ωs) (dampedSolidWave 3 2 (1 / 2))
        (1 / 2) 1 = 0 ∧
      solidAdvectionResidual 2 (1 / 2) (dampedSolidWave 3 2 (1 / 2)) (1 / 2) 1 = 0 ∧
      ‖dampedSolidWave 3 2 (1 / 2) (1 / 2) 2‖ < ‖dampedSolidWave 3 2 (1 / 2) (1 / 2) 1‖ ∧
      ‖dampedSolidWave 3 2 (1 / 2) (1 / 2) 1‖ < ‖dampedSolidWave 3 2 (1 / 2) (1 / 2) 0‖ := by
  intro Ωs
  have hη : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hηpos : (0 : ℝ) < 1 / 2 := by norm_num
  have hmem : (1 / 2 : ℝ) ∈ Ωs 1 := by simp [Ωs]; norm_num
  have hsol : solidAdvectionResidual 2 (1 / 2) (dampedSolidWave 3 2 (1 / 2)) (1 / 2) 1 = 0 :=
    solidAdvectionResidual_dampedSolidWave hη (1 / 2) 1
  refine ⟨?_, hsol, ?_, ?_⟩
  · rw [penalizedAdvectionResidual_eq_solidAdvectionResidual_of_mem hmem rfl]
    exact hsol
  · exact norm_dampedSolidWave_strictAnti hηpos (1 / 2) (by norm_num)
  · exact norm_dampedSolidWave_strictAnti hηpos (1 / 2) (by norm_num)

/-- Concrete non-vacuity witness instantiating `tendsto_totalError_of_rates` with Dirichlet
penalization rate `α = 1 / 2` and discretization rate `β = 1`. -/
theorem witness_totalError_convergence :
    let uExact : ℝ := 1
    let uNum : ℝ → ℕ → ℝ := fun η N ↦ 1 - Real.sqrt η - (N : ℝ)⁻¹
    Filter.Tendsto (fun p : ℝ × ℕ ↦ ‖uExact - uNum p.1 p.2‖)
      ((𝓝[>] 0) ×ˢ Filter.atTop) (𝓝 0) := by
  intro uExact uNum
  let uEta : ℝ → ℝ := fun η ↦ 1 - Real.sqrt η
  refine tendsto_totalError_of_rates (uEta := uEta) (C₁ := 1) (C₂ := 1) (α := 1 / 2) (β := 1)
    (by norm_num) (by norm_num) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with η _
    have hsub : uExact - uEta η = Real.sqrt η := by simp [uExact, uEta]
    rw [hsub, Real.norm_of_nonneg (Real.sqrt_nonneg η), Real.sqrt_eq_rpow, one_mul]
  · refine Filter.Eventually.of_forall fun p ↦ ?_
    have hsub : uEta p.1 - uNum p.1 p.2 = (p.2 : ℝ)⁻¹ := by simp [uEta, uNum]
    rw [hsub, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p.2)),
      Real.rpow_neg_one, one_mul]

end Witnesses

end Papers.arxiv_2107_10155
