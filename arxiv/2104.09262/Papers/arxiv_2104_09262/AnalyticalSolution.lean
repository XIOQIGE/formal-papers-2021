module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Jirásek, Emma La Malfa Ribolla,
   Martin Horák, "Efficient formulation of a geometrically nonlinear beam element",
   arXiv:2104.09262v1, https://arxiv.org/abs/2104.09262. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09262.EllipticTransformations
public import Papers.arxiv_2104_09262.FundamentalEquations

import Mathlib.Analysis.ODE.ExistUnique

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Algebraic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Analytical Solution of the Geometrically Nonlinear Inextensible Beam Element

Closed-form analytical theory of the planar inextensible beam element (Section 2.4 and
Appendices A.3–A.4) from Jirásek, La Malfa Ribolla, and Horák (`arXiv:2104.09262v1`), under
standard Lean axioms (`wileyNJD-AMA.tex`).
* Section 2.4 (`\label{sec:analytical}`, `\label{eq:284z}`–`\label{eq287z}`):
  `inextensibleRotationSuperunit`, `sectionDispU`, `sectionDispW`,
  `inextensibleDispUSuperunit_eq_sectionDispU`, `inextensibleDispWSuperunit_eq_sectionDispW`,
  `isInextensibleBeamODE_superunit`.
* Appendix A.3 (`\label{ee270}`–`\label{eq:tilb}`): `subunitInitA`, `subunitRateB`,
  `inextensibleLegendreF_eq_coord`, `inextensibleRotationSubunit_of_ode`,
  `inextensibleRotationSubunit`, `inextensibleDispUSubunit`, `inextensibleDispWSubunit`,
  `inextensibleDispUSuperunit`, `inextensibleDispWSuperunit`, `isInextensibleBeamODE_subunit`,
  superunit/subunit equivalence, `superunit_tildeK_eq`, `superunit_tildeA_eq`,
  `superunit_tildeB_eq`, `inextensible_solution_unique`.
* Appendix A.4: `uniaxialTension_solution`, `pureBendingRotation`,
  `pureBending_solution`, `analyticalSolution_nondegenerate_witness`. Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2104_09262
open _root_.Real Filter MeasureTheory intervalIntegral Set TauCeti TauCeti.Real
open scoped Topology
private lemma real_sign_sq_of_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.sign x ^ 2 = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero x hx with h | h <;> simp [h]

/-! ### Appendix A.3 & Section 2.4: Rotation and displacement functions -/

private lemma abs_tanh_lt_one (u : ℝ) : |_root_.Real.tanh u| < 1 := abs_lt.2
  ⟨by linarith [_root_.Real.tanh_lt_one (-u), _root_.Real.tanh_neg u], _root_.Real.tanh_lt_one u⟩

private lemma one_sub_tanh_sq' (u : ℝ) :
    1 - _root_.Real.tanh u ^ 2 = (_root_.Real.cosh u)⁻¹ ^ 2 := by
  rw [_root_.Real.one_sub_tanh_sq u, one_div, ← inv_pow]

private lemma abs_inv_mul_jacobiSn_lt_one {k : ℝ} (hk : 1 < k ^ 2) (u : ℝ) :
    |k⁻¹ * jacobiSn k⁻¹ (k * u)| < 1 := by
  rw [abs_mul, jacobiSn_def]; refine (mul_le_mul_of_nonneg_left (abs_sin_le_one _)
    (abs_nonneg _)).trans_lt ?_
  rw [abs_inv, mul_one]; exact inv_lt_one_of_one_lt₀ (by nlinarith [sq_abs k, abs_nonneg k])

private lemma abs_mul_jacobiSnExt_lt_one {k_tilde : ℝ} (hk : k_tilde ^ 2 < 1) (u : ℝ) :
    |k_tilde * jacobiSnExt k_tilde u| < 1 := by
  rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (abs_jacobiSnExt_le_one _ _) (abs_nonneg _))
    |>.trans_lt (by rw [mul_one]; exact (sq_lt_one_iff_abs_lt_one (a := k_tilde)).1 hk)

private lemma cos_arcsin_mul_jacobiSnExt {k_tilde : ℝ} (hk : k_tilde ^ 2 < 1) (u : ℝ) :
    cos (arcsin (k_tilde * jacobiSnExt k_tilde u)) = jacobiDnExt k_tilde u := by
  rw [cos_arcsin, mul_pow, show 1 - k_tilde ^ 2 * jacobiSnExt k_tilde u ^ 2 =
      jacobiDnExt k_tilde u ^ 2 by linarith [jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq k_tilde u],
    sqrt_sq (jacobiDnExt_pos_of_sq_le_one hk.le u).le]

/-- Universal sine-amplitude identity `sin (am_ext(u, k)) = sn_ext(u, k)` for all `k u : ℝ`. -/
@[simp] theorem sin_jacobiAmExt (k u : ℝ) : sin (jacobiAmExt k u) = jacobiSnExt k u := by
  rcases lt_trichotomy (k ^ 2) 1 with hk | hk | hk
  · rw [jacobiAmExt_of_sq_lt_one hk, jacobiSnExt_of_sq_lt_one hk, jacobiSn_def]
  · rw [jacobiAmExt_of_sq_eq_one hk, jacobiSnExt_of_sq_eq_one hk,
      sin_arcsin (neg_le_of_abs_le (abs_tanh_lt_one u).le) (le_of_abs_le (abs_tanh_lt_one u).le)]
  · have h := (abs_inv_mul_jacobiSn_lt_one hk u).le
    rw [jacobiAmExt_of_one_lt_sq hk, jacobiSnExt_of_one_lt_sq hk,
      sin_arcsin (neg_le_of_abs_le h) (le_of_abs_le h)]

/-- Universal cosine-amplitude identity `cos (am_ext(u, k)) = cn_ext(u, k)` for all `k u : ℝ`. -/
@[simp] theorem cos_jacobiAmExt (k u : ℝ) : cos (jacobiAmExt k u) = jacobiCnExt k u := by
  rcases lt_trichotomy (k ^ 2) 1 with hk | hk | hk
  · rw [jacobiAmExt_of_sq_lt_one hk, jacobiCnExt_of_sq_lt_one hk, jacobiCn_def]
  · rw [jacobiAmExt_of_sq_eq_one hk, jacobiCnExt_of_sq_eq_one hk, cos_arcsin, one_sub_tanh_sq',
      sqrt_sq (inv_pos.2 (_root_.Real.cosh_pos u)).le]
  · have hkinv : (k⁻¹) ^ 2 < 1 := by rw [inv_pow]; exact inv_lt_one_of_one_lt₀ hk
    rw [jacobiAmExt_of_one_lt_sq hk, jacobiCnExt_of_one_lt_sq hk, cos_arcsin, mul_pow,
      ← jacobiDn_sq hkinv.le, sqrt_sq (jacobiDn_pos hkinv _).le]

/-- Universal derivative `am_ext'(u, k) = dn_ext(u, k)` for every real modulus `k : ℝ`. -/
theorem hasDerivAt_jacobiAmExt (k u : ℝ) : HasDerivAt (jacobiAmExt k) (jacobiDnExt k u) u := by
  rcases lt_trichotomy (k ^ 2) 1 with hk | hk | hk
  · rw [show jacobiAmExt k = jacobiAm k from funext (jacobiAmExt_of_sq_lt_one hk),
      jacobiDnExt_of_sq_lt_one hk]; exact hasDerivAt_jacobiAm hk u
  · rw [show jacobiAmExt k = fun v ↦ arcsin (_root_.Real.tanh v) from
        funext (jacobiAmExt_of_sq_eq_one hk), jacobiDnExt_of_sq_eq_one hk]
    have hlt := abs_lt.1 (abs_tanh_lt_one u); refine ((hasDerivAt_arcsin hlt.1.ne' hlt.2.ne).comp
      u (_root_.Real.hasDerivAt_tanh u)).congr_deriv ?_
    rw [one_sub_tanh_sq', sqrt_sq (inv_pos.2 (_root_.Real.cosh_pos u)).le]; field_simp
  · have hk0 : k ≠ 0 := by rintro rfl; norm_num at hk
    have hkinv : (k⁻¹) ^ 2 < 1 := by rw [inv_pow]; exact inv_lt_one_of_one_lt₀ hk
    rw [show jacobiAmExt k = fun v ↦ arcsin (k⁻¹ * jacobiSn k⁻¹ (k * v)) from
        funext (jacobiAmExt_of_one_lt_sq hk), jacobiDnExt_of_one_lt_sq hk]
    have hdn_pos := jacobiDn_pos hkinv (k * u)
    have hlt := abs_lt.1 (abs_inv_mul_jacobiSn_lt_one hk u)
    refine ((hasDerivAt_arcsin hlt.1.ne' hlt.2.ne).comp u (((hasDerivAt_jacobiSn hkinv
      (k * u)).comp u (by simpa using (hasDerivAt_id u).const_mul k)).const_mul k⁻¹)).congr_deriv ?_
    rw [show 1 - (k⁻¹ * jacobiSn k⁻¹ (k * u)) ^ 2 = jacobiDn k⁻¹ (k * u) ^ 2 by
      rw [mul_pow, ← jacobiDn_sq hkinv.le], sqrt_sq hdn_pos.le]; field_simp [hk0, hdn_pos.ne']

/-- Derivative `(E_J(am_ext(u, k), k))' = dn_ext(u, k)^2` for `k ^ 2 ≤ 1`. -/
theorem hasDerivAt_legendreE_jacobiAmExt {k : ℝ} (hk : k ^ 2 ≤ 1) (u : ℝ) :
    HasDerivAt (fun v ↦ legendreE (jacobiAmExt k v) k) (jacobiDnExt k u ^ 2) u := by
  refine ((hasDerivAt_legendreE k (jacobiAmExt k u)).comp u
    (hasDerivAt_jacobiAmExt k u)).congr_deriv ?_
  rw [show 1 - k ^ 2 * sin (jacobiAmExt k u) ^ 2 = jacobiDnExt k u ^ 2 by
      rw [sin_jacobiAmExt]; linarith [jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq k u],
    ← sqrt_eq_rpow, sqrt_sq (jacobiDnExt_pos_of_sq_le_one hk u).le, sq]

/-- Sectional rotation `φ(x) = 2 am_ext(a + b x, k) - α`. -/
noncomputable def inextensibleRotationSubunit (k a b α x : ℝ) : ℝ :=
  2 * jacobiAmExt k (a + b * x) - α

/-- Unfolding identity for `inextensibleRotationSubunit`. -/
theorem inextensibleRotationSubunit_def (k a b α x : ℝ) :
    inextensibleRotationSubunit k a b α x = 2 * jacobiAmExt k (a + b * x) - α := rfl

/-- Initial elliptic-argument constant `a = F_J((φ_a + α) / 2, k)` for the subunit rotation. -/
noncomputable def subunitInitA (φ_a α k : ℝ) : ℝ := legendreF ((φ_a + α) / 2) k

/-- Unfolding identity for `subunitInitA`. -/
theorem subunitInitA_def (φ_a α k : ℝ) : subunitInitA φ_a α k = legendreF ((φ_a + α) / 2) k := rfl

/-- Argument rate `b = (√(c₁ + A) / 2) * sgn(κ_a)` for the subunit rotation. -/
noncomputable def subunitRateB (c₁ A κ_a : ℝ) : ℝ := (√(c₁ + A) / 2) * Real.sign κ_a

/-- Unfolding identity for `subunitRateB`. -/
theorem subunitRateB_def (c₁ A κ_a : ℝ) :
    subunitRateB c₁ A κ_a = (√(c₁ + A) / 2) * Real.sign κ_a := rfl

/-- Sine of `inextensibleRotationSubunit` via `sn_ext` and `cn_ext`. -/
theorem sin_inextensibleRotationSubunit_eq (k a b α x : ℝ) :
    sin (inextensibleRotationSubunit k a b α x) =
      2 * cos α * jacobiSnExt k (a + b * x) * jacobiCnExt k (a + b * x) -
        sin α * (1 - 2 * jacobiSnExt k (a + b * x) ^ 2) := by
  rw [inextensibleRotationSubunit_def, sin_sub, sin_two_mul, cos_two_mul', sin_jacobiAmExt,
    cos_jacobiAmExt]; linear_combination -(sin α) * jacobiSnExt_sq_add_jacobiCnExt_sq k (a + b * x)

/-- Cosine of `inextensibleRotationSubunit` via `sn_ext` and `cn_ext`. -/
theorem cos_inextensibleRotationSubunit_eq (k a b α x : ℝ) :
    cos (inextensibleRotationSubunit k a b α x) =
      2 * sin α * jacobiSnExt k (a + b * x) * jacobiCnExt k (a + b * x) +
        cos α * (1 - 2 * jacobiSnExt k (a + b * x) ^ 2) := by
  rw [inextensibleRotationSubunit_def, cos_sub, sin_two_mul, cos_two_mul', sin_jacobiAmExt,
    cos_jacobiAmExt]; linear_combination (cos α) * jacobiSnExt_sq_add_jacobiCnExt_sq k (a + b * x)

/-- Axial centerline displacement `u_s(x)` in the subunit representation. -/
noncomputable def inextensibleDispUSubunit (k a b α C_u x : ℝ) : ℝ :=
  C_u - x - (2 / (b * k ^ 2)) * jacobiDnExt k (a + b * x) * sin α +
    ((2 / (b * k ^ 2)) * legendreE (jacobiAmExt k (a + b * x)) k + x - 2 * x / k ^ 2) * cos α

/-- Transverse centerline displacement `w_s(x)` in the subunit representation. -/
noncomputable def inextensibleDispWSubunit (k a b α C_w x : ℝ) : ℝ :=
  C_w + (2 / (b * k ^ 2)) * jacobiDnExt k (a + b * x) * cos α +
    ((2 / (b * k ^ 2)) * legendreE (jacobiAmExt k (a + b * x)) k + x - 2 * x / k ^ 2) * sin α

private lemma hasDerivAt_linear_arg (a b x : ℝ) : HasDerivAt (fun t : ℝ ↦ a + b * t) b x := by
  simpa using (hasDerivAt_id x).const_mul b |>.const_add a

private lemma ode_polar_eq {EI : ℝ} (hEI : 0 < EI) (X_ab Z_ab r φ : ℝ)
    (hr : r = forceResultant X_ab Z_ab / EI) :
    EI * (-r * sin (φ + forceAngle X_ab Z_ab)) + X_ab * sin φ + Z_ab * cos φ = 0 := by
  rw [show EI * (-r * sin (φ + forceAngle X_ab Z_ab)) + X_ab * sin φ + Z_ab * cos φ =
    sin φ * (X_ab - (EI * r) * cos (forceAngle X_ab Z_ab)) +
      cos φ * (Z_ab - (EI * r) * sin (forceAngle X_ab Z_ab)) by rw [sin_add]; ring,
    show EI * r = forceResultant X_ab Z_ab by rw [hr]; field_simp [hEI.ne'],
    forceResultant_mul_cos_forceAngle, forceResultant_mul_sin_forceAngle]; ring

private lemma hasDerivAt_dispCore {k : ℝ} (hk : k ^ 2 ≤ 1) (c₁ c₂ a b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c₁ * legendreE (jacobiAmExt k (a + b * t)) k + c₂ * t)
      (c₁ * b * jacobiDnExt k (a + b * x) ^ 2 + c₂) x := by
  have h1 := ((hasDerivAt_legendreE_jacobiAmExt hk (a + b * x)).comp x
    (hasDerivAt_linear_arg a b x)).const_mul c₁
  exact (h1.add ((hasDerivAt_id x).const_mul c₂)).congr_deriv (by ring)

/-- First derivative of `inextensibleRotationSubunit`: `φ'(x) = 2 b dn_ext(a + b x, k)`. -/
theorem hasDerivAt_inextensibleRotationSubunit (k a b α x : ℝ) :
    HasDerivAt (inextensibleRotationSubunit k a b α) (2 * b * jacobiDnExt k (a + b * x)) x := by
  have h1 := (hasDerivAt_jacobiAmExt k (a + b * x)).comp x (hasDerivAt_linear_arg a b x)
  exact ((h1.const_mul 2).sub_const α).congr_deriv (by ring)

/-- Second derivative of `inextensibleRotationSubunit`: `φ''(x) = -b^2 k^2 sin(φ(x) + α)`. -/
theorem hasDerivAt_snd_inextensibleRotationSubunit (k a b α x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 2 * b * jacobiDnExt k (a + b * t))
      (-b ^ 2 * k ^ 2 * sin (inextensibleRotationSubunit k a b α x + α)) x := by
  refine (((hasDerivAt_jacobiDnExt k (a + b * x)).comp x
    (hasDerivAt_linear_arg a b x)).const_mul (2 * b)).congr_deriv ?_
  rw [inextensibleRotationSubunit_def, sub_add_cancel, sin_two_mul, sin_jacobiAmExt,
    cos_jacobiAmExt]; ring

/-- Verification that `inextensibleRotationSubunit` solves `EI φ'' + X_ab sin φ + Z_ab cos φ = 0`
whenever `b^2 k^2 = F_ab / EI` and `α = forceAngle X_ab Z_ab`. -/
theorem inextensibleRotationSubunit_ode {EI : ℝ} (hEI : 0 < EI) (X_ab Z_ab k a b x : ℝ)
    (hbk : b ^ 2 * k ^ 2 = forceResultant X_ab Z_ab / EI) :
    let α := forceAngle X_ab Z_ab; let φ := inextensibleRotationSubunit k a b α x
    EI * (-b ^ 2 * k ^ 2 * sin (φ + α)) + X_ab * sin φ + Z_ab * cos φ = 0 := by
  intro α φ; simpa [neg_mul] using ode_polar_eq hEI X_ab Z_ab (b ^ 2 * k ^ 2) φ hbk

private lemma jacobiDnExt_sq (k u : ℝ) : jacobiDnExt k u ^ 2 = 1 - k ^ 2 * jacobiSnExt k u ^ 2 := by
  linarith [jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq k u]

/-- Kinematic axial derivative `u_s'(x) = cos φ(x) - 1` for `inextensibleDispUSubunit`. -/
theorem hasDerivAt_inextensibleDispUSubunit {k b : ℝ} (hk : k ^ 2 ≤ 1) (hb : b ≠ 0) (hk0 : k ≠ 0)
    (a α C_u x : ℝ) : HasDerivAt (inextensibleDispUSubunit k a b α C_u)
      (cos (inextensibleRotationSubunit k a b α x) - 1) x := by
  have h := (((hasDerivAt_id x).const_sub C_u).sub ((((hasDerivAt_jacobiDnExt k (a + b * x)).comp x
    (hasDerivAt_linear_arg a b x)).const_mul (2 / (b * k ^ 2))).mul_const (sin α))).add
    ((hasDerivAt_dispCore hk (2 / (b * k ^ 2)) (1 - 2 / k ^ 2) a b x).mul_const (cos α))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t ↦ by
    simp only [inextensibleDispUSubunit, Pi.sub_apply, Pi.add_apply, Function.comp_apply, id_eq]
    ring)
  rw [inextensibleRotationSubunit_def, sub_add_eq_add_sub, cos_sub, cos_two_mul', sin_two_mul,
    sin_jacobiAmExt, cos_jacobiAmExt, jacobiDnExt_sq]; field_simp [hb, hk0]
  linear_combination -k ^ 2 * cos α * jacobiSnExt_sq_add_jacobiCnExt_sq k (a + b * x)

/-- Kinematic transverse derivative `w_s'(x) = -sin φ(x)` for `inextensibleDispWSubunit`. -/
theorem hasDerivAt_inextensibleDispWSubunit {k b : ℝ} (hk : k ^ 2 ≤ 1) (hb : b ≠ 0) (hk0 : k ≠ 0)
    (a α C_w x : ℝ) : HasDerivAt (inextensibleDispWSubunit k a b α C_w)
      (-sin (inextensibleRotationSubunit k a b α x)) x := by
  have h := ((hasDerivAt_const x C_w).add ((((hasDerivAt_jacobiDnExt k (a + b * x)).comp x
    (hasDerivAt_linear_arg a b x)).const_mul (2 / (b * k ^ 2))).mul_const (cos α))).add
    ((hasDerivAt_dispCore hk (2 / (b * k ^ 2)) (1 - 2 / k ^ 2) a b x).mul_const (sin α))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t ↦ by
    simp only [inextensibleDispWSubunit, Pi.add_apply, Function.comp_apply]; ring)
  rw [inextensibleRotationSubunit_def, sin_sub, cos_two_mul', sin_two_mul,
    sin_jacobiAmExt, cos_jacobiAmExt, jacobiDnExt_sq]; simp only [zero_add]; field_simp [hb, hk0]
  linear_combination -k ^ 2 * sin α * jacobiSnExt_sq_add_jacobiCnExt_sq k (a + b * x)

private lemma isInextensibleBeamODE_of_derivs {EI : ℝ} (hEI : 0 < EI) (X_ab Z_ab M_ab L : ℝ)
    {u_s w_s φ φ' : ℝ → ℝ} (hφ : ∀ x : ℝ, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x : ℝ, HasDerivAt φ' (-(X_ab * sin (φ x) + Z_ab * cos (φ x)) / EI) x)
    (hu : ∀ x : ℝ, HasDerivAt u_s (cos (φ x) - 1) x)
    (hw : ∀ x : ℝ, HasDerivAt w_s (-sin (φ x)) x) (hM0 : -M_ab = EI * φ' 0) :
    IsInextensibleBeamODE EI X_ab Z_ab M_ab (u_s 0) (w_s 0) L u_s w_s φ := by
  let g : ℝ → ℝ := fun t ↦ EI * φ' t - (-M_ab + X_ab * (w_s t - w_s 0) - Z_ab * (t + u_s t - u_s 0))
  have hg : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ (((hφ' t).const_mul EI).sub
    ((((hw t).sub_const _).const_mul X_ab).const_add (-M_ab) |>.sub
      ((((hasDerivAt_id t).add (hu t)).sub_const _).const_mul Z_ab))).congr_deriv
      (by field_simp [hEI.ne']; ring)
  have hg0 : ∀ x : ℝ, g x = 0 := fun x ↦
    (is_const_of_deriv_eq_zero (fun t ↦ (hg t).differentiableAt) (fun t ↦ (hg t).deriv) x 0).trans
      (by simp [g, hM0])
  rw [isInextensibleBeamODE_iff]; refine ⟨hEI.ne', fun x _ ↦ ⟨(hφ x).differentiableAt,
    (hu x).differentiableAt, (hw x).differentiableAt, ?_, (hu x).deriv, (hw x).deriv⟩⟩
  have hgx := hg0 x; dsimp only [g] at hgx; rw [(hφ x).deriv]
  exact (eq_div_iff hEI.ne').2 (by linarith)

/-- The subunit analytical fields `(inextensibleDispUSubunit, inextensibleDispWSubunit,
inextensibleRotationSubunit)` satisfy `IsInextensibleBeamODE` on `[0, L]`. -/
theorem isInextensibleBeamODE_subunit {EI k b : ℝ} (hEI : 0 < EI) (hk : k ^ 2 ≤ 1)
    (hb : b ≠ 0) (hk0 : k ≠ 0) (X_ab Z_ab M_ab a C_u C_w L : ℝ)
    (hbk : b ^ 2 * k ^ 2 = forceResultant X_ab Z_ab / EI)
    (hM0 : -M_ab = EI * (2 * b * jacobiDnExt k a)) :
    let α := forceAngle X_ab Z_ab; let u_s := inextensibleDispUSubunit k a b α C_u
    let w_s := inextensibleDispWSubunit k a b α C_w; let φ := inextensibleRotationSubunit k a b α
    IsInextensibleBeamODE EI X_ab Z_ab M_ab (u_s 0) (w_s 0) L u_s w_s φ :=
  isInextensibleBeamODE_of_derivs hEI X_ab Z_ab M_ab L
    (hasDerivAt_inextensibleRotationSubunit k a b _)
    (fun t ↦ (hasDerivAt_snd_inextensibleRotationSubunit k a b _ t).congr_deriv
      ((eq_div_iff hEI.ne').2 (by
        have hode := inextensibleRotationSubunit_ode hEI X_ab Z_ab k a b t hbk
        dsimp only at hode; linarith)))
    (hasDerivAt_inextensibleDispUSubunit hk hb hk0 a _ C_u)
    (hasDerivAt_inextensibleDispWSubunit hk hb hk0 a _ C_w)
    (by simpa only [mul_zero, add_zero] using hM0)

private lemma c1_add_A_pos' {EI : ℝ} (hEI : 0 < EI) (X_ab Z_ab φ_a κ_a : ℝ)
    (hden : 0 < 2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2) :
    0 < (κ_a ^ 2 + 2 * leftNormalForce X_ab Z_ab φ_a / EI) + 2 * forceResultant X_ab Z_ab / EI := by
  rw [show (κ_a ^ 2 + 2 * leftNormalForce X_ab Z_ab φ_a / EI) + 2 * forceResultant X_ab Z_ab / EI =
    (2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2) / EI by
      field_simp; ring]; exact div_pos hden hEI

lemma firstIntegral_inextensible {EI : ℝ} (hEI : 0 < EI) (X_ab Z_ab φ_a κ_a t : ℝ)
    (hden : 0 < 2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2)
    {φ φ' : ℝ → ℝ} (hφ : ∀ s ∈ uIcc 0 t, HasDerivAt φ (φ' s) s)
    (hφ' : ∀ s ∈ uIcc 0 t, HasDerivAt φ' (-(X_ab * sin (φ s) + Z_ab * cos (φ s)) / EI) s)
    (h0 : φ 0 = φ_a) (h0' : φ' 0 = κ_a) :
    let F_ab := forceResultant X_ab Z_ab; let N_ab := leftNormalForce X_ab Z_ab φ_a
    let α := forceAngle X_ab Z_ab; let c₁ := κ_a ^ 2 + 2 * N_ab / EI
    let A := 2 * F_ab / EI; let k := ellipticModulus EI X_ab Z_ab φ_a κ_a
    φ' t ^ 2 = (c₁ + A) * (1 - k ^ 2 * sin ((φ t + α) / 2) ^ 2) := by
  intro F_ab N_ab α c₁ A k
  have hfi := firstIntegral_of_secondOrderODE (x₀ := 0) (x := t)
    (hasDerivAt_inextensiblePotential EI X_ab Z_ab) hφ
    (fun y hy ↦ (hφ' y hy).congr_deriv (by ring))
  have hrad := inextensibleRadicand_eq hEI X_ab Z_ab φ_a κ_a (φ t) hden
  dsimp only at hrad; rw [h0, h0'] at hfi
  rw [← hrad, show φ' t ^ 2 = κ_a ^ 2 + 2 * inextensiblePotential EI X_ab Z_ab φ_a -
      2 * inextensiblePotential EI X_ab Z_ab (φ t) by linarith,
    inextensiblePotential_def, inextensiblePotential_def, leftNormalForce_def]; ring

/- Integrability of the first-kind Legendre integrand on `0..φ` for `1 < k` and
`|φ| ≤ arcsin (1 / k)`, including the turning-point singularities `φ = ±arcsin (1 / k)`. -/
private theorem intervalIntegrable_legendreF_integrand_of_one_lt {k φ : ℝ}
    (hk : 1 < k) (hφ : |φ| ≤ arcsin (1 / k)) :
    IntervalIntegrable (fun θ ↦ (1 - k ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ)) volume 0 φ := by
  have hk0 : 0 < k := by linarith
  have hkinv : (k⁻¹) ^ 2 < 1 := by rw [inv_pow]; exact inv_lt_one_of_one_lt₀ (by nlinarith)
  have harc_le : arcsin (1 / k) ≤ π / 2 := arcsin_le_pi_div_two (1 / k)
  have hφ_pi : |φ| ≤ π / 2 := hφ.trans harc_le
  have hsin_abs : |sin φ| ≤ 1 / k := by
    have h1 : |sin φ| = sin |φ| := by
      rcases le_or_gt 0 φ with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h
          (by linarith [abs_of_nonneg h ▸ hφ_pi, pi_pos]))]
      · rw [abs_of_neg h, ← abs_neg (sin φ), ← sin_neg, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi
          (by linarith) (by linarith [abs_of_neg h ▸ hφ_pi, pi_pos]))]
    rw [h1]; exact (sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg φ, pi_pos])
      harc_le hφ) |>.trans_eq (sin_arcsin (by linarith [div_nonneg zero_le_one hk0.le])
        ((div_le_one hk0).2 hk.le))
  have hksin : |k * sin φ| ≤ 1 := by
    rw [abs_mul, abs_of_pos hk0]
    exact (mul_le_mul_of_nonneg_left hsin_abs hk0.le).trans_eq (mul_one_div_cancel hk0.ne')
  have halg : IntervalIntegrable
      (fun s : ℝ ↦ ((1 - s ^ 2) * (1 - k⁻¹ ^ 2 * s ^ 2)) ^ (-1 / 2 : ℝ)) volume 0 (k * sin φ) :=
    ((integrableOn_legendreF_algebraic_integrand hkinv).mono_set
      (uIcc_subset_Icc (by norm_num) (abs_le.mp hksin))).intervalIntegrable
  have hcomp : IntervalIntegrable (fun t : ℝ ↦
      ((1 - (k * t) ^ 2) * (1 - k⁻¹ ^ 2 * (k * t) ^ 2)) ^ (-1 / 2 : ℝ)) volume 0 (sin φ) := by
    simpa [zero_div, mul_div_cancel_left₀ _ hk0.ne'] using halg.comp_mul_left (c := k)
  have heq : (uIoo (0 : ℝ) (sin φ)).EqOn
      (fun t ↦ ((1 - (k * t) ^ 2) * (1 - k⁻¹ ^ 2 * (k * t) ^ 2)) ^ (-1 / 2 : ℝ))
      (fun t ↦ (1 - t ^ 2) ^ (-1 / 2 : ℝ) • (1 - k ^ 2 * t ^ 2) ^ (-1 / 2 : ℝ)) := fun t ht ↦ by
    have ht_abs : |t| ≤ 1 / k := abs_le.mpr (uIcc_subset_Icc
      ⟨by linarith [div_pos zero_lt_one hk0], div_nonneg zero_le_one hk0.le⟩
      (abs_le.mp hsin_abs) (Ioo_subset_Icc_self ht))
    have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith [abs_le.mp ht_abs, (div_le_one hk0).2 hk.le]
    have h2 : 0 ≤ 1 - k ^ 2 * t ^ 2 := by
      have hkt : |k * t| ≤ 1 := by
        rw [abs_mul, abs_of_pos hk0]
        exact (mul_le_mul_of_nonneg_left ht_abs hk0.le).trans_eq (mul_one_div_cancel hk0.ne')
      nlinarith [abs_le.mp hkt]
    dsimp only; rw [show 1 - k⁻¹ ^ 2 * (k * t) ^ 2 = 1 - t ^ 2 by field_simp [hk0.ne'],
      mul_comm (1 - (k * t) ^ 2) (1 - t ^ 2), show (k * t) ^ 2 = k ^ 2 * t ^ 2 by ring,
      smul_eq_mul, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, rpow_neg (mul_nonneg h1 h2),
      rpow_neg h1, rpow_neg h2]; simp_rw [← sqrt_eq_rpow]; rw [sqrt_mul h1, mul_inv]
  have hiff := intervalIntegrable_comp_sin_iff (E := ℝ) (a := 0) (b := φ)
    (abs_zero.trans_le pi_div_two_pos.le) hφ_pi (fun t ↦ (1 - k ^ 2 * t ^ 2) ^ (-1 / 2 : ℝ))
  rw [sin_zero] at hiff; exact hiff.mpr (hcomp.congr_uIoo heq)

/-- Turning-point amplitude bound along a solution of the inextensible rotation ODE on
`uIcc 0 t`. -/
theorem abs_half_add_forceAngle_le_arcsin {EI : ℝ} (hEI : 0 < EI) (X_ab Z_ab φ_a κ_a t : ℝ)
    (hden : 0 < 2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2)
    (hk : 1 < ellipticModulus EI X_ab Z_ab φ_a κ_a) {φ φ' : ℝ → ℝ}
    (hφ : ∀ s ∈ uIcc 0 t, HasDerivAt φ (φ' s) s)
    (hφ' : ∀ s ∈ uIcc 0 t, HasDerivAt φ' (-(X_ab * sin (φ s) + Z_ab * cos (φ s)) / EI) s)
    (h0 : φ 0 = φ_a) (h0' : φ' 0 = κ_a)
    (hbound : |(φ_a + forceAngle X_ab Z_ab) / 2| ≤
      arcsin (1 / ellipticModulus EI X_ab Z_ab φ_a κ_a)) :
    |(φ t + forceAngle X_ab Z_ab) / 2| ≤ arcsin (1 / ellipticModulus EI X_ab Z_ab φ_a κ_a) := by
  set α := forceAngle X_ab Z_ab; set k := ellipticModulus EI X_ab Z_ab φ_a κ_a
  have hk0 : 0 < k := by linarith
  have hcA := c1_add_A_pos' hEI X_ab Z_ab φ_a κ_a hden
  have hsin_le : ∀ s ∈ uIcc 0 t, |sin ((φ s + α) / 2)| ≤ 1 / k := fun s hs ↦ by
    have hsub : uIcc 0 s ⊆ uIcc 0 t := uIcc_subset_uIcc left_mem_uIcc hs
    have hen := firstIntegral_inextensible hEI X_ab Z_ab φ_a κ_a s hden
      (fun y hy ↦ hφ y (hsub hy)) (fun y hy ↦ hφ' y (hsub hy)) h0 h0'
    dsimp only at hen; have hrad := nonneg_of_mul_nonneg_right (hen ▸ sq_nonneg (φ' s)) hcA
    have habs1 : |k * sin ((φ s + α) / 2)| ≤ 1 := by
      nlinarith [sq_abs (k * sin ((φ s + α) / 2)), abs_nonneg (k * sin ((φ s + α) / 2))]
    rw [abs_mul, abs_of_pos hk0] at habs1; exact (le_div_iff₀' hk0).2 habs1
  have harc_lt : arcsin (1 / k) < π / 2 := arcsin_lt_pi_div_two.2 ((div_lt_one hk0).2 hk)
  let u : ℝ → ℝ := fun s ↦ (φ s + α) / 2
  have hu_cont : ContinuousOn u (uIcc 0 t) := fun s hs ↦
    (((hφ s hs).continuousAt.add continuousAt_const).div_const 2).continuousWithinAt
  have hu0_lo : -(π / 2) < u 0 := by have := (abs_le.1 hbound).1; dsimp [u]; linarith [h0]
  have hu0_hi : u 0 < π / 2 := by have := (abs_le.1 hbound).2; dsimp [u]; linarith [h0]
  have hlt_pi : u t < π / 2 := by
    by_contra hge; push Not at hge; obtain ⟨s, hs_mem, hs⟩ := intermediate_value_uIcc
      (a := 0) (b := t) hu_cont (mem_uIcc.2 (Or.inl ⟨hu0_hi.le, hge⟩))
    have h1 := hsin_le s hs_mem
    rw [show (φ s + α) / 2 = u s from rfl, hs, sin_pi_div_two, abs_one] at h1
    exact absurd h1 (not_le_of_gt ((div_lt_one hk0).2 hk))
  have hgt_neg_pi : -(π / 2) < u t := by
    by_contra hle; push Not at hle; obtain ⟨s, hs_mem, hs⟩ := intermediate_value_uIcc
      (a := 0) (b := t) hu_cont (mem_uIcc.2 (Or.inr ⟨hle, hu0_lo.le⟩))
    have h1 := hsin_le s hs_mem
    rw [show (φ s + α) / 2 = u s from rfl, hs, sin_neg, sin_pi_div_two, abs_neg, abs_one] at h1
    exact absurd h1 (not_le_of_gt ((div_lt_one hk0).2 hk))
  have harc_eq : arcsin (sin (u t)) = u t := arcsin_sin hgt_neg_pi.le hlt_pi.le
  rcases abs_le.1 (hsin_le t right_mem_uIcc) with ⟨hlo, hhi⟩
  exact abs_le.2 ⟨(arcsin_neg (1 / k)).symm.trans_le ((arcsin_le_arcsin hlo).trans_eq harc_eq),
    harc_eq.symm.trans_le (arcsin_le_arcsin hhi)⟩

/-- General separation-of-variables Legendre-`F` coordinate identity on `[a, b]` for constant
nonzero derivative sign `s ∈ {1, -1}` on `uIoo a b`. -/
theorem inextensibleLegendreF_sub_eq_coord {EI : ℝ} (hEI : 0 < EI)
    (X_ab Z_ab φ_a κ_a a b s : ℝ) (hs : s = 1 ∨ s = -1)
    (hden : 0 < 2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2)
    {φ φ' : ℝ → ℝ}
    (hφ : ∀ t ∈ uIcc (min 0 (min a b)) (max 0 (max a b)), HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ uIcc (min 0 (min a b)) (max 0 (max a b)),
      HasDerivAt φ' (-(X_ab * sin (φ t) + Z_ab * cos (φ t)) / EI) t)
    (h0 : φ 0 = φ_a) (h0' : φ' 0 = κ_a) (hsign : ∀ t ∈ uIoo a b, 0 < s * φ' t)
    (hk_dom : ellipticModulus EI X_ab Z_ab φ_a κ_a ^ 2 < 1 ∨
      (1 < ellipticModulus EI X_ab Z_ab φ_a κ_a ∧
        |(φ a + forceAngle X_ab Z_ab) / 2| ≤ arcsin (1 / ellipticModulus EI X_ab Z_ab φ_a κ_a) ∧
        |(φ b + forceAngle X_ab Z_ab) / 2| ≤ arcsin (1 / ellipticModulus EI X_ab Z_ab φ_a κ_a))) :
    let F_ab := forceResultant X_ab Z_ab; let N_ab := leftNormalForce X_ab Z_ab φ_a
    let α := forceAngle X_ab Z_ab; let c₁ := κ_a ^ 2 + 2 * N_ab / EI
    let A := 2 * F_ab / EI; let k := ellipticModulus EI X_ab Z_ab φ_a κ_a
    (2 * s / √(c₁ + A)) * (legendreF ((φ b + α) / 2) k - legendreF ((φ a + α) / 2) k) = b - a := by
  intro F_ab N_ab α c₁ A k; have hcA : 0 < c₁ + A := c1_add_A_pos' hEI X_ab Z_ab φ_a κ_a hden
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  let I : Set ℝ := uIcc (min 0 (min a b)) (max 0 (max a b))
  have hI_eq : I = Icc (min 0 (min a b)) (max 0 (max a b)) :=
    uIcc_of_le (le_trans (min_le_left _ _) (le_max_left _ _))
  have h0I : (0 : ℝ) ∈ I := hI_eq ▸ ⟨min_le_left _ _, le_max_left _ _⟩
  have haI : a ∈ I := hI_eq ▸ ⟨(min_le_right _ _).trans (min_le_left _ _),
    (le_max_left _ _).trans (le_max_right _ _)⟩
  have hbI : b ∈ I := hI_eq ▸ ⟨(min_le_right _ _).trans (min_le_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩
  have habI : uIcc a b ⊆ I := uIcc_subset_uIcc haI hbI
  have henergy : ∀ t ∈ I, φ' t ^ 2 = (c₁ + A) * (1 - k ^ 2 * sin ((φ t + α) / 2) ^ 2) :=
    fun t ht ↦
      have hsub : uIcc 0 t ⊆ I := uIcc_subset_uIcc h0I ht
      firstIntegral_inextensible hEI X_ab Z_ab φ_a κ_a t hden
        (fun y hy ↦ hφ y (hsub hy)) (fun y hy ↦ hφ' y (hsub hy)) h0 h0'
  have hpos_rad : ∀ t ∈ uIoo a b, 0 < 1 - k ^ 2 * sin ((φ t + α) / 2) ^ 2 := fun t ht ↦ by
    have h1 := hsign t ht
    have hst : 0 < φ' t ^ 2 := by nlinarith [sq_nonneg s, sq_nonneg (φ' t), hs_sq]
    rw [henergy t (habI (uIoo_subset_uIcc_self ht))] at hst; exact pos_of_mul_pos_right hst hcA.le
  let u : ℝ → ℝ := fun t ↦ (φ t + α) / 2
  have hu : ∀ t ∈ I, HasDerivAt u (φ' t / 2) t := fun t ht ↦ by
    simpa [u] using ((hφ t ht).add_const α).div_const 2
  have hcont_u : ContinuousOn u (uIcc a b) := fun t ht ↦
    (hu t (habI ht)).continuousAt.continuousWithinAt
  have hchain : ∫ t in a..b, (φ' t / 2) • ((1 - k ^ 2 * sin (u t) ^ 2) ^ (-1 / 2 : ℝ)) =
      ∫ y in u a..u b, (1 - k ^ 2 * sin y ^ 2) ^ (-1 / 2 : ℝ) := by
    rcases hs with rfl | rfl
    · exact intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
        (g := fun y ↦ (1 - k ^ 2 * sin y ^ 2) ^ (-1 / 2 : ℝ)) hcont_u
        (fun t ht ↦ hu t (habI (Ioo_subset_Icc_self ht)))
        fun t ht ↦ by have h1 := hsign t ht; linarith
    · exact intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
        (g := fun y ↦ (1 - k ^ 2 * sin y ^ 2) ^ (-1 / 2 : ℝ)) hcont_u
        (fun t ht ↦ hu t (habI (Ioo_subset_Icc_self ht)))
        fun t ht ↦ by have h1 := hsign t ht; linarith
  have hid : (2 * s / √(c₁ + A)) *
      ∫ y in u a..u b, (1 - k ^ 2 * sin y ^ 2) ^ (-1 / 2 : ℝ) = ∫ t in a..b, (1 : ℝ) := by
    rw [← hchain, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
    have hsgn_prod : s * φ' t = √(c₁ + A) * √(1 - k ^ 2 * sin (u t) ^ 2) := by
      rw [← sqrt_mul hcA.le, ← henergy t (habI (uIoo_subset_uIcc_self ht)), sqrt_sq_eq_abs,
        ← abs_of_pos (hsign t ht), abs_mul, hs_abs, one_mul]
    have hne_den : √(c₁ + A) * √(1 - k ^ 2 * sin (u t) ^ 2) ≠ 0 :=
      mul_ne_zero (sqrt_pos.2 hcA).ne' (sqrt_pos.2 (hpos_rad t ht)).ne'
    rw [smul_eq_mul, legendreF_integrand_eq_inv_sqrt,
      show (2 * s / √(c₁ + A)) * ((φ' t / 2) * (√(1 - k ^ 2 * sin (u t) ^ 2))⁻¹) =
        (s * φ' t) / (√(c₁ + A) * √(1 - k ^ 2 * sin (u t) ^ 2)) by field_simp,
      hsgn_prod, div_self hne_den]
  rcases hk_dom with hk_lt | ⟨hk_gt, ha_le, hb_le⟩
  · rw [← intervalIntegral.integral_interval_sub_left (intervalIntegrable_legendreF_integrand
        hk_lt 0 _) (intervalIntegrable_legendreF_integrand hk_lt 0 _)] at hid
    simpa [u, legendreF_def] using hid
  · rw [← intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_legendreF_integrand_of_one_lt hk_gt hb_le)
        (intervalIntegrable_legendreF_integrand_of_one_lt hk_gt ha_le)] at hid
    simpa [u, legendreF_def] using hid

/-- Legendre-`F` separation-of-variables time-coordinate identity on `uIcc 0 x`. -/
theorem inextensibleLegendreF_eq_coord {EI : ℝ} (hEI : 0 < EI)
    (X_ab Z_ab φ_a κ_a x : ℝ) (hκ : κ_a ≠ 0)
    (hden : 0 < 2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2)
    {φ φ' : ℝ → ℝ} (hφ : ∀ t ∈ uIcc 0 x, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ uIcc 0 x, HasDerivAt φ' (-(X_ab * sin (φ t) + Z_ab * cos (φ t)) / EI) t)
    (h0 : φ 0 = φ_a) (h0' : φ' 0 = κ_a) (hsign : ∀ t ∈ uIoo 0 x, 0 < Real.sign κ_a * φ' t)
    (hk_dom : ellipticModulus EI X_ab Z_ab φ_a κ_a ^ 2 < 1 ∨
      (1 < ellipticModulus EI X_ab Z_ab φ_a κ_a ∧
        |(φ_a + forceAngle X_ab Z_ab) / 2| ≤ arcsin (1 / ellipticModulus EI X_ab Z_ab φ_a κ_a))) :
    let F_ab := forceResultant X_ab Z_ab; let N_ab := leftNormalForce X_ab Z_ab φ_a
    let α := forceAngle X_ab Z_ab; let c₁ := κ_a ^ 2 + 2 * N_ab / EI
    let A := 2 * F_ab / EI; let k := ellipticModulus EI X_ab Z_ab φ_a κ_a
    (2 * Real.sign κ_a / √(c₁ + A)) *
      (legendreF ((φ x + α) / 2) k - legendreF ((φ_a + α) / 2) k) = x := by
  intro F_ab N_ab α c₁ A k
  have hI : uIcc (min (0 : ℝ) (min 0 x)) (max (0 : ℝ) (max 0 x)) = uIcc 0 x := by
    rcases le_total 0 x with hx | hx
    · rw [min_eq_left hx, min_self, max_eq_right hx, max_eq_right hx, uIcc_of_le hx]
    · rw [min_eq_right hx, min_eq_right hx, max_eq_left hx, max_self, uIcc_of_ge hx, uIcc_of_le hx]
  have hk_dom' : k ^ 2 < 1 ∨ (1 < k ∧ |(φ 0 + α) / 2| ≤ arcsin (1 / k) ∧
      |(φ x + α) / 2| ≤ arcsin (1 / k)) := hk_dom.elim Or.inl fun ⟨hk_gt, hb⟩ ↦ Or.inr
    ⟨hk_gt, by rwa [h0], abs_half_add_forceAngle_le_arcsin hEI X_ab Z_ab φ_a κ_a x hden hk_gt hφ hφ'
      h0 h0' hb⟩
  simpa [h0, sub_zero] using inextensibleLegendreF_sub_eq_coord hEI X_ab Z_ab φ_a κ_a 0 x
    (Real.sign κ_a) (Real.sign_apply_eq_of_ne_zero κ_a hκ).symm hden
    (fun t ht ↦ hφ t (hI ▸ ht)) (fun t ht ↦ hφ' t (hI ▸ ht)) h0 h0' hsign hk_dom'

/-- Closed-form subunit sectional rotation `φ(x) = inextensibleRotationSubunit k a b α x`
derived directly from the second-order ODE trajectory via `inextensibleLegendreF_eq_coord`. -/
theorem inextensibleRotationSubunit_of_ode {EI : ℝ} (hEI : 0 < EI)
    (X_ab Z_ab φ_a κ_a x : ℝ) (hκ : κ_a ≠ 0)
    (hden : 0 < 2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2)
    {φ φ' : ℝ → ℝ} (hφ : ∀ t ∈ uIcc 0 x, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ uIcc 0 x, HasDerivAt φ' (-(X_ab * sin (φ t) + Z_ab * cos (φ t)) / EI) t)
    (h0 : φ 0 = φ_a) (h0' : φ' 0 = κ_a) (hsign : ∀ t ∈ uIoo 0 x, 0 < Real.sign κ_a * φ' t)
    (hk_dom : ellipticModulus EI X_ab Z_ab φ_a κ_a ^ 2 < 1 ∨
      (1 < ellipticModulus EI X_ab Z_ab φ_a κ_a ∧
        |(φ_a + forceAngle X_ab Z_ab) / 2| ≤ arcsin (1 / ellipticModulus EI X_ab Z_ab φ_a κ_a))) :
    let F_ab := forceResultant X_ab Z_ab; let N_ab := leftNormalForce X_ab Z_ab φ_a
    let α := forceAngle X_ab Z_ab; let c₁ := κ_a ^ 2 + 2 * N_ab / EI
    let A := 2 * F_ab / EI; let k := ellipticModulus EI X_ab Z_ab φ_a κ_a
    φ x = inextensibleRotationSubunit k (subunitInitA φ_a α k) (subunitRateB c₁ A κ_a) α x := by
  intro F_ab N_ab α c₁ A k; have hcA : 0 < c₁ + A := c1_add_A_pos' hEI X_ab Z_ab φ_a κ_a hden
  have hF := inextensibleLegendreF_eq_coord hEI X_ab Z_ab φ_a κ_a x hκ hden hφ hφ' h0 h0' hsign
    hk_dom
  dsimp only at hF
  have h1 : (√(c₁ + A) / 2 * Real.sign κ_a) * (2 * Real.sign κ_a / √(c₁ + A)) = 1 := by
    rw [show (√(c₁ + A) / 2 * Real.sign κ_a) * (2 * Real.sign κ_a / √(c₁ + A)) =
        (√(c₁ + A) / √(c₁ + A)) * Real.sign κ_a ^ 2 by ring,
      div_self (sqrt_pos.2 hcA).ne', real_sign_sq_of_ne_zero hκ, mul_one]
  have hF_eq : legendreF ((φ x + α) / 2) k = subunitInitA φ_a α k + subunitRateB c₁ A κ_a * x := by
    have hmul := congrArg ((√(c₁ + A) / 2 * Real.sign κ_a) * ·) hF
    rw [← mul_assoc, h1, one_mul] at hmul; rw [subunitInitA_def, subunitRateB_def]; linarith
  have ham_inv : jacobiAmExt k (legendreF ((φ x + α) / 2) k) = (φ x + α) / 2 := by
    rcases hk_dom with hk_lt | ⟨hk_gt, hbound⟩
    · rw [jacobiAmExt_of_sq_lt_one hk_lt, jacobiAm_legendreF hk_lt]
    · exact jacobiAmExt_legendreF hk_gt
        (abs_half_add_forceAngle_le_arcsin hEI X_ab Z_ab φ_a κ_a x hden hk_gt hφ hφ' h0 h0' hbound)
  rw [inextensibleRotationSubunit_def, ← hF_eq, ham_inv]; ring

/-- Reciprocal-modulus sectional rotation `φ(x) = 2 arcsin(k̃ sn_ext(ã + b̃ x, k̃)) - α`. -/
noncomputable def inextensibleRotationSuperunit (k_tilde a_tilde b_tilde α x : ℝ) : ℝ :=
  2 * arcsin (k_tilde * jacobiSnExt k_tilde (a_tilde + b_tilde * x)) - α

/-- Unfolding identity for `inextensibleRotationSuperunit`. -/
theorem inextensibleRotationSuperunit_def (k_tilde a_tilde b_tilde α x : ℝ) :
    inextensibleRotationSuperunit k_tilde a_tilde b_tilde α x =
      2 * arcsin (k_tilde * jacobiSnExt k_tilde (a_tilde + b_tilde * x)) - α := rfl

/-- Axial centerline displacement `u_s(x)` in the reciprocal-modulus representation. -/
noncomputable def inextensibleDispUSuperunit (k_tilde a_tilde b_tilde α C_u x : ℝ) : ℝ :=
  C_u - x - (2 * k_tilde / b_tilde) * jacobiCnExt k_tilde (a_tilde + b_tilde * x) * sin α +
    ((2 / b_tilde) * legendreE (jacobiAmExt k_tilde (a_tilde + b_tilde * x)) k_tilde - x) * cos α

/-- Transverse displacement `w_s(x)` in the reciprocal-modulus representation. -/
noncomputable def inextensibleDispWSuperunit (k_tilde a_tilde b_tilde α C_w x : ℝ) : ℝ :=
  C_w + (2 * k_tilde / b_tilde) * jacobiCnExt k_tilde (a_tilde + b_tilde * x) * cos α +
    ((2 / b_tilde) * legendreE (jacobiAmExt k_tilde (a_tilde + b_tilde * x)) k_tilde - x) * sin α

/-- Unfolding identity for `inextensibleDispUSuperunit`. -/
theorem inextensibleDispUSuperunit_def (k_tilde a_tilde b_tilde α C_u x : ℝ) :
    inextensibleDispUSuperunit k_tilde a_tilde b_tilde α C_u x =
      C_u - x - (2 * k_tilde / b_tilde) * jacobiCnExt k_tilde (a_tilde + b_tilde * x) * sin α +
        ((2 / b_tilde) * legendreE (jacobiAmExt k_tilde (a_tilde + b_tilde * x)) k_tilde - x)
          * cos α := rfl

/-- Unfolding identity for `inextensibleDispWSuperunit`. -/
theorem inextensibleDispWSuperunit_def (k_tilde a_tilde b_tilde α C_w x : ℝ) :
    inextensibleDispWSuperunit k_tilde a_tilde b_tilde α C_w x =
      C_w + (2 * k_tilde / b_tilde) * jacobiCnExt k_tilde (a_tilde + b_tilde * x) * cos α +
        ((2 / b_tilde) * legendreE (jacobiAmExt k_tilde (a_tilde + b_tilde * x)) k_tilde - x)
          * sin α := rfl

/-- Section 2.4 axial centerline displacement. -/
noncomputable def sectionDispU (k_tilde a_tilde b_tilde α C_u x : ℝ) : ℝ := C_u - (1 + cos α) * x -
  (2 * k_tilde * sin α / b_tilde) * jacobiCnExt k_tilde (a_tilde + b_tilde * x) +
  (2 * cos α / b_tilde) * legendreE (jacobiAmExt k_tilde (a_tilde + b_tilde * x)) k_tilde

/-- Section 2.4 transverse centerline displacement. -/
noncomputable def sectionDispW (k_tilde a_tilde b_tilde α C_w x : ℝ) : ℝ := C_w - sin α * x +
  (2 * k_tilde * cos α / b_tilde) * jacobiCnExt k_tilde (a_tilde + b_tilde * x) +
  (2 * sin α / b_tilde) * legendreE (jacobiAmExt k_tilde (a_tilde + b_tilde * x)) k_tilde

/-- Exact equivalence of Appendix A.3 and Section 2.4 axial displacements. -/
theorem inextensibleDispUSuperunit_eq_sectionDispU (k_tilde a_tilde b_tilde α C_u x : ℝ) :
    inextensibleDispUSuperunit k_tilde a_tilde b_tilde α C_u x =
      sectionDispU k_tilde a_tilde b_tilde α C_u x := by
  simp only [inextensibleDispUSuperunit, sectionDispU]; ring

/-- Equivalence of Appendix A.3 and Section 2.4 transverse displacements. -/
theorem inextensibleDispWSuperunit_eq_sectionDispW (k_tilde a_tilde b_tilde α C_w x : ℝ) :
    inextensibleDispWSuperunit k_tilde a_tilde b_tilde α C_w x =
      sectionDispW k_tilde a_tilde b_tilde α C_w x := by
  simp only [inextensibleDispWSuperunit, sectionDispW]; ring

/-- First derivative of `inextensibleRotationSuperunit` (`k̃^2 < 1`): `φ'(x) = 2 b̃ k̃ cn_ext`. -/
theorem hasDerivAt_inextensibleRotationSuperunit {k_tilde : ℝ} (hk : k_tilde ^ 2 < 1)
    (a_tilde b_tilde α x : ℝ) :
    HasDerivAt (inextensibleRotationSuperunit k_tilde a_tilde b_tilde α)
      (2 * b_tilde * k_tilde * jacobiCnExt k_tilde (a_tilde + b_tilde * x)) x := by
  have hdn_pos := jacobiDnExt_pos_of_sq_le_one hk.le (a_tilde + b_tilde * x)
  have hlt := abs_lt.1 (abs_mul_jacobiSnExt_lt_one hk (a_tilde + b_tilde * x))
  refine ((((hasDerivAt_arcsin hlt.1.ne' hlt.2.ne).comp x (((hasDerivAt_jacobiSnExt k_tilde
    (a_tilde + b_tilde * x)).comp x (hasDerivAt_linear_arg a_tilde b_tilde x)).const_mul
    k_tilde)).const_mul 2).sub_const α).congr_deriv ?_
  rw [show 1 - (k_tilde * jacobiSnExt k_tilde (a_tilde + b_tilde * x)) ^ 2 =
      jacobiDnExt k_tilde (a_tilde + b_tilde * x) ^ 2 by rw [mul_pow, jacobiDnExt_sq],
    sqrt_sq hdn_pos.le]; field_simp [hdn_pos.ne']

/-- Second derivative of `inextensibleRotationSuperunit` (`k̃^2 < 1`): `φ''(x) = -b̃^2 sin(φ+α)`. -/
theorem hasDerivAt_snd_inextensibleRotationSuperunit {k_tilde : ℝ} (hk : k_tilde ^ 2 < 1)
    (a_tilde b_tilde α x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 2 * b_tilde * k_tilde * jacobiCnExt k_tilde (a_tilde + b_tilde * t))
      (-b_tilde ^ 2 * sin (inextensibleRotationSuperunit k_tilde a_tilde b_tilde α x + α)) x := by
  refine (((hasDerivAt_jacobiCnExt k_tilde (a_tilde + b_tilde * x)).comp x
    (hasDerivAt_linear_arg a_tilde b_tilde x)).const_mul (2 * b_tilde * k_tilde)).congr_deriv ?_
  have hksin := (abs_mul_jacobiSnExt_lt_one hk (a_tilde + b_tilde * x)).le
  rw [inextensibleRotationSuperunit_def, sub_add_cancel, sin_two_mul,
    sin_arcsin (neg_le_of_abs_le hksin) (le_of_abs_le hksin), cos_arcsin_mul_jacobiSnExt hk]; ring

/-- `inextensibleRotationSuperunit` solves `EI φ'' + X_ab sin φ + Z_ab cos φ = 0`
whenever `b̃^2 = F_ab / EI` and `α = forceAngle X_ab Z_ab`. -/
theorem inextensibleRotationSuperunit_ode {EI : ℝ} (hEI : 0 < EI)
    (X_ab Z_ab k_tilde a_tilde b_tilde x : ℝ) (hbt : b_tilde ^ 2 = forceResultant X_ab Z_ab / EI) :
    let α := forceAngle X_ab Z_ab
    let φ := inextensibleRotationSuperunit k_tilde a_tilde b_tilde α x
    EI * (-b_tilde ^ 2 * sin (φ + α)) + X_ab * sin φ + Z_ab * cos φ = 0 := by
  intro α φ; simpa using ode_polar_eq hEI X_ab Z_ab (b_tilde ^ 2) φ hbt

/-- Kinematic axial derivative `u_s'(x) = cos φ(x) - 1` for `inextensibleDispUSuperunit`. -/
theorem hasDerivAt_inextensibleDispUSuperunit {k_tilde b_tilde : ℝ} (hk : k_tilde ^ 2 < 1)
    (hb : b_tilde ≠ 0) (a_tilde α C_u x : ℝ) :
    HasDerivAt (inextensibleDispUSuperunit k_tilde a_tilde b_tilde α C_u)
      (cos (inextensibleRotationSuperunit k_tilde a_tilde b_tilde α x) - 1) x := by
  have h := (((hasDerivAt_id x).const_sub C_u).sub ((((hasDerivAt_jacobiCnExt k_tilde
    (a_tilde + b_tilde * x)).comp x (hasDerivAt_linear_arg a_tilde b_tilde x)).const_mul
    (2 * k_tilde / b_tilde)).mul_const (sin α))).add
    ((hasDerivAt_dispCore hk.le (2 / b_tilde) (-1) a_tilde b_tilde x).mul_const (cos α))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t ↦ by
    simp only [inextensibleDispUSuperunit, Pi.sub_apply, Pi.add_apply, Function.comp_apply, id_eq]
    ring)
  have hksin := (abs_mul_jacobiSnExt_lt_one hk (a_tilde + b_tilde * x)).le
  rw [inextensibleRotationSuperunit_def, sub_add_eq_add_sub, cos_sub, cos_two_mul', sin_two_mul,
    sin_arcsin (neg_le_of_abs_le hksin) (le_of_abs_le hksin), cos_arcsin_mul_jacobiSnExt hk,
    jacobiDnExt_sq]; field_simp [hb]; ring

/-- Kinematic transverse derivative `w_s'(x) = -sin φ(x)` for `inextensibleDispWSuperunit`. -/
theorem hasDerivAt_inextensibleDispWSuperunit {k_tilde b_tilde : ℝ} (hk : k_tilde ^ 2 < 1)
    (hb : b_tilde ≠ 0) (a_tilde α C_w x : ℝ) :
    HasDerivAt (inextensibleDispWSuperunit k_tilde a_tilde b_tilde α C_w)
      (-sin (inextensibleRotationSuperunit k_tilde a_tilde b_tilde α x)) x := by
  have h := ((hasDerivAt_const x C_w).add ((((hasDerivAt_jacobiCnExt k_tilde
    (a_tilde + b_tilde * x)).comp x (hasDerivAt_linear_arg a_tilde b_tilde x)).const_mul
    (2 * k_tilde / b_tilde)).mul_const (cos α))).add
    ((hasDerivAt_dispCore hk.le (2 / b_tilde) (-1) a_tilde b_tilde x).mul_const (sin α))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t ↦ by
    simp only [inextensibleDispWSuperunit, Pi.add_apply, Function.comp_apply]; ring)
  have hksin := (abs_mul_jacobiSnExt_lt_one hk (a_tilde + b_tilde * x)).le
  rw [inextensibleRotationSuperunit_def, sin_sub, cos_two_mul', sin_two_mul,
    sin_arcsin (neg_le_of_abs_le hksin) (le_of_abs_le hksin), cos_arcsin_mul_jacobiSnExt hk,
    jacobiDnExt_sq]; simp only [zero_add]; field_simp [hb]; ring

/-- The Section 2.4 / Appendix A.3 reciprocal-modulus analytical fields satisfy
`IsInextensibleBeamODE` on `[0, L]`. -/
theorem isInextensibleBeamODE_superunit {EI k_tilde b_tilde : ℝ} (hEI : 0 < EI)
    (hk : k_tilde ^ 2 < 1) (hb : b_tilde ≠ 0) (X_ab Z_ab M_ab a_tilde C_u C_w L : ℝ)
    (hbt : b_tilde ^ 2 = forceResultant X_ab Z_ab / EI)
    (hM0 : -M_ab = EI * (2 * b_tilde * k_tilde * jacobiCnExt k_tilde a_tilde)) :
    let α := forceAngle X_ab Z_ab
    let u_s := inextensibleDispUSuperunit k_tilde a_tilde b_tilde α C_u
    let w_s := inextensibleDispWSuperunit k_tilde a_tilde b_tilde α C_w
    let φ := inextensibleRotationSuperunit k_tilde a_tilde b_tilde α
    IsInextensibleBeamODE EI X_ab Z_ab M_ab (u_s 0) (w_s 0) L u_s w_s φ :=
  isInextensibleBeamODE_of_derivs hEI X_ab Z_ab M_ab L
    (hasDerivAt_inextensibleRotationSuperunit hk a_tilde b_tilde _)
    (fun t ↦ (hasDerivAt_snd_inextensibleRotationSuperunit hk a_tilde b_tilde _ t).congr_deriv
      ((eq_div_iff hEI.ne').2 (by
        have hode := inextensibleRotationSuperunit_ode hEI X_ab Z_ab k_tilde a_tilde b_tilde t hbt
        dsimp only at hode; linarith)))
    (hasDerivAt_inextensibleDispUSuperunit hk hb a_tilde _ C_u)
    (hasDerivAt_inextensibleDispWSuperunit hk hb a_tilde _ C_w)
    (by simpa only [mul_zero, add_zero] using hM0)

private lemma jacobiAmExt_inv_mul {k : ℝ} (hk : 1 < k) {u : ℝ}
    (hu : |u| ≤ (1 / k) * legendreK (1 / k)) :
    jacobiAmExt (1 / k) (k * u) = arcsin (k * sin (jacobiAmExt k u)) := by
  have hk0 : 0 < k := by linarith
  have hk2 : 1 < k ^ 2 := by nlinarith
  have hkinv : (k⁻¹) ^ 2 < 1 := by rw [inv_pow]; exact inv_lt_one_of_one_lt₀ hk2
  have hku : |k * u| ≤ legendreK k⁻¹ := by
    rw [abs_mul, abs_of_pos hk0]
    exact (mul_le_mul_of_nonneg_left hu hk0.le).trans_eq (by field_simp)
  have ham_abs : |jacobiAm k⁻¹ (k * u)| ≤ π / 2 := abs_le.2
    ⟨by have h := (strictMono_jacobiAm k⁻¹).monotone (neg_le_of_abs_le hku)
        rwa [jacobiAm_neg, jacobiAm_legendreK hkinv] at h,
     by have h := (strictMono_jacobiAm k⁻¹).monotone (le_of_abs_le hku)
        rwa [jacobiAm_legendreK hkinv] at h⟩
  rw [sin_jacobiAmExt, jacobiSnExt_reciprocal hk2, div_inv_eq_mul, mul_comm u k, ← mul_assoc,
    mul_inv_cancel₀ hk0.ne', one_mul, one_div, jacobiAmExt_of_sq_lt_one hkinv,
    jacobiSnExt_of_sq_lt_one hkinv, jacobiSn_def,
    arcsin_sin (neg_le_of_abs_le ham_abs) (le_of_abs_le ham_abs)]

private lemma abs_jacobiAmExt_le_arcsin_of_one_lt {k : ℝ} (hk : 1 < k) {u : ℝ} :
    |jacobiAmExt k u| ≤ arcsin (1 / k) := by
  have hk0 : 0 < k := by linarith
  have hk2 : 1 < k ^ 2 := by nlinarith
  have hkinv : (k⁻¹) ^ 2 < 1 := by rw [inv_pow]; exact inv_lt_one_of_one_lt₀ hk2
  rw [jacobiAmExt_of_one_lt_sq hk2, ← jacobiSnExt_of_sq_lt_one hkinv]
  set y : ℝ := k⁻¹ * jacobiSnExt k⁻¹ (k * u)
  have hy_abs : |y| ≤ 1 / k := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hk0), one_div]
    exact mul_le_of_le_one_right (inv_nonneg.2 hk0.le) (abs_jacobiSnExt_le_one _ _)
  rcases abs_le.1 hy_abs with ⟨hlo, hhi⟩
  exact abs_le.2 ⟨(arcsin_neg (1 / k)).symm.trans_le (arcsin_le_arcsin hlo),
    arcsin_le_arcsin hhi⟩

private lemma legendreE_jacobiAmExt_inv_mul {k : ℝ} (hk : 1 < k) {u : ℝ}
    (hu : |u| ≤ (1 / k) * legendreK (1 / k)) :
    legendreE (jacobiAmExt k u) k =
      k * legendreE (jacobiAmExt (1 / k) (k * u)) (1 / k) + (1 - k ^ 2) * u := by
  have hk0 : 0 < k := by linarith
  have habs : |jacobiAmExt k u| ≤ arcsin (1 / k) := abs_jacobiAmExt_le_arcsin_of_one_lt hk
  have hF : legendreF (arcsin (k * sin (jacobiAmExt k u))) (1 / k) = k * u := by
    have h1 := legendreF_eq_inv_mul_legendreF hk habs
    rw [legendreF_jacobiAmExt hk (by simpa only [one_div] using hu)] at h1
    have h2 := congrArg (k * ·) h1; rw [← mul_assoc, mul_one_div_cancel hk0.ne', one_mul] at h2
    exact h2.symm
  rw [jacobiAmExt_inv_mul hk hu, legendreE_eq_reciprocal hk habs, hF]; field_simp [hk0.ne']

/-- Equivalence of reciprocal-modulus and extended-modulus sectional rotation for `k > 1`. -/
theorem inextensibleRotationSuperunit_eq_subunit {k : ℝ} (hk : 1 < k) (a b α x : ℝ) :
    inextensibleRotationSuperunit (1 / k) (k * a) (k * b) α x =
      inextensibleRotationSubunit k a b α x := by
  have hk2 : 1 < k ^ 2 := by nlinarith
  have hkinv : (k⁻¹) ^ 2 < 1 := by rw [inv_pow]; exact inv_lt_one_of_one_lt₀ hk2
  rw [inextensibleRotationSuperunit_def, inextensibleRotationSubunit_def,
    jacobiAmExt_of_one_lt_sq hk2, jacobiSnExt_of_sq_lt_one (by simpa [one_div] using hkinv),
    show k * a + k * b * x = k * (a + b * x) by ring, one_div]

/-- Reciprocal vs. extended axial displacement (`k > 1`, `ã = k a`, `b̃ = k b`). -/
theorem inextensibleDispUSuperunit_eq_subunit {k b : ℝ} (hk : 1 < k) (hb : b ≠ 0)
    (a α C_u x : ℝ) (hu : |a + b * x| ≤ (1 / k) * legendreK (1 / k)) :
    inextensibleDispUSuperunit (1 / k) (k * a) (k * b) α
        (C_u + (2 * (1 - k ^ 2) * a / (b * k ^ 2)) * cos α) x =
      inextensibleDispUSubunit k a b α C_u x := by
  have hk0 : 0 < k := by linarith
  have hk2 : 1 < k ^ 2 := by nlinarith
  simp only [inextensibleDispUSuperunit, inextensibleDispUSubunit,
    show k * a + k * b * x = k * (a + b * x) by ring, jacobiDnExt_reciprocal hk2, one_div]
  rw [div_inv_eq_mul, mul_comm (a + b * x) k, ← one_div,
    legendreE_jacobiAmExt_inv_mul hk hu]; field_simp [hk0.ne', hb]; ring

/-- Reciprocal vs. extended transverse displacement (`k > 1`, `ã = k a`, `b̃ = k b`). -/
theorem inextensibleDispWSuperunit_eq_subunit {k b : ℝ} (hk : 1 < k) (hb : b ≠ 0)
    (a α C_w x : ℝ) (hu : |a + b * x| ≤ (1 / k) * legendreK (1 / k)) :
    inextensibleDispWSuperunit (1 / k) (k * a) (k * b) α
        (C_w + (2 * (1 - k ^ 2) * a / (b * k ^ 2)) * sin α) x =
      inextensibleDispWSubunit k a b α C_w x := by
  have hk0 : 0 < k := by linarith
  have hk2 : 1 < k ^ 2 := by nlinarith
  simp only [inextensibleDispWSuperunit, inextensibleDispWSubunit,
    show k * a + k * b * x = k * (a + b * x) by ring, jacobiDnExt_reciprocal hk2, one_div]
  rw [div_inv_eq_mul, mul_comm (a + b * x) k, ← one_div,
    legendreE_jacobiAmExt_inv_mul hk hu]; field_simp [hk0.ne', hb]; ring

/-- Identity `k̃ = √((c₁ + A) / (2 A))` and `k̃ = √(sin^2((φ_a + α)/2) + M_ab^2 / (4 EI F_ab))`. -/
theorem superunit_tildeK_eq {EI : ℝ} (hEI : 0 < EI) {X_ab Z_ab : ℝ}
    (hF : 0 < forceResultant X_ab Z_ab) (φ_a κ_a : ℝ) :
    let F_ab := forceResultant X_ab Z_ab; let N_ab := leftNormalForce X_ab Z_ab φ_a
    let α := forceAngle X_ab Z_ab; let c₁ := κ_a ^ 2 + 2 * N_ab / EI
    let A := 2 * F_ab / EI; let k_tilde := reciprocalModulus EI X_ab Z_ab φ_a κ_a
    k_tilde = √((c₁ + A) / (2 * A)) ∧
      k_tilde = √(sin ((φ_a + α) / 2) ^ 2 + (-EI * κ_a) ^ 2 / (4 * EI * F_ab)) := by
  intro F_ab N_ab α c₁ A k_tilde; exact ⟨by
    rw [show k_tilde = _ from reciprocalModulus_def ..]; congr 1
    dsimp only [c₁, A, F_ab, N_ab]; field_simp [hEI.ne', hF.ne']; ring,
    by rw [← sqrt_sq (x := k_tilde) (sqrt_nonneg _), reciprocalModulus_sq_eq hEI hF φ_a κ_a]⟩

/-- Identity `ã = k F_J((φ_a + α)/2, k) = F_J(arcsin((1/k̃) sin((φ_a + α)/2)), k̃)`. -/
theorem superunit_tildeA_eq {k φ_a α : ℝ} (hk : 1 < k)
    (hφ : |(φ_a + α) / 2| ≤ arcsin (1 / k)) : let k_tilde := 1 / k
    k * legendreF ((φ_a + α) / 2) k =
      legendreF (arcsin ((1 / k_tilde) * sin ((φ_a + α) / 2))) k_tilde := by
  intro k_tilde; have hk0 : 0 < k := by linarith
  simpa [k_tilde, one_div] using show k * legendreF ((φ_a + α) / 2) k =
      legendreF (arcsin (k * sin ((φ_a + α) / 2))) (1 / k) by
    rw [legendreF_eq_inv_mul_legendreF hk hφ, ← mul_assoc, mul_one_div_cancel hk0.ne', one_mul]

/-- Identity `b̃ = (k * √(c₁ + A) / 2) * sgn(κ_a) = √(F_ab / EI) * sgn(κ_a)`. -/
theorem superunit_tildeB_eq {EI : ℝ} (hEI : 0 < EI) (X_ab Z_ab φ_a κ_a : ℝ)
    (hden : 0 < 2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2) :
    let F_ab := forceResultant X_ab Z_ab; let N_ab := leftNormalForce X_ab Z_ab φ_a
    let c₁ := κ_a ^ 2 + 2 * N_ab / EI; let A := 2 * F_ab / EI
    let k := ellipticModulus EI X_ab Z_ab φ_a κ_a
    k * (√(c₁ + A) / 2 * Real.sign κ_a) = √(F_ab / EI) * Real.sign κ_a := by
  intro F_ab N_ab c₁ A k
  have hcA_eq : c₁ + A = (2 * (F_ab + N_ab) + EI * κ_a ^ 2) / EI := by
    dsimp [c₁, A]; field_simp; ring
  have hprod : k * √(c₁ + A) = 2 * √(F_ab / EI) := by
    dsimp only [k]; rw [ellipticModulus_def, ← sqrt_mul (div_nonneg (mul_nonneg (by norm_num)
      (by rw [forceResultant_def]; positivity)) hden.le),
      show (4 * forceResultant X_ab Z_ab / (2 * (forceResultant X_ab Z_ab +
          leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2)) * (c₁ + A) = 2 ^ 2 * (F_ab / EI) by
        change (4 * F_ab / (2 * (F_ab + N_ab) + EI * κ_a ^ 2)) * (c₁ + A) = 2 ^ 2 * (F_ab / EI)
        rw [hcA_eq]; have hD : 2 * (F_ab + N_ab) + EI * κ_a ^ 2 ≠ 0 := hden.ne'
        field_simp [hEI.ne', hD]; ring, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  calc k * (√(c₁ + A) / 2 * Real.sign κ_a) = (k * √(c₁ + A)) / 2 * Real.sign κ_a := by ring
    _ = √(F_ab / EI) * Real.sign κ_a := by rw [hprod]; ring

/-- Uniqueness of solutions to `EI φ'' + X_ab sin φ + Z_ab cos φ = 0` on `uIcc 0 x`. -/
theorem inextensible_solution_unique {EI : ℝ} (hEI : EI ≠ 0) (X_ab Z_ab x : ℝ)
    {φ₁ φ₁' φ₂ φ₂' : ℝ → ℝ} (hφ₁ : ∀ t ∈ uIcc 0 x, HasDerivAt φ₁ (φ₁' t) t)
    (hφ₁' : ∀ t ∈ uIcc 0 x, HasDerivAt φ₁' (-(X_ab * sin (φ₁ t) + Z_ab * cos (φ₁ t)) / EI) t)
    (hφ₂ : ∀ t ∈ uIcc 0 x, HasDerivAt φ₂ (φ₂' t) t)
    (hφ₂' : ∀ t ∈ uIcc 0 x, HasDerivAt φ₂' (-(X_ab * sin (φ₂ t) + Z_ab * cos (φ₂ t)) / EI) t)
    (h0 : φ₁ 0 = φ₂ 0) (h0' : φ₁' 0 = φ₂' 0) : φ₁ x = φ₂ x := by
  let v : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.2, -(X_ab * sin p.1 + Z_ab * cos p.1) / EI)
  let K : NNReal := ⟨1 + (|X_ab| + |Z_ab|) / |EI|, by positivity⟩
  have hv : LipschitzWith K v := LipschitzWith.of_dist_le_mul fun p q ↦ by
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hsin : |sin q.1 - sin p.1| ≤ |p.1 - q.1| := by
      simpa [Real.dist_eq, abs_sub_comm] using Real.lipschitzWith_sin.dist_le_mul p.1 q.1
    have hcos : |cos q.1 - cos p.1| ≤ |p.1 - q.1| := by
      simpa [Real.dist_eq, abs_sub_comm] using Real.lipschitzWith_cos.dist_le_mul p.1 q.1
    have h2 : |-(X_ab * sin p.1 + Z_ab * cos p.1) / EI - -(X_ab * sin q.1 + Z_ab * cos q.1) / EI|
        ≤ ((|X_ab| + |Z_ab|) / |EI|) * max |p.1 - q.1| |p.2 - q.2| := by
      rw [show |-(X_ab * sin p.1 + Z_ab * cos p.1) / EI - -(X_ab * sin q.1 + Z_ab * cos q.1) / EI|
        = |X_ab * (sin q.1 - sin p.1) + Z_ab * (cos q.1 - cos p.1)| / |EI| by
          rw [← abs_div]; congr 1; ring]
      refine (show _ ≤ ((|X_ab| + |Z_ab|) / |EI|) * |p.1 - q.1| by
        rw [show ((|X_ab| + |Z_ab|) / |EI|) * |p.1 - q.1| =
          (|X_ab| * |p.1 - q.1| + |Z_ab| * |p.1 - q.1|) / |EI| by ring]
        gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; gcongr)).trans ?_
      gcongr; exact le_max_left _ _
    exact max_le ((le_max_right _ _).trans (le_mul_of_one_le_left
      (le_max_of_le_left (abs_nonneg _)) (le_add_of_nonneg_right (by positivity))))
      (h2.trans (mul_le_mul_of_nonneg_right (by change _ ≤ 1 + _; linarith)
        (le_max_of_le_left (abs_nonneg _))))
  let γ₁ : ℝ → ℝ × ℝ := fun t ↦ (φ₁ t, φ₁' t)
  let γ₂ : ℝ → ℝ × ℝ := fun t ↦ (φ₂ t, φ₂' t)
  have hγ₁ : ∀ t ∈ uIcc 0 x, HasDerivAt γ₁ (v (γ₁ t)) t :=
    fun t ht ↦ (hφ₁ t ht).prodMk (hφ₁' t ht)
  have hγ₂ : ∀ t ∈ uIcc 0 x, HasDerivAt γ₂ (v (γ₂ t)) t :=
    fun t ht ↦ (hφ₂ t ht).prodMk (hφ₂' t ht)
  have hinit : γ₁ 0 = γ₂ 0 := Prod.ext h0 h0'
  rcases le_total 0 x with hx | hx
  · have h1I : ∀ t ∈ Icc 0 x, HasDerivAt γ₁ (v (γ₁ t)) t :=
      fun t ht ↦ hγ₁ t (uIcc_of_le hx ▸ ht)
    have h2I : ∀ t ∈ Icc 0 x, HasDerivAt γ₂ (v (γ₂ t)) t :=
      fun t ht ↦ hγ₂ t (uIcc_of_le hx ▸ ht)
    have heq := ODE_solution_unique (a := 0) (b := x) (v := fun _ y ↦ v y) (fun _ ↦ hv)
      (HasDerivAt.continuousOn h1I)
      (fun t ht ↦ (h1I t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
      (HasDerivAt.continuousOn h2I)
      (fun t ht ↦ (h2I t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) hinit
    exact congrArg Prod.fst (heq ⟨hx, le_rfl⟩)
  · have h1I : ∀ t ∈ Icc x 0, HasDerivAt γ₁ (v (γ₁ t)) t :=
      fun t ht ↦ hγ₁ t (uIcc_of_ge hx ▸ ht)
    have h2I : ∀ t ∈ Icc x 0, HasDerivAt γ₂ (v (γ₂ t)) t :=
      fun t ht ↦ hγ₂ t (uIcc_of_ge hx ▸ ht)
    have heq := ODE_solution_unique_of_mem_Icc_left (a := x) (b := 0) (v := fun _ y ↦ v y)
      (s := fun _ ↦ univ) (K := K) (fun _ _ ↦ hv.lipschitzOnWith)
      (HasDerivAt.continuousOn h1I)
      (fun t ht ↦ (h1I t ⟨ht.1.le, ht.2⟩).hasDerivWithinAt) (fun _ _ ↦ mem_univ _)
      (HasDerivAt.continuousOn h2I)
      (fun t ht ↦ (h2I t ⟨ht.1.le, ht.2⟩).hasDerivWithinAt) (fun _ _ ↦ mem_univ _) hinit
    exact congrArg Prod.fst (heq ⟨le_rfl, hx⟩)

/-! ### Appendix A.4: Special cases — straight beam and uniformly curved beam -/

/-- Degenerate straight uniaxial tension solution `φ(x) = -α`. -/
theorem uniaxialTension_solution (EI X_ab Z_ab : ℝ) :
    let α := forceAngle X_ab Z_ab; let φ : ℝ → ℝ := fun _ ↦ -α
    φ 0 = -α ∧ (∀ x : ℝ, HasDerivAt φ 0 x) ∧
      (∀ x : ℝ, EI * (0 : ℝ) + X_ab * sin (φ x) + Z_ab * cos (φ x) = 0) ∧
      2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab (-α)) + EI * 0 ^ 2 = 0 := by
  intro α φ; refine ⟨rfl, fun x ↦ hasDerivAt_const x _, fun x ↦ ?_,
    by rw [leftNormalForce_eq_neg_forceResultant_mul_cos, neg_add_cancel, cos_zero]; ring⟩
  dsimp only [φ, α]; rw [sin_neg, cos_neg, show EI * (0 : ℝ) + X_ab * -sin (forceAngle X_ab Z_ab) +
    Z_ab * cos (forceAngle X_ab Z_ab) = -(forceResultant X_ab Z_ab * cos (forceAngle X_ab Z_ab)) *
      sin (forceAngle X_ab Z_ab) + (forceResultant X_ab Z_ab * sin (forceAngle X_ab Z_ab)) *
      cos (forceAngle X_ab Z_ab) by
    rw [forceResultant_mul_cos_forceAngle, forceResultant_mul_sin_forceAngle]; ring]; ring

/-- Constant-curvature pure bending rotation `φ(x) = φ_a + κ_a x`. -/
noncomputable def pureBendingRotation (φ_a κ_a x : ℝ) : ℝ := φ_a + κ_a * x

/-- Pure bending (`X_ab = Z_ab = 0`, `k = 0`): `inextensibleRotationSubunit` reduces to
`φ_a + κ_a x` with `φ(0) = φ_a`, `φ'(x) = κ_a`, `φ''(x) = 0`, `k = 0`, and `IsInextensibleBeamODE`
for `u_s(x) = ∫_0^x (cos(φ_a + κ_a t) - 1) dt` and `w_s(x) = -∫_0^x sin(φ_a + κ_a t) dt` with
end moment `M_ab = -EI * κ_a`. -/
theorem pureBending_solution {EI : ℝ} (hEI : 0 < EI) (φ_a κ_a L : ℝ) :
    let φ := pureBendingRotation φ_a κ_a
    let u_s : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, (cos (φ t) - 1)
    let w_s : ℝ → ℝ := fun x ↦ -∫ t in (0 : ℝ)..x, sin (φ t)
    (∀ x : ℝ, inextensibleRotationSubunit 0 (φ_a / 2) (κ_a / 2) 0 x = φ x) ∧
    φ 0 = φ_a ∧
    (∀ x : ℝ, HasDerivAt φ κ_a x) ∧
    (∀ x : ℝ, HasDerivAt (fun _ : ℝ ↦ κ_a) 0 x) ∧
    ellipticModulus EI 0 0 φ_a κ_a = 0 ∧
    IsInextensibleBeamODE EI 0 0 (-EI * κ_a) 0 0 L u_s w_s φ := by
  intro φ u_s w_s
  have hφ_sub : ∀ x : ℝ, inextensibleRotationSubunit 0 (φ_a / 2) (κ_a / 2) 0 x = φ x := fun x ↦ by
    rw [inextensibleRotationSubunit_def, jacobiAmExt_of_sq_lt_one (by norm_num),
      jacobiAm_zero_modulus, id_eq, sub_zero]; dsimp only [φ]; rw [pureBendingRotation]; ring
  have hφ_d : ∀ x : ℝ, HasDerivAt φ κ_a x := fun x ↦
    (((hasDerivAt_id x).const_mul κ_a).const_add φ_a).congr_deriv (by ring)
  have hcont_φ : Continuous φ := continuous_iff_continuousAt.2 fun x ↦ (hφ_d x).continuousAt
  have hcont_u : Continuous (fun t ↦ cos (φ t) - 1) :=
    (continuous_cos.comp hcont_φ).sub continuous_const
  have hcont_w : Continuous (fun t ↦ sin (φ t)) := continuous_sin.comp hcont_φ
  have hu_d : ∀ x : ℝ, HasDerivAt u_s (cos (φ x) - 1) x := fun x ↦
    integral_hasDerivAt_right (hcont_u.intervalIntegrable 0 x)
      (hcont_u.stronglyMeasurableAtFilter volume (𝓝 x)) hcont_u.continuousAt
  have hw_d : ∀ x : ℝ, HasDerivAt w_s (-sin (φ x)) x := fun x ↦
    (integral_hasDerivAt_right (hcont_w.intervalIntegrable 0 x)
      (hcont_w.stronglyMeasurableAtFilter volume (𝓝 x)) hcont_w.continuousAt).neg
  refine ⟨hφ_sub, by simp [φ, pureBendingRotation], hφ_d, fun x ↦ hasDerivAt_const x κ_a, ?_, ?_⟩
  · have hF0 : forceResultant 0 0 = 0 := by rw [forceResultant_def]; simp
    rw [ellipticModulus_def, hF0, mul_zero, zero_div, sqrt_zero]
  · rw [isInextensibleBeamODE_iff]
    refine ⟨hEI.ne', fun x _ ↦ ⟨(hφ_d x).differentiableAt, (hu_d x).differentiableAt,
      (hw_d x).differentiableAt, ?_, (hu_d x).deriv, (hw_d x).deriv⟩⟩
    rw [(hφ_d x).deriv]; field_simp [hEI.ne']; ring

/-- Non-degenerate intended-domain witness verifying subunit (`k = 1 / √2 < 1`) and superunit
(`k = 2 > 1`) analytical beam solutions for `IsInextensibleBeamODE` with `k * k̃ = 1`. -/
theorem analyticalSolution_nondegenerate_witness :
    (let EI : ℝ := 1; let X_ab : ℝ := 1; let Z_ab : ℝ := 0; let φ_a : ℝ := π; let κ_a : ℝ := 2
     let b : ℝ := √2; let k := ellipticModulus EI X_ab Z_ab φ_a κ_a
     let k_tilde := reciprocalModulus EI X_ab Z_ab φ_a κ_a
     k = 1 / √2 ∧ k * k_tilde = 1 ∧ IsInextensibleBeamODE EI X_ab Z_ab (-2 * √2)
       (inextensibleDispUSubunit k 0 b 0 0 0) (inextensibleDispWSubunit k 0 b 0 0 0) 1
       (inextensibleDispUSubunit k 0 b 0 0) (inextensibleDispWSubunit k 0 b 0 0)
       (inextensibleRotationSubunit k 0 b 0)) ∧
    (let EI : ℝ := 1; let X_ab : ℝ := 1; let Z_ab : ℝ := 0; let φ_a : ℝ := 0; let κ_a : ℝ := 1
     let k := ellipticModulus EI X_ab Z_ab φ_a κ_a
     let k_tilde := reciprocalModulus EI X_ab Z_ab φ_a κ_a
     k = 2 ∧ k_tilde = 1 / 2 ∧ k * k_tilde = 1 ∧ IsInextensibleBeamODE EI X_ab Z_ab (-1)
       (inextensibleDispUSuperunit k_tilde 0 1 0 0 0)
       (inextensibleDispWSuperunit k_tilde 0 1 0 0 0) 1
       (inextensibleDispUSuperunit k_tilde 0 1 0 0) (inextensibleDispWSuperunit k_tilde 0 1 0 0)
       (inextensibleRotationSuperunit k_tilde 0 1 0)) := by
  have hF : forceResultant 1 0 = 1 := by rw [forceResultant_def]; simp
  have hα : forceAngle 1 0 = 0 := by rw [forceAngle_of_pos zero_lt_one, zero_div, arctan_zero]
  refine ⟨?_, ?_⟩
  · intro EI X_ab Z_ab φ_a κ_a b k k_tilde
    have hN : leftNormalForce 1 0 π = 1 := by rw [leftNormalForce_def]; simp
    have hden : 0 < 2 * (forceResultant 1 0 + leftNormalForce 1 0 π) + 1 * (2 : ℝ) ^ 2 := by
      rw [hF, hN]; norm_num
    have hk : k = 1 / √2 := by
      dsimp only [k, EI, X_ab, Z_ab, φ_a, κ_a]; rw [ellipticModulus_def, hF, hN,
        show (4 : ℝ) * 1 / (2 * (1 + 1) + 1 * 2 ^ 2) = 1 / 2 by norm_num, Real.sqrt_div zero_le_one,
        Real.sqrt_one]
    have hode := isInextensibleBeamODE_subunit (k := k) (b := b) zero_lt_one
      (by rw [hk, one_div_pow, Real.sq_sqrt (by norm_num)]; norm_num) (by dsimp [b]; positivity)
      (by rw [hk]; positivity) 1 0 (-2 * √2) 0 0 0 1 (by rw [hk, hF, one_div_pow,
        show b = √2 from rfl, Real.sq_sqrt (by norm_num)]; norm_num)
      (by rw [jacobiDnExt_zero]; dsimp [b]; ring)
    dsimp only at hode; rw [hα] at hode
    exact ⟨hk, ellipticModulus_mul_reciprocalModulus (hF ▸ zero_lt_one) hden, hode⟩
  · intro EI X_ab Z_ab φ_a κ_a k k_tilde
    have hN : leftNormalForce 1 0 0 = -1 := by rw [leftNormalForce_def]; simp
    have hk : k = 2 := by
      dsimp only [k, EI, X_ab, Z_ab, φ_a, κ_a]; rw [ellipticModulus_def, hF, hN,
        show (4 : ℝ) * 1 / (2 * (1 + -1) + 1 * 1 ^ 2) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    have hkt : k_tilde = 1 / 2 := by
      dsimp only [k_tilde, EI, X_ab, Z_ab, φ_a, κ_a]
      rw [reciprocalModulus_def, hF, hN, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
      norm_num
    have hode := isInextensibleBeamODE_superunit (k_tilde := k_tilde) zero_lt_one
      (by rw [hkt]; norm_num) one_ne_zero 1 0 (-1) 0 0 0 1 (by rw [hF]; norm_num)
      (by rw [hkt, jacobiCnExt_zero]; norm_num)
    dsimp only at hode; rw [hα] at hode; exact ⟨hk, hkt, by rw [hk, hkt]; norm_num, hode⟩

end Papers.arxiv_2104_09262
