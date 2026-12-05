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

public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.Reciprocal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Algebraic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.LevelSet

/-!
# Elliptic Integrals and Reciprocal-Modulus Transformations for the Nonlinear Beam

First integrals, separation-of-variables reductions, and reciprocal-modulus elliptic integral and
Jacobi elliptic function transformations from Appendices A.1 and A.2 of Jirásek, La Malfa Ribolla,
and Horák (`arXiv:2104.09262v1`), under standard Lean axioms.

## Main declarations & source correspondence (`wileyNJD-AMA.tex`)

* Appendix A.1 (`\label{app:analytical}`, `\label{eq:varphif}`–`\label{ee263}`):
  `firstIntegral_of_secondOrderODE`, `separationOfVariables_of_secondOrderODE`,
  `extensiblePotential`, `firstIntegral_extensible`, `inextensiblePotential`, `forceResultant`,
  `leftNormalForce`, `forceAngle`, `inextensibleDenominator_eq_zero_iff`, `ellipticModulus`,
  `one_lt_ellipticModulus_iff`, `one_lt_ellipticModulus_iff_cos`, `reciprocalModulus`,
  `inextensibleRadicand_eq`, `inextensibleSeparation_integral`,
  `inextensibleSeparation_eq_coord`.
* Appendix A.2 (`\label{ee264}`–`\label{eq:ejktilde}`): `legendreF_eq_inv_mul_legendreF`,
  `legendreE_eq_reciprocal`, `jacobiAmExt`, `jacobiSnExt_reciprocal`, `jacobiCnExt_reciprocal`,
  `jacobiDnExt_reciprocal`, `legendreF_jacobiAmExt`, `jacobiAmExt_legendreF`.
* Non-degenerate joint-hypothesis witness: `ellipticTransformations_nondegenerate_witness`.

## Formalization Notes

None in this module (see `Papers.arxiv_2104_09262.CantileverAndInflexion` for the
Appendix A.6 inflection-point coordinate erratum).
-/

@[expose] public section

namespace Papers.arxiv_2104_09262

open _root_.Real Filter MeasureTheory intervalIntegral Set TauCeti TauCeti.Real
open scoped Topology

/-! ### Appendix A.1: First integral and reduction to elliptic integrals -/

/-- General energy first integral for an autonomous second-order ODE `φ'' + g(φ) = 0`:
if `G' = g` and the ODE holds on `uIcc x₀ x`, then `(φ')^2 + 2 G(φ)` is equal at `x` and `x₀`. -/
theorem firstIntegral_of_secondOrderODE {g G φ φ' : ℝ → ℝ} {x₀ x : ℝ}
    (hG : ∀ u : ℝ, HasDerivAt G (g u) u)
    (hφ : ∀ t ∈ uIcc x₀ x, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ uIcc x₀ x, HasDerivAt φ' (-g (φ t)) t) :
    φ' x ^ 2 + 2 * G (φ x) = φ' x₀ ^ 2 + 2 * G (φ x₀) := by
  have hzero : ∀ t ∈ uIcc x₀ x, HasDerivAt (fun y : ℝ ↦ φ' y ^ 2 + 2 * G (φ y)) 0 t :=
    fun t ht ↦ (((hφ' t ht).pow 2).add (((hG (φ t)).comp t (hφ t ht)).const_mul 2)).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hzero intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  linarith

/-- General separation-of-variables implicit solution formula for an autonomous second-order ODE
`φ'' + g(φ) = 0` whose first derivative preserves constant sign `s ∈ {1, -1}` on `uIcc x₀ x`. -/
theorem separationOfVariables_of_secondOrderODE {g G φ φ' : ℝ → ℝ} {x₀ x s : ℝ}
    (hG : ∀ u : ℝ, HasDerivAt G (g u) u)
    (hφ : ∀ t ∈ uIcc x₀ x, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ uIcc x₀ x, HasDerivAt φ' (-g (φ t)) t)
    (hs : s = 1 ∨ s = -1)
    (hsign : ∀ t ∈ uIcc x₀ x, 0 < s * φ' t) :
    let C := φ' x₀ ^ 2 + 2 * G (φ x₀)
    s * ∫ u in φ x₀..φ x, (C - 2 * G u) ^ (-1 / 2 : ℝ) = x - x₀ := by
  intro C
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hcont_φ : ContinuousOn φ (uIcc x₀ x) := fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt
  have hchain : ∫ t in x₀..x, φ' t • ((C - 2 * G (φ t)) ^ (-1 / 2 : ℝ)) =
      ∫ u in φ x₀..φ x, (C - 2 * G u) ^ (-1 / 2 : ℝ) := by
    rcases hs with rfl | rfl
    · refine intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (a := x₀) (b := x)
        (f := φ) (f' := φ') (g := fun u ↦ (C - 2 * G u) ^ (-1 / 2 : ℝ))
        hcont_φ (fun t ht ↦ hφ t (Ioo_subset_Icc_self ht)) fun t ht ↦ ?_
      have h1 := hsign t (Ioo_subset_Icc_self ht); linarith
    · refine intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos (a := x₀) (b := x)
        (f := φ) (f' := φ') (g := fun u ↦ (C - 2 * G u) ^ (-1 / 2 : ℝ))
        hcont_φ (fun t ht ↦ hφ t (Ioo_subset_Icc_self ht)) fun t ht ↦ ?_
      have h1 := hsign t (Ioo_subset_Icc_self ht); linarith
  have hid : s * ∫ u in φ x₀..φ x, (C - 2 * G u) ^ (-1 / 2 : ℝ) = ∫ _ in x₀..x, (1 : ℝ) := by
    rw [← hchain, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hsub : uIcc x₀ t ⊆ uIcc x₀ x := uIcc_subset_uIcc left_mem_uIcc ht
    have hfi := firstIntegral_of_secondOrderODE hG (fun y hy ↦ hφ y (hsub hy))
      (fun y hy ↦ hφ' y (hsub hy))
    have hCG : C - 2 * G (φ t) = φ' t ^ 2 := by dsimp only [C]; linarith
    have hpos : 0 < s * φ' t := hsign t ht
    have hsqrt : √(C - 2 * G (φ t)) = s * φ' t := by
      rw [hCG, sqrt_sq_eq_abs, ← abs_of_pos hpos, abs_mul, hs_abs, one_mul]
    rw [smul_eq_mul, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
      rpow_neg (by rw [hCG]; positivity), ← sqrt_eq_rpow, hsqrt, ← mul_assoc,
      mul_inv_cancel₀ hpos.ne']
  simpa using hid

/-- Potential energy density `G(φ)` of the extensible nonlinear beam element. -/
noncomputable def extensiblePotential (EI EA X_ab Z_ab φ : ℝ) : ℝ :=
  (X_ab / EI) * (1 - cos φ) + (Z_ab / EI) * sin φ +
    ((Z_ab ^ 2 - X_ab ^ 2) / (4 * EI * EA)) * (1 - cos (2 * φ)) -
    ((Z_ab * X_ab) / (2 * EI * EA)) * sin (2 * φ)

/-- Unfolding identity for `extensiblePotential`. -/
theorem extensiblePotential_def (EI EA X_ab Z_ab φ : ℝ) :
    extensiblePotential EI EA X_ab Z_ab φ =
      (X_ab / EI) * (1 - cos φ) + (Z_ab / EI) * sin φ +
        ((Z_ab ^ 2 - X_ab ^ 2) / (4 * EI * EA)) * (1 - cos (2 * φ)) -
        ((Z_ab * X_ab) / (2 * EI * EA)) * sin (2 * φ) := rfl

/-- At `φ = 0`, the extensible beam potential vanishes. -/
@[simp] theorem extensiblePotential_zero (EI EA X_ab Z_ab : ℝ) :
    extensiblePotential EI EA X_ab Z_ab 0 = 0 := by simp [extensiblePotential_def]

/-- Factored vs. expanded restoring force density `g(φ)` for extensible beams. -/
theorem extensibleRestoring_eq (EI EA X_ab Z_ab φ : ℝ) :
    (1 / EI) * (1 + (-X_ab * cos φ + Z_ab * sin φ) / EA) * (X_ab * sin φ + Z_ab * cos φ) =
      (X_ab / EI) * sin φ + (Z_ab / EI) * cos φ +
        ((Z_ab ^ 2 - X_ab ^ 2) / (2 * EI * EA)) * sin (2 * φ) -
        ((Z_ab * X_ab) / (EI * EA)) * cos (2 * φ) := by
  rw [sin_two_mul, cos_two_mul']
  rcases eq_or_ne EI 0 with rfl | hEI
  · simp
  · rcases eq_or_ne EA 0 with rfl | hEA
    · simp; ring
    · field_simp; ring

/-- Derivative of `extensiblePotential` with respect to sectional rotation `φ`. -/
theorem hasDerivAt_extensiblePotential (EI EA X_ab Z_ab φ : ℝ) :
    HasDerivAt (extensiblePotential EI EA X_ab Z_ab)
      ((1 / EI) * (1 + (-X_ab * cos φ + Z_ab * sin φ) / EA) *
        (X_ab * sin φ + Z_ab * cos φ)) φ := by
  have h1 : HasDerivAt (fun u : ℝ ↦ (X_ab / EI) * (1 - cos u)) ((X_ab / EI) * sin φ) φ := by
    simpa using ((hasDerivAt_cos φ).const_sub 1).const_mul (X_ab / EI)
  have h2φ : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 φ := by simpa using (hasDerivAt_id φ).const_mul 2
  refine (((h1.add ((hasDerivAt_sin φ).const_mul (Z_ab / EI))).add
    ((((hasDerivAt_cos (2 * φ)).comp φ h2φ).const_sub 1).const_mul
      ((Z_ab ^ 2 - X_ab ^ 2) / (4 * EI * EA)))).sub
    (((hasDerivAt_sin (2 * φ)).comp φ h2φ).const_mul ((Z_ab * X_ab) / (2 * EI * EA)))).congr_deriv
    (by rw [extensibleRestoring_eq EI EA X_ab Z_ab φ]; ring)

/-- Energy first integral for the extensible beam equation on `uIcc 0 x` with
`φ(0) = φ_a`, `φ'(0) = κ_a`. -/
theorem firstIntegral_extensible (EI EA X_ab Z_ab φ_a κ_a x : ℝ) {φ φ' : ℝ → ℝ}
    (hφ : ∀ t ∈ uIcc 0 x, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ uIcc 0 x, HasDerivAt φ'
      (-(1 / EI) * (1 + (-X_ab * cos (φ t) + Z_ab * sin (φ t)) / EA) *
        (X_ab * sin (φ t) + Z_ab * cos (φ t))) t)
    (h0 : φ 0 = φ_a) (h0' : φ' 0 = κ_a) :
    φ' x ^ 2 + 2 * extensiblePotential EI EA X_ab Z_ab (φ x) =
      κ_a ^ 2 + 2 * extensiblePotential EI EA X_ab Z_ab φ_a := by
  have h := firstIntegral_of_secondOrderODE (hasDerivAt_extensiblePotential EI EA X_ab Z_ab) hφ
    (fun t ht ↦ (hφ' t ht).congr_deriv (by ring))
  rwa [h0, h0'] at h

/-- Reduced potential energy density `G(φ)` of the axially inextensible beam element. -/
noncomputable def inextensiblePotential (EI X_ab Z_ab φ : ℝ) : ℝ :=
  (X_ab / EI) * (1 - cos φ) + (Z_ab / EI) * sin φ

/-- Unfolding identity for `inextensiblePotential`. -/
theorem inextensiblePotential_def (EI X_ab Z_ab φ : ℝ) :
    inextensiblePotential EI X_ab Z_ab φ = (X_ab / EI) * (1 - cos φ) + (Z_ab / EI) * sin φ := rfl

/-- At `φ = 0`, the inextensible beam potential vanishes. -/
@[simp] theorem inextensiblePotential_zero (EI X_ab Z_ab : ℝ) :
    inextensiblePotential EI X_ab Z_ab 0 = 0 := by simp [inextensiblePotential_def]

/-- Derivative of `inextensiblePotential` with respect to sectional rotation `φ`. -/
theorem hasDerivAt_inextensiblePotential (EI X_ab Z_ab φ : ℝ) :
    HasDerivAt (inextensiblePotential EI X_ab Z_ab) ((X_ab * sin φ + Z_ab * cos φ) / EI) φ := by
  have h1 : HasDerivAt (fun u : ℝ ↦ (X_ab / EI) * (1 - cos u)) ((X_ab / EI) * sin φ) φ := by
    simpa using ((hasDerivAt_cos φ).const_sub 1).const_mul (X_ab / EI)
  exact (h1.add ((hasDerivAt_sin φ).const_mul (Z_ab / EI))).congr_deriv (by ring)

/-- Resultant force magnitude `F_ab = √(X_ab^2 + Z_ab^2)` at the left end section. -/
noncomputable def forceResultant (X_ab Z_ab : ℝ) : ℝ := √(X_ab ^ 2 + Z_ab ^ 2)

/-- Unfolding identity for `forceResultant`. -/
theorem forceResultant_def (X_ab Z_ab : ℝ) :
    forceResultant X_ab Z_ab = √(X_ab ^ 2 + Z_ab ^ 2) := rfl

/-- Left-end normal force `N_ab = -X_ab cos φ_a + Z_ab sin φ_a`. -/
noncomputable def leftNormalForce (X_ab Z_ab φ_a : ℝ) : ℝ := -X_ab * cos φ_a + Z_ab * sin φ_a

/-- Unfolding identity for `leftNormalForce`. -/
theorem leftNormalForce_def (X_ab Z_ab φ_a : ℝ) :
    leftNormalForce X_ab Z_ab φ_a = -X_ab * cos φ_a + Z_ab * sin φ_a := rfl

/-- Clockwise inclination angle `α` of the end force `(X_ab, Z_ab)` relative to the `x`-axis. -/
noncomputable def forceAngle (X_ab Z_ab : ℝ) : ℝ := Complex.arg (X_ab + Z_ab * Complex.I)

/-- Unfolding identity for `forceAngle`. -/
theorem forceAngle_def (X_ab Z_ab : ℝ) :
    forceAngle X_ab Z_ab = Complex.arg (X_ab + Z_ab * Complex.I) := rfl

private lemma norm_complex_eq_forceResultant (X_ab Z_ab : ℝ) :
    ‖(X_ab + Z_ab * Complex.I : ℂ)‖ = forceResultant X_ab Z_ab := by
  rw [forceResultant_def, Complex.norm_def, Complex.normSq_apply]; simp [sq]

/-- Polar decomposition for `X_ab`: `F_ab cos α = X_ab`. -/
@[simp] theorem forceResultant_mul_cos_forceAngle (X_ab Z_ab : ℝ) :
    forceResultant X_ab Z_ab * cos (forceAngle X_ab Z_ab) = X_ab := by
  rw [← norm_complex_eq_forceResultant, forceAngle_def]; simp

/-- Polar decomposition for `Z_ab`: `F_ab sin α = Z_ab`. -/
@[simp] theorem forceResultant_mul_sin_forceAngle (X_ab Z_ab : ℝ) :
    forceResultant X_ab Z_ab * sin (forceAngle X_ab Z_ab) = Z_ab := by
  rw [← norm_complex_eq_forceResultant, forceAngle_def]; simp

/-- For `X_ab > 0`, `forceAngle X_ab Z_ab = arctan (Z_ab / X_ab)`. -/
theorem forceAngle_of_pos {X_ab : ℝ} (hX : 0 < X_ab) (Z_ab : ℝ) :
    forceAngle X_ab Z_ab = arctan (Z_ab / X_ab) := by
  set α := forceAngle X_ab Z_ab
  have hF : 0 < forceResultant X_ab Z_ab := sqrt_pos.2 (by positivity)
  have hcos_mul := forceResultant_mul_cos_forceAngle X_ab Z_ab
  have hsin_mul := forceResultant_mul_sin_forceAngle X_ab Z_ab
  have hcos_pos : 0 < cos α := by nlinarith
  have harg1 : -π < α := Complex.neg_pi_lt_arg _
  have harg2 : α ≤ π := Complex.arg_le_pi _
  have hlt1 : -(π / 2) < α := by
    by_contra hle; push Not at hle
    have hc := cos_nonneg_of_neg_pi_div_two_le_of_le (x := α + π) (by linarith) (by linarith)
    rw [cos_add_pi] at hc; linarith
  have hlt2 : α < π / 2 := by
    by_contra hle; push Not at hle
    have hc := cos_nonneg_of_neg_pi_div_two_le_of_le (x := α - π) (by linarith) (by linarith)
    rw [cos_sub_pi] at hc; linarith
  have htan : Z_ab / X_ab = tan α := by
    rw [tan_eq_sin_div_cos]; symm
    calc sin α / cos α = (forceResultant X_ab Z_ab * sin α) / (forceResultant X_ab Z_ab * cos α) :=
          (mul_div_mul_left _ _ hF.ne').symm
      _ = Z_ab / X_ab := by rw [hsin_mul, hcos_mul]
  rw [htan, arctan_tan hlt1 hlt2]

/-- For `(X_ab, Z_ab) = (F cos α, F sin α)` with `F > 0` and `α ∈ (-π, π]`, `forceAngle` is `α`. -/
theorem forceAngle_polar {F α : ℝ} (hF : 0 < F) (hα1 : -π < α) (hα2 : α ≤ π) :
    forceAngle (F * cos α) (F * sin α) = α := by
  rw [forceAngle_def, show (↑(F * cos α) + ↑(F * sin α) * Complex.I : ℂ) =
    (F : ℂ) * Complex.exp (α * Complex.I) by rw [Complex.exp_mul_I]; push_cast; ring,
    Complex.arg_real_mul _ hF, Complex.arg_exp_mul_I]
  exact toIocMod_eq_self two_pi_pos |>.2 ⟨by linarith, by linarith⟩

/-- Normal force via resultant and angle: `N_ab = -F_ab cos (φ_a + α)`. -/
theorem leftNormalForce_eq_neg_forceResultant_mul_cos (X_ab Z_ab φ_a : ℝ) :
    leftNormalForce X_ab Z_ab φ_a =
      -forceResultant X_ab Z_ab * cos (φ_a + forceAngle X_ab Z_ab) := by
  calc leftNormalForce X_ab Z_ab φ_a
      = -(forceResultant X_ab Z_ab * cos (forceAngle X_ab Z_ab)) * cos φ_a +
          (forceResultant X_ab Z_ab * sin (forceAngle X_ab Z_ab)) * sin φ_a := by
          simp [leftNormalForce]
    _ = -forceResultant X_ab Z_ab * cos (φ_a + forceAngle X_ab Z_ab) := by rw [cos_add]; ring

/-- Non-negativity of `2 (F_ab + N_ab) + EI κ_a^2` for `EI ≥ 0`. -/
theorem two_mul_forceResultant_add_leftNormalForce_add_nonneg
    {EI : ℝ} (hEI : 0 ≤ EI) (X_ab Z_ab φ_a κ_a : ℝ) :
    0 ≤ 2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2 := by
  rw [leftNormalForce_eq_neg_forceResultant_mul_cos, forceResultant_def]
  nlinarith [sqrt_nonneg (X_ab ^ 2 + Z_ab ^ 2), cos_le_one (φ_a + forceAngle X_ab Z_ab),
    sq_nonneg κ_a]

/-- For `EI > 0`, the denominator `2 (F_ab + N_ab) + EI κ_a^2` vanishes if and only if
`N_ab = -F_ab` and `κ_a = 0` (uniaxial tension). -/
theorem inextensibleDenominator_eq_zero_iff {EI : ℝ} (hEI : 0 < EI) (X_ab Z_ab φ_a κ_a : ℝ) :
    2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2 = 0 ↔
      leftNormalForce X_ab Z_ab φ_a = -forceResultant X_ab Z_ab ∧ κ_a = 0 := by
  constructor
  · intro h
    have hFN : 0 ≤ forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a := by
      rw [leftNormalForce_eq_neg_forceResultant_mul_cos, forceResultant_def]
      nlinarith [sqrt_nonneg (X_ab ^ 2 + Z_ab ^ 2), cos_le_one (φ_a + forceAngle X_ab Z_ab)]
    have hκ_pos : 0 ≤ EI * κ_a ^ 2 := by positivity
    have hκ_sq : EI * κ_a ^ 2 = 0 := by linarith
    have hκ : κ_a = 0 := sq_eq_zero_iff.1 ((mul_eq_zero.1 hκ_sq).resolve_left hEI.ne')
    exact ⟨by linarith, hκ⟩
  · rintro ⟨hN, hκ⟩
    rw [hN, hκ]
    ring

/-- Elliptic modulus `k = √(4 F_ab / (2 (F_ab + N_ab) + EI κ_a^2))` for the inextensible beam. -/
noncomputable def ellipticModulus (EI X_ab Z_ab φ_a κ_a : ℝ) : ℝ :=
  √(4 * forceResultant X_ab Z_ab /
    (2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2))

/-- Unfolding identity for `ellipticModulus`. -/
theorem ellipticModulus_def (EI X_ab Z_ab φ_a κ_a : ℝ) :
    ellipticModulus EI X_ab Z_ab φ_a κ_a = √(4 * forceResultant X_ab Z_ab /
      (2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2)) := rfl

/-- Reciprocal elliptic modulus `k̃ = √((2 (F_ab + N_ab) + EI κ_a^2) / (4 F_ab))`. -/
noncomputable def reciprocalModulus (EI X_ab Z_ab φ_a κ_a : ℝ) : ℝ :=
  √((2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2) /
    (4 * forceResultant X_ab Z_ab))

/-- Unfolding identity for `reciprocalModulus`. -/
theorem reciprocalModulus_def (EI X_ab Z_ab φ_a κ_a : ℝ) :
    reciprocalModulus EI X_ab Z_ab φ_a κ_a =
      √((2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2) /
        (4 * forceResultant X_ab Z_ab)) := rfl

/-- Product `k * k̃ = 1` whenever `F_ab > 0` and `2 (F_ab + N_ab) + EI κ_a^2 > 0`. -/
theorem ellipticModulus_mul_reciprocalModulus {EI X_ab Z_ab φ_a κ_a : ℝ}
    (hF : 0 < forceResultant X_ab Z_ab)
    (hden : 0 < 2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2) :
    ellipticModulus EI X_ab Z_ab φ_a κ_a * reciprocalModulus EI X_ab Z_ab φ_a κ_a = 1 := by
  rw [ellipticModulus_def, reciprocalModulus_def, ← sqrt_mul (by positivity),
    show (4 * forceResultant X_ab Z_ab /
      (2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2)) *
      ((2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2) /
        (4 * forceResultant X_ab Z_ab)) = 1 by field_simp [hF.ne', hden.ne'], sqrt_one]

private lemma cos_eq_one_sub_two_mul_sin_sq (x : ℝ) : cos x = 1 - 2 * sin (x / 2) ^ 2 := by
  have h1 := cos_two_mul (x / 2); have h2 := sin_sq_add_cos_sq (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h1; linarith

/-- Algebraic identity `k̃^2 = sin^2((φ_a + α)/2) + M_ab^2 / (4 EI F_ab)` for `M_ab = -EI κ_a`. -/
theorem reciprocalModulus_sq_eq {EI : ℝ} (hEI : 0 < EI) {X_ab Z_ab : ℝ}
    (hF : 0 < forceResultant X_ab Z_ab) (φ_a κ_a : ℝ) :
    reciprocalModulus EI X_ab Z_ab φ_a κ_a ^ 2 =
      sin ((φ_a + forceAngle X_ab Z_ab) / 2) ^ 2 +
        (-EI * κ_a) ^ 2 / (4 * EI * forceResultant X_ab Z_ab) := by
  rw [reciprocalModulus_def, sq_sqrt (div_nonneg
    (two_mul_forceResultant_add_leftNormalForce_add_nonneg hEI.le X_ab Z_ab φ_a κ_a)
    (by positivity)), leftNormalForce_eq_neg_forceResultant_mul_cos, cos_eq_one_sub_two_mul_sin_sq]
  field_simp; ring

private lemma c1_add_A_pos {EI : ℝ} (hEI : 0 < EI) (X_ab Z_ab φ_a κ_a : ℝ)
    (hden : 0 < 2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2) :
    0 < (κ_a ^ 2 + 2 * leftNormalForce X_ab Z_ab φ_a / EI) +
      2 * forceResultant X_ab Z_ab / EI := by
  rw [show (κ_a ^ 2 + 2 * leftNormalForce X_ab Z_ab φ_a / EI) + 2 * forceResultant X_ab Z_ab / EI =
    (2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2) / EI by
      field_simp; ring]
  exact div_pos hden hEI

/-- Criterion for `k > 1` in terms of `c₁ = κ_a^2 + 2 N_ab / EI` and `A = 2 F_ab / EI`:
`1 < k ↔ c₁ < A` whenever `EI > 0` and `c₁ + A > 0`. -/
theorem one_lt_ellipticModulus_iff {EI : ℝ} (hEI : 0 < EI) (X_ab Z_ab φ_a κ_a : ℝ)
    (hcA : 0 < (κ_a ^ 2 + 2 * leftNormalForce X_ab Z_ab φ_a / EI) +
      2 * forceResultant X_ab Z_ab / EI) :
    let F_ab := forceResultant X_ab Z_ab; let N_ab := leftNormalForce X_ab Z_ab φ_a
    let c₁ := κ_a ^ 2 + 2 * N_ab / EI; let A := 2 * F_ab / EI
    1 < ellipticModulus EI X_ab Z_ab φ_a κ_a ↔ c₁ < A := by
  intro F_ab N_ab c₁ A
  have hden_eq : 2 * (F_ab + N_ab) + EI * κ_a ^ 2 = EI * (c₁ + A) := by
    dsimp only [c₁, A]; field_simp; ring
  have hden : 0 < 2 * (F_ab + N_ab) + EI * κ_a ^ 2 := by
    rw [hden_eq]; exact mul_pos hEI hcA
  rw [ellipticModulus_def, show (1 : ℝ) = √1 by simp,
    Real.sqrt_lt_sqrt_iff (by norm_num : (0 : ℝ) ≤ 1)]
  change 1 < 4 * F_ab / (2 * (F_ab + N_ab) + EI * κ_a ^ 2) ↔ c₁ < A
  rw [lt_div_iff₀ hden, one_mul, hden_eq,
    show 4 * F_ab = 2 * (EI * A) by dsimp only [A]; field_simp; ring]
  constructor <;> intro h <;> nlinarith

/-- Criterion for `k > 1` in terms of `M_ab = -EI κ_a` and `cos (φ_a + α)`:
`1 < k ↔ M_ab^2 / EI < 2 F_ab (1 + cos (φ_a + α))`. -/
theorem one_lt_ellipticModulus_iff_cos {EI : ℝ} (hEI : 0 < EI) (X_ab Z_ab φ_a κ_a : ℝ)
    (hden : 0 < 2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2) :
    let F_ab := forceResultant X_ab Z_ab; let α := forceAngle X_ab Z_ab
    let M_ab := -EI * κ_a
    1 < ellipticModulus EI X_ab Z_ab φ_a κ_a ↔
      M_ab ^ 2 / EI < 2 * F_ab * (1 + cos (φ_a + α)) := by
  intro F_ab α M_ab
  have hcA := c1_add_A_pos hEI X_ab Z_ab φ_a κ_a hden
  have hiff := one_lt_ellipticModulus_iff hEI X_ab Z_ab φ_a κ_a hcA
  dsimp only at hiff
  rw [hiff]
  have hc1 : κ_a ^ 2 + 2 * leftNormalForce X_ab Z_ab φ_a / EI =
      (M_ab ^ 2 / EI - 2 * F_ab * cos (φ_a + α)) / EI := by
    rw [leftNormalForce_eq_neg_forceResultant_mul_cos]
    dsimp only [F_ab, α, M_ab]
    field_simp; ring
  rw [show (κ_a ^ 2 + 2 * leftNormalForce X_ab Z_ab φ_a / EI < 2 * F_ab / EI) ↔
      M_ab ^ 2 / EI < 2 * F_ab * (1 + cos (φ_a + α)) by
    rw [hc1, div_lt_div_iff_of_pos_right hEI]
    constructor <;> intro h <;> linarith]

/-- Radicand identity for separation of variables:
`c₁ + c₂ cos θ + c₃ sin θ = (c₁ + A) (1 - k^2 sin^2((θ + α)/2))`. -/
theorem inextensibleRadicand_eq {EI : ℝ} (hEI : 0 < EI) (X_ab Z_ab φ_a κ_a θ : ℝ)
    (hden : 0 < 2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2) :
    let F_ab := forceResultant X_ab Z_ab; let N_ab := leftNormalForce X_ab Z_ab φ_a
    let α := forceAngle X_ab Z_ab; let c₁ := κ_a ^ 2 + 2 * N_ab / EI
    let c₂ := 2 * X_ab / EI; let c₃ := -2 * Z_ab / EI; let A := 2 * F_ab / EI
    let k := ellipticModulus EI X_ab Z_ab φ_a κ_a
    c₁ + c₂ * cos θ + c₃ * sin θ = (c₁ + A) * (1 - k ^ 2 * sin ((θ + α) / 2) ^ 2) := by
  intro F_ab N_ab α c₁ c₂ c₃ A k
  have hk2 : k ^ 2 = 4 * F_ab / (2 * (F_ab + N_ab) + EI * κ_a ^ 2) :=
    sq_sqrt (div_nonneg (mul_nonneg (by norm_num) (sqrt_nonneg _)) hden.le)
  have htrig : c₂ * cos θ + c₃ * sin θ = A * cos (θ + α) := by
    calc c₂ * cos θ + c₃ * sin θ
        = (2 / EI) * ((F_ab * cos α) * cos θ - (F_ab * sin α) * sin θ) := by
            dsimp only [F_ab, α, c₂, c₃]; simp; ring
      _ = A * cos (θ + α) := by dsimp only [A]; rw [cos_add]; ring
  rw [add_assoc, htrig, cos_eq_one_sub_two_mul_sin_sq (θ + α)]
  set D := κ_a ^ 2 * EI + N_ab * 2 + F_ab * 2
  have hD : D ≠ 0 := by intro h; apply hden.ne'; dsimp only [D] at h; linear_combination h
  dsimp only [c₁, A]; rw [hk2, show 2 * (F_ab + N_ab) + EI * κ_a ^ 2 = D by dsimp only [D]; ring]
  field_simp [hEI.ne', hD]; ring

/-- Elliptic integral separation-of-variables identity:
`∫ θ in a..b, (c₁ + c₂ cos θ + c₃ sin θ)^(-1/2) =`
`(2 / √(c₁ + A)) * ∫ t in (a+α)/2..(b+α)/2, (1 - k^2 sin^2 t)^(-1/2)`. -/
theorem inextensibleSeparation_integral {EI : ℝ} (hEI : 0 < EI) (X_ab Z_ab φ_a κ_a a b : ℝ)
    (hden : 0 < 2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2) :
    let F_ab := forceResultant X_ab Z_ab; let N_ab := leftNormalForce X_ab Z_ab φ_a
    let α := forceAngle X_ab Z_ab; let c₁ := κ_a ^ 2 + 2 * N_ab / EI
    let c₂ := 2 * X_ab / EI; let c₃ := -2 * Z_ab / EI; let A := 2 * F_ab / EI
    let k := ellipticModulus EI X_ab Z_ab φ_a κ_a
    (∫ θ in a..b, (c₁ + c₂ * cos θ + c₃ * sin θ) ^ (-1 / 2 : ℝ)) =
      (2 / √(c₁ + A)) *
        ∫ t in (a + α) / 2..(b + α) / 2, (1 - k ^ 2 * sin t ^ 2) ^ (-1 / 2 : ℝ) := by
  intro F_ab N_ab α c₁ c₂ c₃ A k
  have hcA : 0 < c₁ + A := c1_add_A_pos hEI X_ab Z_ab φ_a κ_a hden
  have hrhs : (∫ θ in a..b, (c₁ + c₂ * cos θ + c₃ * sin θ) ^ (-1 / 2 : ℝ)) =
      (1 / √(c₁ + A)) *
        ∫ θ in a..b, (1 - k ^ 2 * sin ((θ + α) / 2) ^ 2) ^ (-1 / 2 : ℝ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [inextensibleRadicand_eq hEI X_ab Z_ab φ_a κ_a θ hden]
    rcases le_or_gt 0 (1 - k ^ 2 * sin ((θ + α) / 2) ^ 2) with hbase | hneg
    · rw [mul_rpow hcA.le hbase, neg_div, rpow_neg hcA.le, ← sqrt_eq_rpow, inv_eq_one_div]
    · have hm := mul_neg_of_pos_of_neg hcA hneg
      rw [rpow_def_of_neg hm, rpow_def_of_neg hneg, Real.log_mul hcA.ne' hneg.ne, add_mul,
        Real.exp_add, ← rpow_def_of_pos hcA, neg_div, rpow_neg hcA.le, ← sqrt_eq_rpow,
        inv_eq_one_div]; ring
  rw [hrhs]
  have h1 := (intervalIntegral.integral_comp_add_right
    (fun θ ↦ (1 - k ^ 2 * sin (θ / 2) ^ 2) ^ (-1 / 2 : ℝ)) α (a := a) (b := b)).trans
    (intervalIntegral.integral_comp_div
      (fun t ↦ (1 - k ^ 2 * sin t ^ 2) ^ (-1 / 2 : ℝ)) (two_ne_zero : (2 : ℝ) ≠ 0)
      (a := a + α) (b := b + α))
  simp only [smul_eq_mul, add_div] at h1
  rw [← add_div, ← add_div] at h1
  rw [show (∫ θ in a..b, (1 - k ^ 2 * sin ((θ + α) / 2) ^ 2) ^ (-1 / 2 : ℝ)) =
      ∫ θ in a..b, (1 - k ^ 2 * sin (θ / 2 + α / 2) ^ 2) ^ (-1 / 2 : ℝ) by simp_rw [add_div], h1]
  ring

/-- Separation-of-variables time-coordinate identity along any solution `φ` of the inextensible
second-order ODE whose derivative keeps constant nonzero sign `Real.sign κ_a` on `uIcc 0 x`. -/
theorem inextensibleSeparation_eq_coord {EI : ℝ} (hEI : 0 < EI)
    (X_ab Z_ab φ_a κ_a x : ℝ) (hκ : κ_a ≠ 0)
    (hden : 0 < 2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2)
    {φ φ' : ℝ → ℝ} (hφ : ∀ t ∈ uIcc 0 x, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ uIcc 0 x, HasDerivAt φ' (-(X_ab * sin (φ t) + Z_ab * cos (φ t)) / EI) t)
    (h0 : φ 0 = φ_a) (h0' : φ' 0 = κ_a)
    (hsign : ∀ t ∈ uIcc 0 x, 0 < Real.sign κ_a * φ' t) :
    let F_ab := forceResultant X_ab Z_ab; let N_ab := leftNormalForce X_ab Z_ab φ_a
    let α := forceAngle X_ab Z_ab; let c₁ := κ_a ^ 2 + 2 * N_ab / EI
    let A := 2 * F_ab / EI; let k := ellipticModulus EI X_ab Z_ab φ_a κ_a
    (2 * Real.sign κ_a / √(c₁ + A)) *
      ∫ t in (φ_a + α) / 2..(φ x + α) / 2, (1 - k ^ 2 * sin t ^ 2) ^ (-1 / 2 : ℝ) = x := by
  intro F_ab N_ab α c₁ A k
  have hcA : 0 < c₁ + A := c1_add_A_pos hEI X_ab Z_ab φ_a κ_a hden
  have hsgn_sq : Real.sign κ_a ^ 2 = 1 := by
    rcases lt_or_gt_of_ne hκ with hlt | hgt
    · simp [Real.sign_of_neg hlt]
    · simp [Real.sign_of_pos hgt]
  have henergy : ∀ t ∈ uIcc 0 x,
      φ' t ^ 2 = (c₁ + A) * (1 - k ^ 2 * sin ((φ t + α) / 2) ^ 2) := by
    intro t ht
    have hsub : uIcc 0 t ⊆ uIcc 0 x := uIcc_subset_uIcc left_mem_uIcc ht
    have hfi := firstIntegral_of_secondOrderODE (hasDerivAt_inextensiblePotential EI X_ab Z_ab)
      (fun y hy ↦ hφ y (hsub hy))
      (fun y hy ↦ (hφ' y (hsub hy)).congr_deriv (by ring))
    rw [h0, h0'] at hfi
    have hrad := inextensibleRadicand_eq hEI X_ab Z_ab φ_a κ_a (φ t) hden
    dsimp only at hrad
    rw [← hrad, show φ' t ^ 2 = κ_a ^ 2 + 2 * inextensiblePotential EI X_ab Z_ab φ_a -
        2 * inextensiblePotential EI X_ab Z_ab (φ t) by linarith,
      inextensiblePotential_def, inextensiblePotential_def, leftNormalForce_def]; ring
  have hpos_rad : ∀ t ∈ uIcc 0 x, 0 < 1 - k ^ 2 * sin ((φ t + α) / 2) ^ 2 := fun t ht ↦ by
    have hst : 0 < φ' t ^ 2 := by
      have h1 := hsign t ht; nlinarith [sq_nonneg (Real.sign κ_a), sq_nonneg (φ' t), hsgn_sq]
    rw [henergy t ht] at hst; exact pos_of_mul_pos_right hst hcA.le
  let u : ℝ → ℝ := fun t ↦ (φ t + α) / 2
  have hu : ∀ t ∈ uIcc 0 x, HasDerivAt u (φ' t / 2) t := fun t ht ↦ by
    simpa [u] using ((hφ t ht).add_const α).div_const 2
  have hchain : ∫ t in (0 : ℝ)..x, (φ' t / 2) • ((1 - k ^ 2 * sin (u t) ^ 2) ^ (-1 / 2 : ℝ)) =
      ∫ s in u 0..u x, (1 - k ^ 2 * sin s ^ 2) ^ (-1 / 2 : ℝ) := by
    have hcont_u : ContinuousOn u (uIcc 0 x) := fun t ht ↦ (hu t ht).continuousAt.continuousWithinAt
    rcases lt_or_gt_of_ne hκ with hlt | hgt
    · refine intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos (a := 0) (b := x)
        (f := u) (f' := fun t ↦ φ' t / 2) (g := fun s ↦ (1 - k ^ 2 * sin s ^ 2) ^ (-1 / 2 : ℝ))
        hcont_u (fun t ht ↦ hu t (Ioo_subset_Icc_self ht)) fun t ht ↦ ?_
      have h1 := hsign t (Ioo_subset_Icc_self ht); rw [Real.sign_of_neg hlt] at h1; linarith
    · refine intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (a := 0) (b := x)
        (f := u) (f' := fun t ↦ φ' t / 2) (g := fun s ↦ (1 - k ^ 2 * sin s ^ 2) ^ (-1 / 2 : ℝ))
        hcont_u (fun t ht ↦ hu t (Ioo_subset_Icc_self ht)) fun t ht ↦ ?_
      have h1 := hsign t (Ioo_subset_Icc_self ht); rw [Real.sign_of_pos hgt] at h1; linarith
  have hid : (2 * Real.sign κ_a / √(c₁ + A)) *
      ∫ s in u 0..u x, (1 - k ^ 2 * sin s ^ 2) ^ (-1 / 2 : ℝ) = ∫ t in (0 : ℝ)..x, (1 : ℝ) := by
    rw [← hchain, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hsgn_prod : Real.sign κ_a * φ' t = √(c₁ + A) * √(1 - k ^ 2 * sin (u t) ^ 2) := by
      have habs : |Real.sign κ_a| = 1 := by
        nlinarith [abs_nonneg (Real.sign κ_a), sq_abs (Real.sign κ_a), hsgn_sq]
      rw [← sqrt_mul hcA.le, ← henergy t ht, sqrt_sq_eq_abs, ← abs_of_pos (hsign t ht), abs_mul,
        habs, one_mul]
    have hne_den : √(c₁ + A) * √(1 - k ^ 2 * sin (u t) ^ 2) ≠ 0 :=
      mul_ne_zero (sqrt_pos.2 hcA).ne' (sqrt_pos.2 (hpos_rad t ht)).ne'
    rw [smul_eq_mul, legendreF_integrand_eq_inv_sqrt,
      show (2 * Real.sign κ_a / √(c₁ + A)) * ((φ' t / 2) * (√(1 - k ^ 2 * sin (u t) ^ 2))⁻¹) =
        (Real.sign κ_a * φ' t) / (√(c₁ + A) * √(1 - k ^ 2 * sin (u t) ^ 2)) by field_simp,
      hsgn_prod, div_self hne_den]
  simpa [u, h0] using hid

/-! ### Appendix A.2: Reciprocal-modulus transformations for `k > 1` -/

private lemma sin_abs_le_inv_of_nonneg_le_arcsin {φ k : ℝ} (hk : 1 < k) (hφ0 : 0 ≤ φ)
    (hφ : φ ≤ arcsin (1 / k)) : |φ| ≤ π / 2 ∧ |k * sin φ| ≤ 1 := by
  have hk0 : 0 < k := by linarith
  have harc_le : arcsin (1 / k) ≤ π / 2 := arcsin_le_pi_div_two (1 / k)
  have hφ_pi : |φ| ≤ π / 2 := (abs_of_nonneg hφ0).symm ▸ hφ.trans harc_le
  have hsin_nonneg : 0 ≤ sin φ :=
    sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [abs_le.1 hφ_pi, pi_pos])
  have hsin_le : sin φ ≤ 1 / k := by
    have h := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) harc_le hφ
    rwa [sin_arcsin (by linarith [div_nonneg zero_le_one hk0.le]) ((div_le_one hk0).2 hk.le)] at h
  refine ⟨hφ_pi, ?_⟩
  rw [abs_of_nonneg (mul_nonneg hk0.le hsin_nonneg)]
  calc k * sin φ ≤ k * (1 / k) := mul_le_mul_of_nonneg_left hsin_le hk0.le
    _ = 1 := mul_one_div_cancel hk0.ne'

/-- Reciprocal-modulus transformation for `legendreF` (`k > 1`, `|φ| ≤ arcsin (1 / k)`). -/
theorem legendreF_eq_inv_mul_legendreF {φ k : ℝ} (hk : 1 < k) (hφ : |φ| ≤ arcsin (1 / k)) :
    legendreF φ k = (1 / k) * legendreF (arcsin (k * sin φ)) (1 / k) := by
  wlog hφ0 : 0 ≤ φ generalizing φ
  · have h := this (by simpa [abs_neg] using hφ) (by linarith : 0 ≤ -φ)
    rw [legendreF_neg, sin_neg, mul_neg, arcsin_neg, legendreF_neg] at h
    linarith
  have hk0 : 0 < k := by linarith
  have hφ_le : φ ≤ arcsin (1 / k) := (abs_of_nonneg hφ0) ▸ hφ
  obtain ⟨hφ_pi, hksin⟩ := sin_abs_le_inv_of_nonneg_le_arcsin hk hφ0 hφ_le
  have harc_pi : |arcsin (k * sin φ)| ≤ π / 2 :=
    abs_le.2 ⟨neg_pi_div_two_le_arcsin _, arcsin_le_pi_div_two _⟩
  rw [legendreF_eq_integral_algebraic k hφ_pi, legendreF_eq_integral_algebraic (1 / k) harc_pi,
    sin_arcsin (neg_le_of_abs_le hksin) (le_of_abs_le hksin)]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun s : ℝ ↦ ((1 - s ^ 2) * (1 - (1 / k) ^ 2 * s ^ 2)) ^ (-1 / 2 : ℝ))
    hk0.ne' (a := 0) (b := sin φ)
  simp only [mul_zero, smul_eq_mul, one_div] at hcomp ⊢
  rw [← hcomp]
  refine intervalIntegral.integral_congr_uIoo fun t _ ↦ ?_
  rw [show 1 - k⁻¹ ^ 2 * (k * t) ^ 2 = 1 - t ^ 2 by field_simp,
    mul_comm (1 - (k * t) ^ 2) (1 - t ^ 2), mul_pow]

private lemma intervalIntegrable_jacobiSub {φ k : ℝ} (hk : 0 < k)
    (harc_pi : |arcsin (k * sin φ)| ≤ π / 2) (hsin_eq : sin (arcsin (k * sin φ)) = k * sin φ)
    (hsin_nonneg : 0 ≤ sin φ) {g f : ℝ → ℝ}
    (hg : IntervalIntegrable (fun θ ↦ g (sin θ)) volume 0 (arcsin (k * sin φ)))
    (hf : ∀ s ∈ Ioc 0 (k * sin φ), g s * (1 - s ^ 2) ^ (-1 / 2 : ℝ) = f s) :
    IntervalIntegrable (fun t ↦ f (k * t)) volume 0 (sin φ) := by
  have h1 := (intervalIntegrable_comp_sin_iff (E := ℝ) (a := 0) (b := arcsin (k * sin φ))
    (abs_zero.trans_le pi_div_two_pos.le) harc_pi g).mp hg
  simp only [sin_zero, hsin_eq, smul_eq_mul] at h1
  have hle : 0 ≤ k * sin φ := mul_nonneg hk.le hsin_nonneg
  have h2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).2
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 h1 |>.congr_fun
      (fun s hs ↦ (mul_comm _ _).trans (hf s hs)) measurableSet_Ioc)
  simpa [mul_zero, hk.ne'] using h2.comp_mul_left (c := k)

/-- Reciprocal-modulus transformation for `legendreE` (`k > 1`, `|φ| ≤ arcsin (1 / k)`). -/
theorem legendreE_eq_reciprocal {φ k : ℝ} (hk : 1 < k) (hφ : |φ| ≤ arcsin (1 / k)) :
    legendreE φ k =
      k * legendreE (arcsin (k * sin φ)) (1 / k) +
        (1 / k - k) * legendreF (arcsin (k * sin φ)) (1 / k) := by
  wlog hφ0 : 0 ≤ φ generalizing φ
  · have h := this (by simpa [abs_neg] using hφ) (by linarith : 0 ≤ -φ)
    rw [legendreE_neg, sin_neg, mul_neg, arcsin_neg, legendreE_neg, legendreF_neg] at h
    linarith
  have hk0 : 0 < k := by linarith
  have hφ_le : φ ≤ arcsin (1 / k) := (abs_of_nonneg hφ0) ▸ hφ
  have hkinv_sq : (1 / k) ^ 2 < 1 := by
    rw [one_div, inv_pow]; exact inv_lt_one_of_one_lt₀ (by nlinarith)
  obtain ⟨hφ_pi, hksin⟩ := sin_abs_le_inv_of_nonneg_le_arcsin hk hφ0 hφ_le
  have harc_pi : |arcsin (k * sin φ)| ≤ π / 2 :=
    abs_le.2 ⟨neg_pi_div_two_le_arcsin _, arcsin_le_pi_div_two _⟩
  have hsin_eq : sin (arcsin (k * sin φ)) = k * sin φ :=
    sin_arcsin (neg_le_of_abs_le hksin) (le_of_abs_le hksin)
  have hsin_nonneg : 0 ≤ sin φ :=
    sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [abs_le.1 hφ_pi, pi_pos])
  have hintE : IntervalIntegrable
      (fun t ↦ (1 - (1 / k) ^ 2 * (k * t) ^ 2) ^ (1 / 2 : ℝ) * (1 - (k * t) ^ 2) ^ (-1 / 2 : ℝ))
      volume 0 (sin φ) :=
    intervalIntegrable_jacobiSub hk0 harc_pi hsin_eq hsin_nonneg
      (g := fun s ↦ (1 - (1 / k) ^ 2 * s ^ 2) ^ (1 / 2 : ℝ))
      ((continuous_legendreE_integrand (1 / k)).intervalIntegrable 0 _) (fun _ _ ↦ rfl)
  have hintF : IntervalIntegrable
      (fun t ↦ ((1 - (k * t) ^ 2) * (1 - (1 / k) ^ 2 * (k * t) ^ 2)) ^ (-1 / 2 : ℝ))
      volume 0 (sin φ) := by
    refine intervalIntegrable_jacobiSub hk0 harc_pi hsin_eq hsin_nonneg
      (g := fun s ↦ (1 - (1 / k) ^ 2 * s ^ 2) ^ (-1 / 2 : ℝ))
      (f := fun s ↦ ((1 - s ^ 2) * (1 - (1 / k) ^ 2 * s ^ 2)) ^ (-1 / 2 : ℝ))
      ((continuous_legendreF_integrand hkinv_sq).intervalIntegrable 0 _) fun s hs ↦ ?_
    have hsIcc : s ∈ Icc (-1 : ℝ) 1 :=
      Ioc_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (abs_le.mp hksin).2) hs
    have hs1 : 0 ≤ 1 - s ^ 2 := by nlinarith [hsIcc.1, hsIcc.2]
    have hs2 : 0 ≤ 1 - (1 / k) ^ 2 * s ^ 2 := by
      nlinarith [hsIcc.1, hsIcc.2, hkinv_sq, sq_nonneg ((1 / k) * s)]
    rw [mul_comm, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, rpow_neg hs1, rpow_neg hs2,
      rpow_neg (mul_nonneg hs1 hs2)]
    simp_rw [← sqrt_eq_rpow]; rw [sqrt_mul hs1, mul_inv]
  rw [legendreE_eq_integral_algebraic k hφ_pi, legendreE_eq_integral_algebraic (1 / k) harc_pi,
    legendreF_eq_integral_algebraic (1 / k) harc_pi, hsin_eq]
  have hcompE := intervalIntegral.integral_comp_mul_left
    (fun s : ℝ ↦ (1 - (1 / k) ^ 2 * s ^ 2) ^ (1 / 2 : ℝ) * (1 - s ^ 2) ^ (-1 / 2 : ℝ))
    hk0.ne' (a := 0) (b := sin φ)
  have hcompF := intervalIntegral.integral_comp_mul_left
    (fun s : ℝ ↦ ((1 - s ^ 2) * (1 - (1 / k) ^ 2 * s ^ 2)) ^ (-1 / 2 : ℝ))
    hk0.ne' (a := 0) (b := sin φ)
  simp only [mul_zero, smul_eq_mul] at hcompE hcompF
  have hE_rew : k * ∫ x in (0 : ℝ)..k * sin φ, (1 - (1 / k) ^ 2 * x ^ 2) ^ (1 / 2 : ℝ) *
      (1 - x ^ 2) ^ (-1 / 2 : ℝ) = k ^ 2 * ∫ x in (0 : ℝ)..sin φ,
      (1 - (1 / k) ^ 2 * (k * x) ^ 2) ^ (1 / 2 : ℝ) * (1 - (k * x) ^ 2) ^ (-1 / 2 : ℝ) := by
    rw [hcompE]; field_simp
  have hF_rew : (1 / k - k) * ∫ x in (0 : ℝ)..k * sin φ,
      ((1 - x ^ 2) * (1 - (1 / k) ^ 2 * x ^ 2)) ^ (-1 / 2 : ℝ) = (1 - k ^ 2) *
      ∫ x in (0 : ℝ)..sin φ, ((1 - (k * x) ^ 2) * (1 - (1 / k) ^ 2 * (k * x) ^ 2)) ^ (-1 / 2 : ℝ) :=
    by rw [hcompF]; field_simp
  rw [hE_rew, hF_rew, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hintE.const_mul _) (hintF.const_mul _)]
  refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
  rw [uIoo_of_le hsin_nonneg] at ht
  have ht1 : 0 < 1 - t ^ 2 := by have := lt_of_lt_of_le ht.2 (sin_le_one φ); nlinarith [ht.1]
  have hkt1 : 0 < 1 - (k * t) ^ 2 := by
    have := (mul_lt_mul_of_pos_left ht.2 hk0).trans_le (le_of_abs_le hksin)
    nlinarith [mul_nonneg hk0.le ht.1.le]
  rw [show 1 - (1 / k) ^ 2 * (k * t) ^ 2 = 1 - t ^ 2 by field_simp,
    mul_comm (1 - (k * t) ^ 2) (1 - t ^ 2), show 1 - k ^ 2 * t ^ 2 = 1 - (k * t) ^ 2 by ring,
    show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, rpow_neg ht1.le, rpow_neg hkt1.le,
    rpow_neg (mul_pos ht1 hkt1).le]
  simp_rw [← sqrt_eq_rpow]; rw [sqrt_mul ht1.le]
  have hs1 : √(1 - t ^ 2) ≠ 0 := (sqrt_pos.2 ht1).ne'
  have hs2 : √(1 - (k * t) ^ 2) ≠ 0 := (sqrt_pos.2 hkt1).ne'
  field_simp
  have hs2' : √(1 - k ^ 2 * t ^ 2) ≠ 0 := by simpa [mul_pow] using hs2
  rw [eq_div_iff hs2', ← sq, sq_sqrt ht1.le, sq_sqrt (by linarith : 0 ≤ 1 - k ^ 2 * t ^ 2)]
  ring

/-- Extended Jacobi amplitude `am(u, k)` across all real moduli `k : ℝ`. -/
noncomputable def jacobiAmExt (k u : ℝ) : ℝ :=
  if k ^ 2 < 1 then jacobiAm k u
  else if k ^ 2 = 1 then arcsin (tanh u) else arcsin (k⁻¹ * jacobiSn k⁻¹ (k * u))

/-- Unfolding identity for `jacobiAmExt`. -/
theorem jacobiAmExt_def (k u : ℝ) :
    jacobiAmExt k u = if k ^ 2 < 1 then jacobiAm k u
      else if k ^ 2 = 1 then arcsin (tanh u) else arcsin (k⁻¹ * jacobiSn k⁻¹ (k * u)) := rfl

/-- Branch reduction of `jacobiAmExt` for `k ^ 2 < 1`. -/
theorem jacobiAmExt_of_sq_lt_one {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiAmExt k u = jacobiAm k u := by simp only [jacobiAmExt_def, hk, ↓reduceIte]

/-- Branch reduction of `jacobiAmExt` for `k ^ 2 = 1`. -/
theorem jacobiAmExt_of_sq_eq_one {k : ℝ} (hk : k ^ 2 = 1) (u : ℝ) :
    jacobiAmExt k u = arcsin (tanh u) := by
  simp only [jacobiAmExt_def, hk, lt_self_iff_false, ↓reduceIte]

/-- Branch reduction of `jacobiAmExt` for `1 < k ^ 2`. -/
theorem jacobiAmExt_of_one_lt_sq {k : ℝ} (hk : 1 < k ^ 2) (u : ℝ) :
    jacobiAmExt k u = arcsin (k⁻¹ * jacobiSn k⁻¹ (k * u)) := by
  simp only [jacobiAmExt_def, not_lt_of_gt hk, hk.ne', ↓reduceIte]

/-- Reciprocal-modulus identity for `jacobiSnExt`. -/
theorem jacobiSnExt_reciprocal {k : ℝ} (hk : 1 < k ^ 2) (x : ℝ) :
    jacobiSnExt k x = k⁻¹ * jacobiSnExt k⁻¹ (x / k⁻¹) := by
  have hkinv : (k⁻¹) ^ 2 < 1 := by rw [inv_pow]; exact inv_lt_one_of_one_lt₀ hk
  rw [jacobiSnExt_of_one_lt_sq hk, jacobiSnExt_of_sq_lt_one hkinv, div_inv_eq_mul, mul_comm x k]

/-- Reciprocal-modulus identity for `jacobiCnExt`. -/
theorem jacobiCnExt_reciprocal {k : ℝ} (hk : 1 < k ^ 2) (x : ℝ) :
    jacobiCnExt k x = jacobiDnExt k⁻¹ (x / k⁻¹) := by
  have hkinv : (k⁻¹) ^ 2 < 1 := by rw [inv_pow]; exact inv_lt_one_of_one_lt₀ hk
  rw [jacobiCnExt_of_one_lt_sq hk, jacobiDnExt_of_sq_lt_one hkinv, div_inv_eq_mul, mul_comm x k]

/-- Reciprocal-modulus identity for `jacobiDnExt`. -/
theorem jacobiDnExt_reciprocal {k : ℝ} (hk : 1 < k ^ 2) (x : ℝ) :
    jacobiDnExt k x = jacobiCnExt k⁻¹ (x / k⁻¹) := by
  have hkinv : (k⁻¹) ^ 2 < 1 := by rw [inv_pow]; exact inv_lt_one_of_one_lt₀ hk
  rw [jacobiDnExt_of_one_lt_sq hk, jacobiCnExt_of_sq_lt_one hkinv, div_inv_eq_mul, mul_comm x k]

/-- Reciprocal-modulus inversion of `legendreF` (`k > 1`, `|x| ≤ k⁻¹ K(k⁻¹)`). -/
theorem legendreF_jacobiAmExt {k : ℝ} (hk : 1 < k) {x : ℝ} (hx : |x| ≤ k⁻¹ * legendreK k⁻¹) :
    legendreF (jacobiAmExt k x) k = x := by
  have hk0 : 0 < k := by linarith
  have hk2 : 1 < k ^ 2 := by nlinarith
  have hkinv : (k⁻¹) ^ 2 < 1 := by rw [inv_pow]; exact inv_lt_one_of_one_lt₀ hk2
  rw [jacobiAmExt_of_one_lt_sq hk2]
  wlog hx0 : 0 ≤ x generalizing x
  · have h := this (by simpa [abs_neg] using hx) (by linarith : 0 ≤ -x)
    rw [mul_neg, jacobiSn_neg, mul_neg, arcsin_neg, legendreF_neg] at h; linarith
  have hkx_le : k * x ≤ legendreK k⁻¹ := by
    rw [abs_of_nonneg hx0] at hx
    calc k * x ≤ k * (k⁻¹ * legendreK k⁻¹) := mul_le_mul_of_nonneg_left hx hk0.le
      _ = legendreK k⁻¹ := by field_simp
  have ham0 : 0 ≤ jacobiAm k⁻¹ (k * x) := by
    rw [← jacobiAm_zero (k := k⁻¹)]
    exact (strictMono_jacobiAm k⁻¹).monotone (mul_nonneg hk0.le hx0)
  have ham_le : jacobiAm k⁻¹ (k * x) ≤ π / 2 := by
    simpa only [jacobiAm_legendreK hkinv] using (strictMono_jacobiAm k⁻¹).monotone hkx_le
  have hsn_nonneg : 0 ≤ jacobiSn k⁻¹ (k * x) := by
    rw [jacobiSn_def]; exact sin_nonneg_of_nonneg_of_le_pi ham0 (by linarith [pi_pos])
  have hsn_le : jacobiSn k⁻¹ (k * x) ≤ 1 := by rw [jacobiSn_def]; exact sin_le_one _
  have hksin : |k⁻¹ * jacobiSn k⁻¹ (k * x)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 hk0.le) hsn_nonneg)]
    exact (mul_le_of_le_one_right (inv_nonneg.2 hk0.le) hsn_le).trans ((inv_le_one₀ hk0).2 hk.le)
  have harg0 : 0 ≤ arcsin (k⁻¹ * jacobiSn k⁻¹ (k * x)) :=
    arcsin_nonneg.2 (mul_nonneg (inv_nonneg.2 hk0.le) hsn_nonneg)
  have harg_le : arcsin (k⁻¹ * jacobiSn k⁻¹ (k * x)) ≤ arcsin (1 / k) :=
    arcsin_le_arcsin (by rw [one_div]; exact mul_le_of_le_one_right (inv_nonneg.2 hk0.le) hsn_le)
  have harg_abs : |arcsin (k⁻¹ * jacobiSn k⁻¹ (k * x))| ≤ arcsin (1 / k) :=
    (abs_of_nonneg harg0).symm ▸ harg_le
  rw [legendreF_eq_inv_mul_legendreF hk harg_abs,
    sin_arcsin (neg_le_of_abs_le hksin) (le_of_abs_le hksin), ← mul_assoc,
    mul_inv_cancel₀ hk0.ne', one_mul, jacobiSn_def, arcsin_sin (by linarith [pi_pos]) ham_le,
    one_div, legendreF_jacobiAm hkinv]
  field_simp

/-- Left-inverse identity `am_ext(F_J(φ, k), k) = φ` for `k > 1` and `|φ| ≤ arcsin (1 / k)`. -/
theorem jacobiAmExt_legendreF {k : ℝ} (hk : 1 < k) {φ : ℝ} (hφ : |φ| ≤ arcsin (1 / k)) :
    jacobiAmExt k (legendreF φ k) = φ := by
  have hk0 : 0 < k := by linarith
  have hk2 : 1 < k ^ 2 := by nlinarith
  have hkinv : (k⁻¹) ^ 2 < 1 := by rw [inv_pow]; exact inv_lt_one_of_one_lt₀ hk2
  rw [jacobiAmExt_of_one_lt_sq hk2]
  wlog hφ0 : 0 ≤ φ generalizing φ
  · have h := this (by simpa [abs_neg] using hφ) (by linarith [lt_of_not_ge hφ0] : 0 ≤ -φ)
    rw [legendreF_neg, mul_neg, jacobiSn_neg, mul_neg, arcsin_neg] at h; linarith
  have hφ_le : φ ≤ arcsin (1 / k) := (abs_of_nonneg hφ0) ▸ hφ
  obtain ⟨hφ_pi, hksin⟩ := sin_abs_le_inv_of_nonneg_le_arcsin hk hφ0 hφ_le
  rw [legendreF_eq_inv_mul_legendreF hk hφ,
    show k * ((1 / k) * legendreF (arcsin (k * sin φ)) (1 / k)) =
      legendreF (arcsin (k * sin φ)) k⁻¹ by field_simp,
    jacobiSn_def, jacobiAm_legendreF hkinv,
    sin_arcsin (neg_le_of_abs_le hksin) (le_of_abs_le hksin),
    ← mul_assoc, inv_mul_cancel₀ hk0.ne', one_mul,
    arcsin_sin (neg_le_of_abs_le hφ_pi) (le_of_abs_le hφ_pi)]

private lemma witness_modulus_eq : ellipticModulus 1 3 4 0 1 = 2 := by
  have hF : forceResultant 3 4 = 5 := by
    rw [forceResultant_def, show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hN : leftNormalForce 3 4 0 = -3 := by simp [leftNormalForce_def]
  rw [ellipticModulus_def, hF, hN,
    show 4 * (5 : ℝ) / (2 * (5 + -3) + 1 * 1 ^ 2) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]

private lemma witness_phi_le : |π / 12| ≤ arcsin (1 / (2 : ℝ)) := by
  have harc : arcsin (1 / (2 : ℝ)) = π / 6 := by
    rw [← sin_pi_div_six, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
  rw [harc, abs_of_pos (by positivity)]
  linarith [pi_pos]

private lemma witness_psi_deriv (α : ℝ) :
    let ψ : ℝ → ℝ := fun t ↦ 2 * arctan (sinh (√5 * t)) - α
    let ψ' : ℝ → ℝ := fun t ↦ 2 * √5 / cosh (√5 * t)
    ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := by
  intro ψ ψ' t
  have hlin : HasDerivAt (fun s : ℝ ↦ √5 * s) √5 t := by
    simpa using (hasDerivAt_id t).const_mul √5
  have hsh : HasDerivAt (fun s : ℝ ↦ sinh (√5 * s)) (cosh (√5 * t) * √5) t :=
    (hasDerivAt_sinh (√5 * t)).comp t hlin
  have hat : HasDerivAt ψ
      (2 * (1 / (1 + sinh (√5 * t) ^ 2) * (cosh (√5 * t) * √5))) t := by
    dsimp only [ψ]; exact (hsh.arctan.const_mul 2).sub_const α
  refine hat.congr_deriv ?_
  have hcsh : 0 < cosh (√5 * t) := cosh_pos _
  rw [show (1 : ℝ) + sinh (√5 * t) ^ 2 = cosh (√5 * t) ^ 2 by linarith [cosh_sq' (√5 * t)]]
  dsimp only [ψ']; field_simp [hcsh.ne']

private lemma witness_psi_second_deriv :
    let α : ℝ := forceAngle 3 4
    let ψ : ℝ → ℝ := fun t ↦ 2 * arctan (sinh (√5 * t)) - α
    let ψ' : ℝ → ℝ := fun t ↦ 2 * √5 / cosh (√5 * t)
    ∀ t : ℝ, HasDerivAt ψ' (-(3 * sin (ψ t) + 4 * cos (ψ t)) / 1) t := by
  intro α ψ ψ' t
  have hlin : HasDerivAt (fun s : ℝ ↦ √5 * s) √5 t := by
    simpa using (hasDerivAt_id t).const_mul √5
  have hcsh_d : HasDerivAt (fun s : ℝ ↦ cosh (√5 * s)) (sinh (√5 * t) * √5) t :=
    (hasDerivAt_cosh (√5 * t)).comp t hlin
  have hcsh_pos : 0 < cosh (√5 * t) := cosh_pos _
  have hinv : HasDerivAt (fun s : ℝ ↦ (cosh (√5 * s))⁻¹)
      (-(sinh (√5 * t) * √5) / cosh (√5 * t) ^ 2) t := hcsh_d.inv hcsh_pos.ne'
  have hq : HasDerivAt ψ' (-2 * √5 * (sinh (√5 * t) * √5) / cosh (√5 * t) ^ 2) t := by
    simpa [ψ', div_eq_mul_inv] using (hinv.const_mul (2 * √5)).congr_deriv (by ring)
  refine hq.congr_deriv ?_
  have hF : forceResultant 3 4 = 5 := by
    rw [forceResultant_def, show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hcos_α : 5 * cos α = 3 := by
    have h := forceResultant_mul_cos_forceAngle 3 4; rwa [hF] at h
  have hsin_α : 5 * sin α = 4 := by
    have h := forceResultant_mul_sin_forceAngle 3 4; rwa [hF] at h
  have htrig : 3 * sin (ψ t) + 4 * cos (ψ t) = 5 * sin (2 * arctan (sinh (√5 * t))) := by
    rw [← hcos_α, ← hsin_α]
    have hsum : 2 * arctan (sinh (√5 * t)) = ψ t + α := by dsimp only [ψ]; ring
    rw [hsum, sin_add]; ring
  have hsin2 : sin (2 * arctan (sinh (√5 * t))) = 2 * sinh (√5 * t) / cosh (√5 * t) ^ 2 := by
    rw [sin_two_mul, sin_arctan, cos_arctan]
    have hsq : √(1 + sinh (√5 * t) ^ 2) = cosh (√5 * t) := by
      rw [show (1 : ℝ) + sinh (√5 * t) ^ 2 = cosh (√5 * t) ^ 2 by linarith [cosh_sq' (√5 * t)],
        sqrt_sq hcsh_pos.le]
    rw [hsq]; ring
  rw [htrig, hsin2]
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  field_simp [hcsh_pos.ne']
  rw [h5]; ring

/-- Unconditional non-degenerate joint-hypothesis witness for the beam first integrals,
elliptic-modulus criteria, separation-of-variables ODE solution, reciprocal-modulus
transformations, and extended Jacobi amplitude inversions. -/
theorem ellipticTransformations_nondegenerate_witness :
    ∃ (EI EA X_ab Z_ab φ_a κ_a φ u : ℝ),
      0 < EI ∧ 0 < EA ∧ X_ab ≠ 0 ∧ Z_ab ≠ 0 ∧ κ_a ≠ 0 ∧
      0 < 2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2 ∧
      (1 : ℝ) < ellipticModulus EI X_ab Z_ab φ_a κ_a ∧
      let k := ellipticModulus EI X_ab Z_ab φ_a κ_a
      let M_ab := -EI * κ_a
      M_ab ^ 2 / EI < 2 * forceResultant X_ab Z_ab * (1 + cos (φ_a + forceAngle X_ab Z_ab)) ∧
      0 < φ ∧ |φ| ≤ arcsin (1 / k) ∧ 0 < u ∧ |u| ≤ (1 / k) * legendreK (1 / k) ∧
      legendreF φ k = (1 / k) * legendreF (arcsin (k * sin φ)) (1 / k) ∧
      legendreE φ k = k * legendreE (arcsin (k * sin φ)) (1 / k) +
        (1 / k - k) * legendreF (arcsin (k * sin φ)) (1 / k) ∧
      jacobiAmExt k (legendreF φ k) = φ ∧
      legendreF (jacobiAmExt k u) k = u ∧
      (∃ (x : ℝ) (ψ ψ' : ℝ → ℝ),
        x ≠ 0 ∧ ψ x ≠ ψ 0 ∧
        (∀ t ∈ uIcc 0 x, HasDerivAt ψ (ψ' t) t) ∧
        (∀ t ∈ uIcc 0 x, HasDerivAt ψ' (-(X_ab * sin (ψ t) + Z_ab * cos (ψ t)) / EI) t) ∧
        (∀ t ∈ uIcc 0 x, 0 < Real.sign (ψ' 0) * ψ' t) ∧
        (2 * Real.sign (ψ' 0) /
          √((ψ' 0 ^ 2 + 2 * leftNormalForce X_ab Z_ab (ψ 0) / EI) +
            2 * forceResultant X_ab Z_ab / EI)) *
          ∫ t in (ψ 0 + forceAngle X_ab Z_ab) / 2..(ψ x + forceAngle X_ab Z_ab) / 2,
            (1 - ellipticModulus EI X_ab Z_ab (ψ 0) (ψ' 0) ^ 2 * sin t ^ 2) ^ (-1 / 2 : ℝ) =
          x) ∧
      (∃ (y : ℝ) (θ θ' : ℝ → ℝ),
        y ≠ 0 ∧ θ y ≠ θ 0 ∧
        (∀ t ∈ uIcc 0 y, HasDerivAt θ (θ' t) t) ∧
        (∀ t ∈ uIcc 0 y, HasDerivAt θ'
          (-(1 / EI) * (1 + (-0 * cos (θ t) + 0 * sin (θ t)) / EA) *
            (0 * sin (θ t) + 0 * cos (θ t))) t) ∧
        θ' y ^ 2 + 2 * extensiblePotential EI EA 0 0 (θ y) =
          θ' 0 ^ 2 + 2 * extensiblePotential EI EA 0 0 (θ 0)) := by
  let α : ℝ := forceAngle 3 4
  let u₀ : ℝ := (1 / 2 : ℝ) * legendreK (1 / 2)
  have hF : forceResultant 3 4 = 5 := by
    rw [forceResultant_def, show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hN0 : leftNormalForce 3 4 0 = -3 := by simp [leftNormalForce_def]
  have hden0 : 0 < 2 * (forceResultant 3 4 + leftNormalForce 3 4 0) + 1 * (1 : ℝ) ^ 2 := by
    rw [hF, hN0]; norm_num
  have hk : ellipticModulus 1 3 4 0 1 = 2 := witness_modulus_eq
  have hφ : |π / 12| ≤ arcsin (1 / (2 : ℝ)) := witness_phi_le
  have hu_pos : 0 < u₀ := mul_pos (by norm_num) (legendreK_pos (by norm_num))
  have hu_le : |u₀| ≤ (1 / (2 : ℝ)) * legendreK (1 / 2) := by
    dsimp only [u₀]; rw [abs_of_pos hu_pos]
  refine ⟨1, 1, 3, 4, 0, 1, π / 12, u₀,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hden0,
    by rw [hk]; norm_num,
    (one_lt_ellipticModulus_iff_cos (by norm_num) 3 4 0 1 hden0).1 (by rw [hk]; norm_num),
    by positivity, by rw [hk]; exact hφ, hu_pos, by rw [hk]; exact hu_le,
    by rw [hk]; exact legendreF_eq_inv_mul_legendreF (by norm_num) hφ,
    by rw [hk]; exact legendreE_eq_reciprocal (by norm_num) hφ,
    by rw [hk]; exact jacobiAmExt_legendreF (by norm_num) hφ,
    by rw [hk]; exact legendreF_jacobiAmExt (by norm_num) (by simpa [one_div] using hu_le),
    ?_, ?_⟩
  · let ψ : ℝ → ℝ := fun t ↦ 2 * arctan (sinh (√5 * t)) - α
    let ψ' : ℝ → ℝ := fun t ↦ 2 * √5 / cosh (√5 * t)
    have hψ0 : ψ 0 = -α := by simp [ψ]
    have hψ'0 : ψ' 0 = 2 * √5 := by simp [ψ']
    have hψ_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t :=
      fun t _ ↦ witness_psi_deriv α t
    have hψ'_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt ψ' (-(3 * sin (ψ t) + 4 * cos (ψ t)) / 1) t :=
      fun t _ ↦ witness_psi_second_deriv t
    have hsign : ∀ t ∈ uIcc (0 : ℝ) 1, 0 < Real.sign (ψ' 0) * ψ' t := by
      intro t _
      have hs : Real.sign (ψ' 0) = 1 := Real.sign_of_pos (by rw [hψ'0]; positivity)
      rw [hs, one_mul]; dsimp only [ψ']; exact div_pos (by positivity) (cosh_pos _)
    have hden_psi :
        0 < 2 * (forceResultant 3 4 + leftNormalForce 3 4 (-α)) + 1 * (2 * √5) ^ 2 := by
      have hN : leftNormalForce 3 4 (-α) = -5 := by
        rw [leftNormalForce_eq_neg_forceResultant_mul_cos, hF]; simp [α]
      rw [hF, hN]; norm_num
    refine ⟨1, ψ, ψ', by norm_num, ?_, hψ_deriv, hψ'_deriv, hsign, ?_⟩
    · intro heq
      have hpos : 0 < 2 * arctan (sinh (√5 * 1)) := by positivity
      have hsub : ψ 1 - ψ 0 = 2 * arctan (sinh (√5 * 1)) := by dsimp only [ψ]; simp
      linarith
    · rw [hψ0, hψ'0]
      exact inextensibleSeparation_eq_coord (by norm_num) 3 4 (-α) (2 * √5) 1 (by positivity)
        hden_psi hψ_deriv hψ'_deriv hψ0 hψ'0 (by simpa [hψ'0] using hsign)
  · refine ⟨1, id, fun _ ↦ 1, by norm_num, by norm_num,
      fun t _ ↦ hasDerivAt_id t, fun t _ ↦ (hasDerivAt_const t (1 : ℝ)).congr_deriv (by ring), ?_⟩
    exact firstIntegral_extensible 1 1 0 0 0 1 1
      (fun t _ ↦ hasDerivAt_id t) (fun t _ ↦ (hasDerivAt_const t (1 : ℝ)).congr_deriv (by ring))
      rfl rfl

end Papers.arxiv_2104_09262
