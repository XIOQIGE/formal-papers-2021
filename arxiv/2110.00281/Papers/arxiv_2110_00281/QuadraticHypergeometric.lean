module

/- Source paper attribution (adapted work):
   Adapted from: Wayne M. Lawton, "An Explanation of Mellin's 1921 Paper",
   arXiv:2110.00281 (v1), https://arxiv.org/abs/2110.00281. Copyright (c) 2021 Wayne M. Lawton,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: formalized in Lean 4; no endorsement by the original author is
   implied.
-/

public import Papers.arxiv_2110_00281.HypergeometricSystem

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Quadratic Hypergeometric Specializations, Source Discrepancies, and Joint Non-Vacuity

Lean 4 formalization of Question 2 (`arXiv:2110.00281v1`, lines 457–463), compiling counterexamples
for the statement discrepancies in Equation (7) (line 428) and Question 2 (lines 461–462), and a
joint multivariate non-vacuity witness for the entire pipeline on the bivariate quartic equation
`Z^4 + x₁ Z^3 + x₂ Z - 1 = 0`.

## Main declarations

* `mellinPrincipalSolution_quad_eq`, `mellinPrincipalSolution_quad_mellinBarnes`,
  `mellinPrincipalSolution_quad_contour_eq`,
  `mellinPrincipalSolution_quad_hypergeometric_pde`: explicit quadratic principal
  solution `-x₁ / 2 + √(1 + (x₁ / 2)^2)` (`n = 2, p = 1, n₁ = 1`), its Mellin–Barnes contour
  representation along `Re z = 1 / 2`, and verification that it satisfies the hypergeometric
  differential equation at `α = 1 ≤ 2 = n n₁` (Question 2).
* `exists_ne_hypergeometric_pde_const_multiplier`: counterexample showing that
  replacing the coordinate power `x_s^n` by `1` (`s = 1`) on the right-hand side of Equation (7)
  fails on `(0, ∞)`.
* `question2PrintedIntegrand`, `integrable_question2_printed_integrand`,
  `exists_ne_question2_printed_mellinBarnes`: Bochner integrability and refutation
  of the printed integral in Question 2 (`Γ((1 + z)/2) x₁^z` along `Re z = 1 / 2`).
* `quartic_bivariate_joint_nonvacuity`: joint multivariate non-vacuity witness on
  `p = 2, n = 4, nSeq = ![3, 1], α = 13`.

## Source correspondence

* Section 3, Equation (7) (``), line 428
* Section 3, Question 2, lines 457–463

## Formalization Notes

* Equation (7) (``, line 428 of `arXiv:2110.00281v1`) prints `s_s^n y` instead of
  `x_s^n y` on the right-hand side; refuted for constant `1` in
  `exists_ne_hypergeometric_pde_const_multiplier`.
* Question 2 (lines 457–463 of `arXiv:2110.00281v1`) writes `n = 1, p = 1` for the quadratic
  equation `Z^2 + x₁ Z - 1 = 0` (`n = 2, p = 1, n₁ = 1`), and prints the Mellin–Barnes integrand
  along `Re z = 1 / 2` with `Γ((1 + z) / 2) x₁^z` instead of `Γ((1 - z) / 2) x₁^(-z)` (compare
  Equation (5), or `Γ(-z) Γ((1 + z) / 2) / Γ((3 - z) / 2) x₁^z` along `Re z = -1 / 2`). Because
  the printed integral has norm `O(√x₁)` as `x₁ → 0⁺` whereas `Z(x₁) → 1`, the printed formula
  disagrees with `Z(x₁)` (`exists_ne_question2_printed_mellinBarnes`).
-/

@[expose] public section

namespace Papers.arxiv_2110_00281

open Filter MeasureTheory PaperLib.MeasureTheory Set
open scoped BigOperators Real Topology ContDiff

/-! ### 1. Quadratic Principal Solution and Hypergeometric PDE at `α = 1` (Question 2) -/

section QuadraticHypergeometric

/-- Explicit formula for the quadratic principal solution (`n = 2, p = 1, nSeq = ![1]`):
for every `0 ≤ x₁`, `mellinPrincipalSolution 2 ![1] ![x₁] = -x₁ / 2 + √(1 + (x₁ / 2) ^ 2)`. -/
theorem mellinPrincipalSolution_quad_eq {x₁ : ℝ} (hx₁ : 0 ≤ x₁) :
    mellinPrincipalSolution 2 ![1] ![x₁] = -x₁ / 2 + Real.sqrt (1 + (x₁ / 2) ^ 2) := by
  have hPos : ∀ i : Fin 1, 0 < ![1] i := fun _ ↦ by norm_num
  have hLt : ∀ i : Fin 1, ![1] i < 2 := fun _ ↦ by norm_num
  have hx_mem : (![x₁] : Fin 1 → ℝ) ∈ Set.Ici 0 := fun i ↦ by fin_cases i; exact hx₁
  have hsol := (isMellinPrincipalSolution_mellinPrincipalSolution le_rfl hPos hLt).2.1
    ![x₁] hx_mem
  set z := mellinPrincipalSolution 2 ![1] ![x₁]
  have hz_pos : 0 < z := mellinPrincipalSolution_pos 2 ![1] ![x₁]
  let r : ℝ := -x₁ / 2 + Real.sqrt (1 + (x₁ / 2) ^ 2)
  have hsq_pos : 0 < 1 + (x₁ / 2) ^ 2 := by positivity
  have hr_pos : 0 < r := by
    have hlt : Real.sqrt ((x₁ / 2) ^ 2) < Real.sqrt (1 + (x₁ / 2) ^ 2) :=
      Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_left _ one_pos)
    rw [Real.sqrt_sq (by linarith : 0 ≤ x₁ / 2)] at hlt
    dsimp only [r]; linarith
  have hr_poly : realMellinReducedPoly 2 ![1] ![x₁] r = 0 := by
    rw [realMellinReducedPoly_apply, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_zero,
      pow_one]
    dsimp only [r]
    have hsq : Real.sqrt (1 + (x₁ / 2) ^ 2) ^ 2 = 1 + (x₁ / 2) ^ 2 := Real.sq_sqrt hsq_pos.le
    calc (-x₁ / 2 + Real.sqrt (1 + (x₁ / 2) ^ 2)) ^ 2 +
          x₁ * (-x₁ / 2 + Real.sqrt (1 + (x₁ / 2) ^ 2)) - 1
        = (x₁ / 2) ^ 2 - x₁ * Real.sqrt (1 + (x₁ / 2) ^ 2) +
            Real.sqrt (1 + (x₁ / 2) ^ 2) ^ 2 - x₁ ^ 2 / 2 +
            x₁ * Real.sqrt (1 + (x₁ / 2) ^ 2) - 1 := by ring
      _ = 0 := by rw [hsq]; ring
  exact (strictMonoOn_realMellinReducedPoly (by norm_num : 1 ≤ 2) ![1] hx_mem).injOn
    hz_pos.le hr_pos.le (hsol.trans hr_poly.symm)

/-- Mellin–Barnes representation of the quadratic principal solution for `0 < x₁` via
`mvMellinInv ![1 / 2] (mellinGammaKernel 1 2 ![1]) ![x₁]`. -/
theorem mellinPrincipalSolution_quad_mellinBarnes {x₁ : ℝ} (hx₁ : 0 < x₁) :
    ((-x₁ / 2 + Real.sqrt (1 + (x₁ / 2) ^ 2) : ℝ) : ℂ) =
      mvMellinInv ![(1 / 2 : ℝ)] (mellinGammaKernel 1 2 ![1]) ![x₁] := by
  have hPos : ∀ i : Fin 1, 0 < ![1] i := fun _ ↦ by norm_num
  have hLt : ∀ i : Fin 1, ![1] i < 2 := fun _ ↦ by norm_num
  have ha : ∀ s : Fin 1, 0 < (![(1 / 2 : ℝ)] : Fin 1 → ℝ) s := fun s ↦ by fin_cases s; norm_num
  have hαa : 0 < (1 : ℝ) - ∑ s : Fin 1, ((![1] : Fin 1 → ℕ) s : ℝ) * (![(1 / 2 : ℝ)] s) := by
    rw [Fin.sum_univ_one]; norm_num
  have hx_pos : (![x₁] : Fin 1 → ℝ) ∈ posOrthant 1 :=
    mem_posOrthant_iff.mpr fun i ↦ by fin_cases i; exact hx₁
  rw [mvMellinInv_mellinGammaKernel_eq le_rfl hPos hLt ha hαa hx_pos,
    Real.rpow_one, mellinPrincipalSolution_quad_eq hx₁.le]

/-- Explicit vertical-line contour integral representation of `-x₁ / 2 + √(1 + (x₁ / 2) ^ 2)`
for `0 < x₁` along `z = 1 / 2 + t * I`:
`(4 * π * I)⁻¹ * ∫ t, (Γ(z) * Γ((1 - z) / 2) / Γ((3 + z) / 2)) * x₁ ^ (-z) * I`. -/
theorem mellinPrincipalSolution_quad_contour_eq {x₁ : ℝ} (hx₁ : 0 < x₁) :
    ((-x₁ / 2 + Real.sqrt (1 + (x₁ / 2) ^ 2) : ℝ) : ℂ) =
      (4 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ t : ℝ,
          ((Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
              Complex.Gamma ((1 - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) / 2)) /
            Complex.Gamma ((3 + ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) / 2)) *
          (x₁ : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) * Complex.I := by
  rw [mellinPrincipalSolution_quad_mellinBarnes hx₁, mvMellinInv_eq_contour_prefactor]
  simp only [pow_one]
  let e : ℝ ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have hmp : MeasurePreserving e volume volume := (volume_preserving_funUnique (Fin 1) ℝ).symm
  rw [← hmp.integral_comp e.measurableEmbedding]
  have hint_eq : (∫ t : ℝ,
        mellinGammaKernel 1 2 ![1] (fun s ↦ (![(1 / 2 : ℝ)] s : ℂ) + (e t s : ℂ) * Complex.I) *
          (∏ s : Fin 1, (![x₁] s : ℂ) ^ (-((![(1 / 2 : ℝ)] s : ℂ) + (e t s : ℂ) * Complex.I))) *
          Complex.I) =
      (1 / 2 : ℂ) * ∫ t : ℝ,
        ((Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
            Complex.Gamma ((1 - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) / 2)) /
          Complex.Gamma ((3 + ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) / 2)) *
        (x₁ : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) * Complex.I := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have he0 : e t 0 = t := rfl
    simp only [mellinGammaKernel_apply, mellinAuxU_apply, Fin.sum_univ_one, Fin.prod_univ_one,
      Matrix.cons_val_zero, he0, Nat.cast_one, Nat.cast_ofNat, Complex.ofReal_one]
    set z : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    have hz_eq : z = (1 / 2 : ℂ) + (t : ℂ) * Complex.I := by dsimp only [z]; push_cast; rfl
    have h1 : (1 : ℂ) / 2 - 1 / 2 * z = (1 - z) / 2 := by ring
    have h2 : (1 - z) / 2 + z + 1 = (3 + z) / 2 := by ring
    rw [h1, h2, hz_eq, mul_comm (Complex.Gamma ((1 - _) / 2))]
    ring
  rw [hint_eq, ← mul_assoc]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp [hpi, Complex.I_ne_zero]
  ring

private lemma negPartialEulerOp_ofReal_comp_fin_one {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) (t : ℝ) :
    negPartialEulerOp 0 (fun x' : Fin 1 → ℝ ↦ (g (x' 0) : ℂ)) ![t] =
      ((-t * deriv g t : ℝ) : ℂ) := by
  rw [negPartialEulerOp_apply, partialEulerOp_apply, piPartialDeriv_apply]
  have hslice : (fun s : ℝ ↦ ((g (Function.update (![t] : Fin 1 → ℝ) 0 s 0) : ℝ) : ℂ)) =
      fun s : ℝ ↦ ((g s : ℝ) : ℂ) := by ext s; simp
  have hd : HasDerivAt (fun s : ℝ ↦ ((g s : ℝ) : ℂ)) ((deriv g t : ℝ) : ℂ) t := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        (hg.differentiable (by simp) t).hasDerivAt
  rw [hslice, show (![t] : Fin 1 → ℝ) 0 = t from rfl, hd.deriv, Complex.real_smul]
  push_cast; ring

/-- At `n = 2, p = 1, nSeq = ![1], α = 1` (where `α = 1 ≤ 2 = n₁ * n`), `mellinPrincipalSolution`
still satisfies the hypergeometric differential equation on `posOrthant 1`, showing that the
sufficient condition `n₁ * n < α` is not necessary. -/
theorem mellinPrincipalSolution_quad_hypergeometric_pde {x : Fin 1 → ℝ} (hx : x ∈ posOrthant 1) :
    evalNegPartialEuler (mellinHypergeomNum 2 0)
        (fun x' : Fin 1 → ℝ ↦ ((mellinPrincipalSolution 2 ![1] x' : ℝ) : ℂ)) x =
      evalNegPartialEuler (mellinHypergeomDen 1 2 ![1] 0)
        (fun x' : Fin 1 → ℝ ↦ (x' 0 : ℂ) ^ 2 *
          ((mellinPrincipalSolution 2 ![1] x' : ℝ) : ℂ)) x := by
  let r : ℝ → ℝ := fun s ↦ Real.sqrt (1 + (s / 2) ^ 2)
  let z0 : ℝ → ℝ := fun s ↦ -s / 2 + r s
  let z2 : ℝ → ℝ := fun s ↦ s ^ 2 * z0 s
  have hr_pos : ∀ s : ℝ, 0 < r s := fun s ↦ Real.sqrt_pos.mpr (by positivity)
  have hr_sq : ∀ s : ℝ, r s ^ 2 = 1 + (s / 2) ^ 2 := fun s ↦ Real.sq_sqrt (by positivity)
  have hr_cd : ContDiff ℝ ⊤ r :=
    (by fun_prop : ContDiff ℝ ⊤ fun s : ℝ ↦ 1 + (s / 2) ^ 2).sqrt fun _ ↦ by positivity
  have hz0_cd : ContDiff ℝ ⊤ z0 := (contDiff_id.neg.div_const 2).add hr_cd
  have hz2_cd : ContDiff ℝ ⊤ z2 := (contDiff_id.pow 2).mul hz0_cd
  have hr_hd : ∀ s : ℝ, HasDerivAt r (s / (4 * r s)) s := fun s ↦ by
    have hinner : HasDerivAt (fun u : ℝ ↦ 1 + (u / 2) ^ 2) (s / 2) s :=
      (((hasDerivAt_id s).div_const 2).pow 2).const_add 1 |>.congr_deriv (by
        simp only [id_eq]; ring)
    exact (hinner.sqrt (by positivity)).congr_deriv (by change (s / 2) / (2 * r s) = _; ring)
  let d1 : ℝ → ℝ := fun s ↦ s / 2 - s ^ 2 / (4 * r s)
  let d2 : ℝ → ℝ := fun s ↦ -s / 2 + (8 * s ^ 2 * r s ^ 2 - s ^ 4) / (16 * r s ^ 3)
  have hd1_eq : ∀ s : ℝ, -s * deriv z0 s = d1 s := fun s ↦ by
    have hd : HasDerivAt z0 (-1 / 2 + s / (4 * r s)) s :=
      (((hasDerivAt_id s).neg.div_const 2).congr_deriv (by ring)).add (hr_hd s)
    rw [hd.deriv]; dsimp only [d1]; field_simp [(hr_pos s).ne']; ring
  have hd1_cd : ContDiff ℝ ⊤ d1 := by
    rw [show d1 = fun s : ℝ ↦ -s * deriv z0 s from funext fun s ↦ (hd1_eq s).symm]
    exact contDiff_id.neg.mul (hz0_cd.of_le le_top |>.deriv')
  have hd2_eq : ∀ s : ℝ, -s * deriv d1 s = d2 s := fun s ↦ by
    have hnum : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    have hden : HasDerivAt (fun u : ℝ ↦ 4 * r u) (s / r s) s :=
      ((hr_hd s).const_mul 4).congr_deriv (by field_simp [(hr_pos s).ne'])
    have hquot := hnum.div hden (mul_ne_zero (by norm_num) (hr_pos s).ne')
    have hd : HasDerivAt d1 (1 / 2 - (2 * s * (4 * r s) - s ^ 2 * (s / r s)) / (4 * r s) ^ 2) s :=
      (((hasDerivAt_id s).div_const 2).congr_deriv (by ring)).sub hquot
    rw [hd.deriv]; dsimp only [d2]; field_simp [(hr_pos s).ne']; ring
  let e1 : ℝ → ℝ := fun s ↦ 3 * s ^ 3 / 2 - (8 * s ^ 2 + 3 * s ^ 4) / (4 * r s)
  let e2 : ℝ → ℝ := fun s ↦
    -9 * s ^ 3 / 2 +
      (4 * s * (16 * s + 12 * s ^ 3) * r s ^ 2 - s ^ 2 * (8 * s ^ 2 + 3 * s ^ 4)) /
        (16 * r s ^ 3)
  have he1_eq : ∀ s : ℝ, -s * deriv z2 s = e1 s := fun s ↦ by
    have hz0_hd : HasDerivAt z0 (-1 / 2 + s / (4 * r s)) s :=
      (((hasDerivAt_id s).neg.div_const 2).congr_deriv (by ring)).add (hr_hd s)
    have hd : HasDerivAt z2 (2 * s * z0 s + s ^ 2 * (-1 / 2 + s / (4 * r s))) s :=
      (by simpa using hasDerivAt_pow 2 s : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s).mul hz0_hd
    rw [hd.deriv]; dsimp only [z0, e1]
    field_simp [(hr_pos s).ne']
    ring_nf; rw [hr_sq s]; ring
  have he1_cd : ContDiff ℝ ⊤ e1 := by
    rw [show e1 = fun s : ℝ ↦ -s * deriv z2 s from funext fun s ↦ (he1_eq s).symm]
    exact contDiff_id.neg.mul (hz2_cd.of_le le_top |>.deriv')
  have he2_eq : ∀ s : ℝ, -s * deriv e1 s = e2 s := fun s ↦ by
    have hp3 : HasDerivAt (fun u : ℝ ↦ 3 * u ^ 3 / 2) (9 * s ^ 2 / 2) s := by
      have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * s ^ 2) s := by simpa using hasDerivAt_pow 3 s
      exact ((h3.const_mul 3).div_const 2).congr_deriv (by ring)
    have hnum : HasDerivAt (fun u : ℝ ↦ 8 * u ^ 2 + 3 * u ^ 4) (16 * s + 12 * s ^ 3) s := by
      have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      have h4 : HasDerivAt (fun u : ℝ ↦ u ^ 4) (4 * s ^ 3) s := by simpa using hasDerivAt_pow 4 s
      exact ((h2.const_mul 8).add (h4.const_mul 3)).congr_deriv (by ring)
    have hden : HasDerivAt (fun u : ℝ ↦ 4 * r u) (s / r s) s :=
      ((hr_hd s).const_mul 4).congr_deriv (by field_simp [(hr_pos s).ne'])
    have hd : HasDerivAt e1
        (9 * s ^ 2 / 2 -
          ((16 * s + 12 * s ^ 3) * (4 * r s) - (8 * s ^ 2 + 3 * s ^ 4) * (s / r s)) /
            (4 * r s) ^ 2) s :=
      hp3.sub (hnum.div hden (mul_ne_zero (by norm_num) (hr_pos s).ne'))
    rw [hd.deriv]; dsimp only [e2]; field_simp [(hr_pos s).ne']; ring
  let Z0 : (Fin 1 → ℝ) → ℂ := fun x' ↦ ((z0 (x' 0) : ℝ) : ℂ)
  let Z2 : (Fin 1 → ℝ) → ℂ := fun x' ↦ ((z2 (x' 0) : ℝ) : ℂ)
  have hZ0_cd : ContDiffOn ℝ ⊤ Z0 (posOrthant 1) :=
    (Complex.ofRealCLM.contDiff.comp (hz0_cd.comp (contDiff_apply ℝ _ 0))).contDiffOn
  have hZ2_cd : ContDiffOn ℝ ⊤ Z2 (posOrthant 1) :=
    (Complex.ofRealCLM.contDiff.comp (hz2_cd.comp (contDiff_apply ℝ _ 0))).contDiffOn
  have hZ0_eq : Set.EqOn
      (fun x' : Fin 1 → ℝ ↦ ((mellinPrincipalSolution 2 ![1] x' : ℝ) : ℂ)) Z0 (posOrthant 1) :=
    fun x' hx' ↦ by
      have hx'0 : 0 < x' 0 := mem_posOrthant_iff.mp hx' 0
      have hvec : x' = ![x' 0] := by ext i; fin_cases i; rfl
      dsimp only [Z0, z0, r]
      rw [hvec, Matrix.cons_val_zero, mellinPrincipalSolution_quad_eq hx'0.le]
  have hZ2_eq : Set.EqOn
      (fun x' : Fin 1 → ℝ ↦ (x' 0 : ℂ) ^ 2 * ((mellinPrincipalSolution 2 ![1] x' : ℝ) : ℂ)) Z2
      (posOrthant 1) := fun x' hx' ↦ by
    have h0 : ((mellinPrincipalSolution 2 ![1] x' : ℝ) : ℂ) = Z0 x' := hZ0_eq hx'
    dsimp only [Z2, z2]
    rw [h0]; dsimp only [Z0]; push_cast; rfl
  rw [evalNegPartialEuler_congr_open _ (isOpen_posOrthant 1) hZ0_eq hx,
    evalNegPartialEuler_congr_open _ (isOpen_posOrthant 1) hZ2_eq hx]
  have hD1_Z0 : ∀ y, negPartialEulerOp 0 Z0 y = ((d1 (y 0) : ℝ) : ℂ) := fun y ↦ by
    have hy : y = ![y 0] := by ext i; fin_cases i; rfl
    rw [hy, negPartialEulerOp_ofReal_comp_fin_one hz0_cd, hd1_eq]; rfl
  have hD2_Z0 : ∀ y, negPartialEulerOp 0 (negPartialEulerOp 0 Z0) y = ((d2 (y 0) : ℝ) : ℂ) :=
    fun y ↦ by
      have hfn : negPartialEulerOp 0 Z0 = fun u ↦ ((d1 (u 0) : ℝ) : ℂ) := funext hD1_Z0
      have hy : y = ![y 0] := by ext i; fin_cases i; rfl
      rw [hfn, hy, negPartialEulerOp_ofReal_comp_fin_one hd1_cd, hd2_eq]; rfl
  have hD1_Z2 : ∀ y, negPartialEulerOp 0 Z2 y = ((e1 (y 0) : ℝ) : ℂ) := fun y ↦ by
    have hy : y = ![y 0] := by ext i; fin_cases i; rfl
    rw [hy, negPartialEulerOp_ofReal_comp_fin_one hz2_cd, he1_eq]; rfl
  have hD2_Z2 : ∀ y, negPartialEulerOp 0 (negPartialEulerOp 0 Z2) y = ((e2 (y 0) : ℝ) : ℂ) :=
    fun y ↦ by
      have hfn : negPartialEulerOp 0 Z2 = fun u ↦ ((e1 (u 0) : ℝ) : ℂ) := funext hD1_Z2
      have hy : y = ![y 0] := by ext i; fin_cases i; rfl
      rw [hfn, hy, negPartialEulerOp_ofReal_comp_fin_one he1_cd, he2_eq]; rfl
  have hNum : mellinHypergeomNum 2 (0 : Fin 1) =
      MvPolynomial.X 0 * MvPolynomial.X 0 + MvPolynomial.X 0 := by
    rw [mellinHypergeomNum_def, Finset.prod_range_succ, Finset.prod_range_one]; simp [mul_add]
  have hDen : mellinHypergeomDen 1 2 ![1] (0 : Fin 1) =
      MvPolynomial.C (-3 / 4 : ℂ) + (-1 : ℂ) • MvPolynomial.X 0 +
        (-1 / 4 : ℂ) • (MvPolynomial.X 0 * MvPolynomial.X 0) := by
    let h : MvPolynomial (Fin 1) ℂ := MvPolynomial.C (1 / 2 : ℂ)
    have hh_two : 2 * h = 1 := by
      dsimp only [h]; rw [← map_ofNat MvPolynomial.C 2, ← map_mul, ← map_one MvPolynomial.C]
      congr 1; norm_num
    have hc34 : MvPolynomial.C (-3 / 4 : ℂ) = h * h - 1 := by
      dsimp only [h]; rw [← map_mul, ← map_one MvPolynomial.C, ← map_sub]; congr 1; norm_num
    have hc14 : MvPolynomial.C (-1 / 4 : ℂ) = -(h * h) := by
      dsimp only [h]; rw [← map_mul, ← map_neg]; congr 1; norm_num
    rw [mellinHypergeomDen_def]
    simp only [Matrix.cons_val_zero, Nat.reduceSub, Finset.prod_range_one, mellinAuxUPoly_def,
      Fin.sum_univ_one, Algebra.smul_def, MvPolynomial.algebraMap_eq, zero_add,
      Nat.cast_one, Nat.cast_ofNat, Complex.ofReal_one, map_one, map_neg]
    rw [hc34, hc14]
    change (h - h * MvPolynomial.X 0 - 1) * (h - h * MvPolynomial.X 0 + MvPolynomial.X 0 + 1) =
      (h * h - 1) + (-1) * MvPolynomial.X 0 + -(h * h) * (MvPolynomial.X 0 * MvPolynomial.X 0)
    linear_combination (h * (MvPolynomial.X 0 * MvPolynomial.X 0 - MvPolynomial.X 0)) * hh_two
  have hX_Z0 : evalNegPartialEuler (MvPolynomial.X 0) Z0 = negPartialEulerOp 0 Z0 :=
    funext fun y ↦ evalNegPartialEuler_X 0 Z0 y
  have hX_Z2 : evalNegPartialEuler (MvPolynomial.X 0) Z2 = negPartialEulerOp 0 Z2 :=
    funext fun y ↦ evalNegPartialEuler_X 0 Z2 y
  rw [hNum, evalNegPartialEuler_add, evalNegPartialEuler_mul _ _ hZ0_cd hx,
    evalNegPartialEuler_X, hX_Z0, hD2_Z0, hD1_Z0,
    hDen, evalNegPartialEuler_add, evalNegPartialEuler_add, evalNegPartialEuler_C,
    evalNegPartialEuler_smul, evalNegPartialEuler_smul, evalNegPartialEuler_X,
    evalNegPartialEuler_mul _ _ hZ2_cd hx, hX_Z2, evalNegPartialEuler_X, hD1_Z2, hD2_Z2]
  set s := x 0
  simp only [Z2, smul_eq_mul]
  suffices hreal : d2 s + d1 s = -(3 / 4 : ℝ) * z2 s - e1 s - (1 / 4 : ℝ) * e2 s by
    have hc : (((d2 s + d1 s : ℝ) : ℂ)) =
        (((-(3 / 4 : ℝ) * z2 s - e1 s - (1 / 4 : ℝ) * e2 s : ℝ) : ℂ)) :=
      congrArg Complex.ofReal hreal
    push_cast at hc
    linear_combination hc
  have hr_ne : r s ≠ 0 := (hr_pos s).ne'
  have h4 : r s ^ 4 = (1 + (s / 2) ^ 2) ^ 2 := by
    calc r s ^ 4 = (r s ^ 2) ^ 2 := by ring
      _ = (1 + (s / 2) ^ 2) ^ 2 := by rw [hr_sq s]
  have hd1' : d1 s = s / 2 - (4 * s ^ 2 * r s ^ 2) / (16 * r s ^ 3) := by
    dsimp only [d1]; field_simp [hr_ne]; ring
  have he1' : e1 s = 3 * s ^ 3 / 2 - (4 * r s ^ 2 * (8 * s ^ 2 + 3 * s ^ 4)) / (16 * r s ^ 3) := by
    dsimp only [e1]; field_simp [hr_ne]; ring
  rw [hd1', he1']
  dsimp only [d2, z2, z0, e2]
  field_simp [hr_ne]
  ring_nf
  rw [h4, hr_sq s]
  ring

end QuadraticHypergeometric

/-! ### 2. Statement Discrepancies in Equation (7) and Question 2 -/

section DiscrepancyCounterexamples

/-- For `p = 1, n = 2, nSeq = ![1], α = 3 > 2 = n₁ * n`, replacing `(x' 0 : ℂ) ^ 2` by the
constant `(1 : ℂ)` on the right-hand side of the hypergeometric PDE fails on `posOrthant 1`. -/
theorem exists_ne_hypergeometric_pde_const_multiplier :
    ∃ x ∈ posOrthant 1,
      evalNegPartialEuler (mellinHypergeomNum 2 0)
          (fun x' : Fin 1 → ℝ ↦ ((mellinPrincipalSolution 2 ![1] x' ^ (3 : ℝ) : ℝ) : ℂ)) x ≠
        evalNegPartialEuler (mellinHypergeomDen 3 2 ![1] 0)
          (fun x' : Fin 1 → ℝ ↦ (1 : ℂ) *
            ((mellinPrincipalSolution 2 ![1] x' ^ (3 : ℝ) : ℝ) : ℂ)) x := by
  by_contra h_all
  have h_eq : ∀ x ∈ posOrthant 1,
      evalNegPartialEuler (mellinHypergeomNum 2 0)
          (fun x' : Fin 1 → ℝ ↦ ((mellinPrincipalSolution 2 ![1] x' ^ (3 : ℝ) : ℝ) : ℂ)) x =
        evalNegPartialEuler (mellinHypergeomDen 3 2 ![1] 0)
          (fun x' : Fin 1 → ℝ ↦ (1 : ℂ) *
            ((mellinPrincipalSolution 2 ![1] x' ^ (3 : ℝ) : ℝ) : ℂ)) x :=
    fun x hx ↦ not_ne_iff.mp fun hne ↦ h_all ⟨x, hx, hne⟩
  let q : ℝ → ℝ := fun t ↦ (-t / 2 + Real.sqrt (1 + (t / 2) ^ 2)) ^ 3
  let Q : (Fin 1 → ℝ) → ℂ := fun x' ↦ ((q (x' 0) : ℝ) : ℂ)
  have hq_cd : ContDiff ℝ ⊤ q := by
    have hinner : ContDiff ℝ ⊤ (fun t : ℝ ↦ 1 + (t / 2) ^ 2) := by fun_prop
    exact ((contDiff_id.neg.div_const 2).add (hinner.sqrt fun _ ↦ by positivity)).pow 3
  have hQ_eq : Set.EqOn
      (fun x' : Fin 1 → ℝ ↦ ((mellinPrincipalSolution 2 ![1] x' ^ (3 : ℝ) : ℝ) : ℂ)) Q
      (posOrthant 1) := fun x' hx' ↦ by
    have hx'0 : 0 < x' 0 := mem_posOrthant_iff.mp hx' 0
    have hvec : x' = ![x' 0] := by ext i; fin_cases i; rfl
    dsimp only [Q, q]
    rw [hvec, Matrix.cons_val_zero, mellinPrincipalSolution_quad_eq hx'0.le,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  let q1 : ℝ → ℝ := fun t ↦ -t * deriv q t
  let q2 : ℝ → ℝ := fun t ↦ -t * deriv q1 t
  have hq1_cd : ContDiff ℝ ⊤ q1 := contDiff_id.neg.mul (hq_cd.of_le le_top |>.deriv')
  have hq2_cd : ContDiff ℝ ⊤ q2 := contDiff_id.neg.mul (hq1_cd.of_le le_top |>.deriv')
  have hQ_cd : ContDiffOn ℝ ⊤ Q (posOrthant 1) :=
    (Complex.ofRealCLM.contDiff.comp
      (hq_cd.comp (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0))).contDiffOn
  have hD1_eq : ∀ x', negPartialEulerOp 0 Q x' = ((q1 (x' 0) : ℝ) : ℂ) := fun x' ↦ by
    have hx' : x' = ![x' 0] := by ext i; fin_cases i; rfl
    rw [hx']; exact negPartialEulerOp_ofReal_comp_fin_one hq_cd (x' 0)
  have hD2_eq : ∀ x', negPartialEulerOp 0 (negPartialEulerOp 0 Q) x' =
      ((q2 (x' 0) : ℝ) : ℂ) := fun x' ↦ by
    have hfn : negPartialEulerOp 0 Q = fun y ↦ ((q1 (y 0) : ℝ) : ℂ) := funext hD1_eq
    have hx' : x' = ![x' 0] := by ext i; fin_cases i; rfl
    rw [hfn, hx']; exact negPartialEulerOp_ofReal_comp_fin_one hq1_cd (x' 0)
  have hX_congr : evalNegPartialEuler (MvPolynomial.X 0) Q = negPartialEulerOp 0 Q :=
    funext fun y ↦ evalNegPartialEuler_X 0 Q y
  have hLHS_eval : ∀ t > (0 : ℝ),
      evalNegPartialEuler (mellinHypergeomNum 2 0) Q ![t] =
        ((q2 t + q1 t : ℝ) : ℂ) := fun t ht ↦ by
    have hpt : (![t] : Fin 1 → ℝ) ∈ posOrthant 1 :=
      mem_posOrthant_iff.mpr fun i ↦ by fin_cases i; exact ht
    have hexpand : mellinHypergeomNum 2 (0 : Fin 1) =
        MvPolynomial.X 0 * MvPolynomial.X 0 + MvPolynomial.X 0 := by
      rw [mellinHypergeomNum_def, Finset.prod_range_succ, Finset.prod_range_one]
      simp [mul_add]
    rw [hexpand, evalNegPartialEuler_add, evalNegPartialEuler_mul _ _ hQ_cd hpt,
      evalNegPartialEuler_X, hX_congr, hD2_eq, hD1_eq]
    simp only [Matrix.cons_val_zero]; push_cast; rfl
  have hRHS_eval : ∀ t > (0 : ℝ),
      evalNegPartialEuler (mellinHypergeomDen 3 2 ![1] 0) Q ![t] =
        (((5 / 4 : ℝ) * q t - (1 : ℝ) * q1 t - (1 / 4 : ℝ) * q2 t : ℝ) : ℂ) := fun t ht ↦ by
    have hpt : (![t] : Fin 1 → ℝ) ∈ posOrthant 1 :=
      mem_posOrthant_iff.mpr fun i ↦ by fin_cases i; exact ht
    let P₁ : MvPolynomial (Fin 1) ℂ :=
      MvPolynomial.C (((3 : ℝ) : ℂ) / ((2 : ℕ) : ℂ)) -
        MvPolynomial.C (((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) * MvPolynomial.X 0 -
        MvPolynomial.C (((0 + 1 : ℕ) : ℂ))
    let P₂ : MvPolynomial (Fin 1) ℂ :=
      MvPolynomial.C (((3 : ℝ) : ℂ) / ((2 : ℕ) : ℂ)) -
        MvPolynomial.C (((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) * MvPolynomial.X 0 +
        MvPolynomial.X 0 + MvPolynomial.C (((0 + 1 : ℕ) : ℂ))
    have hDen_eq : mellinHypergeomDen 3 2 ![1] (0 : Fin 1) = P₁ * P₂ := by
      rw [mellinHypergeomDen_def]
      simp only [Matrix.cons_val_zero, Nat.reduceSub, Finset.prod_range_one, mellinAuxUPoly_def,
        Fin.sum_univ_one]
      rfl
    have hP₂_eval : ∀ y : Fin 1 → ℝ,
        evalNegPartialEuler P₂ Q y =
          (((5 / 2 : ℝ) * q (y 0) + (1 / 2 : ℝ) * q1 (y 0) : ℝ) : ℂ) := fun y ↦ by
      have hp2 : P₂ = MvPolynomial.C (3 / 2 : ℂ) + (-((1 / 2 : ℂ))) • MvPolynomial.X 0 +
          MvPolynomial.X 0 + MvPolynomial.C (1 : ℂ) := by
        dsimp only [P₂]; rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_neg]
        norm_num; ring
      rw [hp2, evalNegPartialEuler_add, evalNegPartialEuler_add, evalNegPartialEuler_add,
        evalNegPartialEuler_C, evalNegPartialEuler_smul, evalNegPartialEuler_X,
        evalNegPartialEuler_C, hD1_eq]
      simp only [Q, smul_eq_mul]; push_cast; ring
    let R : ℝ → ℝ := fun s ↦ (5 / 2 : ℝ) * q s + (1 / 2 : ℝ) * q1 s
    have hR_cd : ContDiff ℝ ⊤ R := (contDiff_const.mul hq_cd).add (contDiff_const.mul hq1_cd)
    have hR_deriv : deriv R t = (5 / 2 : ℝ) * deriv q t + (1 / 2 : ℝ) * deriv q1 t :=
      (((hq_cd.differentiable (by simp) t).hasDerivAt.const_mul (5 / 2 : ℝ)).add
        ((hq1_cd.differentiable (by simp) t).hasDerivAt.const_mul (1 / 2 : ℝ))).deriv
    rw [hDen_eq, evalNegPartialEuler_mul P₁ P₂ hQ_cd hpt,
      evalNegPartialEuler_congr_open P₁ (isOpen_posOrthant 1) (fun y _ ↦ hP₂_eval y) hpt]
    have hp1 : P₁ = MvPolynomial.C (3 / 2 : ℂ) + (-((1 / 2 : ℂ))) • MvPolynomial.X 0 +
        MvPolynomial.C (-1 : ℂ) := by
      dsimp only [P₁]; rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_neg, map_neg]
      norm_num; ring
    rw [hp1, evalNegPartialEuler_add, evalNegPartialEuler_add, evalNegPartialEuler_C,
      evalNegPartialEuler_smul, evalNegPartialEuler_X, evalNegPartialEuler_C]
    have hDR := negPartialEulerOp_ofReal_comp_fin_one hR_cd t; dsimp only [R] at hDR ⊢
    rw [hDR, hR_deriv]; simp only [Matrix.cons_val_zero, smul_eq_mul, q1, q2]; push_cast; ring
  have heq_pos : ∀ t > (0 : ℝ),
      q2 t + q1 t = (5 / 4 : ℝ) * q t - 1 * q1 t - (1 / 4 : ℝ) * q2 t := fun t ht ↦ by
    have hpt : (![t] : Fin 1 → ℝ) ∈ posOrthant 1 :=
      mem_posOrthant_iff.mpr fun i ↦ by fin_cases i; exact ht
    have h1 := h_eq ![t] hpt
    have hQ_mul : Set.EqOn
        (fun x' : Fin 1 → ℝ ↦ (1 : ℂ) * ((mellinPrincipalSolution 2 ![1] x' ^ (3 : ℝ) : ℝ) : ℂ))
        Q (posOrthant 1) := fun x' hx' ↦ by dsimp only; rw [one_mul]; exact hQ_eq hx'
    rw [evalNegPartialEuler_congr_open _ (isOpen_posOrthant 1) hQ_eq hpt,
      evalNegPartialEuler_congr_open _ (isOpen_posOrthant 1) hQ_mul hpt,
      hLHS_eval t ht, hRHS_eval t ht] at h1
    exact Complex.ofReal_inj.mp h1
  have hcont_lhs : Continuous (fun t : ℝ ↦ q2 t + q1 t) := hq2_cd.continuous.add hq1_cd.continuous
  have hcont_rhs : Continuous (fun t : ℝ ↦ (5 / 4 : ℝ) * q t - 1 * q1 t - (1 / 4 : ℝ) * q2 t) :=
    ((continuous_const.mul hq_cd.continuous).sub (continuous_const.mul hq1_cd.continuous)).sub
      (continuous_const.mul hq2_cd.continuous)
  have hlim_eq : q2 0 + q1 0 = (5 / 4 : ℝ) * q 0 - 1 * q1 0 - (1 / 4 : ℝ) * q2 0 := by
    have hnhds := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hl := (hcont_lhs.tendsto 0).comp hnhds
    rw [show ((fun t : ℝ ↦ q2 t + q1 t) ∘ fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) =
        ((fun t : ℝ ↦ (5 / 4 : ℝ) * q t - 1 * q1 t - (1 / 4 : ℝ) * q2 t) ∘
          fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) from funext fun _ ↦ heq_pos _ (by positivity)] at hl
    exact tendsto_nhds_unique hl ((hcont_rhs.tendsto 0).comp hnhds)
  simp only [q, q1, q2, neg_zero, zero_div, sq, mul_zero, add_zero, Real.sqrt_one,
    zero_mul] at hlim_eq
  norm_num at hlim_eq

/-- Vertical-line integrand `(Γ(z) * Γ((1 + z) / 2) / Γ((3 + z) / 2)) * x₁ ^ z * I` along
`z = 1 / 2 + t * I`. -/
noncomputable def question2PrintedIntegrand (x₁ : ℝ) (t : ℝ) : ℂ :=
  ((Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
      Complex.Gamma ((1 + ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) / 2)) /
    Complex.Gamma ((3 + ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) / 2)) *
  (x₁ : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * Complex.I

theorem question2PrintedIntegrand_def (x₁ t : ℝ) :
    question2PrintedIntegrand x₁ t =
      ((Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
          Complex.Gamma ((1 + ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) / 2)) /
        Complex.Gamma ((3 + ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) / 2)) *
      (x₁ : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * Complex.I := rfl

@[simp, grind =]
theorem question2PrintedIntegrand_apply (x₁ t : ℝ) :
    question2PrintedIntegrand x₁ t =
      ((Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
          Complex.Gamma ((1 + ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) / 2)) /
        Complex.Gamma ((3 + ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) / 2)) *
      (x₁ : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * Complex.I := rfl

private lemma question2PrintedIntegrand_eq_simple {x₁ : ℝ} (t : ℝ) :
    question2PrintedIntegrand x₁ t =
      (2 * Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
          ((3 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
        (x₁ : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * Complex.I := by
  let w : ℂ := (1 + ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) / 2
  have hw_re : 0 < w.re := by
    change 0 < ((1 + ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) / 2).re
    simp [Complex.add_re, Complex.div_ofNat_re]; norm_num
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hw_re; exact lt_irrefl 0 hw_re
  have hΓw_ne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw_re
  have h3 : (3 + ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) / 2 = w + 1 := by dsimp only [w]; ring
  have h2w : 2 * w = (3 / 2 : ℂ) + (t : ℂ) * Complex.I := by dsimp only [w]; ring
  set g1 : ℂ := Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)
  set gw : ℂ := Complex.Gamma w
  rw [question2PrintedIntegrand_apply]
  change ((g1 * gw) / Complex.Gamma ((3 + ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) / 2)) *
      (x₁ : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * Complex.I =
    (2 * g1 / ((3 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
      (x₁ : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * Complex.I
  rw [h3, Complex.Gamma_add_one w hw_ne, ← h2w]
  congr 2
  change (g1 * gw) / (w * gw) = 2 * g1 / (2 * w)
  field_simp [hw_ne, hΓw_ne]

private lemma integrable_exp_neg_pi_div_two_abs :
    Integrable (fun t : ℝ ↦ Real.exp (-(Real.pi / 2) * |t|)) volume := by
  have hη : 0 < Real.pi / 2 := half_pos Real.pi_pos
  have hIoi : IntegrableOn (fun t : ℝ ↦ Real.exp (-(Real.pi / 2) * |t|)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (a := -(Real.pi / 2)) (neg_lt_zero.mpr hη) 0).congr_fun
      (fun t ht ↦ by simp only [abs_of_pos ht]) measurableSet_Ioi
  have hIic : IntegrableOn (fun t : ℝ ↦ Real.exp (-(Real.pi / 2) * |t|)) (Iic 0) volume :=
    (integrableOn_exp_mul_Iic (a := Real.pi / 2) hη 0).congr_fun
      (fun t ht ↦ by rw [abs_of_nonpos ht, mul_neg, neg_mul, neg_neg]) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private lemma norm_question2PrintedIntegrand_le {x₁ c₂ : ℝ} (hx₁ : 0 < x₁) (hc₂ : 0 < c₂)
    (hG : ∀ b : ℝ,
      ‖Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (b : ℂ) * Complex.I)‖ ≤
        c₂ * (1 + |b|) ^ ((1 / 2 : ℝ) - 1 / 2) * Real.exp (-Real.pi * |b| / 2))
    (t : ℝ) :
    ‖question2PrintedIntegrand x₁ t‖ ≤
      ((4 / 3 : ℝ) * c₂ * Real.sqrt x₁) * Real.exp (-(Real.pi / 2) * |t|) := by
  rw [question2PrintedIntegrand_eq_simple, norm_mul, norm_mul, Complex.norm_I, mul_one,
    norm_div, norm_mul, Complex.norm_ofNat]
  have hpow_norm : ‖(x₁ : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ = Real.sqrt x₁ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx₁]
    have hre : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I).re = 1 / 2 := by simp
    rw [hre, Real.sqrt_eq_rpow]
  have hden_ge : (3 / 2 : ℝ) ≤ ‖(3 / 2 : ℂ) + (t : ℂ) * Complex.I‖ := by
    have hre : ((3 / 2 : ℂ) + (t : ℂ) * Complex.I).re = 3 / 2 := by simp
    calc (3 / 2 : ℝ) = |((3 / 2 : ℂ) + (t : ℂ) * Complex.I).re| := by rw [hre]; norm_num
      _ ≤ ‖(3 / 2 : ℂ) + (t : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
  have hG_t : ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      c₂ * Real.exp (-(Real.pi / 2) * |t|) := by
    have h1 := hG t
    rw [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; rfl,
      show (1 / 2 : ℝ) - 1 / 2 = 0 by ring, Real.rpow_zero, mul_one,
      show -Real.pi * |t| / 2 = -(Real.pi / 2) * |t| by ring] at h1
    exact h1
  rw [hpow_norm]
  have hquot_le : 2 * ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ /
        ‖(3 / 2 : ℂ) + (t : ℂ) * Complex.I‖ ≤
      (4 / 3 : ℝ) * (c₂ * Real.exp (-(Real.pi / 2) * |t|)) :=
    (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hG_t zero_le_two)
      (by norm_num) hden_ge).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_right hquot_le (Real.sqrt_nonneg x₁)).trans_eq (by ring)

/-- For every `0 < x₁`, `question2PrintedIntegrand x₁` is Bochner integrable on `ℝ`. -/
theorem integrable_question2_printed_integrand {x₁ : ℝ} (hx₁ : 0 < x₁) :
    Integrable (question2PrintedIntegrand x₁) volume := by
  obtain ⟨_, c₂, _, hc₂, hG⟩ := exists_vertical_Gamma_global_bounds (by norm_num : (0 : ℝ) < 1 / 2)
  have hcont : Continuous (question2PrintedIntegrand x₁) := by
    have heq : question2PrintedIntegrand x₁ = fun t : ℝ ↦
        (2 * Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
          ((3 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
        (x₁ : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * Complex.I :=
      funext question2PrintedIntegrand_eq_simple
    rw [heq]
    have hΓ_cont : Continuous (fun t : ℝ ↦ Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) :=
      continuous_iff_continuousAt.mpr fun t ↦ by
        have hne : ∀ m : ℕ, (1 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ -(m : ℂ) := fun m hm ↦ by
          have hre := congrArg Complex.re hm
          simp only [Complex.add_re, Complex.one_re, Complex.div_ofNat_re, Complex.mul_re,
            Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
            Complex.neg_re, Complex.natCast_re] at hre
          linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
        exact ContinuousAt.comp (g := Complex.Gamma)
          (f := fun s : ℝ ↦ (1 / 2 : ℂ) + (s : ℂ) * Complex.I)
          (Complex.differentiableAt_Gamma _ hne).continuousAt
          (by fun_prop : Continuous fun s : ℝ ↦ (1 / 2 : ℂ) + (s : ℂ) * Complex.I).continuousAt
    have hden_ne : ∀ t : ℝ, (3 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun t h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.re_ofNat, Complex.mul_re,
        Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
        Complex.zero_re] at hre
      norm_num at hre
    have hpow_cont : Continuous (fun t : ℝ ↦ (x₁ : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
      have hx_ne : (x₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx₁.ne'
      have hrewrite : (fun t : ℝ ↦ (x₁ : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
          fun t : ℝ ↦ Complex.exp (Complex.log (x₁ : ℂ) * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) :=
        funext fun _ ↦ Complex.cpow_def_of_ne_zero hx_ne _
      rw [hrewrite]; fun_prop
    exact (((continuous_const.mul hΓ_cont).div (by fun_prop) hden_ne).mul hpow_cont).mul
      continuous_const
  exact ((integrable_exp_neg_pi_div_two_abs).const_mul
    ((4 / 3 : ℝ) * c₂ * Real.sqrt x₁)).mono' hcont.aestronglyMeasurable
    (.of_forall (norm_question2PrintedIntegrand_le hx₁ hc₂ fun b ↦ (hG b).2))

/-- There exists `0 < x₁` for which `mellinPrincipalSolution 2 ![1] ![x₁]` disagrees with the
integral `(4 * π * I)⁻¹ * ∫ t, question2PrintedIntegrand x₁ t`. -/
theorem exists_ne_question2_printed_mellinBarnes :
    ∃ x₁ : ℝ, 0 < x₁ ∧
      ((mellinPrincipalSolution 2 ![1] ![x₁] : ℝ) : ℂ) ≠
        (4 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ t : ℝ, question2PrintedIntegrand x₁ t := by
  obtain ⟨_, c₂, _, hc₂, hG⟩ := exists_vertical_Gamma_global_bounds (by norm_num : (0 : ℝ) < 1 / 2)
  let J : ℝ := ∫ t : ℝ, Real.exp (-(Real.pi / 2) * |t|)
  have hJ_nn : 0 ≤ J := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  let K : ℝ := (4 / 3 : ℝ) * c₂ * J + 1
  have hK_pos : 1 ≤ K := by
    dsimp only [K]; linarith [mul_nonneg (by positivity : 0 ≤ 4 / 3 * c₂) hJ_nn]
  let x₁ : ℝ := min (1 / 2) (1 / (4 * K ^ 2))
  have hx₁_pos : 0 < x₁ := lt_min (by norm_num) (by positivity)
  refine ⟨x₁, hx₁_pos, fun hEq ↦ ?_⟩
  have hx₁_half : x₁ ≤ 1 / 2 := min_le_left _ _
  have hx₁_K : x₁ ≤ 1 / (4 * K ^ 2) := min_le_right _ _
  have hLHS_ge : (3 / 4 : ℝ) ≤ ‖((mellinPrincipalSolution 2 ![1] ![x₁] : ℝ) : ℂ)‖ := by
    rw [mellinPrincipalSolution_quad_eq hx₁_pos.le, Complex.norm_real]
    have hsqrt_ge : 1 ≤ Real.sqrt (1 + (x₁ / 2) ^ 2) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + (x₁ / 2) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (x₁ / 2)])
    have hval_pos : (3 / 4 : ℝ) ≤ -x₁ / 2 + Real.sqrt (1 + (x₁ / 2) ^ 2) := by linarith
    rw [Real.norm_of_nonneg (by linarith)]
    exact hval_pos
  have hint_le : ‖∫ t : ℝ, question2PrintedIntegrand x₁ t‖ ≤ K * Real.sqrt x₁ := by
    have h1 := norm_integral_le_of_norm_le
      (integrable_exp_neg_pi_div_two_abs.const_mul ((4 / 3 : ℝ) * c₂ * Real.sqrt x₁))
      (.of_forall (norm_question2PrintedIntegrand_le hx₁_pos hc₂ fun b ↦ (hG b).2))
    rw [integral_const_mul] at h1
    have hKJ : (4 / 3 : ℝ) * c₂ * Real.sqrt x₁ * J ≤ K * Real.sqrt x₁ := by
      dsimp only [K, J]; nlinarith [Real.sqrt_nonneg x₁]
    exact h1.trans hKJ
  have hsqrt_le : Real.sqrt x₁ ≤ 1 / (2 * K) := by
    have hsq : (1 / (2 * K)) ^ 2 = 1 / (4 * K ^ 2) := by
      field_simp [(by linarith : K ≠ 0)]; ring
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (2 * K)), hsq]
    exact Real.sqrt_le_sqrt hx₁_K
  have hK_mul_le : K * Real.sqrt x₁ ≤ 1 / 2 := by
    calc K * Real.sqrt x₁ ≤ K * (1 / (2 * K)) := mul_le_mul_of_nonneg_left hsqrt_le (by linarith)
      _ = 1 / 2 := by field_simp [(by linarith : K ≠ 0)]
  have hpref_le : ‖(4 * (Real.pi : ℂ) * Complex.I)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have hRHS_le : ‖(4 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ t : ℝ, question2PrintedIntegrand x₁ t‖ ≤
      1 / 2 := by
    rw [norm_mul]
    calc ‖(4 * (Real.pi : ℂ) * Complex.I)⁻¹‖ * ‖∫ t : ℝ, question2PrintedIntegrand x₁ t‖
        ≤ 1 * (1 / 2) := mul_le_mul hpref_le (hint_le.trans hK_mul_le) (norm_nonneg _) zero_le_one
      _ = 1 / 2 := one_mul _
  rw [hEq] at hLHS_ge
  linarith

end DiscrepancyCounterexamples

/-! ### 3. Joint Multivariate Non-Vacuity Witness (`p = 2, n = 4, nSeq = ![3, 1], α = 13`) -/

section JointNonVacuity

/-- Joint multivariate non-vacuity witness on the bivariate quartic equation
`Z^4 + x₁ Z^3 + x₂ Z - 1 = 0` (`p = 2, n = 4, nSeq = ![3, 1], α = 13 > 12 = n₁ * n`),
simultaneously verifying `IsMellinPrincipalSolution`, range `(0, 1]`, `HasMvMellin`,
`mvMellinInv` recovery on `posOrthant 2`, `AnalyticOnNhd ℂ` on `mellinComplexSector 4 ![3, 1]`,
and `mellinPrincipalSolution_rpow_hypergeometric_pde` for both coordinates `s = 0` and `s = 1`. -/
theorem quartic_bivariate_joint_nonvacuity :
    let nSeq : Fin 2 → ℕ := ![3, 1]
    let hp : 1 ≤ 2 := by decide
    let a : Fin 2 → ℝ := mellinHypergeomAbscissa hp 13 4 nSeq
    IsMellinPrincipalSolution 4 nSeq (mellinPrincipalSolution 4 nSeq) ∧
      Set.image (mellinPrincipalSolution 4 nSeq) (Set.Ici 0) = Set.Ioc 0 1 ∧
      HasMvMellin (fun x ↦ ((mellinPrincipalSolution 4 nSeq x ^ (13 : ℝ) : ℝ) : ℂ))
        (fun s ↦ (a s : ℂ)) (mellinGammaKernel 13 4 nSeq (fun s ↦ (a s : ℂ))) ∧
      (∀ x ∈ posOrthant 2,
        mvMellinInv a (mellinGammaKernel 13 4 nSeq) x =
          ((mellinPrincipalSolution 4 nSeq x ^ (13 : ℝ) : ℝ) : ℂ)) ∧
      AnalyticOnNhd ℂ (holomorphicMvMellinInv a (mellinGammaKernel 13 4 nSeq))
        (mellinComplexSector 4 nSeq) ∧
      ∀ (s : Fin 2), ∀ x ∈ posOrthant 2,
        evalNegPartialEuler (mellinHypergeomNum 4 s)
            (fun x' ↦ ((mellinPrincipalSolution 4 nSeq x' ^ (13 : ℝ) : ℝ) : ℂ)) x =
          evalNegPartialEuler (mellinHypergeomDen 13 4 nSeq s)
            (fun x' ↦ (x' s : ℂ) ^ 4 *
              ((mellinPrincipalSolution 4 nSeq x' ^ (13 : ℝ) : ℝ) : ℂ)) x := by
  intro nSeq hp a
  have hAnti : StrictAnti nSeq := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [nSeq] at hij ⊢
  have hPos : ∀ i : Fin 2, 0 < nSeq i := fun i ↦ by fin_cases i <;> simp [nSeq]
  have hLt : ∀ i : Fin 2, nSeq i < 4 := fun i ↦ by fin_cases i <;> simp [nSeq]
  have hα : ((nSeq ⟨0, hp⟩ * 4 : ℕ) : ℝ) < (13 : ℝ) := by simp [nSeq]; norm_num
  obtain ⟨ha_pos, hchamber_a, _⟩ := mellinHypergeomAbscissa_spec hp hAnti hPos hα
  have hu0 : 0 < (mellinAuxU 13 4 nSeq (fun s ↦ (a s : ℂ))).re := by
    rw [mellinAuxU_apply]; simp only [Complex.sub_re, Complex.re_sum]
    rw [show (((13 : ℝ) : ℂ) / ((4 : ℕ) : ℂ)).re = (13 : ℝ) / 4 by norm_num]
    have h2 : ∑ i : Fin 2, ((((nSeq i : ℂ) / ((4 : ℕ) : ℂ)) * (a i : ℂ))).re =
        (∑ i : Fin 2, (nSeq i : ℝ) * a i) / 4 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show ((nSeq i : ℂ) / ((4 : ℕ) : ℂ)) * (a i : ℂ) =
        ((((nSeq i : ℝ) * a i) / 4 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    rw [h2, ← sub_div]; exact div_pos hchamber_a (by norm_num)
  exact ⟨isMellinPrincipalSolution_mellinPrincipalSolution hp hPos hLt,
    image_mellinPrincipalSolution_Ici_eq_Ioc hp hPos hLt,
    hasMvMellin_mellinPrincipalSolution_rpow hp hPos hLt
      (fun i ↦ by rw [Complex.ofReal_re]; exact ha_pos i) hu0,
    fun _ hx ↦ mvMellinInv_mellinGammaKernel_eq hp hPos hLt ha_pos hchamber_a hx,
    analyticOnNhd_holomorphicMvMellinInv_mellinGammaKernel hp hPos hLt ha_pos hchamber_a,
    fun s _ hx ↦ mellinPrincipalSolution_rpow_hypergeometric_pde hp hAnti hPos hLt hα s hx⟩

end JointNonVacuity

end Papers.arxiv_2110_00281
