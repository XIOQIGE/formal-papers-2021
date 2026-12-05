module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizhum Rahman, Robert Marangell, Dietmar
   Oelz, "Classification and stability analysis of polarising and depolarising travelling wave
   solutions for a model of collective cell migration", arXiv:2103.00756v1,
   https://arxiv.org/abs/2103.00756, DOI: https://doi.org/10.1016/j.amc.2022.126954. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Papers.arxiv_2103_00756.AsymptoticJostPos
public import Papers.arxiv_2103_00756.ContinuumModelAndWaveS1
public import Papers.arxiv_2103_00756.JumpAndHalfLineModes

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Negative-Half-Line Jost Eigenmode, Genuine Evans Function, and Translational Zero Mode for Wave S1

This module formalizes under standard Lean axioms the smooth negative-half-line continuation of
the S1 wave profile, the variable-coefficient Evans ODE generator on $(-\infty, 0)$, the
negative-half-line Levinson–Jost eigenmode $X^-_{\mathrm{S1}}(z, \zeta)$, the genuine Evans
function $D_{\mathrm{S1}}(\alpha, \kappa, \zeta)$ and its holomorphicity on `evansDomain`, and the
translational zero mode together with the unconditional vanishing
$D_{\mathrm{S1}}(\alpha, \kappa, 0) = 0$ from Nizhum Rahman, Robert Marangell, and Dietmar Oelz,
*Classification and stability analysis of polarising and depolarising travelling wave solutions for
a model of collective cell migration* (`arXiv:2103.00756v1`), Sections 5.2–5.3.

## Main declarations

- **Smooth negative-half-line S1 continuation and Evans ODE generator (`\eqref{final_A}`)**:
  `densityS1Neg`, `polarityS1Neg`,
  `densityS1Neg_mem_Ioo`,
  `densityS1Neg_eq_densityS1_of_le_zero`,
  `polarityS1Neg_eq_polarityS1_of_le_zero`,
  `hasDerivAt_densityS1Neg`, `hasDerivAt_polarityS1Neg`,
  `speedS1_div_sub_one_le_densityS1Neg`,
  `one_sub_densityS1Neg_le_exp`, `evansGeneratorS1Neg`,
  `continuous_evansGeneratorS1Neg`,
  `exists_ball_tail_bound_evansGeneratorS1Neg`.
- **Negative-half-line Jost mode & Evans function (`\eqref{equ_evans}`)**:
  `asymptoticEigvecS1_eq_asymptoticEigenvectorMinus`,
  `evansModeNegS1`, `evansVecXMinusS1`,
  `evansFunctionS1`, `hasDerivAt_evansModeNegS1`,
  `tendsto_exp_neg_smul_evansModeNegS1_atBot`,
  `evansVecXMinusS1_ne_zero`, `exists_exp_decay_evansModeNegS1`,
  `memLp_two_evansModeNegS1`, `tendsto_shootingDetS1_atBot`,
  `differentiableOn_evansVecXMinusS1`,
  `differentiableOn_evansFunctionS1`,
  `analyticOnNhd_evansFunctionS1`.
- **Translational zero mode & unconditional vanishing $D_{\mathrm{S1}}(\alpha, \kappa, 0) = 0$**:
  `translationalModeS1`, `evansVecXMinusS1_zero_eq`,
  `evansFunctionS1_zero`, `hasDerivAt_translationalModeS1_pos`,
  `translationalModeS1_jump`, `memLp_two_translationalModeS1`,
  `memLp_two_weighted_translationalModeS1_neg`,
  `memLp_two_weighted_translationalModeS1_pos`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2103.00756v1`):
- Section 5 (``, `lines 311–329`) and Section 5.2 (`lines 470–472`):
  `evansGeneratorS1Neg`, `translationalModeS1`,
  `memLp_two_weighted_translationalModeS1_neg`,
  `memLp_two_weighted_translationalModeS1_pos`.
- Section 5.3 (``, `lines 475–625`, ``):
  `evansModeNegS1`, `evansVecXMinusS1`,
  `evansFunctionS1`, `tendsto_shootingDetS1_atBot`,
  `analyticOnNhd_evansFunctionS1`, `evansFunctionS1_zero`.

## Formalization Notes

None in Section 5.3 (see `ContinuumModelAndWaveS1` and `AsymptoticSpectra` for Section 5.2 notes).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Interval Matrix Matrix.Norms.Operator Real

namespace Papers.arxiv_2103_00756

private theorem continuous_matrix_linfty {X : Type*} [TopologicalSpace X]
    {f : X → Matrix (Fin 3) (Fin 3) ℂ} (hf : ∀ i j, Continuous fun x ↦ f x i j) :
    @Continuous X (Matrix (Fin 3) (Fin 3) ℂ) _
      (Matrix.linftyOpTopologicalSpace (Fin 3) (Fin 3) ℂ) f := by
  rw [Matrix.linftyOpTopologicalSpace_eq]
  exact continuous_matrix hf

attribute [local instance] Matrix.linftyOpTopologicalSpace

private theorem linfty_opNorm_three_le_sum (M : Matrix (Fin 3) (Fin 3) ℂ) :
    ‖M‖ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖M i j‖ := by
  rw [Matrix.linfty_opNorm_def]
  have hsup : (Finset.univ.sup fun i : Fin 3 ↦ ∑ j : Fin 3, ‖M i j‖₊) ≤
      ∑ i' : Fin 3, ∑ j : Fin 3, ‖M i' j‖₊ :=
    Finset.sup_le fun i _ ↦ Finset.single_le_sum (f := fun i' : Fin 3 ↦ ∑ j : Fin 3, ‖M i' j‖₊)
      (fun _ _ ↦ by positivity) (Finset.mem_univ i)
  exact_mod_cast hsup

/-! ### 1. Smooth Negative-Half-Line Continuation and Evans ODE Generator for S1 -/

/-- Smooth global continuation $R_{1,-}(z) = g^{-1}(M - z s_1 / \kappa)$ of the negative-half-line
density profile of wave S1 across all $z \in \mathbb{R}$. -/
noncomputable def densityS1Neg (α κ z : ℝ) : ℝ :=
  departingAuxInv (departingConstS1 α κ - z * speedS1 α κ / κ)

theorem densityS1Neg_def (α κ z : ℝ) :
    densityS1Neg α κ z = departingAuxInv (departingConstS1 α κ - z * speedS1 α κ / κ) := by rfl

/-- Smooth global continuation $A_{1,-}(z) = s_1 \alpha (1 - 1 / R_{1,-}(z))$ of the
negative-half-line polarity profile of wave S1 across all $z \in \mathbb{R}$. -/
noncomputable def polarityS1Neg (α κ z : ℝ) : ℝ :=
  speedS1 α κ * α * (1 - 1 / densityS1Neg α κ z)

theorem polarityS1Neg_def (α κ z : ℝ) :
    polarityS1Neg α κ z = speedS1 α κ * α * (1 - 1 / densityS1Neg α κ z) := by rfl

/-- Every value of `densityS1Neg α κ z` lies strictly in $(0, 1)$. -/
theorem densityS1Neg_mem_Ioo (α κ z : ℝ) : densityS1Neg α κ z ∈ Set.Ioo 0 1 :=
  departingAuxInv_mem_Ioo _

theorem densityS1Neg_pos (α κ z : ℝ) : 0 < densityS1Neg α κ z := (densityS1Neg_mem_Ioo α κ z).1

theorem densityS1Neg_lt_one (α κ z : ℝ) : densityS1Neg α κ z < 1 := (densityS1Neg_mem_Ioo α κ z).2

theorem continuous_densityS1Neg (α κ : ℝ) : Continuous (densityS1Neg α κ) :=
  continuous_departingAuxInv.comp
    (continuous_const.sub ((continuous_id.mul continuous_const).div_const κ))

theorem densityS1Neg_zero {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    densityS1Neg α κ 0 = speedS1 α κ / (speedS1 α κ - 1) := by
  have hmem := speedS1_div_sub_one_mem_Ioo hα₀ hα₁ hκ
  rw [densityS1Neg_def, zero_mul, zero_div, sub_zero, departingConstS1_def,
    departingAuxInv_departingAux hmem.1 hmem.2]

/-- On $(-\infty, 0]$, `densityS1Neg` agrees identically with `densityS1`. -/
theorem densityS1Neg_eq_densityS1_of_le_zero {α κ z : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) (hz : z ≤ 0) :
    densityS1Neg α κ z = densityS1 α κ z := by
  rcases lt_or_eq_of_le hz with hlt | rfl
  · rw [densityS1_of_lt hlt, densityS1Neg_def]
  · rw [densityS1Neg_zero hα₀ hα₁ hκ, densityS1_zero]

/-- On $(-\infty, 0]$, `polarityS1Neg` agrees identically with `polarityS1`. -/
theorem polarityS1Neg_eq_polarityS1_of_le_zero {α κ z : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) (hz : z ≤ 0) :
    polarityS1Neg α κ z = polarityS1 α κ z := by
  rcases lt_or_eq_of_le hz with hlt | rfl
  · rw [polarityS1_of_lt hlt, polarityS1Neg_def, densityS1Neg_def]
  · have hs : speedS1 α κ ≠ 0 := (speedS1_neg hα₀ hα₁ hκ).ne
    have hs1 : speedS1 α κ - 1 ≠ 0 := by linarith [speedS1_neg hα₀ hα₁ hκ]
    rw [polarityS1Neg_def, densityS1Neg_zero hα₀ hα₁ hκ, polarityS1_zero]
    field_simp; ring

/-- Global derivative of `densityS1Neg`:
$R_{1,-}'(z) = (R_{1,-}(z)^2 / \kappa) (-s_1 R_{1,-}(z) + s_1)$ for $\kappa > 0$. -/
theorem hasDerivAt_densityS1Neg {α κ : ℝ} (hκ : 0 < κ) (z : ℝ) :
    HasDerivAt (densityS1Neg α κ)
      ((densityS1Neg α κ z) ^ 2 / κ * (-speedS1 α κ * densityS1Neg α κ z + speedS1 α κ)) z := by
  have hinner : HasDerivAt (fun u ↦ departingConstS1 α κ - u * speedS1 α κ / κ)
      (-speedS1 α κ / κ) z := by
    have hmul : HasDerivAt (fun u ↦ u * speedS1 α κ / κ) (speedS1 α κ / κ) z := by
      simpa using ((hasDerivAt_id z).mul_const (speedS1 α κ)).div_const κ
    convert (hasDerivAt_const z (departingConstS1 α κ)).sub hmul using 1; ring
  refine ((hasDerivAt_departingAuxInv _).comp z hinner).congr_deriv ?_
  have hκ_ne : κ ≠ 0 := hκ.ne'
  rw [← densityS1Neg_def α κ z]; field_simp; ring

/-- Global derivative of `polarityS1Neg`:
$A_{1,-}'(z) = (1 - \alpha)(1 - R_{1,-}(z))$ for $\alpha \in (0, 1)$ and $\kappa > 0$. -/
theorem hasDerivAt_polarityS1Neg {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) (z : ℝ) :
    HasDerivAt (polarityS1Neg α κ) ((1 - α) * (1 - densityS1Neg α κ z)) z := by
  have hy_ne : densityS1Neg α κ z ≠ 0 := (densityS1Neg_pos α κ z).ne'
  have hd := hasDerivAt_waveVelocity (s := speedS1 α κ * α) hy_ne (hasDerivAt_densityS1Neg hκ z)
  have heq : waveVelocity (speedS1 α κ * α) (densityS1Neg α κ) = polarityS1Neg α κ :=
    funext fun u ↦ by rw [waveVelocity_def, polarityS1Neg_def]
  rw [heq] at hd
  refine hd.congr_deriv ?_
  have hsq : (speedS1 α κ) ^ 2 = κ * (1 / α - 1) := speedS1_sq hα₀ hα₁ hκ
  have hα_ne : α ≠ 0 := hα₀.ne'
  have hκ_ne : κ ≠ 0 := hκ.ne'
  calc
    speedS1 α κ * α *
        ((densityS1Neg α κ z) ^ 2 / κ * (-speedS1 α κ * densityS1Neg α κ z + speedS1 α κ)) /
        (densityS1Neg α κ z) ^ 2
      = (speedS1 α κ) ^ 2 * α / κ * (1 - densityS1Neg α κ z) := by field_simp; ring
    _ = κ * (1 / α - 1) * α / κ * (1 - densityS1Neg α κ z) := by rw [hsq]
    _ = (1 - α) * (1 - densityS1Neg α κ z) := by field_simp

/-- Travelling-wave polarity ODE identity for `polarityS1Neg`:
$(1 - \alpha)(1 - R_{1,-}(z)) = 1 + ((A_{1,-}(z) - s_1) / s_1) R_{1,-}(z)$. -/
theorem polarityS1Neg_deriv_eq_travWave {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (z : ℝ) :
    (1 - α) * (1 - densityS1Neg α κ z) =
      1 + (polarityS1Neg α κ z - speedS1 α κ) / speedS1 α κ * densityS1Neg α κ z := by
  have hs : speedS1 α κ ≠ 0 := (speedS1_neg hα₀ hα₁ hκ).ne
  have hR : densityS1Neg α κ z ≠ 0 := (densityS1Neg_pos α κ z).ne'
  rw [polarityS1Neg_def]; field_simp; ring

/-- On $z < 0$, `deriv (densityS1Neg α κ) z = deriv (densityS1 α κ) z`. -/
theorem deriv_densityS1Neg_eq_of_lt_zero {α κ z : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hz : z < 0) :
    deriv (densityS1Neg α κ) z = deriv (densityS1 α κ) z := by
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [Iio_mem_nhds hz] with u (hu : u < 0)
  exact densityS1Neg_eq_densityS1_of_le_zero hα₀ hα₁ hκ hu.le

/-- On $z < 0$, `deriv (polarityS1Neg α κ) z = deriv (polarityS1 α κ) z`. -/
theorem deriv_polarityS1Neg_eq_of_lt_zero {α κ z : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hz : z < 0) :
    deriv (polarityS1Neg α κ) z = deriv (polarityS1 α κ) z := by
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [Iio_mem_nhds hz] with u (hu : u < 0)
  exact polarityS1Neg_eq_polarityS1_of_le_zero hα₀ hα₁ hκ hu.le

/-- Uniform lower bound $s_1 / (s_1 - 1) \le R_{1,-}(z)$ for all $z \le 0$. -/
theorem speedS1_div_sub_one_le_densityS1Neg {α κ z : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) (hz : z ≤ 0) :
    speedS1 α κ / (speedS1 α κ - 1) ≤ densityS1Neg α κ z := by
  rw [densityS1Neg_eq_densityS1_of_le_zero hα₀ hα₁ hκ hz]
  exact (densityS1_mem_Icc hα₀ hα₁ hκ z).1

/-- Global exponential upper bound on $1 - R_{1,-}(z)$:
$0 < 1 - R_{1,-}(z) \le e^{M - 1} e^{(-s_1 / \kappa) z}$ for all $z \in \mathbb{R}$. -/
theorem one_sub_densityS1Neg_le_exp (α κ z : ℝ) :
    0 < 1 - densityS1Neg α κ z ∧
      1 - densityS1Neg α κ z ≤
        Real.exp (departingConstS1 α κ - 1) * Real.exp ((-speedS1 α κ / κ) * z) := by
  set y := densityS1Neg α κ z
  have hy0 : 0 < y := densityS1Neg_pos α κ z
  have hy1 : y < 1 := densityS1Neg_lt_one α κ z
  refine ⟨sub_pos.mpr hy1, ?_⟩
  have hg : departingAux y = departingConstS1 α κ - z * speedS1 α κ / κ := by
    rw [show y = densityS1Neg α κ z from rfl, densityS1Neg_def, departingAux_departingAuxInv]
  rw [departingAux_def] at hg
  have hpos : 0 < 1 / y - 1 := sub_pos.mpr ((one_lt_div hy0).mpr hy1)
  have hlog : Real.log (1 / y - 1) = departingConstS1 α κ - 1 / y + (-speedS1 α κ / κ) * z := by
    have : z * speedS1 α κ / κ = -((-speedS1 α κ / κ) * z) := by ring
    linarith
  have hexp := congrArg Real.exp hlog
  rw [Real.exp_log hpos, Real.exp_add] at hexp
  have h1y : 1 < 1 / y := (one_lt_div hy0).mpr hy1
  have hexp_le : Real.exp (departingConstS1 α κ - 1 / y) ≤ Real.exp (departingConstS1 α κ - 1) :=
    Real.exp_le_exp.mpr (by linarith)
  have hdiv : 1 / y - 1 = (1 - y) / y := by have := hy0.ne'; field_simp
  rw [hdiv, div_eq_iff hy0.ne'] at hexp
  calc
    1 - y = Real.exp (departingConstS1 α κ - 1 / y) * Real.exp ((-speedS1 α κ / κ) * z) * y := hexp
    _ ≤ Real.exp (departingConstS1 α κ - 1 / y) * Real.exp ((-speedS1 α κ / κ) * z) * 1 :=
        mul_le_mul_of_nonneg_left hy1.le (by positivity)
    _ = Real.exp (departingConstS1 α κ - 1 / y) * Real.exp ((-speedS1 α κ / κ) * z) := mul_one _
    _ ≤ Real.exp (departingConstS1 α κ - 1) * Real.exp ((-speedS1 α κ / κ) * z) :=
        mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le

/-- Smooth negative-half-line Evans ODE generator $A_{\mathrm{S1},-}(z, \zeta)$ (`\eqref{final_A}`
for $z < 0$, where $M'(A_1(z)) = 0$, $R = R_{1,-}(z)$, $R' = (R^2 / \kappa)(-s_1 R + s_1)$, and
$A' = (1 - \alpha)(1 - R)$). -/
noncomputable def evansGeneratorS1Neg (α κ : ℝ) (ζ : ℂ) (z : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let s := speedS1 α κ
  let R := densityS1Neg α κ z
  let R' := R ^ 2 / κ * (-s * R + s)
  let A' := (1 - α) * (1 - R)
  Matrix.of ![
    ![((3 * R' / R : ℝ) : ℂ), ((-R ^ 3 / κ : ℝ) : ℂ), 0],
    ![(((2 * R' * s : ℝ) : ℂ) - (R : ℂ) ^ 2 * ζ) / (R : ℂ) ^ 3,
      ((-R' / R - R * s / κ : ℝ) : ℂ), 0],
    ![0, (((A' - 1) * R / s : ℝ) : ℂ), (R : ℂ) * (ζ + 1) / (s : ℂ)] ]

theorem evansGeneratorS1Neg_def (α κ : ℝ) (ζ : ℂ) (z : ℝ) :
    evansGeneratorS1Neg α κ ζ z =
      let s := speedS1 α κ
      let R := densityS1Neg α κ z
      let R' := R ^ 2 / κ * (-s * R + s)
      let A' := (1 - α) * (1 - R)
      Matrix.of ![
        ![((3 * R' / R : ℝ) : ℂ), ((-R ^ 3 / κ : ℝ) : ℂ), 0],
        ![(((2 * R' * s : ℝ) : ℂ) - (R : ℂ) ^ 2 * ζ) / (R : ℂ) ^ 3,
          ((-R' / R - R * s / κ : ℝ) : ℂ), 0],
        ![0, (((A' - 1) * R / s : ℝ) : ℂ), (R : ℂ) * (ζ + 1) / (s : ℂ)] ] := by rfl

/-- Joint continuity of `(ζ, z) ↦ evansGeneratorS1Neg α κ ζ z` on $\mathbb{C} \times \mathbb{R}$. -/
theorem continuous_evansGeneratorS1Neg_uncurry (α κ : ℝ) :
    Continuous (fun p : ℂ × ℝ ↦ evansGeneratorS1Neg α κ p.1 p.2) := by
  refine continuous_matrix_linfty fun i j ↦ ?_
  have hR : Continuous (fun p : ℂ × ℝ ↦ densityS1Neg α κ p.2) :=
    (continuous_densityS1Neg α κ).comp continuous_snd
  have hRc : Continuous (fun p : ℂ × ℝ ↦ (densityS1Neg α κ p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp hR
  have hR_ne : ∀ p : ℂ × ℝ, ((densityS1Neg α κ p.2 : ℝ) : ℂ) ^ 3 ≠ 0 := fun p ↦
    pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (densityS1Neg_pos α κ p.2).ne')
  have hR_real_ne : ∀ p : ℂ × ℝ, densityS1Neg α κ p.2 ≠ 0 := fun p ↦
    (densityS1Neg_pos α κ p.2).ne'
  have hR' : Continuous (fun p : ℂ × ℝ ↦
      (densityS1Neg α κ p.2) ^ 2 / κ * (-speedS1 α κ * densityS1Neg α κ p.2 + speedS1 α κ)) :=
    ((hR.pow 2).div_const κ).mul ((continuous_const.mul hR).add continuous_const)
  have hA' : Continuous (fun p : ℂ × ℝ ↦ (1 - α) * (1 - densityS1Neg α κ p.2)) :=
    continuous_const.mul (continuous_const.sub hR)
  fin_cases i <;> fin_cases j <;> simp only [evansGeneratorS1Neg_def, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · exact Complex.continuous_ofReal.comp ((continuous_const.mul hR').div hR hR_real_ne)
  · exact Complex.continuous_ofReal.comp ((hR.pow 3).neg.div_const κ)
  · exact continuous_const
  · exact ((Complex.continuous_ofReal.comp ((continuous_const.mul hR').mul continuous_const)).sub
      ((hRc.pow 2).mul continuous_fst)).div (hRc.pow 3) hR_ne
  · exact Complex.continuous_ofReal.comp
      ((hR'.neg.div hR hR_real_ne).sub ((hR.mul continuous_const).div_const κ))
  · exact continuous_const
  · exact continuous_const
  · exact Complex.continuous_ofReal.comp
      (((hA'.sub continuous_const).mul hR).div_const (speedS1 α κ))
  · exact (hRc.mul (continuous_fst.add continuous_const)).div_const (speedS1 α κ : ℂ)

/-- Spatial continuity of `evansGeneratorS1Neg α κ ζ` on $\mathbb{R}$. -/
theorem continuous_evansGeneratorS1Neg (α κ : ℝ) (ζ : ℂ) :
    Continuous (evansGeneratorS1Neg α κ ζ) := by
  refine continuous_matrix_linfty fun i j ↦ ?_
  have hcomp : (fun z : ℝ ↦ evansGeneratorS1Neg α κ ζ z i j) =
      (fun p : ℂ × ℝ ↦ evansGeneratorS1Neg α κ p.1 p.2 i j) ∘ (fun z : ℝ ↦ (ζ, z)) := rfl
  rw [hcomp]
  let t0 := (inferInstance : TopologicalSpace (Matrix (Fin 3) (Fin 3) ℂ))
  have hentry : @Continuous (ℂ × ℝ) ℂ _ _
      (fun p : ℂ × ℝ ↦ evansGeneratorS1Neg α κ p.1 p.2 i j) := by
    have hmat : @Continuous (ℂ × ℝ) (Matrix (Fin 3) (Fin 3) ℂ) _ t0
        (fun p : ℂ × ℝ ↦ evansGeneratorS1Neg α κ p.1 p.2) := by
      simpa [t0, Matrix.linftyOpTopologicalSpace_eq] using
        continuous_evansGeneratorS1Neg_uncurry α κ
    exact (continuous_apply j).comp ((continuous_apply i).comp hmat)
  exact hentry.comp (continuous_const.prodMk continuous_id)

/-- Spectral $\zeta$-derivative matrix $\partial_\zeta A_{\mathrm{S1},-}(z, \zeta)$. -/
noncomputable def evansGeneratorS1NegDeriv (α κ z : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![
    ![0, 0, 0],
    ![-1 / (densityS1Neg α κ z : ℂ), 0, 0],
    ![0, 0, (densityS1Neg α κ z : ℂ) / (speedS1 α κ : ℂ)] ]

private theorem hasFDerivAt_evansGeneratorS1Neg_zeta (α κ : ℝ) (ζ : ℂ) (z : ℝ) :
    HasFDerivAt (fun w ↦ evansGeneratorS1Neg α κ w z)
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (evansGeneratorS1NegDeriv α κ z)) ζ := by
  have hR_ne : (densityS1Neg α κ z : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (densityS1Neg_pos α κ z).ne'
  have hlin : ∀ w : ℂ, evansGeneratorS1Neg α κ w z =
      evansGeneratorS1Neg α κ 0 z + w • evansGeneratorS1NegDeriv α κ z := by
    intro w; ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, evansGeneratorS1Neg_def,
      evansGeneratorS1Neg_def, evansGeneratorS1NegDeriv]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
    · ring
    · ring
    · ring
    · field_simp [hR_ne]; ring
    · ring
    · ring
    · ring
    · ring
    · by_cases hs0 : (speedS1 α κ : ℂ) = 0
      · rw [hs0]; simp
      · field_simp [hs0]; ring
  have hf : HasFDerivAt (fun w : ℂ ↦ evansGeneratorS1Neg α κ 0 z +
      w • evansGeneratorS1NegDeriv α κ z)
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (evansGeneratorS1NegDeriv α κ z)) ζ := by
    simpa using (hasFDerivAt_id ζ).smul_const (evansGeneratorS1NegDeriv α κ z)
      |>.const_add (evansGeneratorS1Neg α κ 0 z)
  exact hf.congr_of_eventuallyEq (Eventually.of_forall hlin)

/-- Complex differentiability of `ζ ↦ evansGeneratorS1Neg α κ ζ z`. -/
theorem differentiableAt_evansGeneratorS1Neg_zeta (α κ : ℝ) (ζ : ℂ) (z : ℝ) :
    DifferentiableAt ℂ (fun w ↦ evansGeneratorS1Neg α κ w z) ζ :=
  (hasFDerivAt_evansGeneratorS1Neg_zeta α κ ζ z).differentiableAt

theorem deriv_evansGeneratorS1Neg_zeta (α κ : ℝ) (ζ : ℂ) (z : ℝ) :
    deriv (fun w ↦ evansGeneratorS1Neg α κ w z) ζ = evansGeneratorS1NegDeriv α κ z := by
  simpa using (hasFDerivAt_evansGeneratorS1Neg_zeta α κ ζ z).hasDerivAt.deriv

/-- Joint continuity of `(ζ, z) ↦ deriv (fun w ↦ evansGeneratorS1Neg α κ w z) ζ`. -/
theorem continuous_deriv_evansGeneratorS1Neg_zeta (α κ : ℝ) :
    Continuous (fun p : ℂ × ℝ ↦ deriv (fun w ↦ evansGeneratorS1Neg α κ w p.2) p.1) := by
  rw [funext fun p : ℂ × ℝ ↦ deriv_evansGeneratorS1Neg_zeta α κ p.1 p.2]
  refine continuous_matrix_linfty fun i j ↦ ?_
  have hR : Continuous (fun p : ℂ × ℝ ↦ (densityS1Neg α κ p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_densityS1Neg α κ).comp continuous_snd)
  have hR_ne : ∀ p : ℂ × ℝ, (densityS1Neg α κ p.2 : ℂ) ≠ 0 := fun p ↦
    Complex.ofReal_ne_zero.mpr (densityS1Neg_pos α κ p.2).ne'
  fin_cases i <;> fin_cases j <;>
    simp only [evansGeneratorS1NegDeriv, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const.div hR hR_ne
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact hR.div_const _

/-- Locally uniform exponential tail bound for `evansGeneratorS1Neg`: for $\alpha \in (0, 1)$,
$\kappa > 0$, and any $\zeta_0 \in \mathbb{C}$, on `Metric.ball ζ₀ 1` there exists $C_R \ge 0$ such
that $\|A_{\mathrm{S1},-}(z, \zeta) - A^-(s_1, \kappa, \zeta)\| \le C_R e^{(-s_1 / \kappa) z}$ for
all $\zeta \in B(\zeta_0, 1)$ and $z \le 0$. -/
theorem exists_ball_tail_bound_evansGeneratorS1Neg {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) (ζ₀ : ℂ) :
    ∃ C_R ≥ 0, ∀ ζ ∈ Metric.ball ζ₀ 1, ∀ z ≤ 0,
      ‖evansGeneratorS1Neg α κ ζ z - asymptoticMatrixMinus (speedS1 α κ) κ ζ‖ ≤
        C_R * Real.exp ((-speedS1 α κ / κ) * z) := by
  set s := speedS1 α κ
  have hs : s < 0 := speedS1_neg hα₀ hα₁ hκ
  set r₀ : ℝ := s / (s - 1)
  have hr₀_mem : r₀ ∈ Set.Ioo 0 1 := speedS1_div_sub_one_mem_Ioo hα₀ hα₁ hκ
  have hr₀_pos : 0 < r₀ := hr₀_mem.1
  set E₀ : ℝ := Real.exp (departingConstS1 α κ - 1)
  set Z_max : ℝ := ‖ζ₀‖ + 1
  set K : ℝ := (3 * (-s) / κ + 3 / κ + (2 * s ^ 2 / (κ * r₀ ^ 2) + Z_max / r₀) +
    2 * (-s) / κ + ((1 - α) / (-s) + 1 / (-s)) + (Z_max + 1) / (-s)) * E₀
  have hK_nn : 0 ≤ K := by
    dsimp [K, E₀, Z_max]
    have : 0 < -s := neg_pos.mpr hs
    have : 0 < 1 - α := sub_pos.mpr hα₁
    positivity
  refine ⟨K, hK_nn, fun ζ hζ z hz ↦ ?_⟩
  have hζ_le : ‖ζ‖ ≤ Z_max := by
    have hd : ‖ζ - ζ₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hζ
    have htri := norm_le_norm_sub_add ζ ζ₀
    dsimp [Z_max]; linarith
  set R := densityS1Neg α κ z
  have hR_lb : r₀ ≤ R := speedS1_div_sub_one_le_densityS1Neg hα₀ hα₁ hκ hz
  have hR_pos : 0 < R := hr₀_pos.trans_le hR_lb
  have hR_lt1 : R < 1 := densityS1Neg_lt_one α κ z
  obtain ⟨hδ_pos, hδ_le⟩ := one_sub_densityS1Neg_le_exp α κ z
  set δ : ℝ := 1 - R
  set D := evansGeneratorS1Neg α κ ζ z - asymptoticMatrixMinus s κ ζ
  have h00 : ‖D 0 0‖ ≤ (3 * (-s) / κ) * δ := by
    have heq : D 0 0 = ((3 * (R ^ 2 / κ * (-s * R + s)) / R : ℝ) : ℂ) := by
      simp [D, evansGeneratorS1Neg_def, asymptoticMatrixMinus_def, s, R]
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    have hval : 3 * (R ^ 2 / κ * (-s * R + s)) / R = -(3 * (-s) / κ * R * δ) := by
      dsimp [δ]; have := hR_pos.ne'; have := hκ.ne'; field_simp; ring
    rw [hval, abs_neg, abs_of_nonneg (by have : 0 < -s := neg_pos.mpr hs; positivity)]
    nlinarith [show 0 ≤ 3 * (-s) / κ * δ by have : 0 < -s := neg_pos.mpr hs; positivity]
  have h01 : ‖D 0 1‖ ≤ (3 / κ) * δ := by
    have heq : D 0 1 = ((-R ^ 3 / κ : ℝ) : ℂ) - (-1 / (κ : ℂ)) := by
      simp [D, evansGeneratorS1Neg_def, asymptoticMatrixMinus_def, R]
    have hreal : ((-R ^ 3 / κ : ℝ) : ℂ) - (-1 / (κ : ℂ)) =
        (((1 + R + R ^ 2) / κ * δ : ℝ) : ℂ) := by
      dsimp [δ]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hκ.ne']; ring
    rw [heq, hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : (1 + R + R ^ 2) / κ ≤ 3 / κ := div_le_div_of_nonneg_right (by nlinarith) hκ.le
    exact mul_le_mul_of_nonneg_right this hδ_pos.le
  have h02 : ‖D 0 2‖ = 0 := by simp [D, evansGeneratorS1Neg_def, asymptoticMatrixMinus_def]
  have h10 : ‖D 1 0‖ ≤ (2 * s ^ 2 / (κ * r₀ ^ 2) + Z_max / r₀) * δ := by
    have heq : D 1 0 =
        (((2 * (R ^ 2 / κ * (-s * R + s)) * s : ℝ) : ℂ) - (R : ℂ) ^ 2 * ζ) / (R : ℂ) ^ 3 -
          (-ζ) := by simp [D, evansGeneratorS1Neg_def, asymptoticMatrixMinus_def, s, R]
    have hsplit : (((2 * (R ^ 2 / κ * (-s * R + s)) * s : ℝ) : ℂ) - (R : ℂ) ^ 2 * ζ) /
          (R : ℂ) ^ 3 - (-ζ) =
        (((2 * s ^ 2 / (κ * R) * δ : ℝ) : ℂ)) + ((-(δ / R) : ℝ) : ℂ) * ζ := by
      dsimp [δ]
      have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
      have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
      push_cast; field_simp [hRc, hκc]; ring
    rw [heq, hsplit]
    have ht1 : ‖(((2 * s ^ 2 / (κ * R) * δ : ℝ) : ℂ))‖ ≤ (2 * s ^ 2 / (κ * r₀ ^ 2)) * δ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hRr : r₀ ^ 2 ≤ R := by
        rw [sq]
        exact (mul_le_of_le_one_right hr₀_pos.le hr₀_mem.2.le).trans hR_lb
      have hd_le : 2 * s ^ 2 / (κ * R) ≤ 2 * s ^ 2 / (κ * r₀ ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hRr hκ.le)
      exact mul_le_mul_of_nonneg_right hd_le hδ_pos.le
    have ht2 : ‖((-(δ / R) : ℝ) : ℂ) * ζ‖ ≤ (Z_max / r₀) * δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      have h1 : δ / R ≤ δ / r₀ := div_le_div_of_nonneg_left hδ_pos.le hr₀_pos hR_lb
      calc
        (δ / R) * ‖ζ‖ ≤ (δ / r₀) * Z_max := mul_le_mul h1 hζ_le (norm_nonneg _) (by positivity)
        _ = (Z_max / r₀) * δ := by ring
    exact (norm_add_le _ _).trans (by linarith)
  have h11 : ‖D 1 1‖ ≤ (2 * (-s) / κ) * δ := by
    have heq : D 1 1 =
        ((-(R ^ 2 / κ * (-s * R + s)) / R - R * s / κ : ℝ) : ℂ) - (-(s : ℂ) / (κ : ℂ)) := by
      simp [D, evansGeneratorS1Neg_def, asymptoticMatrixMinus_def, s, R]
    have hreal : ((-(R ^ 2 / κ * (-s * R + s)) / R - R * s / κ : ℝ) : ℂ) - (-(s : ℂ) / (κ : ℂ)) =
        (((-s) / κ * (R - 1) * δ : ℝ) : ℂ) := by
      dsimp [δ]
      have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
      have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
      push_cast; field_simp [hRc, hκc]; ring
    rw [heq, hreal, Complex.norm_real, Real.norm_eq_abs]
    have hns : 0 < -s := neg_pos.mpr hs
    rw [show (-s) / κ * (R - 1) * δ = -((-s) / κ * (1 - R) * δ) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg (div_nonneg hns.le hκ.le) (by linarith)) hδ_pos.le)]
    calc
      (-s) / κ * (1 - R) * δ ≤ (-s) / κ * 2 * δ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hns.le hκ.le)) hδ_pos.le
      _ = (2 * (-s) / κ) * δ := by ring
  have h12 : ‖D 1 2‖ = 0 := by simp [D, evansGeneratorS1Neg_def, asymptoticMatrixMinus_def]
  have h20 : ‖D 2 0‖ = 0 := by simp [D, evansGeneratorS1Neg_def, asymptoticMatrixMinus_def]
  have h21 : ‖D 2 1‖ ≤ ((1 - α) / (-s) + 1 / (-s)) * δ := by
    have heq : D 2 1 = (((((1 - α) * (1 - R) - 1) * R / s : ℝ) : ℂ)) - (-1 / (s : ℂ)) := by
      simp [D, evansGeneratorS1Neg_def, asymptoticMatrixMinus_def, s, R]
    have hreal : (((((1 - α) * (1 - R) - 1) * R / s : ℝ) : ℂ)) - (-1 / (s : ℂ)) =
        ((((1 - α) * R * δ + δ) / s : ℝ) : ℂ) := by
      dsimp [δ]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hs.ne]; ring
    rw [heq, hreal, Complex.norm_real, Real.norm_eq_abs]
    have h1mα : 0 < 1 - α := sub_pos.mpr hα₁
    rw [abs_div, abs_of_nonneg (by positivity), abs_of_neg hs]
    have hle_num : (1 - α) * R * δ + δ ≤ ((1 - α) + 1) * δ := by
      have hmul_δ : (1 - α) * R * δ ≤ (1 - α) * δ := by
        simpa using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hR_lt1.le h1mα.le) hδ_pos.le
      linarith
    calc
      ((1 - α) * R * δ + δ) / (-s) ≤ (((1 - α) + 1) * δ) / (-s) :=
        div_le_div_of_nonneg_right hle_num (by linarith)
      _ = ((1 - α) / (-s) + 1 / (-s)) * δ := by ring
  have h22 : ‖D 2 2‖ ≤ ((Z_max + 1) / (-s)) * δ := by
    have heq : D 2 2 = (R : ℂ) * (ζ + 1) / (s : ℂ) - (ζ + 1) / (s : ℂ) := by
      simp [D, evansGeneratorS1Neg_def, asymptoticMatrixMinus_def, s, R]
    have halg : (R : ℂ) * (ζ + 1) / (s : ℂ) - (ζ + 1) / (s : ℂ) =
        -((δ : ℂ) / (s : ℂ)) * (ζ + 1) := by
      dsimp [δ]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hs.ne]; ring
    rw [heq, halg, norm_mul, norm_neg, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ_pos, abs_of_neg hs]
    have hζ1 : ‖ζ + 1‖ ≤ Z_max + 1 := (norm_add_le ζ 1).trans (by rw [norm_one]; linarith)
    calc
      (δ / (-s)) * ‖ζ + 1‖ ≤ (δ / (-s)) * (Z_max + 1) :=
        mul_le_mul_of_nonneg_left hζ1 (div_nonneg hδ_pos.le (by linarith))
      _ = ((Z_max + 1) / (-s)) * δ := by ring
  have hsum := linfty_opNorm_three_le_sum D
  rw [Fin.sum_univ_three] at hsum
  simp only [Fin.sum_univ_three] at hsum
  have htot : ‖D‖ ≤ ((3 * (-s) / κ + 3 / κ + (2 * s ^ 2 / (κ * r₀ ^ 2) + Z_max / r₀) +
      2 * (-s) / κ + ((1 - α) / (-s) + 1 / (-s)) + (Z_max + 1) / (-s))) * δ := by
    linarith [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  calc
    ‖D‖ ≤ ((3 * (-s) / κ + 3 / κ + (2 * s ^ 2 / (κ * r₀ ^ 2) + Z_max / r₀) +
          2 * (-s) / κ + ((1 - α) / (-s) + 1 / (-s)) + (Z_max + 1) / (-s))) * δ := htot
    _ ≤ ((3 * (-s) / κ + 3 / κ + (2 * s ^ 2 / (κ * r₀ ^ 2) + Z_max / r₀) +
          2 * (-s) / κ + ((1 - α) / (-s) + 1 / (-s)) + (Z_max + 1) / (-s))) *
          (E₀ * Real.exp ((-s / κ) * z)) := by
        refine mul_le_mul_of_nonneg_left hδ_le ?_
        have : 0 < -s := neg_pos.mpr hs
        have : 0 < 1 - α := sub_pos.mpr hα₁
        positivity
    _ = K * Real.exp ((-s / κ) * z) := by dsimp [K]; ring

/-! ### 2. Negative-Half-Line Jost Eigenmode and Genuine Evans Function for S1 -/

/-- Exact agreement between `asymptoticEigvecS1` (`main.tex` lines 598–607) and
`asymptoticEigenvectorMinus` for $s < 0$ and $\kappa > 0$. -/
theorem asymptoticEigvecS1_eq_asymptoticEigenvectorMinus {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ)
    (ζ : ℂ) :
    asymptoticEigvecS1 s κ ζ = asymptoticEigenvectorMinus s κ ζ := by
  rw [asymptoticEigvecS1_eq_nonsingular hs hκ ζ, asymptoticEigenvectorMinus_def]
  ext i
  fin_cases i
  · rfl
  · rfl
  · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    by_cases h0 : ζ + 1 - (s : ℂ) * spatialEigMinus2 s κ ζ = 0
    · have h0' : (s : ℂ) * spatialEigMinus2 s κ ζ - (ζ + 1) = 0 := by linear_combination -h0
      rw [h0, h0']; simp
    · have h0' : (s : ℂ) * spatialEigMinus2 s κ ζ - (ζ + 1) ≠ 0 :=
        fun h ↦ h0 (by linear_combination -h)
      field_simp [h0, h0']; ring

/-- Negative-half-line Levinson–Jost eigenmode $X^-_{\mathrm{S1}}(z, \zeta)$ of the linearised S1
system propagating the unstable $\mu_2^-(\zeta)$-eigenvector $v_2(\zeta)$ from $z = -\infty$. -/
noncomputable def evansModeNegS1 (α κ : ℝ) (ζ : ℂ) (z : ℝ) : Fin 3 → ℂ :=
  jostModeNeg (evansGeneratorS1Neg α κ ζ) (spatialEigMinus2 (speedS1 α κ) κ ζ)
    (asymptoticEigvecS1 (speedS1 α κ) κ ζ) z

theorem evansModeNegS1_def (α κ : ℝ) (ζ : ℂ) (z : ℝ) :
    evansModeNegS1 α κ ζ z =
      jostModeNeg (evansGeneratorS1Neg α κ ζ) (spatialEigMinus2 (speedS1 α κ) κ ζ)
        (asymptoticEigvecS1 (speedS1 α κ) κ ζ) z := by rfl

/-- Terminal Jost vector $X^-_{\mathrm{S1}}(0, \zeta)$ at the threshold interface $z = 0^-$. -/
noncomputable def evansVecXMinusS1 (α κ : ℝ) (ζ : ℂ) : Fin 3 → ℂ :=
  evansModeNegS1 α κ ζ 0

theorem evansVecXMinusS1_def (α κ : ℝ) (ζ : ℂ) :
    evansVecXMinusS1 α κ ζ = evansModeNegS1 α κ ζ 0 := by rfl

/-- Genuine Evans function $D_{\mathrm{S1}}(\alpha, \kappa, \zeta) = \det [X^-(0, \zeta),
X^+(0, \zeta), Y^+(0, \zeta)]$ (`\eqref{equ_evans}`) for the S1 wave. -/
noncomputable def evansFunctionS1 (α κ : ℝ) (ζ : ℂ) : ℂ :=
  Matrix.det (Matrix.of
    ![evansVecXMinusS1 α κ ζ,
      evansVecXPlusS1 α (speedS1 α κ) κ,
      evansVecYPlusS1 (speedS1 α κ) κ ζ])ᵀ

theorem evansFunctionS1_def (α κ : ℝ) (ζ : ℂ) :
    evansFunctionS1 α κ ζ =
      Matrix.det (Matrix.of
        ![evansVecXMinusS1 α κ ζ,
          evansVecXPlusS1 α (speedS1 α κ) κ,
          evansVecYPlusS1 (speedS1 α κ) κ ζ])ᵀ := by rfl

/-- `evansModeNegS1 α κ ζ` solves $Y'(z) = A_{\mathrm{S1},-}(z, \zeta) *ᵥ Y(z)$ on $\mathbb{R}$. -/
theorem hasDerivAt_evansModeNegS1 (α κ : ℝ) (ζ : ℂ) (z : ℝ) :
    HasDerivAt (evansModeNegS1 α κ ζ)
      (evansGeneratorS1Neg α κ ζ z *ᵥ evansModeNegS1 α κ ζ z) z :=
  hasDerivAt_jostModeNeg (continuous_evansGeneratorS1Neg α κ ζ) _ _ z

/-- Exact upstream asymptotic limit $e^{-\mu_2^-(\zeta) z} X^-_{\mathrm{S1}}(z, \zeta) \to
v_2(\zeta)$ as $z \to -\infty$. -/
theorem tendsto_exp_neg_smul_evansModeNegS1_atBot {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) {ζ : ℂ} (hζ : ζ ∈ evansDomain (speedS1 α κ) κ) :
    Tendsto (fun z : ℝ ↦
      Complex.exp (-spatialEigMinus2 (speedS1 α κ) κ ζ * (z : ℂ)) • evansModeNegS1 α κ ζ z)
      atBot (𝓝 (asymptoticEigvecS1 (speedS1 α κ) κ ζ)) := by
  have hs : speedS1 α κ < 0 := speedS1_neg hα₀ hα₁ hκ
  obtain ⟨C_R, hCR, htail⟩ := exists_ball_tail_bound_evansGeneratorS1Neg hα₀ hα₁ hκ ζ
  exact tendsto_exp_neg_smul_jostModeNeg_atBot
    (continuous_evansGeneratorS1Neg α κ ζ)
    (cubic_asymptoticMatrixMinus_eq_zero hκ.ne' hs.ne ζ)
    (mem_evansDomain_iff.mp hζ)
    (asymptoticMatrixMinus_mulVec_asymptoticEigvecS1 hs hκ hζ)
    hCR (div_pos (neg_pos.mpr hs) hκ)
    (htail ζ (Metric.mem_ball_self zero_lt_one))

/-- For $\alpha \in (0, 1)$, $\kappa > 0$, and $\zeta \in \mathrm{evansDomain}(s_1, \kappa)$,
`evansVecXMinusS1 α κ ζ` is nonzero. -/
theorem evansVecXMinusS1_ne_zero {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) {ζ : ℂ}
    (hζ : ζ ∈ evansDomain (speedS1 α κ) κ) :
    evansVecXMinusS1 α κ ζ ≠ 0 := by
  intro h0
  have hmode0 : ∀ z : ℝ, evansModeNegS1 α κ ζ z = 0 := fun z ↦ by
    rw [evansModeNegS1_def, jostModeNeg_def]
    have hterm : jostTerminalVal (evansGeneratorS1Neg α κ ζ)
        (spatialEigMinus2 (speedS1 α κ) κ ζ) (asymptoticEigvecS1 (speedS1 α κ) κ ζ) = 0 := by
      rw [← jostModeNeg_zero (continuous_evansGeneratorS1Neg α κ ζ), ← evansModeNegS1_def,
        ← evansVecXMinusS1_def]
      exact h0
    rw [hterm, Matrix.mulVec_zero]
  have htend := tendsto_exp_neg_smul_evansModeNegS1_atBot hα₀ hα₁ hκ hζ
  simp only [hmode0, smul_zero] at htend
  have hv1 := congrFun (tendsto_nhds_unique htend tendsto_const_nhds) 1
  rw [asymptoticEigvecS1_eq_nonsingular (speedS1_neg hα₀ hα₁ hκ) hκ ζ] at hv1
  exact one_ne_zero hv1

/-- Uniform exponential decay of `evansModeNegS1 α κ ζ` on $(-\infty, 0]$ at rate
$\mathrm{Re}(\mu_2^-(\zeta)) > 0$. -/
theorem exists_exp_decay_evansModeNegS1 {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    {ζ : ℂ} (hζ : ζ ∈ evansDomain (speedS1 α κ) κ) :
    ∃ M ≥ 0, ∀ z ≤ 0,
      ‖evansModeNegS1 α κ ζ z‖ ≤
        M * Real.exp ((spatialEigMinus2 (speedS1 α κ) κ ζ).re * z) := by
  set μ₂ := spatialEigMinus2 (speedS1 α κ) κ ζ
  set v₂ := asymptoticEigvecS1 (speedS1 α κ) κ ζ
  have htend := tendsto_exp_neg_smul_evansModeNegS1_atBot hα₀ hα₁ hκ hζ
  obtain ⟨Z₁, hZ₁⟩ := eventually_atBot.mp
    ((tendsto_iff_norm_sub_tendsto_zero.mp htend).eventually (gt_mem_nhds zero_lt_one))
  let F : ℝ → ℝ := fun z ↦ Real.exp (-μ₂.re * z) * ‖evansModeNegS1 α κ ζ z‖
  have hF_cont : Continuous F :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_iff_continuousAt.mpr fun z ↦
        (hasDerivAt_evansModeNegS1 α κ ζ z).continuousAt).norm
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF_cont.continuousOn (s := Set.Icc (min Z₁ 0) 0))
  let M : ℝ := max (max B 0) (‖v₂‖ + 1)
  refine ⟨M, (le_max_right B 0).trans (le_max_left _ _), fun z hz0 ↦ ?_⟩
  have hnorm_F : F z ≤ M := by
    rcases le_total z (min Z₁ 0) with hzZ | hzZ
    · have h1 := hZ₁ z (hzZ.trans (min_le_left _ _))
      have htri := norm_le_norm_sub_add (Complex.exp (-μ₂ * (z : ℂ)) • evansModeNegS1 α κ ζ z) v₂
      have hF_eq : F z = ‖Complex.exp (-μ₂ * (z : ℂ)) • evansModeNegS1 α κ ζ z‖ := by
        dsimp [F]; rw [norm_smul, Complex.norm_exp, show (-μ₂ * (z : ℂ)).re = -μ₂.re * z by simp]
      rw [hF_eq]
      exact (by linarith : ‖Complex.exp (-μ₂ * (z : ℂ)) • evansModeNegS1 α κ ζ z‖ ≤ ‖v₂‖ + 1).trans
        (le_max_right _ _)
    · have hBz := hB z ⟨hzZ, hz0⟩
      rw [Real.norm_of_nonneg (by dsimp [F]; positivity)] at hBz
      exact (hBz.trans (le_max_left B 0)).trans (le_max_left _ _)
  have hmul := mul_le_mul_of_nonneg_right hnorm_F (Real.exp_pos (μ₂.re * z)).le
  have hcancel : F z * Real.exp (μ₂.re * z) = ‖evansModeNegS1 α κ ζ z‖ := by
    dsimp [F]
    rw [mul_comm (Real.exp (-μ₂.re * z)), mul_assoc, ← Real.exp_add,
      show -μ₂.re * z + μ₂.re * z = 0 by ring, Real.exp_zero, mul_one]
  rwa [hcancel] at hmul

/-- Square-integrability `MemLp (evansModeNegS1 α κ ζ) 2 (volume.restrict (Set.Iio 0))`. -/
theorem memLp_two_evansModeNegS1 {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    {ζ : ℂ} (hζ : ζ ∈ evansDomain (speedS1 α κ) κ) :
    MemLp (evansModeNegS1 α κ ζ) 2 (volume.restrict (Set.Iio 0)) := by
  have hs : speedS1 α κ < 0 := speedS1_neg hα₀ hα₁ hκ
  have hμ2_pos : 0 < (spatialEigMinus2 (speedS1 α κ) κ ζ).re :=
    re_spatialEigMinus2_pos_of_s1 hs hκ ζ
  obtain ⟨M, _, hdecay⟩ := exists_exp_decay_evansModeNegS1 hα₀ hα₁ hκ hζ
  have hcont : Continuous (evansModeNegS1 α κ ζ) :=
    continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_evansModeNegS1 α κ ζ z).continuousAt
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable.restrict]
  set c := (spatialEigMinus2 (speedS1 α κ) κ ζ).re
  have hint : IntegrableOn (fun z : ℝ ↦ M ^ 2 * Real.exp ((2 * c) * z)) (Set.Iio 0) :=
    IntegrableOn.mono_set ((integrableOn_exp_mul_Iic (by linarith : 0 < 2 * c) 0).const_mul (M ^ 2))
      Set.Iio_subset_Iic_self
  refine hint.mono' (hcont.norm.pow 2).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with z (hz : z < 0)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc
    ‖evansModeNegS1 α κ ζ z‖ ^ 2
      ≤ (M * Real.exp (c * z)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hdecay z hz.le) 2
    _ = M ^ 2 * Real.exp ((2 * c) * z) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

/-- Finite-horizon shooting convergence (`main.tex` lines 596–609): as $z_0 \to -\infty$, the
finite-horizon shooting determinant converges to `evansFunctionS1 α κ ζ`. -/
theorem tendsto_shootingDetS1_atBot {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    {ζ : ℂ} (hζ : ζ ∈ evansDomain (speedS1 α κ) κ) :
    Tendsto (fun z₀ : ℝ ↦
      Matrix.det (Matrix.of
        ![jostApprox (evansGeneratorS1Neg α κ ζ) (spatialEigMinus2 (speedS1 α κ) κ ζ)
            (asymptoticEigvecS1 (speedS1 α κ) κ ζ) z₀ 0,
          evansVecXPlusS1 α (speedS1 α κ) κ,
          evansVecYPlusS1 (speedS1 α κ) κ ζ])ᵀ)
      atBot (𝓝 (evansFunctionS1 α κ ζ)) := by
  have hs : speedS1 α κ < 0 := speedS1_neg hα₀ hα₁ hκ
  obtain ⟨C_R, hCR, htail⟩ := exists_ball_tail_bound_evansGeneratorS1Neg hα₀ hα₁ hκ ζ
  have hshoot := tendsto_jostApprox_atBot
    (continuous_evansGeneratorS1Neg α κ ζ)
    (cubic_asymptoticMatrixMinus_eq_zero hκ.ne' hs.ne ζ)
    (mem_evansDomain_iff.mp hζ)
    (asymptoticMatrixMinus_mulVec_asymptoticEigvecS1 hs hκ hζ)
    hCR (div_pos (neg_pos.mpr hs) hκ)
    (htail ζ (Metric.mem_ball_self zero_lt_one)) 0
  let s := speedS1 α κ
  let detMap : (Fin 3 → ℂ) → ℂ := fun v ↦
    v 0 * (evansVecXPlusS1 α s κ 1 * evansVecYPlusS1 s κ ζ 2 -
        evansVecXPlusS1 α s κ 2 * evansVecYPlusS1 s κ ζ 1) -
      evansVecXPlusS1 α s κ 0 * (v 1 * evansVecYPlusS1 s κ ζ 2 - v 2 * evansVecYPlusS1 s κ ζ 1) +
      evansVecYPlusS1 s κ ζ 0 * (v 1 * evansVecXPlusS1 α s κ 2 - v 2 * evansVecXPlusS1 α s κ 1)
  have hdet_eq : ∀ v : Fin 3 → ℂ,
      Matrix.det (Matrix.of ![v, evansVecXPlusS1 α s κ, evansVecYPlusS1 s κ ζ])ᵀ = detMap v := by
    intro v; rw [Matrix.det_transpose, Matrix.det_fin_three]
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, detMap]
    ring
  have hcont_det : Continuous detMap := by
    dsimp [detMap]; fun_prop
  rw [evansFunctionS1_def, evansVecXMinusS1_def, evansModeNegS1_def, hdet_eq]
  exact ((hcont_det.tendsto _).comp hshoot).congr fun z₀ ↦ (hdet_eq _).symm

/-- Holomorphicity of `evansVecXMinusS1 α κ` on `evansDomain (speedS1 α κ) κ`. -/
theorem differentiableOn_evansVecXMinusS1 {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    DifferentiableOn ℂ (evansVecXMinusS1 α κ) (evansDomain (speedS1 α κ) κ) := by
  set s := speedS1 α κ
  have hs : s < 0 := speedS1_neg hα₀ hα₁ hκ
  have hU : IsOpen (evansDomain s κ) := isOpen_evansDomain s κ
  have hM₀_cont : ContinuousOn (asymptoticMatrixMinus s κ) (evansDomain s κ) := by
    refine (continuous_matrix_linfty fun i j ↦ ?_).continuousOn
    fin_cases i <;> fin_cases j <;>
      simp only [asymptoticMatrixMinus_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_neg
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact (continuous_id.add continuous_const).div_const _
  have hμ₁_diff : DifferentiableOn ℂ (spatialEigMinus1 s) (evansDomain s κ) := fun ζ _ ↦ by
    rw [funext (spatialEigMinus1_def s)]
    exact ((differentiableAt_id.add (differentiableAt_const 1)).div_const _).differentiableWithinAt
  have hμ₂_diff : DifferentiableOn ℂ (spatialEigMinus2 s κ) (evansDomain s κ) :=
    differentiableOn_spatialEigMinus2_evansDomain hκ
  have hμ₃_diff : DifferentiableOn ℂ (spatialEigMinus3 s κ) (evansDomain s κ) := fun ζ hζ ↦ by
    rw [funext (spatialEigMinus3_def s κ)]
    have hsqrt : DifferentiableAt ℂ (fun w ↦ principalSqrt (spectralDisc s κ w)) ζ :=
      (differentiableAt_principalSqrt
        (spectralDisc_mem_slitPlane_of_mem_evansDomain hκ hζ)).comp ζ
        (differentiableAt_spectralDisc s κ ζ)
    exact (((differentiableAt_const _).sub hsqrt).div_const _).differentiableWithinAt
  have hv_diff : DifferentiableOn ℂ (asymptoticEigvecS1 s κ) (evansDomain s κ) :=
    (differentiableOn_asymptoticEigenvectorMinus hs hκ).congr
      fun ζ _ ↦ asymptoticEigvecS1_eq_asymptoticEigenvectorMinus hs hκ ζ
  have hloc : ∀ ζ₀ ∈ evansDomain s κ, ∃ V ∈ 𝓝 ζ₀, V ⊆ evansDomain s κ ∧
      ∃ C_R β : ℝ, 0 ≤ C_R ∧ 0 < β ∧
        ∀ ζ ∈ V, ∀ z ≤ 0,
          ‖evansGeneratorS1Neg α κ ζ z - asymptoticMatrixMinus s κ ζ‖ ≤
            C_R * Real.exp (β * z) := fun ζ₀ hζ₀ ↦ by
    obtain ⟨C_R, hCR, htail⟩ := exists_ball_tail_bound_evansGeneratorS1Neg hα₀ hα₁ hκ ζ₀
    exact ⟨Metric.ball ζ₀ 1 ∩ evansDomain s κ,
      Filter.inter_mem (Metric.ball_mem_nhds ζ₀ zero_lt_one) (hU.mem_nhds hζ₀),
      Set.inter_subset_right, C_R, -s / κ, hCR, div_pos (neg_pos.mpr hs) hκ,
      fun ζ hζ z hz ↦ htail ζ hζ.1 z hz⟩
  exact (differentiableOn_jostModeNeg hU
    (continuous_evansGeneratorS1Neg_uncurry α κ).continuousOn
    (fun ζ _ z ↦ differentiableAt_evansGeneratorS1Neg_zeta α κ ζ z)
    (continuous_deriv_evansGeneratorS1Neg_zeta α κ).continuousOn
    hM₀_cont hμ₁_diff hμ₂_diff hμ₃_diff hv_diff
    (fun ζ _ ↦ cubic_asymptoticMatrixMinus_eq_zero hκ.ne' hs.ne ζ)
    (fun ζ hζ ↦ mem_evansDomain_iff.mp hζ)
    (fun ζ hζ ↦ asymptoticMatrixMinus_mulVec_asymptoticEigvecS1 hs hκ hζ)
    hloc 0).congr fun _ _ ↦ rfl

/-- Holomorphicity of `evansFunctionS1 α κ` on `evansDomain (speedS1 α κ) κ` (`main.tex` lines
477–478, 618). -/
theorem differentiableOn_evansFunctionS1 {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    DifferentiableOn ℂ (evansFunctionS1 α κ) (evansDomain (speedS1 α κ) κ) := by
  set s := speedS1 α κ
  have hX := differentiableOn_evansVecXMinusS1 hα₀ hα₁ hκ
  have hX_coord : ∀ i : Fin 3,
      DifferentiableOn ℂ (fun ζ ↦ evansVecXMinusS1 α κ ζ i) (evansDomain s κ) := fun i ζ hζ ↦
    (differentiableWithinAt_pi.mp (hX ζ hζ)) i
  have hY_coord : ∀ i : Fin 3,
      DifferentiableOn ℂ (fun ζ ↦ evansVecYPlusS1 s κ ζ i) (evansDomain s κ) :=
    differentiableOn_evansVecYPlusS1 hκ
  have hdet_eq : ∀ ζ : ℂ, evansFunctionS1 α κ ζ =
      evansVecXMinusS1 α κ ζ 0 *
          (evansVecXPlusS1 α s κ 1 * evansVecYPlusS1 s κ ζ 2 -
            evansVecXPlusS1 α s κ 2 * evansVecYPlusS1 s κ ζ 1) -
        evansVecXPlusS1 α s κ 0 *
          (evansVecXMinusS1 α κ ζ 1 * evansVecYPlusS1 s κ ζ 2 -
            evansVecXMinusS1 α κ ζ 2 * evansVecYPlusS1 s κ ζ 1) +
        evansVecYPlusS1 s κ ζ 0 *
          (evansVecXMinusS1 α κ ζ 1 * evansVecXPlusS1 α s κ 2 -
            evansVecXMinusS1 α κ ζ 2 * evansVecXPlusS1 α s κ 1) := fun ζ ↦ by
    rw [evansFunctionS1_def, Matrix.det_transpose, Matrix.det_fin_three]
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [funext hdet_eq]
  exact (((hX_coord 0).mul
      (((differentiableOn_const _).mul (hY_coord 2)).sub
        ((differentiableOn_const _).mul (hY_coord 1)))).sub
    ((differentiableOn_const _).mul
      (((hX_coord 1).mul (hY_coord 2)).sub ((hX_coord 2).mul (hY_coord 1))))).add
    ((hY_coord 0).mul
      (((hX_coord 1).mul (differentiableOn_const _)).sub
        ((hX_coord 2).mul (differentiableOn_const _))))

/-- Analyticity (`AnalyticOnNhd ℂ`) of `evansFunctionS1 α κ` on `evansDomain (speedS1 α κ) κ`. -/
theorem analyticOnNhd_evansFunctionS1 {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    AnalyticOnNhd ℂ (evansFunctionS1 α κ) (evansDomain (speedS1 α κ) κ) :=
  (differentiableOn_evansFunctionS1 hα₀ hα₁ hκ).analyticOnNhd
    (isOpen_evansDomain (speedS1 α κ) κ)

/-! ### 3. Translational Zero Mode and Vanishing $D_{\mathrm{S1}}(\alpha, \kappa, 0) = 0$ -/

/-- Smooth negative-branch derivative vector $(R_{1,-}'(z), s_1 R_{1,-}'(z) / R_{1,-}(z)^2,
A_{1,-}'(z))^T$ generating the translational eigenmode at $\zeta = 0$ on $(-\infty, 0]$. -/
noncomputable def translationalModeS1Neg (α κ z : ℝ) : Fin 3 → ℂ :=
  ![((deriv (densityS1Neg α κ) z : ℝ) : ℂ),
    ((speedS1 α κ * deriv (densityS1Neg α κ) z / (densityS1Neg α κ z) ^ 2 : ℝ) : ℂ),
    ((deriv (polarityS1Neg α κ) z : ℝ) : ℂ)]

theorem translationalModeS1Neg_def (α κ z : ℝ) :
    translationalModeS1Neg α κ z =
      ![((deriv (densityS1Neg α κ) z : ℝ) : ℂ),
        ((speedS1 α κ * deriv (densityS1Neg α κ) z / (densityS1Neg α κ z) ^ 2 : ℝ) : ℂ),
        ((deriv (polarityS1Neg α κ) z : ℝ) : ℂ)] := by rfl

/-- Full piecewise translational zero mode $(R_1'(z), V_1'(z), A_1'(z))^T$ on $\mathbb{R}$
associated with spatial translation of the S1 travelling wave (`main.tex` lines 471–472, 619). -/
noncomputable def translationalModeS1 (α κ z : ℝ) : Fin 3 → ℂ :=
  if z < 0 then
    translationalModeS1Neg α κ z
  else
    ![0, 0, (((α - 1) / (speedS1 α κ - 1) * Real.exp (z / (speedS1 α κ - 1)) : ℝ) : ℂ)]

theorem translationalModeS1_def (α κ z : ℝ) :
    translationalModeS1 α κ z =
      if z < 0 then
        translationalModeS1Neg α κ z
      else
        ![0, 0, (((α - 1) / (speedS1 α κ - 1) * Real.exp (z / (speedS1 α κ - 1)) : ℝ) : ℂ)] := by
  rfl

/-- `translationalModeS1Neg α κ` solves $Y'(z) = A_{\mathrm{S1},-}(z, 0) *ᵥ Y(z)$ on
$\mathbb{R}$. -/
theorem hasDerivAt_translationalModeS1Neg {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (z : ℝ) :
    HasDerivAt (translationalModeS1Neg α κ)
      (evansGeneratorS1Neg α κ 0 z *ᵥ translationalModeS1Neg α κ z) z := by
  set s := speedS1 α κ
  have hs : s < 0 := speedS1_neg hα₀ hα₁ hκ
  have hs_ne : s ≠ 0 := hs.ne
  have hκ_ne : κ ≠ 0 := hκ.ne'
  have hsq : s ^ 2 = κ * (1 / α - 1) := speedS1_sq hα₀ hα₁ hκ
  have hR_deriv : ∀ u : ℝ, deriv (densityS1Neg α κ) u =
      (densityS1Neg α κ u) ^ 2 / κ * (-s * densityS1Neg α κ u + s) :=
    fun u ↦ (hasDerivAt_densityS1Neg hκ u).deriv
  have hA_deriv : ∀ u : ℝ, deriv (polarityS1Neg α κ) u =
      (1 - α) * (1 - densityS1Neg α κ u) :=
    fun u ↦ (hasDerivAt_polarityS1Neg hα₀ hα₁ hκ u).deriv
  set R := densityS1Neg α κ z
  have hR_ne : R ≠ 0 := (densityS1Neg_pos α κ z).ne'
  set R' := R ^ 2 / κ * (-s * R + s)
  have hdR : HasDerivAt (densityS1Neg α κ) R' z := hasDerivAt_densityS1Neg hκ z
  have hsub : HasDerivAt (fun u ↦ 1 - densityS1Neg α κ u) (-R') z := by
    convert (hasDerivAt_const z (1 : ℝ)).sub hdR using 1; ring
  have hd0_real : HasDerivAt (deriv (densityS1Neg α κ))
      ((2 * R * R') / κ * (-s * R + s) + R ^ 2 / κ * (-s * R')) z := by
    rw [funext hR_deriv]
    have hp1 : HasDerivAt (fun u ↦ (densityS1Neg α κ u) ^ 2 / κ) (2 * R * R' / κ) z := by
      convert (hdR.pow 2).div_const κ using 1; dsimp [R]; ring
    have hp2 : HasDerivAt (fun u ↦ -s * densityS1Neg α κ u + s) (-s * R') z := by
      simpa using (hdR.const_mul (-s)).add_const s
    exact hp1.mul hp2
  have hd1_real : HasDerivAt (fun u ↦ s * deriv (densityS1Neg α κ) u / (densityS1Neg α κ u) ^ 2)
      ((s ^ 2 / κ) * (-R')) z := by
    have hfun : (fun u ↦ s * deriv (densityS1Neg α κ) u / (densityS1Neg α κ u) ^ 2) =
        fun u ↦ (s ^ 2 / κ) * (1 - densityS1Neg α κ u) := funext fun u ↦ by
      rw [hR_deriv u]
      have hu : densityS1Neg α κ u ≠ 0 := (densityS1Neg_pos α κ u).ne'
      field_simp [hu, hκ_ne]; ring
    rw [hfun]; exact hsub.const_mul (s ^ 2 / κ)
  have hd2_real : HasDerivAt (deriv (polarityS1Neg α κ)) ((1 - α) * (-R')) z := by
    rw [funext hA_deriv]; exact hsub.const_mul (1 - α)
  rw [hasDerivAt_pi]
  intro i; fin_cases i
  · refine (hd0_real.ofReal_comp.congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by simp [translationalModeS1Neg_def])).congr_deriv ?_
    rw [evansGeneratorS1Neg_def, translationalModeS1Neg_def, hR_deriv z, hA_deriv z]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.sum_univ_three, zero_mul, add_zero]
    dsimp [s, R, R']; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hR_ne, Complex.ofReal_ne_zero.mpr hκ_ne]; ring
  · refine (hd1_real.ofReal_comp.congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by simp [translationalModeS1Neg_def, s])).congr_deriv ?_
    rw [evansGeneratorS1Neg_def, translationalModeS1Neg_def, hR_deriv z, hA_deriv z]
    simp only [Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.sum_univ_three, mul_zero, sub_zero, zero_mul, add_zero]
    dsimp [s, R, R']; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hR_ne, Complex.ofReal_ne_zero.mpr hκ_ne]; ring
  · refine (hd2_real.ofReal_comp.congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by simp [translationalModeS1Neg_def])).congr_deriv ?_
    rw [evansGeneratorS1Neg_def, translationalModeS1Neg_def, hR_deriv z, hA_deriv z]
    simp only [Fin.reduceFinMk, Fin.isValue, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.sum_univ_three, zero_mul, zero_add, mul_one]
    have hα_ne : α ≠ 0 := hα₀.ne'
    have hsq' : κ * (1 - α) = s ^ 2 * α := by rw [hsq]; field_simp [hα_ne]
    have hreal_id : (1 - α) * (-R') =
        (((1 - α) * (1 - R) - 1) * R / s) * (s * R' / R ^ 2) +
          (R / s) * ((1 - α) * (1 - R)) := by
      dsimp [R']; field_simp [hR_ne, hs_ne, hκ_ne]
      linear_combination (R - 1) * hsq'
    dsimp [s, R, R'] at hreal_id ⊢
    have hcast := congrArg Complex.ofReal hreal_id
    push_cast at hcast ⊢; exact hcast

/-- Upstream asymptotic limit of `translationalModeS1Neg` as $z \to -\infty$:
$e^{-\mu_2^-(0) z} y_{0,-}(z) \to ((s_1^2 / \kappa) e^{M - 1}) v_2(0)$. -/
theorem tendsto_exp_neg_smul_translationalModeS1Neg_atBot {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) :
    Tendsto (fun z : ℝ ↦
      Complex.exp (-spatialEigMinus2 (speedS1 α κ) κ 0 * (z : ℂ)) •
        translationalModeS1Neg α κ z)
      atBot
      (𝓝 ((((speedS1 α κ) ^ 2 / κ * Real.exp (departingConstS1 α κ - 1) : ℝ) : ℂ) •
        asymptoticEigvecS1 (speedS1 α κ) κ 0)) := by
  set s := speedS1 α κ
  have hs : s < 0 := speedS1_neg hα₀ hα₁ hκ
  have hsq : s ^ 2 = κ * (1 / α - 1) := speedS1_sq hα₀ hα₁ hκ
  have hμ2_zero : spatialEigMinus2 s κ 0 = -(s : ℂ) / (κ : ℂ) := by
    rw [spatialEigMinus2_def, principalSqrt_spectralDisc_zero, abs_of_neg hs, Complex.ofReal_neg]
    ring
  have hexp_eq : ∀ z : ℝ, Complex.exp (-spatialEigMinus2 s κ 0 * (z : ℂ)) =
      ((Real.exp (s * z / κ) : ℝ) : ℂ) := fun z ↦ by
    rw [hμ2_zero, Complex.ofReal_exp]; congr 1; push_cast; ring
  have hR'_lim := tendsto_exp_mul_deriv_densityS1_atBot hα₀ hα₁ hκ
  have hA'_lim := tendsto_exp_mul_deriv_polarityS1_atBot hα₀ hα₁ hκ
  have hR_lim := tendsto_densityS1_atBot hα₀ hα₁ hκ
  set E := Real.exp (departingConstS1 α κ - 1)
  have h0_real : Tendsto (fun z : ℝ ↦ Real.exp (s * z / κ) * deriv (densityS1Neg α κ) z)
      atBot (𝓝 (s / κ * E)) :=
    hR'_lim.congr' (by
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with z hz
      rw [deriv_densityS1Neg_eq_of_lt_zero hα₀ hα₁ hκ hz])
  have h1_real : Tendsto (fun z : ℝ ↦ Real.exp (s * z / κ) *
      (s * deriv (densityS1Neg α κ) z / (densityS1Neg α κ z) ^ 2))
      atBot (𝓝 (s ^ 2 / κ * E)) := by
    have hR_neg : Tendsto (densityS1Neg α κ) atBot (𝓝 1) :=
      hR_lim.congr' (by
        filter_upwards [eventually_lt_atBot (0 : ℝ)] with z hz
        exact (densityS1Neg_eq_densityS1_of_le_zero hα₀ hα₁ hκ hz.le).symm)
    have hprod : Tendsto (fun z : ℝ ↦
        s * (Real.exp (s * z / κ) * deriv (densityS1Neg α κ) z) / (densityS1Neg α κ z) ^ 2)
        atBot (𝓝 (s * (s / κ * E) / 1 ^ 2)) :=
      (h0_real.const_mul s).div (hR_neg.pow 2) (by norm_num)
    rw [show s * (s / κ * E) / 1 ^ 2 = s ^ 2 / κ * E by ring] at hprod
    exact hprod.congr fun z ↦ by ring
  have h2_real : Tendsto (fun z : ℝ ↦ Real.exp (s * z / κ) * deriv (polarityS1Neg α κ) z)
      atBot (𝓝 ((1 - α) * E)) :=
    hA'_lim.congr' (by
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with z hz
      rw [deriv_polarityS1Neg_eq_of_lt_zero hα₀ hα₁ hκ hz])
  rw [tendsto_pi_nhds]
  intro i
  rw [asymptoticEigvecS1_def, ite_eq_left rfl]
  fin_cases i
  · change Tendsto (fun z : ℝ ↦ (Complex.exp (-spatialEigMinus2 s κ 0 * (z : ℂ)) •
        translationalModeS1Neg α κ z) 0) atBot
      (𝓝 ((((s ^ 2 / κ * E : ℝ) : ℂ) •
        (![1 / (s : ℂ), 1, (κ : ℂ) / ((s : ℂ) ^ 2 + (κ : ℂ))] : Fin 3 → ℂ)) 0))
    have hval : (((s / κ * E : ℝ) : ℂ)) =
        (((s ^ 2 / κ * E : ℝ) : ℂ) •
          (![1 / (s : ℂ), 1, (κ : ℂ) / ((s : ℂ) ^ 2 + (κ : ℂ))] : Fin 3 → ℂ)) 0 := by
      simp only [Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hs.ne]
    rw [← hval]
    exact ((Complex.continuous_ofReal.tendsto _).comp h0_real).congr fun z ↦ by
      dsimp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
      rw [hexp_eq z, translationalModeS1Neg_def]; push_cast; rfl
  · change Tendsto (fun z : ℝ ↦ (Complex.exp (-spatialEigMinus2 s κ 0 * (z : ℂ)) •
        translationalModeS1Neg α κ z) 1) atBot
      (𝓝 ((((s ^ 2 / κ * E : ℝ) : ℂ) •
        (![1 / (s : ℂ), 1, (κ : ℂ) / ((s : ℂ) ^ 2 + (κ : ℂ))] : Fin 3 → ℂ)) 1))
    have hval : (((s ^ 2 / κ * E : ℝ) : ℂ)) =
        (((s ^ 2 / κ * E : ℝ) : ℂ) •
          (![1 / (s : ℂ), 1, (κ : ℂ) / ((s : ℂ) ^ 2 + (κ : ℂ))] : Fin 3 → ℂ)) 1 := by simp
    rw [← hval]
    exact ((Complex.continuous_ofReal.tendsto _).comp h1_real).congr fun z ↦ by
      dsimp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
      rw [hexp_eq z, translationalModeS1Neg_def]; push_cast; rfl
  · change Tendsto (fun z : ℝ ↦ (Complex.exp (-spatialEigMinus2 s κ 0 * (z : ℂ)) •
        translationalModeS1Neg α κ z) 2) atBot
      (𝓝 ((((s ^ 2 / κ * E : ℝ) : ℂ) •
        (![1 / (s : ℂ), 1, (κ : ℂ) / ((s : ℂ) ^ 2 + (κ : ℂ))] : Fin 3 → ℂ)) 2))
    have hval : ((((1 - α) * E : ℝ) : ℂ)) =
        (((s ^ 2 / κ * E : ℝ) : ℂ) •
          (![1 / (s : ℂ), 1, (κ : ℂ) / ((s : ℂ) ^ 2 + (κ : ℂ))] : Fin 3 → ℂ)) 2 := by
      simp only [Fin.isValue, Pi.smul_apply, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, smul_eq_mul]
      have hs2k : s ^ 2 + κ = κ / α := by rw [hsq]; field_simp [hα₀.ne']; ring
      have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα₀.ne'
      have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
      have hs2kc : (s : ℂ) ^ 2 + (κ : ℂ) = (κ : ℂ) / (α : ℂ) := by exact_mod_cast hs2k
      have hsqc : (s : ℂ) ^ 2 = (κ : ℂ) * (1 / (α : ℂ) - 1) := by exact_mod_cast hsq
      rw [hs2kc]; push_cast; rw [hsqc]; field_simp [hα_ne, hκc]
    rw [← hval]
    exact ((Complex.continuous_ofReal.tendsto _).comp h2_real).congr fun z ↦ by
      dsimp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
      rw [hexp_eq z, translationalModeS1Neg_def]; push_cast; rfl

/-- At $z = 0$, `translationalModeS1Neg α κ 0 = ((α - 1) / (s₁ - 1)) • evansVecXPlusS1 α s₁ κ`. -/
theorem translationalModeS1Neg_zero_eq {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    translationalModeS1Neg α κ 0 =
      (((α - 1) / (speedS1 α κ - 1) : ℝ) : ℂ) • evansVecXPlusS1 α (speedS1 α κ) κ := by
  set s := speedS1 α κ
  have hs : s < 0 := speedS1_neg hα₀ hα₁ hκ
  have hs1_ne : s - 1 ≠ 0 := by linarith
  have hα1_ne : α - 1 ≠ 0 := by linarith
  have hκ_ne : κ ≠ 0 := hκ.ne'
  have hR0 : densityS1Neg α κ 0 = s / (s - 1) := densityS1Neg_zero hα₀ hα₁ hκ
  have hR'0 : deriv (densityS1Neg α κ) 0 = -s ^ 3 / (κ * (s - 1) ^ 3) := by
    rw [(hasDerivAt_densityS1Neg hκ 0).deriv, hR0]; field_simp [hs1_ne, hκ_ne]; ring
  have hA'0 : deriv (polarityS1Neg α κ) 0 = (α - 1) / (s - 1) := by
    rw [(hasDerivAt_polarityS1Neg hα₀ hα₁ hκ 0).deriv, hR0]; field_simp [hs1_ne]; ring
  ext i
  rw [translationalModeS1Neg_def, evansVecXPlusS1_def, hR0, hR'0, hA'0]
  have hs1c : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by linarith : s ≠ 1))
  have hα1c : (α : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by linarith : α ≠ 1))
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ_ne
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
    push_cast; field_simp [hs1c, hα1c, hκc]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply,
      smul_eq_mul]
    dsimp [s] at hs hs1c ⊢
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hs.ne, hs1c, hα1c, hκc]
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Pi.smul_apply, smul_eq_mul, mul_one]

private theorem translationalModeS1Neg_eq_smul_evansModeNegS1 {α κ : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hκ : 0 < κ) {z : ℝ} (hz : z ≤ 0) :
    translationalModeS1Neg α κ z =
      (((speedS1 α κ) ^ 2 / κ * Real.exp (departingConstS1 α κ - 1) : ℝ) : ℂ) •
        evansModeNegS1 α κ 0 z := by
  have hs : speedS1 α κ < 0 := speedS1_neg hα₀ hα₁ hκ
  have h0_mem : (0 : ℂ) ∈ evansDomain (speedS1 α κ) κ := zero_mem_evansDomain hs hκ
  obtain ⟨C_R, hCR, htail⟩ := exists_ball_tail_bound_evansGeneratorS1Neg hα₀ hα₁ hκ 0
  exact eq_smul_jostModeNeg_of_tendsto
    (continuous_evansGeneratorS1Neg α κ 0)
    (cubic_asymptoticMatrixMinus_eq_zero hκ.ne' hs.ne 0)
    (mem_evansDomain_iff.mp h0_mem)
    (asymptoticMatrixMinus_mulVec_asymptoticEigvecS1 hs hκ h0_mem)
    hCR (div_pos (neg_pos.mpr hs) hκ)
    (htail 0 (Metric.mem_ball_self zero_lt_one))
    (fun u _ ↦ (hasDerivAt_translationalModeS1Neg hα₀ hα₁ hκ u).hasDerivWithinAt)
    (tendsto_exp_neg_smul_translationalModeS1Neg_atBot hα₀ hα₁ hκ)
    z hz

/-- Exact closed-form identity for `evansVecXMinusS1 α κ 0` at $\zeta = 0$: `X⁻(0, 0)` is an
explicit nonzero real multiple of `evansVecXPlusS1 α s₁ κ`. -/
theorem evansVecXMinusS1_zero_eq {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    evansVecXMinusS1 α κ 0 =
      (((α - 1) * κ /
        ((speedS1 α κ - 1) * (speedS1 α κ) ^ 2 *
          Real.exp (departingConstS1 α κ - 1)) : ℝ) : ℂ) •
        evansVecXPlusS1 α (speedS1 α κ) κ := by
  set s := speedS1 α κ
  have hs : s < 0 := speedS1_neg hα₀ hα₁ hκ
  set c_scale : ℝ := s ^ 2 / κ * Real.exp (departingConstS1 α κ - 1)
  have hc_pos : 0 < c_scale := by
    dsimp [c_scale]; have : 0 < s ^ 2 := sq_pos_of_ne_zero hs.ne; positivity
  have heq := translationalModeS1Neg_eq_smul_evansModeNegS1 hα₀ hα₁ hκ (z := 0) le_rfl
  rw [← evansVecXMinusS1_def, translationalModeS1Neg_zero_eq hα₀ hα₁ hκ] at heq
  have hc_ne : (c_scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have heq' : (((α - 1) / (s - 1) : ℝ) : ℂ) • evansVecXPlusS1 α s κ =
      (c_scale : ℂ) • evansVecXMinusS1 α κ 0 := heq
  have hsol : evansVecXMinusS1 α κ 0 =
      ((c_scale : ℂ)⁻¹ * (((α - 1) / (s - 1) : ℝ) : ℂ)) • evansVecXPlusS1 α s κ := by
    rw [mul_smul, heq', inv_smul_smul₀ hc_ne]
  rw [hsol]
  congr 1
  dsimp [c_scale]
  have hs1_ne : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by linarith : s ≠ 1))
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hexpc : (Real.exp (departingConstS1 α κ - 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  push_cast; field_simp [hs1_ne, hs_ne, hκc, hexpc]

/-- **Unconditional translational zero of the Evans function**: for all $\alpha \in (0, 1)$ and
$\kappa > 0$, `evansFunctionS1 α κ 0 = 0` (`main.tex` line 619). -/
theorem evansFunctionS1_zero {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    evansFunctionS1 α κ 0 = 0 := by
  rw [evansFunctionS1_def, Matrix.det_transpose, evansVecXMinusS1_zero_eq hα₀ hα₁ hκ,
    Matrix.det_fin_three]
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul]
  ring

/-- On $z \ge 0$, `translationalModeS1 α κ` equals `posHalfLineSolS1` with $C_1 = A_1'(0)$ and
$C_3 = 0$. -/
theorem translationalModeS1_eq_posHalfLineSolS1 {α κ z : ℝ} (hz : 0 ≤ z) :
    translationalModeS1 α κ z =
      posHalfLineSolS1 α (speedS1 α κ) κ 0 (((α - 1) / (speedS1 α κ - 1) : ℝ) : ℂ) 0 z := by
  rw [translationalModeS1_def, ite_eq_right (not_lt.mpr hz), posHalfLineSolS1_def,
    spatialEigPlus1_def]
  ext i; fin_cases i
  · simp
  · simp
  · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_zero,
      zero_div, zero_mul, add_zero, zero_add, one_div]
    push_cast; congr 2; ring

/-- On $z > 0$, `translationalModeS1 α κ` solves `constDensityMatrix α s₁ κ 0 z`. -/
theorem hasDerivAt_translationalModeS1_pos {α κ z : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) (hz : 0 < z) :
    HasDerivAt (translationalModeS1 α κ)
      (constDensityMatrix α (speedS1 α κ) κ 0 z *ᵥ translationalModeS1 α κ z) z := by
  have hs : speedS1 α κ < 0 := speedS1_neg hα₀ hα₁ hκ
  have hev : translationalModeS1 α κ =ᶠ[𝓝 z]
      posHalfLineSolS1 α (speedS1 α κ) κ 0 (((α - 1) / (speedS1 α κ - 1) : ℝ) : ℂ) 0 := by
    filter_upwards [Ioi_mem_nhds hz] with u (hu : 0 < u)
    exact translationalModeS1_eq_posHalfLineSolS1 hu.le
  have hd := hasDerivAt_posHalfLineSolS1 (α := α) hs.ne (by linarith) hκ.ne' 0
    (((α - 1) / (speedS1 α κ - 1) : ℝ) : ℂ) 0 z
  rw [← translationalModeS1_eq_posHalfLineSolS1 hz.le] at hd
  exact hd.congr_of_eventuallyEq hev

/-- Interface jump condition for `translationalModeS1` across $z = 0$. -/
theorem translationalModeS1_jump {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    Tendsto (translationalModeS1 α κ) (𝓝[<] 0) (𝓝 (translationalModeS1Neg α κ 0)) ∧
      Tendsto (translationalModeS1 α κ) (𝓝[>] 0) (𝓝 (translationalModeS1 α κ 0)) ∧
      translationalModeS1 α κ 0 - translationalModeS1Neg α κ 0 =
        jumpVector (speedS1 α κ) κ (densityS1 α κ 0) (deriv (polarityS1 α κ) 0)
          (translationalModeS1 α κ 0 2) := by
  have hs : speedS1 α κ < 0 := speedS1_neg hα₀ hα₁ hκ
  have hleft : Tendsto (translationalModeS1 α κ) (𝓝[<] 0) (𝓝 (translationalModeS1Neg α κ 0)) := by
    have hc : Tendsto (translationalModeS1Neg α κ) (𝓝[<] 0) (𝓝 (translationalModeS1Neg α κ 0)) :=
      (hasDerivAt_translationalModeS1Neg hα₀ hα₁ hκ 0).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : z < 0)
    rw [translationalModeS1_def, ite_eq_left hz]
  have hright : Tendsto (translationalModeS1 α κ) (𝓝[>] 0) (𝓝 (translationalModeS1 α κ 0)) := by
    have hc : Tendsto
        (posHalfLineSolS1 α (speedS1 α κ) κ 0 (((α - 1) / (speedS1 α κ - 1) : ℝ) : ℂ) 0)
        (𝓝[>] 0) (𝓝 (translationalModeS1 α κ 0)) := by
      rw [translationalModeS1_eq_posHalfLineSolS1 le_rfl]
      exact (hasDerivAt_posHalfLineSolS1 (α := α) hs.ne (by linarith) hκ.ne' 0
        (((α - 1) / (speedS1 α κ - 1) : ℝ) : ℂ) 0 0).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
    exact (translationalModeS1_eq_posHalfLineSolS1 hz.le).symm
  refine ⟨hleft, hright, ?_⟩
  have h2_eq : translationalModeS1 α κ 0 2 = (((α - 1) / (speedS1 α κ - 1) : ℝ) : ℂ) := by
    rw [translationalModeS1_def, ite_eq_right (not_lt.mpr le_rfl)]; simp
  rw [h2_eq, translationalModeS1_eq_posHalfLineSolS1 le_rfl,
    translationalModeS1Neg_zero_eq hα₀ hα₁ hκ, densityS1_zero,
    deriv_polarityS1_zero hα₀ hα₁ hκ]
  have hjump := posHalfLineSolS1_sub_jumpVector_eq hα₁ hs hκ 0
    (((α - 1) / (speedS1 α κ - 1) : ℝ) : ℂ) 0
  rw [zero_smul, zero_add] at hjump
  ext i
  have hi := congrFun hjump i
  dsimp only [Pi.sub_apply] at hi ⊢
  linear_combination hi

/-- Unweighted global square-integrability `MemLp (translationalModeS1 α κ) 2 volume` on
$\mathbb{R}$. -/
theorem memLp_two_translationalModeS1 {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    MemLp (translationalModeS1 α κ) 2 volume := by
  set s := speedS1 α κ
  have hs : s < 0 := speedS1_neg hα₀ hα₁ hκ
  have h0_mem : (0 : ℂ) ∈ evansDomain s κ := zero_mem_evansDomain hs hκ
  set c_scale : ℝ := s ^ 2 / κ * Real.exp (departingConstS1 α κ - 1)
  have hLp_neg : MemLp (translationalModeS1Neg α κ) 2 (volume.restrict (Set.Iio 0)) := by
    refine ((memLp_two_evansModeNegS1 hα₀ hα₁ hκ h0_mem).const_smul (c_scale : ℂ)).ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with z (hz : z < 0)
    exact (translationalModeS1Neg_eq_smul_evansModeNegS1 hα₀ hα₁ hκ hz.le).symm
  let f_pos : ℝ → Fin 3 → ℂ := fun z ↦
    ![0, 0, (((α - 1) / (s - 1) * Real.exp (z / (s - 1)) : ℝ) : ℂ)]
  have hLp_pos : MemLp f_pos 2 (volume.restrict (Set.Iio 0)ᶜ) := by
    rw [Set.compl_Iio]
    have hf_cont : Continuous f_pos := by
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · exact continuous_const
      · exact continuous_const
      · simp only [f_pos, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        exact Complex.continuous_ofReal.comp
          (continuous_const.mul (Real.continuous_exp.comp (continuous_id.div_const _)))
    rw [memLp_two_iff_integrable_sq_norm hf_cont.aestronglyMeasurable.restrict]
    let K : ℝ := |(α - 1) / (s - 1)|
    have hs1_neg : s - 1 < 0 := by linarith
    have hint_Ici : IntegrableOn (fun z : ℝ ↦ K ^ 2 * Real.exp ((2 / (s - 1)) * z)) (Set.Ici 0) :=
      IntegrableOn.mono_set
        ((integrableOn_exp_mul_Ioi (div_neg_of_pos_of_neg two_pos hs1_neg) (-1)).const_mul (K ^ 2))
        (fun z (hz : 0 ≤ z) ↦ show -1 < z by linarith)
    refine hint_Ici.mono' (hf_cont.norm.pow 2).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with z _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hnorm_z : ‖f_pos z‖ ≤ K * Real.exp (z / (s - 1)) := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i; fin_cases i
      · simp only [f_pos, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, norm_zero]
        exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
      · simp only [f_pos, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
          norm_zero]
        exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
      · simp only [f_pos, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact le_rfl
    calc
      ‖f_pos z‖ ^ 2 ≤ (K * Real.exp (z / (s - 1))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_z 2
      _ = K ^ 2 * Real.exp ((2 / (s - 1)) * z) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hpiece : Set.piecewise (Set.Iio 0) (translationalModeS1Neg α κ) f_pos =
      translationalModeS1 α κ := by
    ext z i
    by_cases hz : z < 0 <;> simp [Set.piecewise, hz, translationalModeS1_def, f_pos, s]
  rw [← hpiece]
  exact MemLp.piecewise measurableSet_Iio.nullMeasurableSet hLp_neg hLp_pos

/-- Exponentially weighted $L^2(-\infty, 0)$ membership of `translationalModeS1` for every open
upstream weight $\eta_- \in (0, -s_1 / \kappa)$ (`main.tex` line 471). -/
theorem memLp_two_weighted_translationalModeS1_neg {α κ η : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) (hη : η ∈ Set.Ioo 0 (-speedS1 α κ / κ)) :
    MemLp (fun z : ℝ ↦ Real.exp (-η * z) • translationalModeS1 α κ z) 2
      (volume.restrict (Set.Iio 0)) := by
  set s := speedS1 α κ
  have hs : s < 0 := speedS1_neg hα₀ hα₁ hκ
  have h0_mem : (0 : ℂ) ∈ evansDomain s κ := zero_mem_evansDomain hs hκ
  obtain ⟨M, _, hdecay⟩ := exists_exp_decay_evansModeNegS1 hα₀ hα₁ hκ h0_mem
  have hμ2_re : (spatialEigMinus2 s κ 0).re = -s / κ := by
    rw [re_spatialEigMinus2, principalSqrt_spectralDisc_zero, Complex.ofReal_re, abs_of_neg hs]
    ring
  set c_scale : ℝ := s ^ 2 / κ * Real.exp (departingConstS1 α κ - 1)
  let g_neg : ℝ → Fin 3 → ℂ := fun z ↦ Real.exp (-η * z) • translationalModeS1Neg α κ z
  have hg_cont : Continuous g_neg :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (continuous_iff_continuousAt.mpr fun z ↦
        (hasDerivAt_translationalModeS1Neg hα₀ hα₁ hκ z).continuousAt)
  suffices hLp_g : MemLp g_neg 2 (volume.restrict (Set.Iio 0)) by
    refine hLp_g.ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with z (hz : z < 0)
    dsimp [g_neg]; rw [translationalModeS1_def, ite_eq_left hz]
  rw [memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable.restrict]
  set γ : ℝ := -s / κ - η
  have hγ_pos : 0 < γ := sub_pos.mpr hη.2
  let K : ℝ := |c_scale| * M
  have hint : IntegrableOn (fun z : ℝ ↦ K ^ 2 * Real.exp ((2 * γ) * z)) (Set.Iio 0) :=
    IntegrableOn.mono_set ((integrableOn_exp_mul_Iic (by linarith : 0 < 2 * γ) 0).const_mul (K ^ 2))
      Set.Iio_subset_Iic_self
  refine hint.mono' (hg_cont.norm.pow 2).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with z (hz : z < 0)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hgz : ‖g_neg z‖ ≤ K * Real.exp (γ * z) := by
    dsimp [g_neg]
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      translationalModeS1Neg_eq_smul_evansModeNegS1 hα₀ hα₁ hκ hz.le,
      norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hd := hdecay z hz.le; rw [hμ2_re] at hd
    calc
      Real.exp (-η * z) * (|c_scale| * ‖evansModeNegS1 α κ 0 z‖)
        ≤ Real.exp (-η * z) * (|c_scale| * (M * Real.exp ((-s / κ) * z))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hd (abs_nonneg _)) (Real.exp_pos _).le
      _ = K * (Real.exp (-η * z) * Real.exp ((-s / κ) * z)) := by dsimp [K]; ring
      _ = K * Real.exp (γ * z) := by rw [← Real.exp_add]; congr 2; dsimp [γ]; ring
  calc
    ‖g_neg z‖ ^ 2 ≤ (K * Real.exp (γ * z)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgz 2
    _ = K ^ 2 * Real.exp ((2 * γ) * z) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

/-- Exponentially weighted $L^2(0, \infty)$ membership of `translationalModeS1` for every open
downstream weight $\eta_+ \in (0, s_1^2 / (\kappa (1 - s_1)))$ with weight $e^{-\eta_+ z}$. -/
theorem memLp_two_weighted_translationalModeS1_pos {α κ η : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) (hη : η ∈ Set.Ioo 0 ((speedS1 α κ) ^ 2 / (κ * (1 - speedS1 α κ)))) :
    MemLp (fun z : ℝ ↦ Real.exp (-η * z) • translationalModeS1 α κ z) 2
      (volume.restrict (Set.Ioi 0)) := by
  set s := speedS1 α κ
  have hs1_neg : s - 1 < 0 := by linarith [speedS1_neg hα₀ hα₁ hκ]
  let g_pos : ℝ → Fin 3 → ℂ := fun z ↦
    Real.exp (-η * z) • ![0, 0, (((α - 1) / (s - 1) * Real.exp (z / (s - 1)) : ℝ) : ℂ)]
  have hg_cont : Continuous g_pos := by
    refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      exact Complex.continuous_ofReal.comp
        (continuous_const.mul (Real.continuous_exp.comp (continuous_id.div_const _)))
  suffices hLp_g : MemLp g_pos 2 (volume.restrict (Set.Ioi 0)) by
    refine hLp_g.ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
    dsimp [g_pos]; rw [translationalModeS1_def, ite_eq_right (not_lt.mpr hz.le)]
  rw [memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable.restrict]
  set γ : ℝ := -η + 1 / (s - 1)
  have hγ_neg : γ < 0 := by
    dsimp [γ]; linarith [one_div_neg.mpr hs1_neg, hη.1]
  let K : ℝ := |(α - 1) / (s - 1)|
  have hint : IntegrableOn (fun z : ℝ ↦ K ^ 2 * Real.exp ((2 * γ) * z)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : 2 * γ < 0) 0).const_mul (K ^ 2)
  refine hint.mono' (hg_cont.norm.pow 2).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hgz : ‖g_pos z‖ ≤ K * Real.exp (γ * z) := by
    dsimp [g_pos]; rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hv : ‖(![0, 0, (((α - 1) / (s - 1) * Real.exp (z / (s - 1)) : ℝ) : ℂ)] : Fin 3 → ℂ)‖ ≤
        K * Real.exp (z / (s - 1)) := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, norm_zero]
        exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, norm_zero]
        exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
      · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact le_rfl
    calc
      Real.exp (-η * z) *
          ‖(![0, 0, (((α - 1) / (s - 1) * Real.exp (z / (s - 1)) : ℝ) : ℂ)] : Fin 3 → ℂ)‖
        ≤ Real.exp (-η * z) * (K * Real.exp (z / (s - 1))) :=
          mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le
      _ = K * (Real.exp (-η * z) * Real.exp (z / (s - 1))) := by ring
      _ = K * Real.exp (γ * z) := by rw [← Real.exp_add]; congr 2; dsimp [γ]; ring
  calc
    ‖g_pos z‖ ^ 2 ≤ (K * Real.exp (γ * z)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgz 2
    _ = K ^ 2 * Real.exp ((2 * γ) * z) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

end Papers.arxiv_2103_00756

end
