module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Cisneros, Bernard Deconinck, "The
   numerical solution of semidiscrete linear evolution problems on the finite interval using the
   Unified Transform Method", arXiv:2112.01631, https://arxiv.org/abs/2112.01631. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01631.SemidiscreteUTM
public import Papers.arxiv_2112_01631.HeatDirichlet
public import Mathlib.Analysis.RCLike.Sqrt

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import TauCeti.Analysis.Complex.Sqrt

/-!
# Fourth-Order Semidiscrete Heat Equation on the Finite Interval

Formalization of §5.3 (`main.tex` lines 1397–1470) of Cisneros–Deconinck (`arXiv:2112.01631v1`):
the centered fourth-order semidiscretization of `q_t = q_{xx}` on `(0, L)` with fourth-order
Dirichlet boundary discretizations, dispersion `heat4Dispersion`, symmetries `heat4SymmPlus` and
`heat4SymmMinus`, `IsHeat4DirichletSol`, local and global relations, exact `2 × 2` algebraic
elimination `heat4_system_solve` (independent of `ν₂, ν₃`), contour deformation and vanishing of
`q̂(±k, T)` yielding `soln_heat_centered4_eq_sol`, and ODE uniqueness `eq_of_isHeat4DirichletSol`.
Formalized under standard Lean axioms.

## Main declarations

* `heat4Dispersion`, `heat4Dispersion_ofReal_eq`, `heat4Dispersion_eq_of_sum_inv_eq`,
  `heat4SymmPlus`, `heat4SymmMinus`: fourth-order dispersion relation, nonnegativity on `ℝ`, and
  spectral symmetries.
* `IsHeat4DirichletSol`, `heat4Dirichlet_benchmark_quartic`, `localRelation_heat4Dirichlet`,
  `globalRelation_heat4Dirichlet`, `heat4_boundary_sum_eq`, `heat4_system_solve`: fourth-order
  Dirichlet IBVP, nontrivial quartic inhabitant, local/global relations, and algebraic elimination.
* `heat4BoundaryContrib`, `heat4UpperIntegrand`, `heat4LowerIntegrand`,
  `soln_heat_centered4_eq_sol`, `eq_of_isHeat4DirichletSol`: SD-UTM integral representation and
  ODE uniqueness.

## Source correspondence

* `main.tex` (§5.3, lines 1397–1470):
  - `\eqref{heat_centered4}`, `\eqref{qxx_left1}`–`\eqref{qxx_right2}`: `IsHeat4DirichletSol`,
    `heat4_boundary_sum_eq`.
  - `\eqref{GR_heat_centered4}` (lines 1405–1411): `heat4BoundaryF`, `heat4BoundaryG`,
    `globalRelation_heat4Dirichlet`.
  - `\eqref{W_heat_centered4}` and lines 1425–1428 (`ν₁, ν₂, ν₃`): `heat4Dispersion`,
    `heat4SymmArgPlus`, `heat4SymmArgMinus`, `heat4SymmPlus`, `heat4SymmMinus`.
  - `\eqref{heat_centered4_system}` and `\eqref{soln_heat_centered4}` (lines 1455–1470):
    `heat4Kernel`, `heat4DerivKernel`, `heat4_system_solve`, `heat4BoundaryContrib`,
    `heat4UpperIntegrand`, `heat4LowerIntegrand`, `soln_heat_centered4_eq_sol`.

## Formalization notes

See `HeatHigherOrderRemarks` for the Remark 5.2 stencil analysis.
-/

public section

namespace Papers.arxiv_2112_01631

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Interval Real

private lemma intCast_add_one_mul_ofReal {h L : ℝ} {N : ℕ} (hL_eq : ((N : ℝ) + 1) * h = L) :
    (((N : ℤ) + 1 : ℤ) : ℂ) * (h : ℂ) = (L : ℂ) :=
  mod_cast (by push_cast; exact hL_eq : (((N : ℤ) + 1 : ℤ) : ℝ) * h = L)

private lemma exp_neg_mul_exp_cancel (a : ℂ) : exp (-a) * exp a = 1 := by
  rw [← Complex.exp_add, neg_add_cancel, exp_zero]

/-! ### 1. Fourth-Order Dispersion Relation, Nonnegativity, and Symmetries -/

section Dispersion

/-- Fourth-order centered semidiscrete heat dispersion relation:
`W_4(k) = (e^{-2ikh} - 16 e^{-ikh} + 30 - 16 e^{ikh} + e^{2ikh}) / (12 h^2)`. -/
def heat4Dispersion (h : ℝ) (k : ℂ) : ℂ :=
  (exp (-2 * I * k * (h : ℂ)) - 16 * exp (-I * k * (h : ℂ)) + 30 -
    16 * exp (I * k * (h : ℂ)) + exp (2 * I * k * (h : ℂ))) / (12 * (h : ℂ) ^ 2)

/-- Definitional formula for `heat4Dispersion`. -/
theorem heat4Dispersion_def (h : ℝ) :
    heat4Dispersion h = fun k ↦ (exp (-2 * I * k * (h : ℂ)) - 16 * exp (-I * k * (h : ℂ)) + 30 -
      16 * exp (I * k * (h : ℂ)) + exp (2 * I * k * (h : ℂ))) / (12 * (h : ℂ) ^ 2) := by rfl

/-- Evaluation of `heat4Dispersion`. -/
@[simp, grind =]
theorem heat4Dispersion_apply (h : ℝ) (k : ℂ) :
    heat4Dispersion h k = (exp (-2 * I * k * (h : ℂ)) - 16 * exp (-I * k * (h : ℂ)) + 30 -
      16 * exp (I * k * (h : ℂ)) + exp (2 * I * k * (h : ℂ))) / (12 * (h : ℂ) ^ 2) := by rfl

/-- Cosine factorization `W_4(k) = 4 (1 - cos(kh)) (7 - cos(kh)) / (12 h^2)`. -/
theorem heat4Dispersion_eq_cos (h : ℝ) (k : ℂ) :
    heat4Dispersion h k =
      4 * (1 - cos (k * (h : ℂ))) * (7 - cos (k * (h : ℂ))) / (12 * (h : ℂ) ^ 2) := by
  rw [heat4Dispersion_apply, Complex.cos,
    show -(k * (h : ℂ)) * I = -I * k * (h : ℂ) by ring,
    show k * (h : ℂ) * I = I * k * (h : ℂ) by ring]
  have he2 : exp (2 * I * k * (h : ℂ)) = exp (I * k * (h : ℂ)) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hem2 : exp (-2 * I * k * (h : ℂ)) = exp (-I * k * (h : ℂ)) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h1 : exp (I * k * (h : ℂ)) * exp (-I * k * (h : ℂ)) = 1 := by
    rw [← Complex.exp_add, show I * k * (h : ℂ) + -I * k * (h : ℂ) = 0 by ring, exp_zero]
  rw [he2, hem2]
  congr 1
  linear_combination -2 * h1

/-- Bridge to second-order dispersion: `W_4(k) = W_2(k) * (7 - cos(kh)) / 6`. -/
theorem heat4Dispersion_eq_heatDispersion_mul (h : ℝ) (k : ℂ) :
    heat4Dispersion h k = heatDispersion h k * (7 - cos (k * (h : ℂ))) / 6 := by
  rw [heat4Dispersion_eq_cos, heatDispersion_eq_two_mul_one_sub_cos]; ring

/-- Symmetry `W_4(-k) = W_4(k)` corresponding to `ν₁(k) = -k`. -/
theorem heat4Dispersion_neg (h : ℝ) (k : ℂ) : heat4Dispersion h (-k) = heat4Dispersion h k := by
  simp only [heat4Dispersion_eq_cos, neg_mul, Complex.cos_neg]

/-- Function-level `2π / h`-periodicity of `heat4Dispersion`. -/
theorem heat4Dispersion_periodic (h : ℝ) :
    Function.Periodic (heat4Dispersion h) (2 * (π : ℂ) / (h : ℂ)) := fun k ↦ by
  have h1 := periodic_exp_I_mul_int h 1 k
  have hm1 := periodic_exp_neg_I_mul_int h 1 k
  have h2 := periodic_exp_I_mul_int h 2 k
  have hm2 := periodic_exp_neg_I_mul_int h 2 k
  simp only [Int.cast_one, Int.cast_ofNat, mul_one] at h1 hm1 h2 hm2
  have h2' : 2 * I * (k + 2 * (π : ℂ) / (h : ℂ)) * (h : ℂ) =
      I * (k + 2 * (π : ℂ) / (h : ℂ)) * 2 * (h : ℂ) := by ring
  have h2'' : 2 * I * k * (h : ℂ) = I * k * 2 * (h : ℂ) := by ring
  have hm2' : -2 * I * (k + 2 * (π : ℂ) / (h : ℂ)) * (h : ℂ) =
      -I * (k + 2 * (π : ℂ) / (h : ℂ)) * 2 * (h : ℂ) := by ring
  have hm2'' : -2 * I * k * (h : ℂ) = -I * k * 2 * (h : ℂ) := by ring
  simp only [heat4Dispersion_apply, h1, hm1, h2', h2'', h2, hm2', hm2'', hm2]

/-- `heat4Dispersion h` is entire in `k`. -/
@[fun_prop]
theorem differentiable_heat4Dispersion (h : ℝ) : Differentiable ℂ (heat4Dispersion h) := by
  rw [heat4Dispersion_def]; fun_prop

/-- Continuity of `heat4Dispersion h`. -/
@[fun_prop]
theorem continuous_heat4Dispersion (h : ℝ) : Continuous (heat4Dispersion h) :=
  (differentiable_heat4Dispersion h).continuous

/-- Real-argument formula `W_4(x) = 4 (1 - cos(xh)) (7 - cos(xh)) / (12 h^2)` for `x : ℝ`. -/
theorem heat4Dispersion_ofReal_eq (h x : ℝ) :
    heat4Dispersion h (x : ℂ) =
      ((4 * (1 - Real.cos (x * h)) * (7 - Real.cos (x * h)) / (12 * h ^ 2) : ℝ) : ℂ) := by
  rw [heat4Dispersion_eq_cos, ← ofReal_mul, ← ofReal_cos]; push_cast; rfl

/-- Nonnegativity of `Re(W_4(x))` for real wavenumbers `x : ℝ`. -/
theorem heat4Dispersion_ofReal_re_nonneg (h x : ℝ) : 0 ≤ (heat4Dispersion h (x : ℂ)).re := by
  rw [heat4Dispersion_ofReal_eq, ofReal_re]
  have hc₁ : 0 ≤ 1 - Real.cos (x * h) := sub_nonneg.mpr (Real.cos_le_one _)
  have hc₂ : 0 ≤ 7 - Real.cos (x * h) := by linarith [Real.cos_le_one (x * h)]
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc₁) hc₂) (by positivity)

/-- Every real wavenumber `x : ℝ` lies in the decay sector `{k | Re(-W_4(k)) ≤ 0}`. -/
theorem neg_heat4Dispersion_ofReal_re_nonpos (h x : ℝ) : (-heat4Dispersion h (x : ℂ)).re ≤ 0 := by
  rw [neg_re, neg_nonpos]; exact heat4Dispersion_ofReal_re_nonneg h x

/-- Equivalence between `z + z⁻¹ = 16 - (z₁ + z₁⁻¹)` and the quadratic
`z^2 - (16 - z₁ - z₁⁻¹) z + 1 = 0` for `z ≠ 0`. -/
theorem sum_inv_eq_iff_quadratic {z z₁ : ℂ} (hz : z ≠ 0) :
    z + z⁻¹ = 16 - (z₁ + z₁⁻¹) ↔ z ^ 2 - (16 - z₁ - z₁⁻¹) * z + 1 = 0 := by
  constructor <;> intro h
  · have hm := congrArg (· * z) h
    rw [add_mul, inv_mul_cancel₀ hz] at hm
    linear_combination hm
  · apply mul_right_cancel₀ hz
    rw [add_mul, inv_mul_cancel₀ hz]
    linear_combination h

/-- Algebraic symmetry invariance of the fourth-order dispersion numerator: whenever `z ≠ 0`,
`z₁ = exp (I * k * h)`, and `z + z⁻¹ = 16 - (z₁ + z₁⁻¹)`, the Laurent polynomials match. -/
theorem heat4Dispersion_eq_of_sum_inv_eq {h : ℝ} {k z : ℂ} (hz : z ≠ 0)
    (hsum : z + z⁻¹ = 16 - (exp (I * k * (h : ℂ)) + (exp (I * k * (h : ℂ)))⁻¹)) :
    let z₁ := exp (I * k * (h : ℂ))
    (z⁻¹ ^ 2 - 16 * z⁻¹ + 30 - 16 * z + z ^ 2) =
      (z₁⁻¹ ^ 2 - 16 * z₁⁻¹ + 30 - 16 * z₁ + z₁ ^ 2) := by
  intro z₁
  have hz₁ : z₁ ≠ 0 := exp_ne_zero _
  have h1' : z⁻¹ ^ 2 - 16 * z⁻¹ + 30 - 16 * z + z ^ 2 =
      (z + z⁻¹) ^ 2 - 16 * (z + z⁻¹) + 28 := by
    have := mul_inv_cancel₀ hz
    linear_combination -2 * this
  have h2' : z₁⁻¹ ^ 2 - 16 * z₁⁻¹ + 30 - 16 * z₁ + z₁ ^ 2 =
      (z₁ + z₁⁻¹) ^ 2 - 16 * (z₁ + z₁⁻¹) + 28 := by
    have := mul_inv_cancel₀ hz₁
    linear_combination -2 * this
  rw [h1', h2', hsum]; ring

/-- Log argument for the `+` branch of the nontrivial fourth-order dispersion symmetry `ν₂(k)`. -/
def heat4SymmArgPlus (h : ℝ) (k : ℂ) : ℂ :=
  (exp (-I * k * (h : ℂ)) / 2) *
    (16 * exp (I * k * (h : ℂ)) - exp (2 * I * k * (h : ℂ)) - 1 +
      Complex.sqrt ((-16 * exp (I * k * (h : ℂ)) + exp (2 * I * k * (h : ℂ)) + 1) ^ 2 -
        4 * exp (2 * I * k * (h : ℂ))))

/-- Definitional formula for `heat4SymmArgPlus`. -/
theorem heat4SymmArgPlus_def (h : ℝ) :
    heat4SymmArgPlus h = fun k ↦ (exp (-I * k * (h : ℂ)) / 2) *
      (16 * exp (I * k * (h : ℂ)) - exp (2 * I * k * (h : ℂ)) - 1 +
        Complex.sqrt ((-16 * exp (I * k * (h : ℂ)) + exp (2 * I * k * (h : ℂ)) + 1) ^ 2 -
          4 * exp (2 * I * k * (h : ℂ)))) := by rfl

/-- Evaluation of `heat4SymmArgPlus`. -/
@[simp, grind =]
theorem heat4SymmArgPlus_apply (h : ℝ) (k : ℂ) :
    heat4SymmArgPlus h k = (exp (-I * k * (h : ℂ)) / 2) *
      (16 * exp (I * k * (h : ℂ)) - exp (2 * I * k * (h : ℂ)) - 1 +
        Complex.sqrt ((-16 * exp (I * k * (h : ℂ)) + exp (2 * I * k * (h : ℂ)) + 1) ^ 2 -
          4 * exp (2 * I * k * (h : ℂ)))) := by rfl

/-- Log argument for the `-` branch of the nontrivial fourth-order dispersion symmetry `ν₃(k)`. -/
def heat4SymmArgMinus (h : ℝ) (k : ℂ) : ℂ :=
  (exp (-I * k * (h : ℂ)) / 2) *
    (16 * exp (I * k * (h : ℂ)) - exp (2 * I * k * (h : ℂ)) - 1 -
      Complex.sqrt ((-16 * exp (I * k * (h : ℂ)) + exp (2 * I * k * (h : ℂ)) + 1) ^ 2 -
        4 * exp (2 * I * k * (h : ℂ))))

/-- Definitional formula for `heat4SymmArgMinus`. -/
theorem heat4SymmArgMinus_def (h : ℝ) :
    heat4SymmArgMinus h = fun k ↦ (exp (-I * k * (h : ℂ)) / 2) *
      (16 * exp (I * k * (h : ℂ)) - exp (2 * I * k * (h : ℂ)) - 1 -
        Complex.sqrt ((-16 * exp (I * k * (h : ℂ)) + exp (2 * I * k * (h : ℂ)) + 1) ^ 2 -
          4 * exp (2 * I * k * (h : ℂ)))) := by rfl

/-- Evaluation of `heat4SymmArgMinus`. -/
@[simp, grind =]
theorem heat4SymmArgMinus_apply (h : ℝ) (k : ℂ) :
    heat4SymmArgMinus h k = (exp (-I * k * (h : ℂ)) / 2) *
      (16 * exp (I * k * (h : ℂ)) - exp (2 * I * k * (h : ℂ)) - 1 -
        Complex.sqrt ((-16 * exp (I * k * (h : ℂ)) + exp (2 * I * k * (h : ℂ)) + 1) ^ 2 -
          4 * exp (2 * I * k * (h : ℂ)))) := by rfl

/-- Second nontrivial dispersion symmetry `ν₂(k) = (i / h) log(heat4SymmArgPlus h k)`. -/
def heat4SymmPlus (h : ℝ) (k : ℂ) : ℂ := (I / (h : ℂ)) * Complex.log (heat4SymmArgPlus h k)

/-- Definitional formula for `heat4SymmPlus`. -/
theorem heat4SymmPlus_def (h : ℝ) :
    heat4SymmPlus h = fun k ↦ (I / (h : ℂ)) * Complex.log (heat4SymmArgPlus h k) := by rfl

/-- Evaluation of `heat4SymmPlus`. -/
@[simp, grind =]
theorem heat4SymmPlus_apply (h : ℝ) (k : ℂ) :
    heat4SymmPlus h k = (I / (h : ℂ)) * Complex.log (heat4SymmArgPlus h k) := by rfl

/-- Third nontrivial dispersion symmetry `ν₃(k) = (i / h) log(heat4SymmArgMinus h k)`. -/
def heat4SymmMinus (h : ℝ) (k : ℂ) : ℂ := (I / (h : ℂ)) * Complex.log (heat4SymmArgMinus h k)

/-- Definitional formula for `heat4SymmMinus`. -/
theorem heat4SymmMinus_def (h : ℝ) :
    heat4SymmMinus h = fun k ↦ (I / (h : ℂ)) * Complex.log (heat4SymmArgMinus h k) := by rfl

/-- Evaluation of `heat4SymmMinus`. -/
@[simp, grind =]
theorem heat4SymmMinus_apply (h : ℝ) (k : ℂ) :
    heat4SymmMinus h k = (I / (h : ℂ)) * Complex.log (heat4SymmArgMinus h k) := by rfl

/-- The two `ν_{2,3}` exponential roots multiply to `1`, hence never vanish. -/
theorem heat4SymmArgPlus_mul_minus (h : ℝ) (k : ℂ) :
    heat4SymmArgPlus h k * heat4SymmArgMinus h k = 1 := by
  rw [heat4SymmArgPlus_apply, heat4SymmArgMinus_apply]
  have hsq := Complex.sq_sqrt ((-16 * exp (I * k * (h : ℂ)) + exp (2 * I * k * (h : ℂ)) + 1) ^ 2 -
    4 * exp (2 * I * k * (h : ℂ)))
  have he2 : exp (2 * I * k * (h : ℂ)) = exp (I * k * (h : ℂ)) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hcan : exp (-I * k * (h : ℂ)) * exp (I * k * (h : ℂ)) = 1 := by
    rw [← Complex.exp_add, show -I * k * (h : ℂ) + I * k * (h : ℂ) = 0 by ring, exp_zero]
  rw [show (exp (-I * k * (h : ℂ)) / 2) * (16 * exp (I * k * (h : ℂ)) - exp (2 * I * k * (h : ℂ))
      - 1 + _) * ((exp (-I * k * (h : ℂ)) / 2) * (16 * exp (I * k * (h : ℂ)) -
      exp (2 * I * k * (h : ℂ)) - 1 - _)) = (exp (-I * k * (h : ℂ)) ^ 2 / 4) *
      ((16 * exp (I * k * (h : ℂ)) - exp (2 * I * k * (h : ℂ)) - 1) ^ 2 -
      Complex.sqrt ((-16 * exp (I * k * (h : ℂ)) + exp (2 * I * k * (h : ℂ)) + 1) ^ 2 -
        4 * exp (2 * I * k * (h : ℂ))) ^ 2) by ring, hsq, he2]
  have hc2 : exp (-I * k * (h : ℂ)) ^ 2 * exp (I * k * (h : ℂ)) ^ 2 = 1 := by
    rw [← mul_pow, hcan, one_pow]
  linear_combination hc2

/-- Nonvanishing of `heat4SymmArgPlus h k` for all `h : ℝ`, `k : ℂ`. -/
theorem heat4SymmArgPlus_ne_zero (h : ℝ) (k : ℂ) : heat4SymmArgPlus h k ≠ 0 := fun h0 ↦ by
  have hm := heat4SymmArgPlus_mul_minus h k; rw [h0, zero_mul] at hm; exact zero_ne_one hm

/-- Nonvanishing of `heat4SymmArgMinus h k` for all `h : ℝ`, `k : ℂ`. -/
theorem heat4SymmArgMinus_ne_zero (h : ℝ) (k : ℂ) : heat4SymmArgMinus h k ≠ 0 := fun h0 ↦ by
  have hm := heat4SymmArgPlus_mul_minus h k; rw [h0, mul_zero] at hm; exact zero_ne_one hm

/-- Sum-reciprocal symmetry equation satisfied by `z = exp (I * heat4SymmPlus h k * h)`. -/
theorem heat4SymmPlus_sum_inv_eq {h : ℝ} (hh : h ≠ 0) (k : ℂ) :
    let z := exp (I * heat4SymmPlus h k * (h : ℂ))
    let z₁ := exp (I * k * (h : ℂ))
    z + z⁻¹ = 16 - (z₁ + z₁⁻¹) := by
  intro z z₁
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh
  have hexp' : I * heat4SymmPlus h k * (h : ℂ) = -Complex.log (heat4SymmArgPlus h k) := by
    rw [heat4SymmPlus_apply]; field_simp [hh']
    linear_combination Complex.log (heat4SymmArgPlus h k) * I_sq
  have hz : z = (heat4SymmArgPlus h k)⁻¹ := by
    dsimp only [z]; rw [hexp', exp_neg, Complex.exp_log (heat4SymmArgPlus_ne_zero h k)]
  have hrec : (heat4SymmArgPlus h k)⁻¹ = heat4SymmArgMinus h k :=
    inv_eq_of_mul_eq_one_right (heat4SymmArgPlus_mul_minus h k)
  rw [hz, inv_inv, hrec, heat4SymmArgPlus_apply, heat4SymmArgMinus_apply]
  have hcan : exp (-I * k * (h : ℂ)) * exp (I * k * (h : ℂ)) = 1 := by
    rw [← Complex.exp_add, show -I * k * (h : ℂ) + I * k * (h : ℂ) = 0 by ring, exp_zero]
  have he2 : exp (2 * I * k * (h : ℂ)) = exp (I * k * (h : ℂ)) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hz₁ : z₁⁻¹ = exp (-I * k * (h : ℂ)) := by rw [← exp_neg]; congr 1; ring
  rw [hz₁, he2]
  dsimp only [z₁]
  linear_combination 16 * hcan - hcan * exp (I * k * (h : ℂ))

/-- Sum-reciprocal symmetry equation satisfied by `z = exp (I * heat4SymmMinus h k * h)`. -/
theorem heat4SymmMinus_sum_inv_eq {h : ℝ} (hh : h ≠ 0) (k : ℂ) :
    let z := exp (I * heat4SymmMinus h k * (h : ℂ))
    let z₁ := exp (I * k * (h : ℂ))
    z + z⁻¹ = 16 - (z₁ + z₁⁻¹) := by
  intro z z₁
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh
  have hexp : I * heat4SymmMinus h k * (h : ℂ) = -Complex.log (heat4SymmArgMinus h k) := by
    rw [heat4SymmMinus_apply]; field_simp [hh']
    linear_combination Complex.log (heat4SymmArgMinus h k) * I_sq
  have hz : z = (heat4SymmArgMinus h k)⁻¹ := by
    dsimp only [z]; rw [hexp, exp_neg, Complex.exp_log (heat4SymmArgMinus_ne_zero h k)]
  have hrec : (heat4SymmArgMinus h k)⁻¹ = heat4SymmArgPlus h k :=
    inv_eq_of_mul_eq_one_left (heat4SymmArgPlus_mul_minus h k)
  rw [hz, inv_inv, hrec, add_comm]
  have hp := heat4SymmPlus_sum_inv_eq hh k
  have hh'' : I * heat4SymmPlus h k * (h : ℂ) = -Complex.log (heat4SymmArgPlus h k) := by
    rw [heat4SymmPlus_apply]; field_simp [hh']
    linear_combination Complex.log (heat4SymmArgPlus h k) * I_sq
  have hzp : exp (I * heat4SymmPlus h k * (h : ℂ)) = (heat4SymmArgPlus h k)⁻¹ := by
    rw [hh'', exp_neg, Complex.exp_log (heat4SymmArgPlus_ne_zero h k)]
  have hzm : (heat4SymmArgPlus h k)⁻¹ = heat4SymmArgMinus h k :=
    inv_eq_of_mul_eq_one_right (heat4SymmArgPlus_mul_minus h k)
  dsimp only at hp
  rw [hzp, inv_inv, hzm] at hp
  exact hp

private theorem heat4Dispersion_eq_of_exp_sum_inv_eq {h : ℝ} {k ν : ℂ}
    (hsum : exp (I * ν * (h : ℂ)) + (exp (I * ν * (h : ℂ)))⁻¹ =
      16 - (exp (I * k * (h : ℂ)) + (exp (I * k * (h : ℂ)))⁻¹)) :
    heat4Dispersion h ν = heat4Dispersion h k := by
  have heq := heat4Dispersion_eq_of_sum_inv_eq (exp_ne_zero (I * ν * (h : ℂ))) hsum
  have hexp (ζ : ℂ) :
      (exp (I * ζ * (h : ℂ)))⁻¹ ^ 2 - 16 * (exp (I * ζ * (h : ℂ)))⁻¹ + 30 -
        16 * exp (I * ζ * (h : ℂ)) + exp (I * ζ * (h : ℂ)) ^ 2 =
      exp (-2 * I * ζ * (h : ℂ)) - 16 * exp (-I * ζ * (h : ℂ)) + 30 -
        16 * exp (I * ζ * (h : ℂ)) + exp (2 * I * ζ * (h : ℂ)) := by
    have hm1 : (exp (I * ζ * (h : ℂ)))⁻¹ = exp (-I * ζ * (h : ℂ)) := by
      rw [← exp_neg]; congr 1; ring
    have hm2 : exp (-I * ζ * (h : ℂ)) ^ 2 = exp (-2 * I * ζ * (h : ℂ)) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hp2 : exp (I * ζ * (h : ℂ)) ^ 2 = exp (2 * I * ζ * (h : ℂ)) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hm1, hm2, hp2]
  simp only [heat4Dispersion_apply, ← hexp, heq]

/-- Dispersion invariance `W_4(ν₂(k)) = W_4(k)` for `h ≠ 0`. -/
theorem heat4Dispersion_heat4SymmPlus {h : ℝ} (hh : h ≠ 0) (k : ℂ) :
    heat4Dispersion h (heat4SymmPlus h k) = heat4Dispersion h k :=
  heat4Dispersion_eq_of_exp_sum_inv_eq (heat4SymmPlus_sum_inv_eq hh k)

/-- Dispersion invariance `W_4(ν₃(k)) = W_4(k)` for `h ≠ 0`. -/
theorem heat4Dispersion_heat4SymmMinus {h : ℝ} (hh : h ≠ 0) (k : ℂ) :
    heat4Dispersion h (heat4SymmMinus h k) = heat4Dispersion h k :=
  heat4Dispersion_eq_of_exp_sum_inv_eq (heat4SymmMinus_sum_inv_eq hh k)

end Dispersion

/-! ### 2. Semidiscrete Problem, Local/Global Relations, and `2 × 2` Elimination -/

section GlobalRelation

/-- Fourth-order centered semidiscrete Dirichlet heat problem with fourth-order second- and
fourth-derivative boundary discretizations on `1 ≤ n ≤ N`, `t ∈ [0, T]`. -/
def IsHeat4DirichletSol (h : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₀ du₀ ddu₀ v₀ dv₀ ddv₀ : ℝ → ℂ)
    (T : ℝ) (q : ℤ → ℝ → ℂ) : Prop :=
  (∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ∀ t ∈ Icc (0 : ℝ) T,
    HasDerivAt (q n) ((-q (n - 2) t + 16 * q (n - 1) t - 30 * q n t + 16 * q (n + 1) t -
      q (n + 2) t) / (12 * (h : ℂ) ^ 2)) t) ∧
  (∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), q n 0 = φ n) ∧
  (∀ t ∈ Icc (0 : ℝ) T, q 0 t = u₀ t) ∧
  (∀ t ∈ Icc (0 : ℝ) T, q ((N : ℤ) + 1) t = v₀ t) ∧
  (∀ t ∈ Icc (0 : ℝ) T,
    (-q (-2) t + 16 * q (-1) t - 30 * q 0 t + 16 * q 1 t - q 2 t) / (12 * (h : ℂ) ^ 2) =
      du₀ t) ∧
  (∀ t ∈ Icc (0 : ℝ) T,
    (q (-2) t + 2 * q (-1) t - 6 * q 0 t + 2 * q 1 t + q 2 t) / (6 * (h : ℂ) ^ 2) =
      du₀ t + ((h : ℂ) ^ 2 / 4) * ddu₀ t) ∧
  (∀ t ∈ Icc (0 : ℝ) T,
    (-q ((N : ℤ) - 1) t + 16 * q (N : ℤ) t - 30 * q ((N : ℤ) + 1) t + 16 * q ((N : ℤ) + 2) t -
      q ((N : ℤ) + 3) t) / (12 * (h : ℂ) ^ 2) = dv₀ t) ∧
  (∀ t ∈ Icc (0 : ℝ) T,
    (q ((N : ℤ) - 1) t + 2 * q (N : ℤ) t - 6 * q ((N : ℤ) + 1) t + 2 * q ((N : ℤ) + 2) t +
      q ((N : ℤ) + 3) t) / (6 * (h : ℂ) ^ 2) = dv₀ t + ((h : ℂ) ^ 2 / 4) * ddv₀ t)

/-- Definitional equality for `IsHeat4DirichletSol`. -/
theorem isHeat4DirichletSol_def (h : ℝ) (N : ℕ) (φ : ℤ → ℂ)
    (u₀ du₀ ddu₀ v₀ dv₀ ddv₀ : ℝ → ℂ) (T : ℝ) :
    IsHeat4DirichletSol h N φ u₀ du₀ ddu₀ v₀ dv₀ ddv₀ T = fun q ↦
      (∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ∀ t ∈ Icc (0 : ℝ) T,
        HasDerivAt (q n) ((-q (n - 2) t + 16 * q (n - 1) t - 30 * q n t + 16 * q (n + 1) t -
          q (n + 2) t) / (12 * (h : ℂ) ^ 2)) t) ∧
      (∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), q n 0 = φ n) ∧
      (∀ t ∈ Icc (0 : ℝ) T, q 0 t = u₀ t) ∧
      (∀ t ∈ Icc (0 : ℝ) T, q ((N : ℤ) + 1) t = v₀ t) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        (-q (-2) t + 16 * q (-1) t - 30 * q 0 t + 16 * q 1 t - q 2 t) / (12 * (h : ℂ) ^ 2) =
          du₀ t) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        (q (-2) t + 2 * q (-1) t - 6 * q 0 t + 2 * q 1 t + q 2 t) / (6 * (h : ℂ) ^ 2) =
          du₀ t + ((h : ℂ) ^ 2 / 4) * ddu₀ t) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        (-q ((N : ℤ) - 1) t + 16 * q (N : ℤ) t - 30 * q ((N : ℤ) + 1) t +
          16 * q ((N : ℤ) + 2) t - q ((N : ℤ) + 3) t) / (12 * (h : ℂ) ^ 2) = dv₀ t) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        (q ((N : ℤ) - 1) t + 2 * q (N : ℤ) t - 6 * q ((N : ℤ) + 1) t + 2 * q ((N : ℤ) + 2) t +
          q ((N : ℤ) + 3) t) / (6 * (h : ℂ) ^ 2) = dv₀ t + ((h : ℂ) ^ 2 / 4) * ddv₀ t) := by
  rfl

/-- Definitional equivalence for `IsHeat4DirichletSol`. -/
@[simp, grind =]
theorem isHeat4DirichletSol_iff (h : ℝ) (N : ℕ) (φ : ℤ → ℂ)
    (u₀ du₀ ddu₀ v₀ dv₀ ddv₀ : ℝ → ℂ) (T : ℝ) (q : ℤ → ℝ → ℂ) :
    IsHeat4DirichletSol h N φ u₀ du₀ ddu₀ v₀ dv₀ ddv₀ T q ↔
      (∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ∀ t ∈ Icc (0 : ℝ) T,
        HasDerivAt (q n) ((-q (n - 2) t + 16 * q (n - 1) t - 30 * q n t + 16 * q (n + 1) t -
          q (n + 2) t) / (12 * (h : ℂ) ^ 2)) t) ∧
      (∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), q n 0 = φ n) ∧
      (∀ t ∈ Icc (0 : ℝ) T, q 0 t = u₀ t) ∧
      (∀ t ∈ Icc (0 : ℝ) T, q ((N : ℤ) + 1) t = v₀ t) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        (-q (-2) t + 16 * q (-1) t - 30 * q 0 t + 16 * q 1 t - q 2 t) / (12 * (h : ℂ) ^ 2) =
          du₀ t) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        (q (-2) t + 2 * q (-1) t - 6 * q 0 t + 2 * q 1 t + q 2 t) / (6 * (h : ℂ) ^ 2) =
          du₀ t + ((h : ℂ) ^ 2 / 4) * ddu₀ t) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        (-q ((N : ℤ) - 1) t + 16 * q (N : ℤ) t - 30 * q ((N : ℤ) + 1) t +
          16 * q ((N : ℤ) + 2) t - q ((N : ℤ) + 3) t) / (12 * (h : ℂ) ^ 2) = dv₀ t) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        (q ((N : ℤ) - 1) t + 2 * q (N : ℤ) t - 6 * q ((N : ℤ) + 1) t + 2 * q ((N : ℤ) + 2) t +
          q ((N : ℤ) + 3) t) / (6 * (h : ℂ) ^ 2) = dv₀ t + ((h : ℂ) ^ 2 / 4) * ddv₀ t) := by
  rfl

/-- Intended-domain non-vacuity check: the exact quartic heat solution
`q_n(t) = (n h)^4 + 12 (n h)^2 t + 12 t^2` solves `IsHeat4DirichletSol` with nonvanishing
`du₀, ddu₀, dv₀, ddv₀`. -/
theorem heat4Dirichlet_benchmark_quartic {h L : ℝ} (hh : h ≠ 0) (N : ℕ)
    (hL_eq : ((N : ℝ) + 1) * h = L) (T : ℝ) :
    let q : ℤ → ℝ → ℂ := fun n t ↦
      ((n : ℂ) * (h : ℂ)) ^ 4 + 12 * ((n : ℂ) * (h : ℂ)) ^ 2 * (t : ℂ) + 12 * (t : ℂ) ^ 2
    IsHeat4DirichletSol h N (fun n ↦ ((n : ℂ) * (h : ℂ)) ^ 4)
      (fun t ↦ 12 * (t : ℂ) ^ 2) (fun t ↦ 24 * (t : ℂ)) (fun _ ↦ 24)
      (fun t ↦ (L : ℂ) ^ 4 + 12 * (L : ℂ) ^ 2 * (t : ℂ) + 12 * (t : ℂ) ^ 2)
      (fun t ↦ 12 * (L : ℂ) ^ 2 + 24 * (t : ℂ)) (fun _ ↦ 24) T q := by
  intro q
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh
  have hL' := intCast_add_one_mul_ofReal hL_eq
  have hd_eq (m : ℤ) (t : ℝ) :
      (-q (m - 2) t + 16 * q (m - 1) t - 30 * q m t + 16 * q (m + 1) t - q (m + 2) t) /
        (12 * (h : ℂ) ^ 2) = 12 * ((m : ℂ) * (h : ℂ)) ^ 2 + 24 * (t : ℂ) := by
    dsimp only [q]; push_cast; field_simp [hh']; ring
  have hd2_eq (m : ℤ) (t : ℝ) :
      (q (m - 2) t + 2 * q (m - 1) t - 6 * q m t + 2 * q (m + 1) t + q (m + 2) t) /
        (6 * (h : ℂ) ^ 2) =
      (12 * ((m : ℂ) * (h : ℂ)) ^ 2 + 24 * (t : ℂ)) + ((h : ℂ) ^ 2 / 4) * 24 := by
    dsimp only [q]; push_cast; field_simp [hh']; ring
  refine ⟨fun n _ t _ ↦ ?_, fun n _ ↦ by simp [q], fun t _ ↦ by simp [q], fun t _ ↦ by
    dsimp only [q]; rw [hL'], fun t _ ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · have hid : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) 1 t := by
      simpa using (hasDerivAt_const t (1 : ℂ)).fun_mul (ofRealCLM.hasDerivAt (x := t))
    have hsq : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ) ^ 2) (2 * (t : ℂ)) t := by
      simpa only [sq] using
        (hid.fun_mul hid).congr_deriv (by ring : 1 * (t : ℂ) + (t : ℂ) * 1 = 2 * (t : ℂ))
    have hder := ((hasDerivAt_const t (((n : ℂ) * (h : ℂ)) ^ 4)).add
      (hid.const_mul (12 * ((n : ℂ) * (h : ℂ)) ^ 2))).add (hsq.const_mul 12)
    rw [hd_eq n t]
    exact hder.congr_deriv (by ring)
  · simpa using hd_eq 0 t
  · simpa using hd2_eq 0 t
  · have hr := hd_eq ((N : ℤ) + 1) t
    rw [show (N : ℤ) + 1 - 2 = (N : ℤ) - 1 by ring, show (N : ℤ) + 1 - 1 = (N : ℤ) by ring,
      show (N : ℤ) + 1 + 1 = (N : ℤ) + 2 by ring,
      show (N : ℤ) + 1 + 2 = (N : ℤ) + 3 by ring, hL'] at hr
    exact hr
  · have hr := hd2_eq ((N : ℤ) + 1) t
    rw [show (N : ℤ) + 1 - 2 = (N : ℤ) - 1 by ring, show (N : ℤ) + 1 - 1 = (N : ℤ) by ring,
      show (N : ℤ) + 1 + 1 = (N : ℤ) + 2 by ring,
      show (N : ℤ) + 1 + 2 = (N : ℤ) + 3 by ring, hL'] at hr
    exact hr

/-- Left-boundary polynomial `f(k, T)` in the fourth-order global relation. -/
def heat4BoundaryF (h : ℝ) (f_m1 f_0 f_1 f_2 k : ℂ) : ℂ :=
  -exp (-I * k * (h : ℂ)) * f_m1 + 16 * exp (-I * k * (h : ℂ)) * f_0 -
    exp (-2 * I * k * (h : ℂ)) * f_0 + exp (I * k * (h : ℂ)) * f_1 - 16 * f_1 + f_2

/-- Definitional formula for `heat4BoundaryF`. -/
theorem heat4BoundaryF_def (h : ℝ) (f_m1 f_0 f_1 f_2 : ℂ) :
    heat4BoundaryF h f_m1 f_0 f_1 f_2 = fun k ↦
      -exp (-I * k * (h : ℂ)) * f_m1 + 16 * exp (-I * k * (h : ℂ)) * f_0 -
        exp (-2 * I * k * (h : ℂ)) * f_0 + exp (I * k * (h : ℂ)) * f_1 - 16 * f_1 + f_2 := by rfl

/-- Evaluation of `heat4BoundaryF`. -/
@[simp, grind =]
theorem heat4BoundaryF_apply (h : ℝ) (f_m1 f_0 f_1 f_2 k : ℂ) :
    heat4BoundaryF h f_m1 f_0 f_1 f_2 k =
      -exp (-I * k * (h : ℂ)) * f_m1 + 16 * exp (-I * k * (h : ℂ)) * f_0 -
        exp (-2 * I * k * (h : ℂ)) * f_0 + exp (I * k * (h : ℂ)) * f_1 - 16 * f_1 + f_2 := by rfl

/-- Right-boundary polynomial `g(k, T)` in the fourth-order global relation. -/
def heat4BoundaryG (h : ℝ) (g_m2 g_m1 g_0 g_1 k : ℂ) : ℂ :=
  exp (-I * k * (h : ℂ)) * g_m1 + 16 * exp (I * k * (h : ℂ)) * g_0 -
    exp (2 * I * k * (h : ℂ)) * g_0 - exp (I * k * (h : ℂ)) * g_1 + g_m2 - 16 * g_m1

/-- Definitional formula for `heat4BoundaryG`. -/
theorem heat4BoundaryG_def (h : ℝ) (g_m2 g_m1 g_0 g_1 : ℂ) :
    heat4BoundaryG h g_m2 g_m1 g_0 g_1 = fun k ↦
      exp (-I * k * (h : ℂ)) * g_m1 + 16 * exp (I * k * (h : ℂ)) * g_0 -
        exp (2 * I * k * (h : ℂ)) * g_0 - exp (I * k * (h : ℂ)) * g_1 + g_m2 - 16 * g_m1 := by rfl

/-- Evaluation of `heat4BoundaryG`. -/
@[simp, grind =]
theorem heat4BoundaryG_apply (h : ℝ) (g_m2 g_m1 g_0 g_1 k : ℂ) :
    heat4BoundaryG h g_m2 g_m1 g_0 g_1 k =
      exp (-I * k * (h : ℂ)) * g_m1 + 16 * exp (I * k * (h : ℂ)) * g_0 -
        exp (2 * I * k * (h : ℂ)) * g_0 - exp (I * k * (h : ℂ)) * g_1 + g_m2 - 16 * g_m1 := by rfl

private def heat4Flux (h : ℝ) (k : ℂ) (q : ℤ → ℝ → ℂ) (τ : ℝ) (m : ℤ) : ℂ :=
  (exp (-I * k * (m : ℂ) * (h : ℂ)) * q (m - 2) τ -
    16 * exp (-I * k * (m : ℂ) * (h : ℂ)) * q (m - 1) τ +
    exp (-I * k * ((m + 1 : ℤ) : ℂ) * (h : ℂ)) * q (m - 1) τ -
    exp (-I * k * ((m - 2 : ℤ) : ℂ) * (h : ℂ)) * q m τ +
    16 * exp (-I * k * ((m - 1 : ℤ) : ℂ) * (h : ℂ)) * q m τ -
    exp (-I * k * ((m - 1 : ℤ) : ℂ) * (h : ℂ)) * q (m + 1) τ) / (12 * (h : ℂ) ^ 2)

/-- Local divergence relation for any node `n` satisfying the fourth-order centered heat ODE. -/
theorem localRelation_heat4_node {h : ℝ} {q : ℤ → ℝ → ℂ} {n : ℤ} {t : ℝ} (k : ℂ)
    (hqn : HasDerivAt (q n) ((-q (n - 2) t + 16 * q (n - 1) t - 30 * q n t +
      16 * q (n + 1) t - q (n + 2) t) / (12 * (h : ℂ) ^ 2)) t) :
    HasDerivAt (fun τ : ℝ ↦ exp (-I * k * (n : ℂ) * (h : ℂ)) *
        exp (heat4Dispersion h k * (τ : ℂ)) * q n τ)
      (exp (heat4Dispersion h k * (t : ℂ)) * shiftOp (fun m ↦
        (exp (-I * k * (m : ℂ) * (h : ℂ)) * q (m - 2) t -
          16 * exp (-I * k * (m : ℂ) * (h : ℂ)) * q (m - 1) t +
          exp (-I * k * ((m + 1 : ℤ) : ℂ) * (h : ℂ)) * q (m - 1) t -
          exp (-I * k * ((m - 2 : ℤ) : ℂ) * (h : ℂ)) * q m t +
          16 * exp (-I * k * ((m - 1 : ℤ) : ℂ) * (h : ℂ)) * q m t -
          exp (-I * k * ((m - 1 : ℤ) : ℂ) * (h : ℂ)) * q (m + 1) t) / (12 * (h : ℂ) ^ 2)) n) t := by
  refine hasDerivAt_exp_mul_shift hqn ?_
  have he (s : ℤ) : exp (-I * k * ((n + s : ℤ) : ℂ) * (h : ℂ)) =
      exp (-I * k * (n : ℂ) * (h : ℂ)) * exp (-I * k * (s : ℂ) * (h : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [shiftOp_apply, heat4Dispersion_apply]
  have hn1 : n + 1 - 2 = n + (-1) := by ring
  have hn2 : n + 1 - 1 = n := by ring
  have hn3 : n + 1 + 1 = n + 2 := by ring
  have hn4 : n - 1 = n + (-1) := by ring
  have hn5 : n - 2 = n + (-2) := by ring
  rw [hn1, hn2, hn3, hn4, hn5, he 1, he 2, he (-1), he (-2)]
  have hexp1 : exp (-I * k * ((1 : ℤ) : ℂ) * (h : ℂ)) = exp (-I * k * (h : ℂ)) := by
    congr 1; push_cast; ring
  have hexp2 : exp (-I * k * ((2 : ℤ) : ℂ) * (h : ℂ)) = exp (-2 * I * k * (h : ℂ)) := by
    congr 1; push_cast; ring
  have hexpm1 : exp (-I * k * ((-1 : ℤ) : ℂ) * (h : ℂ)) = exp (I * k * (h : ℂ)) := by
    congr 1; push_cast; ring
  have hexpm2 : exp (-I * k * ((-2 : ℤ) : ℂ) * (h : ℂ)) = exp (2 * I * k * (h : ℂ)) := by
    congr 1; push_cast; ring
  rw [hexp1, hexp2, hexpm1, hexpm2]
  ring

/-- Local divergence relation for `IsHeat4DirichletSol` on interior nodes `1 ≤ n ≤ N`. -/
theorem localRelation_heat4Dirichlet {h : ℝ} {N : ℕ} {φ : ℤ → ℂ}
    {u₀ du₀ ddu₀ v₀ dv₀ ddv₀ : ℝ → ℂ} {T : ℝ} {q : ℤ → ℝ → ℂ}
    (hq : IsHeat4DirichletSol h N φ u₀ du₀ ddu₀ v₀ dv₀ ddv₀ T q) (k : ℂ) {n : ℤ}
    (hn : n ∈ Finset.Icc (1 : ℤ) (N : ℤ)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivAt (fun τ : ℝ ↦ exp (-I * k * (n : ℂ) * (h : ℂ)) *
        exp (heat4Dispersion h k * (τ : ℂ)) * q n τ)
      (exp (heat4Dispersion h k * (t : ℂ)) * shiftOp (fun m ↦
        (exp (-I * k * (m : ℂ) * (h : ℂ)) * q (m - 2) t -
          16 * exp (-I * k * (m : ℂ) * (h : ℂ)) * q (m - 1) t +
          exp (-I * k * ((m + 1 : ℤ) : ℂ) * (h : ℂ)) * q (m - 1) t -
          exp (-I * k * ((m - 2 : ℤ) : ℂ) * (h : ℂ)) * q m t +
          16 * exp (-I * k * ((m - 1 : ℤ) : ℂ) * (h : ℂ)) * q m t -
          exp (-I * k * ((m - 1 : ℤ) : ℂ) * (h : ℂ)) * q (m + 1) t) / (12 * (h : ℂ) ^ 2)) n) t :=
  localRelation_heat4_node k (hq.1 n hn t ht)

/-- Algebraic elimination of symmetric boundary sums `f_{-1} + f_1` and `f_{-2} + f_2` from the
paired fourth-order second- and fourth-derivative boundary stencils. -/
theorem heat4_boundary_sum_eq {h : ℝ} (hh : (h : ℂ) ≠ 0) {f_m2 f_m1 f_0 f_1 f_2 dU ddU : ℂ}
    (h1 : (-f_m2 + 16 * f_m1 - 30 * f_0 + 16 * f_1 - f_2) / (12 * (h : ℂ) ^ 2) = dU)
    (h2 : (f_m2 + 2 * f_m1 - 6 * f_0 + 2 * f_1 + f_2) / (6 * (h : ℂ) ^ 2) =
      dU + ((h : ℂ) ^ 2 / 4) * ddU) :
    f_m1 + f_1 = 2 * f_0 + (h : ℂ) ^ 2 * dU + ((h : ℂ) ^ 4 / 12) * ddU ∧
    f_m2 + f_2 = 2 * f_0 + 4 * (h : ℂ) ^ 2 * dU + (4 / 3 : ℂ) * (h : ℂ) ^ 4 * ddU := by
  have hh2 : (h : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have he1 := (div_eq_iff (mul_ne_zero (by norm_num : (12 : ℂ) ≠ 0) hh2)).mp h1
  have he2 := (div_eq_iff (mul_ne_zero (by norm_num : (6 : ℂ) ≠ 0) hh2)).mp h2
  constructor
  · linear_combination (he1 + he2) / 18
  · linear_combination (8 * he2 - he1) / 9

private lemma heat4_ghost_eq {h : ℝ} {N : ℕ} {φ : ℤ → ℂ} {u₀ du₀ ddu₀ v₀ dv₀ ddv₀ : ℝ → ℂ}
    {T : ℝ} {q : ℤ → ℝ → ℂ} (hh : h ≠ 0)
    (hq : IsHeat4DirichletSol h N φ u₀ du₀ ddu₀ v₀ dv₀ ddv₀ T q) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) :
    q (-1) t = 2 * u₀ t - q 1 t + (h : ℂ) ^ 2 * du₀ t + ((h : ℂ) ^ 4 / 12) * ddu₀ t ∧
    q ((N : ℤ) + 2) t = 2 * v₀ t - q (N : ℤ) t + (h : ℂ) ^ 2 * dv₀ t +
      ((h : ℂ) ^ 4 / 12) * ddv₀ t := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh
  rcases hq with ⟨_, _, hq0, hqN1, hl1, hl2, hr1, hr2⟩
  have hsl := (heat4_boundary_sum_eq hh' (hl1 t ht) (hl2 t ht)).1
  have hsr := (heat4_boundary_sum_eq hh' (hr1 t ht) (hr2 t ht)).1
  rw [hq0 t ht] at hsl
  rw [hqN1 t ht] at hsr
  exact ⟨by linear_combination hsl, by linear_combination hsr⟩

/-- Fourth-order semidiscrete heat global relation for `IsHeat4DirichletSol` on `1 ≤ n ≤ N`. -/
theorem globalRelation_heat4Dirichlet {h L : ℝ} {N : ℕ} (hh : h ≠ 0) (hN : 1 ≤ N)
    (hL_eq : ((N : ℝ) + 1) * h = L) {φ : ℤ → ℂ} {u₀ du₀ ddu₀ v₀ dv₀ ddv₀ : ℝ → ℂ} {T : ℝ}
    (hT : 0 ≤ T) {q : ℤ → ℝ → ℂ} (hq : IsHeat4DirichletSol h N φ u₀ du₀ ddu₀ v₀ dv₀ ddv₀ T q)
    (hu₀ : IntervalIntegrable u₀ volume 0 T) (hdu₀ : IntervalIntegrable du₀ volume 0 T)
    (hddu₀ : IntervalIntegrable ddu₀ volume 0 T) (hv₀ : IntervalIntegrable v₀ volume 0 T)
    (hdv₀ : IntervalIntegrable dv₀ volume 0 T) (hddv₀ : IntervalIntegrable ddv₀ volume 0 T)
    (k : ℂ) :
    exp (heat4Dispersion h k * (T : ℂ)) * sdFourier h 1 (N : ℤ) (fun n ↦ q n T) k -
        sdFourier h 1 (N : ℤ) φ k -
      (heat4BoundaryF h (leftTimeTransform (-1) q (heat4Dispersion h k) T)
          (timeTransform u₀ (heat4Dispersion h k) 0 T)
          (leftTimeTransform 1 q (heat4Dispersion h k) T)
          (leftTimeTransform 2 q (heat4Dispersion h k) T) k +
        exp (-I * k * (L : ℂ)) * heat4BoundaryG h
          (rightTimeTransform N (-2) q (heat4Dispersion h k) T)
          (rightTimeTransform N (-1) q (heat4Dispersion h k) T)
          (timeTransform v₀ (heat4Dispersion h k) 0 T)
          (rightTimeTransform N 1 q (heat4Dispersion h k) T) k) / (12 * (h : ℂ)) = 0 := by
  let W := heat4Dispersion h k
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh
  have hI {τ : ℝ} (hτ : τ ∈ Ι 0 T) : τ ∈ Icc 0 T := Ioc_subset_Icc_self (uIoc_of_le hT ▸ hτ)
  have hq_int (m : ℤ) (hm1 : -1 ≤ m) (hm2 : m ≤ (N : ℤ) + 2) :
      IntervalIntegrable (q m) volume 0 T := by
    by_cases h0 : m = 0
    · exact h0 ▸ hu₀.congr fun τ hτ ↦ (hq.2.2.1 τ (hI hτ)).symm
    · by_cases hN1 : m = (N : ℤ) + 1
      · exact hN1 ▸ hv₀.congr fun τ hτ ↦ (hq.2.2.2.1 τ (hI hτ)).symm
      · by_cases hm1' : m = -1
        · have hint : IntervalIntegrable (fun τ ↦ 2 * u₀ τ - q 1 τ + (h : ℂ) ^ 2 * du₀ τ +
              ((h : ℂ) ^ 4 / 12) * ddu₀ τ) volume 0 T := by
            have hq1 : IntervalIntegrable (q 1) volume 0 T :=
              ContinuousOn.intervalIntegrable_of_Icc hT fun τ hτ ↦ (hq.1 1 (Finset.mem_Icc.mpr
                ⟨le_rfl, by exact_mod_cast hN⟩) τ hτ).continuousAt.continuousWithinAt
            exact (((hu₀.const_mul 2).sub hq1).add (hdu₀.const_mul _)).add (hddu₀.const_mul _)
          exact hm1' ▸ hint.congr fun τ hτ ↦ (heat4_ghost_eq hh hq (hI hτ)).1.symm
        · by_cases hN2 : m = (N : ℤ) + 2
          · have hint : IntervalIntegrable (fun τ ↦ 2 * v₀ τ - q (N : ℤ) τ + (h : ℂ) ^ 2 * dv₀ τ +
                ((h : ℂ) ^ 4 / 12) * ddv₀ τ) volume 0 T := by
              have hqN : IntervalIntegrable (q (N : ℤ)) volume 0 T :=
                ContinuousOn.intervalIntegrable_of_Icc hT fun τ hτ ↦
                  (hq.1 (N : ℤ) (Finset.mem_Icc.mpr ⟨by exact_mod_cast hN, le_rfl⟩)
                    τ hτ).continuousAt.continuousWithinAt
              exact (((hv₀.const_mul 2).sub hqN).add (hdv₀.const_mul _)).add (hddv₀.const_mul _)
            exact hN2 ▸ hint.congr fun τ hτ ↦ (heat4_ghost_eq hh hq (hI hτ)).2.symm
          · exact ContinuousOn.intervalIntegrable_of_Icc hT fun τ hτ ↦ (hq.1 m (Finset.mem_Icc.mpr
              ⟨by omega, by omega⟩) τ hτ).continuousAt.continuousWithinAt
  let B (τ : ℝ) (m : ℤ) : ℂ := heat4Flux h k q τ m
  have hB_eq (m : ℤ) : (fun τ ↦ B τ m) =
      fun τ ↦ ((exp (-I * k * (m : ℂ) * (h : ℂ)) / (12 * (h : ℂ) ^ 2)) * q (m - 2) τ +
        ((-16 * exp (-I * k * (m : ℂ) * (h : ℂ)) + exp (-I * k * ((m + 1 : ℤ) : ℂ) * (h : ℂ))) /
          (12 * (h : ℂ) ^ 2)) * q (m - 1) τ +
        ((-exp (-I * k * ((m - 2 : ℤ) : ℂ) * (h : ℂ)) +
          16 * exp (-I * k * ((m - 1 : ℤ) : ℂ) * (h : ℂ))) / (12 * (h : ℂ) ^ 2)) * q m τ +
        (-exp (-I * k * ((m - 1 : ℤ) : ℂ) * (h : ℂ)) / (12 * (h : ℂ) ^ 2)) * q (m + 1) τ) :=
    funext fun τ ↦ by dsimp only [B, heat4Flux]; ring
  have hB_int (m : ℤ) (hm : m ∈ Finset.Icc (1 : ℤ) ((N : ℤ) + 1)) :
      IntervalIntegrable (fun τ ↦ B τ m) volume 0 T := by
    simp only [Finset.mem_Icc] at hm
    rw [hB_eq m]
    exact ((((hq_int (m - 2) (by omega) (by omega)).const_mul _).add
      ((hq_int (m - 1) (by omega) (by omega)).const_mul _)).add
      ((hq_int m (by omega) (by omega)).const_mul _)).add
      ((hq_int (m + 1) (by omega) (by omega)).const_mul _)
  have hglob := globalRelation_of_localRelation (h := h) (T := T) (k := k) (W := W) (a := 1)
    (b := (N : ℤ)) (q := q) (B := B) (by omega) (fun n hn τ hτ ↦
      localRelation_heat4Dirichlet hq k hn (uIcc_of_le hT ▸ hτ)) hB_int
  have hB_tt {m : ℤ} (h1 : 1 ≤ m) (hN1 : m ≤ (N : ℤ) + 1) :
      timeTransform (fun τ ↦ B τ m) W 0 T =
        (exp (-I * k * (m : ℂ) * (h : ℂ)) * timeTransform (q (m - 2)) W 0 T +
          (-16 * exp (-I * k * (m : ℂ) * (h : ℂ)) + exp (-I * k * ((m + 1 : ℤ) : ℂ) * (h : ℂ))) *
            timeTransform (q (m - 1)) W 0 T +
          (-exp (-I * k * ((m - 2 : ℤ) : ℂ) * (h : ℂ)) +
            16 * exp (-I * k * ((m - 1 : ℤ) : ℂ) * (h : ℂ))) * timeTransform (q m) W 0 T -
          exp (-I * k * ((m - 1 : ℤ) : ℂ) * (h : ℂ)) * timeTransform (q (m + 1)) W 0 T) /
          (12 * (h : ℂ) ^ 2) := by
    have i1 := (hq_int (m - 2) (by omega) (by omega)).const_mul
      (exp (-I * k * (m : ℂ) * (h : ℂ)) / (12 * (h : ℂ) ^ 2))
    have i2 := (hq_int (m - 1) (by omega) (by omega)).const_mul
      ((-16 * exp (-I * k * (m : ℂ) * (h : ℂ)) + exp (-I * k * ((m + 1 : ℤ) : ℂ) * (h : ℂ))) /
        (12 * (h : ℂ) ^ 2))
    have i3 := (hq_int m (by omega) (by omega)).const_mul
      ((-exp (-I * k * ((m - 2 : ℤ) : ℂ) * (h : ℂ)) +
        16 * exp (-I * k * ((m - 1 : ℤ) : ℂ) * (h : ℂ))) / (12 * (h : ℂ) ^ 2))
    have i4 := (hq_int (m + 1) (by omega) (by omega)).const_mul
      (-exp (-I * k * ((m - 1 : ℤ) : ℂ) * (h : ℂ)) / (12 * (h : ℂ) ^ 2))
    have h12 := timeTransform_add i1 i2 (W := W)
    have h123 := timeTransform_add (i1.add i2) i3 (W := W)
    have h1234 := timeTransform_add ((i1.add i2).add i3) i4 (W := W)
    simp only [Pi.add_def, timeTransform_const_mul] at h12 h123 h1234
    rw [hB_eq m, h1234, h123, h12]; ring
  have hq0_tt : timeTransform (q 0) W 0 T = timeTransform u₀ W 0 T := by
    simp only [timeTransform_apply]
    exact intervalIntegral.integral_congr fun τ hτ ↦ by rw [hq.2.2.1 τ (uIcc_of_le hT ▸ hτ)]
  have hqN1_tt : timeTransform (q ((N : ℤ) + 1)) W 0 T = timeTransform v₀ W 0 T := by
    simp only [timeTransform_apply]
    exact intervalIntegral.integral_congr fun τ hτ ↦ by rw [hq.2.2.2.1 τ (uIcc_of_le hT ▸ hτ)]
  have hB1 : -(h : ℂ) * timeTransform (fun τ ↦ B τ 1) W 0 T =
      heat4BoundaryF h (leftTimeTransform (-1) q W T) (timeTransform u₀ W 0 T)
        (leftTimeTransform 1 q W T) (leftTimeTransform 2 q W T) k / (12 * (h : ℂ)) := by
    rw [hB_tt le_rfl (by omega)]
    simp only [leftTimeTransform_eq_timeTransform, Int.cast_one, mul_one, show (1 - 2 : ℤ) = -1 by
      norm_num, show (1 - 1 : ℤ) = 0 by norm_num, show (1 + 1 : ℤ) = 2 by norm_num, Int.cast_zero,
      Int.cast_neg, Int.cast_ofNat, mul_zero, zero_mul, exp_zero, hq0_tt, heat4BoundaryF_apply]
    field_simp [hh']; ring
  have hL_c := intCast_add_one_mul_ofReal hL_eq
  have he (s : ℤ) : exp (-I * k * (((N : ℤ) + 1 + s : ℤ) : ℂ) * (h : ℂ)) =
      exp (-I * k * (L : ℂ)) * exp (-I * k * (s : ℂ) * (h : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; rw [← hL_c]; push_cast; ring
  have hBN : (h : ℂ) * timeTransform (fun τ ↦ B τ ((N : ℤ) + 1)) W 0 T =
      exp (-I * k * (L : ℂ)) * heat4BoundaryG h (rightTimeTransform N (-2) q W T)
        (rightTimeTransform N (-1) q W T) (timeTransform v₀ W 0 T)
        (rightTimeTransform N 1 q W T) k / (12 * (h : ℂ)) := by
    rw [hB_tt (by omega) le_rfl]
    simp only [rightTimeTransform_eq_timeTransform]
    have h0' : exp (-I * k * (((N : ℤ) + 1 : ℤ) : ℂ) * (h : ℂ)) = exp (-I * k * (L : ℂ)) := by
      simpa [add_zero] using he 0
    have hp1' : exp (-I * k * (((N : ℤ) + 1 + 1 : ℤ) : ℂ) * (h : ℂ)) =
        exp (-I * k * (L : ℂ)) * exp (-I * k * (h : ℂ)) := by
      simpa using he 1
    have hm1' : exp (-I * k * (((N : ℤ) + 1 - 1 : ℤ) : ℂ) * (h : ℂ)) =
        exp (-I * k * (L : ℂ)) * exp (I * k * (h : ℂ)) := by
      simpa [← sub_eq_add_neg, neg_mul] using he (-1)
    have hm2' : exp (-I * k * (((N : ℤ) + 1 - 2 : ℤ) : ℂ) * (h : ℂ)) =
        exp (-I * k * (L : ℂ)) * exp (2 * I * k * (h : ℂ)) := by
      have hh2 : -I * k * ((-2 : ℤ) : ℂ) * (h : ℂ) = 2 * I * k * (h : ℂ) := by push_cast; ring
      rw [show (N : ℤ) + 1 - 2 = (N : ℤ) + 1 + (-2) by ring, he (-2), hh2]
    rw [h0', hp1', hm1', hm2', hqN1_tt,
      show (N : ℤ) + 1 - 2 = (N : ℤ) + 1 + (-2) by ring,
      show (N : ℤ) + 1 - 1 = (N : ℤ) + 1 + (-1) by ring, heat4BoundaryG_apply]
    field_simp [hh']; ring
  rw [sdFourier_congr hq.2.1 k] at hglob
  rw [show (h : ℂ) * (timeTransform (fun τ ↦ B τ ((N : ℤ) + 1)) W 0 T -
      timeTransform (fun τ ↦ B τ 1) W 0 T) =
    (h : ℂ) * timeTransform (fun τ ↦ B τ ((N : ℤ) + 1)) W 0 T +
      (-(h : ℂ) * timeTransform (fun τ ↦ B τ 1) W 0 T) by ring, hBN, hB1] at hglob
  linear_combination hglob

/-- Time-transform boundary sums for any `IsHeat4DirichletSol`. -/
theorem heat4_timeTransform_sum_eq {h : ℝ} {N : ℕ} (hh : h ≠ 0) (hN : 1 ≤ N) {φ : ℤ → ℂ}
    {u₀ du₀ ddu₀ v₀ dv₀ ddv₀ : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T) {q : ℤ → ℝ → ℂ}
    (hq : IsHeat4DirichletSol h N φ u₀ du₀ ddu₀ v₀ dv₀ ddv₀ T q)
    (hu₀ : IntervalIntegrable u₀ volume 0 T) (hdu₀ : IntervalIntegrable du₀ volume 0 T)
    (hddu₀ : IntervalIntegrable ddu₀ volume 0 T) (hv₀ : IntervalIntegrable v₀ volume 0 T)
    (hdv₀ : IntervalIntegrable dv₀ volume 0 T) (hddv₀ : IntervalIntegrable ddv₀ volume 0 T)
    (W : ℂ) :
    leftTimeTransform (-1) q W T + leftTimeTransform 1 q W T =
      2 * timeTransform u₀ W 0 T + (h : ℂ) ^ 2 * timeTransform du₀ W 0 T +
        ((h : ℂ) ^ 4 / 12) * timeTransform ddu₀ W 0 T ∧
    rightTimeTransform N (-1) q W T + rightTimeTransform N 1 q W T =
      2 * timeTransform v₀ W 0 T + (h : ℂ) ^ 2 * timeTransform dv₀ W 0 T +
        ((h : ℂ) ^ 4 / 12) * timeTransform ddv₀ W 0 T := by
  have hI {τ : ℝ} (hτ : τ ∈ Ι 0 T) : τ ∈ Icc 0 T := Ioc_subset_Icc_self (uIoc_of_le hT ▸ hτ)
  have hcW : Continuous fun t : ℝ ↦ exp (W * (t : ℂ)) := by fun_prop
  have hq1 : IntervalIntegrable (q 1) volume 0 T :=
    ContinuousOn.intervalIntegrable_of_Icc hT fun τ hτ ↦ (hq.1 1 (Finset.mem_Icc.mpr
      ⟨le_rfl, by exact_mod_cast hN⟩) τ hτ).continuousAt.continuousWithinAt
  have hqN : IntervalIntegrable (q (N : ℤ)) volume 0 T :=
    ContinuousOn.intervalIntegrable_of_Icc hT fun τ hτ ↦ (hq.1 (N : ℤ) (Finset.mem_Icc.mpr
      ⟨by exact_mod_cast hN, le_rfl⟩) τ hτ).continuousAt.continuousWithinAt
  have hqm1 : IntervalIntegrable (q (-1)) volume 0 T :=
    ((((hu₀.const_mul 2).sub hq1).add (hdu₀.const_mul _)).add (hddu₀.const_mul _)).congr
      fun τ hτ ↦ (heat4_ghost_eq hh hq (hI hτ)).1.symm
  have hqN2 : IntervalIntegrable (q ((N : ℤ) + 2)) volume 0 T :=
    ((((hv₀.const_mul 2).sub hqN).add (hdv₀.const_mul _)).add (hddv₀.const_mul _)).congr
      fun τ hτ ↦ (heat4_ghost_eq hh hq (hI hτ)).2.symm
  simp only [leftTimeTransform_apply, rightTimeTransform_apply, timeTransform_apply,
    show (N : ℤ) + 1 + (-1 : ℤ) = (N : ℤ) by ring,
    show (N : ℤ) + 1 + (1 : ℤ) = (N : ℤ) + 2 by ring]
  constructor
  · rw [← intervalIntegral.integral_add (hqm1.continuousOn_mul hcW.continuousOn)
        (hq1.continuousOn_mul hcW.continuousOn), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hu₀.continuousOn_mul hcW.continuousOn).const_mul _)
        ((hdu₀.continuousOn_mul hcW.continuousOn).const_mul _),
      ← intervalIntegral.integral_add (((hu₀.continuousOn_mul hcW.continuousOn).const_mul _).add
        ((hdu₀.continuousOn_mul hcW.continuousOn).const_mul _))
        ((hddu₀.continuousOn_mul hcW.continuousOn).const_mul _)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hg := (heat4_ghost_eq hh hq (uIcc_of_le hT ▸ ht)).1
    linear_combination exp (W * (t : ℂ)) * hg
  · rw [← intervalIntegral.integral_add (hqN.continuousOn_mul hcW.continuousOn)
        (hqN2.continuousOn_mul hcW.continuousOn), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hv₀.continuousOn_mul hcW.continuousOn).const_mul _)
        ((hdv₀.continuousOn_mul hcW.continuousOn).const_mul _),
      ← intervalIntegral.integral_add (((hv₀.continuousOn_mul hcW.continuousOn).const_mul _).add
        ((hdv₀.continuousOn_mul hcW.continuousOn).const_mul _))
        ((hddv₀.continuousOn_mul hcW.continuousOn).const_mul _)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hg := (heat4_ghost_eq hh hq (uIcc_of_le hT ▸ ht)).2
    linear_combination exp (W * (t : ℂ)) * hg

/-- Exact decomposition of `heat4BoundaryF` and `heat4BoundaryG` into an even-in-`k` unknown
piece `X_{f,g}(k)` plus a known boundary combination involving `f_{-1}+f_1`, `f_0`, `g_{-1}+g_1`,
and `g_0`. -/
theorem heat4_boundary_decomp (h : ℝ) (f_m1 f_0 f_1 f_2 g_m2 g_m1 g_0 g_1 k : ℂ) :
    heat4BoundaryF h f_m1 f_0 f_1 f_2 k =
      (f_2 - 16 * (f_m1 + f_1) + (16 - 2 * cos (k * (h : ℂ))) * f_m1) +
        (exp (I * k * (h : ℂ)) * (f_m1 + f_1) +
          (16 * exp (-I * k * (h : ℂ)) - exp (-2 * I * k * (h : ℂ))) * f_0) ∧
    heat4BoundaryG h g_m2 g_m1 g_0 g_1 k =
      (g_m2 - 16 * (g_m1 + g_1) + (16 - 2 * cos (k * (h : ℂ))) * g_1) +
        (exp (-I * k * (h : ℂ)) * (g_m1 + g_1) +
          (16 * exp (I * k * (h : ℂ)) - exp (2 * I * k * (h : ℂ))) * g_0) := by
  have hcos : 2 * cos (k * (h : ℂ)) = exp (I * k * (h : ℂ)) + exp (-I * k * (h : ℂ)) := by
    rw [Complex.cos, show -(k * (h : ℂ)) * I = -I * k * (h : ℂ) by ring,
      show k * (h : ℂ) * I = I * k * (h : ℂ) by ring]; ring
  constructor <;> (simp only [heat4BoundaryF_apply, heat4BoundaryG_apply, hcos]; ring)

/-- Fourth-order Dirichlet boundary kernel factor
`K_4(h, k) = e^{-2ikh} - 14 e^{-ikh} + 14 e^{ikh} - e^{2ikh}`. -/
def heat4Kernel (h : ℝ) (k : ℂ) : ℂ :=
  exp (-2 * I * k * (h : ℂ)) - 14 * exp (-I * k * (h : ℂ)) +
    14 * exp (I * k * (h : ℂ)) - exp (2 * I * k * (h : ℂ))

/-- Definitional formula for `heat4Kernel`. -/
theorem heat4Kernel_def (h : ℝ) :
    heat4Kernel h = fun k ↦ exp (-2 * I * k * (h : ℂ)) - 14 * exp (-I * k * (h : ℂ)) +
      14 * exp (I * k * (h : ℂ)) - exp (2 * I * k * (h : ℂ)) := by rfl

/-- Evaluation of `heat4Kernel`. -/
@[simp, grind =]
theorem heat4Kernel_apply (h : ℝ) (k : ℂ) :
    heat4Kernel h k = exp (-2 * I * k * (h : ℂ)) - 14 * exp (-I * k * (h : ℂ)) +
      14 * exp (I * k * (h : ℂ)) - exp (2 * I * k * (h : ℂ)) := by rfl

/-- Derivative-boundary kernel factor `D_4(h, k) = e^{-ikh} (e^{2ikh} - 1)`. -/
def heat4DerivKernel (h : ℝ) (k : ℂ) : ℂ :=
  exp (-I * k * (h : ℂ)) * (exp (2 * I * k * (h : ℂ)) - 1)

/-- Definitional formula for `heat4DerivKernel`. -/
theorem heat4DerivKernel_def (h : ℝ) :
    heat4DerivKernel h = fun k ↦ exp (-I * k * (h : ℂ)) * (exp (2 * I * k * (h : ℂ)) - 1) := by rfl

/-- Evaluation of `heat4DerivKernel`. -/
@[simp, grind =]
theorem heat4DerivKernel_apply (h : ℝ) (k : ℂ) :
    heat4DerivKernel h k = exp (-I * k * (h : ℂ)) * (exp (2 * I * k * (h : ℂ)) - 1) := by rfl

/-- Sine identity `heat4DerivKernel h k = 2 * I * sin (k * h)`. -/
theorem heat4DerivKernel_eq_two_I_mul_sin (h : ℝ) (k : ℂ) :
    heat4DerivKernel h k = 2 * I * sin (k * (h : ℂ)) := by
  have he : exp (-I * k * (h : ℂ)) * exp (2 * I * k * (h : ℂ)) = exp (I * k * (h : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [heat4DerivKernel_apply, mul_sub, mul_one, he, Complex.sin,
    show k * (h : ℂ) * I = I * k * (h : ℂ) by ring,
    show -(k * (h : ℂ)) * I = -I * k * (h : ℂ) by ring]
  linear_combination (exp (I * k * (h : ℂ)) - exp (-I * k * (h : ℂ))) * I_sq

/-- Exact `2 × 2` algebraic elimination of `f(k, T) / (12 h)` and `-e^{-ikL} g(k, T) / (12 h)`
using ONLY the global relation at `k` and `-k` together with the symmetric boundary sums
`f_{-1} + f_1` and `g_{-1} + g_1` (independent of `ν₂, ν₃`). -/
theorem heat4_system_solve {h L : ℝ}
    {k W f_m1 f_0 f_1 f_2 g_m2 g_m1 g_0 g_1 dU ddU dV ddV qT qTn q0 q0n : ℂ}
    (hh : (h : ℂ) ≠ 0) (hden : exp (2 * I * k * (L : ℂ)) - 1 ≠ 0)
    (hf_sum : f_m1 + f_1 = 2 * f_0 + (h : ℂ) ^ 2 * dU + ((h : ℂ) ^ 4 / 12) * ddU)
    (hg_sum : g_m1 + g_1 = 2 * g_0 + (h : ℂ) ^ 2 * dV + ((h : ℂ) ^ 4 / 12) * ddV)
    (heq₁ : exp W * qT - q0 -
      (heat4BoundaryF h f_m1 f_0 f_1 f_2 k +
        exp (-I * k * (L : ℂ)) * heat4BoundaryG h g_m2 g_m1 g_0 g_1 k) / (12 * (h : ℂ)) = 0)
    (heq₂ : exp W * qTn - q0n -
      (heat4BoundaryF h f_m1 f_0 f_1 f_2 (-k) +
        exp (I * k * (L : ℂ)) * heat4BoundaryG h g_m2 g_m1 g_0 g_1 (-k)) / (12 * (h : ℂ)) = 0) :
    let E := exp (2 * I * k * (L : ℂ))
    let B := heat4Kernel h k * (f_0 - exp (I * k * (L : ℂ)) * g_0) / (12 * (h : ℂ) * (E - 1)) -
      heat4DerivKernel h k / (12 * (E - 1)) * ((h : ℂ) * dU + (h : ℂ) ^ 3 / 12 * ddU) +
      exp (I * k * (L : ℂ)) * heat4DerivKernel h k / (12 * (E - 1)) *
        ((h : ℂ) * dV + (h : ℂ) ^ 3 / 12 * ddV)
    heat4BoundaryF h f_m1 f_0 f_1 f_2 k / (12 * (h : ℂ)) =
      (q0n - E * q0 + E * exp W * qT - exp W * qTn) / (E - 1) + B ∧
    -exp (-I * k * (L : ℂ)) * heat4BoundaryG h g_m2 g_m1 g_0 g_1 k / (12 * (h : ℂ)) =
      (q0n - q0 + exp W * qT - exp W * qTn) / (E - 1) + B := by
  intro E B
  have h12 : 12 * (h : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hh
  have hmul {a b : ℂ} (heq : a - b / (12 * (h : ℂ)) = 0) : b = 12 * (h : ℂ) * a := by
    field_simp [h12] at heq; linear_combination -heq
  have h1 := hmul heq₁
  have h2 := hmul heq₂
  have hdec1 := heat4_boundary_decomp h f_m1 f_0 f_1 f_2 g_m2 g_m1 g_0 g_1 k
  have hdec2 := heat4_boundary_decomp h f_m1 f_0 f_1 f_2 g_m2 g_m1 g_0 g_1 (-k)
  rw [hf_sum, hg_sum] at hdec1 hdec2
  have hE : E * exp (-I * k * (L : ℂ)) = exp (I * k * (L : ℂ)) := by
    dsimp only [E]; rw [← Complex.exp_add]; congr 1; ring
  have hc_neg : cos (-k * (h : ℂ)) = cos (k * (h : ℂ)) := by rw [neg_mul, Complex.cos_neg]
  have hD_exp : heat4DerivKernel h k = exp (I * k * (h : ℂ)) - exp (-I * k * (h : ℂ)) := by
    rw [heat4DerivKernel_apply, mul_sub, mul_one, ← Complex.exp_add]; congr 2; ring
  have hFdiff : heat4BoundaryF h f_m1 f_0 f_1 f_2 k - heat4BoundaryF h f_m1 f_0 f_1 f_2 (-k) =
      -heat4Kernel h k * f_0 +
        heat4DerivKernel h k * ((h : ℂ) ^ 2 * dU + ((h : ℂ) ^ 4 / 12) * ddU) := by
    rw [hdec1.1, hdec2.1, hc_neg, hD_exp, heat4Kernel_apply]
    simp only [mul_neg, neg_mul, neg_neg]; ring
  have hGdiff : heat4BoundaryG h g_m2 g_m1 g_0 g_1 k - heat4BoundaryG h g_m2 g_m1 g_0 g_1 (-k) =
      heat4Kernel h k * g_0 -
        heat4DerivKernel h k * ((h : ℂ) ^ 2 * dV + ((h : ℂ) ^ 4 / 12) * ddV) := by
    rw [hdec1.2, hdec2.2, hc_neg, hD_exp, heat4Kernel_apply]
    simp only [mul_neg, neg_mul, neg_neg]; ring
  have hF_eq : heat4BoundaryF h f_m1 f_0 f_1 f_2 k / (12 * (h : ℂ)) =
      (q0n - E * q0 + E * exp W * qT - exp W * qTn) / (E - 1) + B := by
    dsimp only [B, E] at hE ⊢
    generalize exp (2 * I * k * (L : ℂ)) = E₀ at hden hE ⊢
    field_simp [hh, hden]
    linear_combination 12 * (E₀ * h1 - h2 - hFdiff - exp (I * k * (L : ℂ)) * hGdiff -
      heat4BoundaryG h g_m2 g_m1 g_0 g_1 k * hE)
  refine ⟨hF_eq, ?_⟩
  have hG_from_F : -exp (-I * k * (L : ℂ)) * heat4BoundaryG h g_m2 g_m1 g_0 g_1 k / (12 * (h : ℂ)) =
      heat4BoundaryF h f_m1 f_0 f_1 f_2 k / (12 * (h : ℂ)) - (exp W * qT - q0) := by
    generalize exp (-I * k * (L : ℂ)) = Em at h1 ⊢
    field_simp [hh]
    linear_combination -h1
  rw [hG_from_F, hF_eq]
  dsimp only [E]
  generalize exp (2 * I * k * (L : ℂ)) = E₀ at hden ⊢
  field_simp [hden]; ring

end GlobalRelation

/-! ### 3. Contour Deformation, Vanishing of `q̂(±k, T)`, Solution Formula, and Uniqueness -/

section ContourAndUTM

private lemma exp_int_L_periodic {h L : ℝ} {N : ℕ} (hL_eq : ((N : ℝ) + 1) * h = L) (c : ℤ) :
    Function.Periodic (fun k : ℂ ↦ exp ((c : ℂ) * I * k * (L : ℂ)))
      (2 * (π : ℂ) / (h : ℂ)) := fun k ↦ by
  have hrew (ζ : ℂ) : (c : ℂ) * I * ζ * (L : ℂ) = I * ζ * (((c * ((N : ℤ) + 1) : ℤ) : ℂ)) *
      (h : ℂ) := by
    rw [← intCast_add_one_mul_ofReal hL_eq]; push_cast; ring
  simpa only [hrew] using periodic_exp_I_mul_int h (c * ((N : ℤ) + 1)) k

private def heat4ExpModeDiv (h L : ℝ) (r : ℤ) (k : ℂ) : ℂ :=
  exp (I * k * (r : ℂ) * (h : ℂ)) / (exp (2 * I * k * (L : ℂ)) - 1)

private lemma continuous_div_exp_sub_one' {L y : ℝ} (hL : 0 < L) (hy : y ≠ 0) {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) : Continuous fun x : ℝ ↦
      G ((x : ℂ) + (y : ℂ) * I) / (exp (2 * I * ((x : ℂ) + (y : ℂ) * I) * (L : ℂ)) - 1) :=
  (hG.continuous.comp (by fun_prop)).div (by fun_prop) fun _ ↦
    exp_two_I_mul_sub_one_ne_zero_of_im_ne_zero hL (by simpa using hy)

private lemma integral_exp_pos_div_eq_zero' {h L δ : ℝ} {N : ℕ} (hh : 0 < h) (hL : 0 < L)
    (hδ : 0 < δ) (hL_eq : ((N : ℝ) + 1) * h = L) {r : ℤ} (hr : 1 ≤ r) :
    ∫ x : ℝ in -(π / h)..π / h, heat4ExpModeDiv h L r ((x : ℂ) + (δ : ℂ) * I) = 0 := by
  have hhol : DifferentiableOn ℂ (heat4ExpModeDiv h L r) {z : ℂ | δ ≤ z.im} :=
    (Differentiable.differentiableOn (by fun_prop)).div (Differentiable.differentiableOn
      (by fun_prop)) fun z hz ↦
      exp_two_I_mul_sub_one_ne_zero_of_im_ne_zero hL (by linarith [show δ ≤ z.im from hz])
  refine intervalIntegral_eq_zero_of_periodic_tendsto_atTop hh (fun k ↦ by
    have h2 := exp_int_L_periodic hL_eq 2 k; simp only [Int.cast_ofNat] at h2
    simp only [heat4ExpModeDiv, periodic_exp_I_mul_int h r k, h2]) (hhol.mono fun _ hz ↦
    (mem_reProdIm.mp hz).2).continuousOn (hhol.mono fun _ hz ↦ (mem_reProdIm.mp hz).2.le) ?_
    (by simpa [neg_mul] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const hh)).const_mul 2)
  filter_upwards [(eventually_ge_atTop (1 : ℝ)).and ((Real.tendsto_exp_atBot.comp
    ((tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)).atBot_mul_const
      hL)).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))] with R ⟨hR1, hRe⟩ x _
  have hden : (1 / 2 : ℝ) ≤ ‖exp (2 * I * ((x : ℂ) + (R : ℂ) * I) * (L : ℂ)) - 1‖ := by
    have hle := norm_sub_norm_le 1 (exp (2 * I * ((x : ℂ) + (R : ℂ) * I) * (L : ℂ)))
    rw [norm_one, norm_sub_rev, norm_exp, (by simp [mul_re] :
      (2 * I * ((x : ℂ) + (R : ℂ) * I) * (L : ℂ)).re = -2 * R * L)] at hle
    dsimp at hRe; linarith
  have hnum : ‖exp (I * ((x : ℂ) + (R : ℂ) * I) * (r : ℂ) * (h : ℂ))‖ ≤ Real.exp (-R * h) := by
    rw [norm_exp_I_mul_add_mul_I]; exact Real.exp_le_exp.mpr
      (by nlinarith [mul_pos (by linarith : (0 : ℝ) < R) hh, (by exact_mod_cast hr : (1 : ℝ) ≤ r)])
  rw [heat4ExpModeDiv, norm_div]
  exact (div_le_div₀ (Real.exp_pos _).le hnum (by norm_num) hden).trans_eq (by rw [neg_mul]; ring)

private lemma integral_exp_neg_div_eq_zero' {h L δ : ℝ} {N : ℕ} (hh : 0 < h) (hL : 0 < L)
    (hδ : 0 < δ) (hL_eq : ((N : ℝ) + 1) * h = L) {r : ℤ} (hr : r ≤ 2 * (N : ℤ) + 1) :
    ∫ x : ℝ in -(π / h)..π / h, heat4ExpModeDiv h L r ((x : ℂ) - (δ : ℂ) * I) = 0 := by
  have hrew (x : ℝ) : heat4ExpModeDiv h L r ((x : ℂ) - (δ : ℂ) * I) =
      -heat4ExpModeDiv h L (2 * (N : ℤ) + 2 - r) (((-x : ℝ) : ℂ) + (δ : ℂ) * I) := by
    let w : ℂ := ((-x : ℝ) : ℂ) + (δ : ℂ) * I
    rw [heat4ExpModeDiv, heat4ExpModeDiv,
      show (x : ℂ) - (δ : ℂ) * I = -w by dsimp only [w]; push_cast; ring,
      ← mul_div_mul_right _ _ (exp_ne_zero (2 * I * w * (L : ℂ))), ← Complex.exp_add,
      show I * (-w) * (r : ℂ) * (h : ℂ) + 2 * I * w * (L : ℂ) =
        I * w * ((2 * (N : ℤ) + 2 - r : ℤ) : ℂ) * (h : ℂ) by
        rw [← intCast_add_one_mul_ofReal hL_eq]; push_cast; ring, sub_mul, one_mul,
      ← Complex.exp_add, show 2 * I * (-w) * (L : ℂ) + 2 * I * w * (L : ℂ) = 0 by ring, exp_zero,
      show (1 : ℂ) - exp (2 * I * w * (L : ℂ)) = -(exp (2 * I * w * (L : ℂ)) - 1) by ring, div_neg]
  have hcomp := intervalIntegral.integral_comp_neg (a := -(π / h)) (b := π / h)
    (fun y : ℝ ↦ heat4ExpModeDiv h L (2 * (N : ℤ) + 2 - r) ((y : ℂ) + (δ : ℂ) * I))
  rw [neg_neg] at hcomp; rw [intervalIntegral.integral_congr (fun x _ ↦ hrew x),
    intervalIntegral.integral_neg, hcomp,
    integral_exp_pos_div_eq_zero' hh hL hδ hL_eq (by omega), neg_zero]

private lemma integral_heat4Remainder_eq_zero {h L δ : ℝ} {N : ℕ} (hh : 0 < h) (hL : 0 < L)
    (hδ : 0 < δ) (hL_eq : ((N : ℝ) + 1) * h = L) {n : ℤ} (hn₁ : 1 ≤ n) (hn₂ : n ≤ (N : ℤ))
    (qT : ℤ → ℂ) :
    (∫ x : ℝ in -(π / h)..π / h, exp (I * ((x : ℂ) + (δ : ℂ) * I) * (n : ℂ) * (h : ℂ)) *
      (exp (2 * I * ((x : ℂ) + (δ : ℂ) * I) * (L : ℂ)) *
        sdFourier h 1 (N : ℤ) qT ((x : ℂ) + (δ : ℂ) * I) -
        sdFourier h 1 (N : ℤ) qT (-((x : ℂ) + (δ : ℂ) * I))) /
      (exp (2 * I * ((x : ℂ) + (δ : ℂ) * I) * (L : ℂ)) - 1)) = 0 ∧
    (∫ x : ℝ in -(π / h)..π / h, exp (I * ((x : ℂ) - (δ : ℂ) * I) * (n : ℂ) * (h : ℂ)) *
      (sdFourier h 1 (N : ℤ) qT (-((x : ℂ) - (δ : ℂ) * I)) -
        sdFourier h 1 (N : ℤ) qT ((x : ℂ) - (δ : ℂ) * I)) /
      (exp (2 * I * ((x : ℂ) - (δ : ℂ) * I) * (L : ℂ)) - 1)) = 0 := by
  have hsd_neg (k : ℂ) : sdFourier h 1 (N : ℤ) qT (-k) = (h : ℂ) * ∑ m ∈ Finset.Icc 1 N,
      exp (I * k * (m : ℂ) * (h : ℂ)) * qT m := by
    simpa [mul_neg, neg_mul, neg_neg] using sdFourier_Icc_one_natCast h N qT (-k)
  have hexp_mul (k : ℂ) (a b : ℤ) : exp (I * k * (a : ℂ) * (h : ℂ)) *
      exp (I * k * (b : ℂ) * (h : ℂ)) = exp (I * k * ((a + b : ℤ) : ℂ) * (h : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hsum_zero {y : ℝ} (hy : y ≠ 0) (a b : ℕ → ℤ)
      (ha : ∀ m ∈ Finset.Icc 1 N,
        ∫ x in -(π / h)..π / h, heat4ExpModeDiv h L (a m) ((x : ℂ) + (y : ℂ) * I) = 0)
      (hb : ∀ m ∈ Finset.Icc 1 N,
        ∫ x in -(π / h)..π / h, heat4ExpModeDiv h L (b m) ((x : ℂ) + (y : ℂ) * I) = 0)
      {lhs : ℝ → ℂ} (hlhs : ∀ x : ℝ, lhs x = ∑ m ∈ Finset.Icc 1 N, (h : ℂ) * qT (m : ℤ) *
        (heat4ExpModeDiv h L (a m) ((x : ℂ) + (y : ℂ) * I) -
          heat4ExpModeDiv h L (b m) ((x : ℂ) + (y : ℂ) * I))) :
      ∫ x in -(π / h)..π / h, lhs x = 0 := by
    have hc (r : ℤ) : IntervalIntegrable
        (fun x : ℝ ↦ heat4ExpModeDiv h L r ((x : ℂ) + (y : ℂ) * I))
        volume (-(π / h)) (π / h) := (continuous_div_exp_sub_one' hL hy
      (G := fun ζ ↦ exp (I * ζ * (r : ℂ) * (h : ℂ))) (by fun_prop)).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr (fun x _ ↦ hlhs x), intervalIntegral.integral_finsetSum
      (f := fun (m : ℕ) (x : ℝ) ↦ (h : ℂ) * qT (m : ℤ) *
        (heat4ExpModeDiv h L (a m) ((x : ℂ) + (y : ℂ) * I) -
          heat4ExpModeDiv h L (b m) ((x : ℂ) + (y : ℂ) * I)))
      fun m _ ↦ ((hc (a m)).sub (hc (b m))).const_mul _]
    exact Finset.sum_eq_zero fun m hm ↦ by
      simp [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hc (a m)) (hc (b m)), ha m hm, hb m hm]
  refine ⟨hsum_zero hδ.ne' (fun m ↦ n - (m : ℤ) + 2 * (N : ℤ) + 2) (fun m ↦ n + (m : ℤ))
      (fun m hm ↦ integral_exp_pos_div_eq_zero' hh hL hδ hL_eq (by simp at hm; omega))
      (fun m hm ↦ integral_exp_pos_div_eq_zero' hh hL hδ hL_eq (by simp at hm; omega)) fun x ↦ ?_,
    hsum_zero (neg_ne_zero.mpr hδ.ne') (fun m ↦ n + (m : ℤ)) (fun m ↦ n - (m : ℤ))
      (fun m hm ↦ by simpa only [ofReal_neg, neg_mul, ← sub_eq_add_neg] using
        integral_exp_neg_div_eq_zero' hh hL hδ hL_eq (by simp at hm; omega))
      (fun m hm ↦ by simpa only [ofReal_neg, neg_mul, ← sub_eq_add_neg] using
        integral_exp_neg_div_eq_zero' hh hL hδ hL_eq (by simp at hm; omega)) fun x ↦ ?_⟩
  · set k : ℂ := (x : ℂ) + (δ : ℂ) * I; rw [hsd_neg, sdFourier_Icc_one_natCast]
    simp only [mul_sub, ← mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div,
      heat4ExpModeDiv]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hexp1 : exp (I * k * (n : ℂ) * (h : ℂ)) * exp (2 * I * k * (L : ℂ)) *
        exp (-I * k * (m : ℂ) * (h : ℂ)) =
        exp (I * k * ((n - (m : ℤ) + 2 * (N : ℤ) + 2 : ℤ) : ℂ) * (h : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← intCast_add_one_mul_ofReal hL_eq]
      congr 1; push_cast; ring
    have hexp2 := hexp_mul k n m; simp only [Int.cast_natCast] at hexp2
    rw [← hexp1, ← hexp2]; ring
  · set k : ℂ := (x : ℂ) - (δ : ℂ) * I
    rw [show (x : ℂ) + ((-δ : ℝ) : ℂ) * I = k by dsimp only [k]; push_cast; ring, hsd_neg,
      sdFourier_Icc_one_natCast]
    simp only [mul_sub, ← mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div,
      heat4ExpModeDiv]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hexp1 := hexp_mul k n m
    have hexp2 : exp (I * k * (n : ℂ) * (h : ℂ)) * exp (-I * k * (m : ℂ) * (h : ℂ)) =
        exp (I * k * ((n - (m : ℤ) : ℤ) : ℂ) * (h : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp only [Int.cast_natCast] at hexp1; rw [← hexp1, ← hexp2]; ring

/-- Common boundary contribution on both deformed contours in the fourth-order Dirichlet SD-UTM
solution formula. -/
def heat4BoundaryContrib (h L : ℝ) (u₀ du₀ ddu₀ v₀ dv₀ ddv₀ : ℝ → ℂ) (T : ℝ) (k : ℂ) : ℂ :=
  let W := heat4Dispersion h k
  let E := exp (2 * I * k * (L : ℂ))
  heat4Kernel h k * (timeTransform u₀ W 0 T - exp (I * k * (L : ℂ)) * timeTransform v₀ W 0 T) /
      (12 * (h : ℂ) * (E - 1)) -
    heat4DerivKernel h k / (12 * (E - 1)) *
      ((h : ℂ) * timeTransform du₀ W 0 T + (h : ℂ) ^ 3 / 12 * timeTransform ddu₀ W 0 T) +
    exp (I * k * (L : ℂ)) * heat4DerivKernel h k / (12 * (E - 1)) *
      ((h : ℂ) * timeTransform dv₀ W 0 T + (h : ℂ) ^ 3 / 12 * timeTransform ddv₀ W 0 T)

/-- Definitional formula for `heat4BoundaryContrib`. -/
theorem heat4BoundaryContrib_def (h L : ℝ) (u₀ du₀ ddu₀ v₀ dv₀ ddv₀ : ℝ → ℂ) (T : ℝ) :
    heat4BoundaryContrib h L u₀ du₀ ddu₀ v₀ dv₀ ddv₀ T = fun k ↦
      let W := heat4Dispersion h k
      let E := exp (2 * I * k * (L : ℂ))
      heat4Kernel h k * (timeTransform u₀ W 0 T - exp (I * k * (L : ℂ)) * timeTransform v₀ W 0 T) /
          (12 * (h : ℂ) * (E - 1)) -
        heat4DerivKernel h k / (12 * (E - 1)) *
          ((h : ℂ) * timeTransform du₀ W 0 T + (h : ℂ) ^ 3 / 12 * timeTransform ddu₀ W 0 T) +
        exp (I * k * (L : ℂ)) * heat4DerivKernel h k / (12 * (E - 1)) *
          ((h : ℂ) * timeTransform dv₀ W 0 T + (h : ℂ) ^ 3 / 12 * timeTransform ddv₀ W 0 T) := by
  rfl

/-- Evaluation of `heat4BoundaryContrib`. -/
@[simp, grind =]
theorem heat4BoundaryContrib_apply (h L : ℝ) (u₀ du₀ ddu₀ v₀ dv₀ ddv₀ : ℝ → ℂ) (T : ℝ) (k : ℂ) :
    heat4BoundaryContrib h L u₀ du₀ ddu₀ v₀ dv₀ ddv₀ T k =
      let W := heat4Dispersion h k
      let E := exp (2 * I * k * (L : ℂ))
      heat4Kernel h k * (timeTransform u₀ W 0 T - exp (I * k * (L : ℂ)) * timeTransform v₀ W 0 T) /
          (12 * (h : ℂ) * (E - 1)) -
        heat4DerivKernel h k / (12 * (E - 1)) *
          ((h : ℂ) * timeTransform du₀ W 0 T + (h : ℂ) ^ 3 / 12 * timeTransform ddu₀ W 0 T) +
        exp (I * k * (L : ℂ)) * heat4DerivKernel h k / (12 * (E - 1)) *
          ((h : ℂ) * timeTransform dv₀ W 0 T + (h : ℂ) ^ 3 / 12 * timeTransform ddv₀ W 0 T) := by
  rfl

/-- Upper-contour integrand (`Im k = +δ`) in the fourth-order Dirichlet SD-UTM solution formula. -/
def heat4UpperIntegrand (h L : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₀ du₀ ddu₀ v₀ dv₀ ddv₀ : ℝ → ℂ)
    (n : ℤ) (T : ℝ) (k : ℂ) : ℂ :=
  exp (I * k * (n : ℂ) * (h : ℂ)) * exp (-heat4Dispersion h k * (T : ℂ)) *
    ((sdFourier h 1 (N : ℤ) φ (-k) - exp (2 * I * k * (L : ℂ)) * sdFourier h 1 (N : ℤ) φ k) /
        (exp (2 * I * k * (L : ℂ)) - 1) +
      heat4BoundaryContrib h L u₀ du₀ ddu₀ v₀ dv₀ ddv₀ T k)

/-- Definitional formula for `heat4UpperIntegrand`. -/
theorem heat4UpperIntegrand_def (h L : ℝ) (N : ℕ) (φ : ℤ → ℂ)
    (u₀ du₀ ddu₀ v₀ dv₀ ddv₀ : ℝ → ℂ) (n : ℤ) (T : ℝ) :
    heat4UpperIntegrand h L N φ u₀ du₀ ddu₀ v₀ dv₀ ddv₀ n T = fun k ↦
      exp (I * k * (n : ℂ) * (h : ℂ)) * exp (-heat4Dispersion h k * (T : ℂ)) *
        ((sdFourier h 1 (N : ℤ) φ (-k) - exp (2 * I * k * (L : ℂ)) * sdFourier h 1 (N : ℤ) φ k) /
            (exp (2 * I * k * (L : ℂ)) - 1) +
          heat4BoundaryContrib h L u₀ du₀ ddu₀ v₀ dv₀ ddv₀ T k) := by rfl

/-- Evaluation of `heat4UpperIntegrand`. -/
@[simp, grind =]
theorem heat4UpperIntegrand_apply (h L : ℝ) (N : ℕ) (φ : ℤ → ℂ)
    (u₀ du₀ ddu₀ v₀ dv₀ ddv₀ : ℝ → ℂ) (n : ℤ) (T : ℝ) (k : ℂ) :
    heat4UpperIntegrand h L N φ u₀ du₀ ddu₀ v₀ dv₀ ddv₀ n T k =
      exp (I * k * (n : ℂ) * (h : ℂ)) * exp (-heat4Dispersion h k * (T : ℂ)) *
        ((sdFourier h 1 (N : ℤ) φ (-k) - exp (2 * I * k * (L : ℂ)) * sdFourier h 1 (N : ℤ) φ k) /
            (exp (2 * I * k * (L : ℂ)) - 1) +
          heat4BoundaryContrib h L u₀ du₀ ddu₀ v₀ dv₀ ddv₀ T k) := by rfl

/-- Lower-contour integrand (`Im k = -δ`, left-to-right orientation) in the fourth-order
Dirichlet SD-UTM solution formula; negating matches the right-to-left lower-boundary orientation. -/
def heat4LowerIntegrand (h L : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₀ du₀ ddu₀ v₀ dv₀ ddv₀ : ℝ → ℂ)
    (n : ℤ) (T : ℝ) (k : ℂ) : ℂ :=
  exp (I * k * (n : ℂ) * (h : ℂ)) * exp (-heat4Dispersion h k * (T : ℂ)) *
    ((sdFourier h 1 (N : ℤ) φ k - sdFourier h 1 (N : ℤ) φ (-k)) /
        (exp (2 * I * k * (L : ℂ)) - 1) -
      heat4BoundaryContrib h L u₀ du₀ ddu₀ v₀ dv₀ ddv₀ T k)

/-- Definitional formula for `heat4LowerIntegrand`. -/
theorem heat4LowerIntegrand_def (h L : ℝ) (N : ℕ) (φ : ℤ → ℂ)
    (u₀ du₀ ddu₀ v₀ dv₀ ddv₀ : ℝ → ℂ) (n : ℤ) (T : ℝ) :
    heat4LowerIntegrand h L N φ u₀ du₀ ddu₀ v₀ dv₀ ddv₀ n T = fun k ↦
      exp (I * k * (n : ℂ) * (h : ℂ)) * exp (-heat4Dispersion h k * (T : ℂ)) *
        ((sdFourier h 1 (N : ℤ) φ k - sdFourier h 1 (N : ℤ) φ (-k)) /
            (exp (2 * I * k * (L : ℂ)) - 1) -
          heat4BoundaryContrib h L u₀ du₀ ddu₀ v₀ dv₀ ddv₀ T k) := by rfl

/-- Evaluation of `heat4LowerIntegrand`. -/
@[simp, grind =]
theorem heat4LowerIntegrand_apply (h L : ℝ) (N : ℕ) (φ : ℤ → ℂ)
    (u₀ du₀ ddu₀ v₀ dv₀ ddv₀ : ℝ → ℂ) (n : ℤ) (T : ℝ) (k : ℂ) :
    heat4LowerIntegrand h L N φ u₀ du₀ ddu₀ v₀ dv₀ ddv₀ n T k =
      exp (I * k * (n : ℂ) * (h : ℂ)) * exp (-heat4Dispersion h k * (T : ℂ)) *
        ((sdFourier h 1 (N : ℤ) φ k - sdFourier h 1 (N : ℤ) φ (-k)) /
            (exp (2 * I * k * (L : ℂ)) - 1) -
          heat4BoundaryContrib h L u₀ du₀ ddu₀ v₀ dv₀ ddv₀ T k) := by rfl

private def heat4E0 (h : ℝ) (n : ℤ) (T : ℝ) (k : ℂ) : ℂ :=
  exp (I * k * (n : ℂ) * (h : ℂ)) * exp (-heat4Dispersion h k * (T : ℂ))

private lemma periodic_heat4E0 (h : ℝ) (n : ℤ) (T : ℝ) (k : ℂ) :
    heat4E0 h n T (k + 2 * (π : ℂ) / (h : ℂ)) = heat4E0 h n T k := by
  simp only [heat4E0, periodic_exp_I_mul_int h n k, heat4Dispersion_periodic h k]

/-- Fourth-order Dirichlet SD-UTM integral representation for any `IsHeat4DirichletSol` and
contour shift `δ > 0`, obtained after eliminating the unknown boundary transforms and proving the
`q̂(±k, T)` remainder integrals vanish. -/
theorem soln_heat_centered4_eq_sol {h L δ : ℝ} {N : ℕ} (hh : 0 < h) (hL : 0 < L) (hδ : 0 < δ)
    (hL_eq : ((N : ℝ) + 1) * h = L) {φ : ℤ → ℂ} {u₀ du₀ ddu₀ v₀ dv₀ ddv₀ : ℝ → ℂ} {T : ℝ}
    (hT : 0 ≤ T) {q : ℤ → ℝ → ℂ}
    (hq : IsHeat4DirichletSol h N φ u₀ du₀ ddu₀ v₀ dv₀ ddv₀ T q)
    (hu₀ : IntervalIntegrable u₀ volume 0 T) (hdu₀ : IntervalIntegrable du₀ volume 0 T)
    (hddu₀ : IntervalIntegrable ddu₀ volume 0 T) (hv₀ : IntervalIntegrable v₀ volume 0 T)
    (hdv₀ : IntervalIntegrable dv₀ volume 0 T) (hddv₀ : IntervalIntegrable ddv₀ volume 0 T)
    {n : ℤ} (hn₁ : 1 ≤ n) (hn₂ : n ≤ (N : ℤ)) :
    q n T =
      (2 * (π : ℂ))⁻¹ * (∫ x : ℝ in -(π / h)..π / h,
        exp (I * (x : ℂ) * (n : ℂ) * (h : ℂ)) * exp (-heat4Dispersion h (x : ℂ) * (T : ℂ)) *
          sdFourier h 1 (N : ℤ) φ (x : ℂ)) +
      (2 * (π : ℂ))⁻¹ * (∫ x : ℝ in -(π / h)..π / h,
        heat4UpperIntegrand h L N φ u₀ du₀ ddu₀ v₀ dv₀ ddv₀ n T ((x : ℂ) + (δ : ℂ) * I)) +
      (2 * (π : ℂ))⁻¹ * (∫ x : ℝ in -(π / h)..π / h,
        heat4LowerIntegrand h L N φ u₀ du₀ ddu₀ v₀ dv₀ ddv₀ n T ((x : ℂ) - (δ : ℂ) * I)) := by
  have hN : 1 ≤ N := by omega
  have hh_c : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  let qT (m : ℤ) := q m T
  let E0 := heat4E0 h n T
  let f0 k := E0 k * sdFourier h 1 (N : ℤ) φ k
  let Ff k := E0 k * (heat4BoundaryF h (leftTimeTransform (-1) q (heat4Dispersion h k) T)
    (timeTransform u₀ (heat4Dispersion h k) 0 T)
    (leftTimeTransform 1 q (heat4Dispersion h k) T)
    (leftTimeTransform 2 q (heat4Dispersion h k) T) k / (12 * (h : ℂ)))
  let Fg k := E0 k * (exp (-I * k * (L : ℂ)) * heat4BoundaryG h
    (rightTimeTransform N (-2) q (heat4Dispersion h k) T)
    (rightTimeTransform N (-1) q (heat4Dispersion h k) T)
    (timeTransform v₀ (heat4Dispersion h k) 0 T)
    (rightTimeTransform N 1 q (heat4Dispersion h k) T) k / (12 * (h : ℂ)))
  have hf0_diff : Differentiable ℂ f0 := by dsimp only [f0, E0, heat4E0]; fun_prop
  have hFf_diff : Differentiable ℂ Ff := by
    dsimp only [Ff, E0, heat4E0, heat4BoundaryF]
    simp only [leftTimeTransform_eq_timeTransform]; fun_prop
  have hFg_diff : Differentiable ℂ Fg := by
    dsimp only [Fg, E0, heat4E0, heat4BoundaryG]
    simp only [rightTimeTransform_eq_timeTransform]; fun_prop
  have hshift_f := intervalIntegral_shift_im_eq_of_differentiable hh (fun k ↦ by
    have h1 := periodic_exp_I_mul_int h 1 k
    have hm1 := periodic_exp_neg_I_mul_int h 1 k
    have hm2 := periodic_exp_neg_I_mul_int h 2 k
    simp only [Int.cast_one, Int.cast_ofNat, mul_one] at h1 hm1 hm2
    dsimp only [Ff, E0, heat4BoundaryF]
    rw [periodic_heat4E0, heat4Dispersion_periodic h k, h1, hm1,
      show -2 * I * (k + 2 * (π : ℂ) / (h : ℂ)) * (h : ℂ) =
        -I * (k + 2 * (π : ℂ) / (h : ℂ)) * 2 * (h : ℂ) by ring, hm2,
      show -I * k * 2 * (h : ℂ) = -2 * I * k * (h : ℂ) by ring]) hFf_diff 0 δ
  have hshift_g := intervalIntegral_shift_im_eq_of_differentiable hh (fun k ↦ by
    have hpL := exp_int_L_periodic hL_eq (-1) k
    have h1 := periodic_exp_I_mul_int h 1 k
    have h2 := periodic_exp_I_mul_int h 2 k
    have hm1 := periodic_exp_neg_I_mul_int h 1 k
    dsimp only at hpL h1 h2 hm1
    rw [Int.cast_neg, Int.cast_one, neg_one_mul] at hpL
    simp only [Int.cast_one, Int.cast_ofNat, mul_one] at h1 h2 hm1
    dsimp only [Fg, E0, heat4BoundaryG]
    rw [periodic_heat4E0, heat4Dispersion_periodic h k, hpL, h1, hm1,
      show 2 * I * (k + 2 * (π : ℂ) / (h : ℂ)) * (h : ℂ) =
        I * (k + 2 * (π : ℂ) / (h : ℂ)) * 2 * (h : ℂ) by ring, h2,
      show I * k * 2 * (h : ℂ) = 2 * I * k * (h : ℂ) by ring]) hFg_diff 0 (-δ)
  simp only [ofReal_zero, zero_mul, add_zero, ofReal_neg, neg_mul, ← sub_eq_add_neg]
    at hshift_f hshift_g
  let N₁ k := exp (I * k * (n : ℂ) * (h : ℂ)) *
    (exp (2 * I * k * (L : ℂ)) * sdFourier h 1 (N : ℤ) qT k - sdFourier h 1 (N : ℤ) qT (-k))
  let N₂ k := exp (I * k * (n : ℂ) * (h : ℂ)) *
    (sdFourier h 1 (N : ℤ) qT (-k) - sdFourier h 1 (N : ℤ) qT k)
  let R₁ k := N₁ k / (exp (2 * I * k * (L : ℂ)) - 1)
  let R₂ k := N₂ k / (exp (2 * I * k * (L : ℂ)) - 1)
  have hsolve {k : ℂ} (hk : k.im ≠ 0) :
      Ff k = heat4UpperIntegrand h L N φ u₀ du₀ ddu₀ v₀ dv₀ ddv₀ n T k + R₁ k ∧
      Fg k = heat4LowerIntegrand h L N φ u₀ du₀ ddu₀ v₀ dv₀ ddv₀ n T k + R₂ k := by
    have hden := exp_two_I_mul_sub_one_ne_zero_of_im_ne_zero hL hk
    have h1 := globalRelation_heat4Dirichlet hh.ne' hN hL_eq hT hq hu₀ hdu₀ hddu₀ hv₀ hdv₀ hddv₀ k
    have h2 := globalRelation_heat4Dirichlet hh.ne' hN hL_eq hT hq hu₀ hdu₀ hddu₀ hv₀ hdv₀ hddv₀
      (-k)
    rw [heat4Dispersion_neg, show -I * (-k) * (L : ℂ) = I * k * (L : ℂ) by ring] at h2
    have hsum := heat4_timeTransform_sum_eq hh.ne' hN hT hq hu₀ hdu₀ hddu₀ hv₀ hdv₀ hddv₀
      (heat4Dispersion h k)
    have hsol := heat4_system_solve hh_c hden hsum.1 hsum.2 h1 h2
    have hR (z : ℂ) :
        z = exp (-heat4Dispersion h k * (T : ℂ)) * exp (heat4Dispersion h k * (T : ℂ)) * z := by
      rw [neg_mul, exp_neg_mul_exp_cancel, one_mul]
    constructor
    · rw [hR (R₁ k)]; dsimp only [Ff, E0, heat4E0, R₁, N₁, qT]
      rw [heat4UpperIntegrand_apply, hsol.1, heat4BoundaryContrib_apply]
      generalize exp (2 * I * k * (L : ℂ)) = E at hden ⊢
      field_simp [hh_c, hden]; ring
    · rw [hR (R₂ k)]; dsimp only [Fg, E0, heat4E0, R₂, N₂, qT]
      rw [show exp (-I * k * (L : ℂ)) * heat4BoundaryG h
          (rightTimeTransform N (-2) q (heat4Dispersion h k) T)
          (rightTimeTransform N (-1) q (heat4Dispersion h k) T)
          (timeTransform v₀ (heat4Dispersion h k) 0 T)
          (rightTimeTransform N 1 q (heat4Dispersion h k) T) k / (12 * (h : ℂ)) =
        -(-exp (-I * k * (L : ℂ)) * heat4BoundaryG h
          (rightTimeTransform N (-2) q (heat4Dispersion h k) T)
          (rightTimeTransform N (-1) q (heat4Dispersion h k) T)
          (timeTransform v₀ (heat4Dispersion h k) 0 T)
          (rightTimeTransform N 1 q (heat4Dispersion h k) T) k / (12 * (h : ℂ))) by ring,
        hsol.2, heat4LowerIntegrand_apply, heat4BoundaryContrib_apply]
      generalize exp (2 * I * k * (L : ℂ)) = E at hden ⊢
      field_simp [hh_c, hden]; ring
  let kp (x : ℝ) : ℂ := (x : ℂ) + (δ : ℂ) * I
  let km (x : ℝ) : ℂ := (x : ℂ) - (δ : ℂ) * I
  have hsys_pos (x : ℝ) := (hsolve (k := kp x) (by simp [kp, hδ.ne'])).1
  have hsys_neg (x : ℝ) := (hsolve (k := km x) (by simp [km, hδ.ne'])).2
  have hc_R1 := continuous_div_exp_sub_one' hL hδ.ne' (G := N₁) (by dsimp only [N₁, qT]; fun_prop)
  have hc_R2 : Continuous fun x : ℝ ↦ R₂ (km x) :=
    (continuous_div_exp_sub_one' hL (neg_ne_zero.mpr hδ.ne') (G := N₂) (by
      have := (differentiable_sdFourier h 1 (N : ℤ) qT).comp differentiable_neg
      dsimp only [N₂, qT]; fun_prop)).congr fun x ↦ by
        simp only [R₂, km, ofReal_neg, neg_mul, ← sub_eq_add_neg]
  have hc_P1 := ((hFf_diff.continuous.comp (by dsimp only [kp]; fun_prop)).sub hc_R1).congr
    fun x ↦ sub_eq_iff_eq_add.mpr (hsys_pos x)
  have hc_P2 := ((hFg_diff.continuous.comp (by dsimp only [km]; fun_prop)).sub hc_R2).congr
    fun x ↦ sub_eq_iff_eq_add.mpr (hsys_neg x)
  have hsplit (x : ℝ) :
      exp (I * (x : ℂ) * (n : ℂ) * (h : ℂ)) * sdFourier h 1 (N : ℤ) qT (x : ℂ) =
        f0 (x : ℂ) + Ff (x : ℂ) + Fg (x : ℂ) := by
    have hmul := congrArg (E0 (x : ℂ) * ·)
      (globalRelation_heat4Dirichlet hh.ne' hN hL_eq hT hq hu₀ hdu₀ hddu₀ hv₀ hdv₀ hddv₀ (x : ℂ))
    dsimp only [f0, Ff, Fg, E0, heat4E0, qT] at hmul ⊢
    rw [neg_mul] at hmul ⊢
    linear_combination hmul - exp (I * (x : ℂ) * (n : ℂ) * (h : ℂ)) *
      sdFourier h 1 (N : ℤ) qT (x : ℂ) *
      exp_neg_mul_exp_cancel (heat4Dispersion h (x : ℂ) * (T : ℂ))
  have hi {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
      IntervalIntegrable (fun x : ℝ ↦ F (x : ℂ)) volume (-(π / h)) (π / h) :=
    (hF.continuous.comp continuous_ofReal).intervalIntegrable _ _
  obtain ⟨hS1, hS2⟩ := integral_heat4Remainder_eq_zero hh hL hδ hL_eq hn₁ hn₂ qT
  change qT n = _
  rw [(sdInvFourier_sdFourier hh qT hn₁ hn₂).symm, sdInvFourier_apply,
    intervalIntegral.integral_congr (fun x _ ↦ hsplit x),
    intervalIntegral.integral_add ((hi hf0_diff).add (hi hFf_diff)) (hi hFg_diff),
    intervalIntegral.integral_add (hi hf0_diff) (hi hFf_diff), mul_add, mul_add, hshift_f, hshift_g,
    intervalIntegral.integral_congr (fun x _ ↦ hsys_pos x),
    intervalIntegral.integral_congr (fun x _ ↦ hsys_neg x),
    intervalIntegral.integral_add (hc_P1.intervalIntegrable _ _) (hc_R1.intervalIntegrable _ _),
    intervalIntegral.integral_add (hc_P2.intervalIntegrable _ _) (hc_R2.intervalIntegrable _ _)]
  simp only [f0, E0, heat4E0, R₂, N₁, N₂, qT, kp, km, hS1, hS2, add_zero]

/-- Uniqueness of solutions to `IsHeat4DirichletSol` on `[1, N] × [0, T]` via linear ODE
uniqueness after eliminating ghost nodes `q_{-1}` and `q_{N+2}`. -/
theorem eq_of_isHeat4DirichletSol {h : ℝ} (hh : h ≠ 0) (N : ℕ) (φ : ℤ → ℂ)
    {u₀ du₀ ddu₀ v₀ dv₀ ddv₀ : ℝ → ℂ} {T : ℝ} {q₁ q₂ : ℤ → ℝ → ℂ}
    (hq₁ : IsHeat4DirichletSol h N φ u₀ du₀ ddu₀ v₀ dv₀ ddv₀ T q₁)
    (hq₂ : IsHeat4DirichletSol h N φ u₀ du₀ ddu₀ v₀ dv₀ ddv₀ T q₂) :
    ∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ∀ t ∈ Icc (0 : ℝ) T, q₁ n t = q₂ n t := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · intro n hn; simp at hn
  let e (m : ℤ) (t : ℝ) := q₁ m t - q₂ m t
  let ι := Finset.Icc (1 : ℤ) (N : ℤ)
  let c₀ : ℂ := (12 * (h : ℂ) ^ 2)⁻¹
  let A (i j : ι) : ℂ :=
    ((-if (j : ℤ) = (i : ℤ) - 2 then (1 : ℂ) else 0) +
      (if (i : ℤ) = 1 ∧ (j : ℤ) = 1 then (1 : ℂ) else 0) +
      16 * (if (j : ℤ) = (i : ℤ) - 1 then (1 : ℂ) else 0) -
      30 * (if j = i then (1 : ℂ) else 0) +
      16 * (if (j : ℤ) = (i : ℤ) + 1 then (1 : ℂ) else 0) -
      (if (j : ℤ) = (i : ℤ) + 2 then (1 : ℂ) else 0) +
      (if (i : ℤ) = (N : ℤ) ∧ (j : ℤ) = (N : ℤ) then (1 : ℂ) else 0)) * c₀
  have he_bd (t : ℝ) (ht : t ∈ Icc 0 T) :
      e 0 t = 0 ∧ e ((N : ℤ) + 1) t = 0 ∧
        e (-1) t = -e 1 t ∧ e ((N : ℤ) + 2) t = -e (N : ℤ) t := by
    have hg1 := heat4_ghost_eq hh hq₁ ht
    have hg2 := heat4_ghost_eq hh hq₂ ht
    refine ⟨sub_eq_zero.mpr (hq₁.2.2.1 t ht |>.trans (hq₂.2.2.1 t ht).symm),
      sub_eq_zero.mpr (hq₁.2.2.2.1 t ht |>.trans (hq₂.2.2.2.1 t ht).symm), ?_, ?_⟩
    · dsimp only [e]; linear_combination hg1.1 - hg2.1
    · dsimp only [e]; linear_combination hg1.2 - hg2.2
  have hderiv (i : ι) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun τ ↦ e (i : ℤ) τ) (∑ j : ι, A i j * e (j : ℤ) t) t := by
    refine ((hq₁.1 i i.2 t ht).sub (hq₂.1 i i.2 t ht)).congr_deriv ?_
    obtain ⟨he0, heN1, hem1, heN2⟩ := he_bd t ht
    have hi := Finset.mem_Icc.mp i.2
    have hpick (c : ℤ) :
        ∑ j : ι, (if (j : ℤ) = c then (1 : ℂ) else 0) * e (j : ℤ) t =
          if 1 ≤ c ∧ c ≤ (N : ℤ) then e c t else 0 := by
      split_ifs with hc
      · rw [Finset.sum_eq_single ⟨c, Finset.mem_Icc.mpr hc⟩ (fun j _ hj ↦ by
            simp [Subtype.ext_iff] at hj; simp [hj]) (by simp)]
        simp
      · exact Finset.sum_eq_zero fun j _ ↦ by
          have hj := Finset.mem_Icc.mp j.2
          simp [show (j : ℤ) ≠ c by intro heq; exact hc ⟨heq ▸ hj.1, heq ▸ hj.2⟩]
    have hdiag (a : ℤ) (ha : 1 ≤ a ∧ a ≤ (N : ℤ)) :
        ∑ j : ι, (if (i : ℤ) = a ∧ (j : ℤ) = a then (1 : ℂ) else 0) * e (j : ℤ) t =
          if (i : ℤ) = a then e a t else 0 := by
      by_cases hia : (i : ℤ) = a
      · simp only [hia, true_and, ↓reduceIte, hpick a, ha, and_self]
      · simp only [hia, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    have hsum_eq : ∑ j : ι, A i j * e (j : ℤ) t =
        ((-∑ j : ι, (if (j : ℤ) = (i : ℤ) - 2 then (1 : ℂ) else 0) * e (j : ℤ) t) +
          (∑ j : ι, (if (i : ℤ) = 1 ∧ (j : ℤ) = 1 then (1 : ℂ) else 0) * e (j : ℤ) t) +
          16 * (∑ j : ι, (if (j : ℤ) = (i : ℤ) - 1 then (1 : ℂ) else 0) * e (j : ℤ) t) -
          30 * (∑ j : ι, (if j = i then (1 : ℂ) else 0) * e (j : ℤ) t) +
          16 * (∑ j : ι, (if (j : ℤ) = (i : ℤ) + 1 then (1 : ℂ) else 0) * e (j : ℤ) t) -
          (∑ j : ι, (if (j : ℤ) = (i : ℤ) + 2 then (1 : ℂ) else 0) * e (j : ℤ) t) +
          (∑ j : ι, (if (i : ℤ) = (N : ℤ) ∧ (j : ℤ) = (N : ℤ) then (1 : ℂ) else 0) *
            e (j : ℤ) t)) * c₀ := by
      simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [A]; ring
    rw [hsum_eq, hpick ((i : ℤ) - 2), hpick ((i : ℤ) - 1), hpick ((i : ℤ) + 1),
      hpick ((i : ℤ) + 2), hdiag 1 ⟨le_rfl, by omega⟩, hdiag (N : ℤ) ⟨by omega, le_rfl⟩]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hm2_eq : -(if 1 ≤ (i : ℤ) - 2 ∧ (i : ℤ) - 2 ≤ (N : ℤ) then e ((i : ℤ) - 2) t else 0) +
        (if (i : ℤ) = 1 then e 1 t else 0) = -e ((i : ℤ) - 2) t := by
      split_ifs with h1 h2
      · omega
      · ring
      · rw [show (i : ℤ) - 2 = -1 by omega, hem1]; ring
      · rw [show (i : ℤ) - 2 = 0 by omega, he0]; ring
    have hm1_eq : (if 1 ≤ (i : ℤ) - 1 ∧ (i : ℤ) - 1 ≤ (N : ℤ) then e ((i : ℤ) - 1) t else 0) =
        e ((i : ℤ) - 1) t := by
      split_ifs with h1
      · rfl
      · rw [show (i : ℤ) - 1 = 0 by omega, he0]
    have hp1_eq : (if 1 ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ (N : ℤ) then e ((i : ℤ) + 1) t else 0) =
        e ((i : ℤ) + 1) t := by
      split_ifs with h1
      · rfl
      · rw [show (i : ℤ) + 1 = (N : ℤ) + 1 by omega, heN1]
    have hp2_eq : -(if 1 ≤ (i : ℤ) + 2 ∧ (i : ℤ) + 2 ≤ (N : ℤ) then e ((i : ℤ) + 2) t else 0) +
        (if (i : ℤ) = (N : ℤ) then e (N : ℤ) t else 0) = -e ((i : ℤ) + 2) t := by
      split_ifs with h1 h2
      · omega
      · ring
      · rw [show (i : ℤ) + 2 = (N : ℤ) + 2 by omega, heN2]; ring
      · rw [show (i : ℤ) + 2 = (N : ℤ) + 1 by omega, heN1]; ring
    have hc₀ : c₀ = (12 * (h : ℂ) ^ 2)⁻¹ := rfl
    dsimp only [e] at hm2_eq hm1_eq hp1_eq hp2_eq ⊢
    rw [show ((-if 1 ≤ (i : ℤ) - 2 ∧ (i : ℤ) - 2 ≤ (N : ℤ) then e ((i : ℤ) - 2) t else 0) +
          (if (i : ℤ) = 1 then e 1 t else 0) +
          16 * (if 1 ≤ (i : ℤ) - 1 ∧ (i : ℤ) - 1 ≤ (N : ℤ) then e ((i : ℤ) - 1) t else 0) -
          30 * e (i : ℤ) t +
          16 * (if 1 ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ (N : ℤ) then e ((i : ℤ) + 1) t else 0) -
          (if 1 ≤ (i : ℤ) + 2 ∧ (i : ℤ) + 2 ≤ (N : ℤ) then e ((i : ℤ) + 2) t else 0) +
          (if (i : ℤ) = (N : ℤ) then e (N : ℤ) t else 0)) * c₀ =
        ((-if 1 ≤ (i : ℤ) - 2 ∧ (i : ℤ) - 2 ≤ (N : ℤ) then e ((i : ℤ) - 2) t else 0) +
          (if (i : ℤ) = 1 then e 1 t else 0) +
          16 * (if 1 ≤ (i : ℤ) - 1 ∧ (i : ℤ) - 1 ≤ (N : ℤ) then e ((i : ℤ) - 1) t else 0) -
          30 * e (i : ℤ) t +
          16 * (if 1 ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ (N : ℤ) then e ((i : ℤ) + 1) t else 0) +
          (-(if 1 ≤ (i : ℤ) + 2 ∧ (i : ℤ) + 2 ≤ (N : ℤ) then e ((i : ℤ) + 2) t else 0) +
            (if (i : ℤ) = (N : ℤ) then e (N : ℤ) t else 0))) * c₀ by ring,
      hm2_eq, hm1_eq, hp1_eq, hp2_eq, hc₀, div_eq_mul_inv]
    dsimp only [e]; ring
  have he0 := eq_zero_of_hasDerivAt_linear_ode_fintype (e := fun i : ι ↦ fun t ↦ e (i : ℤ) t)
    (fun i ↦ sub_eq_zero.mpr (by rw [hq₁.2.1 i i.2, hq₂.2.1 i i.2])) hderiv
  intro n hn t ht
  exact sub_eq_zero.mp (he0 t ht ⟨n, hn⟩)

end ContourAndUTM

end

end Papers.arxiv_2112_01631

end
