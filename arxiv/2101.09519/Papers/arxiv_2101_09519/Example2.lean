module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Quang A, Dang Quang Long, "A unified
   approach to study the existence and numerical solution of functional differential equation",
   arXiv:2101.09519 (v1), https://arxiv.org/abs/2101.09519. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ThirdOrderBVP.Quadrature
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2101_09519.Convergence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Example 2: Existence, Uniqueness, and Continuous/Discrete Convergence

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Example 2 (`\eqref{eq:exam2}`) from Section 4 of
`Preprint_Paper2.tex` (`arXiv:2101.09519v1`):
`u'''(t) = sin(u²(t)) + cos(u²(t²))` on `[0, 1]` subject to `u(0) = 0`, `u'(0) = π`, `u'(1) = -π`.

## Main declarations

* `Papers.arxiv_2101_09519.example2RHS`, `Papers.arxiv_2101_09519.example2Data`:
  right-hand side `f(t, u, v) = sin(u²) + cos(v²)` and boundary data `(0, π, -π)` for
  `ODE.ThirdOrderBVP.mixedDirichletNeumannBC` on `[0, 1]`.
* `Papers.arxiv_2101_09519.boundaryPoly_example2`,
  `Papers.arxiv_2101_09519.supNormOn_boundaryPoly_example2`:
  exact quadratic boundary polynomial `g(t) = π t (1 - t)` and supremum norm `‖g‖ = π / 4`.
* `Papers.arxiv_2101_09519.example2_domainDM_bounds`:
  verification on `\mathcal{D}_M` (`M = 2`) of the uniform bound `|f(t, u, v)| ≤ 2` and
  Lipschitz constants `L₁ = L₂ = 7 / 3` on `\mathcal{D}_2` with contraction factor
  `q = (7 / 3 + 7 / 3) (1 / 12) = 7 / 18 < 1`.
* `Papers.arxiv_2101_09519.example2_existence_uniqueness`:
  existence and uniqueness of a `C³([0, 1])` solution `u` of `\eqref{eq:exam2}` in the strip
  `|u(t)| ≤ π / 4 + 1 / 6` via Theorem 1 (``).
* `Papers.arxiv_2101_09519.example2_convergence`:
  geometric `O((7 / 18)^k)` continuous convergence via Theorem 2 (``) and
  `O((7 / 18)^k + (1 / N)²)` discrete grid max-norm error via Theorem 3 (``).

## Source correspondence

`Preprint_Paper2.tex` (`arXiv:2101.09519v1`), Section 4, Example 2:
* `\eqref{eq:exam2}`: `Papers.arxiv_2101_09519.example2RHS`,
  `Papers.arxiv_2101_09519.example2Data`,
  `Papers.arxiv_2101_09519.example2_existence_uniqueness`.
* Convergence of continuous and discrete iterative methods (`\eqref{iter1d}`–`\eqref{iter3d}`):
  `Papers.arxiv_2101_09519.example2_domainDM_bounds`,
  `Papers.arxiv_2101_09519.example2_convergence`.
-/

@[expose] public section

namespace Papers.arxiv_2101_09519

open Set ODE.ThirdOrderBVP

/-! ### 1. Problem Data, Right-Hand Side, and Delay Function (`\eqref{eq:exam2}`) -/

/-- Nonlinear right-hand side `f(t, u, v) = sin(u²) + cos(v²)` for Example 2
(`\eqref{eq:exam2}`). -/
noncomputable def example2RHS (_ u v : ℝ) : ℝ :=
  Real.sin (u ^ 2) + Real.cos (v ^ 2)

/-- Definitional formula for `example2RHS`. -/
lemma example2RHS_def (t u v : ℝ) :
    example2RHS t u v = Real.sin (u ^ 2) + Real.cos (v ^ 2) := rfl

/-- Default initial iterate `defaultPsi0 example2RHS t = 1` for Example 2. -/
@[simp, grind =]
lemma defaultPsi0_example2RHS (t : ℝ) :
    defaultPsi0 example2RHS t = 1 := by
  simp [defaultPsi0_def, example2RHS_def]

/-- Boundary data vector `![0, π, -π]` for `u(0) = 0`, `u'(0) = π`, `u'(1) = -π` in
`\eqref{eq:exam2}`. -/
noncomputable def example2Data : Fin 3 → ℝ :=
  ![0, Real.pi, -Real.pi]

/-- Definitional formula for `example2Data`. -/
lemma example2Data_def :
    example2Data = ![0, Real.pi, -Real.pi] := rfl

/-- Zero-th component of `example2Data` (`u(0) = 0`). -/
@[simp, grind =]
lemma example2Data_zero : example2Data 0 = 0 := rfl

/-- First component of `example2Data` (`u'(0) = π`). -/
@[simp, grind =]
lemma example2Data_one : example2Data 1 = Real.pi := rfl

/-- Second component of `example2Data` (`u'(1) = -π`). -/
@[simp, grind =]
lemma example2Data_two : example2Data 2 = -Real.pi := rfl

private lemma example2RHS_contDiff :
    ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ example2RHS p.1 p.2.1 p.2.2) := by
  have hfun : (fun p : ℝ × ℝ × ℝ ↦ example2RHS p.1 p.2.1 p.2.2) =
      fun p : ℝ × ℝ × ℝ ↦ Real.sin (p.2.1 ^ 2) + Real.cos (p.2.2 ^ 2) :=
    funext fun p ↦ example2RHS_def p.1 p.2.1 p.2.2
  rw [hfun]
  have hu : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ Real.sin (p.2.1 ^ 2)) :=
    (Real.contDiff_sin.of_le le_top).comp ((contDiff_snd.fst).pow 2)
  have hv : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ Real.cos (p.2.2 ^ 2)) :=
    (Real.contDiff_cos.of_le le_top).comp ((contDiff_snd.snd).pow 2)
  exact hu.add hv

private lemma example2Delay_contDiffOn :
    ContDiffOn ℝ 2 (fun t : ℝ ↦ t ^ 2) (Icc 0 1) :=
  (contDiff_id.pow 2).contDiffOn

private lemma example2Delay_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t ^ 2 ∈ Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg t, by nlinarith [ht.1, ht.2]⟩

/-! ### 2. Exact Boundary Polynomial and Strip Radius -/

private lemma collocationMatrix_mixedDirichletNeumannBC_inv :
    (collocationMatrix mixedDirichletNeumannBC 1)⁻¹ =
      Matrix.of fun i j : Fin 3 ↦ match i, j with
        | 0, 0 => 1
        | 1, 1 => 1
        | 2, 1 => -1
        | 2, 2 => 1
        | _, _ => 0 := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [collocationMatrix_apply, evalOn_quadBasis_zero, evalOn_quadBasis_one,
      evalOn_quadBasis_two, mixedDirichletNeumannBC_def]

private lemma dualBasis_mixedDirichletNeumannBC_zero (t : ℝ) :
    dualBasis mixedDirichletNeumannBC 1 0 t = 1 := by
  rw [dualBasis_eq, collocationMatrix_mixedDirichletNeumannBC_inv]
  simp

private lemma dualBasis_mixedDirichletNeumannBC_one (t : ℝ) :
    dualBasis mixedDirichletNeumannBC 1 1 t = t - t ^ 2 / 2 := by
  rw [dualBasis_eq, collocationMatrix_mixedDirichletNeumannBC_inv]
  simp
  ring

private lemma dualBasis_mixedDirichletNeumannBC_two (t : ℝ) :
    dualBasis mixedDirichletNeumannBC 1 2 t = t ^ 2 / 2 := by
  rw [dualBasis_eq, collocationMatrix_mixedDirichletNeumannBC_inv]
  simp

/-- Exact closed form of the quadratic boundary polynomial for Example 2 (`\eqref{eq:exam2}`):
`boundaryPoly mixedDirichletNeumannBC 1 example2Data t = π t (1 - t)`. -/
theorem boundaryPoly_example2 (t : ℝ) :
    boundaryPoly mixedDirichletNeumannBC 1 example2Data t = Real.pi * t * (1 - t) := by
  rw [boundaryPoly_def, Fin.sum_univ_three, dualBasis_mixedDirichletNeumannBC_zero,
    dualBasis_mixedDirichletNeumannBC_one, dualBasis_mixedDirichletNeumannBC_two]
  simp only [Fin.isValue, example2Data_zero, example2Data_one, example2Data_two]
  ring

/-- Exact supremum norm
`supNormOn (boundaryPoly mixedDirichletNeumannBC 1 example2Data) 1 = π / 4` (attained at
`t = 1 / 2`). -/
theorem supNormOn_boundaryPoly_example2 :
    supNormOn (boundaryPoly mixedDirichletNeumannBC 1 example2Data) 1 = Real.pi / 4 := by
  have hhalf_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hhalf_val :
      |boundaryPoly mixedDirichletNeumannBC 1 example2Data (1 / 2)| = Real.pi / 4 := by
    rw [boundaryPoly_example2]
    have heq : Real.pi * (1 / 2 : ℝ) * (1 - 1 / 2) = Real.pi / 4 := by ring
    rw [heq, abs_of_pos (by positivity [Real.pi_pos])]
  refine le_antisymm ?_ ?_
  · refine supNormOn_le zero_le_one fun t ht ↦ ?_
    rw [boundaryPoly_example2]
    have hnonneg : 0 ≤ Real.pi * t * (1 - t) :=
      mul_nonneg (mul_nonneg Real.pi_pos.le ht.1) (sub_nonneg.mpr ht.2)
    have hupper : Real.pi * t * (1 - t) ≤ Real.pi / 4 := by
      have hdiff : Real.pi / 4 - Real.pi * t * (1 - t) = Real.pi * (t - 1 / 2) ^ 2 := by ring
      have hsq : 0 ≤ Real.pi * (t - 1 / 2) ^ 2 := by positivity [Real.pi_pos]
      linarith
    rw [abs_of_nonneg hnonneg]
    exact hupper
  · rw [← hhalf_val]
    exact abs_le_supNormOn
      ((contDiff_boundaryPoly (n := 0)
        mixedDirichletNeumannBC 1 example2Data).continuous.continuousOn)
      hhalf_mem

/-- Exact strip radius
`stripRadius mixedDirichletNeumannBC 1 example2Data M = π / 4 + M / 12` for Example 2. -/
theorem stripRadius_example2 (M : ℝ) :
    stripRadius mixedDirichletNeumannBC 1 example2Data M = Real.pi / 4 + M / 12 := by
  rw [stripRadius_def, supNormOn_boundaryPoly_example2, greenL1Bound_mixedDirichletNeumannBC]
  ring

/-! ### 3. Strip Bounds and Lipschitz Verification (`M = 2`) -/

private lemma abs_sin_sq_sub_sin_sq_le {R : ℝ} {u₁ u₂ : ℝ}
    (hu₁ : |u₁| ≤ R) (hu₂ : |u₂| ≤ R) :
    |Real.sin (u₂ ^ 2) - Real.sin (u₁ ^ 2)| ≤ (2 * R) * |u₂ - u₁| := by
  have hderiv : ∀ x ∈ Icc (-R) R,
      HasDerivWithinAt (fun z : ℝ ↦ Real.sin (z ^ 2)) (2 * x * Real.cos (x ^ 2)) (Icc (-R) R) x :=
    fun x _ ↦ by
      have h1 := ((Real.hasDerivAt_sin (x ^ 2)).comp x (hasDerivAt_pow 2 x)).hasDerivWithinAt
        (s := Icc (-R) R)
      exact h1.congr_deriv (by simp; ring)
  have hbound : ∀ x ∈ Icc (-R) R, ‖2 * x * Real.cos (x ^ 2)‖ ≤ 2 * R := fun x hx ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos zero_lt_two]
    have hx_abs : |x| ≤ R := abs_le.mpr hx
    have hcos : |Real.cos (x ^ 2)| ≤ 1 := Real.abs_cos_le_one (x ^ 2)
    calc
      2 * |x| * |Real.cos (x ^ 2)| ≤ 2 * |x| * 1 :=
        mul_le_mul_of_nonneg_left hcos (by positivity)
      _ = 2 * |x| := mul_one _
      _ ≤ 2 * R := mul_le_mul_of_nonneg_left hx_abs zero_le_two
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc (-R) R)
    (abs_le.mp hu₁) (abs_le.mp hu₂)
  simpa only [Real.norm_eq_abs] using hmv

private lemma abs_cos_sq_sub_cos_sq_le {R : ℝ} {v₁ v₂ : ℝ}
    (hv₁ : |v₁| ≤ R) (hv₂ : |v₂| ≤ R) :
    |Real.cos (v₂ ^ 2) - Real.cos (v₁ ^ 2)| ≤ (2 * R) * |v₂ - v₁| := by
  have hderiv : ∀ y ∈ Icc (-R) R,
      HasDerivWithinAt (fun z : ℝ ↦ Real.cos (z ^ 2))
        (-2 * y * Real.sin (y ^ 2)) (Icc (-R) R) y := fun y _ ↦ by
    have h1 := ((Real.hasDerivAt_cos (y ^ 2)).comp y (hasDerivAt_pow 2 y)).hasDerivWithinAt
      (s := Icc (-R) R)
    exact h1.congr_deriv (by simp; ring)
  have hbound : ∀ y ∈ Icc (-R) R, ‖-2 * y * Real.sin (y ^ 2)‖ ≤ 2 * R := fun y hy ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    have hy_abs : |y| ≤ R := abs_le.mpr hy
    have hsin : |Real.sin (y ^ 2)| ≤ 1 := Real.abs_sin_le_one (y ^ 2)
    calc
      2 * |y| * |Real.sin (y ^ 2)| ≤ 2 * |y| * 1 :=
        mul_le_mul_of_nonneg_left hsin (by positivity)
      _ = 2 * |y| := mul_one _
      _ ≤ 2 * R := mul_le_mul_of_nonneg_left hy_abs zero_le_two
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc (-R) R)
    (abs_le.mp hv₁) (abs_le.mp hv₂)
  simpa only [Real.norm_eq_abs] using hmv

private lemma abs_example2RHS_le (t u v : ℝ) :
    |example2RHS t u v| ≤ 2 := by
  rw [example2RHS_def]
  have h1 : |Real.sin (u ^ 2)| ≤ 1 := Real.abs_sin_le_one (u ^ 2)
  have h2 : |Real.cos (v ^ 2)| ≤ 1 := Real.abs_cos_le_one (v ^ 2)
  exact (abs_add_le _ _).trans (by linarith)

private lemma abs_example2RHS_sub_le {R : ℝ} (t : ℝ) {u₁ v₁ u₂ v₂ : ℝ}
    (hu₁ : |u₁| ≤ R) (hu₂ : |u₂| ≤ R) (hv₁ : |v₁| ≤ R) (hv₂ : |v₂| ≤ R) :
    |example2RHS t u₂ v₂ - example2RHS t u₁ v₁| ≤
      (2 * R) * |u₂ - u₁| + (2 * R) * |v₂ - v₁| := by
  rw [example2RHS_def, example2RHS_def]
  have hsplit :
      (Real.sin (u₂ ^ 2) + Real.cos (v₂ ^ 2)) - (Real.sin (u₁ ^ 2) + Real.cos (v₁ ^ 2)) =
        (Real.sin (u₂ ^ 2) - Real.sin (u₁ ^ 2)) + (Real.cos (v₂ ^ 2) - Real.cos (v₁ ^ 2)) := by
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_sin_sq_sub_sin_sq_le hu₁ hu₂) (abs_cos_sq_sub_cos_sq_le hv₁ hv₂))

/-- Verification of all Theorem 1, Theorem 2, and Theorem 3 strip and Lipschitz hypotheses for
Example 2 (`\eqref{eq:exam2}`) with `M = 2` and `L₁ = L₂ = 7 / 3` on `\mathcal{D}_2`
(giving contraction factor `(7 / 3 + 7 / 3) * (1 / 12) = 7 / 18 < 1`). -/
theorem example2_domainDM_bounds :
    (∀ p ∈ domainDM mixedDirichletNeumannBC 1 example2Data 2, |example2RHS p.1 p.2.1 p.2.2| ≤ 2) ∧
      (∀ p₁ ∈ domainDM mixedDirichletNeumannBC 1 example2Data 2,
        ∀ p₂ ∈ domainDM mixedDirichletNeumannBC 1 example2Data 2,
        p₁.1 = p₂.1 → |example2RHS p₂.1 p₂.2.1 p₂.2.2 - example2RHS p₁.1 p₁.2.1 p₁.2.2| ≤
          (7 / 3) * |p₂.2.1 - p₁.2.1| + (7 / 3) * |p₂.2.2 - p₁.2.2|) ∧
      ((7 / 3 + 7 / 3) * greenL1Bound mixedDirichletNeumannBC 1 < 1) := by
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hR2_le : 2 * stripRadius mixedDirichletNeumannBC 1 example2Data 2 ≤ 7 / 3 := by
    rw [stripRadius_example2]
    linarith
  refine ⟨fun p _ ↦ abs_example2RHS_le p.1 p.2.1 p.2.2, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ ht
    rw [mem_domainDM_iff] at hp₁ hp₂
    have hlip := abs_example2RHS_sub_le p₁.1 hp₁.2.1 hp₂.2.1 hp₁.2.2 hp₂.2.2
    rw [← ht]
    calc
      |example2RHS p₁.1 p₂.2.1 p₂.2.2 - example2RHS p₁.1 p₁.2.1 p₁.2.2|
          ≤ (2 * stripRadius mixedDirichletNeumannBC 1 example2Data 2) * |p₂.2.1 - p₁.2.1| +
              (2 * stripRadius mixedDirichletNeumannBC 1 example2Data 2) * |p₂.2.2 - p₁.2.2| := hlip
      _ ≤ (7 / 3) * |p₂.2.1 - p₁.2.1| + (7 / 3) * |p₂.2.2 - p₁.2.2| :=
          add_le_add
            (mul_le_mul_of_nonneg_right hR2_le (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hR2_le (abs_nonneg _))
  · rw [greenL1Bound_mixedDirichletNeumannBC]
    norm_num

/-! ### 4. Existence, Uniqueness, and Continuous/Discrete Convergence for Example 2 -/

/-- **Existence and uniqueness for Example 2 (`\eqref{eq:exam2}`)**: by Theorem 1
(``), the third-order functional differential equation BVP
`u'''(t) = sin(u²(t)) + cos(u²(t²))` on `[0, 1]` with `u(0) = 0`, `u'(0) = π`, `u'(1) = -π`
admits a unique `C³([0, 1])` solution `u` satisfying
`|u(t)| ≤ stripRadius mixedDirichletNeumannBC 1 example2Data 2` (`= π / 4 + 1 / 6`). -/
theorem example2_existence_uniqueness :
    (∃ u : ℝ → ℝ,
      IsBVPSolution mixedDirichletNeumannBC 1 example2Data example2RHS (fun t ↦ t ^ 2) u ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        |u t| ≤ stripRadius mixedDirichletNeumannBC 1 example2Data 2) ∧
    (∀ u₁ u₂ : ℝ → ℝ,
      IsBVPSolution mixedDirichletNeumannBC 1 example2Data example2RHS (fun t ↦ t ^ 2) u₁ →
      (∀ t ∈ Icc (0 : ℝ) 1,
        |u₁ t| ≤ stripRadius mixedDirichletNeumannBC 1 example2Data 2) →
      IsBVPSolution mixedDirichletNeumannBC 1 example2Data example2RHS (fun t ↦ t ^ 2) u₂ →
      (∀ t ∈ Icc (0 : ℝ) 1,
        |u₂ t| ≤ stripRadius mixedDirichletNeumannBC 1 example2Data 2) →
      EqOn u₁ u₂ (Icc 0 1)) := by
  obtain ⟨hbound, hlip, hq⟩ := example2_domainDM_bounds
  exact thm1_existence_uniqueness zero_lt_one isNonresonant_mixedDirichletNeumannBC (by norm_num)
    example2Delay_contDiffOn.continuousOn (fun _ ht ↦ example2Delay_mem_Icc ht)
    example2RHS_contDiff.continuous.continuousOn hbound (by norm_num) (by norm_num) hlip hq

/-- **Continuous and discrete iterative convergence for Example 2 (`\eqref{eq:exam2}`)**:
by Theorem 2 (``) and Theorem 3 (``), starting from `ψ₀(t) = 1`, the
continuous iterates `contPsi` and `contU` converge geometrically to the unique solution `u` at
rate `(7 / 18)^k`, and for every `k : ℕ` the discrete trapezoidal iterates
`discU mixedDirichletNeumannBC 1 example2Data example2RHS (fun t ↦ t ^ 2) N k` satisfy the total
grid max-norm error estimate `O((7 / 18)^k + (1 / N)²)`. -/
theorem example2_convergence :
    let d : ℝ :=
      supNormOn
        (fun s ↦
          contPsi mixedDirichletNeumannBC 1 example2Data example2RHS (fun t ↦ t ^ 2)
              (defaultPsi0 example2RHS) 1 s -
            defaultPsi0 example2RHS s)
        1
    ∃ u : ℝ → ℝ,
      IsBVPSolution mixedDirichletNeumannBC 1 example2Data example2RHS (fun t ↦ t ^ 2) u ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        |u t| ≤ stripRadius mixedDirichletNeumannBC 1 example2Data 2) ∧
      (∀ (k : ℕ) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
        |contPsi mixedDirichletNeumannBC 1 example2Data example2RHS (fun t ↦ t ^ 2)
            (defaultPsi0 example2RHS) k t -
          example2RHS t (u t) (u (t ^ 2))| ≤
          ((7 / 18 : ℝ) ^ k / (11 / 18)) * d ∧
        |contU mixedDirichletNeumannBC 1 example2Data example2RHS (fun t ↦ t ^ 2)
            (defaultPsi0 example2RHS) k t -
          u t| ≤
          (1 / 12 : ℝ) * (((7 / 18 : ℝ) ^ k / (11 / 18)) * d)) ∧
      (∀ k : ℕ, ∃ C_k ≥ 0, ∃ N_0 ≥ 1, ∀ {N : ℕ}, N_0 ≤ N →
        gridMaxNorm N (fun i ↦
          discU mixedDirichletNeumannBC 1 example2Data example2RHS (fun t ↦ t ^ 2) N k i -
            u (gridNode 1 N i)) ≤
          (1 / 12 : ℝ) * (((7 / 18 : ℝ) ^ k / (11 / 18)) * d) +
            C_k * (1 / (N : ℝ)) ^ 2) := by
  intro d
  obtain ⟨⟨u, hu_sol, hu_bound⟩, _⟩ := example2_existence_uniqueness
  obtain ⟨hbound, hlip, hq⟩ := example2_domainDM_bounds
  have hq_val : (7 / 3 + 7 / 3) * greenL1Bound mixedDirichletNeumannBC 1 = 7 / 18 := by
    rw [greenL1Bound_mixedDirichletNeumannBC]
    norm_num
  have h1q : (1 : ℝ) - 7 / 18 = 11 / 18 := by norm_num
  refine ⟨u, hu_sol, hu_bound, fun k {t} ht ↦ ?_, fun k ↦ ?_⟩
  · have hthm2 := thm2_defaultPsi0_convergence zero_lt_one isNonresonant_mixedDirichletNeumannBC
      (by norm_num) example2Delay_contDiffOn.continuousOn (fun _ hs ↦ example2Delay_mem_Icc hs)
      example2RHS_contDiff.continuous.continuousOn hbound (by norm_num) (by norm_num) hlip hq
      hu_sol hu_bound k ht
    dsimp only at hthm2
    rw [hq_val, greenL1Bound_mixedDirichletNeumannBC, h1q] at hthm2
    exact hthm2
  · obtain ⟨C_k, hC_nn, N_0, hN_ge, hN_bound⟩ :=
      thm3_total_error zero_lt_one isNonresonant_mixedDirichletNeumannBC (by norm_num)
        example2Delay_contDiffOn (fun _ hs ↦ example2Delay_mem_Icc hs)
        example2RHS_contDiff.contDiffOn hbound (by norm_num) (by norm_num) hlip hq
        hu_sol hu_bound k
    refine ⟨C_k, hC_nn, N_0, hN_ge, fun {N} hN ↦ ?_⟩
    have h1 := hN_bound hN
    rw [hq_val, greenL1Bound_mixedDirichletNeumannBC, h1q] at h1
    exact h1

end Papers.arxiv_2101_09519
