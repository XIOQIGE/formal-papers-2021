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
public import Papers.arxiv_2101_09519.Convergence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Example 1: Exact Solution, Strip Verification, Uniqueness, and Convergence

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Example 1 (`\eqref{eq:exam1}`) from Section 4 of
`Preprint_Paper2.tex` (`arXiv:2101.09519v1`):
`u'''(t) = e^t - (1 / 4) u(t) + (1 / 4) u²(t / 2)` on `[0, 1]` subject to
`u(0) = 1`, `u'(0) = 1`, `u'(1) = e`, with exact solution `u(t) = e^t`.

## Main declarations

* `Papers.arxiv_2101_09519.example1RHS`, `Papers.arxiv_2101_09519.example1Data`:
  right-hand side `f(t, u, v) = e^t - (1 / 4) u + (1 / 4) v²` and boundary data `(1, 1, e)` for
  `ODE.ThirdOrderBVP.mixedDirichletNeumannBC` on `[0, 1]`.
* `Papers.arxiv_2101_09519.greenKernel_example1`,
  `Papers.arxiv_2101_09519.boundaryPoly_example1`,
  `Papers.arxiv_2101_09519.supNormOn_boundaryPoly_example1`,
  `Papers.arxiv_2101_09519.stripRadius_example1`:
  explicit piecewise Green's kernel `G(t, s)`, exact quadratic boundary polynomial
  `g(t) = 1 + t + ((e - 1) / 2) t²`, supremum norm `‖g‖ = (e + 3) / 2`, and strip radius
  `(e + 3) / 2 + M / 12`.
* `Papers.arxiv_2101_09519.example1_numerical_discrepancies`:
  exact proof that `greenL1Bound mixedDirichletNeumannBC 1 = 1 / 12 ≠ 1 / 2`,
  `supNormOn (boundaryPoly mixedDirichletNeumannBC 1 example1Data) 1 = (e + 3) / 2 ≠ 2.7183`, and
  the paper's `L₂ = 1.7004` fails the Lipschitz bound near `|v| = R` on `\mathcal{D}_{13 / 2}`.
* `Papers.arxiv_2101_09519.example1_exact_solution`:
  verification that `u(t) = e^t` is a `C³([0, 1])` solution of `\eqref{eq:exam1}`.
* `Papers.arxiv_2101_09519.example1_domainDM_bounds`:
  verification on `\mathcal{D}_M` (`M = 13 / 2`) of `|f(t, u, v)| ≤ 13 / 2`, Lipschitz constants
  `L₁ = 1 / 4` and `L₂ = 171 / 100` with contraction factor
  `q = (1 / 4 + 171 / 100) (1 / 12) = 49 / 300 < 1`, and
  `|e^t| ≤ stripRadius mixedDirichletNeumannBC 1 example1Data (13 / 2)`.
* `Papers.arxiv_2101_09519.example1_unique_solution_and_convergence`:
  uniqueness of `u(t) = e^t` in the strip
  `|u(t)| ≤ stripRadius mixedDirichletNeumannBC 1 example1Data (13 / 2)` via Theorem 1
  (``), geometric continuous convergence via Theorem 2 (``), and
  `O((49 / 300)^k + (1 / N)²)` discrete grid max-norm error via Theorem 3 (``).

## Source correspondence

`Preprint_Paper2.tex` (`arXiv:2101.09519v1`), Section 4, Example 1:
* `\eqref{eq:exam1}`: `Papers.arxiv_2101_09519.example1RHS`,
  `Papers.arxiv_2101_09519.example1Data`, `Papers.arxiv_2101_09519.example1_exact_solution`.
* Green's kernel `G(t, s)`, constant `M₀`, boundary polynomial `g(t)`, strip verification, and
  convergence:
  `Papers.arxiv_2101_09519.greenKernel_example1`,
  `Papers.arxiv_2101_09519.boundaryPoly_example1`,
  `Papers.arxiv_2101_09519.supNormOn_boundaryPoly_example1`,
  `Papers.arxiv_2101_09519.example1_numerical_discrepancies`,
  `Papers.arxiv_2101_09519.example1_domainDM_bounds`,
  `Papers.arxiv_2101_09519.example1_unique_solution_and_convergence`.

## Formalization Notes

* Section 4, Example 1 (lines 506 and 510): the preprint writes `M₀ = 1 / 2` instead of the exact
  value `greenL1Bound mixedDirichletNeumannBC 1 = 1 / 12`, evaluates `‖g‖` as
  `2 + (e - 1) / 2 = 2.7183` instead of
  `supNormOn (boundaryPoly mixedDirichletNeumannBC 1 example1Data) 1 = (e + 3) / 2` (`≈ 2.85914`),
  and rounds the `v`-Lipschitz constant on `\mathcal{D}_{6.5}` downward to `L₂ = 1.7004` whereas
  `R / 2 = ((e + 3) / 2 + 13 / 24) / 2 ≈ 1.70040379 > 1.7004`. All three discrepancies (including a
  witness pair in `\mathcal{D}_{6.5}` violating `L₂ = 1.7004`) are proved in
  `Papers.arxiv_2101_09519.example1_numerical_discrepancies`.
-/

@[expose] public section

namespace Papers.arxiv_2101_09519

open Set ODE.ThirdOrderBVP

/-! ### 1. Problem Data, Right-Hand Side, and Delay Function (`\eqref{eq:exam1}`) -/

/-- Nonlinear right-hand side `f(t, u, v) = e^t - (1 / 4) u + (1 / 4) v²` for Example 1
(`\eqref{eq:exam1}`). -/
noncomputable def example1RHS (t u v : ℝ) : ℝ :=
  Real.exp t - (1 / 4) * u + (1 / 4) * v ^ 2

/-- Definitional formula for `example1RHS`. -/
lemma example1RHS_def (t u v : ℝ) :
    example1RHS t u v = Real.exp t - (1 / 4) * u + (1 / 4) * v ^ 2 := rfl

/-- Default initial iterate `defaultPsi0 example1RHS t = e^t` for Example 1. -/
@[simp, grind =]
lemma defaultPsi0_example1RHS (t : ℝ) :
    defaultPsi0 example1RHS t = Real.exp t := by
  simp [defaultPsi0_def, example1RHS_def]

/-- Boundary data vector `![1, 1, Real.exp 1]` for `u(0) = 1`, `u'(0) = 1`, `u'(1) = e` in
`\eqref{eq:exam1}`. -/
noncomputable def example1Data : Fin 3 → ℝ :=
  ![1, 1, Real.exp 1]

/-- Definitional formula for `example1Data`. -/
lemma example1Data_def :
    example1Data = ![1, 1, Real.exp 1] := rfl

/-- Zero-th component of `example1Data` (`u(0) = 1`). -/
@[simp, grind =]
lemma example1Data_zero : example1Data 0 = 1 := rfl

/-- First component of `example1Data` (`u'(0) = 1`). -/
@[simp, grind =]
lemma example1Data_one : example1Data 1 = 1 := rfl

/-- Second component of `example1Data` (`u'(1) = Real.exp 1`). -/
@[simp, grind =]
lemma example1Data_two : example1Data 2 = Real.exp 1 := rfl

private lemma example1RHS_contDiff :
    ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ example1RHS p.1 p.2.1 p.2.2) := by
  have hfun : (fun p : ℝ × ℝ × ℝ ↦ example1RHS p.1 p.2.1 p.2.2) =
      fun p : ℝ × ℝ × ℝ ↦ Real.exp p.1 - (1 / 4) * p.2.1 + (1 / 4) * p.2.2 ^ 2 :=
    funext fun p ↦ example1RHS_def p.1 p.2.1 p.2.2
  rw [hfun]
  have ht : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ Real.exp p.1) :=
    Real.contDiff_exp.comp contDiff_fst
  have hu : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ (1 / 4 : ℝ) * p.2.1) :=
    contDiff_const.mul contDiff_snd.fst
  have hv : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ (1 / 4 : ℝ) * p.2.2 ^ 2) :=
    contDiff_const.mul ((contDiff_snd.snd).pow 2)
  exact (ht.sub hu).add hv

private lemma example1Delay_contDiffOn :
    ContDiffOn ℝ 2 (fun t : ℝ ↦ t / 2) (Icc 0 1) :=
  (contDiff_id.div_const 2).contDiffOn

private lemma example1Delay_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t / 2 ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-! ### 2. Exact Boundary Polynomial, Strip Radius, and Numerical Discrepancies -/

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

/-- Explicit closed form of the Green's kernel for Example 1 (`\eqref{eq:exam1}`, lines
498–501): `G(t, s) = (s / 2) * (t ^ 2 - 2 * t + s)` for `s ≤ t` and `(t ^ 2 / 2) * (s - 1)` for
`t < s`. -/
theorem greenKernel_example1 (t s : ℝ) :
    greenKernel mixedDirichletNeumannBC 1 t s =
      if s ≤ t then (s / 2) * (t ^ 2 - 2 * t + s) else (t ^ 2 / 2) * (s - 1) := by
  rw [greenKernel_mixedDirichletNeumannBC]
  split_ifs <;> ring

/-- Exact closed form of the quadratic boundary polynomial for Example 1 (`\eqref{eq:exam1}`):
`boundaryPoly mixedDirichletNeumannBC 1 example1Data t = 1 + t + ((Real.exp 1 - 1) / 2) * t ^ 2`.
-/
theorem boundaryPoly_example1 (t : ℝ) :
    boundaryPoly mixedDirichletNeumannBC 1 example1Data t =
      1 + t + ((Real.exp 1 - 1) / 2) * t ^ 2 := by
  rw [boundaryPoly_def, Fin.sum_univ_three, dualBasis_mixedDirichletNeumannBC_zero,
    dualBasis_mixedDirichletNeumannBC_one, dualBasis_mixedDirichletNeumannBC_two]
  simp only [Fin.isValue, example1Data_zero, example1Data_one, example1Data_two]
  ring

/-- Exact supremum norm
`supNormOn (boundaryPoly mixedDirichletNeumannBC 1 example1Data) 1 = (Real.exp 1 + 3) / 2`
(attained at `t = 1`). -/
theorem supNormOn_boundaryPoly_example1 :
    supNormOn (boundaryPoly mixedDirichletNeumannBC 1 example1Data) 1 = (Real.exp 1 + 3) / 2 := by
  have he2 : 2 < Real.exp 1 := Real.exp_one_gt_two
  have hc_pos : 0 < (Real.exp 1 - 1) / 2 := by linarith
  have hone_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hone_val :
      |boundaryPoly mixedDirichletNeumannBC 1 example1Data 1| = (Real.exp 1 + 3) / 2 := by
    rw [boundaryPoly_example1]
    have heq : 1 + (1 : ℝ) + ((Real.exp 1 - 1) / 2) * (1 : ℝ) ^ 2 = (Real.exp 1 + 3) / 2 := by
      ring
    rw [heq, abs_of_pos (by linarith)]
  refine le_antisymm ?_ ?_
  · refine supNormOn_le zero_le_one fun t ht ↦ ?_
    rw [boundaryPoly_example1]
    have hsq_nn : 0 ≤ t ^ 2 := sq_nonneg t
    have hsq_le : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have hnonneg : 0 ≤ 1 + t + ((Real.exp 1 - 1) / 2) * t ^ 2 := by
      nlinarith [ht.1, hc_pos, hsq_nn]
    have hupper : 1 + t + ((Real.exp 1 - 1) / 2) * t ^ 2 ≤ (Real.exp 1 + 3) / 2 := by
      have hterm : ((Real.exp 1 - 1) / 2) * t ^ 2 ≤ (Real.exp 1 - 1) / 2 := by
        nlinarith [hc_pos, hsq_le]
      linarith [ht.2]
    rw [abs_of_nonneg hnonneg]
    exact hupper
  · rw [← hone_val]
    exact abs_le_supNormOn
      ((contDiff_boundaryPoly (n := 0)
        mixedDirichletNeumannBC 1 example1Data).continuous.continuousOn)
      hone_mem

/-- Exact strip radius
`stripRadius mixedDirichletNeumannBC 1 example1Data M = (Real.exp 1 + 3) / 2 + M / 12` for
Example 1. -/
theorem stripRadius_example1 (M : ℝ) :
    stripRadius mixedDirichletNeumannBC 1 example1Data M = (Real.exp 1 + 3) / 2 + M / 12 := by
  rw [stripRadius_def, supNormOn_boundaryPoly_example1, greenL1Bound_mixedDirichletNeumannBC]
  ring

/-- Verification of the exact constants and numerical discrepancies in Section 4, Example 1
(lines 506 and 510): `greenL1Bound mixedDirichletNeumannBC 1 = 1 / 12 ≠ 1 / 2`,
`supNormOn (boundaryPoly mixedDirichletNeumannBC 1 example1Data) 1 = (Real.exp 1 + 3) / 2 ≠ 2.7183`,
and a concrete witness pair in `domainDM mixedDirichletNeumannBC 1 example1Data (13 / 2)`
violating the preprint's rounded `L₂ = 1.7004` Lipschitz bound (since `R / 2 > 1.7004`). -/
theorem example1_numerical_discrepancies :
    let R : ℝ := stripRadius mixedDirichletNeumannBC 1 example1Data (13 / 2)
    greenL1Bound mixedDirichletNeumannBC 1 = 1 / 12 ∧
      greenL1Bound mixedDirichletNeumannBC 1 ≠ 1 / 2 ∧
      supNormOn (boundaryPoly mixedDirichletNeumannBC 1 example1Data) 1 ≠ 2.7183 ∧
      (17004 / 10000 : ℝ) < R / 2 ∧
      ∃ p₁ ∈ domainDM mixedDirichletNeumannBC 1 example1Data (13 / 2),
        ∃ p₂ ∈ domainDM mixedDirichletNeumannBC 1 example1Data (13 / 2),
          p₁.1 = p₂.1 ∧
            (1 / 4 : ℝ) * |p₂.2.1 - p₁.2.1| + (17004 / 10000 : ℝ) * |p₂.2.2 - p₁.2.2| <
              |example1RHS p₂.1 p₂.2.1 p₂.2.2 - example1RHS p₁.1 p₁.2.1 p₁.2.2| := by
  intro R
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hR_gt : (3.4008075 : ℝ) < R := by
    dsimp [R]
    rw [stripRadius_example1]
    linarith
  have hhalf_gt : (17004 / 10000 : ℝ) < R / 2 := by linarith
  refine ⟨greenL1Bound_mixedDirichletNeumannBC, ?_, ?_, hhalf_gt, ?_⟩
  · rw [greenL1Bound_mixedDirichletNeumannBC]
    norm_num
  · rw [supNormOn_boundaryPoly_example1]
    linarith
  · have hR_pos : 0 < R := by linarith
    have hδ_pos : (0 : ℝ) < 1 / 1000000 := by norm_num
    have hR_δ_pos : 0 < R - (1 / 1000000 : ℝ) := by linarith
    refine ⟨(0, 0, R - (1 / 1000000 : ℝ)), ?_, (0, 0, R), ?_, rfl, ?_⟩
    · rw [mem_domainDM_iff]
      refine ⟨left_mem_Icc.mpr zero_le_one, by simpa using hR_pos.le, ?_⟩
      rw [abs_of_pos hR_δ_pos]
      linarith
    · rw [mem_domainDM_iff]
      refine ⟨left_mem_Icc.mpr zero_le_one, by simpa using hR_pos.le, by rw [abs_of_pos hR_pos]⟩
    · have hdiff :
          |example1RHS 0 0 R - example1RHS 0 0 (R - (1 / 1000000 : ℝ))| =
            ((2 * R - 1 / 1000000) / 4) * (1 / 1000000) := by
        rw [example1RHS_def, example1RHS_def]
        have heq : (Real.exp 0 - (1 / 4) * 0 + (1 / 4) * R ^ 2) -
            (Real.exp 0 - (1 / 4) * 0 + (1 / 4) * (R - (1 / 1000000 : ℝ)) ^ 2) =
            ((2 * R - 1 / 1000000) / 4) * (1 / 1000000) := by ring
        rw [heq, abs_of_pos (mul_pos (by linarith) hδ_pos)]
      have hlin : (1 / 4 : ℝ) * |0 - 0| +
            (17004 / 10000 : ℝ) * |R - (R - (1 / 1000000 : ℝ))| =
          (17004 / 10000 : ℝ) * (1 / 1000000) := by
        norm_num
      rw [hdiff, hlin]
      have hslop : (17004 / 10000 : ℝ) < (2 * R - 1 / 1000000) / 4 := by linarith
      exact mul_lt_mul_of_pos_right hslop hδ_pos

/-! ### 3. Exact Solution, Strip Bounds, and Lipschitz Verification (`M = 13 / 2`) -/

/-- Exact solution `u(t) = e^t` of Example 1 (`\eqref{eq:exam1}`) on `[0, 1]`. -/
theorem example1_exact_solution :
    IsBVPSolution mixedDirichletNeumannBC 1 example1Data example1RHS (fun t ↦ t / 2) Real.exp := by
  rw [isBVPSolution_iff]
  have hd1 : ∀ x : ℝ, deriv Real.exp x = Real.exp x := fun _ ↦ by simp
  have hd2 : ∀ x : ℝ, iteratedDeriv 2 Real.exp x = Real.exp x := fun x ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    simp
  refine ⟨Real.contDiff_exp.contDiffOn, fun t ht ↦ ?_, fun i ↦ ?_⟩
  · rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      Real.contDiff_exp.contDiffAt ht,
      show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
      show iteratedDeriv 2 Real.exp = Real.exp from funext hd2, Real.deriv_exp, example1RHS_def]
    have hsq : (Real.exp (t / 2)) ^ 2 = Real.exp t := by
      rw [sq, ← Real.exp_add, add_halves]
    rw [hsq]
    ring
  · rw [(mixedDirichletNeumannBC i).evalWithin_eq_evalOn zero_lt_one Real.contDiff_exp]
    fin_cases i <;>
      simp [BoundaryFunctional.evalOn_def, mixedDirichletNeumannBC_def, hd1, hd2]

private lemma abs_example1RHS_sub_le {R : ℝ} (t u₁ v₁ u₂ v₂ : ℝ)
    (hv₁ : |v₁| ≤ R) (hv₂ : |v₂| ≤ R) :
    |example1RHS t u₂ v₂ - example1RHS t u₁ v₁| ≤
      (1 / 4) * |u₂ - u₁| + (R / 2) * |v₂ - v₁| := by
  rw [example1RHS_def, example1RHS_def]
  have hsplit :
      (Real.exp t - (1 / 4) * u₂ + (1 / 4) * v₂ ^ 2) -
          (Real.exp t - (1 / 4) * u₁ + (1 / 4) * v₁ ^ 2) =
        (-(1 / 4) * (u₂ - u₁)) + ((1 / 4) * (v₂ + v₁) * (v₂ - v₁)) := by
    ring
  have h1 : |-(1 / 4 : ℝ) * (u₂ - u₁)| = (1 / 4) * |u₂ - u₁| := by
    rw [abs_mul, show |-(1 / 4 : ℝ)| = 1 / 4 by norm_num]
  have hsum : |(1 / 4 : ℝ) * (v₂ + v₁)| ≤ R / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have htri : |v₂ + v₁| ≤ |v₂| + |v₁| := abs_add_le v₂ v₁
    linarith
  have h2 : |(1 / 4 : ℝ) * (v₂ + v₁) * (v₂ - v₁)| ≤ (R / 2) * |v₂ - v₁| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

/-- Verification of all Theorem 1, Theorem 2, and Theorem 3 strip, Lipschitz, and exact-solution
bounds for Example 1 (`\eqref{eq:exam1}`) with `M = 13 / 2`, `L₁ = 1 / 4`, and `L₂ = 171 / 100`
on `\mathcal{D}_{13 / 2}` (giving contraction factor
`q = (1 / 4 + 171 / 100) * (1 / 12) = 49 / 300 < 1`). -/
theorem example1_domainDM_bounds :
    (∀ p ∈ domainDM mixedDirichletNeumannBC 1 example1Data (13 / 2),
        |example1RHS p.1 p.2.1 p.2.2| ≤ 13 / 2) ∧
      (∀ p₁ ∈ domainDM mixedDirichletNeumannBC 1 example1Data (13 / 2),
        ∀ p₂ ∈ domainDM mixedDirichletNeumannBC 1 example1Data (13 / 2),
        p₁.1 = p₂.1 → |example1RHS p₂.1 p₂.2.1 p₂.2.2 - example1RHS p₁.1 p₁.2.1 p₁.2.2| ≤
          (1 / 4) * |p₂.2.1 - p₁.2.1| + (171 / 100) * |p₂.2.2 - p₁.2.2|) ∧
      ((1 / 4 + 171 / 100) * greenL1Bound mixedDirichletNeumannBC 1 < 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        |Real.exp t| ≤ stripRadius mixedDirichletNeumannBC 1 example1Data (13 / 2)) := by
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hR_lt : stripRadius mixedDirichletNeumannBC 1 example1Data (13 / 2) < 3401 / 1000 := by
    rw [stripRadius_example1]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [mem_domainDM_iff] at hp
    rw [example1RHS_def]
    have hexp : |Real.exp p.1| ≤ Real.exp 1 := by
      rw [abs_of_pos (Real.exp_pos p.1)]
      exact Real.exp_le_exp.mpr hp.1.2
    have hu : |(1 / 4 : ℝ) * p.2.1| ≤ (1 / 4) * (3401 / 1000) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith [hp.2.1]
    have hv : |(1 / 4 : ℝ) * p.2.2 ^ 2| ≤ (1 / 4) * (3401 / 1000) ^ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_pow]
      nlinarith [abs_nonneg p.2.2, hp.2.2, hR_lt]
    have htri1 :
        |Real.exp p.1 - (1 / 4) * p.2.1 + (1 / 4) * p.2.2 ^ 2| ≤
          |Real.exp p.1 - (1 / 4) * p.2.1| + |(1 / 4) * p.2.2 ^ 2| := abs_add_le _ _
    have htri2 : |Real.exp p.1 - (1 / 4) * p.2.1| ≤ |Real.exp p.1| + |(1 / 4) * p.2.1| := by
      simpa [sub_eq_add_neg] using abs_add_le (Real.exp p.1) (-((1 / 4) * p.2.1))
    linarith
  · intro p₁ hp₁ p₂ hp₂ ht
    rw [mem_domainDM_iff] at hp₁ hp₂
    have hlip := abs_example1RHS_sub_le p₁.1 p₁.2.1 p₁.2.2 p₂.2.1 p₂.2.2 hp₁.2.2 hp₂.2.2
    have hhalf :
        stripRadius mixedDirichletNeumannBC 1 example1Data (13 / 2) / 2 ≤ 171 / 100 := by
      linarith
    rw [← ht]
    calc
      |example1RHS p₁.1 p₂.2.1 p₂.2.2 - example1RHS p₁.1 p₁.2.1 p₁.2.2|
          ≤ (1 / 4) * |p₂.2.1 - p₁.2.1| +
              (stripRadius mixedDirichletNeumannBC 1 example1Data (13 / 2) / 2) *
                |p₂.2.2 - p₁.2.2| := hlip
      _ ≤ (1 / 4) * |p₂.2.1 - p₁.2.1| + (171 / 100) * |p₂.2.2 - p₁.2.2| :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hhalf (abs_nonneg _))
  · rw [greenL1Bound_mixedDirichletNeumannBC]
    norm_num
  · intro t ht
    rw [abs_of_pos (Real.exp_pos t), stripRadius_example1]
    have hexp : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr ht.2
    linarith

/-! ### 4. Uniqueness and Continuous/Discrete Convergence for Example 1 -/

/-- **Uniqueness and iterative convergence for Example 1 (`\eqref{eq:exam1}`)**: by Theorem 1
(``), `Real.exp` is the unique `C³([0, 1])` solution of `\eqref{eq:exam1}` in the
strip `|u(t)| ≤ stripRadius mixedDirichletNeumannBC 1 example1Data (13 / 2)`
(`= (e + 3) / 2 + 13 / 24`); by Theorem 2 (``) and Theorem 3 (``),
starting from `ψ₀(t) = e^t`, the continuous iterates converge geometrically to `Real.exp` at
rate `(49 / 300)^k` and the discrete trapezoidal iterates
`discU mixedDirichletNeumannBC 1 example1Data example1RHS (fun t ↦ t / 2) N k` converge to
`Real.exp` with total grid max-norm error `O((49 / 300)^k + (1 / N)²)`. -/
theorem example1_unique_solution_and_convergence :
    let d : ℝ :=
      supNormOn
        (fun s ↦
          contPsi mixedDirichletNeumannBC 1 example1Data example1RHS (fun t ↦ t / 2)
              (defaultPsi0 example1RHS) 1 s -
            defaultPsi0 example1RHS s)
        1
    IsBVPSolution mixedDirichletNeumannBC 1 example1Data example1RHS (fun t ↦ t / 2) Real.exp ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        |Real.exp t| ≤ stripRadius mixedDirichletNeumannBC 1 example1Data (13 / 2)) ∧
      (∀ u : ℝ → ℝ,
        IsBVPSolution mixedDirichletNeumannBC 1 example1Data example1RHS (fun t ↦ t / 2) u →
        (∀ t ∈ Icc (0 : ℝ) 1,
          |u t| ≤ stripRadius mixedDirichletNeumannBC 1 example1Data (13 / 2)) →
        EqOn u Real.exp (Icc 0 1)) ∧
      (∀ (k : ℕ) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
        |contPsi mixedDirichletNeumannBC 1 example1Data example1RHS (fun t ↦ t / 2)
            (defaultPsi0 example1RHS) k t -
          example1RHS t (Real.exp t) (Real.exp (t / 2))| ≤
          ((49 / 300 : ℝ) ^ k / (251 / 300)) * d ∧
        |contU mixedDirichletNeumannBC 1 example1Data example1RHS (fun t ↦ t / 2)
            (defaultPsi0 example1RHS) k t -
          Real.exp t| ≤
          (1 / 12 : ℝ) * (((49 / 300 : ℝ) ^ k / (251 / 300)) * d)) ∧
      (∀ k : ℕ, ∃ C_k ≥ 0, ∃ N_0 ≥ 1, ∀ {N : ℕ}, N_0 ≤ N →
        gridMaxNorm N (fun i ↦
          discU mixedDirichletNeumannBC 1 example1Data example1RHS (fun t ↦ t / 2) N k i -
            Real.exp (gridNode 1 N i)) ≤
          (1 / 12 : ℝ) * (((49 / 300 : ℝ) ^ k / (251 / 300)) * d) +
            C_k * (1 / (N : ℝ)) ^ 2) := by
  intro d
  obtain ⟨hbound, hlip, hq, hexp_bound⟩ := example1_domainDM_bounds
  have hexp_sol := example1_exact_solution
  have huniq := (thm1_existence_uniqueness zero_lt_one isNonresonant_mixedDirichletNeumannBC
    (by norm_num) example1Delay_contDiffOn.continuousOn (fun _ ht ↦ example1Delay_mem_Icc ht)
    example1RHS_contDiff.continuous.continuousOn hbound (by norm_num) (by norm_num) hlip hq).2
  have hq_val : (1 / 4 + 171 / 100) * greenL1Bound mixedDirichletNeumannBC 1 = 49 / 300 := by
    rw [greenL1Bound_mixedDirichletNeumannBC]
    norm_num
  have h1q_val : (1 : ℝ) - 49 / 300 = 251 / 300 := by
    norm_num
  refine ⟨hexp_sol, hexp_bound,
    fun u hu hu_bound ↦ huniq u Real.exp hu hu_bound hexp_sol hexp_bound,
    fun k {t} ht ↦ ?_, fun k ↦ ?_⟩
  · have hthm2 := thm2_defaultPsi0_convergence zero_lt_one isNonresonant_mixedDirichletNeumannBC
      (by norm_num) example1Delay_contDiffOn.continuousOn (fun _ hs ↦ example1Delay_mem_Icc hs)
      example1RHS_contDiff.continuous.continuousOn hbound (by norm_num) (by norm_num) hlip hq
      hexp_sol hexp_bound k ht
    dsimp only at hthm2
    rw [hq_val, h1q_val, greenL1Bound_mixedDirichletNeumannBC] at hthm2
    exact hthm2
  · have hthm3 := thm3_total_error zero_lt_one isNonresonant_mixedDirichletNeumannBC (by norm_num)
      example1Delay_contDiffOn (fun _ hs ↦ example1Delay_mem_Icc hs)
      example1RHS_contDiff.contDiffOn hbound (by norm_num) (by norm_num) hlip hq
      hexp_sol hexp_bound k
    rw [hq_val, h1q_val, greenL1Bound_mixedDirichletNeumannBC] at hthm3
    exact hthm3

end Papers.arxiv_2101_09519
