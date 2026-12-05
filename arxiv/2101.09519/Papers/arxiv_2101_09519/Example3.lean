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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2101_09519.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Example 3: Explicit Green's Kernel, Exact Solution, and Contraction Threshold

Formalization of Example 3 (`\eqref{eq:exam3}`) from Section 4 of
`Preprint_Paper2.tex` (`arXiv:2101.09519v1`):
`u'''(t) = -1 + 2 u(t / 2)²` on `[0, π]` subject to `u(0) = 0`, `u'(0) = 1`, `u(π) = 0`.

## Main declarations

* `Papers.arxiv_2101_09519.example3BC`, `Papers.arxiv_2101_09519.example3RHS`:
  boundary condition triple `(u(0), u'(0), u(π))` and right-hand side `f(t, u, v) = -1 + 2 v²`.
* `Papers.arxiv_2101_09519.isNonresonant_example3BC`:
  non-resonance of `example3BC` on `[0, π]`.
* `Papers.arxiv_2101_09519.greenKernel_example3BC`:
  explicit Green's kernel `G(t, s) = (t - s)₊² / 2 - t² (π - s)² / (2 π²)`.
* `Papers.arxiv_2101_09519.boundaryPoly_example3BC`,
  `Papers.arxiv_2101_09519.supNormOn_boundaryPoly_example3BC`:
  boundary polynomial `g(t) = t - t² / π` and its sup-norm `‖g‖ = π / 4`.
* `Papers.arxiv_2101_09519.greenL1Norm_example3BC`,
  `Papers.arxiv_2101_09519.greenL1Bound_example3BC`:
  slice `L¹` norm `t² (π - t) / 6` and uniform bound `M₀ = 2 π³ / 81` attained at `t = 2 π / 3`.
* `Papers.arxiv_2101_09519.example3_exact_solution`:
  verification that `u(t) = sin t` solves Example 3 on `[0, π]`.
* `Papers.arxiv_2101_09519.example3_not_contraction_on_domainDM`:
  proof that for every `M > 0`, no Lipschitz constants `L₁, L₂ ≥ 0` on `\mathcal{D}_M` can
  satisfy the contraction threshold `(L₁ + L₂) M₀ < 1` simultaneously with `|f| ≤ M` on
  `\mathcal{D}_M`.

## Source correspondence

`Preprint_Paper2.tex` (`arXiv:2101.09519v1`), Section 4, Example 3:
* `\eqref{eq:exam3}`: `Papers.arxiv_2101_09519.example3BC`,
  `Papers.arxiv_2101_09519.example3RHS`, `Papers.arxiv_2101_09519.example3_exact_solution`.
* Display formula for `G(t, s)`: `Papers.arxiv_2101_09519.greenKernel_example3BC`.
* Contraction-threshold remark: `Papers.arxiv_2101_09519.greenL1Bound_example3BC`,
  `Papers.arxiv_2101_09519.example3_not_contraction_on_domainDM`.
-/

@[expose] public section

namespace Papers.arxiv_2101_09519

open Set intervalIntegral ODE.ThirdOrderBVP

/-! ### 1. Boundary Conditions and Right-Hand Side (`\eqref{eq:exam3}`) -/

/-- Boundary condition triple `(u(0), u'(0), u(π))` for Example 3 (`\eqref{eq:exam3}`). -/
def example3BC : Fin 3 → BoundaryFunctional :=
  bcTypeOne 1 0 0 0 1 0 1 0 0

/-- Definitional formula for `example3BC`. -/
lemma example3BC_def :
    example3BC = bcTypeOne 1 0 0 0 1 0 1 0 0 := rfl

/-- Zero-th component of `example3BC` (`u(0)`). -/
@[simp, grind =]
lemma example3BC_zero :
    example3BC 0 = BoundaryFunctional.atZero 1 0 0 := rfl

/-- First component of `example3BC` (`u'(0)`). -/
@[simp, grind =]
lemma example3BC_one :
    example3BC 1 = BoundaryFunctional.atZero 0 1 0 := rfl

/-- Second component of `example3BC` (`u(π)`). -/
@[simp, grind =]
lemma example3BC_two :
    example3BC 2 = BoundaryFunctional.atRight 1 0 0 := rfl

/-- Nonlinear right-hand side `f(t, u, v) = -1 + 2 v²` for Example 3 (`\eqref{eq:exam3}`). -/
def example3RHS (_ _ v : ℝ) : ℝ :=
  -1 + 2 * v ^ 2

/-- Definitional formula for `example3RHS`. -/
lemma example3RHS_def (t u v : ℝ) :
    example3RHS t u v = -1 + 2 * v ^ 2 := rfl

/-! ### 2. Non-Resonance, Dual Basis, and Explicit Green's Kernel -/

/-- `example3BC` is non-resonant on `[0, π]`. -/
theorem isNonresonant_example3BC : IsNonresonant example3BC Real.pi := by
  rw [isNonresonant_iff, Matrix.det_fin_three]
  simp only [collocationMatrix_apply_zero, collocationMatrix_apply_one,
    collocationMatrix_apply_two, example3BC_zero, example3BC_one, example3BC_two,
    BoundaryFunctional.atZero_α₀, BoundaryFunctional.atZero_β₀, BoundaryFunctional.atZero_γ₀,
    BoundaryFunctional.atZero_α₁, BoundaryFunctional.atZero_β₁, BoundaryFunctional.atZero_γ₁,
    BoundaryFunctional.atRight_α₀, BoundaryFunctional.atRight_β₀, BoundaryFunctional.atRight_γ₀,
    BoundaryFunctional.atRight_α₁, BoundaryFunctional.atRight_β₁, BoundaryFunctional.atRight_γ₁]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  suffices hne : Real.pi ^ 2 / 2 ≠ 0 by
    convert hne using 1
    ring
  positivity

private lemma collocationMatrix_example3BC_inv :
    (collocationMatrix example3BC Real.pi)⁻¹ =
      Matrix.of fun i j : Fin 3 ↦ match i, j with
        | 0, 0 => 1
        | 1, 1 => 1
        | 2, 0 => -2 / Real.pi ^ 2
        | 2, 1 => -2 / Real.pi
        | 2, 2 => 2 / Real.pi ^ 2
        | _, _ => 0 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp only [collocationMatrix_apply, evalOn_quadBasis_zero, evalOn_quadBasis_one,
      evalOn_quadBasis_two]
  all_goals
    first
    | (simp [example3BC_def]; done)
    | (simp [example3BC_def]; field_simp [hpi]; norm_num)

private lemma dualBasis_example3BC_zero (t : ℝ) :
    dualBasis example3BC Real.pi 0 t = 1 - t ^ 2 / Real.pi ^ 2 := by
  rw [dualBasis_eq, collocationMatrix_example3BC_inv]
  simp
  ring

private lemma dualBasis_example3BC_one (t : ℝ) :
    dualBasis example3BC Real.pi 1 t = t - t ^ 2 / Real.pi := by
  rw [dualBasis_eq, collocationMatrix_example3BC_inv]
  simp
  ring

private lemma dualBasis_example3BC_two (t : ℝ) :
    dualBasis example3BC Real.pi 2 t = t ^ 2 / Real.pi ^ 2 := by
  rw [dualBasis_eq, collocationMatrix_example3BC_inv]
  simp

/-- Explicit closed form of `greenKernel example3BC Real.pi t s` on `ℝ`:
`(if s ≤ t then (t - s) ^ 2 / 2 else 0) - (t ^ 2 * (Real.pi - s) ^ 2) / (2 * Real.pi ^ 2)`. -/
theorem greenKernel_example3BC (t s : ℝ) :
    greenKernel example3BC Real.pi t s =
      (if s ≤ t then (t - s) ^ 2 / 2 else 0) -
        (t ^ 2 * (Real.pi - s) ^ 2) / (2 * Real.pi ^ 2) := by
  rw [greenKernel_def, Fin.sum_univ_three, dualBasis_example3BC_zero, dualBasis_example3BC_one,
    dualBasis_example3BC_two]
  have hr0 : rightResidual (example3BC 0) Real.pi s = 0 := by
    simp [rightResidual_def]
  have hr1 : rightResidual (example3BC 1) Real.pi s = 0 := by
    simp [rightResidual_def]
  have hr2 : rightResidual (example3BC 2) Real.pi s = (Real.pi - s) ^ 2 / 2 := by
    simp [rightResidual_def]
  rw [hr0, hr1, hr2]
  ring

/-- Nonpositivity of `greenKernel example3BC Real.pi t s` for `t, s ∈ [0, π]`. -/
theorem greenKernel_example3BC_nonpos {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) Real.pi)
    (hs : s ∈ Icc (0 : ℝ) Real.pi) :
    greenKernel example3BC Real.pi t s ≤ 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [greenKernel_example3BC]
  split_ifs with hst
  · have hfac :
        (t - s) ^ 2 / 2 - (t ^ 2 * (Real.pi - s) ^ 2) / (2 * Real.pi ^ 2) =
          -(s * (Real.pi - t) * (Real.pi * (t - s) + t * (Real.pi - s))) /
            (2 * Real.pi ^ 2) := by
      field_simp [hpi.ne']
      ring
    rw [hfac]
    have h1 : 0 ≤ s := hs.1
    have h2 : 0 ≤ Real.pi - t := sub_nonneg.mpr ht.2
    have h3 : 0 ≤ Real.pi * (t - s) + t * (Real.pi - s) := by
      have ha : 0 ≤ Real.pi * (t - s) := mul_nonneg hpi.le (sub_nonneg.mpr hst)
      have hb : 0 ≤ t * (Real.pi - s) := mul_nonneg ht.1 (sub_nonneg.mpr hs.2)
      linarith
    have hnum : 0 ≤ s * (Real.pi - t) * (Real.pi * (t - s) + t * (Real.pi - s)) :=
      mul_nonneg (mul_nonneg h1 h2) h3
    have hden : 0 ≤ 2 * Real.pi ^ 2 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) hden
  · have hnn : 0 ≤ (t ^ 2 * (Real.pi - s) ^ 2) / (2 * Real.pi ^ 2) := by positivity
    linarith

/-! ### 3. Boundary Polynomial and `L¹` Green's Bound -/

/-- Explicit closed form of `boundaryPoly example3BC Real.pi ![0, 1, 0] t`: `t - t ^ 2 / π`. -/
theorem boundaryPoly_example3BC (t : ℝ) :
    boundaryPoly example3BC Real.pi ![0, 1, 0] t = t - t ^ 2 / Real.pi := by
  rw [boundaryPoly_def, Fin.sum_univ_three, dualBasis_example3BC_zero, dualBasis_example3BC_one,
    dualBasis_example3BC_two]
  simp

/-- Exact supremum norm `supNormOn (boundaryPoly example3BC Real.pi ![0, 1, 0]) Real.pi = π / 4`
(attained at `t = π / 2`). -/
theorem supNormOn_boundaryPoly_example3BC :
    supNormOn (boundaryPoly example3BC Real.pi ![0, 1, 0]) Real.pi = Real.pi / 4 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hhalf_mem : Real.pi / 2 ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
  have hhalf_val :
      |boundaryPoly example3BC Real.pi ![0, 1, 0] (Real.pi / 2)| = Real.pi / 4 := by
    rw [boundaryPoly_example3BC]
    have heq : Real.pi / 2 - (Real.pi / 2) ^ 2 / Real.pi = Real.pi / 4 := by
      field_simp [hpi.ne']
      ring
    rw [heq, abs_of_pos (by linarith)]
  refine le_antisymm ?_ ?_
  · refine supNormOn_le hpi.le fun t ht ↦ ?_
    rw [boundaryPoly_example3BC]
    have hnonneg : 0 ≤ t - t ^ 2 / Real.pi := by
      have hfac : t - t ^ 2 / Real.pi = t * (Real.pi - t) / Real.pi := by
        field_simp [hpi.ne']
      rw [hfac]
      exact div_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) hpi.le
    have hupper : t - t ^ 2 / Real.pi ≤ Real.pi / 4 := by
      have hdiff : Real.pi / 4 - (t - t ^ 2 / Real.pi) = (Real.pi - 2 * t) ^ 2 / (4 * Real.pi) := by
        field_simp [hpi.ne']
        ring
      have hsq : 0 ≤ (Real.pi - 2 * t) ^ 2 / (4 * Real.pi) := by positivity
      linarith
    rw [abs_of_nonneg hnonneg]
    exact hupper
  · rw [← hhalf_val]
    exact abs_le_supNormOn
      (contDiff_boundaryPoly (n := 0) example3BC Real.pi ![0, 1, 0]).continuous.continuousOn
      hhalf_mem

/-- Exact value of `greenOp example3BC Real.pi (fun _ ↦ 1) t` for `t ∈ [0, π]`:
`-t ^ 2 * (π - t) / 6`. -/
theorem greenOp_example3BC_const_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Real.pi) :
    greenOp example3BC Real.pi (fun _ ↦ 1) t = -t ^ 2 * (Real.pi - t) / 6 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let u : ℝ → ℝ := fun s ↦ -s ^ 2 * (Real.pi - s) / 6
  have hu_eq : u = fun s ↦ s ^ 3 / 6 - (Real.pi / 6) * s ^ 2 := by
    ext s
    ring
  have hu_cd : ContDiff ℝ 3 u := by
    rw [hu_eq]
    exact ((contDiff_id.pow 3).div_const 6).sub (contDiff_const.mul (contDiff_id.pow 2))
  have hu_ode :
      ∀ s ∈ Icc (0 : ℝ) Real.pi, iteratedDerivWithin 3 u (Icc 0 Real.pi) s = 1 := fun s hs ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hpi) hu_cd.contDiffAt hs, hu_eq]
    have hsub :
        (fun x : ℝ ↦ x ^ 3 / 6 - (Real.pi / 6) * x ^ 2) =
          (fun x : ℝ ↦ x ^ 3 / 6) - (fun x : ℝ ↦ (Real.pi / 6) * x ^ 2) := rfl
    rw [hsub, iteratedDeriv_sub ((contDiff_id.pow 3).div_const 6).contDiffAt
      (contDiff_const.mul (contDiff_id.pow 2)).contDiffAt]
    simp [iteratedDeriv_div_const, iteratedDeriv_const_mul_field]
  have hu_bc : ∀ i : Fin 3, (example3BC i).evalWithin Real.pi u = 0 := fun i ↦ by
    rw [(example3BC i).evalWithin_eq_evalOn hpi hu_cd]
    have hd1 : ∀ x : ℝ, deriv u x = x ^ 2 / 2 - (Real.pi / 3) * x := fun x ↦ by
      rw [hu_eq]
      have h := (((hasDerivAt_pow 3 x).div_const 6).sub
        ((hasDerivAt_pow 2 x).const_mul (Real.pi / 6)))
      exact (h.congr_deriv (by ring)).deriv
    fin_cases i <;>
      simp [BoundaryFunctional.evalOn_def, hd1] <;>
      simp [u]
  have hiff :=
    (bvp_iff_eqOn_boundaryPoly_add_greenOp hpi isNonresonant_example3BC
      (ψ := fun _ ↦ 1) continuousOn_const (b := fun _ ↦ 0) (u := u)).mp
      ⟨hu_cd.contDiffOn, hu_ode, hu_bc⟩ t ht
  have hbp0 : boundaryPoly example3BC Real.pi (fun _ ↦ 0) t = 0 := by
    rw [boundaryPoly_def]
    simp
  rw [hbp0, zero_add] at hiff
  exact hiff.symm

/-- Exact closed form of `greenL1Norm example3BC Real.pi t` for `t ∈ [0, π]`:
`t ^ 2 * (π - t) / 6`. -/
theorem greenL1Norm_example3BC {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Real.pi) :
    greenL1Norm example3BC Real.pi t = t ^ 2 * (Real.pi - t) / 6 := by
  rw [greenL1Norm_def]
  have hcongr :
      ∫ s in (0 : ℝ)..Real.pi, |greenKernel example3BC Real.pi t s| =
        ∫ s in (0 : ℝ)..Real.pi, (-greenKernel example3BC Real.pi t s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le Real.pi_pos.le] at hs
    exact abs_of_nonpos (greenKernel_example3BC_nonpos ht hs)
  have hneg :
      ∫ s in (0 : ℝ)..Real.pi, (-greenKernel example3BC Real.pi t s) =
        -greenOp example3BC Real.pi (fun _ ↦ 1) t := by
    rw [intervalIntegral.integral_neg, greenOp_def]
    simp only [mul_one]
  rw [hcongr, hneg, greenOp_example3BC_const_one ht]
  ring

/-- Exact `L¹` Green's bound `greenL1Bound example3BC Real.pi = 2 * π ^ 3 / 81`
(attained at `t = 2 * π / 3`). -/
theorem greenL1Bound_example3BC :
    greenL1Bound example3BC Real.pi = 2 * Real.pi ^ 3 / 81 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have ht0_mem : 2 * Real.pi / 3 ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
  have ht0_val : greenL1Norm example3BC Real.pi (2 * Real.pi / 3) = 2 * Real.pi ^ 3 / 81 := by
    rw [greenL1Norm_example3BC ht0_mem]
    ring
  refine le_antisymm ?_ ?_
  · rw [greenL1Bound_def]
    refine csSup_le ⟨2 * Real.pi ^ 3 / 81, 2 * Real.pi / 3, ht0_mem, ht0_val⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [greenL1Norm_example3BC ht]
    have hdiff :
        2 * Real.pi ^ 3 / 81 - t ^ 2 * (Real.pi - t) / 6 =
          (Real.pi + 3 * t) * (2 * Real.pi - 3 * t) ^ 2 / 162 := by ring
    have hnn : 0 ≤ (Real.pi + 3 * t) * (2 * Real.pi - 3 * t) ^ 2 / 162 := by
      have h1 : 0 ≤ Real.pi + 3 * t := by linarith [ht.1]
      have h2 : 0 ≤ (2 * Real.pi - 3 * t) ^ 2 := sq_nonneg _
      positivity
    linarith
  · rw [← ht0_val]
    exact greenL1Norm_le_greenL1Bound example3BC ht0_mem

/-! ### 4. Exact Solution and Contraction-Threshold Analysis -/

private lemma iteratedDeriv_three_sin (t : ℝ) :
    iteratedDeriv 3 Real.sin t = -Real.cos t := by
  have hd1 : deriv Real.sin = Real.cos :=
    funext fun x ↦ (Real.hasDerivAt_sin x).deriv
  have hd2 : deriv Real.cos = fun x ↦ -Real.sin x :=
    funext fun x ↦ (Real.hasDerivAt_cos x).deriv
  have hd3 : deriv (fun x ↦ -Real.sin x) = fun x ↦ -Real.cos x :=
    funext fun x ↦ ((Real.hasDerivAt_sin x).neg).deriv
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
    show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    hd1, hd2, hd3]

/-- Exact solution `u(t) = sin t` of Example 3 (`\eqref{eq:exam3}`) on `[0, π]`. -/
theorem example3_exact_solution :
    IsBVPSolution example3BC Real.pi ![0, 1, 0] example3RHS (fun t ↦ t / 2) Real.sin := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine (isBVPSolution_iff example3BC Real.pi ![0, 1, 0] example3RHS (fun t ↦ t / 2) Real.sin).mpr
    ⟨Real.contDiff_sin.contDiffOn, fun t ht ↦ ?_, fun i ↦ ?_⟩
  · rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hpi)
      Real.contDiff_sin.contDiffAt ht, iteratedDeriv_three_sin, example3RHS_def]
    have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have h2 : t = 2 * (t / 2) := by ring
      calc
        Real.cos t = Real.cos (2 * (t / 2)) := by rw [← h2]
        _ = 1 - 2 * Real.sin (t / 2) ^ 2 := by
          rw [Real.cos_two_mul, Real.cos_sq']
          ring
    linarith
  · rw [(example3BC i).evalWithin_eq_evalOn hpi Real.contDiff_sin]
    have hd1 : deriv Real.sin 0 = 1 := by
      rw [(Real.hasDerivAt_sin 0).deriv, Real.cos_zero]
    fin_cases i <;> simp [BoundaryFunctional.evalOn_def, hd1]

/-- Explicit strip radius `stripRadius example3BC Real.pi ![0, 1, 0] M = π / 4 + (2 π³ / 81) M`. -/
theorem stripRadius_example3BC (M : ℝ) :
    stripRadius example3BC Real.pi ![0, 1, 0] M = Real.pi / 4 + (2 * Real.pi ^ 3 / 81) * M := by
  rw [stripRadius_def, supNormOn_boundaryPoly_example3BC, greenL1Bound_example3BC]

/-- For every `M ≥ 1` and `t ∈ [0, π]`, the exact solution triple
`(t, sin t, sin (t / 2))` lies in `domainDM example3BC Real.pi ![0, 1, 0] M` and satisfies
`|example3RHS t (sin t) (sin (t / 2))| ≤ 1 ≤ M`. -/
theorem example3_exact_solution_mem_domainDM {M : ℝ} (hM : 1 ≤ M) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) Real.pi) :
    (t, Real.sin t, Real.sin (t / 2)) ∈ domainDM example3BC Real.pi ![0, 1, 0] M ∧
      |example3RHS t (Real.sin t) (Real.sin (t / 2))| ≤ 1 := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hM0_gt : (2 : ℝ) / 3 < 2 * Real.pi ^ 3 / 81 := by
    nlinarith [sq_nonneg Real.pi, sq_nonneg (Real.pi - 3)]
  have hR1 : 1 ≤ stripRadius example3BC Real.pi ![0, 1, 0] M := by
    rw [stripRadius_example3BC]
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [mem_domainDM_iff]
    exact ⟨ht, (Real.abs_sin_le_one t).trans hR1, (Real.abs_sin_le_one (t / 2)).trans hR1⟩
  · rw [example3RHS_def, abs_le]
    have hsq0 : 0 ≤ Real.sin (t / 2) ^ 2 := sq_nonneg _
    have hsq1 : Real.sin (t / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one (t / 2)
    constructor <;> linarith

/-- For every `M > 0`, there do not exist Lipschitz constants `L₁, L₂ ≥ 0` on
`domainDM example3BC Real.pi ![0, 1, 0] M` simultaneously satisfying the `M`-bound
`|example3RHS p.1 p.2.1 p.2.2| ≤ M` on `domainDM`, the Lipschitz bound in `(u, v)` on `domainDM`,
and the contraction condition `(L₁ + L₂) * greenL1Bound example3BC Real.pi < 1`. -/
theorem example3_not_contraction_on_domainDM {M : ℝ} (hM : 0 < M) :
    ¬ ∃ L₁ L₂ : ℝ, 0 ≤ L₁ ∧ 0 ≤ L₂ ∧
      (∀ p ∈ domainDM example3BC Real.pi ![0, 1, 0] M,
        |example3RHS p.1 p.2.1 p.2.2| ≤ M) ∧
      (∀ t u₁ v₁ u₂ v₂,
        (t, u₁, v₁) ∈ domainDM example3BC Real.pi ![0, 1, 0] M →
        (t, u₂, v₂) ∈ domainDM example3BC Real.pi ![0, 1, 0] M →
        |example3RHS t u₂ v₂ - example3RHS t u₁ v₁| ≤ L₁ * |u₂ - u₁| + L₂ * |v₂ - v₁|) ∧
      (L₁ + L₂) * greenL1Bound example3BC Real.pi < 1 := by
  rintro ⟨L₁, L₂, hL₁, hL₂, _, hLip, hq⟩
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi : 0 < Real.pi := Real.pi_pos
  set R : ℝ := stripRadius example3BC Real.pi ![0, 1, 0] M
  have hR_pos : 0 < R := stripRadius_pos hpi isNonresonant_example3BC ![0, 1, 0] hM
  have hp0 : (0, 0, 0) ∈ domainDM example3BC Real.pi ![0, 1, 0] M :=
    zero_mem_domainDM hpi.le hR_pos.le
  have hpR : (0, 0, R) ∈ domainDM example3BC Real.pi ![0, 1, 0] M := by
    rw [mem_domainDM_iff]
    refine ⟨left_mem_Icc.mpr hpi.le, ?_, ?_⟩
    · simpa using hR_pos.le
    · rw [abs_of_pos hR_pos]
  have hlipR := hLip 0 0 0 0 R hp0 hpR
  simp only [example3RHS_def, sub_self, abs_zero, mul_zero, zero_add, sub_zero,
    abs_of_pos hR_pos] at hlipR
  have hdiff_eq : |-1 + 2 * R ^ 2 - (-1 + 2 * 0 ^ 2)| = 2 * R ^ 2 := by
    have hsub : -1 + 2 * R ^ 2 - (-1 + 2 * 0 ^ 2) = 2 * R ^ 2 := by ring
    rw [hsub, abs_of_pos (by positivity)]
  rw [hdiff_eq] at hlipR
  have h2R_le_L2 : 2 * R ≤ L₂ := by
    nlinarith [hR_pos]
  have hM0_gt : (2 : ℝ) / 3 < greenL1Bound example3BC Real.pi := by
    rw [greenL1Bound_example3BC]
    nlinarith [sq_nonneg Real.pi, sq_nonneg (Real.pi - 3)]
  have hR_gt : (3 : ℝ) / 4 < R := by
    change (3 : ℝ) / 4 < stripRadius example3BC Real.pi ![0, 1, 0] M
    rw [stripRadius_example3BC]
    have hterm : 0 < (2 * Real.pi ^ 3 / 81) * M := by positivity
    linarith
  have hL2_gt : (3 : ℝ) / 2 < L₂ := by linarith
  have hprod_gt : 1 < (L₁ + L₂) * greenL1Bound example3BC Real.pi := by
    nlinarith
  linarith

end Papers.arxiv_2101_09519
