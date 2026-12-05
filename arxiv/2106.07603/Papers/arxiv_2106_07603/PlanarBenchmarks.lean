module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente F. Candela, "On the Adimensional
   Scale Invariant Steffensen (ASIS) Method", arXiv:2106.07603 (arXiv:2106.07603v1),
   https://arxiv.org/abs/2106.07603. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2106_07603.BanachASIS

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Optimization Benchmarks, Banach Bridges, and Non-Degenerate Operator Witness

Formalization under standard Lean axioms of the Banach-operator specialization bridges for the
scalar benchmarks $f_1, f_2$, Strang's planar zigzag optimization remark and one-step adimensional
convergence, the planar nonlinear system benchmark, and a genuinely nonlinear heterogeneous
Banach-space witness $(E = \mathbb{R}^2_\infty \to V = \mathbb{R}^2_2)$ simultaneously
instantiating the semilocal Newton--Kantorovich and ASIS convergence and order theorems from
Sections 3, 5.2, 5.3, and 6 of Vicente F. Candela, *On the Adimensional Scale Invariant
Steffensen (ASIS) Method* (`arXiv:2106.07603`).

## Main declarations

- Banach specialization bridges for Examples 1 & 2 (`ℝ → ℝ`):
  `asisIter_example1Fun_zero_eq_scalarAsisIter`,
  `banachNewtonIter_example1Fun_zero_eq_scalarNewtonIter`,
  `banachSteffensenIter_example1Fun_zero_eq_scalarSteffensenIter`,
  `tendsto_asisIter_example1Fun_zero`, `tendsto_banachNewtonIter_example1Fun_zero`,
  `norm_asisIter_example1Fun_sub_lt_banachNewtonIter`,
  `norm_banachNewtonIter_example1Fun_sub_lt_banachSteffensenIter`,
  `asisIter_example2Fun_zero`, `banachNewtonIter_example2Fun_zero`,
  `tendsto_asisIter_example2Fun_zero`, `norm_asisIter_example2Fun_sub_lt_banachNewtonIter`.
- Strang's zigzag optimization vs one-step adimensional convergence (`EuclideanSpace ℝ (Fin 2)`):
  `zigzagObj`, `zigzagSys`, `hasGradientAt_zigzagObj`, `fderiv_zigzagObj_apply`,
  `zigzagSys_eq_zero_iff`, `zigzagSteepestStep`, `zigzagSteepestIter`,
  `zigzagObj_zigzagSteepestStep_le`, `zigzagSteepestIter_canonical_eq`,
  `zigzagObj_zigzagSteepestIter_succ`, `zigzagSteepestIter_canonical_ne_zero`,
  `adimCoord_zigzagSys`, `adimForm_zigzagSys`, `zigzag_adim_steepest_one_step`,
  `asisIter_zigzagSys_one`, `asisIter_zigzagSys_eq_zero`.
- Planar nonlinear system benchmark (`EuclideanSpace ℝ (Fin 2)`):
  `example3Obj`, `example3Sys`, `hasGradientAt_example3Obj`, `fderiv_example3Obj_apply`,
  `example3_quartic_obj_grad_zero_ne`, `example3Sys_eq_zero_iff`, `example3Obj_eq_zero_iff`,
  `norm_example3Sys_zero`, `fderiv_example3Sys_apply`, `fderiv_example3Sys_zero_apply`,
  `isInvertibleCLM_fderiv_example3Sys_zero`, `adimCoord_example3Sys_zero`,
  `adimInit_example3Sys_zero`, `norm_adimForm_example3Sys_zero_zero`,
  `fderiv_adimForm_example3Sys_zero_zero`, `example3_printed_adim_norm_ne_one`,
  `fderiv_example3Sys_symm`, `exists_fderiv_adimForm_example3Sys_not_symm`,
  `banachNewtonIter_example3Sys_zero_one`,
  `isInvertibleCLM_fderiv_banachNewtonIter_example3Sys_zero`,
  `tendsto_banachNewtonIter_example3Sys_zero`.
- Heterogeneous Banach-space witness (`(Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)`):
  `heteroBanachOp`, `heteroBanachRoot`, `fderiv_fderiv_heteroBanachOp_zero_ne_zero`,
  `differentiable_heteroBanachOp`, `differentiable_fderiv_heteroBanachOp`,
  `isInvertibleCLM_fderiv_heteroBanachOp_zero`, `norm_fderiv_fderiv_heteroBanachOp_le`,
  `heteroBanachOp_joint_asis_and_newton_witness`.

## Source correspondence

- `dimitstefarx.tex`: Remark on Strang's zigzag optimization and
  one-step adimensional convergence (`§5.2`, lines 651--656); Examples 1 and 2 (`§6`, lines
  760--805); Example 3 planar nonlinear system, adimensional transformation, and loss of gradient
  symmetry (`§6`, lines 806--837); joint Banach-space instantiation of `\label{newton}` (`§3`) and
  `\label{prin}` (`§5.3`).

## Formalization Notes

1. `§6`, Example 3 (line 813): the displayed objective $(y - x^2 + 2)^2 + (1 - x^2)^2$ has gradient
   $(0, 4) \ne (-2, 4) = F(0, 0)$ at the origin (`example3_quartic_obj_grad_zero_ne`), whereas the
   Rosenbrock-type objective `example3Obj` $(y - x^2 + 2)^2 + (1 - x)^2$ (the squared Euclidean
   norm of the quadratic curve $(y - x^2 + 2, 1 - x)$ noted on line 815) satisfies
   $\nabla \Phi = F$ everywhere (`hasGradientAt_example3Obj`).
2. `§6`, Example 3 (lines 821--828): the displayed coordinate signs $s = -(3/\sqrt{5}) x$,
   $t = (1/\sqrt{5}) y$ omit the minus sign of Definition 6 (`adimCoord_example3Sys_zero`), and the
   printed vector $(g_1(0, 0), g_2(0, 0)) = (1, -2/\sqrt{5})$ has Euclidean norm
   $3/\sqrt{5} \ne 1$ (`example3_printed_adim_norm_ne_one`), whereas `adimForm example3Sys 0`
   satisfies $\|G(0, 0)\| = 1$ and $DG(0, 0) = -I$ (`norm_adimForm_example3Sys_zero_zero`,
   `fderiv_adimForm_example3Sys_zero_zero`, `adimForm_example3Sys_zero_apply`).
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators

namespace Papers.arxiv_2106_07603

/-! ### 0. Private Planar Euclidean Helpers -/

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

@[simp]
private lemma vec2_zero (a b : ℝ) : (!₂[a, b] : E2) 0 = a := rfl

@[simp]
private lemma vec2_one (a b : ℝ) : (!₂[a, b] : E2) 1 = b := rfl

private lemma vec2_ext {p q : E2} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> assumption

private lemma vec2_eta (p : E2) : (!₂[p 0, p 1] : E2) = p :=
  vec2_ext rfl rfl

private lemma vec2_eq_smul_single (a b : ℝ) :
    (!₂[a, b] : E2) = a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 := by
  refine vec2_ext ?_ ?_
  · change a = (a • PiLp.single 2 (β := fun _ : Fin 2 ↦ ℝ) 0 1 +
      b • PiLp.single 2 (β := fun _ : Fin 2 ↦ ℝ) 1 1) 0
    simp
  · change b = (a • PiLp.single 2 (β := fun _ : Fin 2 ↦ ℝ) 0 1 +
      b • PiLp.single 2 (β := fun _ : Fin 2 ↦ ℝ) 1 1) 1
    simp

private lemma norm_sq_vec2 (a b : ℝ) : ‖(!₂[a, b] : E2)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl

private lemma norm_vec2 (a b : ℝ) : ‖(!₂[a, b] : E2)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_vec2]

private lemma inner_vec2 (p q : E2) : inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma sq_add_sq_pos_of_ne_zero {p : E2} (hp : p ≠ 0) : 0 < (p 0) ^ 2 + (p 1) ^ 2 := by
  by_contra! hle
  have h0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  exact hp (vec2_ext h0 h1)

private lemma hasFDerivAt_congr {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : E → V} {L M : E →L[ℝ] V} {x : E}
    (h : HasFDerivAt f L x) (hfg : ∀ z, f z = g z) (hLM : ∀ v, L v = M v) :
    HasFDerivAt g M x := by
  rwa [funext hfg, ContinuousLinearMap.ext hLM] at h

/-! ### 1. Banach-Operator Specialization Bridges for Scalar Examples 1 and 2 -/

section ScalarBanachBridges

private lemma continuous_deriv_example1Fun : Continuous (deriv example1Fun) := by
  rw [funext deriv_example1Fun]
  exact Real.continuous_exp.comp (continuous_id.sub continuous_const)

private lemma differentiable_example2Fun : Differentiable ℝ example2Fun := by
  rw [funext example2Fun_eq_example1Fun_mul]
  exact differentiable_example1Fun.comp (differentiable_id.const_mul 2)

private lemma continuous_deriv_example2Fun : Continuous (deriv example2Fun) := by
  rw [funext deriv_example2Fun]
  exact continuous_const.mul
    (Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub continuous_const))

/-- Exact coincidence of Banach `asisIter` and scalar `scalarAsisIter` on `example1Fun` at `0`. -/
theorem asisIter_example1Fun_zero_eq_scalarAsisIter :
    asisIter example1Fun 0 = scalarAsisIter example1Fun 0 := by
  have hf0 : example1Fun 0 ≠ 0 := (example1Fun_neg_iff.mpr zero_lt_one).ne
  have hdf0 : deriv example1Fun 0 ≠ 0 := by rw [deriv_example1Fun]; positivity
  exact funext (asisIter_eq_scalarAsisIter differentiable_example1Fun
    continuous_deriv_example1Fun hf0 hdf0)

/-- Exact coincidence of Banach `banachNewtonIter` and `scalarNewtonIter` on `example1Fun`
at `0`. -/
theorem banachNewtonIter_example1Fun_zero_eq_scalarNewtonIter :
    banachNewtonIter example1Fun 0 = scalarNewtonIter example1Fun 0 := by
  ext n; rw [banachNewtonIter_eq_iterate_scalarNewtonStep, scalarNewtonIter_apply]

/-- Exact coincidence of Banach `banachSteffensenIter` and `scalarSteffensenIter` on `example1Fun`
at `0`. -/
theorem banachSteffensenIter_example1Fun_zero_eq_scalarSteffensenIter :
    banachSteffensenIter example1Fun 0 = scalarSteffensenIter example1Fun 0 :=
  funext (banachSteffensenIter_eq_scalarSteffensenIter
    differentiable_example1Fun continuous_deriv_example1Fun 0)

/-- Global convergence `asisIter example1Fun 0 → 1` in Banach-operator form. -/
theorem tendsto_asisIter_example1Fun_zero :
    Tendsto (asisIter example1Fun 0) atTop (𝓝 1) := by
  rw [asisIter_example1Fun_zero_eq_scalarAsisIter]
  exact tendsto_scalarAsisIter_example1Fun_zero

/-- Global convergence `banachNewtonIter example1Fun 0 → 1` in Banach-operator form. -/
theorem tendsto_banachNewtonIter_example1Fun_zero :
    Tendsto (banachNewtonIter example1Fun 0) atTop (𝓝 1) := by
  rw [banachNewtonIter_example1Fun_zero_eq_scalarNewtonIter]
  exact tendsto_scalarNewtonIter_example1Fun_zero

/-- Global convergence `banachSteffensenIter example1Fun 0 → 1` in Banach-operator form. -/
theorem tendsto_banachSteffensenIter_example1Fun_zero :
    Tendsto (banachSteffensenIter example1Fun 0) atTop (𝓝 1) := by
  rw [banachSteffensenIter_example1Fun_zero_eq_scalarSteffensenIter]
  exact tendsto_scalarSteffensenIter_example1Fun_zero

/-- For every `n ≥ 1`, Banach ASIS has strictly smaller norm error than Banach Newton on
`example1Fun` initialized at `0`. -/
theorem norm_asisIter_example1Fun_sub_lt_banachNewtonIter {n : ℕ} (hn : 1 ≤ n) :
    ‖asisIter example1Fun 0 n - 1‖ < ‖banachNewtonIter example1Fun 0 n - 1‖ := by
  rw [congrFun asisIter_example1Fun_zero_eq_scalarAsisIter n,
    congrFun banachNewtonIter_example1Fun_zero_eq_scalarNewtonIter n,
    Real.norm_eq_abs, Real.norm_eq_abs]
  exact abs_scalarAsisIter_example1Fun_lt_newton hn

/-- For every `n ≥ 1`, Banach Newton has strictly smaller norm error than Banach Steffensen on
`example1Fun` initialized at `0`. -/
theorem norm_banachNewtonIter_example1Fun_sub_lt_banachSteffensenIter {n : ℕ} (hn : 1 ≤ n) :
    ‖banachNewtonIter example1Fun 0 n - 1‖ < ‖banachSteffensenIter example1Fun 0 n - 1‖ := by
  rw [congrFun banachNewtonIter_example1Fun_zero_eq_scalarNewtonIter n,
    congrFun banachSteffensenIter_example1Fun_zero_eq_scalarSteffensenIter n,
    Real.norm_eq_abs, Real.norm_eq_abs]
  exact abs_scalarNewtonIter_example1Fun_lt_steffensen hn

/-- Exact coincidence of Banach `asisIter` and scalar `scalarAsisIter` on `example2Fun` at `0`. -/
theorem asisIter_example2Fun_zero_eq_scalarAsisIter :
    asisIter example2Fun 0 = scalarAsisIter example2Fun 0 := by
  have hf0 : example2Fun 0 ≠ 0 := by
    rw [example2Fun_eq_example1Fun_mul, mul_zero]
    exact (example1Fun_neg_iff.mpr zero_lt_one).ne
  have hdf0 : deriv example2Fun 0 ≠ 0 := by rw [deriv_example2Fun]; positivity
  exact funext (asisIter_eq_scalarAsisIter differentiable_example2Fun
    continuous_deriv_example2Fun hf0 hdf0)

/-- Exact coincidence of Banach `banachNewtonIter` and `scalarNewtonIter` on `example2Fun`
at `0`. -/
theorem banachNewtonIter_example2Fun_zero_eq_scalarNewtonIter :
    banachNewtonIter example2Fun 0 = scalarNewtonIter example2Fun 0 := by
  ext n; rw [banachNewtonIter_eq_iterate_scalarNewtonStep, scalarNewtonIter_apply]

/-- Exact rescaling identity `asisIter example2Fun 0 n = (1 / 2) * asisIter example1Fun 0 n`. -/
theorem asisIter_example2Fun_zero (n : ℕ) :
    asisIter example2Fun 0 n = (1 / 2) * asisIter example1Fun 0 n := by
  rw [congrFun asisIter_example2Fun_zero_eq_scalarAsisIter n,
    congrFun asisIter_example1Fun_zero_eq_scalarAsisIter n,
    scalarAsisIter_example2Fun_zero]

/-- Exact rescaling identity
`banachNewtonIter example2Fun 0 n = (1 / 2) * banachNewtonIter example1Fun 0 n`. -/
theorem banachNewtonIter_example2Fun_zero (n : ℕ) :
    banachNewtonIter example2Fun 0 n = (1 / 2) * banachNewtonIter example1Fun 0 n := by
  rw [congrFun banachNewtonIter_example2Fun_zero_eq_scalarNewtonIter n,
    congrFun banachNewtonIter_example1Fun_zero_eq_scalarNewtonIter n,
    scalarNewtonIter_example2Fun_zero]

/-- Global convergence `asisIter example2Fun 0 → 1 / 2` in Banach-operator form. -/
theorem tendsto_asisIter_example2Fun_zero :
    Tendsto (asisIter example2Fun 0) atTop (𝓝 (1 / 2)) := by
  rw [asisIter_example2Fun_zero_eq_scalarAsisIter]
  exact tendsto_scalarAsisIter_example2Fun_zero

/-- Global convergence `banachNewtonIter example2Fun 0 → 1 / 2` in Banach-operator form. -/
theorem tendsto_banachNewtonIter_example2Fun_zero :
    Tendsto (banachNewtonIter example2Fun 0) atTop (𝓝 (1 / 2)) := by
  rw [banachNewtonIter_example2Fun_zero_eq_scalarNewtonIter]
  exact tendsto_scalarNewtonIter_example2Fun_zero

/-- For every `n ≥ 1`, Banach ASIS has strictly smaller norm error than Banach Newton on
`example2Fun` initialized at `0`. -/
theorem norm_asisIter_example2Fun_sub_lt_banachNewtonIter {n : ℕ} (hn : 1 ≤ n) :
    ‖asisIter example2Fun 0 n - 1 / 2‖ < ‖banachNewtonIter example2Fun 0 n - 1 / 2‖ := by
  rw [congrFun asisIter_example2Fun_zero_eq_scalarAsisIter n,
    congrFun banachNewtonIter_example2Fun_zero_eq_scalarNewtonIter n,
    Real.norm_eq_abs, Real.norm_eq_abs]
  exact abs_scalarAsisIter_example2Fun_lt_newton hn

end ScalarBanachBridges

/-! ### 2. Strang's Planar Zigzag Optimization vs One-Step Adimensional Convergence -/

section StrangZigzag

/-- Strang's anisotropic quadratic objective $H(x, y) = \frac{x^2 + b y^2}{2}$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def zigzagObj (b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((p 0) ^ 2 + b * (p 1) ^ 2) / 2

theorem zigzagObj_def (b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    zigzagObj b p = ((p 0) ^ 2 + b * (p 1) ^ 2) / 2 := rfl

@[grind =]
theorem zigzagObj_apply (b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    zigzagObj b p = ((p 0) ^ 2 + b * (p 1) ^ 2) / 2 := rfl

@[simp, grind =]
theorem zigzagObj_zero (b : ℝ) : zigzagObj b 0 = 0 := by
  rw [zigzagObj_apply]; simp

/-- Gradient operator $F(x, y) = (x, b y)$ associated with `zigzagObj b` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def zigzagSys (b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p 0, b * p 1]

theorem zigzagSys_def (b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    zigzagSys b p = !₂[p 0, b * p 1] := rfl

@[grind =]
theorem zigzagSys_apply (b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    zigzagSys b p = !₂[p 0, b * p 1] := rfl

@[simp, grind =]
theorem zigzagSys_zero (b : ℝ) : zigzagSys b 0 = 0 := by
  rw [zigzagSys_apply]; exact vec2_ext (by simp) (by simp)

private noncomputable def zigzagCLM (b : ℝ) : E2 →L[ℝ] E2 :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single 0 (1 : ℝ)) +
    (b • EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 1 (1 : ℝ))

private lemma zigzagCLM_apply (b : ℝ) (p : E2) : zigzagCLM b p = zigzagSys b p := by
  rw [zigzagSys_apply, vec2_eq_smul_single]
  simp [zigzagCLM]

private lemma fderiv_zigzagSys (b : ℝ) (p : E2) : fderiv ℝ (zigzagSys b) p = zigzagCLM b := by
  rw [← funext (zigzagCLM_apply b)]
  exact (zigzagCLM b).fderiv

private lemma isInvertibleCLM_and_clmInv_zigzagCLM {b : ℝ} (hb : b ≠ 0) :
    IsInvertibleCLM (zigzagCLM b) ∧ clmInv (zigzagCLM b) = zigzagCLM b⁻¹ := by
  refine clmInv_eq_of_comp_eq_id ?_ ?_
  · ext p : 1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, zigzagCLM_apply]
    refine vec2_ext ?_ ?_
    · simp [zigzagSys_apply]
    · simp [zigzagSys_apply, mul_inv_cancel_left₀ hb]
  · ext p : 1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, zigzagCLM_apply]
    refine vec2_ext ?_ ?_
    · simp [zigzagSys_apply]
    · simp [zigzagSys_apply, inv_mul_cancel_left₀ hb]

/-- `zigzagSys b p` is the exact Riesz gradient of `zigzagObj b` at `p`. -/
theorem hasGradientAt_zigzagObj (b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (zigzagObj b) (zigzagSys b p) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let π₀ : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let π₁ : E2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  refine hasFDerivAt_congr
    ((((π₀.hasFDerivAt (x := p)).pow 2).add
      (((π₁.hasFDerivAt (x := p)).pow 2).const_mul b)).const_mul (2 : ℝ)⁻¹)
    (fun q ↦ by simp [zigzagObj_apply, π₀, π₁]; ring)
    (fun v ↦ by
      simp [InnerProductSpace.toDual_apply_apply, inner_vec2, zigzagSys_apply, π₀, π₁]
      ring)

/-- Pointwise Fréchet derivative identity `fderiv ℝ (zigzagObj b) p v = inner ℝ (zigzagSys b p) v`.
-/
theorem fderiv_zigzagObj_apply (b : ℝ) (p v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (zigzagObj b) p v = inner ℝ (zigzagSys b p) v := by
  rw [(hasGradientAt_zigzagObj b p).hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]

/-- Gradient identity `gradient (zigzagObj b) p = zigzagSys b p`. -/
theorem gradient_zigzagObj (b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    gradient (zigzagObj b) p = zigzagSys b p :=
  (hasGradientAt_zigzagObj b p).gradient

/-- When `b ≠ 0`, `0` is the unique root of `zigzagSys b`. -/
theorem zigzagSys_eq_zero_iff {b : ℝ} (hb : b ≠ 0) {p : EuclideanSpace ℝ (Fin 2)} :
    zigzagSys b p = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun hp ↦ by rw [hp, zigzagSys_zero]⟩
  have h0 : p 0 = 0 := by simpa [zigzagSys_apply] using congrArg (fun q : E2 ↦ q 0) h
  have h1 : b * p 1 = 0 := by simpa [zigzagSys_apply] using congrArg (fun q : E2 ↦ q 1) h
  exact vec2_ext h0 ((mul_eq_zero.mp h1).resolve_left hb)

/-- Nonnegativity of `zigzagObj b` for `0 ≤ b`. -/
theorem zigzagObj_nonneg {b : ℝ} (hb : 0 ≤ b) (p : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ zigzagObj b p := by
  rw [zigzagObj_apply]; positivity

/-- When `0 < b`, `0` is the unique global minimizer (and unique zero) of `zigzagObj b`. -/
theorem zigzagObj_eq_zero_iff {b : ℝ} (hb : 0 < b) {p : EuclideanSpace ℝ (Fin 2)} :
    zigzagObj b p = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun hp ↦ by rw [hp, zigzagObj_zero]⟩
  rw [zigzagObj_apply] at h
  have h0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), mul_nonneg hb.le (sq_nonneg (p 1))]
  have hbp1 : b * (p 1) ^ 2 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  have h1 : p 1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hbp1).resolve_left hb.ne')
  exact vec2_ext h0 h1

/-- Exact Cauchy steepest-descent step on `zigzagObj b`:
$p \mapsto p - \frac{p_0^2 + b^2 p_1^2}{p_0^2 + b^3 p_1^2} F_b(p)$. -/
noncomputable def zigzagSteepestStep (b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  p - (((p 0) ^ 2 + b ^ 2 * (p 1) ^ 2) / ((p 0) ^ 2 + b ^ 3 * (p 1) ^ 2)) • zigzagSys b p

theorem zigzagSteepestStep_def (b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    zigzagSteepestStep b p =
      p - (((p 0) ^ 2 + b ^ 2 * (p 1) ^ 2) / ((p 0) ^ 2 + b ^ 3 * (p 1) ^ 2)) •
        zigzagSys b p := rfl

@[grind =]
theorem zigzagSteepestStep_apply (b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    zigzagSteepestStep b p =
      p - (((p 0) ^ 2 + b ^ 2 * (p 1) ^ 2) / ((p 0) ^ 2 + b ^ 3 * (p 1) ^ 2)) •
        zigzagSys b p := rfl

@[simp, grind =]
theorem zigzagSteepestStep_zero (b : ℝ) : zigzagSteepestStep b 0 = 0 := by
  rw [zigzagSteepestStep_apply, zigzagSys_zero, smul_zero, sub_self]

/-- Iterates `(zigzagSteepestStep b)^[n] p₀` of exact Cauchy steepest descent on `zigzagObj b`. -/
noncomputable def zigzagSteepestIter (b : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  (zigzagSteepestStep b)^[n] p₀

theorem zigzagSteepestIter_def (b : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) :
    zigzagSteepestIter b p₀ = fun n ↦ (zigzagSteepestStep b)^[n] p₀ := rfl

@[grind =]
theorem zigzagSteepestIter_apply (b : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    zigzagSteepestIter b p₀ n = (zigzagSteepestStep b)^[n] p₀ := rfl

@[simp, grind =]
theorem zigzagSteepestIter_zero (b : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) :
    zigzagSteepestIter b p₀ 0 = p₀ := rfl

@[simp, grind =]
theorem zigzagSteepestIter_succ (b : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    zigzagSteepestIter b p₀ (n + 1) = zigzagSteepestStep b (zigzagSteepestIter b p₀ n) :=
  Function.iterate_succ_apply' (zigzagSteepestStep b) n p₀

/-- **Optimality of the Cauchy steepest-descent step size**: for `0 < b`, any `p ≠ 0`, and any line
search parameter `α : ℝ`, `zigzagSteepestStep b p` minimizes `zigzagObj b` along the steepest
descent ray `α ↦ p - α • zigzagSys b p`. -/
theorem zigzagObj_zigzagSteepestStep_le {b : ℝ} (hb : 0 < b) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ≠ 0) (α : ℝ) :
    zigzagObj b (zigzagSteepestStep b p) ≤ zigzagObj b (p - α • zigzagSys b p) := by
  let N := (p 0) ^ 2 + b ^ 2 * (p 1) ^ 2
  let D := (p 0) ^ 2 + b ^ 3 * (p 1) ^ 2
  have hD_pos : 0 < D := by
    by_cases hp0 : p 0 = 0
    · have hp1 : p 1 ≠ 0 := fun h1 ↦ hp (vec2_ext hp0 h1)
      have hp1_sq : 0 < (p 1) ^ 2 := sq_pos_of_ne_zero hp1
      dsimp [D]; rw [hp0]; positivity
    · have hp0_sq : 0 < (p 0) ^ 2 := sq_pos_of_ne_zero hp0
      dsimp [D]; positivity
  have hdiff : zigzagObj b (p - α • zigzagSys b p) - zigzagObj b (zigzagSteepestStep b p) =
      (D / 2) * (α - N / D) ^ 2 := by
    rw [zigzagSteepestStep_apply, zigzagObj_apply, zigzagObj_apply]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, zigzagSys_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp [N, D] at hD_pos ⊢
    field_simp [hD_pos.ne']
    ring
  linarith [show 0 ≤ (D / 2) * (α - N / D) ^ 2 by positivity]

/-- Closed-form trajectory of `zigzagSteepestIter b` initialized along Strang's canonical ray
`p₀ = !₂[b, 1]` for every `0 < b` and `n : ℕ`. -/
theorem zigzagSteepestIter_canonical_eq {b : ℝ} (hb : 0 < b) (n : ℕ) :
    zigzagSteepestIter b !₂[b, 1] n =
      !₂[(-1) ^ n * ((1 - b) / (1 + b)) ^ n * b, ((1 - b) / (1 + b)) ^ n] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [zigzagSteepestIter_succ, ih, zigzagSteepestStep_apply]
    set r := (1 - b) / (1 + b)
    set c := r ^ n
    set σ : ℝ := (-1) ^ n
    have hσ2 : σ ^ 2 = 1 := by dsimp [σ]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hb1 : 1 + b ≠ 0 := by linarith
    by_cases hc : c = 0
    · have hzero : (!₂[σ * c * b, c] : E2) = 0 := by rw [hc]; exact vec2_ext (by simp) (by simp)
      have hr1 : r ^ (n + 1) = 0 := by rw [pow_succ, show r ^ n = c from rfl, hc, zero_mul]
      rw [hzero, zigzagSys_zero, smul_zero, sub_zero, hr1]
      exact vec2_ext (by simp) (by simp)
    · have hstep :
          ((σ * c * b) ^ 2 + b ^ 2 * c ^ 2) / ((σ * c * b) ^ 2 + b ^ 3 * c ^ 2) =
            2 / (1 + b) := by
        have h1 : (σ * c * b) ^ 2 = c ^ 2 * b ^ 2 := by linear_combination c ^ 2 * b ^ 2 * hσ2
        rw [h1]
        have hcb : c ^ 2 * b ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 2 hb.ne')
        calc (c ^ 2 * b ^ 2 + b ^ 2 * c ^ 2) / (c ^ 2 * b ^ 2 + b ^ 3 * c ^ 2)
            = ((c ^ 2 * b ^ 2) * 2) / ((c ^ 2 * b ^ 2) * (1 + b)) := by ring_nf
          _ = 2 / (1 + b) := mul_div_mul_left 2 (1 + b) hcb
      refine vec2_ext ?_ ?_
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, zigzagSys_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hstep, pow_succ (-1 : ℝ), pow_succ r]
        change σ * c * b - (2 / (1 + b)) * (σ * c * b) = (σ * -1) * (c * r) * b
        dsimp [r]; field_simp [hb1]; ring
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, zigzagSys_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hstep, pow_succ r]
        change c - (2 / (1 + b)) * (b * c) = c * r
        dsimp [r]; field_simp [hb1]; ring

/-- **Exact Strang zigzag convergence rate**: along `p₀ = !₂[b, 1]` for `0 < b`, every Cauchy
steepest-descent step contracts `zigzagObj b` by the exact factor `((1 - b) / (1 + b)) ^ 2`. -/
theorem zigzagObj_zigzagSteepestIter_succ {b : ℝ} (hb : 0 < b) (n : ℕ) :
    zigzagObj b (zigzagSteepestIter b !₂[b, 1] (n + 1)) =
      ((1 - b) / (1 + b)) ^ 2 * zigzagObj b (zigzagSteepestIter b !₂[b, 1] n) := by
  have hσ_n : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hσ_n1 : ((-1 : ℝ) ^ (n + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [zigzagSteepestIter_canonical_eq hb (n + 1), zigzagSteepestIter_canonical_eq hb n,
    zigzagObj_apply, zigzagObj_apply, vec2_zero, vec2_one, vec2_zero, vec2_one]
  set r := (1 - b) / (1 + b)
  rw [pow_succ r n]
  linear_combination
    (r ^ (2 * n + 2) * b ^ 2 / 2) * hσ_n1 - (r ^ 2 * r ^ (2 * n) * b ^ 2 / 2) * hσ_n

/-- Whenever `0 < b` and `b ≠ 1`, Cauchy steepest descent initialized at `!₂[b, 1]` never reaches
`0` in finitely many steps (`zigzagSteepestIter b !₂[b, 1] n ≠ 0` for all `n : ℕ`). -/
theorem zigzagSteepestIter_canonical_ne_zero {b : ℝ} (hb : 0 < b) (hb1 : b ≠ 1) (n : ℕ) :
    zigzagSteepestIter b !₂[b, 1] n ≠ 0 := by
  intro h0
  have hcoord := congrArg (fun q : E2 ↦ q 1) h0
  rw [zigzagSteepestIter_canonical_eq hb n, vec2_one] at hcoord
  have hr_ne : (1 - b) / (1 + b) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hb1.symm) (by linarith)
  exact pow_ne_zero n hr_ne hcoord

/-- Explicit adimensional coordinate map `adimCoord (zigzagSys b) p₀ p` for `zigzagSys b`. -/
theorem adimCoord_zigzagSys (b : ℝ) (p₀ p : EuclideanSpace ℝ (Fin 2)) :
    adimCoord (zigzagSys b) p₀ p = -((‖zigzagSys b p₀‖)⁻¹ • !₂[p 0, b * p 1]) := by
  rw [adimCoord_apply, fderiv_zigzagSys, zigzagCLM_apply, zigzagSys_apply b p]

/-- **Universal adimensional form of `zigzagSys b`**: for EVERY `b ≠ 0` and `p₀ ≠ 0`,
`adimForm (zigzagSys b) p₀ y = -y` for all `y : EuclideanSpace ℝ (Fin 2)` (eliminating all
anisotropy `b`). -/
theorem adimForm_zigzagSys {b : ℝ} (hb : b ≠ 0) {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ≠ 0)
    (y : EuclideanSpace ℝ (Fin 2)) :
    adimForm (zigzagSys b) p₀ y = -y := by
  have hFp₀ : zigzagSys b p₀ ≠ 0 := mt (zigzagSys_eq_zero_iff hb).mp hp₀
  have hn : ‖zigzagSys b p₀‖ ≠ 0 := norm_ne_zero_iff.mpr hFp₀
  obtain ⟨hinv, _⟩ := isInvertibleCLM_and_clmInv_zigzagCLM hb
  have hinv_fderiv : IsInvertibleCLM (fderiv ℝ (zigzagSys b) p₀) := by
    rwa [fderiv_zigzagSys]
  rw [adimForm_apply, adimUncoord_apply, ← zigzagCLM_apply b (-_), map_neg, map_smul,
    show zigzagCLM b (clmInv (fderiv ℝ (zigzagSys b) p₀) y) = y by
      rw [← fderiv_zigzagSys b p₀]; exact apply_clmInv_apply hinv_fderiv y,
    smul_neg, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- **One-step exact steepest descent in adimensional coordinates**: for `b ≠ 0` and `p₀ ≠ 0`,
`-adimForm (zigzagSys b) p₀` is the gradient of the isotropic quadratic `y ↦ ‖y‖ ^ 2 / 2`, and both
unit steepest descent `y + G(y)` and Cauchy steepest descent `zigzagSteepestStep 1 y` reach the
exact root `0` in one step from every `y : EuclideanSpace ℝ (Fin 2)`. -/
theorem zigzag_adim_steepest_one_step {b : ℝ} (hb : b ≠ 0) {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hp₀ : p₀ ≠ 0) (y : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 / 2)
        (-adimForm (zigzagSys b) p₀ y) y ∧
      y + adimForm (zigzagSys b) p₀ y = 0 ∧
      zigzagSteepestStep 1 y = 0 := by
  have hobj : (fun z : E2 ↦ ‖z‖ ^ 2 / 2) = zigzagObj 1 := by
    ext z; rw [zigzagObj_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_mul]
  have hgrad : HasGradientAt (fun z : E2 ↦ ‖z‖ ^ 2 / 2) (-adimForm (zigzagSys b) p₀ y) y := by
    rw [hobj, adimForm_zigzagSys hb hp₀, neg_neg]
    simpa [zigzagSys_apply, vec2_eta] using hasGradientAt_zigzagObj 1 y
  have hunit : y + adimForm (zigzagSys b) p₀ y = 0 := by
    rw [adimForm_zigzagSys hb hp₀, add_neg_cancel]
  have hcauchy : zigzagSteepestStep 1 y = 0 := by
    by_cases hy : y = 0
    · rw [hy, zigzagSteepestStep_zero]
    · have hpos : 0 < (y 0) ^ 2 + (y 1) ^ 2 := sq_add_sq_pos_of_ne_zero hy
      rw [zigzagSteepestStep_apply]
      have hdiv : ((y 0) ^ 2 + 1 ^ 2 * (y 1) ^ 2) / ((y 0) ^ 2 + 1 ^ 3 * (y 1) ^ 2) = 1 := by
        simpa using div_self hpos.ne'
      rw [hdiv, one_smul]
      exact vec2_ext (by simp [zigzagSys_apply]) (by simp [zigzagSys_apply])
  exact ⟨hgrad, hunit, hcauchy⟩

/-- **One-step exact convergence of Banach ASIS on `zigzagSys b`**: for every `b ≠ 0`, `p₀ ≠ 0`,
and `n ≥ 1`, `asisIter (zigzagSys b) p₀ n = 0`. -/
theorem asisIter_zigzagSys_eq_zero {b : ℝ} (hb : b ≠ 0) {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hp₀ : p₀ ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    asisIter (zigzagSys b) p₀ n = 0 := by
  have hFp₀ : zigzagCLM b p₀ + 0 ≠ 0 := by
    rw [add_zero, zigzagCLM_apply]
    exact mt (zigzagSys_eq_zero_iff hb).mp hp₀
  obtain ⟨hinv, _⟩ := isInvertibleCLM_and_clmInv_zigzagCLM hb
  have haff := (asisIter_affine_eq_root (A := zigzagCLM b) 0 hinv hFp₀).2.2 n hn
  have hfun : (fun x : E2 ↦ zigzagCLM b x + 0) = zigzagSys b := by
    ext x; rw [add_zero, zigzagCLM_apply]
  rw [hfun, map_zero, neg_zero] at haff
  exact haff

/-- One-step exact convergence `asisIter (zigzagSys b) p₀ 1 = 0` for `b ≠ 0` and `p₀ ≠ 0`. -/
theorem asisIter_zigzagSys_one {b : ℝ} (hb : b ≠ 0) {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hp₀ : p₀ ≠ 0) :
    asisIter (zigzagSys b) p₀ 1 = 0 :=
  asisIter_zigzagSys_eq_zero hb hp₀ le_rfl

end StrangZigzag

/-! ### 3. Section 6, Example 3: Planar Nonlinear System and Loss of Gradient Symmetry -/

section PlanarSystemExample3

/-- Rosenbrock-type planar optimization objective
$\Phi(x, y) = (y - x^2 + 2)^2 + (1 - x)^2$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def example3Obj (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p 1 - (p 0) ^ 2 + 2) ^ 2 + (1 - p 0) ^ 2

theorem example3Obj_def (p : EuclideanSpace ℝ (Fin 2)) :
    example3Obj p = (p 1 - (p 0) ^ 2 + 2) ^ 2 + (1 - p 0) ^ 2 := rfl

@[grind =]
theorem example3Obj_apply (p : EuclideanSpace ℝ (Fin 2)) :
    example3Obj p = (p 1 - (p 0) ^ 2 + 2) ^ 2 + (1 - p 0) ^ 2 := rfl

@[simp, grind =]
theorem example3Obj_zero : example3Obj 0 = 5 := by
  rw [example3Obj_apply]; norm_num

/-- Planar nonlinear gradient system
$F(x, y) = (-4x(y - x^2 + 2) - 2(1 - x),\; 2(y - x^2 + 2))$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def example3Sys (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-4 * p 0 * (p 1 - (p 0) ^ 2 + 2) - 2 * (1 - p 0), 2 * (p 1 - (p 0) ^ 2 + 2)]

theorem example3Sys_def (p : EuclideanSpace ℝ (Fin 2)) :
    example3Sys p =
      !₂[-4 * p 0 * (p 1 - (p 0) ^ 2 + 2) - 2 * (1 - p 0), 2 * (p 1 - (p 0) ^ 2 + 2)] := rfl

@[grind =]
theorem example3Sys_apply (p : EuclideanSpace ℝ (Fin 2)) :
    example3Sys p =
      !₂[-4 * p 0 * (p 1 - (p 0) ^ 2 + 2) - 2 * (1 - p 0), 2 * (p 1 - (p 0) ^ 2 + 2)] := rfl

@[simp, grind =]
theorem example3Sys_zero : example3Sys 0 = !₂[-2, 4] := by
  rw [example3Sys_apply]; exact vec2_ext (by norm_num) (by norm_num)

/-- `example3Sys p` is the exact gradient of `example3Obj` at every `p : EuclideanSpace ℝ (Fin 2)`.
-/
theorem hasGradientAt_example3Obj (p : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt example3Obj (example3Sys p) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let π₀ : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let π₁ : E2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hg := ((π₁.hasFDerivAt (x := p)).sub ((π₀.hasFDerivAt (x := p)).pow 2)).add_const (2 : ℝ)
  have hh := (π₀.hasFDerivAt (x := p)).const_sub (1 : ℝ)
  refine hasFDerivAt_congr ((hg.pow 2).add (hh.pow 2))
    (fun q ↦ by simp [example3Obj_apply, π₀, π₁])
    (fun v ↦ by
      simp [InnerProductSpace.toDual_apply_apply, inner_vec2, example3Sys_apply, π₀, π₁]
      ring)

/-- Pointwise Fréchet derivative identity `fderiv ℝ example3Obj p v = inner ℝ (example3Sys p) v`. -/
theorem fderiv_example3Obj_apply (p v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ example3Obj p v = inner ℝ (example3Sys p) v := by
  rw [(hasGradientAt_example3Obj p).hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]

/-- Gradient identity `gradient example3Obj p = example3Sys p`. -/
theorem gradient_example3Obj (p : EuclideanSpace ℝ (Fin 2)) :
    gradient example3Obj p = example3Sys p :=
  (hasGradientAt_example3Obj p).gradient

/-- **Discrepancy witness for the printed quartic objective**: the displayed quartic
`p ↦ (p 1 - (p 0) ^ 2 + 2) ^ 2 + (1 - (p 0) ^ 2) ^ 2` has gradient `!₂[0, 4]` at `p = 0`, which
differs from `example3Sys 0 = !₂[-2, 4]`. -/
theorem example3_quartic_obj_grad_zero_ne :
    let quarticObj : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun p ↦ (p 1 - (p 0) ^ 2 + 2) ^ 2 + (1 - (p 0) ^ 2) ^ 2
    HasGradientAt quarticObj !₂[0, 4] 0 ∧
      gradient quarticObj 0 = !₂[0, 4] ∧
      (!₂[(0 : ℝ), 4] : EuclideanSpace ℝ (Fin 2)) ≠ example3Sys 0 := by
  intro quarticObj
  let π₀ : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let π₁ : E2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hg := ((π₁.hasFDerivAt (x := (0 : E2))).sub
    ((π₀.hasFDerivAt (x := (0 : E2))).pow 2)).add_const (2 : ℝ)
  have hh := ((π₀.hasFDerivAt (x := (0 : E2))).pow 2).const_sub (1 : ℝ)
  have hgrad : HasGradientAt quarticObj !₂[0, 4] 0 := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hasFDerivAt_congr ((hg.pow 2).add (hh.pow 2))
      (fun q ↦ by simp [quarticObj, π₀, π₁])
      (fun v ↦ by
        simp [InnerProductSpace.toDual_apply_apply, inner_vec2, π₀, π₁]
        norm_num)
  refine ⟨hgrad, hgrad.gradient, fun heq ↦ ?_⟩
  have h0 := congrArg (fun q : E2 ↦ q 0) heq
  rw [example3Sys_zero, vec2_zero, vec2_zero] at h0
  norm_num at h0

/-- Nonnegativity of `example3Obj`. -/
theorem example3Obj_nonneg (p : EuclideanSpace ℝ (Fin 2)) : 0 ≤ example3Obj p := by
  rw [example3Obj_apply]; positivity

/-- `!₂[1, -1]` is the unique global zero (and unique global minimizer) of `example3Obj`. -/
theorem example3Obj_eq_zero_iff {p : EuclideanSpace ℝ (Fin 2)} :
    example3Obj p = 0 ↔ p = !₂[1, -1] := by
  refine ⟨fun h ↦ ?_, fun hp ↦ by rw [hp, example3Obj_apply]; norm_num⟩
  rw [example3Obj_apply] at h
  have h1 : 1 - p 0 = 0 := by nlinarith [sq_nonneg (p 1 - (p 0) ^ 2 + 2), sq_nonneg (1 - p 0)]
  have h2 : p 1 - (p 0) ^ 2 + 2 = 0 := by
    nlinarith [sq_nonneg (p 1 - (p 0) ^ 2 + 2), sq_nonneg (1 - p 0)]
  have hp0 : p 0 = 1 := by linarith
  have hp1 : p 1 = -1 := by nlinarith
  exact vec2_ext hp0 hp1

/-- `!₂[1, -1]` is the unique root of the planar system `example3Sys`. -/
theorem example3Sys_eq_zero_iff {p : EuclideanSpace ℝ (Fin 2)} :
    example3Sys p = 0 ↔ p = !₂[1, -1] := by
  refine ⟨fun h ↦ ?_, fun hp ↦ by
    rw [hp, example3Sys_apply]; exact vec2_ext (by norm_num) (by norm_num)⟩
  have h1 : 2 * (p 1 - (p 0) ^ 2 + 2) = 0 := by
    simpa [example3Sys_apply] using congrArg (fun q : E2 ↦ q 1) h
  have h0 : -4 * p 0 * (p 1 - (p 0) ^ 2 + 2) - 2 * (1 - p 0) = 0 := by
    simpa [example3Sys_apply] using congrArg (fun q : E2 ↦ q 0) h
  have hg : p 1 - (p 0) ^ 2 + 2 = 0 := by linarith
  rw [hg] at h0
  have hp0 : p 0 = 1 := by linarith
  have hp1 : p 1 = -1 := by nlinarith
  exact vec2_ext hp0 hp1

/-- Euclidean norm of the initial residual `‖example3Sys 0‖ = 2 * Real.sqrt 5`. -/
theorem norm_example3Sys_zero : ‖example3Sys 0‖ = 2 * Real.sqrt 5 := by
  rw [example3Sys_zero, norm_vec2]
  have h20 : ((-2 : ℝ) ^ 2 + 4 ^ 2) = (2 * Real.sqrt 5) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [h20, Real.sqrt_sq (by positivity)]

/-- Nonvanishing of `example3Sys 0`. -/
theorem example3Sys_zero_ne_zero : example3Sys 0 ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_example3Sys_zero]; positivity)

private noncomputable def example3JacCLM (p : E2) : E2 →L[ℝ] E2 :=
  let π₀ : StrongDual ℝ E2 := EuclideanSpace.proj (0 : Fin 2)
  let π₁ : StrongDual ℝ E2 := EuclideanSpace.proj (1 : Fin 2)
  (((12 * (p 0) ^ 2 - 4 * p 1 - 6) • π₀ - (4 * p 0) • π₁).smulRight
      (EuclideanSpace.single 0 (1 : ℝ))) +
    ((-(4 * p 0) • π₀ + (2 : ℝ) • π₁).smulRight (EuclideanSpace.single 1 (1 : ℝ)))

private lemma example3JacCLM_apply (p u : E2) :
    example3JacCLM p u =
      !₂[(12 * (p 0) ^ 2 - 4 * p 1 - 6) * u 0 - 4 * p 0 * u 1, -4 * p 0 * u 0 + 2 * u 1] := by
  rw [vec2_eq_smul_single]
  simp [example3JacCLM, sub_eq_add_neg, neg_mul]

private lemma hasFDerivAt_example3Sys (p : E2) :
    HasFDerivAt example3Sys (example3JacCLM p) p := by
  let π₀ : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let π₁ : E2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let e₀ : E2 := EuclideanSpace.single 0 1
  let e₁ : E2 := EuclideanSpace.single 1 1
  have hg := ((π₁.hasFDerivAt (x := p)).sub
    ((π₀.hasFDerivAt (x := p)).pow 2)).add_const (2 : ℝ)
  have hf0 := (((π₀.hasFDerivAt (x := p)).const_mul (-4 : ℝ)).mul hg).sub
    (((π₀.hasFDerivAt (x := p)).const_sub (1 : ℝ)).const_mul (2 : ℝ))
  have hf1 := hg.const_mul (2 : ℝ)
  refine hasFDerivAt_congr ((hf0.smul_const e₀).add (hf1.smul_const e₁))
    (fun q ↦ by rw [example3Sys_apply, vec2_eq_smul_single]; simp [e₀, e₁, π₀, π₁])
    (fun u ↦ by
      rw [example3JacCLM_apply, vec2_eq_smul_single]
      refine vec2_ext ?_ ?_ <;>
        · simp [e₀, e₁, π₀, π₁]; ring)

/-- Global differentiability of `example3Sys`. -/
theorem differentiable_example3Sys : Differentiable ℝ example3Sys :=
  fun p ↦ (hasFDerivAt_example3Sys p).differentiableAt

/-- Explicit Jacobian action `fderiv ℝ example3Sys p u` at every `p, u : EuclideanSpace ℝ (Fin 2)`.
-/
theorem fderiv_example3Sys_apply (p u : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ example3Sys p u =
      !₂[(12 * (p 0) ^ 2 - 4 * p 1 - 6) * u 0 - 4 * p 0 * u 1, -4 * p 0 * u 0 + 2 * u 1] := by
  rw [(hasFDerivAt_example3Sys p).fderiv, example3JacCLM_apply]

/-- Diagonal Jacobian at the origin: `fderiv ℝ example3Sys 0 u = !₂[-6 * u 0, 2 * u 1]`. -/
theorem fderiv_example3Sys_zero_apply (u : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ example3Sys 0 u = !₂[-6 * u 0, 2 * u 1] := by
  rw [fderiv_example3Sys_apply]; exact vec2_ext (by simp) (by simp)

private noncomputable def example3InvCLM (p : E2) : E2 →L[ℝ] E2 :=
  let π₀ : StrongDual ℝ E2 := EuclideanSpace.proj (0 : Fin 2)
  let π₁ : StrongDual ℝ E2 := EuclideanSpace.proj (1 : Fin 2)
  let c := (2 * (1 - 2 * (p 1 - (p 0) ^ 2 + 2)))⁻¹
  (c • π₀ + (2 * p 0 * c) • π₁).smulRight (EuclideanSpace.single 0 (1 : ℝ)) +
    ((2 * p 0 * c) • π₀ + ((6 * (p 0) ^ 2 - 2 * p 1 - 3) * c) • π₁).smulRight
      (EuclideanSpace.single 1 (1 : ℝ))

private lemma example3InvCLM_apply (p w : E2) :
    example3InvCLM p w = !₂[(w 0 + 2 * p 0 * w 1) / (2 * (1 - 2 * (p 1 - (p 0) ^ 2 + 2))),
      (2 * p 0 * w 0 + (6 * (p 0) ^ 2 - 2 * p 1 - 3) * w 1) /
        (2 * (1 - 2 * (p 1 - (p 0) ^ 2 + 2)))] := by
  rw [vec2_eq_smul_single]; refine vec2_ext ?_ ?_ <;> (simp [example3InvCLM, div_eq_mul_inv]; ring)

private lemma isInvertibleCLM_and_clmInv_fderiv_example3Sys {p : E2}
    (hδ : 1 - 2 * (p 1 - (p 0) ^ 2 + 2) ≠ 0) :
    IsInvertibleCLM (fderiv ℝ example3Sys p) ∧
      clmInv (fderiv ℝ example3Sys p) = example3InvCLM p := by
  have h2δ : 2 * (1 - 2 * (p 1 - (p 0) ^ 2 + 2)) ≠ 0 := mul_ne_zero two_ne_zero hδ
  refine clmInv_eq_of_comp_eq_id ?_ ?_ <;>
    · ext w : 1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        fderiv_example3Sys_apply, example3InvCLM_apply]
      refine vec2_ext ?_ ?_ <;>
        (simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [h2δ]; ring)

/-- Invertibility of the diagonal Jacobian `fderiv ℝ example3Sys 0`. -/
theorem isInvertibleCLM_fderiv_example3Sys_zero :
    IsInvertibleCLM (fderiv ℝ example3Sys 0) :=
  (isInvertibleCLM_and_clmInv_fderiv_example3Sys (by simp; norm_num)).1

/-- Explicit inverse Jacobian action `clmInv (fderiv ℝ example3Sys 0) v`. -/
theorem clmInv_fderiv_example3Sys_zero_apply (v : EuclideanSpace ℝ (Fin 2)) :
    clmInv (fderiv ℝ example3Sys 0) v = !₂[-(1 / 6) * v 0, (1 / 2) * v 1] := by
  rw [(isInvertibleCLM_and_clmInv_fderiv_example3Sys (by simp; norm_num)).2, example3InvCLM_apply]
  exact vec2_ext (by simp; ring) (by simp; ring)

/-- Diagonal adimensional coordinate transformation at `0`:
`adimCoord example3Sys 0 p = !₂[(3 / Real.sqrt 5) * p 0, -(1 / Real.sqrt 5) * p 1]`. -/
theorem adimCoord_example3Sys_zero (p : EuclideanSpace ℝ (Fin 2)) :
    adimCoord example3Sys 0 p = !₂[(3 / Real.sqrt 5) * p 0, -(1 / Real.sqrt 5) * p 1] := by
  have hs5 : Real.sqrt 5 ≠ 0 := by positivity
  rw [adimCoord_apply, norm_example3Sys_zero, fderiv_example3Sys_zero_apply]
  refine vec2_ext ?_ ?_
  · simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    field_simp [hs5]; ring
  · simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hs5]

/-- Inverse adimensional coordinate transformation at `0`:
`adimUncoord example3Sys 0 q = !₂[(Real.sqrt 5 / 3) * q 0, -Real.sqrt 5 * q 1]`. -/
theorem adimUncoord_example3Sys_zero (q : EuclideanSpace ℝ (Fin 2)) :
    adimUncoord example3Sys 0 q = !₂[(Real.sqrt 5 / 3) * q 0, -Real.sqrt 5 * q 1] := by
  rw [adimUncoord_apply, norm_example3Sys_zero, clmInv_fderiv_example3Sys_zero_apply]
  refine vec2_ext ?_ ?_ <;> (simp; ring)

/-- Adimensional initial point `adimInit example3Sys 0 = 0`. -/
@[simp]
theorem adimInit_example3Sys_zero : adimInit example3Sys 0 = 0 := by
  rw [adimInit_def, adimCoord_zero]

/-- Explicit coordinate formula for `adimForm example3Sys 0` at `q = (s, t)`. -/
theorem adimForm_example3Sys_zero_apply (q : EuclideanSpace ℝ (Fin 2)) :
    adimForm example3Sys 0 q =
      !₂[-(2 / 3) * q 0 * (-Real.sqrt 5 * q 1 - (5 / 9) * (q 0) ^ 2 + 2) +
          (-1 / Real.sqrt 5 + (1 / 3) * q 0),
        -q 1 - (Real.sqrt 5 / 9) * (q 0) ^ 2 + 2 / Real.sqrt 5] := by
  have hs5 : Real.sqrt 5 ≠ 0 := by positivity
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hq0_sq : (Real.sqrt 5 / 3 * q 0) ^ 2 = (5 / 9) * (q 0) ^ 2 := by
    rw [mul_pow, div_pow, hsq5]; ring
  rw [adimForm_apply, norm_example3Sys_zero, adimUncoord_example3Sys_zero, example3Sys_apply]
  refine vec2_ext ?_ ?_
  · simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hq0_sq]; field_simp [hs5]; ring
  · simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hq0_sq, show (5 : ℝ) / 9 = (Real.sqrt 5) ^ 2 / 9 by rw [hsq5]]
    field_simp [hs5]

/-- Unit norm normalization `‖adimForm example3Sys 0 0‖ = 1` at the origin. -/
theorem norm_adimForm_example3Sys_zero_zero : ‖adimForm example3Sys 0 0‖ = 1 := by
  have h := norm_adimForm_adimInit example3Sys_zero_ne_zero isInvertibleCLM_fderiv_example3Sys_zero
  rwa [adimInit_example3Sys_zero] at h

/-- Negative-identity derivative normalization `fderiv ℝ (adimForm example3Sys 0) 0 = -id`. -/
theorem fderiv_adimForm_example3Sys_zero_zero :
    fderiv ℝ (adimForm example3Sys 0) 0 =
      -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  have h :=
    fderiv_adimForm_adimInit example3Sys_zero_ne_zero isInvertibleCLM_fderiv_example3Sys_zero
  rwa [adimInit_example3Sys_zero] at h

/-- **Discrepancy witness for the printed adimensional constant term**: the printed vector
`!₂[1, -(2 / Real.sqrt 5)]` at `(s, t) = (0, 0)` has Euclidean norm `3 / Real.sqrt 5 ≠ 1`. -/
theorem example3_printed_adim_norm_ne_one :
    ‖(!₂[(1 : ℝ), -(2 / Real.sqrt 5)] : EuclideanSpace ℝ (Fin 2))‖ = 3 / Real.sqrt 5 ∧
      ‖(!₂[(1 : ℝ), -(2 / Real.sqrt 5)] : EuclideanSpace ℝ (Fin 2))‖ ≠ 1 := by
  have hs5_pos : 0 < Real.sqrt 5 := by positivity
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnorm : ‖(!₂[(1 : ℝ), -(2 / Real.sqrt 5)] : E2)‖ = 3 / Real.sqrt 5 := by
    rw [norm_vec2]
    have h95 : (1 : ℝ) ^ 2 + (-(2 / Real.sqrt 5)) ^ 2 = (3 / Real.sqrt 5) ^ 2 := by
      field_simp [hs5_pos.ne']; linarith
    rw [h95, Real.sqrt_sq (by positivity)]
  refine ⟨hnorm, ?_⟩
  rw [hnorm]
  intro heq
  have hs5_eq : Real.sqrt 5 = 3 := by field_simp [hs5_pos.ne'] at heq; linarith
  nlinarith

/-- **Global symmetry of the original Jacobian `fderiv ℝ example3Sys p`**: as the Hessian of
`example3Obj`, `fderiv ℝ example3Sys p` is self-adjoint at every `p : EuclideanSpace ℝ (Fin 2)`. -/
theorem fderiv_example3Sys_symm (p u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (fderiv ℝ example3Sys p u) v = inner ℝ u (fderiv ℝ example3Sys p v) := by
  rw [fderiv_example3Sys_apply, fderiv_example3Sys_apply, inner_vec2, inner_vec2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **Loss of Jacobian symmetry under adimensionalization**: although `fderiv ℝ example3Sys p` is
symmetric everywhere, `fderiv ℝ (adimForm example3Sys 0) q` fails to be symmetric at
`q = !₂[3 / Real.sqrt 5, 0]`. -/
theorem exists_fderiv_adimForm_example3Sys_not_symm :
    ∃ q u v : EuclideanSpace ℝ (Fin 2),
      inner ℝ (fderiv ℝ (adimForm example3Sys 0) q u) v ≠
        inner ℝ u (fderiv ℝ (adimForm example3Sys 0) q v) := by
  let q : E2 := !₂[3 / Real.sqrt 5, 0]
  let u : E2 := !₂[1, 0]
  let v : E2 := !₂[0, 1]
  refine ⟨q, u, v, ?_⟩
  have hs5 : Real.sqrt 5 ≠ 0 := by positivity
  have huncoord : adimUncoord example3Sys 0 q = !₂[1, 0] := by
    rw [adimUncoord_example3Sys_zero]
    refine vec2_ext ?_ (by simp [q])
    simp only [q, Matrix.cons_val_zero]
    field_simp [hs5]
  rw [fderiv_adimForm example3Sys_zero_ne_zero (differentiable_example3Sys _), huncoord]
  simp only [neg_apply, ContinuousLinearMap.comp_apply,
    clmInv_fderiv_example3Sys_zero_apply, fderiv_example3Sys_apply]
  rw [inner_vec2, inner_vec2]
  simp only [u, v, PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private lemma banachNewtonStep_example3Sys_step {p : E2}
    (hδ : 1 - 2 * (p 1 - (p 0) ^ 2 + 2) ≠ 0) :
    let q := banachNewtonStep example3Sys p
    1 - q 0 = (1 - p 0) * (-2 * (p 1 - (p 0) ^ 2 + 2)) / (1 - 2 * (p 1 - (p 0) ^ 2 + 2)) ∧
      q 1 - (q 0) ^ 2 + 2 = -(q 0 - p 0) ^ 2 := by
  intro q
  have h2δ : 2 * (1 - 2 * (p 1 - (p 0) ^ 2 + 2)) ≠ 0 := mul_ne_zero two_ne_zero hδ
  rw [show q = p - example3InvCLM p (example3Sys p) by
    rw [show q = banachNewtonStep example3Sys p from rfl, banachNewtonStep_apply,
      (isInvertibleCLM_and_clmInv_fderiv_example3Sys hδ).2]]
  simp only [PiLp.sub_apply, example3InvCLM_apply, example3Sys_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by field_simp [hδ, h2δ]; ring, by field_simp [h2δ]; ring⟩

/-- Explicit first Newton iterate `banachNewtonIter example3Sys 0 1 = !₂[-(1 / 3), -2]`. -/
theorem banachNewtonIter_example3Sys_zero_one :
    banachNewtonIter example3Sys 0 1 = !₂[-(1 / 3), -2] := by
  rw [banachNewtonIter_succ, banachNewtonIter_zero, banachNewtonStep_apply, example3Sys_zero,
    clmInv_fderiv_example3Sys_zero_apply]
  exact vec2_ext (by simp; norm_num) (by simp; norm_num)

private lemma banachNewtonIter_example3Sys_zero_invariants (k : ℕ) :
    let p := banachNewtonIter example3Sys 0
    p (k + 1) 1 - (p (k + 1) 0) ^ 2 + 2 = -(p (k + 1) 0 - p k 0) ^ 2 ∧
      0 ≤ 1 - p (k + 1) 0 := by
  intro p; induction k with
  | zero =>
    rw [show p 0 = 0 from banachNewtonIter_zero example3Sys 0,
      show p (0 + 1) = !₂[-(1 / 3), -2] from banachNewtonIter_example3Sys_zero_one]
    simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> norm_num
  | succ k ih =>
    have hv : p (k + 1) 1 - (p (k + 1) 0) ^ 2 + 2 ≤ 0 := by
      nlinarith [ih.1, sq_nonneg (p (k + 1) 0 - p k 0)]
    have hδ : 0 < 1 - 2 * (p (k + 1) 1 - (p (k + 1) 0) ^ 2 + 2) := by linarith
    have hstep := banachNewtonStep_example3Sys_step (p := p (k + 1)) hδ.ne'
    rw [← show p (k + 2) = banachNewtonStep example3Sys (p (k + 1)) from
      banachNewtonIter_succ example3Sys 0 (k + 1)] at hstep
    exact ⟨hstep.2, hstep.1 ▸ div_nonneg (mul_nonneg ih.2 (by linarith)) hδ.le⟩

/-- Every Jacobian `fderiv ℝ example3Sys (banachNewtonIter example3Sys 0 n)` along the Newton
trajectory from `0` is invertible. -/
theorem isInvertibleCLM_fderiv_banachNewtonIter_example3Sys_zero (n : ℕ) :
    IsInvertibleCLM (fderiv ℝ example3Sys (banachNewtonIter example3Sys 0 n)) := by
  cases n with
  | zero => simpa using isInvertibleCLM_fderiv_example3Sys_zero
  | succ k =>
    have h := (banachNewtonIter_example3Sys_zero_invariants k).1
    exact (isInvertibleCLM_and_clmInv_fderiv_example3Sys
      (by nlinarith [h, sq_nonneg (banachNewtonIter example3Sys 0 (k + 1) 0 -
        banachNewtonIter example3Sys 0 k 0)])).1

/-- Starting from the origin `0`, Banach Newton iterates on `example3Sys` converge to the unique
root `!₂[1, -1]`. -/
theorem tendsto_banachNewtonIter_example3Sys_zero :
    Tendsto (banachNewtonIter example3Sys 0) atTop (𝓝 !₂[1, -1]) := by
  set p : ℕ → E2 := banachNewtonIter example3Sys 0
  let e : ℕ → ℝ := fun n ↦ 1 - p n 0
  let v : ℕ → ℝ := fun n ↦ p n 1 - (p n 0) ^ 2 + 2
  have hv_eq : ∀ k, v (k + 1) = -(p (k + 1) 0 - p k 0) ^ 2 :=
    fun k ↦ (banachNewtonIter_example3Sys_zero_invariants k).1
  have he_nn : ∀ k, 0 ≤ e (k + 1) := fun k ↦ (banachNewtonIter_example3Sys_zero_invariants k).2
  have hv_le : ∀ k, v (k + 1) ≤ 0 := fun k ↦ by
    nlinarith [hv_eq k, sq_nonneg (p (k + 1) 0 - p k 0)]
  have he_rec : ∀ k, e (k + 2) = e (k + 1) * (-2 * v (k + 1)) / (1 - 2 * v (k + 1)) := fun k ↦ by
    have hstep := (banachNewtonStep_example3Sys_step (p := p (k + 1)) (by linarith [hv_le k])).1
    rwa [← banachNewtonIter_succ example3Sys 0 (k + 1)] at hstep
  have he_anti : ∀ k, e (k + 2) ≤ e (k + 1) := fun k ↦ by
    rw [he_rec k, div_le_iff₀ (by linarith [hv_le k])]; nlinarith [he_nn k]
  have he_quad : ∀ k, e (k + 2) ≤ 2 * (-v (k + 1)) * e (k + 1) := fun k ↦ by
    rw [he_rec k, show 2 * (-v (k + 1)) * e (k + 1) = e (k + 1) * (-2 * v (k + 1)) by ring]
    exact div_le_self (mul_nonneg (he_nn k) (by linarith [hv_le k])) (by linarith [hv_le k])
  have he_le_quarter : ∀ j, e (j + 2) ≤ 1 / 4 := fun j ↦ by
    induction j with
    | zero =>
      have hp1 : p 1 = !₂[-(1 / 3), -2] := banachNewtonIter_example3Sys_zero_one
      rw [he_rec 0]; dsimp [e, v]; rw [hp1, vec2_zero, vec2_one]; norm_num
    | succ j ih => exact (he_anti (j + 1)).trans ih
  have he_geom : ∀ j, e (j + 3) ≤ (1 / 8) ^ j * e 3 := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      have hv_bd : -v (j + 3) ≤ 1 / 16 := by
        rw [hv_eq (j + 2), neg_neg]
        nlinarith [show p (j + 3) 0 - p (j + 2) 0 = e (j + 2) - e (j + 3) by dsimp [e]; ring,
          he_anti (j + 1), he_le_quarter j, he_nn (j + 2)]
      calc e (j + 4) ≤ (1 / 8) * e (j + 3) := by
            nlinarith [he_quad (j + 2), hv_bd, he_nn (j + 2)]
        _ ≤ (1 / 8) * ((1 / 8) ^ j * e 3) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 8) ^ (j + 1) * e 3 := by rw [pow_succ]; ring
  have hpow : Tendsto (fun j : ℕ ↦ (1 / 8 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have he_lim : Tendsto e atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 3).mp <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hpow.mul_const (e 3)) (fun j ↦ he_nn (j + 2)) he_geom
  have hp0 : Tendsto (fun n ↦ p n 0) atTop (𝓝 1) := by
    simpa [e] using (tendsto_const_nhds (x := (1 : ℝ))).sub he_lim
  have hv_lim : Tendsto v atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).mp <| by
    simpa [hv_eq] using ((((tendsto_add_atTop_iff_nat 1).mpr hp0).sub hp0).pow 2).neg
  have hp1 : Tendsto (fun n ↦ p n 1) atTop (𝓝 (-1)) := by
    have h := ((hp0.pow 2).sub (tendsto_const_nhds (x := (2 : ℝ)))).add hv_lim
    norm_num at h
    rwa [show (fun n ↦ (p n 0) ^ 2 - 2 + v n) = fun n ↦ p n 1 by ext n; dsimp [v]; ring] at h
  have hlim : Tendsto (fun n ↦ (!₂[p n 0, p n 1] : E2)) atTop (𝓝 !₂[1, -1]) := by
    simp only [vec2_eq_smul_single]
    exact (hp0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
      (hp1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  simpa only [vec2_eta] using hlim

end PlanarSystemExample3

/-! ### 4. Joint Non-Degenerate Heterogeneous Banach-Space Witness (`ℓ_∞^2 → ℓ_2^2`) -/

section HeteroBanachWitness

/-- Genuinely nonlinear quadratic operator between two distinct 2D Banach spaces: from `Fin 2 → ℝ`
(`ℓ_∞` supremum norm) to `EuclideanSpace ℝ (Fin 2)` (`ℓ_2` Euclidean norm), defined by
$F(x_0, x_1) = (x_0 + \frac{1}{20} x_0^2 - \frac{1}{10},\; 2 x_1 + \frac{1}{20} x_1^2)$. -/
noncomputable def heteroBanachOp (x : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x 0 + (1 / 20) * (x 0) ^ 2 - 1 / 10, 2 * x 1 + (1 / 20) * (x 1) ^ 2]

theorem heteroBanachOp_def (x : Fin 2 → ℝ) :
    heteroBanachOp x =
      !₂[x 0 + (1 / 20) * (x 0) ^ 2 - 1 / 10, 2 * x 1 + (1 / 20) * (x 1) ^ 2] := rfl

@[grind =]
theorem heteroBanachOp_apply (x : Fin 2 → ℝ) :
    heteroBanachOp x =
      !₂[x 0 + (1 / 20) * (x 0) ^ 2 - 1 / 10, 2 * x 1 + (1 / 20) * (x 1) ^ 2] := rfl

@[simp, grind =]
theorem heteroBanachOp_zero : heteroBanachOp 0 = !₂[-1 / 10, 0] := by
  rw [heteroBanachOp_apply]; exact vec2_ext (by simp; norm_num) (by simp)

/-- Exact root `![Real.sqrt 102 - 10, 0]` of `heteroBanachOp` inside the Kantorovich uniqueness
ball around `0`. -/
noncomputable def heteroBanachRoot : Fin 2 → ℝ := ![Real.sqrt 102 - 10, 0]

theorem heteroBanachRoot_def : heteroBanachRoot = ![Real.sqrt 102 - 10, 0] := rfl

@[simp, grind =]
theorem heteroBanachRoot_apply_zero : heteroBanachRoot 0 = Real.sqrt 102 - 10 := rfl

@[simp, grind =]
theorem heteroBanachRoot_apply_one : heteroBanachRoot 1 = 0 := rfl

/-- The domain `Fin 2 → ℝ` (`ℓ_∞` norm) and codomain `EuclideanSpace ℝ (Fin 2)` (`ℓ_2` norm) carry
genuinely distinct Banach norms on `(1, 1)`. -/
theorem heteroBanach_norms_distinct :
    ‖(![(1 : ℝ), 1] : Fin 2 → ℝ)‖ = 1 ∧
      ‖(!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt 2 ∧
      ‖(![(1 : ℝ), 1] : Fin 2 → ℝ)‖ ≠ ‖(!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))‖ := by
  have hsup : ‖(![(1 : ℝ), 1] : Fin 2 → ℝ)‖ = 1 := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i; fin_cases i <;> norm_num
    · simpa using norm_le_pi_norm (![(1 : ℝ), 1] : Fin 2 → ℝ) 0
  have heuc : ‖(!₂[(1 : ℝ), 1] : E2)‖ = Real.sqrt 2 := by rw [norm_vec2]; norm_num
  refine ⟨hsup, heuc, ?_⟩
  rw [hsup, heuc]
  intro h12
  have hsq : (1 : ℝ) ^ 2 = Real.sqrt 2 ^ 2 := congrArg (· ^ 2) h12
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

private noncomputable def heteroLin0 : (Fin 2 → ℝ) →L[ℝ] E2 :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).smulRight
    (EuclideanSpace.single 0 (1 : ℝ))

private noncomputable def heteroLin1 : (Fin 2 → ℝ) →L[ℝ] E2 :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).smulRight
    (EuclideanSpace.single 1 (1 : ℝ))

private noncomputable def heteroBilin : (Fin 2 → ℝ) →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] E2) :=
  ((1 / 10 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).smulRight
    heteroLin0 +
  ((1 / 10 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).smulRight
    heteroLin1

private lemma heteroBilin_apply (u v : Fin 2 → ℝ) :
    heteroBilin u v = !₂[(1 / 10) * u 0 * v 0, (1 / 10) * u 1 * v 1] := by
  rw [vec2_eq_smul_single]
  simp [heteroBilin, heteroLin0, heteroLin1, smul_smul, mul_assoc]

private lemma hasFDerivAt_heteroBanachOp (x : Fin 2 → ℝ) :
    HasFDerivAt heteroBanachOp ((heteroLin0 + (2 : ℝ) • heteroLin1) + heteroBilin x) x := by
  let π₀ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)
  let π₁ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)
  let e₀ : E2 := EuclideanSpace.single 0 1
  let e₁ : E2 := EuclideanSpace.single 1 1
  have hf0 := ((π₀.hasFDerivAt (x := x)).add
    (((π₀.hasFDerivAt (x := x)).pow 2).const_mul (1 / 20 : ℝ))).sub_const (1 / 10 : ℝ)
  have hf1 := (((π₁.hasFDerivAt (x := x)).const_mul (2 : ℝ)).add
    (((π₁.hasFDerivAt (x := x)).pow 2).const_mul (1 / 20 : ℝ)))
  refine hasFDerivAt_congr ((hf0.smul_const e₀).add (hf1.smul_const e₁))
    (fun z ↦ by rw [heteroBanachOp_apply, vec2_eq_smul_single]; simp [e₀, e₁, π₀, π₁])
    (fun u ↦ by
      refine vec2_ext ?_ ?_ <;>
        · simp [heteroBilin_apply, heteroLin0, heteroLin1, e₀, e₁, π₀, π₁]; ring)

/-- Global Fréchet differentiability of `heteroBanachOp`. -/
theorem differentiable_heteroBanachOp : Differentiable ℝ heteroBanachOp :=
  fun x ↦ (hasFDerivAt_heteroBanachOp x).differentiableAt

/-- Explicit first Fréchet derivative action of `heteroBanachOp`. -/
theorem fderiv_heteroBanachOp_apply (x u : Fin 2 → ℝ) :
    fderiv ℝ heteroBanachOp x u =
      !₂[(1 + (1 / 10) * x 0) * u 0, (2 + (1 / 10) * x 1) * u 1] := by
  rw [(hasFDerivAt_heteroBanachOp x).fderiv]
  refine vec2_ext ?_ ?_ <;>
    · simp [heteroBilin_apply, heteroLin0, heteroLin1]; ring

private lemma fderiv_heteroBanachOp_eq :
    fderiv ℝ heteroBanachOp = fun x ↦ (heteroLin0 + (2 : ℝ) • heteroLin1) + heteroBilin x :=
  funext fun x ↦ (hasFDerivAt_heteroBanachOp x).fderiv

/-- Global second Fréchet differentiability of `heteroBanachOp`. -/
theorem differentiable_fderiv_heteroBanachOp : Differentiable ℝ (fderiv ℝ heteroBanachOp) := by
  rw [fderiv_heteroBanachOp_eq]
  exact heteroBilin.differentiable.const_add _

private lemma fderiv_fderiv_heteroBanachOp_eq (x : Fin 2 → ℝ) :
    fderiv ℝ (fderiv ℝ heteroBanachOp) x = heteroBilin := by
  rw [fderiv_heteroBanachOp_eq]
  exact ((heteroBilin.hasFDerivAt (x := x)).const_add _).fderiv

/-- Explicit second Fréchet derivative action of `heteroBanachOp`. -/
theorem fderiv_fderiv_heteroBanachOp_apply (x u v : Fin 2 → ℝ) :
    (fderiv ℝ (fderiv ℝ heteroBanachOp) x u) v =
      !₂[(1 / 10) * u 0 * v 0, (1 / 10) * u 1 * v 1] := by
  rw [fderiv_fderiv_heteroBanachOp_eq, heteroBilin_apply]

/-- `heteroBanachOp` has nonvanishing second Fréchet derivative (`F''(0) ≠ 0`), confirming genuine
nonlinearity. -/
theorem fderiv_fderiv_heteroBanachOp_zero_ne_zero :
    fderiv ℝ (fderiv ℝ heteroBanachOp) 0 ≠ 0 := by
  intro h0
  have heval := congrArg (fun Q : (Fin 2 → ℝ) →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] E2) ↦
    (Q ![1, 0] ![1, 0]) 0) h0
  simp only [fderiv_fderiv_heteroBanachOp_apply, zero_apply, PiLp.zero_apply,
    PiLp.toLp_apply, Matrix.cons_val_zero] at heval
  norm_num at heval

/-- Uniform second-derivative operator-norm bound `‖fderiv ℝ (fderiv ℝ heteroBanachOp) x‖ ≤ 1 / 5`
from `ℓ_∞^2` into `ℓ_2^2`. -/
theorem norm_fderiv_fderiv_heteroBanachOp_le (x : Fin 2 → ℝ) :
    ‖fderiv ℝ (fderiv ℝ heteroBanachOp) x‖ ≤ 1 / 5 := by
  rw [fderiv_fderiv_heteroBanachOp_eq]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [heteroBilin_apply]
  have hu0 : (u 0) ^ 2 ≤ ‖u‖ ^ 2 :=
    sq_le_sq.mpr (by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg u)] using
      norm_le_pi_norm u 0)
  have hu1 : (u 1) ^ 2 ≤ ‖u‖ ^ 2 :=
    sq_le_sq.mpr (by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg u)] using
      norm_le_pi_norm u 1)
  have hv0 : (v 0) ^ 2 ≤ ‖v‖ ^ 2 :=
    sq_le_sq.mpr (by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v)] using
      norm_le_pi_norm v 0)
  have hv1 : (v 1) ^ 2 ≤ ‖v‖ ^ 2 :=
    sq_le_sq.mpr (by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v)] using
      norm_le_pi_norm v 1)
  have hprod0 : (u 0) ^ 2 * (v 0) ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 :=
    mul_le_mul hu0 hv0 (sq_nonneg _) (sq_nonneg _)
  have hprod1 : (u 1) ^ 2 * (v 1) ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 :=
    mul_le_mul hu1 hv1 (sq_nonneg _) (sq_nonneg _)
  have hrhs_nn : 0 ≤ (1 / 5 : ℝ) * ‖u‖ * ‖v‖ := by positivity
  rw [norm_vec2, Real.sqrt_le_iff]
  refine ⟨hrhs_nn, ?_⟩
  nlinarith

/-- Initial residual Euclidean norm `‖heteroBanachOp 0‖ = 1 / 10`. -/
theorem norm_heteroBanachOp_zero : ‖heteroBanachOp 0‖ = 1 / 10 := by
  rw [heteroBanachOp_zero, norm_vec2]
  have h : (-1 / 10 : ℝ) ^ 2 + 0 ^ 2 = (1 / 10) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

/-- Nonvanishing initial residual `heteroBanachOp 0 ≠ 0`. -/
theorem heteroBanachOp_zero_ne_zero : heteroBanachOp 0 ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_heteroBanachOp_zero]; norm_num)

private noncomputable def heteroInvZeroCLM : E2 →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi
    ![EuclideanSpace.proj (0 : Fin 2), (1 / 2 : ℝ) • EuclideanSpace.proj (1 : Fin 2)]

private lemma heteroInvZeroCLM_apply (y : E2) :
    heteroInvZeroCLM y = ![y 0, (1 / 2) * y 1] := by
  ext i; fin_cases i <;> simp [heteroInvZeroCLM]

private lemma isInvertibleCLM_and_clmInv_fderiv_heteroBanachOp_zero :
    IsInvertibleCLM (fderiv ℝ heteroBanachOp 0) ∧
      clmInv (fderiv ℝ heteroBanachOp 0) = heteroInvZeroCLM := by
  refine clmInv_eq_of_comp_eq_id ?_ ?_
  · ext y : 1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      fderiv_heteroBanachOp_apply, heteroInvZeroCLM_apply]
    exact vec2_ext (by simp) (by simp)
  · ext u i
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      fderiv_heteroBanachOp_apply, heteroInvZeroCLM_apply]
    fin_cases i <;> simp

/-- Continuous linear invertibility of `fderiv ℝ heteroBanachOp 0` from `Fin 2 → ℝ` to
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isInvertibleCLM_fderiv_heteroBanachOp_zero :
    IsInvertibleCLM (fderiv ℝ heteroBanachOp 0) :=
  isInvertibleCLM_and_clmInv_fderiv_heteroBanachOp_zero.1

/-- Explicit inverse initial derivative action
`clmInv (fderiv ℝ heteroBanachOp 0) y = ![y 0, (1 / 2) * y 1]`. -/
theorem clmInv_fderiv_heteroBanachOp_zero_apply (y : EuclideanSpace ℝ (Fin 2)) :
    clmInv (fderiv ℝ heteroBanachOp 0) y = ![y 0, (1 / 2) * y 1] := by
  rw [isInvertibleCLM_and_clmInv_fderiv_heteroBanachOp_zero.2, heteroInvZeroCLM_apply]

/-- Operator-norm bound `‖clmInv (fderiv ℝ heteroBanachOp 0)‖ ≤ 1` from `ℓ_2^2` to `ℓ_∞^2`. -/
theorem norm_clmInv_fderiv_heteroBanachOp_zero_le :
    ‖clmInv (fderiv ℝ heteroBanachOp 0)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  rw [one_mul, clmInv_fderiv_heteroBanachOp_zero_apply,
    pi_norm_le_iff_of_nonneg (norm_nonneg y)]
  intro i
  fin_cases i
  · simpa using PiLp.norm_apply_le y 0
  · calc ‖![y 0, (1 / 2) * y 1] 1‖ = (1 / 2) * ‖y 1‖ := by simp [norm_mul]
      _ ≤ ‖y 1‖ := by linarith [norm_nonneg (y 1)]
      _ ≤ ‖y‖ := PiLp.norm_apply_le y 1

/-- Initial Newton step supremum norm
`‖clmInv (fderiv ℝ heteroBanachOp 0) (heteroBanachOp 0)‖ = 1 / 10`. -/
theorem norm_clmInv_fderiv_heteroBanachOp_zero_apply_zero :
    ‖clmInv (fderiv ℝ heteroBanachOp 0) (heteroBanachOp 0)‖ = 1 / 10 := by
  rw [heteroBanachOp_zero, clmInv_fderiv_heteroBanachOp_zero_apply]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i; fin_cases i <;> norm_num
  · have hle := norm_le_pi_norm (![(-1 / 10 : ℝ), (1 / 2) * 0] : Fin 2 → ℝ) 0
    simpa using hle

/-- Exact root verification `heteroBanachOp heteroBanachRoot = 0`. -/
theorem heteroBanachOp_heteroBanachRoot : heteroBanachOp heteroBanachRoot = 0 := by
  have hsq : Real.sqrt 102 ^ 2 = 102 := Real.sq_sqrt (by norm_num)
  rw [heteroBanachOp_apply, heteroBanachRoot_apply_zero, heteroBanachRoot_apply_one]
  refine vec2_ext ?_ (by simp)
  change Real.sqrt 102 - 10 + (1 / 20) * (Real.sqrt 102 - 10) ^ 2 - 1 / 10 = 0
  linear_combination (1 / 20 : ℝ) * hsq

/-- `heteroBanachRoot` lies strictly inside the Kantorovich open uniqueness ball
`Metric.ball 0 (sStarStar (1 / 50) * (1 / 10))`. -/
theorem heteroBanachRoot_mem_ball :
    heteroBanachRoot ∈ Metric.ball (0 : Fin 2 → ℝ) (sStarStar (1 / 50) * (1 / 10)) := by
  rw [Metric.mem_ball, dist_zero_right]
  have hr_pos : 0 < Real.sqrt 102 - 10 := by
    have hlt : Real.sqrt (10 ^ 2) < Real.sqrt 102 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [Real.sqrt_sq (by norm_num)] at hlt
    linarith
  have hr_lt : Real.sqrt 102 - 10 < 1 / 10 := by
    have hlt : Real.sqrt 102 < 101 / 10 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have hnorm_le : ‖heteroBanachRoot‖ ≤ Real.sqrt 102 - 10 := by
    rw [pi_norm_le_iff_of_nonneg hr_pos.le]
    intro i
    fin_cases i
    · simp [Real.norm_of_nonneg hr_pos.le]
    · simp [hr_pos.le]
  have hs_gt_one : 1 < sStarStar (1 / 50) :=
    lt_of_lt_of_le (one_lt_sStar (by norm_num) (by norm_num))
      (sStar_le_sStarStar (by norm_num) (by norm_num))
  calc ‖heteroBanachRoot‖ ≤ Real.sqrt 102 - 10 := hnorm_le
    _ < 1 / 10 := hr_lt
    _ < sStarStar (1 / 50) * (1 / 10) := by linarith

/-- Second adimensional Q-order of Banach ASIS on `heteroBanachOp` from `0`. -/
theorem hasAQOrderAtLeast_asisIter_heteroBanachOp_two :
    HasAQOrderAtLeast (asisIter heteroBanachOp 0) 2 :=
  hasAQOrderAtLeast_asisIter_two
    differentiable_heteroBanachOp differentiable_fderiv_heteroBanachOp
    heteroBanachOp_zero_ne_zero isInvertibleCLM_fderiv_heteroBanachOp_zero
    (K₂ := 1 / 5) (B := 1) (η := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [norm_heteroBanachOp_zero]; norm_num)
    norm_clmInv_fderiv_heteroBanachOp_zero_le
    norm_fderiv_fderiv_heteroBanachOp_le
    (by norm_num)

/-- Second adimensional R-order of Banach ASIS on `heteroBanachOp` from `0`. -/
theorem hasAROrderAtLeast_asisIter_heteroBanachOp_two :
    HasAROrderAtLeast (asisIter heteroBanachOp 0) 2 :=
  hasAQOrderAtLeast_asisIter_heteroBanachOp_two.hasAROrderAtLeast

/-- Second adimensional Q-order of Banach Newton on `heteroBanachOp` from `0`. -/
theorem hasAQOrderAtLeast_banachNewtonIter_heteroBanachOp_two :
    HasAQOrderAtLeast (banachNewtonIter heteroBanachOp 0) 2 :=
  hasAQOrderAtLeast_banachNewtonIter_two
    differentiable_heteroBanachOp differentiable_fderiv_heteroBanachOp
    isInvertibleCLM_fderiv_heteroBanachOp_zero
    (K₂ := 1 / 5) (B := 1) (η := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_fderiv_fderiv_heteroBanachOp_le
    norm_clmInv_fderiv_heteroBanachOp_zero_le
    norm_clmInv_fderiv_heteroBanachOp_zero_apply_zero.le

/-- Second adimensional R-order of Banach Newton on `heteroBanachOp` from `0`. -/
theorem hasAROrderAtLeast_banachNewtonIter_heteroBanachOp_two :
    HasAROrderAtLeast (banachNewtonIter heteroBanachOp 0) 2 :=
  hasAQOrderAtLeast_banachNewtonIter_heteroBanachOp_two.hasAROrderAtLeast

/-- **Joint non-degenerate Banach-space witness for both Newton--Kantorovich and Banach ASIS**:
on `heteroBanachOp : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)` initialized at `0` with explicit
constants `K₂ = 1 / 5`, `B = 1`, `η = 1 / 10` (`a = 1 / 50 < 1 / 2`), `heteroBanachOp` is genuinely
nonlinear (`F''(0) ≠ 0`), both `asisIter heteroBanachOp 0` and `banachNewtonIter heteroBanachOp 0`
converge simultaneously to the unique root `heteroBanachRoot = ![Real.sqrt 102 - 10, 0]` in
`Metric.ball 0 (sStarStar (1 / 50) * (1 / 10))` with explicit majorant error bounds and error-bound
dominance, and both sequences achieve second adimensional Q-order and R-order. -/
theorem heteroBanachOp_joint_asis_and_newton_witness :
    fderiv ℝ (fderiv ℝ heteroBanachOp) 0 ≠ 0 ∧
      heteroBanachOp 0 ≠ 0 ∧
      IsInvertibleCLM (fderiv ℝ heteroBanachOp 0) ∧
      heteroBanachOp heteroBanachRoot = 0 ∧
      Tendsto (asisIter heteroBanachOp 0) atTop (𝓝 heteroBanachRoot) ∧
      Tendsto (banachNewtonIter heteroBanachOp 0) atTop (𝓝 heteroBanachRoot) ∧
      (∃ yStar : EuclideanSpace ℝ (Fin 2),
        Tendsto (asisDualIter heteroBanachOp 0) atTop (𝓝 yStar) ∧
        adimForm heteroBanachOp 0 yStar = 0 ∧
        heteroBanachRoot = adimUncoord heteroBanachOp 0 yStar) ∧
      (∀ n : ℕ,
        (sStar (1 / 50) - quadSteffIter (1 / 50) n) * (1 / 10) ≤
          (sStar (1 / 50) - newtonSeqS (1 / 50) n) * (1 / 10)) ∧
      (∀ n : ℕ,
        ‖heteroBanachRoot - asisIter heteroBanachOp 0 n‖ ≤
          (sStar (1 / 50) - quadSteffIter (1 / 50) n) * (1 / 10)) ∧
      (∀ n : ℕ,
        ‖heteroBanachRoot - banachNewtonIter heteroBanachOp 0 n‖ ≤
          (sStar (1 / 50) - ∑ k ∈ Finset.range n, newtonSeqD (1 / 50) k) * (1 / 10)) ∧
      (∀ y ∈ Metric.ball (0 : Fin 2 → ℝ) (sStarStar (1 / 50) * (1 / 10)),
        heteroBanachOp y = 0 → y = heteroBanachRoot) ∧
      HasAQOrderAtLeast (asisIter heteroBanachOp 0) 2 ∧
      HasAROrderAtLeast (asisIter heteroBanachOp 0) 2 ∧
      HasAQOrderAtLeast (banachNewtonIter heteroBanachOp 0) 2 ∧
      HasAROrderAtLeast (banachNewtonIter heteroBanachOp 0) 2 := by
  have ha_val : (1 / 5 : ℝ) * 1 * (1 / 10) = 1 / 50 := by norm_num
  have hF0_le : ‖heteroBanachOp 0‖ ≤ (1 / 10 : ℝ) / 1 := by
    rw [norm_heteroBanachOp_zero]; norm_num
  obtain ⟨yStar, xStarA, ⟨hy_tend, hy_root⟩, ⟨hxA_eq, hxA_tend, _⟩, _, hxA_err, _⟩ :=
    asis_convergence
      differentiable_heteroBanachOp differentiable_fderiv_heteroBanachOp
      heteroBanachOp_zero_ne_zero isInvertibleCLM_fderiv_heteroBanachOp_zero
      (K₂ := 1 / 5) (B := 1) (η := 1 / 10)
      (by norm_num) (by norm_num) (by norm_num)
      hF0_le norm_clmInv_fderiv_heteroBanachOp_zero_le
      norm_fderiv_fderiv_heteroBanachOp_le (by norm_num)
  obtain ⟨xStarN, hxN_tend, _, _, hxN_err⟩ :=
    newton_kantorovich_global
      differentiable_heteroBanachOp differentiable_fderiv_heteroBanachOp
      isInvertibleCLM_fderiv_heteroBanachOp_zero
      (K₂ := 1 / 5) (B := 1) (η := 1 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_fderiv_fderiv_heteroBanachOp_le
      norm_clmInv_fderiv_heteroBanachOp_zero_le
      norm_clmInv_fderiv_heteroBanachOp_zero_apply_zero.le
  obtain ⟨hdom, xStarU, hxU_A, hxU_N, _, _, huniq⟩ :=
    asis_unique_root_and_eq_newton_limit
      differentiable_heteroBanachOp differentiable_fderiv_heteroBanachOp
      heteroBanachOp_zero_ne_zero isInvertibleCLM_fderiv_heteroBanachOp_zero
      (K₂ := 1 / 5) (B := 1) (η := 1 / 10)
      (by norm_num) (by norm_num) (by norm_num)
      hF0_le norm_clmInv_fderiv_heteroBanachOp_zero_le
      norm_fderiv_fderiv_heteroBanachOp_le (by norm_num)
  rw [ha_val] at hdom huniq hxA_err hxN_err
  have hxU_eq : heteroBanachRoot = xStarU :=
    huniq heteroBanachRoot heteroBanachRoot_mem_ball heteroBanachOp_heteroBanachRoot
  have hxA_root_eq : xStarA = heteroBanachRoot :=
    (tendsto_nhds_unique hxA_tend hxU_A).trans hxU_eq.symm
  have hxN_root_eq : xStarN = heteroBanachRoot :=
    (tendsto_nhds_unique hxN_tend hxU_N).trans hxU_eq.symm
  rw [hxA_root_eq] at hxA_tend hxA_eq hxA_err
  rw [hxN_root_eq] at hxN_tend hxN_err
  rw [← hxU_eq] at huniq
  exact ⟨fderiv_fderiv_heteroBanachOp_zero_ne_zero,
    heteroBanachOp_zero_ne_zero,
    isInvertibleCLM_fderiv_heteroBanachOp_zero,
    heteroBanachOp_heteroBanachRoot,
    hxA_tend,
    hxN_tend,
    ⟨yStar, hy_tend, hy_root, hxA_eq⟩,
    hdom,
    hxA_err,
    hxN_err,
    huniq,
    hasAQOrderAtLeast_asisIter_heteroBanachOp_two,
    hasAROrderAtLeast_asisIter_heteroBanachOp_two,
    hasAQOrderAtLeast_banachNewtonIter_heteroBanachOp_two,
    hasAROrderAtLeast_banachNewtonIter_heteroBanachOp_two⟩

end HeteroBanachWitness

end Papers.arxiv_2106_07603
