module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Lin, Yating Wang, Zecheng Zhang,
   "Multi-variance replica exchange stochastic gradient MCMC for inverse and forward Bayesian
   physics-informed neural network", arXiv:2107.06330v1, https://arxiv.org/abs/2107.06330v1.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_06330.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical PDE and Inverse Problem Applications (Section 5)

Formalization of the exact analytical PDE benchmarks, initial/boundary conditions, parameter
identifiability results, and multi-modal/infinite-mode inverse solution sets from Section 5 of
Lin–Wang–Zhang (`arXiv:2107.06330`), proved under standard Lean axioms.

## Main declarations

* **Experiment 1 (2D parabolic pollution source inversion, `main26.tex:437-516`)**:
  `Papers.arxiv_2107_06330.exp1Alpha`, `Papers.arxiv_2107_06330.exp1Beta`,
  `Papers.arxiv_2107_06330.exp1Sol`, `Papers.arxiv_2107_06330.exp1Forcing`,
  `Papers.arxiv_2107_06330.exp1_init_erratum`,
  `Papers.arxiv_2107_06330.hasDerivAt_exp1Sol_time`,
  `Papers.arxiv_2107_06330.exp1Sol_pde_identity`,
  `Papers.arxiv_2107_06330.exp1Sensor₁`, `Papers.arxiv_2107_06330.exp1Sensor₁_def`,
  `Papers.arxiv_2107_06330.exp1Sensor₂`, `Papers.arxiv_2107_06330.exp1Sensor₂_def`,
  `Papers.arxiv_2107_06330.exp1Obs`, `Papers.arxiv_2107_06330.exp1SourcePlus`,
  `Papers.arxiv_2107_06330.exp1SourceMinus`,
  `Papers.arxiv_2107_06330.exp1SourcePlus_ne_minus`,
  `Papers.arxiv_2107_06330.exp1_two_sensor_iff`,
  `Papers.arxiv_2107_06330.exp1_two_sensor_ncard`,
  `Papers.arxiv_2107_06330.exp1_one_sensor_eq_sphere`,
  `Papers.arxiv_2107_06330.exp1CircleParam`,
  `Papers.arxiv_2107_06330.exp1_one_sensor_infinite`.
* **Experiments 3 & 4 (1D Quasi-Gas Dynamics forward & inverse PDE, `main26.tex:555-685`)**:
  `Papers.arxiv_2107_06330.qgdSol`, `Papers.arxiv_2107_06330.qgdOp`,
  `Papers.arxiv_2107_06330.qgdSol_boundary_left`,
  `Papers.arxiv_2107_06330.qgdSol_boundary_right`,
  `Papers.arxiv_2107_06330.qgdSol_init`, `Papers.arxiv_2107_06330.qgdSol_init_vel`,
  `Papers.arxiv_2107_06330.qgd_pde_identity`,
  `Papers.arxiv_2107_06330.qgd_pde_unit_params`,
  `Papers.arxiv_2107_06330.qgd_alpha_identifiable`.
* **Experiment 2 (1D nonlinear inverse elliptic PDE, `main26.tex:686-766`)**:
  `Papers.arxiv_2107_06330.nonlinSol`, `Papers.arxiv_2107_06330.nonlinOp`,
  `Papers.arxiv_2107_06330.nonlinSol_boundary_left`,
  `Papers.arxiv_2107_06330.nonlinSol_boundary_right`,
  `Papers.arxiv_2107_06330.nonlin_pde_identity`,
  `Papers.arxiv_2107_06330.nonlin_pde_true_alpha`,
  `Papers.arxiv_2107_06330.nonlin_alpha_identifiable`.

## Source correspondence

* `main26.tex`:
  Section 5.1 (lines 437–516),
  Section 5.3–5.4 (lines 555–685), and
  Section 5.5 (lines 686–766).
-/

namespace Papers.arxiv_2107_06330

public section

noncomputable section

open Real
open scoped Laplacian

section Experiment1

/-- Width parameter $\alpha = 2 h^2$ in Experiment 1 (`main26.tex:449`). -/
def exp1Alpha (h : ℝ) : ℝ := 2 * h ^ 2

/-- Definitional unfolding of `exp1Alpha`. -/
theorem exp1Alpha_def (h : ℝ) : exp1Alpha h = 2 * h ^ 2 := by rfl

/-- Amplitude parameter $\beta = M / (2 \pi h^2)$ in Experiment 1 (`main26.tex:449`). -/
def exp1Beta (h M : ℝ) : ℝ := M / (2 * Real.pi * h ^ 2)

/-- Definitional unfolding of `exp1Beta`. -/
theorem exp1Beta_def (h M : ℝ) : exp1Beta h M = M / (2 * Real.pi * h ^ 2) := by rfl

/-- Exact forward solution $u(x, t) = \beta \exp(-\|x - x_0\|^2 / (2 h^2)) \exp(-t)$ of the
2D parabolic pollution problem in Experiment 1 (`main26.tex:449, 453`). -/
def exp1Sol (h M : ℝ) (x₀ x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  (M / (2 * Real.pi * h ^ 2)) * Real.exp (-‖x - x₀‖ ^ 2 / (2 * h ^ 2)) * Real.exp (-t)

/-- Definitional unfolding of `exp1Sol`. -/
theorem exp1Sol_def (h M : ℝ) (x₀ x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    exp1Sol h M x₀ x t =
      (M / (2 * Real.pi * h ^ 2)) * Real.exp (-‖x - x₀‖ ^ 2 / (2 * h ^ 2)) * Real.exp (-t) := by
  rfl

/-- Exact representation of `exp1Sol` in terms of `exp1Beta` and `exp1Alpha`. -/
theorem exp1Sol_eq_beta_alpha (h M : ℝ) (x₀ x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    exp1Sol h M x₀ x t =
      exp1Beta h M * Real.exp (-‖x - x₀‖ ^ 2 / exp1Alpha h) * Real.exp (-t) := by
  rw [exp1Sol_def, exp1Beta_def, exp1Alpha_def]

/-- Initial value `exp1Sol h M x₀ x 0`, showing the amplitude factor `exp1Beta h M`. -/
theorem exp1Sol_zero_time (h M : ℝ) (x₀ x : EuclideanSpace ℝ (Fin 2)) :
    exp1Sol h M x₀ x 0 = exp1Beta h M * Real.exp (-‖x - x₀‖ ^ 2 / exp1Alpha h) := by
  rw [exp1Sol_eq_beta_alpha]
  simp

/-- Initial-condition erratum (`main26.tex:445` vs `453`): for `h = 0.1` and `M = 1`, the exact
forward solution at `x = x₀, t = 0` equals `50 / π`, which differs from `1` as written in
eq. (`main26.tex:445`). -/
theorem exp1_init_erratum (x₀ : EuclideanSpace ℝ (Fin 2)) :
    exp1Sol 0.1 1 x₀ x₀ 0 = 50 / Real.pi ∧
      exp1Sol 0.1 1 x₀ x₀ 0 ≠ Real.exp (-‖x₀ - x₀‖ ^ 2 / (2 * (0.1 : ℝ) ^ 2)) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := hpi_pos.ne'
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hval : exp1Sol 0.1 1 x₀ x₀ 0 = 50 / Real.pi := by
    rw [exp1Sol_def]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      neg_zero, zero_div, Real.exp_zero, mul_one]
    field_simp
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval]
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    neg_zero, zero_div, Real.exp_zero]
  have hgt : (1 : ℝ) < 50 / Real.pi := by
    rw [one_lt_div hpi_pos]
    linarith
  exact hgt.ne'

/-- Exact parabolic forcing term $f = u_t - \Delta u$ for `exp1Sol` (`main26.tex:444`). -/
def exp1Forcing (h M : ℝ) (x₀ x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  (-1 + 4 / (2 * h ^ 2) - 4 * ‖x - x₀‖ ^ 2 / (2 * h ^ 2) ^ 2) * exp1Sol h M x₀ x t

/-- Definitional unfolding of `exp1Forcing`. -/
theorem exp1Forcing_def (h M : ℝ) (x₀ x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    exp1Forcing h M x₀ x t =
      (-1 + 4 / (2 * h ^ 2) - 4 * ‖x - x₀‖ ^ 2 / (2 * h ^ 2) ^ 2) * exp1Sol h M x₀ x t := by
  rfl

/-- Time derivative of `exp1Sol` (`HasDerivAt` form): $\partial_t u = -u$. -/
theorem hasDerivAt_exp1Sol_time (h M : ℝ) (x₀ x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s ↦ exp1Sol h M x₀ x s) (-exp1Sol h M x₀ x t) t := by
  have heq : (fun s ↦ exp1Sol h M x₀ x s) =
      fun s ↦ ((M / (2 * Real.pi * h ^ 2)) *
        Real.exp (-‖x - x₀‖ ^ 2 / (2 * h ^ 2))) * Real.exp (-s) := by
    funext s
    rw [exp1Sol_def]
  rw [heq]
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using ((hasDerivAt_id t).neg).exp
  have hmul := hexp.const_mul
    ((M / (2 * Real.pi * h ^ 2)) * Real.exp (-‖x - x₀‖ ^ 2 / (2 * h ^ 2)))
  convert hmul using 1
  rw [exp1Sol_def]
  ring

/-- Time derivative of `exp1Sol`: $\partial_t u(x, t) = -u(x, t)$. -/
theorem deriv_exp1Sol_time (h M : ℝ) (x₀ x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    deriv (fun s ↦ exp1Sol h M x₀ x s) t = -exp1Sol h M x₀ x t :=
  (hasDerivAt_exp1Sol_time h M x₀ x t).deriv

private lemma contDiff_exp1Radial (h : ℝ) :
    ContDiff ℝ 2 (fun r : ℝ ↦ Real.exp (-r / (2 * h ^ 2))) :=
  (contDiff_id.neg.div_const (2 * h ^ 2)).exp

/-- Spatial $C^2$ regularity of `exp1Sol`. -/
theorem contDiff_exp1Sol_space (h M : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ContDiff ℝ 2 (fun y ↦ exp1Sol h M x₀ y t) := by
  have heq : (fun y ↦ exp1Sol h M x₀ y t) =
      fun y ↦ ((M / (2 * Real.pi * h ^ 2)) * Real.exp (-t)) *
        Real.exp (-‖y - x₀‖ ^ 2 / (2 * h ^ 2)) := by
    funext y
    rw [exp1Sol_def]
    ring
  rw [heq]
  refine contDiff_const.mul ?_
  have hnorm : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - x₀‖ ^ 2) :=
    ((contDiff_norm_sq ℝ).of_le le_top).comp (contDiff_id.sub contDiff_const)
  exact (contDiff_exp1Radial h).comp hnorm

/-- Spatial Laplacian of `exp1Sol` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem laplacian_exp1Sol (h M : ℝ) (hh : h ≠ 0) (x₀ x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    Δ (fun y ↦ exp1Sol h M x₀ y t) x =
      (4 * ‖x - x₀‖ ^ 2 / (2 * h ^ 2) ^ 2 - 4 / (2 * h ^ 2)) * exp1Sol h M x₀ x t := by
  let c : ℝ := (M / (2 * Real.pi * h ^ 2)) * Real.exp (-t)
  let ρ : ℝ → ℝ := fun r ↦ Real.exp (-r / (2 * h ^ 2))
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ρ (‖z‖ ^ 2)
  have hρ : ContDiff ℝ 2 ρ := contDiff_exp1Radial h
  have hρ' (r : ℝ) : HasDerivAt ρ ((-1 / (2 * h ^ 2)) * ρ r) r := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -s / (2 * h ^ 2)) (-1 / (2 * h ^ 2)) r := by
      simpa using ((hasDerivAt_id r).neg).div_const (2 * h ^ 2)
    simpa [ρ, mul_comm] using hlin.exp
  have hderiv_ρ : deriv ρ = fun r ↦ (-1 / (2 * h ^ 2)) * ρ r :=
    funext fun r ↦ (hρ' r).deriv
  have hderiv2_ρ (r : ℝ) : deriv (deriv ρ) r = (1 / (2 * h ^ 2) ^ 2) * ρ r := by
    rw [hderiv_ρ]
    have h2 : HasDerivAt (fun s ↦ (-1 / (2 * h ^ 2)) * ρ s)
        ((-1 / (2 * h ^ 2)) * ((-1 / (2 * h ^ 2)) * ρ r)) r :=
      (hρ' r).const_mul (-1 / (2 * h ^ 2))
    rw [h2.deriv]
    ring
  have hshift : (fun y ↦ exp1Sol h M x₀ y t) = c • (fun y ↦ g (y + (-x₀))) := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, g, ρ, c, ← sub_eq_add_neg]
    rw [exp1Sol_def]
    ring
  have hg_cont : ContDiffAt ℝ 2 (fun y ↦ g (y + (-x₀))) x := by
    have hg : ContDiff ℝ 2 (fun y ↦ g (y + (-x₀))) :=
      hρ.comp (((contDiff_norm_sq ℝ).of_le le_top).comp (contDiff_id.add contDiff_const))
    exact hg.contDiffAt
  rw [hshift, InnerProductSpace.laplacian_smul c hg_cont, smul_eq_mul,
    TauCeti.laplacian_comp_add_right g (-x₀)]
  dsimp only [g]
  rw [ContDiff.laplacian_comp_norm_sq hρ (x + -x₀), hderiv2_ρ, hderiv_ρ,
    finrank_euclideanSpace_fin]
  have hsub : x + -x₀ = x - x₀ := (sub_eq_add_neg x x₀).symm
  rw [hsub]
  have h2h : 2 * h ^ 2 ≠ 0 := by positivity
  have hexp_eq : c * ρ (‖x - x₀‖ ^ 2) = exp1Sol h M x₀ x t := by
    dsimp only [c, ρ]
    rw [exp1Sol_def]
    ring
  calc
    c * (4 * ‖x - x₀‖ ^ 2 * (1 / (2 * h ^ 2) ^ 2 * ρ (‖x - x₀‖ ^ 2)) +
        2 * (2 : ℝ) * (-1 / (2 * h ^ 2) * ρ (‖x - x₀‖ ^ 2)))
      = (4 * ‖x - x₀‖ ^ 2 / (2 * h ^ 2) ^ 2 - 4 / (2 * h ^ 2)) *
          (c * ρ (‖x - x₀‖ ^ 2)) := by
          field_simp
          ring
    _ = (4 * ‖x - x₀‖ ^ 2 / (2 * h ^ 2) ^ 2 - 4 / (2 * h ^ 2)) * exp1Sol h M x₀ x t := by
          rw [hexp_eq]

/-- Exact parabolic PDE identity $u_t - \Delta u = f$ for `exp1Sol` (`main26.tex:444`). -/
theorem exp1Sol_pde_identity (h M : ℝ) (hh : h ≠ 0) (x₀ x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    deriv (fun s ↦ exp1Sol h M x₀ x s) t - Δ (fun y ↦ exp1Sol h M x₀ y t) x =
      exp1Forcing h M x₀ x t := by
  rw [deriv_exp1Sol_time, laplacian_exp1Sol h M hh x₀ x t, exp1Forcing_def]
  ring

/-- First sensor location $s_1 = (0.5, 0.3)$ in Experiment 1 (`main26.tex:456, 489`). -/
def exp1Sensor₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0.5, 0.3]

/-- Definitional unfolding of `exp1Sensor₁`. -/
theorem exp1Sensor₁_def : exp1Sensor₁ = WithLp.toLp 2 ![0.5, 0.3] := by rfl

/-- Second sensor location $s_2 = (0.5, 0.6)$ in Experiment 1 (`main26.tex:456`). -/
def exp1Sensor₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0.5, 0.6]

/-- Definitional unfolding of `exp1Sensor₂`. -/
theorem exp1Sensor₂_def : exp1Sensor₂ = WithLp.toLp 2 ![0.5, 0.6] := by rfl

/-- Terminal sensor concentration measurement $c = \beta e^{-r^2 / \alpha} e^{-0.03}$ for
$h = 0.1$, $M = 1$, $r = 0.2$ (`main26.tex:456`). -/
def exp1Obs : ℝ :=
  exp1Beta 0.1 1 * Real.exp (-(0.2 : ℝ) ^ 2 / exp1Alpha 0.1) * Real.exp (-0.03)

/-- Definitional unfolding of `exp1Obs`. -/
theorem exp1Obs_def :
    exp1Obs = exp1Beta 0.1 1 * Real.exp (-(0.2 : ℝ) ^ 2 / exp1Alpha 0.1) * Real.exp (-0.03) := by
  rfl

/-- Right inverse pollution source $(0.5 + \sqrt{0.0175}, 0.45)$ in the two-sensor setup. -/
def exp1SourcePlus : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0.5 + Real.sqrt 0.0175, 0.45]

/-- Definitional unfolding of `exp1SourcePlus`. -/
theorem exp1SourcePlus_def :
    exp1SourcePlus = WithLp.toLp 2 ![0.5 + Real.sqrt 0.0175, 0.45] := by rfl

/-- Left inverse pollution source $(0.5 - \sqrt{0.0175}, 0.45)$ in the two-sensor setup. -/
def exp1SourceMinus : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0.5 - Real.sqrt 0.0175, 0.45]

/-- Definitional unfolding of `exp1SourceMinus`. -/
theorem exp1SourceMinus_def :
    exp1SourceMinus = WithLp.toLp 2 ![0.5 - Real.sqrt 0.0175, 0.45] := by rfl

/-- The two inverse pollution sources `exp1SourcePlus` and `exp1SourceMinus` are distinct. -/
theorem exp1SourcePlus_ne_minus : exp1SourcePlus ≠ exp1SourceMinus := by
  intro h
  have h0 : exp1SourcePlus.ofLp 0 = exp1SourceMinus.ofLp 0 := congrArg (fun v ↦ v.ofLp 0) h
  rw [exp1SourcePlus_def, exp1SourceMinus_def] at h0
  simp only [Matrix.cons_val_zero] at h0
  have hpos : 0 < Real.sqrt 0.0175 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Both inverse pollution sources lie in the computational domain $\Omega = [0, 1]^2$. -/
theorem exp1Sources_mem_unitSquare :
    (∀ i : Fin 2, exp1SourcePlus.ofLp i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i : Fin 2, exp1SourceMinus.ofLp i ∈ Set.Icc (0 : ℝ) 1) := by
  have hpos : 0 < Real.sqrt 0.0175 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : Real.sqrt 0.0175 < 0.2 := by
    calc
      Real.sqrt 0.0175 < Real.sqrt (0.2 ^ 2) :=
        Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 0.2 := Real.sqrt_sq (by norm_num)
  constructor <;> intro i <;> fin_cases i
  · rw [exp1SourcePlus_def]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Set.mem_Icc]
    constructor <;> linarith
  · rw [exp1SourcePlus_def]
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Set.mem_Icc]
    norm_num
  · rw [exp1SourceMinus_def]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Set.mem_Icc]
    constructor <;> linarith
  · rw [exp1SourceMinus_def]
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Set.mem_Icc]
    norm_num

private lemma exp1Sol_eq_obs_iff_norm_sq (x₀ s : EuclideanSpace ℝ (Fin 2)) :
    exp1Sol 0.1 1 x₀ s 0.03 = exp1Obs ↔ ‖s - x₀‖ ^ 2 = (0.2 : ℝ) ^ 2 := by
  rw [exp1Sol_eq_beta_alpha, exp1Obs_def]
  have hbeta_pos : 0 < exp1Beta 0.1 1 := by
    rw [exp1Beta_def]
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hexp_pos : 0 < Real.exp (-0.03 : ℝ) := Real.exp_pos _
  have halpha_pos : 0 < exp1Alpha 0.1 := by
    rw [exp1Alpha_def]
    norm_num
  constructor
  · intro h
    have h1 : Real.exp (-‖s - x₀‖ ^ 2 / exp1Alpha 0.1) =
        Real.exp (-(0.2 : ℝ) ^ 2 / exp1Alpha 0.1) := by
      have h' : exp1Beta 0.1 1 * Real.exp (-‖s - x₀‖ ^ 2 / exp1Alpha 0.1) =
          exp1Beta 0.1 1 * Real.exp (-(0.2 : ℝ) ^ 2 / exp1Alpha 0.1) :=
        mul_right_cancel₀ hexp_pos.ne' h
      exact mul_left_cancel₀ hbeta_pos.ne' h'
    have h2 : -‖s - x₀‖ ^ 2 / exp1Alpha 0.1 = -(0.2 : ℝ) ^ 2 / exp1Alpha 0.1 :=
      Real.exp_injective h1
    have h3 : -‖s - x₀‖ ^ 2 = -(0.2 : ℝ) ^ 2 := by
      have hne : exp1Alpha 0.1 ≠ 0 := halpha_pos.ne'
      field_simp at h2
      exact h2
    linarith
  · intro h
    rw [h]

private lemma norm_sq_sub_fin2 (s x₀ : EuclideanSpace ℝ (Fin 2)) :
    ‖s - x₀‖ ^ 2 = (s.ofLp 0 - x₀.ofLp 0) ^ 2 + (s.ofLp 1 - x₀.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

/-- Exact characterization of the two-sensor inverse problem (`main26.tex:455-456`):
the sensor measurements at `exp1Sensor₁` and `exp1Sensor₂` determine exactly two source
locations `exp1SourcePlus` and `exp1SourceMinus`. -/
theorem exp1_two_sensor_iff (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (exp1Sol 0.1 1 x₀ exp1Sensor₁ 0.03 = exp1Obs ∧
        exp1Sol 0.1 1 x₀ exp1Sensor₂ 0.03 = exp1Obs) ↔
      x₀ = exp1SourcePlus ∨ x₀ = exp1SourceMinus := by
  rw [exp1Sol_eq_obs_iff_norm_sq x₀ exp1Sensor₁,
    exp1Sol_eq_obs_iff_norm_sq x₀ exp1Sensor₂,
    norm_sq_sub_fin2, norm_sq_sub_fin2, exp1Sensor₁_def, exp1Sensor₂_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  set a : ℝ := x₀.ofLp 0
  set b : ℝ := x₀.ofLp 1
  have hsqrt : (Real.sqrt 0.0175) ^ 2 = 0.0175 := Real.sq_sqrt (by norm_num)
  have hext : ∀ v : EuclideanSpace ℝ (Fin 2), x₀ = v ↔ a = v.ofLp 0 ∧ b = v.ofLp 1 := by
    intro v
    rw [PiLp.ext_iff, Fin.forall_fin_two]
  rw [hext exp1SourcePlus, hext exp1SourceMinus, exp1SourcePlus_def, exp1SourceMinus_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h1, h2⟩
    have hb : b = 0.45 := by nlinarith
    have ha_sq : (a - 0.5) ^ 2 = (Real.sqrt 0.0175) ^ 2 := by
      rw [hb] at h1
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha_sq with ha | ha
    · left
      exact ⟨by linarith, hb⟩
    · right
      exact ⟨by linarith, hb⟩
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · rw [ha, hb]
      constructor <;> nlinarith [hsqrt]
    · rw [ha, hb]
      constructor <;> nlinarith [hsqrt]

/-- The two-sensor inverse solution set equals `{exp1SourcePlus, exp1SourceMinus}` and has
exact cardinality `2`. -/
theorem exp1_two_sensor_ncard :
    ({x₀ : EuclideanSpace ℝ (Fin 2) |
        exp1Sol 0.1 1 x₀ exp1Sensor₁ 0.03 = exp1Obs ∧
          exp1Sol 0.1 1 x₀ exp1Sensor₂ 0.03 = exp1Obs}).ncard = 2 := by
  have heq : {x₀ : EuclideanSpace ℝ (Fin 2) |
      exp1Sol 0.1 1 x₀ exp1Sensor₁ 0.03 = exp1Obs ∧
        exp1Sol 0.1 1 x₀ exp1Sensor₂ 0.03 = exp1Obs} =
      {exp1SourcePlus, exp1SourceMinus} := by
    ext x₀
    exact exp1_two_sensor_iff x₀
  rw [heq]
  exact Set.ncard_pair exp1SourcePlus_ne_minus

/-- One-sensor inverse locus (`main26.tex:488-490`): the solution set for a single sensor at
`exp1Sensor₁` is the circle `Metric.sphere exp1Sensor₁ 0.2`. -/
theorem exp1_one_sensor_eq_sphere :
    {x₀ : EuclideanSpace ℝ (Fin 2) | exp1Sol 0.1 1 x₀ exp1Sensor₁ 0.03 = exp1Obs} =
      Metric.sphere exp1Sensor₁ 0.2 := by
  ext x₀
  rw [Set.mem_ofPred_eq, Metric.mem_sphere, dist_comm, dist_eq_norm,
    exp1Sol_eq_obs_iff_norm_sq]
  constructor
  · intro h
    have hsq : ‖exp1Sensor₁ - x₀‖ ^ 2 = (0.2 : ℝ) ^ 2 := h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | heq
    · exact heq
    · have hnn : 0 ≤ ‖exp1Sensor₁ - x₀‖ := norm_nonneg _
      linarith
  · intro h
    rw [h]

/-- Trigonometric parametrization of the one-sensor inverse circle centered at `exp1Sensor₁` of
radius `0.2`. -/
def exp1CircleParam (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0.5 + 0.2 * Real.cos θ, 0.3 + 0.2 * Real.sin θ]

/-- Definitional unfolding of `exp1CircleParam`. -/
theorem exp1CircleParam_def (θ : ℝ) :
    exp1CircleParam θ = WithLp.toLp 2 ![0.5 + 0.2 * Real.cos θ, 0.3 + 0.2 * Real.sin θ] := by
  rfl

/-- Every point on `exp1CircleParam` satisfies the single-sensor observation equation. -/
theorem exp1CircleParam_mem_one_sensor (θ : ℝ) :
    exp1Sol 0.1 1 (exp1CircleParam θ) exp1Sensor₁ 0.03 = exp1Obs := by
  rw [exp1Sol_eq_obs_iff_norm_sq, norm_sq_sub_fin2, exp1CircleParam_def, exp1Sensor₁_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  nlinarith

/-- The one-sensor inverse problem (`main26.tex:488-490`) has infinitely many solutions. -/
theorem exp1_one_sensor_infinite :
    {x₀ : EuclideanSpace ℝ (Fin 2) | exp1Sol 0.1 1 x₀ exp1Sensor₁ 0.03 = exp1Obs}.Infinite := by
  have hIcc_inf : (Set.Icc (0 : ℝ) 1).Infinite := Set.Icc_infinite zero_lt_one
  have hinj : Set.InjOn exp1CircleParam (Set.Icc (0 : ℝ) 1) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hEq
    have h0 : (exp1CircleParam θ₁).ofLp 0 = (exp1CircleParam θ₂).ofLp 0 :=
      congrArg (fun v ↦ v.ofLp 0) hEq
    rw [exp1CircleParam_def, exp1CircleParam_def] at h0
    simp only [Matrix.cons_val_zero] at h0
    have hcos : Real.cos θ₁ = Real.cos θ₂ := by linarith
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    exact Real.strictAntiOn_cos.injOn
      ⟨hθ₁.1, hθ₁.2.trans hpi⟩ ⟨hθ₂.1, hθ₂.2.trans hpi⟩ hcos
  have himg_inf : (exp1CircleParam '' Set.Icc (0 : ℝ) 1).Infinite := hIcc_inf.image hinj
  refine himg_inf.mono ?_
  rintro x₀ ⟨θ, -, rfl⟩
  exact exp1CircleParam_mem_one_sensor θ

end Experiment1

section Experiments3And4

/-- Exact analytical solution $u(x, t) = \sin(2 \pi x) e^{-t}$ for the 1D QGD model in
Experiments 3 and 4 (`main26.tex:572`). -/
def qgdSol (x t : ℝ) : ℝ := Real.sin (2 * Real.pi * x) * Real.exp (-t)

/-- Definitional unfolding of `qgdSol`. -/
theorem qgdSol_def (x t : ℝ) :
    qgdSol x t = Real.sin (2 * Real.pi * x) * Real.exp (-t) := by rfl

/-- Left Dirichlet boundary condition $u(0, t) = 0$ for `qgdSol` (`main26.tex:565`). -/
theorem qgdSol_boundary_left (t : ℝ) : qgdSol 0 t = 0 := by
  simp [qgdSol_def]

/-- Right Dirichlet boundary condition $u(1, t) = 0$ for `qgdSol` (`main26.tex:565`). -/
theorem qgdSol_boundary_right (t : ℝ) : qgdSol 1 t = 0 := by
  simp [qgdSol_def, Real.sin_two_pi]

/-- Initial condition $u(x, 0) = \sin(2 \pi x)$ for `qgdSol` (`main26.tex:563, 572`). -/
theorem qgdSol_init (x : ℝ) : qgdSol x 0 = Real.sin (2 * Real.pi * x) := by
  simp [qgdSol_def]

/-- First time derivative of `qgdSol` (`HasDerivAt` form): $\partial_t u = -u$. -/
theorem hasDerivAt_qgdSol_time (x t : ℝ) :
    HasDerivAt (fun s ↦ qgdSol x s) (-qgdSol x t) t := by
  have heq : (fun s ↦ qgdSol x s) = fun s ↦ Real.sin (2 * Real.pi * x) * Real.exp (-s) := by
    funext s
    rw [qgdSol_def]
  rw [heq]
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using ((hasDerivAt_id t).neg).exp
  convert hexp.const_mul (Real.sin (2 * Real.pi * x)) using 1
  rw [qgdSol_def]
  ring

/-- First time derivative of `qgdSol`: $\partial_t u(x, t) = -u(x, t)$. -/
theorem deriv_qgdSol_time (x t : ℝ) :
    deriv (fun s ↦ qgdSol x s) t = -qgdSol x t :=
  (hasDerivAt_qgdSol_time x t).deriv

/-- Initial velocity condition $\partial_t u(x, 0) = -\sin(2 \pi x)$ (`main26.tex:564, 572`). -/
theorem qgdSol_init_vel (x : ℝ) :
    deriv (fun s ↦ qgdSol x s) 0 = -Real.sin (2 * Real.pi * x) := by
  rw [deriv_qgdSol_time, qgdSol_init]

/-- Second time derivative of `qgdSol`: $\partial_{tt} u(x, t) = u(x, t)$. -/
theorem deriv2_qgdSol_time (x t : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ qgdSol x r) s) t = qgdSol x t := by
  have h1 : (fun s ↦ deriv (fun r ↦ qgdSol x r) s) = fun s ↦ -qgdSol x s :=
    funext fun s ↦ deriv_qgdSol_time x s
  rw [h1]
  have h2 : HasDerivAt (fun s ↦ -qgdSol x s) (-(-qgdSol x t)) t :=
    (hasDerivAt_qgdSol_time x t).neg
  simpa using h2.deriv

/-- First spatial derivative of `qgdSol` (`HasDerivAt` form). -/
theorem hasDerivAt_qgdSol_space (x t : ℝ) :
    HasDerivAt (fun y ↦ qgdSol y t)
      (2 * Real.pi * Real.cos (2 * Real.pi * x) * Real.exp (-t)) x := by
  have heq : (fun y ↦ qgdSol y t) = fun y ↦ Real.sin (2 * Real.pi * y) * Real.exp (-t) := by
    funext y
    rw [qgdSol_def]
  rw [heq]
  have hlin : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * y) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (2 * Real.pi * y))
      (Real.cos (2 * Real.pi * x) * (2 * Real.pi)) x := hlin.sin
  convert hsin.mul_const (Real.exp (-t)) using 1
  ring

/-- Second spatial derivative of `qgdSol`: $\partial_{xx} u(x, t) = -4 \pi^2 u(x, t)$. -/
theorem deriv2_qgdSol_space (x t : ℝ) :
    deriv (fun y ↦ deriv (fun z ↦ qgdSol z t) y) x = -(4 * Real.pi ^ 2) * qgdSol x t := by
  have h1 : (fun y ↦ deriv (fun z ↦ qgdSol z t) y) =
      fun y ↦ (2 * Real.pi * Real.exp (-t)) * Real.cos (2 * Real.pi * y) := by
    funext y
    rw [(hasDerivAt_qgdSol_space y t).deriv]
    ring
  rw [h1]
  have hlin : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * y) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (2 * Real.pi * y))
      (-Real.sin (2 * Real.pi * x) * (2 * Real.pi)) x := hlin.cos
  have h2 := hcos.const_mul (2 * Real.pi * Real.exp (-t))
  rw [h2.deriv, qgdSol_def]
  ring

/-- 1D Quasi-Gas Dynamics differential operator
$\mathcal{L}_{\mathrm{QGD}}(u) = u_t + \alpha u_{tt} - \kappa u_{xx}$ (`main26.tex:562`). -/
def qgdOp (α κ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t + α * deriv (fun s ↦ deriv (fun r ↦ u x r) s) t -
    κ * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x

/-- Definitional unfolding of `qgdOp`. -/
theorem qgdOp_def (α κ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    qgdOp α κ u x t =
      deriv (fun s ↦ u x s) t + α * deriv (fun s ↦ deriv (fun r ↦ u x r) s) t -
        κ * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x := by
  rfl

/-- Exact 1D QGD PDE identity (`main26.tex:562`):
$u_t + \alpha u_{tt} - \kappa u_{xx} = (4 \pi^2 \kappa + \alpha - 1) u(x, t)$. -/
theorem qgd_pde_identity (α κ x t : ℝ) :
    deriv (fun s ↦ qgdSol x s) t + α * deriv (fun s ↦ deriv (fun r ↦ qgdSol x r) s) t -
        κ * deriv (fun y ↦ deriv (fun z ↦ qgdSol z t) y) x =
      (4 * Real.pi ^ 2 * κ + α - 1) * qgdSol x t := by
  rw [deriv_qgdSol_time, deriv2_qgdSol_time, deriv2_qgdSol_space]
  ring

/-- Divergence-form 1D QGD PDE identity matching $-\nabla \cdot (\kappa \nabla u)$ in
eq. (`main26.tex:562`). -/
theorem qgd_pde_div_identity (α κ x t : ℝ) :
    deriv (fun s ↦ qgdSol x s) t + α * deriv (fun s ↦ deriv (fun r ↦ qgdSol x r) s) t -
        deriv (fun y ↦ κ * deriv (fun z ↦ qgdSol z t) y) x =
      (4 * Real.pi ^ 2 * κ + α - 1) * qgdSol x t := by
  have hdiff : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ qgdSol z t) y) x := by
    have h1 : (fun y ↦ deriv (fun z ↦ qgdSol z t) y) =
        fun y ↦ (2 * Real.pi * Real.exp (-t)) * Real.cos (2 * Real.pi * y) := by
      funext y
      rw [(hasDerivAt_qgdSol_space y t).deriv]
      ring
    rw [h1]
    have hlin : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * y) (2 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
    exact (hlin.cos.const_mul (2 * Real.pi * Real.exp (-t))).differentiableAt
  rw [deriv_const_mul κ hdiff]
  exact qgd_pde_identity α κ x t

/-- Specialization of the QGD PDE identity at $\alpha = 1, \kappa = 1$ (`main26.tex:574`):
the forcing equals $4 \pi^2 u(x, t)$. -/
theorem qgd_pde_unit_params (x t : ℝ) :
    deriv (fun s ↦ qgdSol x s) t + 1 * deriv (fun s ↦ deriv (fun r ↦ qgdSol x r) s) t -
        1 * deriv (fun y ↦ deriv (fun z ↦ qgdSol z t) y) x =
      4 * Real.pi ^ 2 * qgdSol x t := by
  have h := qgd_pde_identity 1 1 x t
  linarith

/-- Non-vanishing of `qgdSol` at the interior spatial point `x = 1 / 4` for every `t`. -/
theorem qgdSol_quarter_ne_zero (t : ℝ) : qgdSol (1 / 4) t ≠ 0 := by
  rw [qgdSol_def]
  have harg : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
  rw [harg, Real.sin_pi_div_two, one_mul]
  exact (Real.exp_pos (-t)).ne'

/-- General identifiability of $\alpha$ in `qgdOp` at any point where $u_{tt}(x, t) \ne 0$. -/
theorem qgdOp_alpha_identifiable {α₁ α₂ κ x t f : ℝ} {u : ℝ → ℝ → ℝ}
    (hutt : deriv (fun s ↦ deriv (fun r ↦ u x r) s) t ≠ 0)
    (h₁ : qgdOp α₁ κ u x t = f) (h₂ : qgdOp α₂ κ u x t = f) : α₁ = α₂ := by
  rw [qgdOp_def] at h₁ h₂
  have hdiff : (α₁ - α₂) * deriv (fun s ↦ deriv (fun r ↦ u x r) s) t = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with h | h
  · linarith
  · exact absurd h hutt

/-- Inverse identifiability of $\alpha$ in Experiment 4 (`main26.tex:627-684`):
matching the QGD PDE for `qgdSol` at any point `(x, t)` where `qgdSol x t ≠ 0` uniquely
determines $\alpha$. -/
theorem qgd_alpha_identifiable {α₁ α₂ κ x t f : ℝ} (hne : qgdSol x t ≠ 0)
    (h₁ : qgdOp α₁ κ qgdSol x t = f) (h₂ : qgdOp α₂ κ qgdSol x t = f) : α₁ = α₂ :=
  qgdOp_alpha_identifiable (by rw [deriv2_qgdSol_time]; exact hne) h₁ h₂

end Experiments3And4

section Experiment2

/-- Exact analytical solution $u(x) = \exp(-x^2 / 0.5)$ for the 1D nonlinear inverse elliptic
PDE in Experiment 2 (`main26.tex:693`). -/
def nonlinSol (x : ℝ) : ℝ := Real.exp (-x ^ 2 / 0.5)

/-- Definitional unfolding of `nonlinSol`. -/
theorem nonlinSol_def (x : ℝ) : nonlinSol x = Real.exp (-x ^ 2 / 0.5) := by rfl

/-- Simplified exponential form $u(x) = \exp(-2 x^2)$ for `nonlinSol`. -/
theorem nonlinSol_eq_exp_neg_two_mul_sq (x : ℝ) :
    nonlinSol x = Real.exp (-2 * x ^ 2) := by
  rw [nonlinSol_def]
  congr 1
  ring

/-- Left Dirichlet boundary value $u(-1) = e^{-2}$ on $\Omega = [-1, 1]$
(`main26.tex:689-692`). -/
theorem nonlinSol_boundary_left : nonlinSol (-1) = Real.exp (-2) := by
  rw [nonlinSol_eq_exp_neg_two_mul_sq]
  norm_num

/-- Right Dirichlet boundary value $u(1) = e^{-2}$ on $\Omega = [-1, 1]$
(`main26.tex:689-692`). -/
theorem nonlinSol_boundary_right : nonlinSol 1 = Real.exp (-2) := by
  rw [nonlinSol_eq_exp_neg_two_mul_sq]
  norm_num

/-- Constant Dirichlet boundary condition on $\partial [-1, 1] = \{-1, 1\}$. -/
theorem nonlinSol_boundary_eq {x : ℝ} (hx : x = -1 ∨ x = 1) :
    nonlinSol x = Real.exp (-2) := by
  rcases hx with rfl | rfl
  · exact nonlinSol_boundary_left
  · exact nonlinSol_boundary_right

/-- First derivative of `nonlinSol` (`HasDerivAt` form):
$u'(x) = -4 x \exp(-2 x^2)$. -/
theorem hasDerivAt_nonlinSol (x : ℝ) :
    HasDerivAt nonlinSol (-4 * x * Real.exp (-2 * x ^ 2)) x := by
  have heq : nonlinSol = fun y : ℝ ↦ Real.exp (-2 * y ^ 2) :=
    funext nonlinSol_eq_exp_neg_two_mul_sq
  rw [heq]
  have hpow : HasDerivAt (fun y : ℝ ↦ -2 * y ^ 2) (-2 * (2 * x)) x := by
    simpa using ((hasDerivAt_pow 2 x).const_mul (-2 : ℝ))
  convert hpow.exp using 1
  ring

/-- First derivative of `nonlinSol`: $u'(x) = -4 x \exp(-2 x^2)$. -/
theorem deriv_nonlinSol (x : ℝ) :
    deriv nonlinSol x = -4 * x * Real.exp (-2 * x ^ 2) :=
  (hasDerivAt_nonlinSol x).deriv

/-- Second derivative of `nonlinSol` (`HasDerivAt` form):
$u''(x) = (-4 + 16 x^2) \exp(-2 x^2)$. -/
theorem hasDerivAt_deriv_nonlinSol (x : ℝ) :
    HasDerivAt (deriv nonlinSol) ((-4 + 16 * x ^ 2) * Real.exp (-2 * x ^ 2)) x := by
  have h1 : deriv nonlinSol = fun y : ℝ ↦ -4 * y * Real.exp (-2 * y ^ 2) :=
    funext deriv_nonlinSol
  rw [h1]
  have hlin : HasDerivAt (fun y : ℝ ↦ -4 * y) (-4) x := by
    simpa using (hasDerivAt_id x).const_mul (-4 : ℝ)
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-2 * y ^ 2))
      (Real.exp (-2 * x ^ 2) * (-4 * x)) x := by
    have hpow : HasDerivAt (fun y : ℝ ↦ -2 * y ^ 2) (-4 * x) x := by
      have hp := (hasDerivAt_pow 2 x).const_mul (-2 : ℝ)
      convert hp using 1
      ring
    exact hpow.exp
  convert hlin.mul hexp using 1
  ring

/-- Second derivative of `nonlinSol`: $u''(x) = (-4 + 16 x^2) \exp(-2 x^2)$. -/
theorem deriv2_nonlinSol (x : ℝ) :
    deriv (fun y ↦ deriv nonlinSol y) x = (-4 + 16 * x ^ 2) * Real.exp (-2 * x ^ 2) :=
  (hasDerivAt_deriv_nonlinSol x).deriv

/-- 1D nonlinear elliptic differential operator
$\mathcal{N}_\alpha(u) = -u_{xx} + \alpha u^2$ (`main26.tex:689`). -/
def nonlinOp (α : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (fun y ↦ deriv u y) x + α * (u x) ^ 2

/-- Definitional unfolding of `nonlinOp`. -/
theorem nonlinOp_def (α : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nonlinOp α u x = -deriv (fun y ↦ deriv u y) x + α * (u x) ^ 2 := by rfl

/-- Exact 1D nonlinear elliptic PDE identity (`main26.tex:689, 693`):
$-u''(x) + \alpha u(x)^2 = (4 - 16 x^2) \exp(-2 x^2) + \alpha \exp(-4 x^2)$. -/
theorem nonlin_pde_identity (α x : ℝ) :
    -deriv (fun y ↦ deriv nonlinSol y) x + α * (nonlinSol x) ^ 2 =
      (4 - 16 * x ^ 2) * Real.exp (-2 * x ^ 2) + α * Real.exp (-4 * x ^ 2) := by
  rw [deriv2_nonlinSol, nonlinSol_eq_exp_neg_two_mul_sq]
  have hsq : (Real.exp (-2 * x ^ 2)) ^ 2 = Real.exp (-4 * x ^ 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hsq]
  ring

/-- Specialization of the nonlinear elliptic PDE at the true inverse parameter $\alpha = 0.7$
(`main26.tex:693`). -/
theorem nonlin_pde_true_alpha (x : ℝ) :
    -deriv (fun y ↦ deriv nonlinSol y) x + 0.7 * (nonlinSol x) ^ 2 =
      (4 - 16 * x ^ 2) * Real.exp (-2 * x ^ 2) + 0.7 * Real.exp (-4 * x ^ 2) :=
  nonlin_pde_identity 0.7 x

/-- General identifiability of $\alpha$ in `nonlinOp` at any point where $u(x) \ne 0$. -/
theorem nonlinOp_alpha_identifiable {α₁ α₂ x f : ℝ} {u : ℝ → ℝ} (hu : u x ≠ 0)
    (h₁ : nonlinOp α₁ u x = f) (h₂ : nonlinOp α₂ u x = f) : α₁ = α₂ := by
  rw [nonlinOp_def] at h₁ h₂
  have hsq : (u x) ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hdiff : (α₁ - α₂) * (u x) ^ 2 = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with h | h
  · linarith
  · exact absurd h hsq

/-- Inverse identifiability of $\alpha$ in Experiment 2 (`main26.tex:689-694`):
since `nonlinSol x > 0` everywhere, matching the PDE for `nonlinSol` at any point
$x \in \mathbb{R}$ uniquely determines $\alpha$. -/
theorem nonlin_alpha_identifiable {α₁ α₂ x f : ℝ}
    (h₁ : nonlinOp α₁ nonlinSol x = f) (h₂ : nonlinOp α₂ nonlinSol x = f) : α₁ = α₂ :=
  nonlinOp_alpha_identifiable
    (by rw [nonlinSol_eq_exp_neg_two_mul_sq]; exact (Real.exp_pos _).ne') h₁ h₂

end Experiment2

end

end

end Papers.arxiv_2107_06330
