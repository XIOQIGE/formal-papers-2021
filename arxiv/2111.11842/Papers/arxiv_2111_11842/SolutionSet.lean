module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrik Lundström, "A short noncomplex proof
   for the solution set of homogeneous second order linear differential equations with constant
   coefficients", arXiv:2111.11842 (v2), https://arxiv.org/abs/2111.11842. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LinearScalar

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Noncomplex Characterization of Solutions to Second-Order Constant-Coefficient Linear ODEs

Formalization of Patrik Lundström, *"A short noncomplex proof for the solution set of homogeneous
second order linear differential equations with constant coefficients"* (`arXiv:2111.11842v2`).

Using only real calculus (without complex numbers), this module classifies all global $C^2$
solutions $y : \mathbb{R} \to \mathbb{R}$ of the homogeneous constant-coefficient differential
equation $y'' + a y' + b y = 0$ for arbitrary $a, b \in \mathbb{R}$, represented via
`ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ a) (fun _ ↦ b) 0 y`.

## Main declarations

* `Papers.arxiv_2111_11842.alpha`, `Papers.arxiv_2111_11842.beta`: characteristic parameters
  $\alpha = a / 2$ and $\beta = \sqrt{\lvert a^2 / 4 - b \rvert}$.
* `Papers.arxiv_2111_11842.hyperbolicSol`, `Papers.arxiv_2111_11842.repeatedSol`,
  `Papers.arxiv_2111_11842.trigonometricSol`: the three real two-parameter solution families for
  $a^2 / 4 > b$, $a^2 / 4 = b$, and $a^2 / 4 < b$.
* `Papers.arxiv_2111_11842.rescaledFun`, `Papers.arxiv_2111_11842.deriv_rescaledFun`,
  `Papers.arxiv_2111_11842.iteratedDeriv_two_rescaledFun`: Lundström's exponential rescaling
  $z(x) = e^{\alpha x} y(x)$ and its first two derivatives.
* `Papers.arxiv_2111_11842.hyperbolicInvariant₁`,
  `Papers.arxiv_2111_11842.hyperbolicInvariant₂`,
  `Papers.arxiv_2111_11842.trigonometricInvariant₁`,
  `Papers.arxiv_2111_11842.trigonometricInvariant₂`: Dobos's real integrating-factor invariants
  for $z'' - \beta^2 z = 0$ and $z'' + \beta^2 z = 0$.
* `Papers.arxiv_2111_11842.solution_iff`, `Papers.arxiv_2111_11842.contDiff_and_ode_iff`,
  `Papers.arxiv_2111_11842.mem_secondOrderHomSolSubmodule_iff`: complete real classification of
  all solutions to $y'' + a y' + b y = 0$.

## Source correspondence

`main.tex` (`arXiv:2111.11842v2`):
* Unlabelled main theorem (`main.tex:118-132`) and its three-case real proof (`main.tex:143-204`):
  formalized by `solution_iff` (and casewise by `solution_iff_hyperbolic`,
  `solution_iff_repeated`, `solution_iff_trigonometric`).
-/

public section

open scoped ContDiff

namespace Papers.arxiv_2111_11842

/-! ### Private Real Calculus Helpers -/

private lemma hasDerivAt_exp_const_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) (c * Real.exp (c * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul c
  simpa only [mul_comm (Real.exp _)] using hlin.exp

private lemma contDiff_exp_const_mul (c : ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (fun t : ℝ ↦ Real.exp (c * t)) :=
  (contDiff_id.const_smul c).exp

private lemma hasDerivAt_cosh_const_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cosh (c * t)) (c * Real.sinh (c * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul c
  simpa only [mul_comm (Real.sinh _)] using hlin.cosh

private lemma hasDerivAt_sinh_const_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sinh (c * t)) (c * Real.cosh (c * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul c
  simpa only [mul_comm (Real.cosh _)] using hlin.sinh

private lemma hasDerivAt_cos_const_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (c * t)) (-c * Real.sin (c * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul c
  have hcos := hlin.cos
  convert hcos using 1
  ring

private lemma hasDerivAt_sin_const_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (c * t)) (c * Real.cos (c * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul c
  simpa only [mul_comm (Real.cos _)] using hlin.sin

private lemma contDiff_two_of_hasDerivAt_twice {f f' f'' : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hf' : ∀ x : ℝ, HasDerivAt f' (f'' x) x)
    (hf'' : Continuous f'') :
    ContDiff ℝ 2 f := by
  have hdiff_f : Differentiable ℝ f := fun x ↦ (hf x).differentiableAt
  have hderiv_f : deriv f = f' := funext fun x ↦ (hf x).deriv
  have hdiff_f' : Differentiable ℝ f' := fun x ↦ (hf' x).differentiableAt
  have hderiv_f' : deriv f' = f'' := funext fun x ↦ (hf' x).deriv
  have hcd0 : ContDiff ℝ (0 : ℕ∞ω) (deriv f') := contDiff_zero.mpr (hderiv_f' ▸ hf'')
  have hcd1 : ContDiff ℝ (1 : ℕ∞ω) f' := by
    have h1 : ContDiff ℝ ((0 : ℕ∞ω) + 1) f' :=
      contDiff_succ_iff_deriv.mpr ⟨hdiff_f', fun h ↦ by simp at h, hcd0⟩
    simpa using h1
  have hcd2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) f :=
    contDiff_succ_iff_deriv.mpr ⟨hdiff_f, fun h ↦ by norm_num at h, hderiv_f ▸ hcd1⟩
  have htwo : ((1 : ℕ∞ω) + 1) = (2 : ℕ∞ω) := by norm_num
  rwa [htwo] at hcd2

private lemma deriv_of_contDiff_two {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y) (x : ℝ) :
    HasDerivAt y (deriv y x) x := by
  have hy1 : ContDiff ℝ 1 y := hy.of_le (by norm_num)
  exact (hy1.differentiable one_ne_zero x).hasDerivAt

private lemma second_deriv_of_contDiff_two {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y) (x : ℝ) :
    HasDerivAt (deriv y) (iteratedDeriv 2 y x) x := by
  have hy_succ : ContDiff ℝ ((1 : ℕ∞ω) + 1) y := by norm_num; exact hy
  have hdy1 : ContDiff ℝ 1 (deriv y) := (contDiff_succ_iff_deriv.mp hy_succ).2.2
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hdy1.differentiable one_ne_zero x).hasDerivAt

/-! ### 1. Characteristic Parameters and Candidate Solution Families -/

/-- The exponential damping/growth parameter $\alpha = a / 2$ for $y'' + a y' + b y = 0$. -/
@[expose] noncomputable def alpha (a : ℝ) : ℝ := a / 2

/-- Pointwise evaluation of `alpha`. -/
@[simp, grind =] theorem alpha_apply (a : ℝ) : alpha a = a / 2 := rfl

/-- The frequency/rate parameter $\beta = \sqrt{\lvert a^2 / 4 - b \rvert}$ for
$y'' + a y' + b y = 0$. -/
@[expose] noncomputable def beta (a b : ℝ) : ℝ := Real.sqrt |a ^ 2 / 4 - b|

/-- Pointwise evaluation of `beta`. -/
@[simp, grind =] theorem beta_apply (a b : ℝ) : beta a b = Real.sqrt |a ^ 2 / 4 - b| := rfl

/-- When $a^2 / 4 > b$, $\beta = \sqrt{\lvert a^2 / 4 - b \rvert}$ is strictly positive. -/
theorem beta_pos_of_gt {a b : ℝ} (h : a ^ 2 / 4 > b) : 0 < beta a b := by
  rw [beta_apply, Real.sqrt_pos, abs_pos]
  linarith

/-- When $a^2 / 4 > b$, $\beta^2 = a^2 / 4 - b$. -/
theorem beta_sq_of_gt {a b : ℝ} (h : a ^ 2 / 4 > b) : beta a b ^ 2 = a ^ 2 / 4 - b := by
  have hnonneg : 0 ≤ a ^ 2 / 4 - b := by linarith
  rw [beta_apply, abs_of_nonneg hnonneg, Real.sq_sqrt hnonneg]

/-- When $a^2 / 4 < b$, $\beta = \sqrt{\lvert a^2 / 4 - b \rvert}$ is strictly positive. -/
theorem beta_pos_of_lt {a b : ℝ} (h : a ^ 2 / 4 < b) : 0 < beta a b := by
  rw [beta_apply, Real.sqrt_pos, abs_pos]
  linarith

/-- When $a^2 / 4 < b$, $\beta^2 = b - a^2 / 4$. -/
theorem beta_sq_of_lt {a b : ℝ} (h : a ^ 2 / 4 < b) : beta a b ^ 2 = b - a ^ 2 / 4 := by
  have hneg : a ^ 2 / 4 - b < 0 := by linarith
  have hnonneg : 0 ≤ b - a ^ 2 / 4 := by linarith
  rw [beta_apply, abs_of_neg hneg, neg_sub, Real.sq_sqrt hnonneg]

/-- Candidate solution family in the distinct-real-roots regime $a^2 / 4 > b$:
$y(x) = e^{-\alpha x}(C_1 \cosh(\beta x) + C_2 \sinh(\beta x))$. -/
@[expose] noncomputable def hyperbolicSol (a b C₁ C₂ x : ℝ) : ℝ :=
  Real.exp (-alpha a * x) * (C₁ * Real.cosh (beta a b * x) + C₂ * Real.sinh (beta a b * x))

/-- Pointwise evaluation of `hyperbolicSol`. -/
@[simp, grind =] theorem hyperbolicSol_apply (a b C₁ C₂ x : ℝ) :
    hyperbolicSol a b C₁ C₂ x =
      Real.exp (-alpha a * x) * (C₁ * Real.cosh (beta a b * x) + C₂ * Real.sinh (beta a b * x)) :=
  rfl

/-- Candidate solution family in the repeated-root regime $a^2 / 4 = b$:
$y(x) = e^{-\alpha x}(C_1 x + C_2)$. -/
@[expose] noncomputable def repeatedSol (a C₁ C₂ x : ℝ) : ℝ :=
  Real.exp (-alpha a * x) * (C₁ * x + C₂)

/-- Pointwise evaluation of `repeatedSol`. -/
@[simp, grind =] theorem repeatedSol_apply (a C₁ C₂ x : ℝ) :
    repeatedSol a C₁ C₂ x = Real.exp (-alpha a * x) * (C₁ * x + C₂) := rfl

/-- Candidate solution family in the oscillatory regime $a^2 / 4 < b$:
$y(x) = e^{-\alpha x}(C_1 \cos(\beta x) + C_2 \sin(\beta x))$. -/
@[expose] noncomputable def trigonometricSol (a b C₁ C₂ x : ℝ) : ℝ :=
  Real.exp (-alpha a * x) * (C₁ * Real.cos (beta a b * x) + C₂ * Real.sin (beta a b * x))

/-- Pointwise evaluation of `trigonometricSol`. -/
@[simp, grind =] theorem trigonometricSol_apply (a b C₁ C₂ x : ℝ) :
    trigonometricSol a b C₁ C₂ x =
      Real.exp (-alpha a * x) * (C₁ * Real.cos (beta a b * x) + C₂ * Real.sin (beta a b * x)) :=
  rfl

/-! ### 2. Forward Verification of the Three Solution Families -/

/-- Forward verification in regime (1): for $a^2 / 4 > b$ and any $C_1, C_2 \in \mathbb{R}$,
`hyperbolicSol a b C₁ C₂` is a global $C^2$ solution of $y'' + a y' + b y = 0$. -/
theorem isSecondOrderLinearSol_hyperbolicSol {a b : ℝ} (h : a ^ 2 / 4 > b) (C₁ C₂ : ℝ) :
    ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ a) (fun _ ↦ b) 0
      (hyperbolicSol a b C₁ C₂) := by
  let α := alpha a
  let β := beta a b
  let g : ℝ → ℝ := fun x ↦ C₁ * Real.cosh (β * x) + C₂ * Real.sinh (β * x)
  let g' : ℝ → ℝ := fun x ↦ C₁ * β * Real.sinh (β * x) + C₂ * β * Real.cosh (β * x)
  let g'' : ℝ → ℝ := fun x ↦ β ^ 2 * g x
  have hg : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x ↦ by
    have h1 := (hasDerivAt_cosh_const_mul β x).const_mul C₁
    have h2 := (hasDerivAt_sinh_const_mul β x).const_mul C₂
    exact (h1.add h2).congr_deriv (by dsimp only [g']; ring)
  have hg' : ∀ x : ℝ, HasDerivAt g' (g'' x) x := fun x ↦ by
    have h1 := (hasDerivAt_sinh_const_mul β x).const_mul (C₁ * β)
    have h2 := (hasDerivAt_cosh_const_mul β x).const_mul (C₂ * β)
    exact (h1.add h2).congr_deriv (by dsimp only [g'', g]; ring)
  let y' : ℝ → ℝ := fun x ↦ Real.exp (-α * x) * (-α * g x + g' x)
  let y'' : ℝ → ℝ := fun x ↦ Real.exp (-α * x) * (α ^ 2 * g x - 2 * α * g' x + g'' x)
  have hy_deriv : ∀ x : ℝ, HasDerivAt (hyperbolicSol a b C₁ C₂) (y' x) x := fun x ↦ by
    have hprod := (hasDerivAt_exp_const_mul (-α) x).mul (hg x)
    exact hprod.congr_deriv (by dsimp only [y']; ring)
  have hy'_deriv : ∀ x : ℝ, HasDerivAt y' (y'' x) x := fun x ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -α * g t + g' t) (-α * g' x + g'' x) x :=
      ((hg x).const_mul (-α)).add (hg' x)
    have hprod := (hasDerivAt_exp_const_mul (-α) x).mul hlin
    exact hprod.congr_deriv (by dsimp only [y'']; ring)
  have hy''_cont : Continuous y'' := by
    have hcont_g : Continuous g :=
      (continuous_const.mul (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).add
        (continuous_const.mul (Real.continuous_sinh.comp (continuous_const.mul continuous_id)))
    have hcont_g' : Continuous g' :=
      (continuous_const.mul (Real.continuous_sinh.comp (continuous_const.mul continuous_id))).add
        (continuous_const.mul (Real.continuous_cosh.comp (continuous_const.mul continuous_id)))
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (((continuous_const.mul hcont_g).sub (continuous_const.mul hcont_g')).add
        (continuous_const.mul hcont_g))
  refine ⟨contDiff_two_of_hasDerivAt_twice hy_deriv hy'_deriv hy''_cont, fun x ↦ ?_⟩
  have hd1 : deriv (hyperbolicSol a b C₁ C₂) x = y' x := (hy_deriv x).deriv
  have hd2 : iteratedDeriv 2 (hyperbolicSol a b C₁ C₂) x = y'' x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (hyperbolicSol a b C₁ C₂) = y' from
      funext fun t ↦ (hy_deriv t).deriv]
    exact (hy'_deriv x).deriv
  have hβ2 : β ^ 2 = a ^ 2 / 4 - b := beta_sq_of_gt h
  simp only [ODE.secondOrderLinearOp_apply, Pi.zero_apply, one_mul, hd1, hd2, hyperbolicSol_apply]
  change y'' x + a * y' x + b * (Real.exp (-α * x) * g x) = 0
  dsimp only [y'', y', g'', g, α]
  rw [hβ2, alpha_apply]
  ring

/-- Forward verification in regime (2): for $a^2 / 4 = b$ and any $C_1, C_2 \in \mathbb{R}$,
`repeatedSol a C₁ C₂` is a global $C^2$ solution of $y'' + a y' + b y = 0$. -/
theorem isSecondOrderLinearSol_repeatedSol {a b : ℝ} (h : a ^ 2 / 4 = b) (C₁ C₂ : ℝ) :
    ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ a) (fun _ ↦ b) 0
      (repeatedSol a C₁ C₂) := by
  let α := alpha a
  let g : ℝ → ℝ := fun x ↦ C₁ * x + C₂
  have hg : ∀ x : ℝ, HasDerivAt g C₁ x := fun x ↦ by
    simpa only [mul_one, add_zero] using ((hasDerivAt_id' x).const_mul C₁).add_const C₂
  let y' : ℝ → ℝ := fun x ↦ Real.exp (-α * x) * (-α * g x + C₁)
  let y'' : ℝ → ℝ := fun x ↦ Real.exp (-α * x) * (α ^ 2 * g x - 2 * α * C₁)
  have hy_deriv : ∀ x : ℝ, HasDerivAt (repeatedSol a C₁ C₂) (y' x) x := fun x ↦ by
    have hprod := (hasDerivAt_exp_const_mul (-α) x).mul (hg x)
    exact hprod.congr_deriv (by dsimp only [y']; ring)
  have hy'_deriv : ∀ x : ℝ, HasDerivAt y' (y'' x) x := fun x ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -α * g t + C₁) (-α * C₁) x :=
      ((hg x).const_mul (-α)).add_const C₁
    have hprod := (hasDerivAt_exp_const_mul (-α) x).mul hlin
    exact hprod.congr_deriv (by dsimp only [y'']; ring)
  have hy''_cont : Continuous y'' := by
    have hcont_g : Continuous g := (continuous_const.mul continuous_id).add continuous_const
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_const.mul hcont_g).sub continuous_const)
  refine ⟨contDiff_two_of_hasDerivAt_twice hy_deriv hy'_deriv hy''_cont, fun x ↦ ?_⟩
  have hd1 : deriv (repeatedSol a C₁ C₂) x = y' x := (hy_deriv x).deriv
  have hd2 : iteratedDeriv 2 (repeatedSol a C₁ C₂) x = y'' x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (repeatedSol a C₁ C₂) = y' from
      funext fun t ↦ (hy_deriv t).deriv]
    exact (hy'_deriv x).deriv
  simp only [ODE.secondOrderLinearOp_apply, Pi.zero_apply, one_mul, hd1, hd2, repeatedSol_apply]
  change y'' x + a * y' x + b * (Real.exp (-α * x) * g x) = 0
  dsimp only [y'', y', g, α]
  rw [← h, alpha_apply]
  ring

/-- Forward verification in regime (3): for $a^2 / 4 < b$ and any $C_1, C_2 \in \mathbb{R}$,
`trigonometricSol a b C₁ C₂` is a global $C^2$ solution of $y'' + a y' + b y = 0$. -/
theorem isSecondOrderLinearSol_trigonometricSol {a b : ℝ} (h : a ^ 2 / 4 < b) (C₁ C₂ : ℝ) :
    ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ a) (fun _ ↦ b) 0
      (trigonometricSol a b C₁ C₂) := by
  let α := alpha a
  let β := beta a b
  let g : ℝ → ℝ := fun x ↦ C₁ * Real.cos (β * x) + C₂ * Real.sin (β * x)
  let g' : ℝ → ℝ := fun x ↦ -C₁ * β * Real.sin (β * x) + C₂ * β * Real.cos (β * x)
  let g'' : ℝ → ℝ := fun x ↦ -(β ^ 2) * g x
  have hg : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x ↦ by
    have h1 := (hasDerivAt_cos_const_mul β x).const_mul C₁
    have h2 := (hasDerivAt_sin_const_mul β x).const_mul C₂
    exact (h1.add h2).congr_deriv (by dsimp only [g']; ring)
  have hg' : ∀ x : ℝ, HasDerivAt g' (g'' x) x := fun x ↦ by
    have h1 := (hasDerivAt_sin_const_mul β x).const_mul (-C₁ * β)
    have h2 := (hasDerivAt_cos_const_mul β x).const_mul (C₂ * β)
    exact (h1.add h2).congr_deriv (by dsimp only [g'', g]; ring)
  let y' : ℝ → ℝ := fun x ↦ Real.exp (-α * x) * (-α * g x + g' x)
  let y'' : ℝ → ℝ := fun x ↦ Real.exp (-α * x) * (α ^ 2 * g x - 2 * α * g' x + g'' x)
  have hy_deriv : ∀ x : ℝ, HasDerivAt (trigonometricSol a b C₁ C₂) (y' x) x := fun x ↦ by
    have hprod := (hasDerivAt_exp_const_mul (-α) x).mul (hg x)
    exact hprod.congr_deriv (by dsimp only [y']; ring)
  have hy'_deriv : ∀ x : ℝ, HasDerivAt y' (y'' x) x := fun x ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -α * g t + g' t) (-α * g' x + g'' x) x :=
      ((hg x).const_mul (-α)).add (hg' x)
    have hprod := (hasDerivAt_exp_const_mul (-α) x).mul hlin
    exact hprod.congr_deriv (by dsimp only [y'']; ring)
  have hy''_cont : Continuous y'' := by
    have hcont_g : Continuous g :=
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    have hcont_g' : Continuous g' :=
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).add
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (((continuous_const.mul hcont_g).sub (continuous_const.mul hcont_g')).add
        (continuous_const.mul hcont_g))
  refine ⟨contDiff_two_of_hasDerivAt_twice hy_deriv hy'_deriv hy''_cont, fun x ↦ ?_⟩
  have hd1 : deriv (trigonometricSol a b C₁ C₂) x = y' x := (hy_deriv x).deriv
  have hd2 : iteratedDeriv 2 (trigonometricSol a b C₁ C₂) x = y'' x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (trigonometricSol a b C₁ C₂) = y' from
      funext fun t ↦ (hy_deriv t).deriv]
    exact (hy'_deriv x).deriv
  have hβ2 : β ^ 2 = b - a ^ 2 / 4 := beta_sq_of_lt h
  simp only [ODE.secondOrderLinearOp_apply, Pi.zero_apply, one_mul, hd1, hd2,
    trigonometricSol_apply]
  change y'' x + a * y' x + b * (Real.exp (-α * x) * g x) = 0
  dsimp only [y'', y', g'', g, α]
  rw [hβ2, alpha_apply]
  ring

/-! ### 3. Lundström's Exponential Rescaling $z(x) = e^{\alpha x} y(x)$ -/

/-- Lundström's exponentially rescaled function $z(x) = e^{\alpha x} y(x)$ with $\alpha = a / 2$. -/
@[expose] noncomputable def rescaledFun (a : ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (alpha a * x) * y x

/-- Pointwise evaluation of `rescaledFun`. -/
@[simp, grind =] theorem rescaledFun_apply (a : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    rescaledFun a y x = Real.exp (alpha a * x) * y x := rfl

/-- Recovering $y(x)$ from $z(x) = e^{\alpha x} y(x)$ via $y(x) = e^{-\alpha x} z(x)$. -/
theorem eq_exp_neg_alpha_mul_rescaledFun (a : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    y x = Real.exp (-alpha a * x) * rescaledFun a y x := by
  rw [rescaledFun_apply, ← mul_assoc, ← Real.exp_add]
  have hzero : -alpha a * x + alpha a * x = 0 := by ring
  rw [hzero, Real.exp_zero, one_mul]

/-- Smoothness preservation: if $y$ is $C^2$ on $\mathbb{R}$, then $z(x) = e^{\alpha x} y(x)$ is
$C^2$ on $\mathbb{R}$. -/
theorem contDiff_two_rescaledFun (a : ℝ) {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y) :
    ContDiff ℝ 2 (rescaledFun a y) :=
  (contDiff_exp_const_mul (alpha a)).mul hy

/-- First derivative of $z(x) = e^{\alpha x} y(x)$:
$z'(x) = \alpha z(x) + e^{\alpha x} y'(x)$. -/
theorem hasDerivAt_rescaledFun (a : ℝ) {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y) (x : ℝ) :
    HasDerivAt (rescaledFun a y)
      (alpha a * rescaledFun a y x + Real.exp (alpha a * x) * deriv y x) x := by
  have hprod := (hasDerivAt_exp_const_mul (alpha a) x).mul (deriv_of_contDiff_two hy x)
  exact hprod.congr_deriv (by rw [rescaledFun_apply]; ring)

/-- Pointwise formula for the first derivative of $z(x) = e^{\alpha x} y(x)$. -/
theorem deriv_rescaledFun (a : ℝ) {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y) (x : ℝ) :
    deriv (rescaledFun a y) x =
      alpha a * rescaledFun a y x + Real.exp (alpha a * x) * deriv y x :=
  (hasDerivAt_rescaledFun a hy x).deriv

/-- Second derivative of $z(x) = e^{\alpha x} y(x)$:
$z''(x) = e^{\alpha x} ((a^2 / 4) y(x) + a y'(x) + y''(x))$. -/
theorem iteratedDeriv_two_rescaledFun (a : ℝ) {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y) (x : ℝ) :
    iteratedDeriv 2 (rescaledFun a y) x =
      Real.exp (alpha a * x) * ((a ^ 2 / 4) * y x + a * deriv y x + iteratedDeriv 2 y x) := by
  have hderiv_eq : deriv (rescaledFun a y) =
      fun t : ℝ ↦ alpha a * rescaledFun a y t + Real.exp (alpha a * t) * deriv y t :=
    funext fun t ↦ deriv_rescaledFun a hy t
  have h1 := (hasDerivAt_rescaledFun a hy x).const_mul (alpha a)
  have h2 := (hasDerivAt_exp_const_mul (alpha a) x).mul (second_deriv_of_contDiff_two hy x)
  have hsum := h1.add h2
  have hfn : ((fun t ↦ alpha a * rescaledFun a y t) +
      (fun t ↦ Real.exp (alpha a * t)) * deriv y) =
      fun t : ℝ ↦ alpha a * rescaledFun a y t + Real.exp (alpha a * t) * deriv y t := rfl
  rw [hfn] at hsum
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq, hsum.deriv, rescaledFun_apply, alpha_apply]
  ring

/-- In regime (1) ($a^2 / 4 > b$), any solution $y$ of $y'' + a y' + b y = 0$ has rescaling
$z(x) = e^{\alpha x} y(x)$ satisfying $z''(x) - \beta^2 z(x) = 0$. -/
theorem rescaled_ode_hyperbolic {a b : ℝ} (h : a ^ 2 / 4 > b) {y : ℝ → ℝ}
    (hsol : ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ a) (fun _ ↦ b) 0 y) (x : ℝ) :
    iteratedDeriv 2 (rescaledFun a y) x - beta a b ^ 2 * rescaledFun a y x = 0 := by
  have hode : iteratedDeriv 2 y x + a * deriv y x + b * y x = 0 := by
    simpa only [ODE.secondOrderLinearOp_apply, Pi.zero_apply, one_mul] using hsol.2 x
  rw [iteratedDeriv_two_rescaledFun a hsol.1 x, beta_sq_of_gt h, rescaledFun_apply]
  have hfactor :
      Real.exp (alpha a * x) * ((a ^ 2 / 4) * y x + a * deriv y x + iteratedDeriv 2 y x) -
        (a ^ 2 / 4 - b) * (Real.exp (alpha a * x) * y x) =
        Real.exp (alpha a * x) * (iteratedDeriv 2 y x + a * deriv y x + b * y x) := by ring
  rw [hfactor, hode, mul_zero]

/-- In regime (2) ($a^2 / 4 = b$), any solution $y$ of $y'' + a y' + b y = 0$ has rescaling
$z(x) = e^{\alpha x} y(x)$ satisfying $z''(x) = 0$. -/
theorem rescaled_ode_repeated {a b : ℝ} (h : a ^ 2 / 4 = b) {y : ℝ → ℝ}
    (hsol : ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ a) (fun _ ↦ b) 0 y) (x : ℝ) :
    iteratedDeriv 2 (rescaledFun a y) x = 0 := by
  have hode : iteratedDeriv 2 y x + a * deriv y x + b * y x = 0 := by
    simpa only [ODE.secondOrderLinearOp_apply, Pi.zero_apply, one_mul] using hsol.2 x
  rw [iteratedDeriv_two_rescaledFun a hsol.1 x, h]
  have hrearr : b * y x + a * deriv y x + iteratedDeriv 2 y x =
      iteratedDeriv 2 y x + a * deriv y x + b * y x := by ring
  rw [hrearr, hode, mul_zero]

/-- In regime (3) ($a^2 / 4 < b$), any solution $y$ of $y'' + a y' + b y = 0$ has rescaling
$z(x) = e^{\alpha x} y(x)$ satisfying $z''(x) + \beta^2 z(x) = 0$. -/
theorem rescaled_ode_trigonometric {a b : ℝ} (h : a ^ 2 / 4 < b) {y : ℝ → ℝ}
    (hsol : ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ a) (fun _ ↦ b) 0 y) (x : ℝ) :
    iteratedDeriv 2 (rescaledFun a y) x + beta a b ^ 2 * rescaledFun a y x = 0 := by
  have hode : iteratedDeriv 2 y x + a * deriv y x + b * y x = 0 := by
    simpa only [ODE.secondOrderLinearOp_apply, Pi.zero_apply, one_mul] using hsol.2 x
  rw [iteratedDeriv_two_rescaledFun a hsol.1 x, beta_sq_of_lt h, rescaledFun_apply]
  have hfactor :
      Real.exp (alpha a * x) * ((a ^ 2 / 4) * y x + a * deriv y x + iteratedDeriv 2 y x) +
        (b - a ^ 2 / 4) * (Real.exp (alpha a * x) * y x) =
        Real.exp (alpha a * x) * (iteratedDeriv 2 y x + a * deriv y x + b * y x) := by ring
  rw [hfactor, hode, mul_zero]

/-! ### 4. Dobos's Real Integrating-Factor Invariants and Case Classifications -/

/-- First hyperbolic integrating-factor invariant of Dobos:
$I_1^{\mathrm{hyp}}(z)(x) = -z(x) \sinh(\beta x) + z'(x) \cosh(\beta x) / \beta$. -/
@[expose] noncomputable def hyperbolicInvariant₁ (β : ℝ) (z : ℝ → ℝ) (x : ℝ) : ℝ :=
  -z x * Real.sinh (β * x) + deriv z x * Real.cosh (β * x) / β

/-- Pointwise evaluation of `hyperbolicInvariant₁`. -/
@[simp, grind =] theorem hyperbolicInvariant₁_apply (β : ℝ) (z : ℝ → ℝ) (x : ℝ) :
    hyperbolicInvariant₁ β z x =
      -z x * Real.sinh (β * x) + deriv z x * Real.cosh (β * x) / β := rfl

/-- Second hyperbolic integrating-factor invariant of Dobos:
$I_2^{\mathrm{hyp}}(z)(x) = -z'(x) \sinh(\beta x) / \beta + z(x) \cosh(\beta x)$. -/
@[expose] noncomputable def hyperbolicInvariant₂ (β : ℝ) (z : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv z x * Real.sinh (β * x) / β + z x * Real.cosh (β * x)

/-- Pointwise evaluation of `hyperbolicInvariant₂`. -/
@[simp, grind =] theorem hyperbolicInvariant₂_apply (β : ℝ) (z : ℝ → ℝ) (x : ℝ) :
    hyperbolicInvariant₂ β z x =
      -deriv z x * Real.sinh (β * x) / β + z x * Real.cosh (β * x) := rfl

/-- Derivative of `hyperbolicInvariant₁ β z`: when $z$ is $C^2$ and $z''(x) - \beta^2 z(x) = 0$
with $\beta \ne 0$, $(I_1^{\mathrm{hyp}}(z))'(x) = 0$. -/
theorem hasDerivAt_hyperbolicInvariant₁ {β : ℝ} (hβ : β ≠ 0) {z : ℝ → ℝ} (hz : ContDiff ℝ 2 z)
    {x : ℝ} (hode : iteratedDeriv 2 z x - β ^ 2 * z x = 0) :
    HasDerivAt (hyperbolicInvariant₁ β z) 0 x := by
  have hz' := deriv_of_contDiff_two hz x
  have hz'' := second_deriv_of_contDiff_two hz x
  have h1 := hz'.neg.mul (hasDerivAt_sinh_const_mul β x)
  have h2 := (hz''.mul (hasDerivAt_cosh_const_mul β x)).div_const β
  have hsum := h1.add h2
  refine hsum.congr_deriv ?_
  simp only [Pi.neg_apply]
  have halg :
      (-deriv z x * Real.sinh (β * x) + -z x * (β * Real.cosh (β * x))) +
        (iteratedDeriv 2 z x * Real.cosh (β * x) + deriv z x * (β * Real.sinh (β * x))) / β =
        (iteratedDeriv 2 z x - β ^ 2 * z x) * (Real.cosh (β * x) / β) := by
    field_simp [hβ]
    ring
  rw [halg, hode, zero_mul]

/-- Derivative of `hyperbolicInvariant₂ β z`: when $z$ is $C^2$ and $z''(x) - \beta^2 z(x) = 0$
with $\beta \ne 0$, $(I_2^{\mathrm{hyp}}(z))'(x) = 0$. -/
theorem hasDerivAt_hyperbolicInvariant₂ {β : ℝ} (hβ : β ≠ 0) {z : ℝ → ℝ} (hz : ContDiff ℝ 2 z)
    {x : ℝ} (hode : iteratedDeriv 2 z x - β ^ 2 * z x = 0) :
    HasDerivAt (hyperbolicInvariant₂ β z) 0 x := by
  have hz' := deriv_of_contDiff_two hz x
  have hz'' := second_deriv_of_contDiff_two hz x
  have h1 := (hz''.neg.mul (hasDerivAt_sinh_const_mul β x)).div_const β
  have h2 := hz'.mul (hasDerivAt_cosh_const_mul β x)
  have hsum := h1.add h2
  refine hsum.congr_deriv ?_
  simp only [Pi.neg_apply]
  have halg :
      (-iteratedDeriv 2 z x * Real.sinh (β * x) + -deriv z x * (β * Real.cosh (β * x))) / β +
        (deriv z x * Real.cosh (β * x) + z x * (β * Real.sinh (β * x))) =
        -(iteratedDeriv 2 z x - β ^ 2 * z x) * (Real.sinh (β * x) / β) := by
    field_simp [hβ]
    ring
  rw [halg, hode, neg_zero, zero_mul]

/-- Algebraic recovery of $z(x)$ from the two hyperbolic invariants via
$\cosh^2(\beta x) - \sinh^2(\beta x) = 1$. -/
theorem hyperbolic_invariant_comb (β : ℝ) (z : ℝ → ℝ) (x : ℝ) :
    hyperbolicInvariant₂ β z x * Real.cosh (β * x) +
        hyperbolicInvariant₁ β z x * Real.sinh (β * x) = z x := by
  simp only [hyperbolicInvariant₁_apply, hyperbolicInvariant₂_apply]
  have hcomb :
      (-deriv z x * Real.sinh (β * x) / β + z x * Real.cosh (β * x)) * Real.cosh (β * x) +
        (-z x * Real.sinh (β * x) + deriv z x * Real.cosh (β * x) / β) * Real.sinh (β * x) =
        z x * (Real.cosh (β * x) ^ 2 - Real.sinh (β * x) ^ 2) := by ring
  rw [hcomb, Real.cosh_sq_sub_sinh_sq, mul_one]

/-- Complete classification in regime (1) ($a^2 / 4 > b$): $y$ is a global $C^2$ solution of
$y'' + a y' + b y = 0$ if and only if $y = \mathrm{hyperbolicSol}\, a\, b\, C_1\, C_2$ for some
$C_1, C_2 \in \mathbb{R}$. -/
theorem solution_iff_hyperbolic {a b : ℝ} (h : a ^ 2 / 4 > b) (y : ℝ → ℝ) :
    ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ a) (fun _ ↦ b) 0 y ↔
      ∃ C₁ C₂ : ℝ, y = hyperbolicSol a b C₁ C₂ := by
  constructor
  · intro hsol
    let β := beta a b
    have hβ : β ≠ 0 := (beta_pos_of_gt h).ne'
    let z := rescaledFun a y
    have hz_cd : ContDiff ℝ 2 z := contDiff_two_rescaledFun a hsol.1
    have hz_ode : ∀ x : ℝ, iteratedDeriv 2 z x - β ^ 2 * z x = 0 :=
      rescaled_ode_hyperbolic h hsol
    let I₁ := hyperbolicInvariant₁ β z
    let I₂ := hyperbolicInvariant₂ β z
    have hI₁_deriv : ∀ x : ℝ, HasDerivAt I₁ 0 x := fun x ↦
      hasDerivAt_hyperbolicInvariant₁ hβ hz_cd (hz_ode x)
    have hI₂_deriv : ∀ x : ℝ, HasDerivAt I₂ 0 x := fun x ↦
      hasDerivAt_hyperbolicInvariant₂ hβ hz_cd (hz_ode x)
    have hI₁_const : ∀ x : ℝ, I₁ x = I₁ 0 := fun x ↦
      is_const_of_deriv_eq_zero (fun t ↦ (hI₁_deriv t).differentiableAt)
        (fun t ↦ (hI₁_deriv t).deriv) x 0
    have hI₂_const : ∀ x : ℝ, I₂ x = I₂ 0 := fun x ↦
      is_const_of_deriv_eq_zero (fun t ↦ (hI₂_deriv t).differentiableAt)
        (fun t ↦ (hI₂_deriv t).deriv) x 0
    refine ⟨I₂ 0, I₁ 0, funext fun x ↦ ?_⟩
    have hz_eq : z x = I₂ 0 * Real.cosh (β * x) + I₁ 0 * Real.sinh (β * x) := by
      rw [← hI₂_const x, ← hI₁_const x]
      exact (hyperbolic_invariant_comb β z x).symm
    rw [eq_exp_neg_alpha_mul_rescaledFun a y x]
    change Real.exp (-alpha a * x) * z x = _
    rw [hz_eq, hyperbolicSol_apply]
  · rintro ⟨C₁, C₂, rfl⟩
    exact isSecondOrderLinearSol_hyperbolicSol h C₁ C₂

/-- Complete classification in regime (2) ($a^2 / 4 = b$): $y$ is a global $C^2$ solution of
$y'' + a y' + b y = 0$ if and only if $y = \mathrm{repeatedSol}\, a\, C_1\, C_2$ for some
$C_1, C_2 \in \mathbb{R}$. -/
theorem solution_iff_repeated {a b : ℝ} (h : a ^ 2 / 4 = b) (y : ℝ → ℝ) :
    ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ a) (fun _ ↦ b) 0 y ↔
      ∃ C₁ C₂ : ℝ, y = repeatedSol a C₁ C₂ := by
  constructor
  · intro hsol
    let z := rescaledFun a y
    have hz_cd : ContDiff ℝ 2 z := contDiff_two_rescaledFun a hsol.1
    have hz_ode : ∀ x : ℝ, iteratedDeriv 2 z x = 0 := rescaled_ode_repeated h hsol
    have hdz_deriv : ∀ x : ℝ, HasDerivAt (deriv z) 0 x := fun x ↦ by
      rw [← hz_ode x]
      exact second_deriv_of_contDiff_two hz_cd x
    have hdz_const : ∀ x : ℝ, deriv z x = deriv z 0 := fun x ↦
      is_const_of_deriv_eq_zero (fun t ↦ (hdz_deriv t).differentiableAt)
        (fun t ↦ (hdz_deriv t).deriv) x 0
    let w : ℝ → ℝ := fun x ↦ z x - deriv z 0 * x
    have hw_deriv : ∀ x : ℝ, HasDerivAt w 0 x := fun x ↦ by
      have h1 := deriv_of_contDiff_two hz_cd x
      have h2 := (hasDerivAt_id' x).const_mul (deriv z 0)
      exact (h1.sub h2).congr_deriv (by rw [hdz_const x]; ring)
    have hw_const : ∀ x : ℝ, w x = w 0 := fun x ↦
      is_const_of_deriv_eq_zero (fun t ↦ (hw_deriv t).differentiableAt)
        (fun t ↦ (hw_deriv t).deriv) x 0
    refine ⟨deriv z 0, z 0, funext fun x ↦ ?_⟩
    have hw0 : w 0 = z 0 := by simp [w]
    have hz_eq : z x = deriv z 0 * x + z 0 := by
      have hx := hw_const x
      rw [hw0] at hx
      dsimp only [w] at hx
      linarith
    rw [eq_exp_neg_alpha_mul_rescaledFun a y x]
    change Real.exp (-alpha a * x) * z x = _
    rw [hz_eq, repeatedSol_apply]
  · rintro ⟨C₁, C₂, rfl⟩
    exact isSecondOrderLinearSol_repeatedSol h C₁ C₂

/-- First trigonometric integrating-factor invariant of Dobos:
$I_1^{\mathrm{trig}}(z)(x) = z(x) \sin(\beta x) + z'(x) \cos(\beta x) / \beta$. -/
@[expose] noncomputable def trigonometricInvariant₁ (β : ℝ) (z : ℝ → ℝ) (x : ℝ) : ℝ :=
  z x * Real.sin (β * x) + deriv z x * Real.cos (β * x) / β

/-- Pointwise evaluation of `trigonometricInvariant₁`. -/
@[simp, grind =] theorem trigonometricInvariant₁_apply (β : ℝ) (z : ℝ → ℝ) (x : ℝ) :
    trigonometricInvariant₁ β z x =
      z x * Real.sin (β * x) + deriv z x * Real.cos (β * x) / β := rfl

/-- Second trigonometric integrating-factor invariant of Dobos:
$I_2^{\mathrm{trig}}(z)(x) = -z'(x) \sin(\beta x) / \beta + z(x) \cos(\beta x)$. -/
@[expose] noncomputable def trigonometricInvariant₂ (β : ℝ) (z : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv z x * Real.sin (β * x) / β + z x * Real.cos (β * x)

/-- Pointwise evaluation of `trigonometricInvariant₂`. -/
@[simp, grind =] theorem trigonometricInvariant₂_apply (β : ℝ) (z : ℝ → ℝ) (x : ℝ) :
    trigonometricInvariant₂ β z x =
      -deriv z x * Real.sin (β * x) / β + z x * Real.cos (β * x) := rfl

/-- Derivative of `trigonometricInvariant₁ β z`: when $z$ is $C^2$ and
$z''(x) + \beta^2 z(x) = 0$ with $\beta \ne 0$, $(I_1^{\mathrm{trig}}(z))'(x) = 0$. -/
theorem hasDerivAt_trigonometricInvariant₁ {β : ℝ} (hβ : β ≠ 0) {z : ℝ → ℝ} (hz : ContDiff ℝ 2 z)
    {x : ℝ} (hode : iteratedDeriv 2 z x + β ^ 2 * z x = 0) :
    HasDerivAt (trigonometricInvariant₁ β z) 0 x := by
  have hz' := deriv_of_contDiff_two hz x
  have hz'' := second_deriv_of_contDiff_two hz x
  have h1 := hz'.mul (hasDerivAt_sin_const_mul β x)
  have h2 := (hz''.mul (hasDerivAt_cos_const_mul β x)).div_const β
  have hsum := h1.add h2
  refine hsum.congr_deriv ?_
  have halg :
      (deriv z x * Real.sin (β * x) + z x * (β * Real.cos (β * x))) +
        (iteratedDeriv 2 z x * Real.cos (β * x) + deriv z x * (-β * Real.sin (β * x))) / β =
        (iteratedDeriv 2 z x + β ^ 2 * z x) * (Real.cos (β * x) / β) := by
    field_simp [hβ]
    ring
  rw [halg, hode, zero_mul]

/-- Derivative of `trigonometricInvariant₂ β z`: when $z$ is $C^2$ and
$z''(x) + \beta^2 z(x) = 0$ with $\beta \ne 0$, $(I_2^{\mathrm{trig}}(z))'(x) = 0$. -/
theorem hasDerivAt_trigonometricInvariant₂ {β : ℝ} (hβ : β ≠ 0) {z : ℝ → ℝ} (hz : ContDiff ℝ 2 z)
    {x : ℝ} (hode : iteratedDeriv 2 z x + β ^ 2 * z x = 0) :
    HasDerivAt (trigonometricInvariant₂ β z) 0 x := by
  have hz' := deriv_of_contDiff_two hz x
  have hz'' := second_deriv_of_contDiff_two hz x
  have h1 := (hz''.neg.mul (hasDerivAt_sin_const_mul β x)).div_const β
  have h2 := hz'.mul (hasDerivAt_cos_const_mul β x)
  have hsum := h1.add h2
  refine hsum.congr_deriv ?_
  simp only [Pi.neg_apply]
  have halg :
      (-iteratedDeriv 2 z x * Real.sin (β * x) + -deriv z x * (β * Real.cos (β * x))) / β +
        (deriv z x * Real.cos (β * x) + z x * (-β * Real.sin (β * x))) =
        -(iteratedDeriv 2 z x + β ^ 2 * z x) * (Real.sin (β * x) / β) := by
    field_simp [hβ]
    ring
  rw [halg, hode, neg_zero, zero_mul]

/-- Algebraic recovery of $z(x)$ from the two trigonometric invariants via
$\cos^2(\beta x) + \sin^2(\beta x) = 1$. -/
theorem trigonometric_invariant_comb (β : ℝ) (z : ℝ → ℝ) (x : ℝ) :
    trigonometricInvariant₂ β z x * Real.cos (β * x) +
        trigonometricInvariant₁ β z x * Real.sin (β * x) = z x := by
  simp only [trigonometricInvariant₁_apply, trigonometricInvariant₂_apply]
  have hcomb :
      (-deriv z x * Real.sin (β * x) / β + z x * Real.cos (β * x)) * Real.cos (β * x) +
        (z x * Real.sin (β * x) + deriv z x * Real.cos (β * x) / β) * Real.sin (β * x) =
        z x * (Real.cos (β * x) ^ 2 + Real.sin (β * x) ^ 2) := by ring
  rw [hcomb, Real.cos_sq_add_sin_sq, mul_one]

/-- Complete classification in regime (3) ($a^2 / 4 < b$): $y$ is a global $C^2$ solution of
$y'' + a y' + b y = 0$ if and only if $y = \mathrm{trigonometricSol}\, a\, b\, C_1\, C_2$ for some
$C_1, C_2 \in \mathbb{R}$. -/
theorem solution_iff_trigonometric {a b : ℝ} (h : a ^ 2 / 4 < b) (y : ℝ → ℝ) :
    ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ a) (fun _ ↦ b) 0 y ↔
      ∃ C₁ C₂ : ℝ, y = trigonometricSol a b C₁ C₂ := by
  constructor
  · intro hsol
    let β := beta a b
    have hβ : β ≠ 0 := (beta_pos_of_lt h).ne'
    let z := rescaledFun a y
    have hz_cd : ContDiff ℝ 2 z := contDiff_two_rescaledFun a hsol.1
    have hz_ode : ∀ x : ℝ, iteratedDeriv 2 z x + β ^ 2 * z x = 0 :=
      rescaled_ode_trigonometric h hsol
    let I₁ := trigonometricInvariant₁ β z
    let I₂ := trigonometricInvariant₂ β z
    have hI₁_deriv : ∀ x : ℝ, HasDerivAt I₁ 0 x := fun x ↦
      hasDerivAt_trigonometricInvariant₁ hβ hz_cd (hz_ode x)
    have hI₂_deriv : ∀ x : ℝ, HasDerivAt I₂ 0 x := fun x ↦
      hasDerivAt_trigonometricInvariant₂ hβ hz_cd (hz_ode x)
    have hI₁_const : ∀ x : ℝ, I₁ x = I₁ 0 := fun x ↦
      is_const_of_deriv_eq_zero (fun t ↦ (hI₁_deriv t).differentiableAt)
        (fun t ↦ (hI₁_deriv t).deriv) x 0
    have hI₂_const : ∀ x : ℝ, I₂ x = I₂ 0 := fun x ↦
      is_const_of_deriv_eq_zero (fun t ↦ (hI₂_deriv t).differentiableAt)
        (fun t ↦ (hI₂_deriv t).deriv) x 0
    refine ⟨I₂ 0, I₁ 0, funext fun x ↦ ?_⟩
    have hz_eq : z x = I₂ 0 * Real.cos (β * x) + I₁ 0 * Real.sin (β * x) := by
      rw [← hI₂_const x, ← hI₁_const x]
      exact (trigonometric_invariant_comb β z x).symm
    rw [eq_exp_neg_alpha_mul_rescaledFun a y x]
    change Real.exp (-alpha a * x) * z x = _
    rw [hz_eq, trigonometricSol_apply]
  · rintro ⟨C₁, C₂, rfl⟩
    exact isSecondOrderLinearSol_trigonometricSol h C₁ C₂

/-! ### 5. Main Classification Theorems -/

/-- Complete real classification of all global $C^2$ solutions to $y'' + a y' + b y = 0$ for
arbitrary $a, b \in \mathbb{R}$, proved without complex numbers:
- if $a^2 / 4 > b$, $y(x) = e^{-\alpha x}(C_1 \cosh(\beta x) + C_2 \sinh(\beta x))$;
- if $a^2 / 4 = b$, $y(x) = e^{-\alpha x}(C_1 x + C_2)$;
- if $a^2 / 4 < b$, $y(x) = e^{-\alpha x}(C_1 \cos(\beta x) + C_2 \sin(\beta x))$. -/
theorem solution_iff (a b : ℝ) (y : ℝ → ℝ) :
    ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ a) (fun _ ↦ b) 0 y ↔
      (a ^ 2 / 4 > b ∧ ∃ C₁ C₂ : ℝ, ∀ x : ℝ,
        y x = Real.exp (-alpha a * x) *
          (C₁ * Real.cosh (beta a b * x) + C₂ * Real.sinh (beta a b * x))) ∨
      (a ^ 2 / 4 = b ∧ ∃ C₁ C₂ : ℝ, ∀ x : ℝ,
        y x = Real.exp (-alpha a * x) * (C₁ * x + C₂)) ∨
      (a ^ 2 / 4 < b ∧ ∃ C₁ C₂ : ℝ, ∀ x : ℝ,
        y x = Real.exp (-alpha a * x) *
          (C₁ * Real.cos (beta a b * x) + C₂ * Real.sin (beta a b * x))) := by
  rcases lt_trichotomy (a ^ 2 / 4) b with hlt | heq | hgt
  · constructor
    · intro hsol
      obtain ⟨C₁, C₂, rfl⟩ := (solution_iff_trigonometric hlt y).mp hsol
      exact Or.inr (Or.inr ⟨hlt, C₁, C₂, fun x ↦ rfl⟩)
    · rintro (⟨hgt', _⟩ | ⟨heq', _⟩ | ⟨_, C₁, C₂, hc⟩)
      · linarith
      · linarith
      · exact (solution_iff_trigonometric hlt y).mpr ⟨C₁, C₂, funext hc⟩
  · constructor
    · intro hsol
      obtain ⟨C₁, C₂, rfl⟩ := (solution_iff_repeated heq y).mp hsol
      exact Or.inr (Or.inl ⟨heq, C₁, C₂, fun x ↦ rfl⟩)
    · rintro (⟨hgt', _⟩ | ⟨_, C₁, C₂, hc⟩ | ⟨hlt', _⟩)
      · linarith
      · exact (solution_iff_repeated heq y).mpr ⟨C₁, C₂, funext hc⟩
      · linarith
  · constructor
    · intro hsol
      obtain ⟨C₁, C₂, rfl⟩ := (solution_iff_hyperbolic hgt y).mp hsol
      exact Or.inl ⟨hgt, C₁, C₂, fun x ↦ rfl⟩
    · rintro (⟨_, C₁, C₂, hc⟩ | ⟨heq', _⟩ | ⟨hlt', _⟩)
      · exact (solution_iff_hyperbolic hgt y).mpr ⟨C₁, C₂, funext hc⟩
      · linarith
      · linarith

/-- Explicit calculus formulation of `solution_iff`: $y : \mathbb{R} \to \mathbb{R}$ is $C^2$ and
satisfies $y''(x) + a y'(x) + b y(x) = 0$ everywhere on $\mathbb{R}$ if and only if it belongs
to the corresponding two-parameter real solution family. -/
theorem contDiff_and_ode_iff (a b : ℝ) (y : ℝ → ℝ) :
    (ContDiff ℝ 2 y ∧ ∀ x : ℝ, iteratedDeriv 2 y x + a * deriv y x + b * y x = 0) ↔
      (a ^ 2 / 4 > b ∧ ∃ C₁ C₂ : ℝ, ∀ x : ℝ,
        y x = Real.exp (-alpha a * x) *
          (C₁ * Real.cosh (beta a b * x) + C₂ * Real.sinh (beta a b * x))) ∨
      (a ^ 2 / 4 = b ∧ ∃ C₁ C₂ : ℝ, ∀ x : ℝ,
        y x = Real.exp (-alpha a * x) * (C₁ * x + C₂)) ∨
      (a ^ 2 / 4 < b ∧ ∃ C₁ C₂ : ℝ, ∀ x : ℝ,
        y x = Real.exp (-alpha a * x) *
          (C₁ * Real.cos (beta a b * x) + C₂ * Real.sin (beta a b * x))) := by
  have hiff :
      (ContDiff ℝ 2 y ∧ ∀ x : ℝ, iteratedDeriv 2 y x + a * deriv y x + b * y x = 0) ↔
        ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ a) (fun _ ↦ b) 0 y := by
    simp only [ODE.isSecondOrderLinearSol_iff, ODE.secondOrderLinearOp_apply, Pi.zero_apply,
      one_mul]
  exact hiff.trans (solution_iff a b y)

/-- Submodule membership characterization in `ODE.secondOrderHomSolSubmodule` for
$y'' + a y' + b y = 0$. -/
theorem mem_secondOrderHomSolSubmodule_iff (a b : ℝ) (y : ℝ → ℝ) :
    y ∈ ODE.secondOrderHomSolSubmodule (fun _ ↦ 1) (fun _ ↦ a) (fun _ ↦ b) ↔
      (a ^ 2 / 4 > b ∧ ∃ C₁ C₂ : ℝ, ∀ x : ℝ,
        y x = Real.exp (-alpha a * x) *
          (C₁ * Real.cosh (beta a b * x) + C₂ * Real.sinh (beta a b * x))) ∨
      (a ^ 2 / 4 = b ∧ ∃ C₁ C₂ : ℝ, ∀ x : ℝ,
        y x = Real.exp (-alpha a * x) * (C₁ * x + C₂)) ∨
      (a ^ 2 / 4 < b ∧ ∃ C₁ C₂ : ℝ, ∀ x : ℝ,
        y x = Real.exp (-alpha a * x) *
          (C₁ * Real.cos (beta a b * x) + C₂ * Real.sin (beta a b * x))) :=
  (ODE.mem_secondOrderHomSolSubmodule_iff (f₂ := fun _ ↦ 1) (f₁ := fun _ ↦ a)
    (f₀ := fun _ ↦ b) (y := y)).trans (solution_iff a b y)

end Papers.arxiv_2111_11842
