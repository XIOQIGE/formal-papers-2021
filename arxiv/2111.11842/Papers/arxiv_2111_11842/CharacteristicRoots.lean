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

public import PaperLib.Analysis.ODE.ConstantCoeffODE.Basic
public import Papers.arxiv_2111_11842.SolutionSet

/-!
# Characteristic Polynomial Roots, Exponential Rewriting, and Polynomial Operator Bridge

Formalization of the concluding remark in Patrik Lundström, *"A short noncomplex proof for the
solution set of homogeneous second order linear differential equations with constant
coefficients"* (`arXiv:2111.11842v2`, `main.tex:208-219`), together with the equivalence with
polynomial differential operators `PaperLib.ODE.realPolyDiffOp (X ^ 2 + C a * X + C b)` and
concrete three-regime sanity witnesses.

## Main declarations

* `Papers.arxiv_2111_11842.charPoly`: the characteristic polynomial
  $X^2 + a X + b \in \mathbb{R}[X]$.
* `Papers.arxiv_2111_11842.charRoot₁`, `Papers.arxiv_2111_11842.charRoot₂`: the real roots
  $r_1 = -\alpha + \beta$ and $r_2 = -\alpha - \beta$ when $a^2 / 4 > b$.
* `Papers.arxiv_2111_11842.expCoeff₁`, `Papers.arxiv_2111_11842.expCoeff₂`,
  `Papers.arxiv_2111_11842.hyperbolicSol_eq_exponential_comb`: rewriting
  $e^{-\alpha x}(C_1 \cosh(\beta x) + C_2 \sinh(\beta x))$ as $D_1 e^{r_1 x} + D_2 e^{r_2 x}$
  with $D_1 = (C_1 + C_2) / 2$ and $D_2 = (C_1 - C_2) / 2$.
* `Papers.arxiv_2111_11842.charRoot₁_is_root`, `Papers.arxiv_2111_11842.charRoot₂_is_root`,
  `Papers.arxiv_2111_11842.charPoly_eq_mul_linear_factors`,
  `Papers.arxiv_2111_11842.solution_iff_exponential_of_gt`: distinct real root factorization and
  exponential basis representation for $a^2 / 4 > b$.
* `Papers.arxiv_2111_11842.realPolyDiffOp_charPoly_eq`,
  `Papers.arxiv_2111_11842.realPolyDiffOp_charPoly_solution_iff`: bridge to
  `PaperLib.ODE.realPolyDiffOp`.
* `Papers.arxiv_2111_11842.exists_witnesses_all_regimes`: concrete non-vacuity and sharpness
  witnesses across all three discriminant regimes.

## Source correspondence

`main.tex` (`arXiv:2111.11842v2`):
* Concluding remark (`main.tex:208-219`): formalized by `hyperbolicSol_eq_exponential_comb`,
  `charRoot₁_sq_add_mul_add_eq_zero`, `charRoot₂_sq_add_mul_add_eq_zero`,
  `charRoot₁_is_root`, `charRoot₂_is_root`, `charPoly_eq_mul_linear_factors`, and
  `solution_iff_exponential_of_gt`.
-/

public section

open scoped ContDiff
open Polynomial

namespace Papers.arxiv_2111_11842

/-! ### 1. Characteristic Polynomial and Real Discriminant Roots -/

/-- The characteristic polynomial $P(X) = X^2 + a X + b \in \mathbb{R}[X]$ associated with
$y'' + a y' + b y = 0$. -/
@[expose] noncomputable def charPoly (a b : ℝ) : ℝ[X] :=
  X ^ 2 + C a * X + C b

/-- Defining formula for `charPoly`. -/
theorem charPoly_def (a b : ℝ) : charPoly a b = X ^ 2 + C a * X + C b := rfl

/-- First characteristic root
$r_1 = -\alpha + \beta = -a / 2 + \sqrt{\lvert a^2 / 4 - b \rvert}$. -/
@[expose] noncomputable def charRoot₁ (a b : ℝ) : ℝ := -alpha a + beta a b

/-- Pointwise evaluation of `charRoot₁`. -/
@[simp, grind =] theorem charRoot₁_apply (a b : ℝ) : charRoot₁ a b = -alpha a + beta a b := rfl

/-- Second characteristic root
$r_2 = -\alpha - \beta = -a / 2 - \sqrt{\lvert a^2 / 4 - b \rvert}$. -/
@[expose] noncomputable def charRoot₂ (a b : ℝ) : ℝ := -alpha a - beta a b

/-- Pointwise evaluation of `charRoot₂`. -/
@[simp, grind =] theorem charRoot₂_apply (a b : ℝ) : charRoot₂ a b = -alpha a - beta a b := rfl

/-- First exponential coefficient $D_1 = (C_1 + C_2) / 2$ in the rewriting of
$e^{-\alpha x}(C_1 \cosh(\beta x) + C_2 \sinh(\beta x))$. -/
@[expose] noncomputable def expCoeff₁ (C₁ C₂ : ℝ) : ℝ := (C₁ + C₂) / 2

/-- Pointwise evaluation of `expCoeff₁`. -/
@[simp, grind =] theorem expCoeff₁_apply (C₁ C₂ : ℝ) : expCoeff₁ C₁ C₂ = (C₁ + C₂) / 2 := rfl

/-- Second exponential coefficient $D_2 = (C_1 - C_2) / 2$ in the rewriting of
$e^{-\alpha x}(C_1 \cosh(\beta x) + C_2 \sinh(\beta x))$. -/
@[expose] noncomputable def expCoeff₂ (C₁ C₂ : ℝ) : ℝ := (C₁ - C₂) / 2

/-- Pointwise evaluation of `expCoeff₂`. -/
@[simp, grind =] theorem expCoeff₂_apply (C₁ C₂ : ℝ) : expCoeff₂ C₁ C₂ = (C₁ - C₂) / 2 := rfl

/-! ### 2. Exponential Rewriting and Characteristic Root Verification (`main.tex:208-219`) -/

/-- Identity rewriting `hyperbolicSol a b C₁ C₂ x` as a linear combination of exponentials
$D_1 e^{r_1 x} + D_2 e^{r_2 x}$ where $D_1 = (C_1 + C_2) / 2$, $D_2 = (C_1 - C_2) / 2$,
$r_1 = -\alpha + \beta$, and $r_2 = -\alpha - \beta$. -/
theorem hyperbolicSol_eq_exponential_comb (a b C₁ C₂ x : ℝ) :
    hyperbolicSol a b C₁ C₂ x =
      expCoeff₁ C₁ C₂ * Real.exp (charRoot₁ a b * x) +
        expCoeff₂ C₁ C₂ * Real.exp (charRoot₂ a b * x) := by
  simp only [hyperbolicSol_apply, expCoeff₁_apply, expCoeff₂_apply, charRoot₁_apply,
    charRoot₂_apply, Real.cosh_eq, Real.sinh_eq]
  have h1 : Real.exp (-alpha a * x) * Real.exp (beta a b * x) =
      Real.exp ((-alpha a + beta a b) * x) := by
    rw [← Real.exp_add]
    ring_nf
  have h2 : Real.exp (-alpha a * x) * Real.exp (-(beta a b * x)) =
      Real.exp ((-alpha a - beta a b) * x) := by
    rw [← Real.exp_add]
    ring_nf
  calc
    Real.exp (-alpha a * x) *
        (C₁ * ((Real.exp (beta a b * x) + Real.exp (-(beta a b * x))) / 2) +
          C₂ * ((Real.exp (beta a b * x) - Real.exp (-(beta a b * x))) / 2))
      = ((C₁ + C₂) / 2) * (Real.exp (-alpha a * x) * Real.exp (beta a b * x)) +
          ((C₁ - C₂) / 2) * (Real.exp (-alpha a * x) * Real.exp (-(beta a b * x))) := by ring
    _ = (C₁ + C₂) / 2 * Real.exp ((-alpha a + beta a b) * x) +
          (C₁ - C₂) / 2 * Real.exp ((-alpha a - beta a b) * x) := by rw [h1, h2]

/-- When $a^2 / 4 > b$, $r_1 = -\alpha + \beta$ satisfies $r_1^2 + a r_1 + b = 0$. -/
theorem charRoot₁_sq_add_mul_add_eq_zero {a b : ℝ} (h : a ^ 2 / 4 > b) :
    charRoot₁ a b ^ 2 + a * charRoot₁ a b + b = 0 := by
  have hβ2 : beta a b ^ 2 = a ^ 2 / 4 - b := beta_sq_of_gt h
  simp only [charRoot₁_apply, alpha_apply]
  linear_combination hβ2

/-- When $a^2 / 4 > b$, $r_2 = -\alpha - \beta$ satisfies $r_2^2 + a r_2 + b = 0$. -/
theorem charRoot₂_sq_add_mul_add_eq_zero {a b : ℝ} (h : a ^ 2 / 4 > b) :
    charRoot₂ a b ^ 2 + a * charRoot₂ a b + b = 0 := by
  have hβ2 : beta a b ^ 2 = a ^ 2 / 4 - b := beta_sq_of_gt h
  simp only [charRoot₂_apply, alpha_apply]
  linear_combination hβ2

/-- When $a^2 / 4 > b$, $r_1 = -\alpha + \beta$ is a root of `charPoly a b`. -/
theorem charRoot₁_is_root {a b : ℝ} (h : a ^ 2 / 4 > b) :
    (charPoly a b).eval (charRoot₁ a b) = 0 := by
  simp only [charPoly_def, eval_add, eval_pow, eval_X, eval_mul, eval_C]
  exact charRoot₁_sq_add_mul_add_eq_zero h

/-- When $a^2 / 4 > b$, $r_2 = -\alpha - \beta$ is a root of `charPoly a b`. -/
theorem charRoot₂_is_root {a b : ℝ} (h : a ^ 2 / 4 > b) :
    (charPoly a b).eval (charRoot₂ a b) = 0 := by
  simp only [charPoly_def, eval_add, eval_pow, eval_X, eval_mul, eval_C]
  exact charRoot₂_sq_add_mul_add_eq_zero h

/-- When $a^2 / 4 > b$, the two real characteristic roots $r_1$ and $r_2$ are distinct. -/
theorem charRoot₁_ne_charRoot₂ {a b : ℝ} (h : a ^ 2 / 4 > b) :
    charRoot₁ a b ≠ charRoot₂ a b := by
  have hβ : 0 < beta a b := beta_pos_of_gt h
  simp only [charRoot₁_apply, charRoot₂_apply, ne_eq]
  linarith

/-- When $a^2 / 4 > b$, the characteristic polynomial factors over $\mathbb{R}$ as
$X^2 + a X + b = (X - C(r_1))(X - C(r_2))$. -/
theorem charPoly_eq_mul_linear_factors {a b : ℝ} (h : a ^ 2 / 4 > b) :
    charPoly a b = (X - C (charRoot₁ a b)) * (X - C (charRoot₂ a b)) := by
  have hβ2 : beta a b ^ 2 = a ^ 2 / 4 - b := beta_sq_of_gt h
  have hsum : charRoot₁ a b + charRoot₂ a b = -a := by
    simp only [charRoot₁_apply, charRoot₂_apply, alpha_apply]
    ring
  have hprod : charRoot₁ a b * charRoot₂ a b = b := by
    simp only [charRoot₁_apply, charRoot₂_apply, alpha_apply]
    linear_combination -hβ2
  calc
    charPoly a b = X ^ 2 + C a * X + C b := rfl
    _ = X ^ 2 - C (charRoot₁ a b + charRoot₂ a b) * X + C (charRoot₁ a b * charRoot₂ a b) := by
      rw [hsum, hprod, map_neg]
      ring
    _ = (X - C (charRoot₁ a b)) * (X - C (charRoot₂ a b)) := by
      simp only [map_add, map_mul]
      ring

/-- Exponential basis classification when $a^2 / 4 > b$: $y$ is a global $C^2$ solution of
$y'' + a y' + b y = 0$ if and only if $y(x) = D_1 e^{r_1 x} + D_2 e^{r_2 x}$ for some
$D_1, D_2 \in \mathbb{R}$. -/
theorem solution_iff_exponential_of_gt {a b : ℝ} (h : a ^ 2 / 4 > b) (y : ℝ → ℝ) :
    ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ a) (fun _ ↦ b) 0 y ↔
      ∃ D₁ D₂ : ℝ, ∀ x : ℝ,
        y x = D₁ * Real.exp (charRoot₁ a b * x) + D₂ * Real.exp (charRoot₂ a b * x) := by
  rw [solution_iff_hyperbolic h y]
  constructor
  · rintro ⟨C₁, C₂, rfl⟩
    exact ⟨expCoeff₁ C₁ C₂, expCoeff₂ C₁ C₂,
      fun x ↦ hyperbolicSol_eq_exponential_comb a b C₁ C₂ x⟩
  · rintro ⟨D₁, D₂, hy⟩
    refine ⟨D₁ + D₂, D₁ - D₂, funext fun x ↦ ?_⟩
    rw [hy x, hyperbolicSol_eq_exponential_comb]
    simp only [expCoeff₁_apply, expCoeff₂_apply]
    have hc1 : (D₁ + D₂ + (D₁ - D₂)) / 2 = D₁ := by ring
    have hc2 : (D₁ + D₂ - (D₁ - D₂)) / 2 = D₂ := by ring
    rw [hc1, hc2]

/-! ### 3. Bridge to `PaperLib.ODE.realPolyDiffOp` and Concrete Three-Regime Sanity Witnesses -/

/-- Pointwise agreement between the polynomial differential operator
`PaperLib.ODE.realPolyDiffOp` applied to `charPoly a b` and $y''(x) + a y'(x) + b y(x)$. -/
theorem realPolyDiffOp_charPoly_eq (a b : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    PaperLib.ODE.realPolyDiffOp (charPoly a b) y x =
      iteratedDeriv 2 y x + a * deriv y x + b * y x := by
  have hdeg : (charPoly a b).natDegree ≤ 2 := by
    rw [charPoly_def]
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_mul_le).trans (by simp)
  rw [PaperLib.ODE.realPolyDiffOp_eq_sum_range hdeg]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    charPoly_def, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
    iteratedDeriv_zero, iteratedDeriv_one]
  norm_num
  ring

/-- Equivalence between `PaperLib.ODE.realPolyDiffOp (charPoly a b) y = 0` for $C^2$ functions
and `ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ a) (fun _ ↦ b) 0 y`. -/
theorem realPolyDiffOp_charPoly_solution_iff (a b : ℝ) (y : ℝ → ℝ) :
    (ContDiff ℝ 2 y ∧ ∀ x : ℝ, PaperLib.ODE.realPolyDiffOp (charPoly a b) y x = 0) ↔
      ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ a) (fun _ ↦ b) 0 y := by
  simp only [ODE.isSecondOrderLinearSol_iff, ODE.secondOrderLinearOp_apply, Pi.zero_apply,
    one_mul, realPolyDiffOp_charPoly_eq]

/-- Concrete intended-domain non-vacuity and sharpness witnesses across all three discriminant
regimes:
1. $y'' - y = 0$ ($a = 0, b = -1$, $a^2/4 > b$) has nontrivial solution $\cosh$;
2. $y'' + 2 y' + y = 0$ ($a = 2, b = 1$, $a^2/4 = b$) has nontrivial solution $x e^{-x}$;
3. $y'' + y = 0$ ($a = 0, b = 1$, $a^2/4 < b$) has nontrivial solution $\cos$, while the
   constant function $1$ is not a solution. -/
theorem exists_witnesses_all_regimes :
    (∃ y : ℝ → ℝ, y ≠ 0 ∧
      ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ -1) 0 y) ∧
    (∃ y : ℝ → ℝ, y ≠ 0 ∧
      ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 1) 0 y) ∧
    (∃ y : ℝ → ℝ, y ≠ 0 ∧
      ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) 0 y) ∧
    (∃ y : ℝ → ℝ,
      ¬ ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) 0 y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨hyperbolicSol 0 (-1) 1 0, ?_, ?_⟩
    · intro h0
      have hval := congr_fun h0 0
      simp [hyperbolicSol_apply] at hval
    · exact isSecondOrderLinearSol_hyperbolicSol (by norm_num) 1 0
  · refine ⟨repeatedSol 2 1 0, ?_, ?_⟩
    · intro h0
      have hval := congr_fun h0 1
      simp [repeatedSol_apply, Real.exp_ne_zero] at hval
    · exact isSecondOrderLinearSol_repeatedSol (by norm_num) 1 0
  · refine ⟨trigonometricSol 0 1 1 0, ?_, ?_⟩
    · intro h0
      have hval := congr_fun h0 0
      simp [trigonometricSol_apply] at hval
    · exact isSecondOrderLinearSol_trigonometricSol (by norm_num) 1 0
  · refine ⟨fun _ ↦ 1, ?_⟩
    intro hsol
    have h0 := hsol.2 0
    simp [ODE.secondOrderLinearOp_apply, iteratedDeriv_succ] at h0

end Papers.arxiv_2111_11842
