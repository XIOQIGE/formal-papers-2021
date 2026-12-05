module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Ashwin Renganathan, Jeffrey Larson,
   Stefan M. Wild, "Lookahead Acquisition Functions for Finite-Horizon Time-Dependent Bayesian
   Optimization and Application to Quantum Optimal Control", arXiv:2105.09824 (v1),
   https://arxiv.org/abs/2105.09824. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Convex.Subdifferential
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases

/-!
# Synthetic Benchmarks and Nonsmooth Subgradient Examples

This module formalizes the synthetic test functions of Section 5 (``,
``) and the nonsmooth gradient and subgradient examples of Appendix A
(``, Figure 12) of Renganathan, Larson, and Wild (`arXiv:2105.09824v1`) using
standard Lean axioms and the canonical `TauCeti.subdifferential` carrier:

1. **One-dimensional time-dependent quadratic benchmarks (``,
   ``, Figure 3)**:
   `quadraticBase`, `quadraticA`, `quadraticB`, `quadraticC`, and `quadraticD`, together with
   periodicity of `quadraticA` and `quadraticD`, the $t = 0$ slice of `quadraticB`, the exact
   reduction `quadraticC x t = quadraticB x (max 0 (t - 3))`, the unique stationary maximizer
   $x_t^* = 1/2$ of `quadraticC` on $[0, 1]$ for all $t \le 3$, and the exact moving maximizer
   trajectory $x_t^* = 1/2 + \sin(t) / 4 \in [1/4, 3/4] \subseteq [0, 1]$ of `quadraticD` for all
   $t \in \mathbb{R}$.
2. **Higher-dimensional synthetic benchmarks (``, Figures 6–8)**:
   the planar rotation matrix `rotationMatrix2D` with $\det R(\zeta) = 1$,
   $R(\zeta)^\top R(\zeta) = R(\zeta) R(\zeta)^\top = \mathbf{I}_2$, the 2D rotated
   Gaussian-weighted Griewank function `modifiedGriewank` and its time-periodicity of period $8$,
   and the $d$-dimensional Hartmann time-dependent perturbation `hartmannTimePerturbation`, which
   specializes at $d = 1$ to `quadraticD`.
3. **Nonsmooth functions and canonical subdifferentials (``, Figure 12)**:
   - $f(x) = \sin(|x|)$ (`sinAbsFun`, extended by $\top$ outside $[-r, r]$ via `sinAbsFunOnIcc`):
     exact derivatives $\cos x$ on $(0, \infty)$ and $-\cos x$ on $(-\infty, 0)$, one-sided
     derivatives $\pm 1$ at $x = 0$, nondifferentiability at $x = 0$, emptiness of the global
     subdifferential on $\mathbb{R}$ at $0$, and exact characterization of
     `TauCeti.subdifferential` on $[-1, 1]$ as $[-\sin 1, \sin 1]$ (confirming that PyTorch's
     returned subgradient $0$ belongs to the canonical subdifferential on $[-1, 1]$ and
     $[-\pi, \pi]$).
   - $f(x) = \max(x, x^2)$ (`maxIdSqFun`): global convexity on $\mathbb{R}$, exact derivatives
     $2x$ on $(-\infty, 0) \cup (1, \infty)$ and $1$ on $(0, 1)$, one-sided derivatives $0, 1$ at
     $x = 0$ and $1, 2$ at $x = 1$, nondifferentiability at $x = 0$ and $x = 1$, and exact
     characterizations of `TauCeti.subdifferential` as $[0, 1]$ at $x = 0$ and $[1, 2]$ at $x = 1$
     (confirming PyTorch's returned midpoint subgradients $1/2$ and $3/2$).

## Main declarations

* `Papers.arxiv_2105_09824.quadraticBase`, `Papers.arxiv_2105_09824.quadraticA`,
  `Papers.arxiv_2105_09824.quadraticB`, `Papers.arxiv_2105_09824.quadraticC`,
  `Papers.arxiv_2105_09824.quadraticD`, `Papers.arxiv_2105_09824.quadraticDMaximizer`:
  1D synthetic test functions (``, ``).
* `Papers.arxiv_2105_09824.isMaxOn_quadraticC_half`,
  `Papers.arxiv_2105_09824.quadraticC_lt_of_ne_half`,
  `Papers.arxiv_2105_09824.quadraticDMaximizer_mem_Icc`,
  `Papers.arxiv_2105_09824.quadraticD_eq_completed_square`,
  `Papers.arxiv_2105_09824.isMaxOn_quadraticD_maximizer`,
  `Papers.arxiv_2105_09824.quadraticD_lt_of_ne_maximizer`:
  exact maximizer characterizations for `Quadratic-c` and `Quadratic-d`.
* `Papers.arxiv_2105_09824.rotationMatrix2D`, `Papers.arxiv_2105_09824.det_rotationMatrix2D`,
  `Papers.arxiv_2105_09824.transpose_mul_rotationMatrix2D`,
  `Papers.arxiv_2105_09824.modifiedGriewank`,
  `Papers.arxiv_2105_09824.rotationMatrix2D_griewank_period`,
  `Papers.arxiv_2105_09824.hartmannTimePerturbation`,
  `Papers.arxiv_2105_09824.quadraticBase_add_hartmannTimePerturbation_one`:
  higher-dimensional synthetic benchmarks (``).
* `Papers.arxiv_2105_09824.sinAbsFun`, `Papers.arxiv_2105_09824.sinAbsFunOnIcc`,
  `Papers.arxiv_2105_09824.hasDerivAt_sinAbsFun_pos`,
  `Papers.arxiv_2105_09824.hasDerivAt_sinAbsFun_neg`,
  `Papers.arxiv_2105_09824.hasDerivWithinAt_sinAbsFun_Ici_zero`,
  `Papers.arxiv_2105_09824.hasDerivWithinAt_sinAbsFun_Iic_zero`,
  `Papers.arxiv_2105_09824.not_differentiableAt_sinAbsFun_zero`,
  `Papers.arxiv_2105_09824.mem_subdifferential_sinAbsFun_Icc_one_iff`,
  `Papers.arxiv_2105_09824.zero_mem_subdifferential_sinAbsFun_Icc`:
  Appendix A example $f(x) = \sin(|x|)$ via `TauCeti.subdifferential`.
* `Papers.arxiv_2105_09824.maxIdSqFun`,
  `Papers.arxiv_2105_09824.convexOn_maxIdSqFun`,
  `Papers.arxiv_2105_09824.not_differentiableAt_maxIdSqFun_zero`,
  `Papers.arxiv_2105_09824.not_differentiableAt_maxIdSqFun_one`,
  `Papers.arxiv_2105_09824.mem_subdifferential_maxIdSqFun_zero_iff`,
  `Papers.arxiv_2105_09824.mem_subdifferential_maxIdSqFun_one_iff`,
  `Papers.arxiv_2105_09824.half_mem_subdifferential_maxIdSqFun_zero`,
  `Papers.arxiv_2105_09824.three_halves_mem_subdifferential_maxIdSqFun_one`:
  Appendix A example $f(x) = \max(x, x^2)$ via `TauCeti.subdifferential`.

## Source correspondence

* ``, ``, Figure 3 (``), lines
  1391–1427 of `main.tex` (`arXiv:2105.09824v1`):
  `quadraticBase`, `quadraticA`, `quadraticB`, `quadraticC`, `quadraticD`, `quadraticDMaximizer`,
  and associated maximizer/periodicity theorems.
* ``, Figures 6–8, lines 1638–1689 of
  `main.tex` (`arXiv:2105.09824v1`):
  `rotationMatrix2D`, `modifiedGriewank`, `hartmannTimePerturbation`, and associated
  orthogonality/periodicity/specialization theorems.
* ``, Figure 12 (``, `sin_absx.pdf`, `max_x_x2.pdf`),
  lines 2156–2177 of `main.tex` (`arXiv:2105.09824v1`):
  `sinAbsFun`, `sinAbsFunOnIcc`, `maxIdSqFun`, and their derivative, convexity,
  nondifferentiability, and `TauCeti.subdifferential` theorems.
-/

public section

namespace Papers.arxiv_2105_09824

open Matrix Set Real
open scoped Matrix

/-! ### 1. One-Dimensional Synthetic Benchmarks -/

section Synthetic1D

/-- Base one-dimensional quadratic function $f_{\mathbf{x}}(x) = -4(x - 1/2)^2$. -/
noncomputable def quadraticBase (x : ℝ) : ℝ :=
  -4 * (x - 1 / 2) ^ 2

/-- Unfolding equation for `quadraticBase`. -/
lemma quadraticBase_def (x : ℝ) :
    quadraticBase x = -4 * (x - 1 / 2) ^ 2 := by rfl

/-- Evaluation of `quadraticBase` at its midpoint $x = 1/2$. -/
lemma quadraticBase_half : quadraticBase (1 / 2) = 0 := by
  rw [quadraticBase_def]
  ring

/-- `quadraticBase` is nonpositive everywhere on $\mathbb{R}$. -/
theorem quadraticBase_nonpos (x : ℝ) : quadraticBase x ≤ 0 := by
  rw [quadraticBase_def]
  nlinarith [sq_nonneg (x - 1 / 2)]

/-- Time-dependent synthetic benchmark `Quadratic-a`:
$f(x, t) = -4(x - 1/2)^2 + \sin(\pi(x + t)) + \cos(\pi(x + t))$. -/
noncomputable def quadraticA (x t : ℝ) : ℝ :=
  quadraticBase x + (Real.sin (π * (x + t)) + Real.cos (π * (x + t)))

/-- Unfolding equation for `quadraticA`. -/
lemma quadraticA_def (x t : ℝ) :
    quadraticA x t = quadraticBase x + (Real.sin (π * (x + t)) + Real.cos (π * (x + t))) := by
  rfl

/-- `quadraticA` is periodic in time with period $2$. -/
theorem quadraticA_periodic (x t : ℝ) :
    quadraticA x (t + 2) = quadraticA x t := by
  rw [quadraticA_def, quadraticA_def]
  have harg : π * (x + (t + 2)) = π * (x + t) + 2 * π := by ring
  rw [harg, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- Time-dependent synthetic benchmark `Quadratic-b`:
$f(x, t) = -4(x - 1/2)^2 + \sin(\pi x t) + \cos(\pi x t)$. -/
noncomputable def quadraticB (x t : ℝ) : ℝ :=
  quadraticBase x + (Real.sin (π * (x * t)) + Real.cos (π * (x * t)))

/-- Unfolding equation for `quadraticB`. -/
lemma quadraticB_def (x t : ℝ) :
    quadraticB x t = quadraticBase x + (Real.sin (π * (x * t)) + Real.cos (π * (x * t))) := by
  rfl

/-- At $t = 0$, `quadraticB` reduces to `quadraticBase x + 1`. -/
theorem quadraticB_zero (x : ℝ) :
    quadraticB x 0 = quadraticBase x + 1 := by
  simp [quadraticB_def]

/-- At $t = 0$, $x_0^* = 1/2 \in [0, 1]$ is the global maximizer of `quadraticB (·, 0)`. -/
theorem isMaxOn_quadraticB_zero_half :
    (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ IsMaxOn (fun x ↦ quadraticB x 0) (Icc 0 1) (1 / 2) := by
  refine ⟨by constructor <;> norm_num, fun x _ ↦ ?_⟩
  change quadraticB x 0 ≤ quadraticB (1 / 2) 0
  rw [quadraticB_zero, quadraticB_zero, quadraticBase_half]
  linarith [quadraticBase_nonpos x]

/-- Time-dependent synthetic benchmark `Quadratic-c`:
$f(x, t) = -4(x - 1/2)^2 + \sin(\pi x [t - 3]^+) + \cos(\pi x [t - 3]^+)$ where
$[t - 3]^+ = \max(0, t - 3)$. -/
noncomputable def quadraticC (x t : ℝ) : ℝ :=
  quadraticBase x +
    (Real.sin (π * (x * max 0 (t - 3))) + Real.cos (π * (x * max 0 (t - 3))))

/-- Unfolding equation for `quadraticC`. -/
lemma quadraticC_def (x t : ℝ) :
    quadraticC x t =
      quadraticBase x +
        (Real.sin (π * (x * max 0 (t - 3))) + Real.cos (π * (x * max 0 (t - 3)))) := by rfl

/-- `quadraticC` is obtained from `quadraticB` by substituting the clamped time $\max(0, t - 3)$. -/
theorem quadraticC_eq_quadraticB_max (x t : ℝ) :
    quadraticC x t = quadraticB x (max 0 (t - 3)) := by
  rw [quadraticC_def, quadraticB_def]

/-- For $t \le 3$, the positive-part factor $[t - 3]^+ = \max(0, t - 3)$ vanishes and `quadraticC`
reduces to `quadraticBase x + 1`. -/
theorem quadraticC_eq_of_le_three (x : ℝ) {t : ℝ} (ht : t ≤ 3) :
    quadraticC x t = quadraticBase x + 1 := by
  have hmax : max (0 : ℝ) (t - 3) = 0 := max_eq_left (by linarith)
  rw [quadraticC_eq_quadraticB_max, hmax, quadraticB_zero]

/-- For every $t \le 3$, $x_t^* = 1/2 \in [0, 1]$ is a global maximizer of `quadraticC (·, t)` on
$[0, 1]$ with maximum value $1$. -/
theorem isMaxOn_quadraticC_half {t : ℝ} (ht : t ≤ 3) :
    (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ IsMaxOn (fun x ↦ quadraticC x t) (Icc 0 1) (1 / 2) := by
  refine ⟨by constructor <;> norm_num, fun x _ ↦ ?_⟩
  change quadraticC x t ≤ quadraticC (1 / 2) t
  rw [quadraticC_eq_of_le_three x ht, quadraticC_eq_of_le_three (1 / 2) ht, quadraticBase_half]
  linarith [quadraticBase_nonpos x]

/-- Strict uniqueness of the maximizer $x_t^* = 1/2$ of `quadraticC (·, t)` for $t \le 3$. -/
theorem quadraticC_lt_of_ne_half {x t : ℝ} (ht : t ≤ 3) (hx : x ≠ 1 / 2) :
    quadraticC x t < quadraticC (1 / 2) t := by
  rw [quadraticC_eq_of_le_three x ht, quadraticC_eq_of_le_three (1 / 2) ht, quadraticBase_def,
    quadraticBase_half]
  have hpos : 0 < (x - 1 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
  linarith

/-- Time-dependent synthetic benchmark `Quadratic-d`:
$f(x, t) = -4(x - 1/2)^2 + 2 x \sin(t) - \sin^2(t)$. -/
noncomputable def quadraticD (x t : ℝ) : ℝ :=
  quadraticBase x + (2 * x * Real.sin t - Real.sin t ^ 2)

/-- Unfolding equation for `quadraticD`. -/
lemma quadraticD_def (x t : ℝ) :
    quadraticD x t = quadraticBase x + (2 * x * Real.sin t - Real.sin t ^ 2) := by rfl

/-- Exact maximizer trajectory $x_t^* = 1/2 + \sin(t) / 4$ for `quadraticD`. -/
noncomputable def quadraticDMaximizer (t : ℝ) : ℝ :=
  1 / 2 + Real.sin t / 4

/-- Unfolding equation for `quadraticDMaximizer`. -/
lemma quadraticDMaximizer_def (t : ℝ) :
    quadraticDMaximizer t = 1 / 2 + Real.sin t / 4 := by rfl

/-- The maximizer trajectory $x_t^* = 1/2 + \sin(t) / 4$ of `quadraticD` lies in
$[1/4, 3/4] \subseteq [0, 1]$ for all $t \in \mathbb{R}$. -/
theorem quadraticDMaximizer_mem_Icc (t : ℝ) :
    quadraticDMaximizer t ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧
      quadraticDMaximizer t ∈ Icc (0 : ℝ) 1 := by
  have hsin₁ : -1 ≤ Real.sin t := Real.neg_one_le_sin t
  have hsin₂ : Real.sin t ≤ 1 := Real.sin_le_one t
  rw [quadraticDMaximizer_def]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Completing-the-square identity for `quadraticD`:
$f(x, t) = -4(x - x_t^*)^2 + \sin(t) - \frac{3}{4}\sin^2(t)$. -/
theorem quadraticD_eq_completed_square (x t : ℝ) :
    quadraticD x t =
      -4 * (x - quadraticDMaximizer t) ^ 2 + Real.sin t - (3 / 4) * Real.sin t ^ 2 := by
  rw [quadraticD_def, quadraticBase_def, quadraticDMaximizer_def]
  ring

/-- For every time $t \in \mathbb{R}$, $x_t^* = 1/2 + \sin(t) / 4 \in [0, 1]$ is a global maximizer
of `quadraticD (·, t)` on $[0, 1]$. -/
theorem isMaxOn_quadraticD_maximizer (t : ℝ) :
    IsMaxOn (fun x ↦ quadraticD x t) (Icc 0 1) (quadraticDMaximizer t) := by
  intro x _
  change quadraticD x t ≤ quadraticD (quadraticDMaximizer t) t
  rw [quadraticD_eq_completed_square x t, quadraticD_eq_completed_square (quadraticDMaximizer t) t]
  have hsq : 0 ≤ (x - quadraticDMaximizer t) ^ 2 := sq_nonneg _
  linarith

/-- Strict uniqueness of the global maximizer $x_t^* = 1/2 + \sin(t) / 4$ of
`quadraticD (·, t)`. -/
theorem quadraticD_lt_of_ne_maximizer {x t : ℝ} (hx : x ≠ quadraticDMaximizer t) :
    quadraticD x t < quadraticD (quadraticDMaximizer t) t := by
  rw [quadraticD_eq_completed_square x t, quadraticD_eq_completed_square (quadraticDMaximizer t) t]
  have hpos : 0 < (x - quadraticDMaximizer t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
  linarith

/-- `quadraticD` is periodic in time with period $2\pi$. -/
theorem quadraticD_periodic (x t : ℝ) :
    quadraticD x (t + 2 * π) = quadraticD x t := by
  rw [quadraticD_def, quadraticD_def, Real.sin_add_two_pi]

end Synthetic1D

/-! ### 2. Higher-Dimensional Synthetic Benchmarks -/

section SyntheticHD

/-- Planar $2 \times 2$ counterclockwise rotation matrix
$R(\zeta) = \begin{bmatrix} \cos\zeta & -\sin\zeta \\ \sin\zeta & \cos\zeta \end{bmatrix}$. -/
noncomputable def rotationMatrix2D (ζ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos ζ, -Real.sin ζ], ![Real.sin ζ, Real.cos ζ]]

/-- Unfolding equation for `rotationMatrix2D`. -/
lemma rotationMatrix2D_def (ζ : ℝ) :
    rotationMatrix2D ζ =
      Matrix.of ![![Real.cos ζ, -Real.sin ζ], ![Real.sin ζ, Real.cos ζ]] := by rfl

/-- Unit determinant $\det R(\zeta) = 1$ of `rotationMatrix2D`. -/
@[simp, grind =]
theorem det_rotationMatrix2D (ζ : ℝ) :
    (rotationMatrix2D ζ).det = 1 := by
  rw [rotationMatrix2D_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    Real.cos ζ * Real.cos ζ - -Real.sin ζ * Real.sin ζ =
        Real.cos ζ ^ 2 + Real.sin ζ ^ 2 := by ring
    _ = 1 := Real.cos_sq_add_sin_sq ζ

/-- Orthogonality $R(\zeta)^\top R(\zeta) = \mathbf{I}_2$ of `rotationMatrix2D`. -/
@[simp, grind =]
theorem transpose_mul_rotationMatrix2D (ζ : ℝ) :
    (rotationMatrix2D ζ)ᵀ * rotationMatrix2D ζ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rotationMatrix2D_def, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply, Fin.reduceEq, ↓reduceIte]
  · calc
      Real.cos ζ * Real.cos ζ + Real.sin ζ * Real.sin ζ =
          Real.cos ζ ^ 2 + Real.sin ζ ^ 2 := by ring
      _ = 1 := Real.cos_sq_add_sin_sq ζ
  · ring
  · ring
  · calc
      -Real.sin ζ * -Real.sin ζ + Real.cos ζ * Real.cos ζ =
          Real.cos ζ ^ 2 + Real.sin ζ ^ 2 := by ring
      _ = 1 := Real.cos_sq_add_sin_sq ζ

/-- Right orthogonality $R(\zeta) R(\zeta)^\top = \mathbf{I}_2$ of `rotationMatrix2D`. -/
@[simp, grind =]
theorem rotationMatrix2D_mul_transpose (ζ : ℝ) :
    rotationMatrix2D ζ * (rotationMatrix2D ζ)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rotationMatrix2D_def, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply, Fin.reduceEq, ↓reduceIte]
  · calc
      Real.cos ζ * Real.cos ζ + -Real.sin ζ * -Real.sin ζ =
          Real.cos ζ ^ 2 + Real.sin ζ ^ 2 := by ring
      _ = 1 := Real.cos_sq_add_sin_sq ζ
  · ring
  · ring
  · calc
      Real.sin ζ * Real.sin ζ + Real.cos ζ * Real.cos ζ =
          Real.cos ζ ^ 2 + Real.sin ζ ^ 2 := by ring
      _ = 1 := Real.cos_sq_add_sin_sq ζ

/-- Modified 2D rotated Gaussian-weighted Griewank benchmark function
$f(\mathbf{x}, t) = f_{\mathrm{ref}}(R(\pi t / 4)\mathbf{x})
\exp(-\|\mathbf{x} - \mathbf{x}_0\|^2 / \ell)$. -/
noncomputable def modifiedGriewank
    (fRef : (Fin 2 → ℝ) → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (ℓ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  fRef (rotationMatrix2D (π * t / 4) *ᵥ x) * Real.exp (-(‖x - x₀‖ ^ 2) / ℓ)

/-- Unfolding equation for `modifiedGriewank`. -/
lemma modifiedGriewank_def
    (fRef : (Fin 2 → ℝ) → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (ℓ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    modifiedGriewank fRef x₀ ℓ x t =
      fRef (rotationMatrix2D (π * t / 4) *ᵥ x) * Real.exp (-(‖x - x₀‖ ^ 2) / ℓ) := by rfl

/-- Time-periodic invariance of the Griewank rotation matrix $R(\pi t / 4)$ with period $8$. -/
theorem rotationMatrix2D_griewank_period (t : ℝ) :
    rotationMatrix2D (π * (t + 8) / 4) = rotationMatrix2D (π * t / 4) := by
  have hangle : π * (t + 8) / 4 = π * t / 4 + 2 * π := by ring
  rw [hangle, rotationMatrix2D_def, rotationMatrix2D_def, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

/-- Time-periodicity of `modifiedGriewank` with period $8$. -/
theorem modifiedGriewank_period
    (fRef : (Fin 2 → ℝ) → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (ℓ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    modifiedGriewank fRef x₀ ℓ x (t + 8) = modifiedGriewank fRef x₀ ℓ x t := by
  rw [modifiedGriewank_def, modifiedGriewank_def, rotationMatrix2D_griewank_period]

/-- Higher-dimensional Hartmann time-dependent perturbation
$f_{\mathbf{x} t}(\mathbf{x}, t) = \mathbf{1}^\top [2\sin(t)\mathbf{x} - \sin^2(t)\mathbf{1}] =
\sum_{i=1}^d (2\sin(t) x_i - \sin^2(t))$. -/
noncomputable def hartmannTimePerturbation (d : ℕ) (x : Fin d → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin d, (2 * Real.sin t * x i - Real.sin t ^ 2)

/-- Unfolding equation for `hartmannTimePerturbation`. -/
lemma hartmannTimePerturbation_def (d : ℕ) (x : Fin d → ℝ) (t : ℝ) :
    hartmannTimePerturbation d x t = ∑ i : Fin d, (2 * Real.sin t * x i - Real.sin t ^ 2) := by
  rfl

/-- In dimension $d = 1$, `quadraticBase` plus `hartmannTimePerturbation` recovers `quadraticD`. -/
theorem quadraticBase_add_hartmannTimePerturbation_one (x t : ℝ) :
    quadraticBase x + hartmannTimePerturbation 1 (fun _ ↦ x) t = quadraticD x t := by
  rw [quadraticD_def, hartmannTimePerturbation_def, Fin.sum_univ_one]
  ring

/-- `hartmannTimePerturbation` is periodic in time with period $2\pi$. -/
theorem hartmannTimePerturbation_periodic (d : ℕ) (x : Fin d → ℝ) (t : ℝ) :
    hartmannTimePerturbation d x (t + 2 * π) = hartmannTimePerturbation d x t := by
  simp only [hartmannTimePerturbation_def, Real.sin_add_two_pi]

end SyntheticHD

/-! ### 3. Nonsmooth Functions and Canonical Subdifferentials -/

section AppendixNonsmoothSubgradients

private lemma hasDerivWithinAt_unique_of_uniqueDiffWithinAt
    {f : ℝ → ℝ} {s : Set ℝ} {x₀ d₁ d₂ : ℝ}
    (hu : UniqueDiffWithinAt ℝ s x₀)
    (h1 : HasDerivWithinAt f d₁ s x₀)
    (h2 : HasDerivWithinAt f d₂ s x₀) : d₁ = d₂ := by
  have heq := hu.eq h1.hasFDerivWithinAt h2.hasFDerivWithinAt
  have happ := congr_arg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) heq
  simpa using happ

/-- Nonsmooth test function $f(x) = \sin(|x|)$. -/
noncomputable def sinAbsFun (x : ℝ) : ℝ :=
  Real.sin |x|

/-- Unfolding equation for `sinAbsFun`. -/
lemma sinAbsFun_def (x : ℝ) :
    sinAbsFun x = Real.sin |x| := by rfl

/-- Evaluation of `sinAbsFun` at $x = 0$. -/
@[simp, grind =]
lemma sinAbsFun_zero : sinAbsFun 0 = 0 := by
  simp [sinAbsFun_def]

/-- Even symmetry $\sin(|-x|) = \sin(|x|)$ of `sinAbsFun`. -/
theorem sinAbsFun_neg (x : ℝ) : sinAbsFun (-x) = sinAbsFun x := by
  simp [sinAbsFun_def]

/-- On $(0, \infty)$, $f(x) = \sin(|x|)$ is differentiable with derivative $\cos x$. -/
theorem hasDerivAt_sinAbsFun_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt sinAbsFun (Real.cos x) x := by
  refine (Real.hasDerivAt_sin x).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  rw [sinAbsFun_def, abs_of_pos hy]

/-- On $(-\infty, 0)$, $f(x) = \sin(|x|)$ is differentiable with derivative $-\cos x$. -/
theorem hasDerivAt_sinAbsFun_neg {x : ℝ} (hx : x < 0) :
    HasDerivAt sinAbsFun (-Real.cos x) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ Real.sin (-y)) (-Real.cos x) x := by
    have hcomp : HasDerivAt (fun y : ℝ ↦ Real.sin (-y)) (Real.cos (-x) * -1) x :=
      (Real.hasDerivAt_sin (-x)).comp x (hasDerivAt_neg x)
    simpa [Real.cos_neg] using hcomp
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with y hy
  rw [sinAbsFun_def, abs_of_neg hy]

/-- Right-hand derivative of $f(x) = \sin(|x|)$ at $x = 0$ is $+1$. -/
theorem hasDerivWithinAt_sinAbsFun_Ici_zero :
    HasDerivWithinAt sinAbsFun 1 (Ici 0) 0 := by
  have hsin : HasDerivWithinAt Real.sin 1 (Ici 0) 0 := by
    simpa using (Real.hasDerivAt_sin 0).hasDerivWithinAt
  refine hsin.congr (fun x hx ↦ ?_) (by simp [sinAbsFun_def])
  rw [sinAbsFun_def, abs_of_nonneg (mem_Ici.mp hx)]

/-- Left-hand derivative of $f(x) = \sin(|x|)$ at $x = 0$ is $-1$. -/
theorem hasDerivWithinAt_sinAbsFun_Iic_zero :
    HasDerivWithinAt sinAbsFun (-1) (Iic 0) 0 := by
  have hsin : HasDerivWithinAt (fun x : ℝ ↦ Real.sin (-x)) (-1) (Iic 0) 0 := by
    have hd : HasDerivAt (fun x : ℝ ↦ Real.sin (-x)) (Real.cos (-0) * -1) 0 :=
      (Real.hasDerivAt_sin (-0)).comp 0 (hasDerivAt_neg 0)
    simpa using hd.hasDerivWithinAt
  refine hsin.congr (fun x hx ↦ ?_) (by simp [sinAbsFun_def])
  rw [sinAbsFun_def, abs_of_nonpos (mem_Iic.mp hx)]

/-- Nondifferentiability of $f(x) = \sin(|x|)$ at $x = 0$. -/
theorem not_differentiableAt_sinAbsFun_zero :
    ¬ DifferentiableAt ℝ sinAbsFun 0 := by
  intro hdiff
  have hd := hdiff.hasDerivAt
  have h1 : deriv sinAbsFun 0 = 1 :=
    hasDerivWithinAt_unique_of_uniqueDiffWithinAt
      (uniqueDiffOn_Ici 0 0 self_mem_Ici) hd.hasDerivWithinAt hasDerivWithinAt_sinAbsFun_Ici_zero
  have h2 : deriv sinAbsFun 0 = -1 :=
    hasDerivWithinAt_unique_of_uniqueDiffWithinAt
      (uniqueDiffOn_Iic 0 0 self_mem_Iic) hd.hasDerivWithinAt hasDerivWithinAt_sinAbsFun_Iic_zero
  linarith

/-- On all of $\mathbb{R}$, `sinAbsFun` admits no global subgradient at $x = 0$ (since
$\sin(|3\pi/2|) = -1 < 0$), showing why restriction to $[-1, 1]$ or $[-\pi, \pi]$ is needed. -/
theorem subdifferential_sinAbsFun_univ_zero_eq_empty :
    TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (fun x ↦ (sinAbsFun x : EReal)) 0 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun g hg ↦ ?_
  rw [TauCeti.mem_subdifferential_coe_iff] at hg
  have hsin_val : Real.sin (3 * π / 2) = -1 := by
    have hsplit : 3 * π / 2 = π / 2 + π := by ring
    rw [hsplit, Real.sin_add_pi, Real.sin_pi_div_two]
  have hpos : 0 < 3 * π / 2 := by positivity
  rcases le_total 0 g with hg0 | hg0
  · have h := hg (3 * π / 2)
    rw [sinAbsFun_zero, zero_add, sub_zero, LinearMap.mul_apply', sinAbsFun_def, abs_of_pos hpos,
      hsin_val] at h
    have hprod : 0 ≤ 3 * π / 2 * g := mul_nonneg hpos.le hg0
    linarith
  · have h := hg (-(3 * π / 2))
    rw [sinAbsFun_zero, zero_add, sub_zero, LinearMap.mul_apply', sinAbsFun_def, abs_neg,
      abs_of_pos hpos, hsin_val] at h
    have hprod : 0 ≤ -(3 * π / 2) * g := mul_nonneg_of_nonpos_of_nonpos (by linarith) hg0
    linarith

/-- Extended-real restriction of `sinAbsFun` to the symmetric interval $[-r, r]$, equal to
$(\sin(|x|) : \overline{\mathbb{R}})$ on $[-r, r]$ and $\top$ outside $[-r, r]$. -/
noncomputable def sinAbsFunOnIcc (r : ℝ) (x : ℝ) : EReal :=
  @ite EReal (x ∈ Icc (-r) r) (Classical.propDecidable _) (sinAbsFun x : EReal) ⊤

/-- On $[-r, r]$, `sinAbsFunOnIcc r x` equals `(sinAbsFun x : EReal)`. -/
@[simp]
lemma sinAbsFunOnIcc_of_mem {r x : ℝ} (hx : x ∈ Icc (-r) r) :
    sinAbsFunOnIcc r x = (sinAbsFun x : EReal) := by
  change @ite EReal (x ∈ Icc (-r) r) (Classical.propDecidable _) (sinAbsFun x : EReal) ⊤ = _
  split_ifs
  rfl

/-- Outside $[-r, r]$, `sinAbsFunOnIcc r x` equals `⊤`. -/
@[simp]
lemma sinAbsFunOnIcc_of_notMem {r x : ℝ} (hx : x ∉ Icc (-r) r) :
    sinAbsFunOnIcc r x = ⊤ := by
  change @ite EReal (x ∈ Icc (-r) r) (Classical.propDecidable _) (sinAbsFun x : EReal) ⊤ = _
  split_ifs
  rfl

/-- Subdifferential membership characterization for `sinAbsFunOnIcc r` at any $x \in [-r, r]$. -/
theorem mem_subdifferential_sinAbsFunOnIcc_iff {r x : ℝ} (hx : x ∈ Icc (-r) r) (g : ℝ) :
    g ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (sinAbsFunOnIcc r) x ↔
      ∀ y ∈ Icc (-r) r, sinAbsFun x + (y - x) * g ≤ sinAbsFun y := by
  classical
  have hfun : sinAbsFunOnIcc r = fun y ↦ if y ∈ Icc (-r) r then (sinAbsFun y : EReal) else ⊤ := by
    funext y
    by_cases hy : y ∈ Icc (-r) r <;> simp [hy]
  rw [hfun, TauCeti.mem_subdifferential_ite_iff (B := LinearMap.mul ℝ ℝ) hx]
  rfl

/-- Exact canonical subdifferential of $f(x) = \sin(|x|)$ restricted to $[-1, 1]$ at $x = 0$:
$g$ belongs to `TauCeti.subdifferential` at $0$ if and only if $g \in [-\sin 1, \sin 1]$. -/
theorem mem_subdifferential_sinAbsFun_Icc_one_iff (g : ℝ) :
    g ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (sinAbsFunOnIcc 1) 0 ↔
      g ∈ Icc (-Real.sin 1) (Real.sin 1) := by
  have h0mem : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [mem_subdifferential_sinAbsFunOnIcc_iff h0mem, mem_Icc]
  constructor
  · intro hg
    have h1 := hg 1 ⟨by norm_num, le_rfl⟩
    have hm1 := hg (-1) ⟨le_rfl, by norm_num⟩
    rw [sinAbsFun_zero, zero_add, sub_zero, one_mul, sinAbsFun_def, abs_one] at h1
    rw [sinAbsFun_zero, zero_add, sub_zero, neg_one_mul, sinAbsFun_def, abs_neg, abs_one] at hm1
    exact ⟨by linarith, h1⟩
  · rintro ⟨hg1, hg2⟩ y hy
    rw [sinAbsFun_zero, zero_add, sub_zero, sinAbsFun_def]
    have habs_le : |y| ≤ 1 := abs_le.mpr hy
    have habs_nonneg : 0 ≤ |y| := abs_nonneg y
    have h1_le_pi : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
    have hconc := strictConcaveOn_sin_Icc.concaveOn
    have hsin_ge : |y| * Real.sin 1 ≤ Real.sin |y| := by
      have h := @hconc.2 0 ⟨le_rfl, Real.pi_pos.le⟩ 1 ⟨zero_le_one, h1_le_pi⟩
        (1 - |y|) |y| (by linarith) habs_nonneg (by ring)
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.sin_zero] at h
      exact h
    have hgy : y * g ≤ |y| * Real.sin 1 := by
      have habs_g : |g| ≤ Real.sin 1 := abs_le.mpr ⟨hg1, hg2⟩
      calc
        y * g ≤ |y * g| := le_abs_self _
        _ = |y| * |g| := abs_mul y g
        _ ≤ |y| * Real.sin 1 := mul_le_mul_of_nonneg_left habs_g habs_nonneg
    exact hgy.trans hsin_ge

/-- The zero subgradient returned at the kink $x = 0$ belongs to the canonical
`TauCeti.subdifferential` of $f(x) = \sin(|x|)$ restricted to $[-1, 1]$. -/
theorem zero_mem_subdifferential_sinAbsFun_Icc :
    (0 : ℝ) ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (sinAbsFunOnIcc 1) 0 := by
  rw [mem_subdifferential_sinAbsFun_Icc_one_iff]
  have h1_lt_pi : (1 : ℝ) < π := by linarith [Real.pi_gt_three]
  have hsin_pos : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi zero_lt_one h1_lt_pi
  exact ⟨by linarith, hsin_pos.le⟩

/-- On the maximal symmetric nonnegativity interval $[-\pi, \pi]$, $0$ belongs to the canonical
`TauCeti.subdifferential` of $f(x) = \sin(|x|)$ at $x = 0$. -/
theorem zero_mem_subdifferential_sinAbsFun_Icc_pi :
    (0 : ℝ) ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (sinAbsFunOnIcc π) 0 := by
  have h0mem : (0 : ℝ) ∈ Icc (-π) π := ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  rw [mem_subdifferential_sinAbsFunOnIcc_iff h0mem]
  intro y hy
  rw [sinAbsFun_zero, zero_add, sub_zero, mul_zero, sinAbsFun_def]
  have habs : |y| ∈ Icc 0 π := ⟨abs_nonneg y, abs_le.mpr hy⟩
  exact Real.sin_nonneg_of_mem_Icc habs

/-- Nonsmooth convex test function $f(x) = \max(x, x^2)$. -/
def maxIdSqFun (x : ℝ) : ℝ :=
  max x (x ^ 2)

/-- Unfolding equation for `maxIdSqFun`. -/
lemma maxIdSqFun_def (x : ℝ) :
    maxIdSqFun x = max x (x ^ 2) := by rfl

/-- Evaluation of `maxIdSqFun` at $x = 0$. -/
@[simp, grind =]
lemma maxIdSqFun_zero : maxIdSqFun 0 = 0 := by
  simp [maxIdSqFun_def]

/-- Evaluation of `maxIdSqFun` at $x = 1$. -/
@[simp, grind =]
lemma maxIdSqFun_one : maxIdSqFun 1 = 1 := by
  simp [maxIdSqFun_def]

/-- On $(-\infty, 0]$, $f(x) = \max(x, x^2)$ equals $x^2$. -/
theorem maxIdSqFun_eq_sq_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    maxIdSqFun x = x ^ 2 := by
  rw [maxIdSqFun_def]
  exact max_eq_right (hx.trans (sq_nonneg x))

/-- On $[0, 1]$, $f(x) = \max(x, x^2)$ equals $x$. -/
theorem maxIdSqFun_eq_self_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    maxIdSqFun x = x := by
  rw [maxIdSqFun_def, max_eq_left]
  nlinarith [hx.1, hx.2]

/-- On $[1, \infty)$, $f(x) = \max(x, x^2)$ equals $x^2$. -/
theorem maxIdSqFun_eq_sq_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    maxIdSqFun x = x ^ 2 := by
  rw [maxIdSqFun_def, max_eq_right]
  nlinarith

/-- Global convexity of $f(x) = \max(x, x^2)$ on $\mathbb{R}$. -/
theorem convexOn_maxIdSqFun : ConvexOn ℝ univ maxIdSqFun := by
  have hsq : ConvexOn ℝ univ (fun x : ℝ ↦ x ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hdiff :
        a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 =
          a * b * (x - y) ^ 2 + (1 - (a + b)) * (a * x ^ 2 + b * y ^ 2) := by
      ring
    rw [hab, sub_self, zero_mul, add_zero] at hdiff
    have hnonneg : 0 ≤ a * b * (x - y) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))
    linarith
  have hmax : ConvexOn ℝ univ (fun x : ℝ ↦ max x (x ^ 2)) :=
    (convexOn_id convex_univ).sup hsq
  simpa only [funext maxIdSqFun_def] using hmax

/-- On $(-\infty, 0)$, $f(x) = \max(x, x^2)$ is differentiable with derivative $2x$. -/
theorem hasDerivAt_maxIdSqFun_lt_zero {x : ℝ} (hx : x < 0) :
    HasDerivAt maxIdSqFun (2 * x) x := by
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  refine hsq.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with y hy
  exact maxIdSqFun_eq_sq_of_nonpos hy.le

/-- On $(0, 1)$, $f(x) = \max(x, x^2)$ is differentiable with derivative $1$. -/
theorem hasDerivAt_maxIdSqFun_Ioo_zero_one {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt maxIdSqFun 1 x := by
  refine (hasDerivAt_id x).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact maxIdSqFun_eq_self_of_mem_Icc ⟨hy.1.le, hy.2.le⟩

/-- On $(1, \infty)$, $f(x) = \max(x, x^2)$ is differentiable with derivative $2x$. -/
theorem hasDerivAt_maxIdSqFun_gt_one {x : ℝ} (hx : 1 < x) :
    HasDerivAt maxIdSqFun (2 * x) x := by
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  refine hsq.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact maxIdSqFun_eq_sq_of_one_le hy.le

/-- Left-hand derivative of $f(x) = \max(x, x^2)$ at $x = 0$ on $(-\infty, 0]$ is $0$. -/
theorem hasDerivWithinAt_maxIdSqFun_Iic_zero :
    HasDerivWithinAt maxIdSqFun 0 (Iic 0) 0 := by
  have hsq : HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) 0 (Iic 0) 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt (s := Iic 0))
  refine hsq.congr (fun x hx ↦ maxIdSqFun_eq_sq_of_nonpos (mem_Iic.mp hx)) ?_
  simp

/-- Right-hand derivative of $f(x) = \max(x, x^2)$ at $x = 0$ on $[0, \infty)$ is $1$. -/
theorem hasDerivWithinAt_maxIdSqFun_Ici_zero :
    HasDerivWithinAt maxIdSqFun 1 (Ici 0) 0 := by
  refine (hasDerivWithinAt_id 0 (Ici (0 : ℝ))).congr_of_eventuallyEq ?_ maxIdSqFun_zero
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin] with y hy1 hy0
  exact maxIdSqFun_eq_self_of_mem_Icc ⟨hy0, hy1.le⟩

/-- Nondifferentiability of $f(x) = \max(x, x^2)$ at $x = 0$. -/
theorem not_differentiableAt_maxIdSqFun_zero :
    ¬ DifferentiableAt ℝ maxIdSqFun 0 := by
  intro hdiff
  have hd := hdiff.hasDerivAt
  have h1 : deriv maxIdSqFun 0 = 1 :=
    hasDerivWithinAt_unique_of_uniqueDiffWithinAt
      (uniqueDiffOn_Ici 0 0 self_mem_Ici)
      (hd.hasDerivWithinAt (s := Ici 0)) hasDerivWithinAt_maxIdSqFun_Ici_zero
  have h2 : deriv maxIdSqFun 0 = 0 :=
    hasDerivWithinAt_unique_of_uniqueDiffWithinAt
      (uniqueDiffOn_Iic 0 0 self_mem_Iic)
      (hd.hasDerivWithinAt (s := Iic 0)) hasDerivWithinAt_maxIdSqFun_Iic_zero
  linarith

/-- Left-hand derivative of $f(x) = \max(x, x^2)$ at $x = 1$ on $(-\infty, 1]$ is $1$. -/
theorem hasDerivWithinAt_maxIdSqFun_Iic_one :
    HasDerivWithinAt maxIdSqFun 1 (Iic 1) 1 := by
  refine (hasDerivWithinAt_id 1 (Iic (1 : ℝ))).congr_of_eventuallyEq ?_ maxIdSqFun_one
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin] with y hy0 hy1
  exact maxIdSqFun_eq_self_of_mem_Icc ⟨hy0.le, hy1⟩

/-- Right-hand derivative of $f(x) = \max(x, x^2)$ at $x = 1$ on $[1, \infty)$ is $2$. -/
theorem hasDerivWithinAt_maxIdSqFun_Ici_one :
    HasDerivWithinAt maxIdSqFun 2 (Ici 1) 1 := by
  have hsq : HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) 2 (Ici 1) 1 := by
    simpa using ((hasDerivAt_pow 2 (1 : ℝ)).hasDerivWithinAt (s := Ici 1))
  refine hsq.congr (fun x hx ↦ maxIdSqFun_eq_sq_of_one_le (mem_Ici.mp hx)) ?_
  simp

/-- Nondifferentiability of $f(x) = \max(x, x^2)$ at $x = 1$. -/
theorem not_differentiableAt_maxIdSqFun_one :
    ¬ DifferentiableAt ℝ maxIdSqFun 1 := by
  intro hdiff
  have hd := hdiff.hasDerivAt
  have h1 : deriv maxIdSqFun 1 = 1 :=
    hasDerivWithinAt_unique_of_uniqueDiffWithinAt
      (uniqueDiffOn_Iic 1 1 self_mem_Iic)
      (hd.hasDerivWithinAt (s := Iic 1)) hasDerivWithinAt_maxIdSqFun_Iic_one
  have h2 : deriv maxIdSqFun 1 = 2 :=
    hasDerivWithinAt_unique_of_uniqueDiffWithinAt
      (uniqueDiffOn_Ici 1 1 self_mem_Ici)
      (hd.hasDerivWithinAt (s := Ici 1)) hasDerivWithinAt_maxIdSqFun_Ici_one
  linarith

/-- Exact canonical subdifferential of $f(x) = \max(x, x^2)$ at $x = 0$:
$g$ belongs to `TauCeti.subdifferential` at $0$ if and only if $g \in [0, 1]$. -/
theorem mem_subdifferential_maxIdSqFun_zero_iff (g : ℝ) :
    g ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (fun x ↦ (maxIdSqFun x : EReal)) 0 ↔
      g ∈ Icc (0 : ℝ) 1 := by
  rw [TauCeti.mem_subdifferential_coe_iff, mem_Icc]
  constructor
  · intro hg
    have hpos := hg (1 / 2)
    have hval1 : maxIdSqFun (1 / 2) = 1 / 2 :=
      maxIdSqFun_eq_self_of_mem_Icc ⟨by norm_num, by norm_num⟩
    simp only [maxIdSqFun_zero, zero_add, sub_zero, LinearMap.mul_apply', hval1] at hpos
    have h1 : g ≤ 1 := by linarith
    have h0 : 0 ≤ g := by
      by_contra hlt
      push Not at hlt
      have htest := hg (g / 2)
      have hg2_nonpos : g / 2 ≤ 0 := by linarith
      simp only [maxIdSqFun_zero, zero_add, sub_zero, LinearMap.mul_apply',
        maxIdSqFun_eq_sq_of_nonpos hg2_nonpos] at htest
      nlinarith
    exact ⟨h0, h1⟩
  · rintro ⟨hg0, hg1⟩ y
    rw [maxIdSqFun_zero, zero_add, sub_zero, LinearMap.mul_apply', maxIdSqFun_def]
    rcases le_total 0 y with hy | hy
    · have hle : y * g ≤ y := by nlinarith
      exact hle.trans (le_max_left y (y ^ 2))
    · have hgy : y * g ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hy hg0
      exact hgy.trans ((sq_nonneg y).trans (le_max_right y (y ^ 2)))

/-- Set-equality form of the canonical subdifferential of $f(x) = \max(x, x^2)$ at $x = 0$. -/
theorem subdifferential_maxIdSqFun_zero_eq :
    TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (fun x ↦ (maxIdSqFun x : EReal)) 0 =
      Icc (0 : ℝ) 1 :=
  Set.ext mem_subdifferential_maxIdSqFun_zero_iff

/-- Exact canonical subdifferential of $f(x) = \max(x, x^2)$ at $x = 1$:
$g$ belongs to `TauCeti.subdifferential` at $1$ if and only if $g \in [1, 2]$. -/
theorem mem_subdifferential_maxIdSqFun_one_iff (g : ℝ) :
    g ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (fun x ↦ (maxIdSqFun x : EReal)) 1 ↔
      g ∈ Icc (1 : ℝ) 2 := by
  rw [TauCeti.mem_subdifferential_coe_iff, mem_Icc]
  constructor
  · intro hg
    have hleft := hg 0
    simp only [maxIdSqFun_one, maxIdSqFun_zero, zero_sub, LinearMap.mul_apply'] at hleft
    have hg1 : 1 ≤ g := by linarith
    have hg2 : g ≤ 2 := by
      by_contra hgt
      push Not at hgt
      have htest := hg (g / 2)
      have hg2_ge : 1 ≤ g / 2 := by linarith
      simp only [maxIdSqFun_one, LinearMap.mul_apply',
        maxIdSqFun_eq_sq_of_one_le hg2_ge] at htest
      have hsq : 1 + (g / 2 - 1) * g - (g / 2) ^ 2 = (g / 2 - 1) ^ 2 := by ring
      have hpos : 0 < (g / 2 - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
      linarith
    exact ⟨hg1, hg2⟩
  · rintro ⟨hg1, hg2⟩ y
    rw [maxIdSqFun_one, LinearMap.mul_apply', maxIdSqFun_def]
    rcases le_total y 1 with hy | hy
    · have hle : 1 + (y - 1) * g ≤ y := by nlinarith
      exact hle.trans (le_max_left y (y ^ 2))
    · have hle : 1 + (y - 1) * g ≤ y ^ 2 := by
        have hdiff : y ^ 2 - (1 + (y - 1) * g) = (y - 1) * (y + 1 - g) := by ring
        have hnonneg : 0 ≤ (y - 1) * (y + 1 - g) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      exact hle.trans (le_max_right y (y ^ 2))

/-- Set-equality form of the canonical subdifferential of $f(x) = \max(x, x^2)$ at $x = 1$. -/
theorem subdifferential_maxIdSqFun_one_eq :
    TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (fun x ↦ (maxIdSqFun x : EReal)) 1 =
      Icc (1 : ℝ) 2 :=
  Set.ext mem_subdifferential_maxIdSqFun_one_iff

/-- The midpoint subgradient $g = 1/2$ belongs to the canonical `TauCeti.subdifferential` of
$f(x) = \max(x, x^2)$ at $x = 0$. -/
theorem half_mem_subdifferential_maxIdSqFun_zero :
    (1 / 2 : ℝ) ∈
      TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (fun x ↦ (maxIdSqFun x : EReal)) 0 := by
  rw [mem_subdifferential_maxIdSqFun_zero_iff]
  constructor <;> norm_num

/-- The midpoint subgradient $g = 3/2$ belongs to the canonical `TauCeti.subdifferential` of
$f(x) = \max(x, x^2)$ at $x = 1$. -/
theorem three_halves_mem_subdifferential_maxIdSqFun_one :
    (3 / 2 : ℝ) ∈
      TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (fun x ↦ (maxIdSqFun x : EReal)) 1 := by
  rw [mem_subdifferential_maxIdSqFun_one_iff]
  constructor <;> norm_num

end AppendixNonsmoothSubgradients

end Papers.arxiv_2105_09824
