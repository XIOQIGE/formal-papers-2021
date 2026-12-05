module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Partha Guha, Sudip Garai, "Integrable
   modulation, curl forces and parametric Kapitza equation with trapping and escaping",
   arXiv:2104.06319 (v1), https://arxiv.org/abs/2104.06319. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.NullLagrangian
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Parametric Kapitza Equation and Integrable Modulation

This module formalizes Section 3 of Partha Guha and Sudip Garai, *"Integrable modulation, curl
forces and parametric Kapitza equation with trapping and escaping"* (`arXiv:2104.06319v1`) under
standard Lean axioms:

1. **Linearized Kapitza rotating shaft system and Merkin instability**:
   The constant-coefficient Kapitza shaft system $\ddot{x} + a y + b x = 0$,
   $\ddot{y} - a x + b y = 0$, the symmetric potential matrix $B = \mathrm{diag}(b, b)$ and
   skew-symmetric curl-force matrix $A$, the characteristic determinant
   $\det((\lambda^2 + b)I + A) = (\lambda^2 + b)^2 + a^2$, the instability theorem for $a \neq 0$,
   and the constant-coefficient saddle Lagrangian and Hamiltonian formulations.
2. **Parametric Kapitza system (Propositions 3.1 and 3.2)**:
   The time-dependent simple saddle potential $g_1(t, x, y) = \frac{1}{2}\omega(t)(x^2 - y^2)$
   and rotated saddle potential $g_1^r(t, x, y) = \omega(t) x y$, the parametric Kapitza
   Lagrangian, its Euler-Lagrange equations (Proposition 3.1), and conservation of the two
   first integrals $I_1$ and $I_2$ (Proposition 3.2).
3. **Generalized parametric Kapitza system for the monkey saddle (Proposition 3.3)**:
   The monkey saddle potential $\tilde{g}_2(x, y) = \frac{1}{3}x^3 - x y^2$ and its rotated
   companion $g_2^r(x, y) = x^2 y - \frac{1}{3}y^3$, the generalized parametric Kapitza system,
   and conservation of its cubic-velocity first integrals $I_1$ and $I_2$ (Proposition 3.3).
4. **Hamiltonian formulation, Legendre pullback, and Poisson involution (Propositions 3.4 & 3.5)**:
   The Legendre transformation $p_x = \dot{x}/\omega(t)$, $p_y = -\dot{y}/\omega(t)$, the
   modulated Hamiltonians $\mathcal{H} = \omega(t)\tilde{I}_1$ and
   $\mathcal{H}_{MS} = \omega(t)I_1$, equivalence of Hamilton's canonical equations with the
   parametric and generalized parametric Kapitza systems, vanishing of the canonical 2-DOF
   Poisson brackets $\{\tilde{I}_1, \tilde{I}_2\} = 0$ and $\{\mathcal{H}_1, \mathcal{H}_2\} = 0$,
   and concrete counterexamples documenting the sign discrepancies in the printed source text.
-/

@[expose] public section

namespace Papers.arxiv_2104_06319

open Real TauCeti

private theorem deriv_poly3 (c₀ c₁ c₂ c₃ u : ℝ) :
    deriv (fun z : ℝ ↦ c₀ + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3) u =
      c₁ + 2 * c₂ * u + 3 * c₃ * u ^ 2 := by
  have h : HasDerivAt (fun z : ℝ ↦ c₀ + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3)
      (c₁ + 2 * c₂ * u + 3 * c₃ * u ^ 2) u := by
    convert (((hasDerivAt_const u c₀).add ((hasDerivAt_id' u).const_mul c₁)).add
      ((hasDerivAt_pow 2 u).const_mul c₂)).add ((hasDerivAt_pow 3 u).const_mul c₃) using 1
    push_cast
    ring
  exact h.deriv

private theorem hasDerivAt_sq {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    HasDerivAt (fun s ↦ (f s) ^ 2) (2 * f t * deriv f t) t := by
  convert hf.hasDerivAt.pow 2 using 1
  push_cast
  ring

private theorem hasDerivAt_cube {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    HasDerivAt (fun s ↦ (f s) ^ 3) (3 * (f t) ^ 2 * deriv f t) t := by
  convert hf.hasDerivAt.pow 3 using 1

/-!
## 1. Linearized Kapitza Rotating Shaft Equation and Merkin Instability
-/

/-- First component residual $\ddot{x}(t) + a y(t) + b x(t)$ of the linearized Kapitza rotating
shaft system. -/
noncomputable def kapitzaLinearXResidual (a b : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv x) t + a * y t + b * x t

theorem kapitzaLinearXResidual_def (a b : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    kapitzaLinearXResidual a b x y t = deriv (deriv x) t + a * y t + b * x t := rfl

@[simp]
theorem kapitzaLinearXResidual_apply (a b : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    kapitzaLinearXResidual a b x y t = deriv (deriv x) t + a * y t + b * x t := rfl

/-- Second component residual $\ddot{y}(t) - a x(t) + b y(t)$ of the linearized Kapitza rotating
shaft system. -/
noncomputable def kapitzaLinearYResidual (a b : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv y) t - a * x t + b * y t

theorem kapitzaLinearYResidual_def (a b : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    kapitzaLinearYResidual a b x y t = deriv (deriv y) t - a * x t + b * y t := rfl

@[simp]
theorem kapitzaLinearYResidual_apply (a b : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    kapitzaLinearYResidual a b x y t = deriv (deriv y) t - a * x t + b * y t := rfl

/-- Pointwise solution predicate for the linearized Kapitza rotating shaft system
$\ddot{x} + a y + b x = 0$, $\ddot{y} - a x + b y = 0$. -/
def IsKapitzaLinearSolution (a b : ℝ) (x y : ℝ → ℝ) (t : ℝ) : Prop :=
  kapitzaLinearXResidual a b x y t = 0 ∧ kapitzaLinearYResidual a b x y t = 0

theorem isKapitzaLinearSolution_def (a b : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    IsKapitzaLinearSolution a b x y t ↔
      kapitzaLinearXResidual a b x y t = 0 ∧ kapitzaLinearYResidual a b x y t = 0 := Iff.rfl

@[simp]
theorem isKapitzaLinearSolution_iff (a b : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    IsKapitzaLinearSolution a b x y t ↔
      deriv (deriv x) t + a * y t + b * x t = 0 ∧
        deriv (deriv y) t - a * x t + b * y t = 0 := Iff.rfl

/-- Diagonal isotropic potential matrix $B = \mathrm{diag}(b, b)$ of the linearized Kapitza
system. -/
def kapitzaPotentialMatrix (b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![b, 0], ![0, b]]

theorem kapitzaPotentialMatrix_def (b : ℝ) :
    kapitzaPotentialMatrix b = Matrix.of ![![b, 0], ![0, b]] := rfl

/-- Skew-symmetric nonconservative positional curl-force matrix
$A = \begin{pmatrix} 0 & a \\ -a & 0 \end{pmatrix}$ of the linearized Kapitza system. -/
def kapitzaCurlMatrix (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, a], ![-a, 0]]

theorem kapitzaCurlMatrix_def (a : ℝ) :
    kapitzaCurlMatrix a = Matrix.of ![![0, a], ![-a, 0]] := rfl

/-- The potential matrix $B = \mathrm{diag}(b, b)$ is symmetric. -/
@[simp]
theorem kapitzaPotentialMatrix_transpose (b : ℝ) :
    (kapitzaPotentialMatrix b).transpose = kapitzaPotentialMatrix b := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The nonconservative curl matrix $A$ is skew-symmetric ($A^T = -A$). -/
@[simp]
theorem kapitzaCurlMatrix_transpose (a : ℝ) :
    (kapitzaCurlMatrix a).transpose = -kapitzaCurlMatrix a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kapitzaCurlMatrix]

/-- Characteristic determinant $\det((\lambda^2 + b)I + A) = (\lambda^2 + b)^2 + a^2$ of the
linearized Kapitza shaft equation over $\mathbb{C}$. -/
theorem det_kapitzaCurlMatrix_charPoly (a b : ℝ) (lam : ℂ) :
    (((lam ^ 2 + (b : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (kapitzaCurlMatrix a).map Complex.ofReal).det) =
      (lam ^ 2 + (b : ℂ)) ^ 2 + (a : ℂ) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [kapitzaCurlMatrix]
  ring

/-- Merkin-Kapitza circulatory instability: when the curl-force coefficient $a \neq 0$, any root
$\lambda \in \mathbb{C}$ of the characteristic equation $(\lambda^2 + b)^2 + a^2 = 0$ satisfies
$\mathrm{Re}(\lambda^2) = -b$ and $\mathrm{Im}(\lambda^2) = a \lor \mathrm{Im}(\lambda^2) = -a$;
in particular $\mathrm{Im}(\lambda^2) \neq 0$ and $\lambda$ lies neither on the real axis nor on
the imaginary axis ($\mathrm{Re}(\lambda) \neq 0 \land \mathrm{Im}(\lambda) \neq 0$). -/
theorem kapitza_charPoly_instability {a b : ℝ} (ha : a ≠ 0) {lam : ℂ}
    (hchar : (lam ^ 2 + (b : ℂ)) ^ 2 + (a : ℂ) ^ 2 = 0) :
    (lam ^ 2).re = -b ∧
      ((lam ^ 2).im = a ∨ (lam ^ 2).im = -a) ∧
      (lam ^ 2).im ≠ 0 ∧
      (lam.re ≠ 0 ∧ lam.im ≠ 0) := by
  have hre : ((lam ^ 2 + (b : ℂ)) ^ 2 + (a : ℂ) ^ 2).re = 0 := by
    rw [hchar, Complex.zero_re]
  have him : ((lam ^ 2 + (b : ℂ)) ^ 2 + (a : ℂ) ^ 2).im = 0 := by
    rw [hchar, Complex.zero_im]
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.mul_im] at hre him
  set u := lam.re * lam.re - lam.im * lam.im + b
  set v := lam.re * lam.im + lam.im * lam.re
  have him' : 2 * u * v = 0 := by linarith
  have hre' : u * u - v * v + a * a = 0 := by linarith
  have hv_ne : v ≠ 0 := by
    intro hv0
    have : a * a = 0 := by nlinarith
    exact ha (mul_self_eq_zero.mp this)
  have hu0 : u = 0 := by
    rcases mul_eq_zero.mp him' with h2u | hv
    · linarith
    · exact absurd hv hv_ne
  have hva : (v - a) * (v + a) = 0 := by nlinarith
  have hv_cases : v = a ∨ v = -a := by
    rcases mul_eq_zero.mp hva with h1 | h2
    · left; linarith
    · right; linarith
  have hlam2_re : (lam ^ 2).re = -b := by
    simp only [sq, Complex.mul_re]
    linarith
  have hlam2_im : (lam ^ 2).im = v := by
    simp only [sq, Complex.mul_im, v]
  refine ⟨hlam2_re, ?_, ?_, ?_⟩
  · rwa [hlam2_im]
  · rw [hlam2_im]
    exact hv_ne
  · refine ⟨fun hre0 ↦ hv_ne (by simp [v, hre0]), fun him0 ↦ hv_ne (by simp [v, him0])⟩

/-- Constant-coefficient anisotropic saddle Lagrangian
$L = \frac{1}{2}(\dot{x}^2 - \dot{y}^2) - \frac{1}{2}a(x^2 - y^2) - b x y$. -/
noncomputable def kapitzaSaddleLagrangian (a b : ℝ) (x y vx vy : ℝ) : ℝ :=
  (1 / 2) * (vx ^ 2 - vy ^ 2) - (1 / 2) * a * (x ^ 2 - y ^ 2) - b * x * y

theorem kapitzaSaddleLagrangian_def (a b : ℝ) (x y vx vy : ℝ) :
    kapitzaSaddleLagrangian a b x y vx vy =
      (1 / 2) * (vx ^ 2 - vy ^ 2) - (1 / 2) * a * (x ^ 2 - y ^ 2) - b * x * y := rfl

/-- Constant-coefficient anisotropic saddle Hamiltonian
$H = \frac{1}{2}(p_x^2 - p_y^2) + \frac{1}{2}a(x^2 - y^2) + b x y$. -/
noncomputable def kapitzaSaddleHamiltonian (a b : ℝ) (x y px py : ℝ) : ℝ :=
  (1 / 2) * (px ^ 2 - py ^ 2) + (1 / 2) * a * (x ^ 2 - y ^ 2) + b * x * y

theorem kapitzaSaddleHamiltonian_def (a b : ℝ) (x y px py : ℝ) :
    kapitzaSaddleHamiltonian a b x y px py =
      (1 / 2) * (px ^ 2 - py ^ 2) + (1 / 2) * a * (x ^ 2 - y ^ 2) + b * x * y := rfl

/-- Partial derivative $\partial L / \partial \dot{x} = \dot{x}$ of the constant-coefficient
Kapitza saddle Lagrangian. -/
@[simp]
theorem deriv_kapitzaSaddleLagrangian_vx (a b x y vx vy : ℝ) :
    deriv (fun w ↦ kapitzaSaddleLagrangian a b x y w vy) vx = vx := by
  have heq : (fun w ↦ kapitzaSaddleLagrangian a b x y w vy) =
      fun z ↦ (-(1 / 2) * vy ^ 2 - (1 / 2) * a * (x ^ 2 - y ^ 2) - b * x * y) +
        0 * z + (1 / 2) * z ^ 2 + 0 * z ^ 3 := by
    ext z; unfold kapitzaSaddleLagrangian; ring
  rw [heq, deriv_poly3]; ring

/-- Partial derivative $\partial L / \partial x = -a x - b y$ of the constant-coefficient
Kapitza saddle Lagrangian. -/
@[simp]
theorem deriv_kapitzaSaddleLagrangian_x (a b x y vx vy : ℝ) :
    deriv (fun qx ↦ kapitzaSaddleLagrangian a b qx y vx vy) x = -a * x - b * y := by
  have heq : (fun qx ↦ kapitzaSaddleLagrangian a b qx y vx vy) =
      fun z ↦ ((1 / 2) * (vx ^ 2 - vy ^ 2) + (1 / 2) * a * y ^ 2) +
        (-b * y) * z + (-(1 / 2) * a) * z ^ 2 + 0 * z ^ 3 := by
    ext z; unfold kapitzaSaddleLagrangian; ring
  rw [heq, deriv_poly3]; ring

/-- Partial derivative $\partial L / \partial \dot{y} = -\dot{y}$ of the constant-coefficient
Kapitza saddle Lagrangian. -/
@[simp]
theorem deriv_kapitzaSaddleLagrangian_vy (a b x y vx vy : ℝ) :
    deriv (fun w ↦ kapitzaSaddleLagrangian a b x y vx w) vy = -vy := by
  have heq : (fun w ↦ kapitzaSaddleLagrangian a b x y vx w) =
      fun z ↦ ((1 / 2) * vx ^ 2 - (1 / 2) * a * (x ^ 2 - y ^ 2) - b * x * y) +
        0 * z + (-(1 / 2)) * z ^ 2 + 0 * z ^ 3 := by
    ext z; unfold kapitzaSaddleLagrangian; ring
  rw [heq, deriv_poly3]; ring

/-- Partial derivative $\partial L / \partial y = a y - b x$ of the constant-coefficient
Kapitza saddle Lagrangian. -/
@[simp]
theorem deriv_kapitzaSaddleLagrangian_y (a b x y vx vy : ℝ) :
    deriv (fun qy ↦ kapitzaSaddleLagrangian a b x qy vx vy) y = a * y - b * x := by
  have heq : (fun qy ↦ kapitzaSaddleLagrangian a b x qy vx vy) =
      fun z ↦ ((1 / 2) * (vx ^ 2 - vy ^ 2) - (1 / 2) * a * x ^ 2) +
        (-b * x) * z + ((1 / 2) * a) * z ^ 2 + 0 * z ^ 3 := by
    ext z; unfold kapitzaSaddleLagrangian; ring
  rw [heq, deriv_poly3]; ring

/-- The Euler-Lagrange equations of `kapitzaSaddleLagrangian a b` yield the linearized Kapitza
system with parameters swapped ($\ddot{x} + b y + a x = 0$ and $\ddot{y} - b x + a y = 0$,
matching $a = b$ for equal coefficients). -/
theorem kapitzaSaddleLagrangian_eulerLagrange_iff (a b : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    (deriv (fun s ↦ deriv (fun vx ↦
        kapitzaSaddleLagrangian a b (x s) (y s) vx (deriv y s)) (deriv x s)) t -
      deriv (fun qx ↦
        kapitzaSaddleLagrangian a b qx (y t) (deriv x t) (deriv y t)) (x t) = 0 ∧
     deriv (fun s ↦ deriv (fun vy ↦
        kapitzaSaddleLagrangian a b (x s) (y s) (deriv x s) vy) (deriv y s)) t -
      deriv (fun qy ↦
        kapitzaSaddleLagrangian a b (x t) qy (deriv x t) (deriv y t)) (y t) = 0) ↔
    IsKapitzaLinearSolution b a x y t := by
  simp only [deriv_kapitzaSaddleLagrangian_vx, deriv_kapitzaSaddleLagrangian_x,
    deriv_kapitzaSaddleLagrangian_vy, deriv_kapitzaSaddleLagrangian_y,
    isKapitzaLinearSolution_iff]
  have hneg : deriv (fun s ↦ -deriv y s) t = -deriv (deriv y) t := deriv.neg
  rw [hneg]
  exact ⟨fun ⟨hx, hy⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨hx, hy⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Counterexample to the literal claim in `parametric_curl_force_v9.tex:359-362` that
`kapitzaSaddleLagrangian a b` yields Eq. (3.1) (`IsKapitzaLinearSolution a b`) when $a \neq b$:
for $a = 1, b = 0$, the trajectory $x(s) = 1 - \frac{1}{2} s^2$, $y(s) = 0$ satisfies the
Euler-Lagrange equations of `kapitzaSaddleLagrangian 1 0` at $t = 0$, yet violates Eq. (3.1)
(`IsKapitzaLinearSolution 1 0`) because $a$ and $b$ are swapped in Eq. (3.2). -/
theorem kapitzaSaddleLagrangian_eulerLagrange_ne_eq_3_1_counterexample :
    ∃ (x y : ℝ → ℝ),
      (deriv (fun s ↦ deriv (fun vx ↦
          kapitzaSaddleLagrangian 1 0 (x s) (y s) vx (deriv y s)) (deriv x s)) 0 -
        deriv (fun qx ↦
          kapitzaSaddleLagrangian 1 0 qx (y 0) (deriv x 0) (deriv y 0)) (x 0) = 0 ∧
       deriv (fun s ↦ deriv (fun vy ↦
          kapitzaSaddleLagrangian 1 0 (x s) (y s) (deriv x s) vy) (deriv y s)) 0 -
        deriv (fun qy ↦
          kapitzaSaddleLagrangian 1 0 (x 0) qy (deriv x 0) (deriv y 0)) (y 0) = 0) ∧
      ¬ IsKapitzaLinearSolution 1 0 x y 0 := by
  refine ⟨fun s ↦ 1 - (1 / 2 : ℝ) * s ^ 2, fun _ ↦ 0, ?_, ?_⟩
  · rw [kapitzaSaddleLagrangian_eulerLagrange_iff, isKapitzaLinearSolution_iff]
    have hdx : deriv (fun s : ℝ ↦ 1 - (1 / 2 : ℝ) * s ^ 2) = fun s ↦ -s := by
      ext s
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 - (1 / 2 : ℝ) * u ^ 2) (-s) s := by
        have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s := by
          simpa using hasDerivAt_pow 2 s
        have hm := hp.const_mul (1 / 2 : ℝ)
        refine ((hasDerivAt_const s (1 : ℝ)).sub hm).congr_deriv ?_; ring
      exact h1.deriv
    have hddx : deriv (deriv (fun s : ℝ ↦ 1 - (1 / 2 : ℝ) * s ^ 2)) 0 = -1 := by
      rw [hdx]; exact (hasDerivAt_id (0 : ℝ)).neg.deriv
    have hdy : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by ext s; simp
    have hddy : deriv (deriv (fun _ : ℝ ↦ (0 : ℝ))) 0 = 0 := by rw [hdy]; simp
    rw [hddx, hddy]; norm_num
  · rw [isKapitzaLinearSolution_iff]
    have hdx : deriv (fun s : ℝ ↦ 1 - (1 / 2 : ℝ) * s ^ 2) = fun s ↦ -s := by
      ext s
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 - (1 / 2 : ℝ) * u ^ 2) (-s) s := by
        have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s := by
          simpa using hasDerivAt_pow 2 s
        have hm := hp.const_mul (1 / 2 : ℝ)
        refine ((hasDerivAt_const s (1 : ℝ)).sub hm).congr_deriv ?_; ring
      exact h1.deriv
    have hddx : deriv (deriv (fun s : ℝ ↦ 1 - (1 / 2 : ℝ) * s ^ 2)) 0 = -1 := by
      rw [hdx]; exact (hasDerivAt_id (0 : ℝ)).neg.deriv
    rw [hddx]; norm_num

/-- Partial derivatives of the constant-coefficient Kapitza saddle Hamiltonian. -/
theorem deriv_kapitzaSaddleHamiltonian (a b x y px py : ℝ) :
    deriv (fun kx ↦ kapitzaSaddleHamiltonian a b x y kx py) px = px ∧
      -deriv (fun qx ↦ kapitzaSaddleHamiltonian a b qx y px py) x = -a * x - b * y ∧
      deriv (fun ky ↦ kapitzaSaddleHamiltonian a b x y px ky) py = -py ∧
      -deriv (fun qy ↦ kapitzaSaddleHamiltonian a b x qy px py) y = a * y - b * x := by
  have hpx : (fun kx ↦ kapitzaSaddleHamiltonian a b x y kx py) =
      fun z ↦ (-(1 / 2) * py ^ 2 + (1 / 2) * a * (x ^ 2 - y ^ 2) + b * x * y) +
        0 * z + (1 / 2) * z ^ 2 + 0 * z ^ 3 := by
    ext z; unfold kapitzaSaddleHamiltonian; ring
  have hx : (fun qx ↦ kapitzaSaddleHamiltonian a b qx y px py) =
      fun z ↦ ((1 / 2) * (px ^ 2 - py ^ 2) - (1 / 2) * a * y ^ 2) +
        (b * y) * z + ((1 / 2) * a) * z ^ 2 + 0 * z ^ 3 := by
    ext z; unfold kapitzaSaddleHamiltonian; ring
  have hpy : (fun ky ↦ kapitzaSaddleHamiltonian a b x y px ky) =
      fun z ↦ ((1 / 2) * px ^ 2 + (1 / 2) * a * (x ^ 2 - y ^ 2) + b * x * y) +
        0 * z + (-(1 / 2)) * z ^ 2 + 0 * z ^ 3 := by
    ext z; unfold kapitzaSaddleHamiltonian; ring
  have hy : (fun qy ↦ kapitzaSaddleHamiltonian a b x qy px py) =
      fun z ↦ ((1 / 2) * (px ^ 2 - py ^ 2) + (1 / 2) * a * x ^ 2) +
        (b * x) * z + (-(1 / 2) * a) * z ^ 2 + 0 * z ^ 3 := by
    ext z; unfold kapitzaSaddleHamiltonian; ring
  rw [hpx, hx, hpy, hy, deriv_poly3, deriv_poly3, deriv_poly3, deriv_poly3]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-!
## 2. Parametric Kapitza Equation, Proposition 3.1, and Proposition 3.2
-/

/-- Time-dependent simple saddle potential $g_1(t, x, y) = \frac{1}{2}\omega(t)(x^2 - y^2)$. -/
noncomputable def simpleSaddlePotential (ω : ℝ → ℝ) (t x y : ℝ) : ℝ :=
  (1 / 2) * ω t * (x ^ 2 - y ^ 2)

theorem simpleSaddlePotential_def (ω : ℝ → ℝ) (t x y : ℝ) :
    simpleSaddlePotential ω t x y = (1 / 2) * ω t * (x ^ 2 - y ^ 2) := rfl

@[simp]
theorem simpleSaddlePotential_apply (ω : ℝ → ℝ) (t x y : ℝ) :
    simpleSaddlePotential ω t x y = (1 / 2) * ω t * (x ^ 2 - y ^ 2) := rfl

/-- Rotated time-dependent simple saddle potential $g_1^r(t, x, y) = \omega(t) x y$. -/
noncomputable def rotatedSimpleSaddlePotential (ω : ℝ → ℝ) (t x y : ℝ) : ℝ :=
  ω t * x * y

theorem rotatedSimpleSaddlePotential_def (ω : ℝ → ℝ) (t x y : ℝ) :
    rotatedSimpleSaddlePotential ω t x y = ω t * x * y := rfl

@[simp]
theorem rotatedSimpleSaddlePotential_apply (ω : ℝ → ℝ) (t x y : ℝ) :
    rotatedSimpleSaddlePotential ω t x y = ω t * x * y := rfl

/-- First component residual $\frac{d}{dt}(\dot{x}/\omega(t)) + \omega(t)x(t) + \omega(t)y(t)$ of
the parametric Kapitza system. -/
noncomputable def parametricKapitzaXResidual (ω x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun s ↦ deriv x s / ω s) t + ω t * x t + ω t * y t

theorem parametricKapitzaXResidual_def (ω x y : ℝ → ℝ) (t : ℝ) :
    parametricKapitzaXResidual ω x y t =
      deriv (fun s ↦ deriv x s / ω s) t + ω t * x t + ω t * y t := rfl

@[simp]
theorem parametricKapitzaXResidual_apply (ω x y : ℝ → ℝ) (t : ℝ) :
    parametricKapitzaXResidual ω x y t =
      deriv (fun s ↦ deriv x s / ω s) t + ω t * x t + ω t * y t := rfl

/-- Second component residual $\frac{d}{dt}(\dot{y}/\omega(t)) + \omega(t)y(t) - \omega(t)x(t)$ of
the parametric Kapitza system. -/
noncomputable def parametricKapitzaYResidual (ω x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun s ↦ deriv y s / ω s) t + ω t * y t - ω t * x t

theorem parametricKapitzaYResidual_def (ω x y : ℝ → ℝ) (t : ℝ) :
    parametricKapitzaYResidual ω x y t =
      deriv (fun s ↦ deriv y s / ω s) t + ω t * y t - ω t * x t := rfl

@[simp]
theorem parametricKapitzaYResidual_apply (ω x y : ℝ → ℝ) (t : ℝ) :
    parametricKapitzaYResidual ω x y t =
      deriv (fun s ↦ deriv y s / ω s) t + ω t * y t - ω t * x t := rfl

/-- Pointwise solution predicate for the parametric Kapitza system
$\frac{d}{dt}(\dot{x}/\omega(t)) + \omega(t)x + \omega(t)y = 0$,
$\frac{d}{dt}(\dot{y}/\omega(t)) + \omega(t)y - \omega(t)x = 0$. -/
def IsParametricKapitzaSolution (ω x y : ℝ → ℝ) (t : ℝ) : Prop :=
  parametricKapitzaXResidual ω x y t = 0 ∧ parametricKapitzaYResidual ω x y t = 0

theorem isParametricKapitzaSolution_def (ω x y : ℝ → ℝ) (t : ℝ) :
    IsParametricKapitzaSolution ω x y t ↔
      parametricKapitzaXResidual ω x y t = 0 ∧ parametricKapitzaYResidual ω x y t = 0 := Iff.rfl

@[simp]
theorem isParametricKapitzaSolution_iff (ω x y : ℝ → ℝ) (t : ℝ) :
    IsParametricKapitzaSolution ω x y t ↔
      deriv (fun s ↦ deriv x s / ω s) t + ω t * x t + ω t * y t = 0 ∧
        deriv (fun s ↦ deriv y s / ω s) t + ω t * y t - ω t * x t = 0 := Iff.rfl

/-- For constant nonzero modulation $\omega(t) = \omega_0 \neq 0$, the parametric Kapitza system
reduces to the constant-coefficient Kapitza system with equal coefficients $a = b = \omega_0^2$. -/
theorem isParametricKapitzaSolution_const_iff {ω₀ : ℝ} (hω : ω₀ ≠ 0) (x y : ℝ → ℝ) (t : ℝ) :
    IsParametricKapitzaSolution (fun _ ↦ ω₀) x y t ↔
      IsKapitzaLinearSolution (ω₀ ^ 2) (ω₀ ^ 2) x y t := by
  simp only [isParametricKapitzaSolution_iff, isKapitzaLinearSolution_iff, deriv_div_const]
  constructor
  · rintro ⟨hx, hy⟩
    have hx' : deriv (deriv x) t / ω₀ * ω₀ + (ω₀ * x t + ω₀ * y t) * ω₀ = 0 := by
      linear_combination ω₀ * hx
    have hy' : deriv (deriv y) t / ω₀ * ω₀ + (ω₀ * y t - ω₀ * x t) * ω₀ = 0 := by
      linear_combination ω₀ * hy
    rw [div_mul_cancel₀ _ hω] at hx' hy'
    exact ⟨by linear_combination hx', by linear_combination hy'⟩
  · rintro ⟨hx, hy⟩
    have hx' : deriv (deriv x) t = -(ω₀ ^ 2 * y t + ω₀ ^ 2 * x t) := by linarith
    have hy' : deriv (deriv y) t = ω₀ ^ 2 * x t - ω₀ ^ 2 * y t := by linarith
    rw [hx', hy']
    refine ⟨by field_simp [hω]; ring, by field_simp [hω]; ring⟩

/-- Parametric Kapitza Lagrangian
$L = \omega(t)\left(\frac{1}{2}\left(\frac{\dot{x}}{\omega(t)}\right)^2 -
\frac{1}{2}\left(\frac{\dot{y}}{\omega(t)}\right)^2 - \frac{1}{2}(x^2 - y^2) - x y\right)$. -/
noncomputable def parametricKapitzaLagrangian (ω : ℝ → ℝ) (t x y vx vy : ℝ) : ℝ :=
  ω t * ((1 / 2) * (vx / ω t) ^ 2 - (1 / 2) * (vy / ω t) ^ 2 - (1 / 2) * (x ^ 2 - y ^ 2) - x * y)

theorem parametricKapitzaLagrangian_def (ω : ℝ → ℝ) (t x y vx vy : ℝ) :
    parametricKapitzaLagrangian ω t x y vx vy =
      ω t * ((1 / 2) * (vx / ω t) ^ 2 - (1 / 2) * (vy / ω t) ^ 2 -
        (1 / 2) * (x ^ 2 - y ^ 2) - x * y) := rfl

/-- Decomposition of `parametricKapitzaLagrangian` in terms of `simpleSaddlePotential` and
`rotatedSimpleSaddlePotential`. -/
theorem parametricKapitzaLagrangian_eq_potentials (ω : ℝ → ℝ) (t x y vx vy : ℝ) :
    parametricKapitzaLagrangian ω t x y vx vy =
      ω t * ((1 / 2) * (vx / ω t) ^ 2 - (1 / 2) * (vy / ω t) ^ 2) -
        simpleSaddlePotential ω t x y - rotatedSimpleSaddlePotential ω t x y := by
  unfold parametricKapitzaLagrangian simpleSaddlePotential rotatedSimpleSaddlePotential
  ring

/-- Partial derivative $\partial L / \partial \dot{x} = \dot{x}/\omega(t)$ of the parametric
Kapitza Lagrangian when $\omega(t) \neq 0$. -/
theorem deriv_parametricKapitzaLagrangian_vx (ω : ℝ → ℝ) {t : ℝ} (hω : ω t ≠ 0)
    (x y vx vy : ℝ) :
    deriv (fun w ↦ parametricKapitzaLagrangian ω t x y w vy) vx = vx / ω t := by
  have heq : (fun w ↦ parametricKapitzaLagrangian ω t x y w vy) =
      fun z ↦ ω t * (-(1 / 2) * (vy / ω t) ^ 2 - (1 / 2) * (x ^ 2 - y ^ 2) - x * y) +
        0 * z + ((1 / 2) * ω t / (ω t) ^ 2) * z ^ 2 + 0 * z ^ 3 := by
    ext z; unfold parametricKapitzaLagrangian; ring
  rw [heq, deriv_poly3]
  field_simp [hω]
  ring

/-- Partial derivative $\partial L / \partial x = -\omega(t)x - \omega(t)y$ of the parametric
Kapitza Lagrangian. -/
@[simp]
theorem deriv_parametricKapitzaLagrangian_x (ω : ℝ → ℝ) (t x y vx vy : ℝ) :
    deriv (fun qx ↦ parametricKapitzaLagrangian ω t qx y vx vy) x =
      -ω t * x - ω t * y := by
  have heq : (fun qx ↦ parametricKapitzaLagrangian ω t qx y vx vy) =
      fun z ↦ ω t * ((1 / 2) * (vx / ω t) ^ 2 - (1 / 2) * (vy / ω t) ^ 2 + (1 / 2) * y ^ 2) +
        (-ω t * y) * z + (-(1 / 2) * ω t) * z ^ 2 + 0 * z ^ 3 := by
    ext z; unfold parametricKapitzaLagrangian; ring
  rw [heq, deriv_poly3]; ring

/-- Partial derivative $\partial L / \partial \dot{y} = -\dot{y}/\omega(t)$ of the parametric
Kapitza Lagrangian when $\omega(t) \neq 0$. -/
theorem deriv_parametricKapitzaLagrangian_vy (ω : ℝ → ℝ) {t : ℝ} (hω : ω t ≠ 0)
    (x y vx vy : ℝ) :
    deriv (fun w ↦ parametricKapitzaLagrangian ω t x y vx w) vy = -(vy / ω t) := by
  have heq : (fun w ↦ parametricKapitzaLagrangian ω t x y vx w) =
      fun z ↦ ω t * ((1 / 2) * (vx / ω t) ^ 2 - (1 / 2) * (x ^ 2 - y ^ 2) - x * y) +
        0 * z + (-(1 / 2) * ω t / (ω t) ^ 2) * z ^ 2 + 0 * z ^ 3 := by
    ext z; unfold parametricKapitzaLagrangian; ring
  rw [heq, deriv_poly3]
  field_simp [hω]
  ring

/-- Partial derivative $\partial L / \partial y = \omega(t)y - \omega(t)x$ of the parametric
Kapitza Lagrangian. -/
@[simp]
theorem deriv_parametricKapitzaLagrangian_y (ω : ℝ → ℝ) (t x y vx vy : ℝ) :
    deriv (fun qy ↦ parametricKapitzaLagrangian ω t x qy vx vy) y =
      ω t * y - ω t * x := by
  have heq : (fun qy ↦ parametricKapitzaLagrangian ω t x qy vx vy) =
      fun z ↦ ω t * ((1 / 2) * (vx / ω t) ^ 2 - (1 / 2) * (vy / ω t) ^ 2 - (1 / 2) * x ^ 2) +
        (-ω t * x) * z + ((1 / 2) * ω t) * z ^ 2 + 0 * z ^ 3 := by
    ext z; unfold parametricKapitzaLagrangian; ring
  rw [heq, deriv_poly3]; ring

/-- **Proposition 3.1**: The Euler-Lagrange equations of the parametric Kapitza Lagrangian yield
the parametric Kapitza system. -/
theorem prop_3_1_eulerLagrange_parametricKapitza {ω x y : ℝ → ℝ} {t : ℝ}
    (hω : ∀ s, ω s ≠ 0) :
    (deriv (fun s ↦ deriv (fun vx ↦
        parametricKapitzaLagrangian ω s (x s) (y s) vx (deriv y s)) (deriv x s)) t -
      deriv (fun qx ↦
        parametricKapitzaLagrangian ω t qx (y t) (deriv x t) (deriv y t)) (x t) = 0 ∧
     deriv (fun s ↦ deriv (fun vy ↦
        parametricKapitzaLagrangian ω s (x s) (y s) (deriv x s) vy) (deriv y s)) t -
      deriv (fun qy ↦
        parametricKapitzaLagrangian ω t (x t) qy (deriv x t) (deriv y t)) (y t) = 0) ↔
    IsParametricKapitzaSolution ω x y t := by
  have hvx : (fun s ↦ deriv (fun vx ↦
      parametricKapitzaLagrangian ω s (x s) (y s) vx (deriv y s)) (deriv x s)) =
      (fun s ↦ deriv x s / ω s) := by
    ext s
    exact deriv_parametricKapitzaLagrangian_vx ω (hω s) (x s) (y s) (deriv x s) (deriv y s)
  have hvy : (fun s ↦ deriv (fun vy ↦
      parametricKapitzaLagrangian ω s (x s) (y s) (deriv x s) vy) (deriv y s)) =
      (fun s ↦ -(deriv y s / ω s)) := by
    ext s
    exact deriv_parametricKapitzaLagrangian_vy ω (hω s) (x s) (y s) (deriv x s) (deriv y s)
  rw [hvx, hvy, deriv_parametricKapitzaLagrangian_x, deriv_parametricKapitzaLagrangian_y,
    isParametricKapitzaSolution_iff]
  have hneg : deriv (fun s ↦ -(deriv y s / ω s)) t = -deriv (fun s ↦ deriv y s / ω s) t :=
    deriv.neg
  rw [hneg]
  exact ⟨fun ⟨hx, hy⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨hx, hy⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Coordinate-slice Euler-Lagrange formulation of **Proposition 3.1** via
`TauCeti.eulerLagrange1D`. -/
theorem prop_3_1_eulerLagrange1D_parametricKapitza {ω x y : ℝ → ℝ} {t : ℝ}
    (hω : ∀ s, ω s ≠ 0) :
    (eulerLagrange1D (fun (vx, qx, s) ↦
        parametricKapitzaLagrangian ω s qx (y s) vx (deriv y s)) x t = 0 ∧
     eulerLagrange1D (fun (vy, qy, s) ↦
        parametricKapitzaLagrangian ω s (x s) qy (deriv x s) vy) y t = 0) ↔
    IsParametricKapitzaSolution ω x y t := by
  rw [eulerLagrange1D_def, eulerLagrange1D_def, lagrangianPosDeriv_def, lagrangianPosDeriv_def]
  have hmx : lagrangianMomentum (fun (vx, qx, s) ↦
      parametricKapitzaLagrangian ω s qx (y s) vx (deriv y s)) x =
      fun s ↦ deriv (fun vx ↦
        parametricKapitzaLagrangian ω s (x s) (y s) vx (deriv y s)) (deriv x s) := by
    ext s; rw [lagrangianMomentum_def, lagrangianVelDeriv_def]
  have hmy : lagrangianMomentum (fun (vy, qy, s) ↦
      parametricKapitzaLagrangian ω s (x s) qy (deriv x s) vy) y =
      fun s ↦ deriv (fun vy ↦
        parametricKapitzaLagrangian ω s (x s) (y s) (deriv x s) vy) (deriv y s) := by
    ext s; rw [lagrangianMomentum_def, lagrangianVelDeriv_def]
  rw [hmx, hmy]
  exact prop_3_1_eulerLagrange_parametricKapitza hω

/-- First integral $I_1 = \frac{1}{2}\left((\dot{x}/\omega(t))^2 - (\dot{y}/\omega(t))^2\right)
+ \frac{1}{2}(x^2 - y^2) + x y$ of the parametric Kapitza system. -/
noncomputable def parametricKapitzaFirstIntegral1 (ω x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ((deriv x t / ω t) ^ 2 - (deriv y t / ω t) ^ 2) +
    (1 / 2) * ((x t) ^ 2 - (y t) ^ 2) + x t * y t

theorem parametricKapitzaFirstIntegral1_def (ω x y : ℝ → ℝ) (t : ℝ) :
    parametricKapitzaFirstIntegral1 ω x y t =
      (1 / 2) * ((deriv x t / ω t) ^ 2 - (deriv y t / ω t) ^ 2) +
        (1 / 2) * ((x t) ^ 2 - (y t) ^ 2) + x t * y t := rfl

/-- Second first integral $I_2 = \frac{\dot{x}}{\omega(t)}\frac{\dot{y}}{\omega(t)} -
\frac{1}{2}(x^2 - y^2) + x y$ of the parametric Kapitza system. -/
noncomputable def parametricKapitzaFirstIntegral2 (ω x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (deriv x t / ω t) * (deriv y t / ω t) - (1 / 2) * ((x t) ^ 2 - (y t) ^ 2) + x t * y t

theorem parametricKapitzaFirstIntegral2_def (ω x y : ℝ → ℝ) (t : ℝ) :
    parametricKapitzaFirstIntegral2 ω x y t =
      (deriv x t / ω t) * (deriv y t / ω t) - (1 / 2) * ((x t) ^ 2 - (y t) ^ 2) + x t * y t := rfl

/-- **Proposition 3.2 (First integral $I_1$)**: Along any trajectory $(x(t), y(t))$ satisfying the
parametric Kapitza system with $\omega(t) \neq 0$, the time derivative of $I_1$ vanishes. -/
theorem hasDerivAt_parametricKapitzaFirstIntegral1 {ω x y : ℝ → ℝ} {t : ℝ}
    (hω : ω t ≠ 0)
    (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t)
    (hux : DifferentiableAt ℝ (fun s ↦ deriv x s / ω s) t)
    (huy : DifferentiableAt ℝ (fun s ↦ deriv y s / ω s) t)
    (hsol : IsParametricKapitzaSolution ω x y t) :
    HasDerivAt (parametricKapitzaFirstIntegral1 ω x y) 0 t := by
  rcases hsol with ⟨hsolX, hsolY⟩
  simp only [parametricKapitzaXResidual_apply, parametricKapitzaYResidual_apply] at hsolX hsolY
  have h1 := ((hasDerivAt_sq hux).sub (hasDerivAt_sq huy)).const_mul (1 / 2 : ℝ)
  have h2 := ((hasDerivAt_sq hx).sub (hasDerivAt_sq hy)).const_mul (1 / 2 : ℝ)
  have h3 := hx.hasDerivAt.mul hy.hasDerivAt
  have hux' : deriv (fun s ↦ deriv x s / ω s) t = -(ω t * x t + ω t * y t) := by linarith
  have huy' : deriv (fun s ↦ deriv y s / ω s) t = ω t * x t - ω t * y t := by linarith
  unfold parametricKapitzaFirstIntegral1
  convert (h1.add h2).add h3 using 1
  rw [hux', huy']
  field_simp [hω]
  ring

/-- Vanishing of `deriv (parametricKapitzaFirstIntegral1 ω x y) t` along solutions of the
parametric Kapitza system (**Proposition 3.2**, first integral $I_1$). -/
theorem deriv_parametricKapitzaFirstIntegral1_eq_zero {ω x y : ℝ → ℝ} {t : ℝ}
    (hω : ω t ≠ 0)
    (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t)
    (hux : DifferentiableAt ℝ (fun s ↦ deriv x s / ω s) t)
    (huy : DifferentiableAt ℝ (fun s ↦ deriv y s / ω s) t)
    (hsol : IsParametricKapitzaSolution ω x y t) :
    deriv (parametricKapitzaFirstIntegral1 ω x y) t = 0 :=
  (hasDerivAt_parametricKapitzaFirstIntegral1 hω hx hy hux huy hsol).deriv

/-- **Proposition 3.2 (Second first integral $I_2$)**: Along any trajectory $(x(t), y(t))$
satisfying the parametric Kapitza system with $\omega(t) \neq 0$, the time derivative of $I_2$
vanishes. -/
theorem hasDerivAt_parametricKapitzaFirstIntegral2 {ω x y : ℝ → ℝ} {t : ℝ}
    (hω : ω t ≠ 0)
    (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t)
    (hux : DifferentiableAt ℝ (fun s ↦ deriv x s / ω s) t)
    (huy : DifferentiableAt ℝ (fun s ↦ deriv y s / ω s) t)
    (hsol : IsParametricKapitzaSolution ω x y t) :
    HasDerivAt (parametricKapitzaFirstIntegral2 ω x y) 0 t := by
  rcases hsol with ⟨hsolX, hsolY⟩
  simp only [parametricKapitzaXResidual_apply, parametricKapitzaYResidual_apply] at hsolX hsolY
  have h1 := hux.hasDerivAt.mul huy.hasDerivAt
  have h2 := ((hasDerivAt_sq hx).sub (hasDerivAt_sq hy)).const_mul (1 / 2 : ℝ)
  have h3 := hx.hasDerivAt.mul hy.hasDerivAt
  have hux' : deriv (fun s ↦ deriv x s / ω s) t = -(ω t * x t + ω t * y t) := by linarith
  have huy' : deriv (fun s ↦ deriv y s / ω s) t = ω t * x t - ω t * y t := by linarith
  unfold parametricKapitzaFirstIntegral2
  convert (h1.sub h2).add h3 using 1
  rw [hux', huy']
  field_simp [hω]
  ring

/-- Vanishing of `deriv (parametricKapitzaFirstIntegral2 ω x y) t` along solutions of the
parametric Kapitza system (**Proposition 3.2**, second first integral $I_2$). -/
theorem deriv_parametricKapitzaFirstIntegral2_eq_zero {ω x y : ℝ → ℝ} {t : ℝ}
    (hω : ω t ≠ 0)
    (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t)
    (hux : DifferentiableAt ℝ (fun s ↦ deriv x s / ω s) t)
    (huy : DifferentiableAt ℝ (fun s ↦ deriv y s / ω s) t)
    (hsol : IsParametricKapitzaSolution ω x y t) :
    deriv (parametricKapitzaFirstIntegral2 ω x y) t = 0 :=
  (hasDerivAt_parametricKapitzaFirstIntegral2 hω hx hy hux huy hsol).deriv

/-!
## 3. Monkey Saddle Potential, Generalized Parametric Kapitza System, and Proposition 3.3
-/

/-- Monkey saddle potential $\tilde{g}_2(x, y) = \frac{1}{3}x^3 - x y^2$. -/
noncomputable def monkeySaddlePotential (x y : ℝ) : ℝ :=
  (1 / 3) * x ^ 3 - x * y ^ 2

theorem monkeySaddlePotential_def (x y : ℝ) :
    monkeySaddlePotential x y = (1 / 3) * x ^ 3 - x * y ^ 2 := rfl

@[simp]
theorem monkeySaddlePotential_apply (x y : ℝ) :
    monkeySaddlePotential x y = (1 / 3) * x ^ 3 - x * y ^ 2 := rfl

/-- Rotated monkey saddle potential $g_2^r(x, y) = x^2 y - \frac{1}{3}y^3$. -/
noncomputable def rotatedMonkeySaddlePotential (x y : ℝ) : ℝ :=
  x ^ 2 * y - (1 / 3) * y ^ 3

theorem rotatedMonkeySaddlePotential_def (x y : ℝ) :
    rotatedMonkeySaddlePotential x y = x ^ 2 * y - (1 / 3) * y ^ 3 := rfl

@[simp]
theorem rotatedMonkeySaddlePotential_apply (x y : ℝ) :
    rotatedMonkeySaddlePotential x y = x ^ 2 * y - (1 / 3) * y ^ 3 := rfl

/-- First component residual
$\frac{d}{dt}(\dot{x}/\omega(t)) + \omega(t)(x^2 - y^2) + 2\omega(t)x y$ of the generalized
parametric Kapitza system associated to the monkey saddle. -/
noncomputable def generalizedParametricKapitzaXResidual (ω x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun s ↦ deriv x s / ω s) t + ω t * ((x t) ^ 2 - (y t) ^ 2) + 2 * ω t * x t * y t

theorem generalizedParametricKapitzaXResidual_def (ω x y : ℝ → ℝ) (t : ℝ) :
    generalizedParametricKapitzaXResidual ω x y t =
      deriv (fun s ↦ deriv x s / ω s) t + ω t * ((x t) ^ 2 - (y t) ^ 2) +
        2 * ω t * x t * y t := rfl

@[simp]
theorem generalizedParametricKapitzaXResidual_apply (ω x y : ℝ → ℝ) (t : ℝ) :
    generalizedParametricKapitzaXResidual ω x y t =
      deriv (fun s ↦ deriv x s / ω s) t + ω t * ((x t) ^ 2 - (y t) ^ 2) +
        2 * ω t * x t * y t := rfl

/-- Second component residual
$\frac{d}{dt}(\dot{y}/\omega(t)) - \omega(t)(x^2 - y^2) + 2\omega(t)x y$ of the generalized
parametric Kapitza system associated to the monkey saddle. -/
noncomputable def generalizedParametricKapitzaYResidual (ω x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun s ↦ deriv y s / ω s) t - ω t * ((x t) ^ 2 - (y t) ^ 2) + 2 * ω t * x t * y t

theorem generalizedParametricKapitzaYResidual_def (ω x y : ℝ → ℝ) (t : ℝ) :
    generalizedParametricKapitzaYResidual ω x y t =
      deriv (fun s ↦ deriv y s / ω s) t - ω t * ((x t) ^ 2 - (y t) ^ 2) +
        2 * ω t * x t * y t := rfl

@[simp]
theorem generalizedParametricKapitzaYResidual_apply (ω x y : ℝ → ℝ) (t : ℝ) :
    generalizedParametricKapitzaYResidual ω x y t =
      deriv (fun s ↦ deriv y s / ω s) t - ω t * ((x t) ^ 2 - (y t) ^ 2) +
        2 * ω t * x t * y t := rfl

/-- Pointwise solution predicate for the generalized parametric Kapitza system associated to the
monkey saddle potential. -/
def IsGeneralizedParametricKapitzaSolution (ω x y : ℝ → ℝ) (t : ℝ) : Prop :=
  generalizedParametricKapitzaXResidual ω x y t = 0 ∧
    generalizedParametricKapitzaYResidual ω x y t = 0

theorem isGeneralizedParametricKapitzaSolution_def (ω x y : ℝ → ℝ) (t : ℝ) :
    IsGeneralizedParametricKapitzaSolution ω x y t ↔
      generalizedParametricKapitzaXResidual ω x y t = 0 ∧
        generalizedParametricKapitzaYResidual ω x y t = 0 := Iff.rfl

@[simp]
theorem isGeneralizedParametricKapitzaSolution_iff (ω x y : ℝ → ℝ) (t : ℝ) :
    IsGeneralizedParametricKapitzaSolution ω x y t ↔
      deriv (fun s ↦ deriv x s / ω s) t + ω t * ((x t) ^ 2 - (y t) ^ 2) +
          2 * ω t * x t * y t = 0 ∧
        deriv (fun s ↦ deriv y s / ω s) t - ω t * ((x t) ^ 2 - (y t) ^ 2) +
          2 * ω t * x t * y t = 0 := Iff.rfl

/-- First integral $I_1 = \frac{1}{2}\left((\dot{x}/\omega(t))^2 - (\dot{y}/\omega(t))^2\right)
+ (\frac{1}{3}x^3 - x y^2) + (x^2 y - \frac{1}{3}y^3)$ of the generalized parametric Kapitza
system. -/
noncomputable def generalizedKapitzaFirstIntegral1 (ω x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ((deriv x t / ω t) ^ 2 - (deriv y t / ω t) ^ 2) +
    ((1 / 3) * (x t) ^ 3 - x t * (y t) ^ 2) + ((x t) ^ 2 * y t - (1 / 3) * (y t) ^ 3)

theorem generalizedKapitzaFirstIntegral1_def (ω x y : ℝ → ℝ) (t : ℝ) :
    generalizedKapitzaFirstIntegral1 ω x y t =
      (1 / 2) * ((deriv x t / ω t) ^ 2 - (deriv y t / ω t) ^ 2) +
        ((1 / 3) * (x t) ^ 3 - x t * (y t) ^ 2) +
        ((x t) ^ 2 * y t - (1 / 3) * (y t) ^ 3) := rfl

/-- Second first integral $I_2 = \frac{\dot{x}}{\omega(t)}\frac{\dot{y}}{\omega(t)}
+ (x^2 y - \frac{1}{3}y^3) - (\frac{1}{3}x^3 - x y^2)$ of the generalized parametric Kapitza
system. -/
noncomputable def generalizedKapitzaFirstIntegral2 (ω x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (deriv x t / ω t) * (deriv y t / ω t) +
    ((x t) ^ 2 * y t - (1 / 3) * (y t) ^ 3) - ((1 / 3) * (x t) ^ 3 - x t * (y t) ^ 2)

theorem generalizedKapitzaFirstIntegral2_def (ω x y : ℝ → ℝ) (t : ℝ) :
    generalizedKapitzaFirstIntegral2 ω x y t =
      (deriv x t / ω t) * (deriv y t / ω t) +
        ((x t) ^ 2 * y t - (1 / 3) * (y t) ^ 3) -
        ((1 / 3) * (x t) ^ 3 - x t * (y t) ^ 2) := rfl

/-- **Proposition 3.3 (First integral $I_1$)**: Along any trajectory $(x(t), y(t))$ satisfying the
generalized parametric Kapitza system with $\omega(t) \neq 0$, the time derivative of $I_1$
vanishes. -/
theorem hasDerivAt_generalizedKapitzaFirstIntegral1 {ω x y : ℝ → ℝ} {t : ℝ}
    (hω : ω t ≠ 0)
    (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t)
    (hux : DifferentiableAt ℝ (fun s ↦ deriv x s / ω s) t)
    (huy : DifferentiableAt ℝ (fun s ↦ deriv y s / ω s) t)
    (hsol : IsGeneralizedParametricKapitzaSolution ω x y t) :
    HasDerivAt (generalizedKapitzaFirstIntegral1 ω x y) 0 t := by
  rcases hsol with ⟨hsolX, hsolY⟩
  simp only [generalizedParametricKapitzaXResidual_apply,
    generalizedParametricKapitzaYResidual_apply] at hsolX hsolY
  have h1 := ((hasDerivAt_sq hux).sub (hasDerivAt_sq huy)).const_mul (1 / 2 : ℝ)
  have h2 := ((hasDerivAt_cube hx).const_mul (1 / 3 : ℝ)).sub (hx.hasDerivAt.mul (hasDerivAt_sq hy))
  have h3 := ((hasDerivAt_sq hx).mul hy.hasDerivAt).sub ((hasDerivAt_cube hy).const_mul (1 / 3 : ℝ))
  have hux' : deriv (fun s ↦ deriv x s / ω s) t =
      -(ω t * ((x t) ^ 2 - (y t) ^ 2) + 2 * ω t * x t * y t) := by linarith
  have huy' : deriv (fun s ↦ deriv y s / ω s) t =
      ω t * ((x t) ^ 2 - (y t) ^ 2) - 2 * ω t * x t * y t := by linarith
  unfold generalizedKapitzaFirstIntegral1
  convert (h1.add h2).add h3 using 1
  rw [hux', huy']
  field_simp [hω]
  ring

/-- Vanishing of `deriv (generalizedKapitzaFirstIntegral1 ω x y) t` along solutions of the
generalized parametric Kapitza system (**Proposition 3.3**, first integral $I_1$). -/
theorem deriv_generalizedKapitzaFirstIntegral1_eq_zero {ω x y : ℝ → ℝ} {t : ℝ}
    (hω : ω t ≠ 0)
    (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t)
    (hux : DifferentiableAt ℝ (fun s ↦ deriv x s / ω s) t)
    (huy : DifferentiableAt ℝ (fun s ↦ deriv y s / ω s) t)
    (hsol : IsGeneralizedParametricKapitzaSolution ω x y t) :
    deriv (generalizedKapitzaFirstIntegral1 ω x y) t = 0 :=
  (hasDerivAt_generalizedKapitzaFirstIntegral1 hω hx hy hux huy hsol).deriv

/-- **Proposition 3.3 (Second first integral $I_2$)**: Along any trajectory $(x(t), y(t))$
satisfying the generalized parametric Kapitza system with $\omega(t) \neq 0$, the time derivative
of $I_2$ vanishes. -/
theorem hasDerivAt_generalizedKapitzaFirstIntegral2 {ω x y : ℝ → ℝ} {t : ℝ}
    (hω : ω t ≠ 0)
    (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t)
    (hux : DifferentiableAt ℝ (fun s ↦ deriv x s / ω s) t)
    (huy : DifferentiableAt ℝ (fun s ↦ deriv y s / ω s) t)
    (hsol : IsGeneralizedParametricKapitzaSolution ω x y t) :
    HasDerivAt (generalizedKapitzaFirstIntegral2 ω x y) 0 t := by
  rcases hsol with ⟨hsolX, hsolY⟩
  simp only [generalizedParametricKapitzaXResidual_apply,
    generalizedParametricKapitzaYResidual_apply] at hsolX hsolY
  have h1 := hux.hasDerivAt.mul huy.hasDerivAt
  have h2 := ((hasDerivAt_cube hx).const_mul (1 / 3 : ℝ)).sub (hx.hasDerivAt.mul (hasDerivAt_sq hy))
  have h3 := ((hasDerivAt_sq hx).mul hy.hasDerivAt).sub ((hasDerivAt_cube hy).const_mul (1 / 3 : ℝ))
  have hux' : deriv (fun s ↦ deriv x s / ω s) t =
      -(ω t * ((x t) ^ 2 - (y t) ^ 2) + 2 * ω t * x t * y t) := by linarith
  have huy' : deriv (fun s ↦ deriv y s / ω s) t =
      ω t * ((x t) ^ 2 - (y t) ^ 2) - 2 * ω t * x t * y t := by linarith
  unfold generalizedKapitzaFirstIntegral2
  convert (h1.add h3).sub h2 using 1
  rw [hux', huy']
  field_simp [hω]
  ring

/-- Vanishing of `deriv (generalizedKapitzaFirstIntegral2 ω x y) t` along solutions of the
generalized parametric Kapitza system (**Proposition 3.3**, second first integral $I_2$). -/
theorem deriv_generalizedKapitzaFirstIntegral2_eq_zero {ω x y : ℝ → ℝ} {t : ℝ}
    (hω : ω t ≠ 0)
    (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t)
    (hux : DifferentiableAt ℝ (fun s ↦ deriv x s / ω s) t)
    (huy : DifferentiableAt ℝ (fun s ↦ deriv y s / ω s) t)
    (hsol : IsGeneralizedParametricKapitzaSolution ω x y t) :
    deriv (generalizedKapitzaFirstIntegral2 ω x y) t = 0 :=
  (hasDerivAt_generalizedKapitzaFirstIntegral2 hω hx hy hux huy hsol).deriv

/-!
## 4. Legendre Transformation, Proposition 3.4, Poisson Involution, and Proposition 3.5
-/

/-- Canonical $x$-momentum $p_x = \dot{x}/\omega(t)$ obtained via Legendre transformation from the
parametric Kapitza Lagrangian. -/
noncomputable def kapitzaLegendrePx (ω : ℝ → ℝ) (t vx : ℝ) : ℝ :=
  vx / ω t

theorem kapitzaLegendrePx_def (ω : ℝ → ℝ) (t vx : ℝ) :
    kapitzaLegendrePx ω t vx = vx / ω t := rfl

@[simp]
theorem kapitzaLegendrePx_apply (ω : ℝ → ℝ) (t vx : ℝ) :
    kapitzaLegendrePx ω t vx = vx / ω t := rfl

/-- Canonical $y$-momentum $p_y = -\dot{y}/\omega(t)$ obtained via Legendre transformation from the
parametric Kapitza Lagrangian. -/
noncomputable def kapitzaLegendrePy (ω : ℝ → ℝ) (t vy : ℝ) : ℝ :=
  -(vy / ω t)

theorem kapitzaLegendrePy_def (ω : ℝ → ℝ) (t vy : ℝ) :
    kapitzaLegendrePy ω t vy = -(vy / ω t) := rfl

@[simp]
theorem kapitzaLegendrePy_apply (ω : ℝ → ℝ) (t vy : ℝ) :
    kapitzaLegendrePy ω t vy = -(vy / ω t) := rfl

/-- First phase-space integral of motion
$\tilde{I}_1 = \frac{1}{2}(p_x^2 - p_y^2) + \frac{1}{2}(x^2 - y^2) + x y$ of the parametric
Kapitza system. -/
noncomputable def kapitzaPhaseIntegral1 (x y px py : ℝ) : ℝ :=
  (1 / 2) * (px ^ 2 - py ^ 2) + (1 / 2) * (x ^ 2 - y ^ 2) + x * y

theorem kapitzaPhaseIntegral1_def (x y px py : ℝ) :
    kapitzaPhaseIntegral1 x y px py =
      (1 / 2) * (px ^ 2 - py ^ 2) + (1 / 2) * (x ^ 2 - y ^ 2) + x * y := rfl

/-- Second phase-space integral of motion
$\tilde{I}_2 = -p_x p_y - \frac{1}{2}(x^2 - y^2) + x y$ of the parametric Kapitza system. -/
noncomputable def kapitzaPhaseIntegral2 (x y px py : ℝ) : ℝ :=
  -px * py - (1 / 2) * (x ^ 2 - y ^ 2) + x * y

theorem kapitzaPhaseIntegral2_def (x y px py : ℝ) :
    kapitzaPhaseIntegral2 x y px py =
      -px * py - (1 / 2) * (x ^ 2 - y ^ 2) + x * y := rfl

/-- Pullback of $\tilde{I}_1$ under the Legendre transformation $p_x = \dot{x}/\omega(t)$,
$p_y = -\dot{y}/\omega(t)$ recovers `parametricKapitzaFirstIntegral1`. -/
theorem kapitzaPhaseIntegral1_pullback (ω x y : ℝ → ℝ) (t : ℝ) :
    kapitzaPhaseIntegral1 (x t) (y t)
      (kapitzaLegendrePx ω t (deriv x t)) (kapitzaLegendrePy ω t (deriv y t)) =
      parametricKapitzaFirstIntegral1 ω x y t := by
  unfold kapitzaPhaseIntegral1 kapitzaLegendrePx kapitzaLegendrePy parametricKapitzaFirstIntegral1
  ring

/-- Pullback of $\tilde{I}_2$ under the Legendre transformation $p_x = \dot{x}/\omega(t)$,
$p_y = -\dot{y}/\omega(t)$ recovers `parametricKapitzaFirstIntegral2`. -/
theorem kapitzaPhaseIntegral2_pullback (ω x y : ℝ → ℝ) (t : ℝ) :
    kapitzaPhaseIntegral2 (x t) (y t)
      (kapitzaLegendrePx ω t (deriv x t)) (kapitzaLegendrePy ω t (deriv y t)) =
      parametricKapitzaFirstIntegral2 ω x y t := by
  unfold kapitzaPhaseIntegral2 kapitzaLegendrePx kapitzaLegendrePy parametricKapitzaFirstIntegral2
  ring

/-- Modulated Hamiltonian $\mathcal{H} = \omega(t)\tilde{I}_1 =
\omega(t)\left(\frac{1}{2}(p_x^2 - p_y^2) + \frac{1}{2}(x^2 - y^2) + x y\right)$ of the
parametric Kapitza system (**Proposition 3.4**). -/
noncomputable def parametricKapitzaHamiltonian (ω : ℝ → ℝ) (t x y px py : ℝ) : ℝ :=
  ω t * kapitzaPhaseIntegral1 x y px py

theorem parametricKapitzaHamiltonian_def (ω : ℝ → ℝ) (t x y px py : ℝ) :
    parametricKapitzaHamiltonian ω t x y px py =
      ω t * kapitzaPhaseIntegral1 x y px py := rfl

/-- Partial derivative $\partial \mathcal{H} / \partial p_x = \omega(t) p_x$ of the modulated
parametric Kapitza Hamiltonian. -/
@[simp]
theorem deriv_parametricKapitzaHamiltonian_px (ω : ℝ → ℝ) (t x y px py : ℝ) :
    deriv (fun kx ↦ parametricKapitzaHamiltonian ω t x y kx py) px = ω t * px := by
  have heq : (fun kx ↦ parametricKapitzaHamiltonian ω t x y kx py) =
      fun z ↦ ω t * (-(1 / 2) * py ^ 2 + (1 / 2) * (x ^ 2 - y ^ 2) + x * y) +
        0 * z + ((1 / 2) * ω t) * z ^ 2 + 0 * z ^ 3 := by
    ext z; unfold parametricKapitzaHamiltonian kapitzaPhaseIntegral1; ring
  rw [heq, deriv_poly3]; ring

/-- Negated partial derivative $-\partial \mathcal{H} / \partial x = -\omega(t)(x + y)$ of the
modulated parametric Kapitza Hamiltonian. -/
@[simp]
theorem neg_deriv_parametricKapitzaHamiltonian_x (ω : ℝ → ℝ) (t x y px py : ℝ) :
    -deriv (fun qx ↦ parametricKapitzaHamiltonian ω t qx y px py) x = -ω t * (x + y) := by
  have heq : (fun qx ↦ parametricKapitzaHamiltonian ω t qx y px py) =
      fun z ↦ ω t * ((1 / 2) * (px ^ 2 - py ^ 2) - (1 / 2) * y ^ 2) +
        (ω t * y) * z + ((1 / 2) * ω t) * z ^ 2 + 0 * z ^ 3 := by
    ext z; unfold parametricKapitzaHamiltonian kapitzaPhaseIntegral1; ring
  rw [heq, deriv_poly3]; ring

/-- Partial derivative $\partial \mathcal{H} / \partial p_y = -\omega(t) p_y$ of the modulated
parametric Kapitza Hamiltonian. -/
@[simp]
theorem deriv_parametricKapitzaHamiltonian_py (ω : ℝ → ℝ) (t x y px py : ℝ) :
    deriv (fun ky ↦ parametricKapitzaHamiltonian ω t x y px ky) py = -ω t * py := by
  have heq : (fun ky ↦ parametricKapitzaHamiltonian ω t x y px ky) =
      fun z ↦ ω t * ((1 / 2) * px ^ 2 + (1 / 2) * (x ^ 2 - y ^ 2) + x * y) +
        0 * z + (-(1 / 2) * ω t) * z ^ 2 + 0 * z ^ 3 := by
    ext z; unfold parametricKapitzaHamiltonian kapitzaPhaseIntegral1; ring
  rw [heq, deriv_poly3]; ring

/-- Negated partial derivative $-\partial \mathcal{H} / \partial y = \omega(t)(y - x)$ of the
modulated parametric Kapitza Hamiltonian. -/
@[simp]
theorem neg_deriv_parametricKapitzaHamiltonian_y (ω : ℝ → ℝ) (t x y px py : ℝ) :
    -deriv (fun qy ↦ parametricKapitzaHamiltonian ω t x qy px py) y = ω t * (y - x) := by
  have heq : (fun qy ↦ parametricKapitzaHamiltonian ω t x qy px py) =
      fun z ↦ ω t * ((1 / 2) * (px ^ 2 - py ^ 2) + (1 / 2) * x ^ 2) +
        (ω t * x) * z + (-(1 / 2) * ω t) * z ^ 2 + 0 * z ^ 3 := by
    ext z; unfold parametricKapitzaHamiltonian kapitzaPhaseIntegral1; ring
  rw [heq, deriv_poly3]; ring

/-- **Proposition 3.4**: Under the Legendre transformation $p_x = \dot{x}/\omega(t)$,
$p_y = -\dot{y}/\omega(t)$, Hamilton's canonical equations
$\dot{p}_x = -\partial \mathcal{H}/\partial x$ and $\dot{p}_y = -\partial \mathcal{H}/\partial y$
are equivalent to the parametric Kapitza system `IsParametricKapitzaSolution ω x y t`. -/
theorem prop_3_4_hamilton_iff_isParametricKapitzaSolution (ω x y : ℝ → ℝ) (t : ℝ) :
    (deriv (fun s ↦ kapitzaLegendrePx ω s (deriv x s)) t =
        -deriv (fun qx ↦ parametricKapitzaHamiltonian ω t qx (y t)
          (kapitzaLegendrePx ω t (deriv x t)) (kapitzaLegendrePy ω t (deriv y t))) (x t) ∧
     deriv (fun s ↦ kapitzaLegendrePy ω s (deriv y s)) t =
        -deriv (fun qy ↦ parametricKapitzaHamiltonian ω t (x t) qy
          (kapitzaLegendrePx ω t (deriv x t)) (kapitzaLegendrePy ω t (deriv y t))) (y t)) ↔
    IsParametricKapitzaSolution ω x y t := by
  rw [neg_deriv_parametricKapitzaHamiltonian_x, neg_deriv_parametricKapitzaHamiltonian_y,
    isParametricKapitzaSolution_iff]
  simp only [kapitzaLegendrePx_apply, kapitzaLegendrePy_apply]
  have hneg : deriv (fun s ↦ -(deriv y s / ω s)) t = -deriv (fun s ↦ deriv y s / ω s) t :=
    deriv.neg
  rw [hneg]
  exact ⟨fun ⟨hx, hy⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨hx, hy⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Counterexample documenting the sign discrepancy in the inline RHS of Proposition 3.4
($\dot{p}_y = -\partial \mathcal{H}/\partial y$): at $\omega(t) = 1$, $x(t) = 1$, $y(t) = 0$,
the true Hamilton force $-\partial \mathcal{H}/\partial y = \omega(t)(y - x) = -1$ differs from
the printed expression $-\omega(t)(y - x) = +1$, and using $-\omega(t)(y - x)$ fails to yield
`IsParametricKapitzaSolution` when $\dot{y} = -\omega(t)p_y$. -/
theorem neg_deriv_parametricKapitzaHamiltonian_y_ne_paper_rhs :
    let ω : ℝ → ℝ := fun _ ↦ 1;
    let x : ℝ → ℝ := fun _ ↦ 1;
    let y : ℝ → ℝ := fun s ↦ -s ^ 2 / 2;
    -deriv (fun qy ↦ parametricKapitzaHamiltonian ω 0 (x 0) qy 0 0) (y 0) ≠
        -ω 0 * (y 0 - x 0) ∧
      deriv (fun s ↦ kapitzaLegendrePy ω s (deriv y s)) 0 = -ω 0 * (y 0 - x 0) ∧
      ¬ IsParametricKapitzaSolution ω x y 0 := by
  dsimp only
  have hdy : deriv (fun s : ℝ ↦ -s ^ 2 / 2) = fun s ↦ -s := by
    ext s
    have heq : (fun r : ℝ ↦ -r ^ 2 / 2) = fun z ↦ 0 + 0 * z + (-(1 / 2)) * z ^ 2 + 0 * z ^ 3 := by
      ext z; ring
    rw [heq, deriv_poly3]; ring
  have hpy : (fun s : ℝ ↦ kapitzaLegendrePy (fun _ ↦ 1) s
      (deriv (fun r : ℝ ↦ -r ^ 2 / 2) s)) = fun s ↦ s := by
    ext s; rw [kapitzaLegendrePy_apply, hdy]; ring
  have hdvy : (fun s : ℝ ↦ deriv (fun r : ℝ ↦ -r ^ 2 / 2) s / (1 : ℝ)) = fun s ↦ -s := by
    ext s; rw [hdy]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [neg_deriv_parametricKapitzaHamiltonian_y]; norm_num
  · rw [hpy, deriv_id'']; norm_num
  · rw [isParametricKapitzaSolution_iff, hdvy]
    rintro ⟨_, hy⟩
    have hd : deriv (fun s : ℝ ↦ -s) 0 = -1 := by
      simp
    rw [hd] at hy
    norm_num at hy

/-- Canonical 2-degree-of-freedom Poisson bracket
$\{F, G\} = (\partial_x F\,\partial_{p_x} G - \partial_{p_x} F\,\partial_x G) +
(\partial_y F\,\partial_{p_y} G - \partial_{p_y} F\,\partial_y G)$ on $\mathbb{R}^4$ in phase-space
coordinates $(x, y, p_x, p_y)$. -/
noncomputable def canonicalPoissonBracket2D (F G : ℝ → ℝ → ℝ → ℝ → ℝ) (x y px py : ℝ) : ℝ :=
  (deriv (fun qx ↦ F qx y px py) x * deriv (fun kx ↦ G x y kx py) px -
    deriv (fun kx ↦ F x y kx py) px * deriv (fun qx ↦ G qx y px py) x) +
  (deriv (fun qy ↦ F x qy px py) y * deriv (fun ky ↦ G x y px ky) py -
    deriv (fun ky ↦ F x y px ky) py * deriv (fun qy ↦ G x qy px py) y)

theorem canonicalPoissonBracket2D_def (F G : ℝ → ℝ → ℝ → ℝ → ℝ) (x y px py : ℝ) :
    canonicalPoissonBracket2D F G x y px py =
      (deriv (fun qx ↦ F qx y px py) x * deriv (fun kx ↦ G x y kx py) px -
        deriv (fun kx ↦ F x y kx py) px * deriv (fun qx ↦ G qx y px py) x) +
      (deriv (fun qy ↦ F x qy px py) y * deriv (fun ky ↦ G x y px ky) py -
        deriv (fun ky ↦ F x y px ky) py * deriv (fun qy ↦ G x qy px py) y) := rfl

/-- Partial derivatives of the second phase-space integral `kapitzaPhaseIntegral2`. -/
theorem deriv_kapitzaPhaseIntegral2 (x y px py : ℝ) :
    deriv (fun qx ↦ kapitzaPhaseIntegral2 qx y px py) x = -x + y ∧
      deriv (fun qy ↦ kapitzaPhaseIntegral2 x qy px py) y = y + x ∧
      deriv (fun kx ↦ kapitzaPhaseIntegral2 x y kx py) px = -py ∧
      deriv (fun ky ↦ kapitzaPhaseIntegral2 x y px ky) py = -px := by
  have hx : (fun qx ↦ kapitzaPhaseIntegral2 qx y px py) =
      fun z ↦ (-px * py + (1 / 2) * y ^ 2) + y * z + (-(1 / 2)) * z ^ 2 + 0 * z ^ 3 := by
    ext z; unfold kapitzaPhaseIntegral2; ring
  have hy : (fun qy ↦ kapitzaPhaseIntegral2 x qy px py) =
      fun z ↦ (-px * py - (1 / 2) * x ^ 2) + x * z + (1 / 2) * z ^ 2 + 0 * z ^ 3 := by
    ext z; unfold kapitzaPhaseIntegral2; ring
  have hpx : (fun kx ↦ kapitzaPhaseIntegral2 x y kx py) =
      fun z ↦ (-(1 / 2) * (x ^ 2 - y ^ 2) + x * y) + (-py) * z + 0 * z ^ 2 + 0 * z ^ 3 := by
    ext z; unfold kapitzaPhaseIntegral2; ring
  have hpy : (fun ky ↦ kapitzaPhaseIntegral2 x y px ky) =
      fun z ↦ (-(1 / 2) * (x ^ 2 - y ^ 2) + x * y) + (-px) * z + 0 * z ^ 2 + 0 * z ^ 3 := by
    ext z; unfold kapitzaPhaseIntegral2; ring
  rw [hx, hy, hpx, hpy, deriv_poly3, deriv_poly3, deriv_poly3, deriv_poly3]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Poisson involution $\{\tilde{I}_1, \tilde{I}_2\} = 0$ of the two phase-space first integrals of
the parametric Kapitza system. -/
@[simp]
theorem canonicalPoissonBracket2D_kapitzaPhaseIntegrals (x y px py : ℝ) :
    canonicalPoissonBracket2D kapitzaPhaseIntegral1 kapitzaPhaseIntegral2 x y px py = 0 := by
  have h1 := deriv_kapitzaSaddleHamiltonian 1 1 x y px py
  have heq1 : kapitzaPhaseIntegral1 = kapitzaSaddleHamiltonian 1 1 := by
    ext qx qy kx ky; unfold kapitzaPhaseIntegral1 kapitzaSaddleHamiltonian; ring
  rcases deriv_kapitzaPhaseIntegral2 x y px py with ⟨h2x, h2y, h2px, h2py⟩
  rcases h1 with ⟨h1px, h1x, h1py, h1y⟩
  have h1x' : deriv (fun qx ↦ kapitzaPhaseIntegral1 qx y px py) x = x + y := by
    rw [heq1]; linarith
  have h1y' : deriv (fun qy ↦ kapitzaPhaseIntegral1 x qy px py) y = -y + x := by
    rw [heq1]; linarith
  have h1px' : deriv (fun kx ↦ kapitzaPhaseIntegral1 x y kx py) px = px := by
    rw [heq1]; exact h1px
  have h1py' : deriv (fun ky ↦ kapitzaPhaseIntegral1 x y px ky) py = -py := by
    rw [heq1]; exact h1py
  unfold canonicalPoissonBracket2D
  rw [h1x', h1y', h1px', h1py', h2x, h2y, h2px, h2py]
  ring

/-- Poisson involution $\{\mathcal{H}_1, \mathcal{H}_2\} = 0$ of the time-modulated Hamiltonians
$\mathcal{H}_1 = \omega(t)\tilde{I}_1$ and $\mathcal{H}_2 = \omega(t)\tilde{I}_2$. -/
@[simp]
theorem canonicalPoissonBracket2D_modulatedKapitzaHamiltonians
    (ω : ℝ → ℝ) (t x y px py : ℝ) :
    canonicalPoissonBracket2D (parametricKapitzaHamiltonian ω t)
      (fun qx qy kx ky ↦ ω t * kapitzaPhaseIntegral2 qx qy kx ky) x y px py = 0 := by
  have h := canonicalPoissonBracket2D_kapitzaPhaseIntegrals x y px py
  unfold canonicalPoissonBracket2D parametricKapitzaHamiltonian at *
  simp only [deriv_const_mul_field]
  linear_combination (ω t) ^ 2 * h

/-- First phase-space integral of motion
$I_1 = \frac{1}{2}(p_x^2 - p_y^2) + (\frac{1}{3}x^3 - x y^2) + (x^2 y - \frac{1}{3}y^3)$ of the
generalized monkey-saddle Kapitza system (**Proposition 3.5**). -/
noncomputable def monkeySaddlePhaseIntegral1 (x y px py : ℝ) : ℝ :=
  (1 / 2) * (px ^ 2 - py ^ 2) + ((1 / 3) * x ^ 3 - x * y ^ 2) + (x ^ 2 * y - (1 / 3) * y ^ 3)

theorem monkeySaddlePhaseIntegral1_def (x y px py : ℝ) :
    monkeySaddlePhaseIntegral1 x y px py =
      (1 / 2) * (px ^ 2 - py ^ 2) + ((1 / 3) * x ^ 3 - x * y ^ 2) +
        (x ^ 2 * y - (1 / 3) * y ^ 3) := rfl

/-- Second phase-space integral of motion
$I_2 = -p_x p_y + (x^2 y - \frac{1}{3}y^3) - (\frac{1}{3}x^3 - x y^2)$ of the generalized
monkey-saddle Kapitza system under the Legendre transformation $p_x = \dot{x}/\omega(t)$,
$p_y = -\dot{y}/\omega(t)$. -/
noncomputable def monkeySaddlePhaseIntegral2 (x y px py : ℝ) : ℝ :=
  -px * py + (x ^ 2 * y - (1 / 3) * y ^ 3) - ((1 / 3) * x ^ 3 - x * y ^ 2)

theorem monkeySaddlePhaseIntegral2_def (x y px py : ℝ) :
    monkeySaddlePhaseIntegral2 x y px py =
      -px * py + (x ^ 2 * y - (1 / 3) * y ^ 3) - ((1 / 3) * x ^ 3 - x * y ^ 2) := rfl

/-- Modulated monkey-saddle Hamiltonian $\mathcal{H}_{MS} = \omega(t) I_1$ (**Proposition 3.5**). -/
noncomputable def monkeySaddleModulatedHamiltonian (ω : ℝ → ℝ) (t x y px py : ℝ) : ℝ :=
  ω t * monkeySaddlePhaseIntegral1 x y px py

theorem monkeySaddleModulatedHamiltonian_def (ω : ℝ → ℝ) (t x y px py : ℝ) :
    monkeySaddleModulatedHamiltonian ω t x y px py =
      ω t * monkeySaddlePhaseIntegral1 x y px py := rfl

/-- Pullback of `monkeySaddlePhaseIntegral1` under the Legendre transformation
$p_x = \dot{x}/\omega(t)$, $p_y = -\dot{y}/\omega(t)$ recovers
`generalizedKapitzaFirstIntegral1`. -/
theorem monkeySaddlePhaseIntegral1_pullback (ω x y : ℝ → ℝ) (t : ℝ) :
    monkeySaddlePhaseIntegral1 (x t) (y t)
      (kapitzaLegendrePx ω t (deriv x t)) (kapitzaLegendrePy ω t (deriv y t)) =
      generalizedKapitzaFirstIntegral1 ω x y t := by
  unfold monkeySaddlePhaseIntegral1 kapitzaLegendrePx kapitzaLegendrePy
    generalizedKapitzaFirstIntegral1
  ring

/-- Pullback of `monkeySaddlePhaseIntegral2` under the Legendre transformation
$p_x = \dot{x}/\omega(t)$, $p_y = -\dot{y}/\omega(t)$ recovers
`generalizedKapitzaFirstIntegral2`. -/
theorem monkeySaddlePhaseIntegral2_pullback (ω x y : ℝ → ℝ) (t : ℝ) :
    monkeySaddlePhaseIntegral2 (x t) (y t)
      (kapitzaLegendrePx ω t (deriv x t)) (kapitzaLegendrePy ω t (deriv y t)) =
      generalizedKapitzaFirstIntegral2 ω x y t := by
  unfold monkeySaddlePhaseIntegral2 kapitzaLegendrePx kapitzaLegendrePy
    generalizedKapitzaFirstIntegral2
  ring

/-- Partial derivatives of the monkey-saddle phase-space first integral
`monkeySaddlePhaseIntegral1`. -/
theorem deriv_monkeySaddlePhaseIntegral1 (x y px py : ℝ) :
    deriv (fun qx ↦ monkeySaddlePhaseIntegral1 qx y px py) x = (x ^ 2 - y ^ 2) + 2 * x * y ∧
      deriv (fun qy ↦ monkeySaddlePhaseIntegral1 x qy px py) y = (x ^ 2 - y ^ 2) - 2 * x * y ∧
      deriv (fun kx ↦ monkeySaddlePhaseIntegral1 x y kx py) px = px ∧
      deriv (fun ky ↦ monkeySaddlePhaseIntegral1 x y px ky) py = -py := by
  have hx : (fun qx ↦ monkeySaddlePhaseIntegral1 qx y px py) =
      fun z ↦ ((1 / 2) * (px ^ 2 - py ^ 2) - (1 / 3) * y ^ 3) +
        (-y ^ 2) * z + y * z ^ 2 + (1 / 3) * z ^ 3 := by
    ext z; unfold monkeySaddlePhaseIntegral1; ring
  have hy : (fun qy ↦ monkeySaddlePhaseIntegral1 x qy px py) =
      fun z ↦ ((1 / 2) * (px ^ 2 - py ^ 2) + (1 / 3) * x ^ 3) +
        (x ^ 2) * z + (-x) * z ^ 2 + (-(1 / 3)) * z ^ 3 := by
    ext z; unfold monkeySaddlePhaseIntegral1; ring
  have hpx : (fun kx ↦ monkeySaddlePhaseIntegral1 x y kx py) =
      fun z ↦ (-(1 / 2) * py ^ 2 + ((1 / 3) * x ^ 3 - x * y ^ 2) + (x ^ 2 * y - (1 / 3) * y ^ 3)) +
        0 * z + (1 / 2) * z ^ 2 + 0 * z ^ 3 := by
    ext z; unfold monkeySaddlePhaseIntegral1; ring
  have hpy : (fun ky ↦ monkeySaddlePhaseIntegral1 x y px ky) =
      fun z ↦ ((1 / 2) * px ^ 2 + ((1 / 3) * x ^ 3 - x * y ^ 2) + (x ^ 2 * y - (1 / 3) * y ^ 3)) +
        0 * z + (-(1 / 2)) * z ^ 2 + 0 * z ^ 3 := by
    ext z; unfold monkeySaddlePhaseIntegral1; ring
  rw [hx, hy, hpx, hpy, deriv_poly3, deriv_poly3, deriv_poly3, deriv_poly3]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **Proposition 3.5**: Under the Legendre transformation $p_x = \dot{x}/\omega(t)$,
$p_y = -\dot{y}/\omega(t)$, Hamilton's canonical equations for the modulated monkey-saddle
Hamiltonian $\mathcal{H}_{MS} = \omega(t) I_1$ are equivalent to the generalized parametric
Kapitza system `IsGeneralizedParametricKapitzaSolution ω x y t`. -/
theorem prop_3_5_hamilton_iff_isGeneralizedParametricKapitzaSolution
    (ω x y : ℝ → ℝ) (t : ℝ) :
    (deriv (fun s ↦ kapitzaLegendrePx ω s (deriv x s)) t =
        -deriv (fun qx ↦ monkeySaddleModulatedHamiltonian ω t qx (y t)
          (kapitzaLegendrePx ω t (deriv x t)) (kapitzaLegendrePy ω t (deriv y t))) (x t) ∧
     deriv (fun s ↦ kapitzaLegendrePy ω s (deriv y s)) t =
        -deriv (fun qy ↦ monkeySaddleModulatedHamiltonian ω t (x t) qy
          (kapitzaLegendrePx ω t (deriv x t)) (kapitzaLegendrePy ω t (deriv y t))) (y t)) ↔
    IsGeneralizedParametricKapitzaSolution ω x y t := by
  rcases deriv_monkeySaddlePhaseIntegral1 (x t) (y t)
    (kapitzaLegendrePx ω t (deriv x t)) (kapitzaLegendrePy ω t (deriv y t)) with
    ⟨hx1, hy1, _, _⟩
  have hdx : deriv (fun qx ↦ monkeySaddleModulatedHamiltonian ω t qx (y t)
      (kapitzaLegendrePx ω t (deriv x t)) (kapitzaLegendrePy ω t (deriv y t))) (x t) =
      ω t * ((x t ^ 2 - y t ^ 2) + 2 * x t * y t) := by
    unfold monkeySaddleModulatedHamiltonian
    rw [deriv_const_mul_field, hx1]
  have hdy : deriv (fun qy ↦ monkeySaddleModulatedHamiltonian ω t (x t) qy
      (kapitzaLegendrePx ω t (deriv x t)) (kapitzaLegendrePy ω t (deriv y t))) (y t) =
      ω t * ((x t ^ 2 - y t ^ 2) - 2 * x t * y t) := by
    unfold monkeySaddleModulatedHamiltonian
    rw [deriv_const_mul_field, hy1]
  rw [hdx, hdy, isGeneralizedParametricKapitzaSolution_iff]
  simp only [kapitzaLegendrePx_apply, kapitzaLegendrePy_apply]
  have hneg : deriv (fun s ↦ -(deriv y s / ω s)) t = -deriv (fun s ↦ deriv y s / ω s) t :=
    deriv.neg
  rw [hneg]
  exact ⟨fun ⟨hx, hy⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨hx, hy⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Partial derivatives of the second monkey-saddle phase-space integral
`monkeySaddlePhaseIntegral2`. -/
theorem deriv_monkeySaddlePhaseIntegral2 (x y px py : ℝ) :
    deriv (fun qx ↦ monkeySaddlePhaseIntegral2 qx y px py) x = 2 * x * y - (x ^ 2 - y ^ 2) ∧
      deriv (fun qy ↦ monkeySaddlePhaseIntegral2 x qy px py) y = (x ^ 2 - y ^ 2) + 2 * x * y ∧
      deriv (fun kx ↦ monkeySaddlePhaseIntegral2 x y kx py) px = -py ∧
      deriv (fun ky ↦ monkeySaddlePhaseIntegral2 x y px ky) py = -px := by
  have hx : (fun qx ↦ monkeySaddlePhaseIntegral2 qx y px py) =
      fun z ↦ (-px * py - (1 / 3) * y ^ 3) + (y ^ 2) * z + y * z ^ 2 + (-(1 / 3)) * z ^ 3 := by
    ext z; unfold monkeySaddlePhaseIntegral2; ring
  have hy : (fun qy ↦ monkeySaddlePhaseIntegral2 x qy px py) =
      fun z ↦ (-px * py - (1 / 3) * x ^ 3) + (x ^ 2) * z + x * z ^ 2 + (-(1 / 3)) * z ^ 3 := by
    ext z; unfold monkeySaddlePhaseIntegral2; ring
  have hpx : (fun kx ↦ monkeySaddlePhaseIntegral2 x y kx py) =
      fun z ↦ ((x ^ 2 * y - (1 / 3) * y ^ 3) - ((1 / 3) * x ^ 3 - x * y ^ 2)) +
        (-py) * z + 0 * z ^ 2 + 0 * z ^ 3 := by
    ext z; unfold monkeySaddlePhaseIntegral2; ring
  have hpy : (fun ky ↦ monkeySaddlePhaseIntegral2 x y px ky) =
      fun z ↦ ((x ^ 2 * y - (1 / 3) * y ^ 3) - ((1 / 3) * x ^ 3 - x * y ^ 2)) +
        (-px) * z + 0 * z ^ 2 + 0 * z ^ 3 := by
    ext z; unfold monkeySaddlePhaseIntegral2; ring
  rw [hx, hy, hpx, hpy, deriv_poly3, deriv_poly3, deriv_poly3, deriv_poly3]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Poisson involution $\{I_1, I_2\} = 0$ of the monkey-saddle phase-space first integrals. -/
@[simp]
theorem canonicalPoissonBracket2D_monkeySaddlePhaseIntegrals (x y px py : ℝ) :
    canonicalPoissonBracket2D monkeySaddlePhaseIntegral1 monkeySaddlePhaseIntegral2
      x y px py = 0 := by
  rcases deriv_monkeySaddlePhaseIntegral1 x y px py with ⟨h1x, h1y, h1px, h1py⟩
  rcases deriv_monkeySaddlePhaseIntegral2 x y px py with ⟨h2x, h2y, h2px, h2py⟩
  unfold canonicalPoissonBracket2D
  rw [h1x, h1y, h1px, h1py, h2x, h2y, h2px, h2py]
  ring

/-- Poisson involution $\{\mathcal{H}_{MS}, \mathcal{H}_2\} = 0$ of the time-modulated
monkey-saddle Hamiltonians. -/
@[simp]
theorem canonicalPoissonBracket2D_monkeySaddleModulatedHamiltonians
    (ω : ℝ → ℝ) (t x y px py : ℝ) :
    canonicalPoissonBracket2D (monkeySaddleModulatedHamiltonian ω t)
      (fun qx qy kx ky ↦ ω t * monkeySaddlePhaseIntegral2 qx qy kx ky) x y px py = 0 := by
  have h := canonicalPoissonBracket2D_monkeySaddlePhaseIntegrals x y px py
  unfold canonicalPoissonBracket2D monkeySaddleModulatedHamiltonian at *
  simp only [deriv_const_mul_field]
  linear_combination (ω t) ^ 2 * h

/-- Uncorrected phase-space expression with $+p_x p_y$ instead of $-p_x p_y$, used to document the
sign discrepancy in eq. (3.18) under the Legendre transformation $p_y = -\dot{y}/\omega(t)$. -/
noncomputable def paperMonkeySaddlePhaseIntegral2 (x y px py : ℝ) : ℝ :=
  px * py + (x ^ 2 * y - (1 / 3) * y ^ 3) - ((1 / 3) * x ^ 3 - x * y ^ 2)

theorem paperMonkeySaddlePhaseIntegral2_def (x y px py : ℝ) :
    paperMonkeySaddlePhaseIntegral2 x y px py =
      px * py + (x ^ 2 * y - (1 / 3) * y ^ 3) - ((1 / 3) * x ^ 3 - x * y ^ 2) := rfl

/-- Counterexample showing that if $+p_x p_y$ is used instead of $-p_x p_y$ in the monkey-saddle
phase-space integral `paperMonkeySaddlePhaseIntegral2`, it neither pulls back to $I_2$ under the
Legendre transformation $p_x = \dot{x}/\omega(t)$, $p_y = -\dot{y}/\omega(t)$ nor
Poisson-commutes with $I_1$. -/
theorem paperMonkeySaddlePhaseIntegral2_counterexample :
    let ω : ℝ → ℝ := fun _ ↦ 1
    let x : ℝ → ℝ := fun s ↦ s + 1
    let y : ℝ → ℝ := fun s ↦ -s
    paperMonkeySaddlePhaseIntegral2 (x 0) (y 0)
        (kapitzaLegendrePx ω 0 (deriv x 0)) (kapitzaLegendrePy ω 0 (deriv y 0)) ≠
      generalizedKapitzaFirstIntegral2 ω x y 0 ∧
    canonicalPoissonBracket2D monkeySaddlePhaseIntegral1 paperMonkeySaddlePhaseIntegral2
      1 0 1 1 ≠ 0 := by
  dsimp only
  have hdx : deriv (fun s : ℝ ↦ s + 1) 0 = 1 := by
    have heq : (fun s : ℝ ↦ s + 1) = fun z ↦ 1 + 1 * z + 0 * z ^ 2 + 0 * z ^ 3 := by ext z; ring
    rw [heq, deriv_poly3]; ring
  have hdy : deriv (fun s : ℝ ↦ -s) 0 = -1 := by
    have heq : (fun s : ℝ ↦ -s) = fun z ↦ 0 + (-1) * z + 0 * z ^ 2 + 0 * z ^ 3 := by ext z; ring
    rw [heq, deriv_poly3]; ring
  refine ⟨?_, ?_⟩
  · unfold paperMonkeySaddlePhaseIntegral2 generalizedKapitzaFirstIntegral2
      kapitzaLegendrePx kapitzaLegendrePy
    rw [hdx, hdy]; norm_num
  · rcases deriv_monkeySaddlePhaseIntegral1 1 0 1 1 with ⟨h1x, h1y, h1px, h1py⟩
    have h2x : (fun qx : ℝ ↦ paperMonkeySaddlePhaseIntegral2 qx 0 1 1) =
        fun z ↦ 1 + 0 * z + 0 * z ^ 2 + (-(1 / 3)) * z ^ 3 := by
      ext z; unfold paperMonkeySaddlePhaseIntegral2; ring
    have h2y : (fun qy : ℝ ↦ paperMonkeySaddlePhaseIntegral2 1 qy 1 1) =
        fun z ↦ (2 / 3) + 1 * z + 1 * z ^ 2 + (-(1 / 3)) * z ^ 3 := by
      ext z; unfold paperMonkeySaddlePhaseIntegral2; ring
    have h2px : (fun kx : ℝ ↦ paperMonkeySaddlePhaseIntegral2 1 0 kx 1) =
        fun z ↦ (-(1 / 3)) + 1 * z + 0 * z ^ 2 + 0 * z ^ 3 := by
      ext z; unfold paperMonkeySaddlePhaseIntegral2; ring
    have h2py : (fun ky : ℝ ↦ paperMonkeySaddlePhaseIntegral2 1 0 1 ky) =
        fun z ↦ (-(1 / 3)) + 1 * z + 0 * z ^ 2 + 0 * z ^ 3 := by
      ext z; unfold paperMonkeySaddlePhaseIntegral2; ring
    unfold canonicalPoissonBracket2D
    rw [h1x, h1y, h1px, h1py, h2x, h2y, h2px, h2py,
      deriv_poly3, deriv_poly3, deriv_poly3]
    norm_num

end Papers.arxiv_2104_06319
