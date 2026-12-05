module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Karczewska, Piotr Rozmej, "Inverted
   solutions of KdV-type and Gardner equations", arXiv:2107.14237,
   https://arxiv.org/abs/2107.14237, DOI: https://doi.org/10.12693/APhysPolA.140.445. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import PaperLib.Analysis.SpecialFunctions.HyperbolicSecant
public import Papers.arxiv_2107_14237.KdVSolutions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Two-Soliton Solutions of the Korteweg-de Vries Equation

Formalization of the two-soliton part of Section 1.1 (`main.tex:105-123, 147`) of
Anna Karczewska and Piotr Rozmej, *"Inverted solutions of KdV-type and Gardner equations"*
(`arXiv:2107.14237v1`), under standard Lean axioms:

1. Shared Hirota bilinear quotient calculus `isKdVSolution_hirota_tau`, Hirota inversion scaling
   `hirota_tau_invertWave` (`main.tex:147`), and hyperbolic/complex helpers (`cpow_ofReal_half`,
   `sq_I_mul_sub`).
2. Two-soliton solutions (``, ``, ``):
   globally smooth Hirota representation, fixed-frame and moving-frame KdV proofs and inversion
   symmetry, regular-locus agreement and PDE verification on $\{\Theta_2(x, t) \neq 0\}$,
   non-constancy, and unified complex principal-square-root inversion.
-/

public section

namespace Papers.arxiv_2107_14237

/-! ### Phase arguments and shared Hirota bilinear quotient calculus -/

/-- Phase argument $\Theta_i(x, t)$ (``, `main.tex:108-109`). -/
noncomputable def solitonTheta (α β A_i x t : ℝ) : ℝ :=
  Real.sqrt ((3 * α / (4 * β)) * A_i) * (x - t * (1 + (α / 2) * A_i))

theorem solitonTheta_def (α β A_i x t : ℝ) :
    solitonTheta α β A_i x t =
      Real.sqrt ((3 * α / (4 * β)) * A_i) * (x - t * (1 + (α / 2) * A_i)) := by rfl

/-- Simultaneous sign reversal $(A_i, \alpha) \mapsto (-A_i, -\alpha)$ leaves $\Theta_i$
invariant. -/
@[simp]
theorem solitonTheta_neg (α β A_i x t : ℝ) :
    solitonTheta (-α) β (-A_i) x t = solitonTheta α β A_i x t := by
  rw [solitonTheta_def, solitonTheta_def]; congr 1
  · congr 1; ring
  · ring

/-- Spatial derivative of the soliton phase argument $\Theta_i(x, t)$. -/
theorem hasDerivAt_solitonTheta_space (α β A_i x t : ℝ) :
    HasDerivAt (fun y ↦ solitonTheta α β A_i y t) (Real.sqrt ((3 * α / (4 * β)) * A_i)) x := by
  simpa [solitonTheta_def] using
    (((hasDerivAt_id x).sub_const _).const_mul _).congr_deriv (by ring)

/-- Time derivative of the soliton phase argument $\Theta_i(x, t)$. -/
theorem hasDerivAt_solitonTheta_time (α β A_i x t : ℝ) :
    HasDerivAt (fun s ↦ solitonTheta α β A_i x s)
      (-Real.sqrt ((3 * α / (4 * β)) * A_i) * (1 + (α / 2) * A_i)) t := by
  simpa [solitonTheta_def] using
    (((hasDerivAt_const t _).sub ((hasDerivAt_id t).mul_const _)).const_mul _).congr_deriv
      (by ring)

/-- Joint differentiability of $(x, t) \mapsto \Theta_i(x, t)$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem differentiable_solitonTheta_uncurry (α β A_i : ℝ) :
    Differentiable ℝ (Function.uncurry (solitonTheta α β A_i)) := by
  have hfn : Function.uncurry (solitonTheta α β A_i) = fun p : ℝ × ℝ ↦
      Real.sqrt ((3 * α / (4 * β)) * A_i) * (p.1 - p.2 * (1 + (α / 2) * A_i)) := by
    ext ⟨x, t⟩; simp [Function.uncurry, solitonTheta_def]
  rw [hfn]
  exact (differentiable_fst.sub (differentiable_snd.mul_const _)).const_mul _

private lemma hasDerivAt_twoCosh {a b r₁ r₂ : ℝ} {f₁ f₂ : ℝ → ℝ} {x : ℝ}
    (hf₁ : HasDerivAt f₁ r₁ x) (hf₂ : HasDerivAt f₂ r₂ x) :
    HasDerivAt (fun z ↦ a * Real.cosh (f₁ z) + b * Real.cosh (f₂ z))
      (a * r₁ * Real.sinh (f₁ x) + b * r₂ * Real.sinh (f₂ x)) x :=
  ((((Real.hasDerivAt_cosh _).comp x hf₁).const_mul a).add
    (((Real.hasDerivAt_cosh _).comp x hf₂).const_mul b)).congr_deriv (by ring)

private lemma hasDerivAt_twoSinh {a b r₁ r₂ : ℝ} {f₁ f₂ : ℝ → ℝ} {x : ℝ}
    (hf₁ : HasDerivAt f₁ r₁ x) (hf₂ : HasDerivAt f₂ r₂ x) :
    HasDerivAt (fun z ↦ a * Real.sinh (f₁ z) + b * Real.sinh (f₂ z))
      (a * r₁ * Real.cosh (f₁ x) + b * r₂ * Real.cosh (f₂ x)) x :=
  ((((Real.hasDerivAt_sinh _).comp x hf₁).const_mul a).add
    (((Real.hasDerivAt_sinh _).comp x hf₂).const_mul b)).congr_deriv (by ring)

/-- Derivative of a four-term linear combination of hyperbolic cosines. -/
theorem hasDerivAt_fourCosh {c₁ c₂ c₃ c₄ r₁ r₂ r₃ r₄ : ℝ}
    {f₁ f₂ f₃ f₄ : ℝ → ℝ} {x : ℝ}
    (hf₁ : HasDerivAt f₁ r₁ x) (hf₂ : HasDerivAt f₂ r₂ x)
    (hf₃ : HasDerivAt f₃ r₃ x) (hf₄ : HasDerivAt f₄ r₄ x) :
    HasDerivAt (fun z ↦ c₁ * Real.cosh (f₁ z) + c₂ * Real.cosh (f₂ z) +
        c₃ * Real.cosh (f₃ z) + c₄ * Real.cosh (f₄ z))
      (c₁ * r₁ * Real.sinh (f₁ x) + c₂ * r₂ * Real.sinh (f₂ x) +
        c₃ * r₃ * Real.sinh (f₃ x) + c₄ * r₄ * Real.sinh (f₄ x)) x :=
  ((((((Real.hasDerivAt_cosh _).comp x hf₁).const_mul c₁).add
      (((Real.hasDerivAt_cosh _).comp x hf₂).const_mul c₂)).add
    (((Real.hasDerivAt_cosh _).comp x hf₃).const_mul c₃)).add
    (((Real.hasDerivAt_cosh _).comp x hf₄).const_mul c₄)).congr_deriv (by ring)

/-- Derivative of a four-term linear combination of hyperbolic sines. -/
theorem hasDerivAt_fourSinh {c₁ c₂ c₃ c₄ r₁ r₂ r₃ r₄ : ℝ}
    {f₁ f₂ f₃ f₄ : ℝ → ℝ} {x : ℝ}
    (hf₁ : HasDerivAt f₁ r₁ x) (hf₂ : HasDerivAt f₂ r₂ x)
    (hf₃ : HasDerivAt f₃ r₃ x) (hf₄ : HasDerivAt f₄ r₄ x) :
    HasDerivAt (fun z ↦ c₁ * Real.sinh (f₁ z) + c₂ * Real.sinh (f₂ z) +
        c₃ * Real.sinh (f₃ z) + c₄ * Real.sinh (f₄ z))
      (c₁ * r₁ * Real.cosh (f₁ x) + c₂ * r₂ * Real.cosh (f₂ x) +
        c₃ * r₃ * Real.cosh (f₃ x) + c₄ * r₄ * Real.cosh (f₄ x)) x :=
  ((((((Real.hasDerivAt_sinh _).comp x hf₁).const_mul c₁).add
      (((Real.hasDerivAt_sinh _).comp x hf₂).const_mul c₂)).add
    (((Real.hasDerivAt_sinh _).comp x hf₃).const_mul c₃)).add
    (((Real.hasDerivAt_sinh _).comp x hf₄).const_mul c₄)).congr_deriv (by ring)

private lemma hasDerivAt_hirota_v {τ τ₁ τ₂ : ℝ → ℝ} {dτ dτ₁ dτ₂ x : ℝ}
    (hτ : HasDerivAt τ dτ x) (hτ₁ : HasDerivAt τ₁ dτ₁ x) (hτ₂ : HasDerivAt τ₂ dτ₂ x)
    (hne : τ x ≠ 0) :
    HasDerivAt (fun y ↦ (τ y * τ₂ y - τ₁ y ^ 2) / τ y ^ 2)
      ((τ x ^ 2 * dτ₂ - τ x * τ₂ x * dτ - 2 * τ x * τ₁ x * dτ₁ + 2 * τ₁ x ^ 2 * dτ) /
        τ x ^ 3) x := by
  refine (((hτ.mul hτ₂).sub (hτ₁.pow 2)).div (hτ.pow 2) (pow_ne_zero 2 hne)).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat]; field_simp [hne]; ring

private lemma hasDerivAt_hirota_vx {τ τ₁ τ₂ τ₃ : ℝ → ℝ} {τ₄ x : ℝ}
    (hτ : HasDerivAt τ (τ₁ x) x) (hτ₁ : HasDerivAt τ₁ (τ₂ x) x)
    (hτ₂ : HasDerivAt τ₂ (τ₃ x) x) (hτ₃ : HasDerivAt τ₃ τ₄ x) (hne : τ x ≠ 0) :
    HasDerivAt (fun y ↦ (τ y ^ 2 * τ₃ y - 3 * τ y * τ₁ y * τ₂ y + 2 * τ₁ y ^ 3) / τ y ^ 3)
      ((τ x * τ₄ - 4 * τ₁ x * τ₃ x + 3 * τ₂ x ^ 2) / τ x ^ 2 -
        6 * ((τ x * τ₂ x - τ₁ x ^ 2) / τ x ^ 2) ^ 2) x := by
  have hnum := ((((hτ.pow 2).mul hτ₃).sub (((hτ.const_mul 3).mul hτ₁).mul hτ₂)).add
    ((hτ₁.pow 3).const_mul 2))
  refine (hnum.div (hτ.pow 3) (pow_ne_zero 3 hne)).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat]
  field_simp [hne]; ring

private lemma hasDerivAt_hirota_Q1 {τ τ₁ τ₂ τt τ₁t : ℝ → ℝ} {τ₃ τ₂t x : ℝ}
    (hτ : HasDerivAt τ (τ₁ x) x) (hτ₁ : HasDerivAt τ₁ (τ₂ x) x)
    (hτ₂ : HasDerivAt τ₂ τ₃ x) (hτt : HasDerivAt τt (τ₁t x) x)
    (hτ₁t : HasDerivAt τ₁t τ₂t x) (hne : τ x ≠ 0) :
    HasDerivAt (fun y ↦ (τ y * (τ₁t y + τ₂ y) - τ₁ y * (τt y + τ₁ y)) / τ y ^ 2)
      ((τ x ^ 2 * τ₂t - τ x * τ₂ x * τt x - 2 * τ x * τ₁ x * τ₁t x + 2 * τ₁ x ^ 2 * τt x) /
        τ x ^ 3 + (τ x ^ 2 * τ₃ - 3 * τ x * τ₁ x * τ₂ x + 2 * τ₁ x ^ 3) / τ x ^ 3) x := by
  have hnum := (hτ.mul (hτ₁t.add hτ₂)).sub (hτ₁.mul (hτt.add hτ₁))
  refine (hnum.div (hτ.pow 2) (pow_ne_zero 2 hne)).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat]
  field_simp [hne]; ring

/-- Shared Hirota bilinear quotient theorem: if $\tau(x, t) \neq 0$ has spatial derivatives
$\tau_1, \tau_2, \tau_3, \tau_4$ and time derivatives $\tau_t, \tau_{1t}, \tau_{2t}$ with
$x \mapsto \tau_t(x, t), \tau_{1t}(x, t), \tau_{2t}(x, t)$ continuous and satisfies the Hirota
bilinear KdV equation, then
$u(x, t) = \frac{4\beta}{3\alpha}\frac{\tau\tau_2 - \tau_1^2}{\tau^2}$ solves the fixed-frame
KdV equation (``, `main.tex:59, 108-112`). -/
theorem isKdVSolution_hirota_tau {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {τ τ₁ τ₂ τ₃ τ₄ τt τ₁t τ₂t : ℝ → ℝ → ℝ}
    (hτ_ne : ∀ x t, τ x t ≠ 0)
    (hτx : ∀ x t, HasDerivAt (fun y ↦ τ y t) (τ₁ x t) x)
    (hτ₁x : ∀ x t, HasDerivAt (fun y ↦ τ₁ y t) (τ₂ x t) x)
    (hτ₂x : ∀ x t, HasDerivAt (fun y ↦ τ₂ y t) (τ₃ x t) x)
    (hτ₃x : ∀ x t, HasDerivAt (fun y ↦ τ₃ y t) (τ₄ x t) x)
    (hτ_t : ∀ x t, HasDerivAt (fun s ↦ τ x s) (τt x t) t)
    (hτ₁_t : ∀ x t, HasDerivAt (fun s ↦ τ₁ x s) (τ₁t x t) t)
    (hτ₂_t : ∀ x t, HasDerivAt (fun s ↦ τ₂ x s) (τ₂t x t) t)
    (hτtx : ∀ x t, HasDerivAt (fun y ↦ τt y t) (τ₁t x t) x)
    (hτ₁tx : ∀ x t, HasDerivAt (fun y ↦ τ₁t y t) (τ₂t x t) x)
    (hτt_cont : ∀ t, Continuous (fun y ↦ τt y t))
    (hτ₁t_cont : ∀ t, Continuous (fun y ↦ τ₁t y t))
    (hτ₂t_cont : ∀ t, Continuous (fun y ↦ τ₂t y t))
    (hH : ∀ x t, τ x t * (τ₁t x t + τ₂ x t) - τ₁ x t * (τt x t + τ₁ x t) +
      (β / 6) * (τ x t * τ₄ x t - 4 * τ₁ x t * τ₃ x t + 3 * τ₂ x t ^ 2) = 0) :
    IsKdVSolution α β (fun x t ↦ (4 * β / (3 * α)) * ((τ x t * τ₂ x t -
      τ₁ x t ^ 2) / τ x t ^ 2)) := by
  set c : ℝ := 4 * β / (3 * α)
  let v : ℝ → ℝ → ℝ := fun x t ↦ (τ x t * τ₂ x t - τ₁ x t ^ 2) / τ x t ^ 2
  let vx : ℝ → ℝ → ℝ := fun x t ↦
    (τ x t ^ 2 * τ₃ x t - 3 * τ x t * τ₁ x t * τ₂ x t + 2 * τ₁ x t ^ 3) / τ x t ^ 3
  let vt : ℝ → ℝ → ℝ := fun x t ↦
    (τ x t ^ 2 * τ₂t x t - τ x t * τ₂ x t * τt x t - 2 * τ x t * τ₁ x t * τ₁t x t +
      2 * τ₁ x t ^ 2 * τt x t) / τ x t ^ 3
  let vxx : ℝ → ℝ → ℝ := fun x t ↦
    (τ x t * τ₄ x t - 4 * τ₁ x t * τ₃ x t + 3 * τ₂ x t ^ 2) / τ x t ^ 2 - 6 * v x t ^ 2
  let Q₁ : ℝ → ℝ → ℝ := fun x t ↦
    (τ x t * (τ₁t x t + τ₂ x t) - τ₁ x t * (τt x t + τ₁ x t)) / τ x t ^ 2
  have hvx : ∀ x t, HasDerivAt (fun y ↦ v y t) (vx x t) x := fun x t ↦
    (hasDerivAt_hirota_v (hτx x t) (hτ₁x x t) (hτ₂x x t) (hτ_ne x t)).congr_deriv
      (by dsimp only [vx]; ring)
  have hvt : ∀ x t, HasDerivAt (fun s ↦ v x s) (vt x t) t := fun x t ↦
    hasDerivAt_hirota_v (hτ_t x t) (hτ₁_t x t) (hτ₂_t x t) (hτ_ne x t)
  have hvxx : ∀ x t, HasDerivAt (fun y ↦ vx y t) (vxx x t) x := fun x t ↦
    hasDerivAt_hirota_vx (hτx x t) (hτ₁x x t) (hτ₂x x t) (hτ₃x x t) (hτ_ne x t)
  have hQ₁x : ∀ x t, HasDerivAt (fun y ↦ Q₁ y t) (vt x t + vx x t) x := fun x t ↦
    hasDerivAt_hirota_Q1 (hτx x t) (hτ₁x x t) (hτ₂x x t) (hτtx x t) (hτ₁tx x t) (hτ_ne x t)
  have hvxx_eq : ∀ x t, vxx x t = -(6 / β) * Q₁ x t - 6 * v x t ^ 2 := fun x t ↦ by
    have hH' := hH x t
    dsimp only [vxx, Q₁]; field_simp [hβ, hτ_ne x t]; linear_combination 6 * hH'
  have hvxxx : ∀ x t, HasDerivAt (fun y ↦ vxx y t)
      (-(6 / β) * (vt x t + vx x t) - 12 * v x t * vx x t) x := fun x t ↦ by
    rw [show (fun y ↦ vxx y t) = fun y ↦ -(6 / β) * Q₁ y t - 6 * v y t ^ 2 from
      funext fun y ↦ hvxx_eq y t]
    exact (((hQ₁x x t).const_mul (-(6 / β))).sub (((hvx x t).pow 2).const_mul 6)).congr_deriv
      (by ring)
  rw [isKdVSolution_iff]
  refine ⟨fun x t ↦ ((hvt x t).const_mul c).differentiableAt, fun t ↦ ?_, fun x t ↦ ?_⟩
  · have hτc : Continuous (fun y ↦ τ y t) :=
      continuous_iff_continuousAt.2 fun y ↦ (hτx y t).continuousAt
    have hτ₁c : Continuous (fun y ↦ τ₁ y t) :=
      continuous_iff_continuousAt.2 fun y ↦ (hτ₁x y t).continuousAt
    have hτ₂c : Continuous (fun y ↦ τ₂ y t) :=
      continuous_iff_continuousAt.2 fun y ↦ (hτ₂x y t).continuousAt
    have hvc : Continuous (fun y ↦ v y t) :=
      continuous_iff_continuousAt.2 fun y ↦ (hvx y t).continuousAt
    have hvxc : Continuous (fun y ↦ vx y t) :=
      continuous_iff_continuousAt.2 fun y ↦ (hvxx y t).continuousAt
    have h1 := hτt_cont t; have h2 := hτ₁t_cont t; have h3 := hτ₂t_cont t
    have hvtc : Continuous (fun y ↦ vt y t) := by
      dsimp only [vt]
      exact Continuous.div (by fun_prop) (by fun_prop) (fun y ↦ pow_ne_zero 3 (hτ_ne y t))
    exact contDiff_const.mul (contDiff_three_of_hasDerivAt (fun y ↦ hvx y t)
      (fun y ↦ hvxx y t) (fun y ↦ hvxxx y t) (by fun_prop))
  · rw [kdvResidual_smul, timeDeriv_def, spaceDeriv_def, (hvt x t).deriv, (hvx x t).deriv]
    have hdx3 : spaceIteratedDeriv 3 v x t =
        -(6 / β) * (vt x t + vx x t) - 12 * v x t * vx x t := by
      rw [spaceIteratedDeriv_def, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
        show deriv (fun y ↦ v y t) = fun y ↦ vx y t from funext fun y ↦ (hvx y t).deriv,
        show deriv (fun y ↦ vx y t) = fun y ↦ vxx y t from funext fun y ↦ (hvxx y t).deriv]
      exact (hvxxx x t).deriv
    rw [hdx3]; dsimp only [c]; field_simp [hα, hβ]; ring

/-- Wave inversion of a Hirota $\tau$-quotient profile $u(x, t) = \frac{4\beta}{3\alpha} v(x, t)$
replaces $\alpha$ with $-\alpha$ while leaving $v$ unchanged (`main.tex:147`). -/
theorem hirota_tau_invertWave (α β : ℝ) (v : ℝ → ℝ → ℝ) :
    invertWave (fun x t ↦ (4 * β / (3 * α)) * v x t) =
      fun x t ↦ (4 * β / (3 * (-α))) * v x t := by
  ext x t; simp only [invertWave_apply]; rw [mul_neg, div_neg]; ring

/-- Fixed-frame Hirota bilinear inversion symmetry (`main.tex:147`): under the Hirota bilinear
hypotheses, the inverted profile with $\alpha \mapsto -\alpha$ and unchanged $\tau$ solves the
fixed-frame KdV equation with parameter $-\alpha$. -/
theorem isKdVSolution_hirota_tau_invertWave {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {τ τ₁ τ₂ τ₃ τ₄ τt τ₁t τ₂t : ℝ → ℝ → ℝ}
    (hτ_ne : ∀ x t, τ x t ≠ 0)
    (hτx : ∀ x t, HasDerivAt (fun y ↦ τ y t) (τ₁ x t) x)
    (hτ₁x : ∀ x t, HasDerivAt (fun y ↦ τ₁ y t) (τ₂ x t) x)
    (hτ₂x : ∀ x t, HasDerivAt (fun y ↦ τ₂ y t) (τ₃ x t) x)
    (hτ₃x : ∀ x t, HasDerivAt (fun y ↦ τ₃ y t) (τ₄ x t) x)
    (hτ_t : ∀ x t, HasDerivAt (fun s ↦ τ x s) (τt x t) t)
    (hτ₁_t : ∀ x t, HasDerivAt (fun s ↦ τ₁ x s) (τ₁t x t) t)
    (hτ₂_t : ∀ x t, HasDerivAt (fun s ↦ τ₂ x s) (τ₂t x t) t)
    (hτtx : ∀ x t, HasDerivAt (fun y ↦ τt y t) (τ₁t x t) x)
    (hτ₁tx : ∀ x t, HasDerivAt (fun y ↦ τ₁t y t) (τ₂t x t) x)
    (hτt_cont : ∀ t, Continuous (fun y ↦ τt y t))
    (hτ₁t_cont : ∀ t, Continuous (fun y ↦ τ₁t y t))
    (hτ₂t_cont : ∀ t, Continuous (fun y ↦ τ₂t y t))
    (hH : ∀ x t, τ x t * (τ₁t x t + τ₂ x t) - τ₁ x t * (τt x t + τ₁ x t) +
      (β / 6) * (τ x t * τ₄ x t - 4 * τ₁ x t * τ₃ x t + 3 * τ₂ x t ^ 2) = 0) :
    IsKdVSolution (-α) β (fun x t ↦ (4 * β / (3 * (-α))) * ((τ x t * τ₂ x t -
      τ₁ x t ^ 2) / τ x t ^ 2)) := by
  rw [← hirota_tau_invertWave]
  exact isKdVSolution_invertWave (isKdVSolution_hirota_tau hα hβ hτ_ne hτx hτ₁x hτ₂x hτ₃x
    hτ_t hτ₁_t hτ₂_t hτtx hτ₁tx hτt_cont hτ₁t_cont hτ₂t_cont hH)

/-- Moving-frame Hirota inversion symmetry (``, `main.tex:147`): if a jointly
differentiable Hirota quotient satisfies the Hirota bilinear hypotheses, then in the moving frame
its $(-\alpha)$-inversion solves the moving-frame KdV equation with parameter $-\alpha$. -/
theorem isKdVMovingSolution_hirota_tau_invertWave {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {τ τ₁ τ₂ τ₃ τ₄ τt τ₁t τ₂t : ℝ → ℝ → ℝ}
    (hτ_ne : ∀ x t, τ x t ≠ 0)
    (hτx : ∀ x t, HasDerivAt (fun y ↦ τ y t) (τ₁ x t) x)
    (hτ₁x : ∀ x t, HasDerivAt (fun y ↦ τ₁ y t) (τ₂ x t) x)
    (hτ₂x : ∀ x t, HasDerivAt (fun y ↦ τ₂ y t) (τ₃ x t) x)
    (hτ₃x : ∀ x t, HasDerivAt (fun y ↦ τ₃ y t) (τ₄ x t) x)
    (hτ_t : ∀ x t, HasDerivAt (fun s ↦ τ x s) (τt x t) t)
    (hτ₁_t : ∀ x t, HasDerivAt (fun s ↦ τ₁ x s) (τ₁t x t) t)
    (hτ₂_t : ∀ x t, HasDerivAt (fun s ↦ τ₂ x s) (τ₂t x t) t)
    (hτtx : ∀ x t, HasDerivAt (fun y ↦ τt y t) (τ₁t x t) x)
    (hτ₁tx : ∀ x t, HasDerivAt (fun y ↦ τ₁t y t) (τ₂t x t) x)
    (hτt_cont : ∀ t, Continuous (fun y ↦ τt y t))
    (hτ₁t_cont : ∀ t, Continuous (fun y ↦ τ₁t y t))
    (hτ₂t_cont : ∀ t, Continuous (fun y ↦ τ₂t y t))
    (hH : ∀ x t, τ x t * (τ₁t x t + τ₂ x t) - τ₁ x t * (τt x t + τ₁ x t) +
      (β / 6) * (τ x t * τ₄ x t - 4 * τ₁ x t * τ₃ x t + 3 * τ₂ x t ^ 2) = 0)
    (hdiff : Differentiable ℝ (Function.uncurry
      (fun x t ↦ (4 * β / (3 * α)) * ((τ x t * τ₂ x t - τ₁ x t ^ 2) / τ x t ^ 2)))) :
    IsKdVMovingSolution (-α) β (toMovingFrame
      (fun x t ↦ (4 * β / (3 * (-α))) * ((τ x t * τ₂ x t - τ₁ x t ^ 2) / τ x t ^ 2))) := by
  rw [← hirota_tau_invertWave, toMovingFrame_invertWave]
  exact isKdVMovingSolution_invertWave
    ((isKdVMovingSolution_toMovingFrame_iff hdiff).2
      (isKdVSolution_hirota_tau hα hβ hτ_ne hτx hτ₁x hτ₂x hτ₃x hτ_t hτ₁_t hτ₂_t
        hτtx hτ₁tx hτt_cont hτ₁t_cont hτ₂t_cont hH))

/-! ### Two-soliton solutions (``, ``,
  `main.tex:105-123`) -/

/-- Real two-soliton formula (``, `main.tex:112`). -/
noncomputable def kdvTwoSoliton (α β A₁ A₂ x t : ℝ) : ℝ :=
  ((A₂ - A₁) * (A₁ * Real.sech (solitonTheta α β A₁ x t) ^ 2 +
      A₂ * Real.csch (solitonTheta α β A₂ x t) ^ 2)) /
    (Real.sqrt A₁ * Real.tanh (solitonTheta α β A₁ x t) -
      Real.sqrt A₂ * Real.coth (solitonTheta α β A₂ x t)) ^ 2

theorem kdvTwoSoliton_def (α β A₁ A₂ x t : ℝ) :
    kdvTwoSoliton α β A₁ A₂ x t =
      ((A₂ - A₁) * (A₁ * Real.sech (solitonTheta α β A₁ x t) ^ 2 +
          A₂ * Real.csch (solitonTheta α β A₂ x t) ^ 2)) /
        (Real.sqrt A₁ * Real.tanh (solitonTheta α β A₁ x t) -
          Real.sqrt A₂ * Real.coth (solitonTheta α β A₂ x t)) ^ 2 := by rfl

/-- Globally smooth two-soliton formula removing the removable singularity at $\Theta_2 = 0$. -/
noncomputable def kdvTwoSolitonSmooth (α β A₁ A₂ x t : ℝ) : ℝ :=
  ((A₂ - A₁) * (A₁ * Real.sinh (solitonTheta α β A₂ x t) ^ 2 +
      A₂ * Real.cosh (solitonTheta α β A₁ x t) ^ 2)) /
    (Real.sqrt A₁ * Real.sinh (solitonTheta α β A₁ x t) * Real.sinh (solitonTheta α β A₂ x t) -
      Real.sqrt A₂ * Real.cosh (solitonTheta α β A₁ x t) *
        Real.cosh (solitonTheta α β A₂ x t)) ^ 2

theorem kdvTwoSolitonSmooth_def (α β A₁ A₂ x t : ℝ) :
    kdvTwoSolitonSmooth α β A₁ A₂ x t =
      ((A₂ - A₁) * (A₁ * Real.sinh (solitonTheta α β A₂ x t) ^ 2 +
          A₂ * Real.cosh (solitonTheta α β A₁ x t) ^ 2)) /
        (Real.sqrt A₁ * Real.sinh (solitonTheta α β A₁ x t) *
            Real.sinh (solitonTheta α β A₂ x t) -
          Real.sqrt A₂ * Real.cosh (solitonTheta α β A₁ x t) *
            Real.cosh (solitonTheta α β A₂ x t)) ^ 2 := by rfl

/-- Away from $\Theta_2(x, t) = 0$, `kdvTwoSolitonSmooth` agrees with `kdvTwoSoliton`. -/
theorem kdvTwoSolitonSmooth_eq_kdvTwoSoliton {α β A₁ A₂ x t : ℝ}
    (hθ₂ : solitonTheta α β A₂ x t ≠ 0) :
    kdvTwoSolitonSmooth α β A₁ A₂ x t = kdvTwoSoliton α β A₁ A₂ x t := by
  rw [kdvTwoSolitonSmooth_def, kdvTwoSoliton_def, Real.sech_def, Real.csch_def,
    Real.tanh_eq_sinh_div_cosh, Real.coth_def]
  field_simp [(Real.cosh_pos _).ne', Real.sinh_ne_zero.2 hθ₂]

private lemma twoSoliton_hirota_bilinear (k₁ k₂ β φ₁ φ₂ : ℝ) :
    let p := k₁ + k₂; let q := k₁ - k₂; let cp := (k₂ - k₁) / 2; let cm := (k₂ + k₁) / 2
    let ω₁ := -(2 / 3) * β * (k₁ ^ 3 + k₂ ^ 3); let ω₂ := -(2 / 3) * β * (k₁ ^ 3 - k₂ ^ 3)
    let τ := cp * Real.cosh φ₁ + cm * Real.cosh φ₂
    let τ₁ := cp * p * Real.sinh φ₁ + cm * q * Real.sinh φ₂
    let τ₂ := cp * p ^ 2 * Real.cosh φ₁ + cm * q ^ 2 * Real.cosh φ₂
    let τ₃ := cp * p ^ 3 * Real.sinh φ₁ + cm * q ^ 3 * Real.sinh φ₂
    let τ₄ := cp * p ^ 4 * Real.cosh φ₁ + cm * q ^ 4 * Real.cosh φ₂
    let Dτ := cp * ω₁ * Real.sinh φ₁ + cm * ω₂ * Real.sinh φ₂
    let Dτ₁ := cp * p * ω₁ * Real.cosh φ₁ + cm * q * ω₂ * Real.cosh φ₂
    τ * Dτ₁ - τ₁ * Dτ + (β / 6) * (τ * τ₄ - 4 * τ₁ * τ₃ + 3 * τ₂ ^ 2) = 0 := by
  dsimp only
  linear_combination
    ((1 / 2) * β * k₁ * k₂ * (k₂ ^ 2 - k₁ ^ 2) ^ 2) * Real.cosh_sq_sub_sinh_sq φ₁ -
    ((1 / 2) * β * k₁ * k₂ * (k₂ ^ 2 - k₁ ^ 2) ^ 2) * Real.cosh_sq_sub_sinh_sq φ₂

private lemma twoSoliton_tau_log_deriv_num (k₁ k₂ θ₁ θ₂ : ℝ) :
    let p := k₁ + k₂; let q := k₁ - k₂; let cp := (k₂ - k₁) / 2; let cm := (k₂ + k₁) / 2
    let τ := cp * Real.cosh (θ₁ + θ₂) + cm * Real.cosh (θ₁ - θ₂)
    let τ₁ := cp * p * Real.sinh (θ₁ + θ₂) + cm * q * Real.sinh (θ₁ - θ₂)
    let τ₂ := cp * p ^ 2 * Real.cosh (θ₁ + θ₂) + cm * q ^ 2 * Real.cosh (θ₁ - θ₂)
    τ * τ₂ - τ₁ ^ 2 =
      (k₂ ^ 2 - k₁ ^ 2) * (k₁ ^ 2 * Real.sinh θ₂ ^ 2 + k₂ ^ 2 * Real.cosh θ₁ ^ 2) := by
  dsimp only
  have hcc : Real.cosh (θ₁ + θ₂) * Real.cosh (θ₁ - θ₂) = Real.cosh θ₁ ^ 2 + Real.sinh θ₂ ^ 2 := by
    rw [Real.cosh_add, Real.cosh_sub]
    linear_combination Real.cosh θ₁ ^ 2 * Real.cosh_sq_sub_sinh_sq θ₂ +
      Real.sinh θ₂ ^ 2 * Real.cosh_sq_sub_sinh_sq θ₁
  have hss : Real.sinh (θ₁ + θ₂) * Real.sinh (θ₁ - θ₂) =
      Real.cosh θ₁ ^ 2 - Real.sinh θ₂ ^ 2 - 1 := by
    rw [Real.sinh_add, Real.sinh_sub]
    linear_combination Real.sinh θ₁ ^ 2 * Real.cosh_sq_sub_sinh_sq θ₂ -
      Real.sinh θ₂ ^ 2 * Real.cosh_sq_sub_sinh_sq θ₁ - Real.cosh_sq_sub_sinh_sq θ₁
  linear_combination
    ((k₂ ^ 2 - k₁ ^ 2) ^ 2 / 4) * Real.cosh_sq_sub_sinh_sq (θ₁ + θ₂) +
    ((k₂ ^ 2 - k₁ ^ 2) ^ 2 / 4) * Real.cosh_sq_sub_sinh_sq (θ₁ - θ₂) +
    ((k₂ ^ 2 - k₁ ^ 2) * (k₁ ^ 2 + k₂ ^ 2) / 2) * hcc + ((k₂ ^ 2 - k₁ ^ 2) ^ 2 / 2) * hss

/-- The globally smooth KdV two-soliton `kdvTwoSolitonSmooth α β A₁ A₂` (``,
`main.tex:112`) is a classical KdV solution for $0 < A_1 < A_2$, $\alpha > 0$, $\beta > 0$. -/
theorem isKdVSolution_kdvTwoSolitonSmooth {α β A₁ A₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) :
    IsKdVSolution α β (kdvTwoSolitonSmooth α β A₁ A₂) := by
  have hA₂ : 0 < A₂ := hA₁.trans hA₁₂
  set c : ℝ := 4 * β / (3 * α)
  set k₁ : ℝ := Real.sqrt ((3 * α / (4 * β)) * A₁)
  set k₂ : ℝ := Real.sqrt ((3 * α / (4 * β)) * A₂)
  have hc_pos : 0 < c := by positivity
  have hk₁_pos : 0 < k₁ := Real.sqrt_pos.2 (by positivity)
  have hk₁₂ : k₁ < k₂ := Real.sqrt_lt_sqrt (by positivity)
    (mul_lt_mul_of_pos_left hA₁₂ (by positivity))
  have hA₁_eq : A₁ = c * k₁ ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; dsimp only [c]; field_simp [hα.ne', hβ.ne']
  have hA₂_eq : A₂ = c * k₂ ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; dsimp only [c]; field_simp [hα.ne', hβ.ne']
  set p : ℝ := k₁ + k₂; set q : ℝ := k₁ - k₂
  set cp : ℝ := (k₂ - k₁) / 2; set cm : ℝ := (k₂ + k₁) / 2
  set a₁ : ℝ := -k₁ * (1 + (α / 2) * A₁); set a₂ : ℝ := -k₂ * (1 + (α / 2) * A₂)
  set ap : ℝ := a₁ + a₂; set am : ℝ := a₁ - a₂
  let φ₁ : ℝ → ℝ → ℝ := fun x t ↦ solitonTheta α β A₁ x t + solitonTheta α β A₂ x t
  let φ₂ : ℝ → ℝ → ℝ := fun x t ↦ solitonTheta α β A₁ x t - solitonTheta α β A₂ x t
  let τ : ℝ → ℝ → ℝ := fun x t ↦ cp * Real.cosh (φ₁ x t) + cm * Real.cosh (φ₂ x t)
  let τ₁ : ℝ → ℝ → ℝ := fun x t ↦ cp * p * Real.sinh (φ₁ x t) + cm * q * Real.sinh (φ₂ x t)
  let τ₂ : ℝ → ℝ → ℝ := fun x t ↦ cp * p ^ 2 * Real.cosh (φ₁ x t) + cm * q ^ 2 * Real.cosh (φ₂ x t)
  let τ₃ : ℝ → ℝ → ℝ := fun x t ↦ cp * p ^ 3 * Real.sinh (φ₁ x t) + cm * q ^ 3 * Real.sinh (φ₂ x t)
  let τ₄ : ℝ → ℝ → ℝ := fun x t ↦ cp * p ^ 4 * Real.cosh (φ₁ x t) + cm * q ^ 4 * Real.cosh (φ₂ x t)
  let τt : ℝ → ℝ → ℝ := fun x t ↦ cp * ap * Real.sinh (φ₁ x t) + cm * am * Real.sinh (φ₂ x t)
  let τ₁t : ℝ → ℝ → ℝ := fun x t ↦
    cp * p * ap * Real.cosh (φ₁ x t) + cm * q * am * Real.cosh (φ₂ x t)
  let τ₂t : ℝ → ℝ → ℝ := fun x t ↦
    cp * p ^ 2 * ap * Real.sinh (φ₁ x t) + cm * q ^ 2 * am * Real.sinh (φ₂ x t)
  have hτ_ne : ∀ x t, τ x t ≠ 0 := fun x t ↦ (add_pos
    (mul_pos (by dsimp only [cp]; linarith) (Real.cosh_pos _))
    (mul_pos (by dsimp only [cm]; linarith) (Real.cosh_pos _))).ne'
  have hu_eq : kdvTwoSolitonSmooth α β A₁ A₂ =
      fun x t ↦ (4 * β / (3 * α)) * ((τ x t * τ₂ x t - τ₁ x t ^ 2) / τ x t ^ 2) := by
    ext x t; rw [kdvTwoSolitonSmooth_def]
    set θ₁ := solitonTheta α β A₁ x t; set θ₂ := solitonTheta α β A₂ x t
    have hτ_fac : τ x t = k₂ * Real.cosh θ₁ * Real.cosh θ₂ - k₁ * Real.sinh θ₁ * Real.sinh θ₂ := by
      dsimp only [τ, φ₁, φ₂, cp, cm]; rw [Real.cosh_add, Real.cosh_sub]; ring
    have hsA₁ : Real.sqrt A₁ = Real.sqrt c * k₁ := by
      rw [hA₁_eq, Real.sqrt_mul hc_pos.le, Real.sqrt_sq hk₁_pos.le]
    have hsA₂ : Real.sqrt A₂ = Real.sqrt c * k₂ := by
      rw [hA₂_eq, Real.sqrt_mul hc_pos.le, Real.sqrt_sq (hk₁_pos.trans hk₁₂).le]
    rw [twoSoliton_tau_log_deriv_num k₁ k₂ θ₁ θ₂, hτ_fac, hsA₁, hsA₂, hA₁_eq, hA₂_eq]
    rw [show (Real.sqrt c * k₁ * Real.sinh θ₁ * Real.sinh θ₂ -
        Real.sqrt c * k₂ * Real.cosh θ₁ * Real.cosh θ₂) ^ 2 =
        c * (k₂ * Real.cosh θ₁ * Real.cosh θ₂ - k₁ * Real.sinh θ₁ * Real.sinh θ₂) ^ 2 by
      linear_combination (k₂ * Real.cosh θ₁ * Real.cosh θ₂ -
        k₁ * Real.sinh θ₁ * Real.sinh θ₂) ^ 2 * Real.sq_sqrt hc_pos.le]
    dsimp only [c]; field_simp [hc_pos.ne', hτ_fac ▸ hτ_ne x t]
  have hφ₁x : ∀ x t, HasDerivAt (fun y ↦ φ₁ y t) p x := fun x t ↦
    (hasDerivAt_solitonTheta_space α β A₁ x t).add (hasDerivAt_solitonTheta_space α β A₂ x t)
  have hφ₂x : ∀ x t, HasDerivAt (fun y ↦ φ₂ y t) q x := fun x t ↦
    (hasDerivAt_solitonTheta_space α β A₁ x t).sub (hasDerivAt_solitonTheta_space α β A₂ x t)
  have hφ₁t : ∀ x t, HasDerivAt (fun s ↦ φ₁ x s) ap t := fun x t ↦
    (hasDerivAt_solitonTheta_time α β A₁ x t).add (hasDerivAt_solitonTheta_time α β A₂ x t)
  have hφ₂t : ∀ x t, HasDerivAt (fun s ↦ φ₂ x s) am t := fun x t ↦
    (hasDerivAt_solitonTheta_time α β A₁ x t).sub (hasDerivAt_solitonTheta_time α β A₂ x t)
  have hap : ap + p = -(2 / 3) * β * (k₁ ^ 3 + k₂ ^ 3) := by
    dsimp only [ap, p, a₁, a₂]; rw [hA₁_eq, hA₂_eq]; dsimp only [c]; field_simp [hα.ne']; ring
  have ham : am + q = -(2 / 3) * β * (k₁ ^ 3 - k₂ ^ 3) := by
    dsimp only [am, q, a₁, a₂]; rw [hA₁_eq, hA₂_eq]; dsimp only [c]; field_simp [hα.ne']; ring
  rw [hu_eq]
  refine isKdVSolution_hirota_tau (τ := τ) (τ₁ := τ₁) (τ₂ := τ₂) (τ₃ := τ₃) (τ₄ := τ₄)
    (τt := τt) (τ₁t := τ₁t) (τ₂t := τ₂t) hα.ne' hβ.ne' hτ_ne
    (fun x t ↦ hasDerivAt_twoCosh (a := cp) (b := cm) (hφ₁x x t) (hφ₂x x t))
    (fun x t ↦ (hasDerivAt_twoSinh (a := cp * p) (b := cm * q) (hφ₁x x t) (hφ₂x x t)).congr_deriv
      (by dsimp only [τ₂]; ring))
    (fun x t ↦ (hasDerivAt_twoCosh (a := cp * p ^ 2) (b := cm * q ^ 2)
      (hφ₁x x t) (hφ₂x x t)).congr_deriv (by dsimp only [τ₃]; ring))
    (fun x t ↦ (hasDerivAt_twoSinh (a := cp * p ^ 3) (b := cm * q ^ 3)
      (hφ₁x x t) (hφ₂x x t)).congr_deriv (by dsimp only [τ₄]; ring))
    (fun x t ↦ hasDerivAt_twoCosh (a := cp) (b := cm) (hφ₁t x t) (hφ₂t x t))
    (fun x t ↦ hasDerivAt_twoSinh (a := cp * p) (b := cm * q) (hφ₁t x t) (hφ₂t x t))
    (fun x t ↦ hasDerivAt_twoCosh (a := cp * p ^ 2) (b := cm * q ^ 2) (hφ₁t x t) (hφ₂t x t))
    (fun x t ↦ (hasDerivAt_twoSinh (a := cp * ap) (b := cm * am)
      (hφ₁x x t) (hφ₂x x t)).congr_deriv (by dsimp only [τ₁t]; ring))
    (fun x t ↦ (hasDerivAt_twoCosh (a := cp * p * ap) (b := cm * q * am)
      (hφ₁x x t) (hφ₂x x t)).congr_deriv (by dsimp only [τ₂t]; ring))
    (fun t ↦ by
      have h1 : Continuous (fun y ↦ φ₁ y t) :=
        continuous_iff_continuousAt.2 fun y ↦ (hφ₁x y t).continuousAt
      have h2 : Continuous (fun y ↦ φ₂ y t) :=
        continuous_iff_continuousAt.2 fun y ↦ (hφ₂x y t).continuousAt
      dsimp only [τt]; fun_prop)
    (fun t ↦ by
      have h1 : Continuous (fun y ↦ φ₁ y t) :=
        continuous_iff_continuousAt.2 fun y ↦ (hφ₁x y t).continuousAt
      have h2 : Continuous (fun y ↦ φ₂ y t) :=
        continuous_iff_continuousAt.2 fun y ↦ (hφ₂x y t).continuousAt
      dsimp only [τ₁t]; fun_prop)
    (fun t ↦ by
      have h1 : Continuous (fun y ↦ φ₁ y t) :=
        continuous_iff_continuousAt.2 fun y ↦ (hφ₁x y t).continuousAt
      have h2 : Continuous (fun y ↦ φ₂ y t) :=
        continuous_iff_continuousAt.2 fun y ↦ (hφ₂x y t).continuousAt
      dsimp only [τ₂t]; fun_prop)
    (fun x t ↦ ?_)
  rw [show τt x t + τ₁ x t = cp * (-(2 / 3) * β * (k₁ ^ 3 + k₂ ^ 3)) * Real.sinh (φ₁ x t) +
      cm * (-(2 / 3) * β * (k₁ ^ 3 - k₂ ^ 3)) * Real.sinh (φ₂ x t) by
        dsimp only [τt, τ₁]; rw [← hap, ← ham]; ring,
    show τ₁t x t + τ₂ x t = cp * p * (-(2 / 3) * β * (k₁ ^ 3 + k₂ ^ 3)) * Real.cosh (φ₁ x t) +
      cm * q * (-(2 / 3) * β * (k₁ ^ 3 - k₂ ^ 3)) * Real.cosh (φ₂ x t) by
        dsimp only [τ₁t, τ₂]; rw [← hap, ← ham]; ring]
  dsimp only [τ, τ₁, τ₂, τ₃, τ₄]
  exact twoSoliton_hirota_bilinear k₁ k₂ β (φ₁ x t) (φ₂ x t)

/-- Strict negativity of the un-squared denominator in `kdvTwoSolitonSmooth` for $0 < A_1 < A_2$. -/
theorem twoSolitonSmooth_den_neg {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) (θ₁ θ₂ : ℝ) :
    Real.sqrt A₁ * Real.sinh θ₁ * Real.sinh θ₂ -
      Real.sqrt A₂ * Real.cosh θ₁ * Real.cosh θ₂ < 0 := by
  have hs1 : |Real.sinh θ₁| < Real.cosh θ₁ := by
    rw [abs_lt]
    have h := Real.cosh_sq_sub_sinh_sq θ₁
    have hc := Real.cosh_pos θ₁
    constructor <;> nlinarith
  have hs2 : |Real.sinh θ₂| < Real.cosh θ₂ := by
    rw [abs_lt]
    have h := Real.cosh_sq_sub_sinh_sq θ₂
    have hc := Real.cosh_pos θ₂
    constructor <;> nlinarith
  have hprod : Real.sinh θ₁ * Real.sinh θ₂ ≤ Real.cosh θ₁ * Real.cosh θ₂ := by
    calc Real.sinh θ₁ * Real.sinh θ₂ ≤ |Real.sinh θ₁ * Real.sinh θ₂| := le_abs_self _
      _ = |Real.sinh θ₁| * |Real.sinh θ₂| := abs_mul _ _
      _ ≤ Real.cosh θ₁ * Real.cosh θ₂ :=
        mul_le_mul hs1.le hs2.le (abs_nonneg _) (Real.cosh_pos θ₁).le
  have hsqrt : Real.sqrt A₁ < Real.sqrt A₂ := Real.sqrt_lt_sqrt hA₁.le hA₁₂
  have hcprod : 0 < Real.cosh θ₁ * Real.cosh θ₂ := mul_pos (Real.cosh_pos θ₁) (Real.cosh_pos θ₂)
  nlinarith [Real.sqrt_nonneg A₁]

/-- Nonvanishing of the denominator in `kdvTwoSoliton` away from $\Theta_2(x, t) = 0$ when
$0 < A_1 < A_2$. -/
theorem kdvTwoSoliton_den_ne_zero {α β A₁ A₂ x t : ℝ}
    (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) (hθ₂ : solitonTheta α β A₂ x t ≠ 0) :
    Real.sqrt A₁ * Real.tanh (solitonTheta α β A₁ x t) -
      Real.sqrt A₂ * Real.coth (solitonTheta α β A₂ x t) ≠ 0 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.coth_def]
  have hch₁ : Real.cosh (solitonTheta α β A₁ x t) ≠ 0 := (Real.cosh_pos _).ne'
  have hs₂ : Real.sinh (solitonTheta α β A₂ x t) ≠ 0 := Real.sinh_ne_zero.2 hθ₂
  intro h0
  have h0' : Real.sqrt A₁ * Real.sinh (solitonTheta α β A₁ x t) *
        Real.sinh (solitonTheta α β A₂ x t) -
      Real.sqrt A₂ * Real.cosh (solitonTheta α β A₁ x t) *
        Real.cosh (solitonTheta α β A₂ x t) = 0 := by
    calc Real.sqrt A₁ * Real.sinh (solitonTheta α β A₁ x t) *
          Real.sinh (solitonTheta α β A₂ x t) -
        Real.sqrt A₂ * Real.cosh (solitonTheta α β A₁ x t) *
          Real.cosh (solitonTheta α β A₂ x t)
      _ = (Real.sqrt A₁ * (Real.sinh (solitonTheta α β A₁ x t) /
            Real.cosh (solitonTheta α β A₁ x t)) -
          Real.sqrt A₂ * (Real.cosh (solitonTheta α β A₂ x t) /
            Real.sinh (solitonTheta α β A₂ x t))) *
          (Real.cosh (solitonTheta α β A₁ x t) * Real.sinh (solitonTheta α β A₂ x t)) := by
        field_simp [hch₁, hs₂]
      _ = 0 := by rw [h0, zero_mul]
  exact (twoSolitonSmooth_den_neg hA₁ hA₁₂ _ _).ne h0'

private lemma differentiable_kdvTwoSolitonSmooth_uncurry {α β A₁ A₂ : ℝ}
    (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) :
    Differentiable ℝ (Function.uncurry (kdvTwoSolitonSmooth α β A₁ A₂)) := by
  have h1 := differentiable_solitonTheta_uncurry α β A₁
  have h2 := differentiable_solitonTheta_uncurry α β A₂
  have hfn : Function.uncurry (kdvTwoSolitonSmooth α β A₁ A₂) = fun p : ℝ × ℝ ↦
      ((A₂ - A₁) * (A₁ * Real.sinh (Function.uncurry (solitonTheta α β A₂) p) ^ 2 +
        A₂ * Real.cosh (Function.uncurry (solitonTheta α β A₁) p) ^ 2)) *
      ((Real.sqrt A₁ * Real.sinh (Function.uncurry (solitonTheta α β A₁) p) *
          Real.sinh (Function.uncurry (solitonTheta α β A₂) p) -
        Real.sqrt A₂ * Real.cosh (Function.uncurry (solitonTheta α β A₁) p) *
          Real.cosh (Function.uncurry (solitonTheta α β A₂) p)) ^ 2)⁻¹ := by
    ext ⟨x, t⟩; simp [Function.uncurry, kdvTwoSolitonSmooth_def, div_eq_mul_inv]
  rw [hfn]
  have hnum : Differentiable ℝ (fun p : ℝ × ℝ ↦
      (A₂ - A₁) * (A₁ * Real.sinh (Function.uncurry (solitonTheta α β A₂) p) ^ 2 +
        A₂ * Real.cosh (Function.uncurry (solitonTheta α β A₁) p) ^ 2)) := by fun_prop
  have hden : Differentiable ℝ (fun p : ℝ × ℝ ↦
      (Real.sqrt A₁ * Real.sinh (Function.uncurry (solitonTheta α β A₁) p) *
          Real.sinh (Function.uncurry (solitonTheta α β A₂) p) -
        Real.sqrt A₂ * Real.cosh (Function.uncurry (solitonTheta α β A₁) p) *
          Real.cosh (Function.uncurry (solitonTheta α β A₂) p)) ^ 2) := by fun_prop
  exact hnum.mul (hden.inv fun p ↦ pow_ne_zero 2 (twoSolitonSmooth_den_neg hA₁ hA₁₂ _ _).ne)

/-- Moving-frame KdV solution property (``) for
`toMovingFrame (kdvTwoSolitonSmooth α β A₁ A₂)`. -/
theorem isKdVMovingSolution_kdvTwoSolitonSmooth {α β A₁ A₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) :
    IsKdVMovingSolution α β (toMovingFrame (kdvTwoSolitonSmooth α β A₁ A₂)) :=
  (isKdVMovingSolution_toMovingFrame_iff (differentiable_kdvTwoSolitonSmooth_uncurry hA₁ hA₁₂)).2
    (isKdVSolution_kdvTwoSolitonSmooth hα hβ hA₁ hA₁₂)

/-- Wave inversion symmetry (``, `main.tex:121-122`): `-kdvTwoSolitonSmooth α β A₁ A₂`
solves the fixed-frame KdV equation with parameter $-\alpha$. -/
theorem isKdVSolution_invertWave_twoSolSmooth {α β A₁ A₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) :
    IsKdVSolution (-α) β (invertWave (kdvTwoSolitonSmooth α β A₁ A₂)) :=
  isKdVSolution_invertWave (isKdVSolution_kdvTwoSolitonSmooth hα hβ hA₁ hA₁₂)

/-- Moving-frame wave inversion symmetry (``, `main.tex:121-122, 147`):
`-toMovingFrame (kdvTwoSolitonSmooth α β A₁ A₂)` solves the moving-frame KdV equation with
parameter $-\alpha$. -/
theorem isKdVMovingSolution_invertWave_twoSolSmooth {α β A₁ A₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) :
    IsKdVMovingSolution (-α) β (invertWave (toMovingFrame (kdvTwoSolitonSmooth α β A₁ A₂))) :=
  isKdVMovingSolution_invertWave (isKdVMovingSolution_kdvTwoSolitonSmooth hα hβ hA₁ hA₁₂)

/-- Constant-velocity moving-frame KdV solution property (`main.tex:52, 90`) for
`toMovingFrameVel c (kdvTwoSolitonSmooth α β A₁ A₂)`. -/
theorem isKdVVelMovingSolution_kdvTwoSolitonSmooth {c α β A₁ A₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) :
    IsKdVVelMovingSolution c α β (toMovingFrameVel c (kdvTwoSolitonSmooth α β A₁ A₂)) :=
  (isKdVVelMovingSolution_toMovingFrameVel_iff
    (differentiable_kdvTwoSolitonSmooth_uncurry hA₁ hA₁₂)).2
    (isKdVSolution_kdvTwoSolitonSmooth hα hβ hA₁ hA₁₂)

/-- Constant-velocity moving-frame wave inversion symmetry (`main.tex:52, 90, 121-122, 147`):
`-toMovingFrameVel c (kdvTwoSolitonSmooth α β A₁ A₂)` solves the moving-frame KdV equation
with parameter $-\alpha$. -/
theorem isKdVVelMovingSolution_invertWave_twoSolSmooth {c α β A₁ A₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) :
    IsKdVVelMovingSolution c (-α) β
      (invertWave (toMovingFrameVel c (kdvTwoSolitonSmooth α β A₁ A₂))) :=
  isKdVVelMovingSolution_invertWave (isKdVVelMovingSolution_kdvTwoSolitonSmooth hα hβ hA₁ hA₁₂)

/-- Joint continuity of $(x, t) \mapsto \Theta_i(x, t)$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_solitonTheta_uncurry (α β A_i : ℝ) :
    Continuous (Function.uncurry (solitonTheta α β A_i)) :=
  (differentiable_solitonTheta_uncurry α β A_i).continuous

/-- Every regular point $(x, t)$ with $\Theta_2(x, t) \neq 0$ has an open neighborhood on which
`kdvTwoSoliton` agrees with the globally smooth `kdvTwoSolitonSmooth`. -/
theorem kdvTwoSoliton_eq_smooth_on_nhds {α β : ℝ} (A₁ : ℝ) {A₂ x t : ℝ}
    (hθ₂ : solitonTheta α β A₂ x t ≠ 0) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (x, t) ∈ U ∧
      ∀ p ∈ U, kdvTwoSoliton α β A₁ A₂ p.1 p.2 = kdvTwoSolitonSmooth α β A₁ A₂ p.1 p.2 :=
  ⟨{p : ℝ × ℝ | solitonTheta α β A₂ p.1 p.2 ≠ 0},
    isOpen_compl_singleton.preimage (continuous_solitonTheta_uncurry α β A₂),
    hθ₂, fun _ hp ↦ (kdvTwoSolitonSmooth_eq_kdvTwoSoliton hp).symm⟩

/-- Pointwise agreement of two functions on an open neighborhood of $(x, t)$ implies equality of
their fixed-frame KdV residuals at $(x, t)$. -/
theorem kdvResidual_eq_of_eqOn_nhds (α β : ℝ) {u v : ℝ → ℝ → ℝ} {x t : ℝ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hxt : (x, t) ∈ U)
    (hEq : ∀ p ∈ U, u p.1 p.2 = v p.1 p.2) :
    kdvResidual α β u x t = kdvResidual α β v x t := by
  have hval : u x t = v x t := hEq (x, t) hxt
  have hU_t : {s : ℝ | (x, s) ∈ U} ∈ nhds t :=
    (hU.preimage (continuous_const.prodMk continuous_id)).mem_nhds hxt
  have hU_x : {y : ℝ | (y, t) ∈ U} ∈ nhds x :=
    (hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds hxt
  have hev_t : (fun s ↦ u x s) =ᶠ[nhds t] (fun s ↦ v x s) :=
    Filter.eventually_of_mem hU_t fun s hs ↦ hEq (x, s) hs
  have hev_x : (fun y ↦ u y t) =ᶠ[nhds x] (fun y ↦ v y t) :=
    Filter.eventually_of_mem hU_x fun y hy ↦ hEq (y, t) hy
  rw [kdvResidual_def, kdvResidual_def, hval, timeDeriv_def, timeDeriv_def, hev_t.deriv_eq,
    spaceDeriv_def, spaceDeriv_def, hev_x.deriv_eq,
    spaceIteratedDeriv_def, spaceIteratedDeriv_def, hev_x.iteratedDeriv_eq 3]

private lemma kdvMovingResidual_eq_of_eqOn_nhds (α β : ℝ) {u v : ℝ → ℝ → ℝ} {x t : ℝ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hxt : (x, t) ∈ U)
    (hEq : ∀ p ∈ U, u p.1 p.2 = v p.1 p.2) :
    kdvMovingResidual α β u x t = kdvMovingResidual α β v x t := by
  have hval : u x t = v x t := hEq (x, t) hxt
  have hU_t : {s : ℝ | (x, s) ∈ U} ∈ nhds t :=
    (hU.preimage (continuous_const.prodMk continuous_id)).mem_nhds hxt
  have hU_x : {y : ℝ | (y, t) ∈ U} ∈ nhds x :=
    (hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds hxt
  have hev_t : (fun s ↦ u x s) =ᶠ[nhds t] (fun s ↦ v x s) :=
    Filter.eventually_of_mem hU_t fun s hs ↦ hEq (x, s) hs
  have hev_x : (fun y ↦ u y t) =ᶠ[nhds x] (fun y ↦ v y t) :=
    Filter.eventually_of_mem hU_x fun y hy ↦ hEq (y, t) hy
  rw [kdvMovingResidual_def, kdvMovingResidual_def, hval, timeDeriv_def, timeDeriv_def,
    hev_t.deriv_eq, spaceDeriv_def, spaceDeriv_def, hev_x.deriv_eq,
    spaceIteratedDeriv_def, spaceIteratedDeriv_def, hev_x.iteratedDeriv_eq 3]

/-- Unconditionally for $\alpha > 0$, $\beta > 0$, $0 < A_1 < A_2$, at every regular point
$(x, t)$ with $\Theta_2(x, t) \neq 0$, `kdvTwoSoliton α β A₁ A₂` agrees with
`kdvTwoSolitonSmooth α β A₁ A₂` on an open neighborhood and satisfies the fixed-frame KdV
equation (``, ``, `main.tex:112`). -/
theorem kdvResidual_kdvTwoSoliton_eq_zero {α β A₁ A₂ x t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂)
    (hθ₂ : solitonTheta α β A₂ x t ≠ 0) :
    kdvResidual α β (kdvTwoSoliton α β A₁ A₂) x t = 0 := by
  rcases kdvTwoSoliton_eq_smooth_on_nhds A₁ hθ₂ with ⟨U, hU, hxt, hEq⟩
  rw [kdvResidual_eq_of_eqOn_nhds α β hU hxt hEq]
  exact (isKdVSolution_iff.1 (isKdVSolution_kdvTwoSolitonSmooth hα hβ hA₁ hA₁₂)).2.2 x t

/-- Unconditionally for $\alpha > 0$, $\beta > 0$, $0 < A_1 < A_2$, at every regular point
$(x, t)$ with $\Theta_2(x, t) \neq 0$, the inverted two-soliton wave
`-kdvTwoSoliton α β A₁ A₂` satisfies the fixed-frame KdV equation with parameter $-\alpha$
(``, ``, `main.tex:116-122`). -/
theorem kdvResidual_invertWave_kdvTwoSoliton_eq_zero {α β A₁ A₂ x t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂)
    (hθ₂ : solitonTheta α β A₂ x t ≠ 0) :
    kdvResidual (-α) β (invertWave (kdvTwoSoliton α β A₁ A₂)) x t = 0 := by
  rw [kdvResidual_invertWave, kdvResidual_kdvTwoSoliton_eq_zero hα hβ hA₁ hA₁₂ hθ₂, neg_zero]

/-- Non-emptiness / non-vacuity of the regular locus $\{\Theta_2(x, t) \neq 0\}$: for
$\alpha > 0$, $\beta > 0$, $A_2 > 0$, and $x \neq 0$, we have $\Theta_2(x, 0) \neq 0$. -/
theorem kdvTwoSoliton_regular_of_ne_zero {α β A₂ x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₂ : 0 < A₂) (hx : x ≠ 0) :
    solitonTheta α β A₂ x 0 ≠ 0 := by
  rw [solitonTheta_def, zero_mul, sub_zero]
  exact mul_ne_zero (Real.sqrt_pos.2 (by positivity)).ne' hx

/-- Unconditionally for $\alpha > 0$, $\beta > 0$, $0 < A_1 < A_2$, at every moving-frame
regular point $(\hat{x}, \hat{t})$ with $\Theta_2(\hat{x} + \hat{t}, \hat{t}) \neq 0$,
`toMovingFrame (kdvTwoSoliton α β A₁ A₂)` satisfies the moving-frame KdV equation (``,
`main.tex:90, 112`). -/
theorem kdvMovingResidual_toMovingFrame_kdvTwoSoliton_eq_zero {α β A₁ A₂ xHat tHat : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂)
    (hθ₂ : solitonTheta α β A₂ (xHat + tHat) tHat ≠ 0) :
    kdvMovingResidual α β (toMovingFrame (kdvTwoSoliton α β A₁ A₂)) xHat tHat = 0 := by
  rcases kdvTwoSoliton_eq_smooth_on_nhds A₁ hθ₂ with ⟨U, hU, hxt, hEq⟩
  let V : Set (ℝ × ℝ) := (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.2)) ⁻¹' U
  have hV : IsOpen V := hU.preimage ((continuous_fst.add continuous_snd).prodMk continuous_snd)
  have hVxt : (xHat, tHat) ∈ V := hxt
  have hVEq : ∀ p ∈ V, toMovingFrame (kdvTwoSoliton α β A₁ A₂) p.1 p.2 =
      toMovingFrame (kdvTwoSolitonSmooth α β A₁ A₂) p.1 p.2 := fun p hp ↦ by
    simpa only [toMovingFrame_apply] using hEq (p.1 + p.2, p.2) hp
  rw [kdvMovingResidual_eq_of_eqOn_nhds α β hV hVxt hVEq]
  exact (isKdVMovingSolution_iff.1 (isKdVMovingSolution_kdvTwoSolitonSmooth hα hβ hA₁ hA₁₂)).2.2
    xHat tHat

/-- Unconditionally for $\alpha > 0$, $\beta > 0$, $0 < A_1 < A_2$, at every moving-frame
regular point $(\hat{x}, \hat{t})$ with $\Theta_2(\hat{x} + \hat{t}, \hat{t}) \neq 0$, the
inverted moving-frame two-soliton wave `-toMovingFrame (kdvTwoSoliton α β A₁ A₂)` satisfies the
moving-frame KdV equation with parameter $-\alpha$ (``, `main.tex:90, 121-122, 147`). -/
theorem kdvMovingResidual_invertWave_toMovingFrame_kdvTwoSoliton_eq_zero
    {α β A₁ A₂ xHat tHat : ℝ} (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂)
    (hθ₂ : solitonTheta α β A₂ (xHat + tHat) tHat ≠ 0) :
    kdvMovingResidual (-α) β (invertWave (toMovingFrame (kdvTwoSoliton α β A₁ A₂))) xHat tHat =
      0 := by
  rw [kdvMovingResidual_invertWave,
    kdvMovingResidual_toMovingFrame_kdvTwoSoliton_eq_zero hα hβ hA₁ hA₁₂ hθ₂, neg_zero]

private lemma kdvTwoSolitonSmooth_nonconstant_aux {c k₁ k₂ y θ₂ : ℝ}
    (hc_pos : 0 < c) (hk₁_pos : 0 < k₁) (hk₁₂ : k₁ < k₂)
    (hy_eq : y = 2 * ((k₁ + k₂) / (k₂ - k₁))) (hθ₂_eq : θ₂ = k₂ * (y / k₁)) :
    ((c * k₂ ^ 2 - c * k₁ ^ 2) * (c * k₁ ^ 2 * Real.sinh θ₂ ^ 2 +
        c * k₂ ^ 2 * Real.cosh y ^ 2)) /
      (Real.sqrt c * k₁ * Real.sinh y * Real.sinh θ₂ -
        Real.sqrt c * k₂ * Real.cosh y * Real.cosh θ₂) ^ 2 ≠
      c * k₂ ^ 2 - c * k₁ ^ 2 := by
  have hk₂_pos : 0 < k₂ := hk₁_pos.trans hk₁₂
  have hsub : 0 < k₂ - k₁ := sub_pos.2 hk₁₂
  have hy_pos : 0 < y := by rw [hy_eq]; positivity
  have hy_lt_θ₂ : y < θ₂ := by
    rw [hθ₂_eq, mul_div_left_comm, lt_mul_iff_one_lt_right hy_pos]
    exact (one_lt_div hk₁_pos).2 hk₁₂
  have hθ₂_pos : 0 < θ₂ := hy_pos.trans hy_lt_θ₂
  have hcosh_y : (k₁ + k₂) / (k₂ - k₁) < Real.cosh y := by
    have hexp : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
    have hexp_neg : 0 < Real.exp (-y) := Real.exp_pos (-y)
    rw [Real.cosh_eq]
    linarith [show (k₁ + k₂) / (k₂ - k₁) = y / 2 by rw [hy_eq]; ring]
  have hgrowth : k₁ + k₂ < (k₂ - k₁) * Real.cosh y := (div_lt_iff₀' hsub).1 hcosh_y
  have hcosh_le : Real.cosh y ≤ Real.cosh θ₂ := by
    rw [Real.cosh_le_cosh, abs_of_pos hy_pos, abs_of_pos hθ₂_pos]
    exact hy_lt_θ₂.le
  have hsinh_y : |Real.sinh y| < Real.cosh y := by
    rw [abs_lt]
    have h := Real.cosh_sq_sub_sinh_sq y
    have hc := Real.cosh_pos y
    constructor <;> nlinarith
  have hsinh_θ₂ : |Real.sinh θ₂| < Real.cosh θ₂ := by
    rw [abs_lt]
    have h := Real.cosh_sq_sub_sinh_sq θ₂
    have hc := Real.cosh_pos θ₂
    constructor <;> nlinarith
  have hprod : Real.sinh y * Real.sinh θ₂ ≤ Real.cosh y * Real.cosh θ₂ := by
    calc Real.sinh y * Real.sinh θ₂ ≤ |Real.sinh y * Real.sinh θ₂| := le_abs_self _
      _ = |Real.sinh y| * |Real.sinh θ₂| := abs_mul _ _
      _ ≤ Real.cosh y * Real.cosh θ₂ :=
        mul_le_mul hsinh_y.le hsinh_θ₂.le (abs_nonneg _) (Real.cosh_pos y).le
  have hden_ge : (k₂ - k₁) * Real.cosh y * Real.cosh θ₂ ≤
      k₂ * Real.cosh y * Real.cosh θ₂ - k₁ * Real.sinh y * Real.sinh θ₂ := by
    have h1 : k₁ * (Real.sinh y * Real.sinh θ₂) ≤ k₁ * (Real.cosh y * Real.cosh θ₂) :=
      mul_le_mul_of_nonneg_left hprod hk₁_pos.le
    linarith
  have hnum_le : k₁ ^ 2 * Real.sinh θ₂ ^ 2 + k₂ ^ 2 * Real.cosh y ^ 2 ≤
      (k₁ ^ 2 + k₂ ^ 2) * Real.cosh θ₂ ^ 2 := by
    have hsh2 : Real.sinh θ₂ ^ 2 ≤ Real.cosh θ₂ ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq θ₂]
    have hch12 : Real.cosh y ^ 2 ≤ Real.cosh θ₂ ^ 2 :=
      sq_le_sq' (by linarith [Real.cosh_pos y, Real.cosh_pos θ₂]) hcosh_le
    have h1 : k₁ ^ 2 * Real.sinh θ₂ ^ 2 ≤ k₁ ^ 2 * Real.cosh θ₂ ^ 2 :=
      mul_le_mul_of_nonneg_left hsh2 (sq_nonneg k₁)
    have h2 : k₂ ^ 2 * Real.cosh y ^ 2 ≤ k₂ ^ 2 * Real.cosh θ₂ ^ 2 :=
      mul_le_mul_of_nonneg_left hch12 (sq_nonneg k₂)
    linarith
  have hstrict : k₁ ^ 2 * Real.sinh θ₂ ^ 2 + k₂ ^ 2 * Real.cosh y ^ 2 <
      (k₂ * Real.cosh y * Real.cosh θ₂ - k₁ * Real.sinh y * Real.sinh θ₂) ^ 2 := by
    have hsq_growth : k₁ ^ 2 + k₂ ^ 2 < ((k₂ - k₁) * Real.cosh y) ^ 2 := by
      have hsq : (k₁ + k₂) ^ 2 < ((k₂ - k₁) * Real.cosh y) ^ 2 :=
        sq_lt_sq' (by nlinarith [Real.cosh_pos y]) hgrowth
      have h2k : 0 < 2 * k₁ * k₂ := by positivity
      linarith [show (k₁ + k₂) ^ 2 = k₁ ^ 2 + k₂ ^ 2 + 2 * k₁ * k₂ by ring]
    have hc2_pos : 0 < Real.cosh θ₂ ^ 2 := sq_pos_of_ne_zero (Real.cosh_pos θ₂).ne'
    have hden_pos : 0 < (k₂ - k₁) * Real.cosh y * Real.cosh θ₂ := by positivity
    have hsq_den : ((k₂ - k₁) * Real.cosh y * Real.cosh θ₂) ^ 2 ≤
        (k₂ * Real.cosh y * Real.cosh θ₂ - k₁ * Real.sinh y * Real.sinh θ₂) ^ 2 :=
      sq_le_sq' (by linarith) hden_ge
    calc k₁ ^ 2 * Real.sinh θ₂ ^ 2 + k₂ ^ 2 * Real.cosh y ^ 2
        ≤ (k₁ ^ 2 + k₂ ^ 2) * Real.cosh θ₂ ^ 2 := hnum_le
      _ < ((k₂ - k₁) * Real.cosh y) ^ 2 * Real.cosh θ₂ ^ 2 :=
        mul_lt_mul_of_pos_right hsq_growth hc2_pos
      _ = ((k₂ - k₁) * Real.cosh y * Real.cosh θ₂) ^ 2 := by ring
      _ ≤ (k₂ * Real.cosh y * Real.cosh θ₂ - k₁ * Real.sinh y * Real.sinh θ₂) ^ 2 := hsq_den
  have hden0 : Real.sqrt c * k₁ * Real.sinh y * Real.sinh θ₂ -
      Real.sqrt c * k₂ * Real.cosh y * Real.cosh θ₂ ≠ 0 := by
    have hden_pos : 0 < (k₂ - k₁) * Real.cosh y * Real.cosh θ₂ := by positivity
    have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.2 hc_pos
    nlinarith
  intro heq
  rw [div_eq_iff (pow_ne_zero 2 hden0)] at heq
  have hden_eq : (Real.sqrt c * k₁ * Real.sinh y * Real.sinh θ₂ -
      Real.sqrt c * k₂ * Real.cosh y * Real.cosh θ₂) ^ 2 =
      c * (k₂ * Real.cosh y * Real.cosh θ₂ - k₁ * Real.sinh y * Real.sinh θ₂) ^ 2 := by
    linear_combination (k₂ * Real.cosh y * Real.cosh θ₂ -
      k₁ * Real.sinh y * Real.sinh θ₂) ^ 2 * Real.sq_sqrt hc_pos.le
  rw [hden_eq] at heq
  have hdiff_ne : (c * k₂ ^ 2 - c * k₁ ^ 2) * c ≠ 0 := by
    have hpos : 0 < (c * k₂ ^ 2 - c * k₁ ^ 2) * c := by
      rw [show (c * k₂ ^ 2 - c * k₁ ^ 2) * c = c ^ 2 * (k₂ - k₁) * (k₂ + k₁) by ring]
      positivity
    exact hpos.ne'
  have heq' : k₁ ^ 2 * Real.sinh θ₂ ^ 2 + k₂ ^ 2 * Real.cosh y ^ 2 =
      (k₂ * Real.cosh y * Real.cosh θ₂ - k₁ * Real.sinh y * Real.sinh θ₂) ^ 2 := by
    apply mul_left_cancel₀ hdiff_ne
    linear_combination heq
  linarith

/-- Non-constancy of `kdvTwoSolitonSmooth`: there exists $x \in \mathbb{R}$ where its value at
$(x, 0)$ differs from its value $A_2 - A_1$ at $(0, 0)$. -/
theorem kdvTwoSolitonSmooth_nonconstant {α β A₁ A₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) :
    ∃ x : ℝ, kdvTwoSolitonSmooth α β A₁ A₂ x 0 ≠ kdvTwoSolitonSmooth α β A₁ A₂ 0 0 := by
  have hA₂ : 0 < A₂ := hA₁.trans hA₁₂
  have h00 : kdvTwoSolitonSmooth α β A₁ A₂ 0 0 = A₂ - A₁ := by
    rw [kdvTwoSolitonSmooth_def]
    simp only [solitonTheta_def, mul_zero, sub_self, Real.sinh_zero, Real.cosh_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_one, zero_mul, zero_sub, neg_sq]
    rw [Real.sq_sqrt hA₂.le]; field_simp [hA₂.ne']; ring
  set c : ℝ := 4 * β / (3 * α)
  set k₁ : ℝ := Real.sqrt ((3 * α / (4 * β)) * A₁)
  set k₂ : ℝ := Real.sqrt ((3 * α / (4 * β)) * A₂)
  have hc_pos : 0 < c := by positivity
  have hk₁_pos : 0 < k₁ := Real.sqrt_pos.2 (by positivity)
  have hk₁₂ : k₁ < k₂ := Real.sqrt_lt_sqrt (by positivity)
    (mul_lt_mul_of_pos_left hA₁₂ (by positivity))
  have hA₁_eq : A₁ = c * k₁ ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; dsimp only [c]; field_simp [hα.ne', hβ.ne']
  have hA₂_eq : A₂ = c * k₂ ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; dsimp only [c]; field_simp [hα.ne', hβ.ne']
  have hsA₁ : Real.sqrt A₁ = Real.sqrt c * k₁ := by
    rw [hA₁_eq, Real.sqrt_mul hc_pos.le, Real.sqrt_sq hk₁_pos.le]
  have hsA₂ : Real.sqrt A₂ = Real.sqrt c * k₂ := by
    rw [hA₂_eq, Real.sqrt_mul hc_pos.le, Real.sqrt_sq (hk₁_pos.trans hk₁₂).le]
  set y : ℝ := 2 * ((k₁ + k₂) / (k₂ - k₁))
  refine ⟨y / k₁, ?_⟩
  rw [h00, kdvTwoSolitonSmooth_def]
  have hθ₁ : solitonTheta α β A₁ (y / k₁) 0 = y := by
    rw [solitonTheta_def]
    calc Real.sqrt (3 * α / (4 * β) * A₁) * (y / k₁ - 0 * (1 + α / 2 * A₁))
        = k₁ * (y / k₁) := by ring
      _ = y := mul_div_cancel₀ y hk₁_pos.ne'
  set θ₂ : ℝ := solitonTheta α β A₂ (y / k₁) 0
  have hθ₂_eq : θ₂ = k₂ * (y / k₁) := by
    dsimp only [θ₂, k₂]; rw [solitonTheta_def]; ring
  rw [hθ₁]
  change ((A₂ - A₁) * (A₁ * Real.sinh θ₂ ^ 2 + A₂ * Real.cosh y ^ 2)) /
    (Real.sqrt A₁ * Real.sinh y * Real.sinh θ₂ -
      Real.sqrt A₂ * Real.cosh y * Real.cosh θ₂) ^ 2 ≠ A₂ - A₁
  rw [hsA₁, hsA₂, hA₁_eq, hA₂_eq]
  exact kdvTwoSolitonSmooth_nonconstant_aux hc_pos hk₁_pos hk₁₂ rfl hθ₂_eq

/-! #### Unified complex two-soliton inversion (``, `main.tex:116-119`) -/

/-- Principal complex square root of a nonnegative real number agrees with `Real.sqrt`. -/
theorem cpow_ofReal_half {A : ℝ} (hA : 0 ≤ A) :
    ((A : ℂ) ^ ((1 : ℂ) / 2)) = (Real.sqrt A : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hA]; norm_num

/-- Principal complex square root $(-A)^{1/2} = i\sqrt{A}$ for $A > 0$ (`main.tex:118`). -/
theorem cpow_neg_ofReal_half {A : ℝ} (hA : 0 < A) :
    ((-A : ℝ) : ℂ) ^ ((1 : ℂ) / 2) = Complex.I * (Real.sqrt A : ℂ) := by
  have hne : ((-A : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (neg_lt_zero.2 hA).ne
  rw [Complex.cpow_def_of_ne_zero hne, Complex.log,
    show ‖((-A : ℝ) : ℂ)‖ = A by rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hA],
    Complex.arg_ofReal_of_neg (neg_lt_zero.2 hA), add_mul, Complex.exp_add,
    show Complex.exp ((Real.log A : ℂ) * ((1 : ℂ) / 2)) = (Real.sqrt A : ℂ) by
      rw [show (Real.log A : ℂ) * ((1 : ℂ) / 2) = ((Real.log A * (1 / 2) : ℝ) : ℂ) by
        push_cast; rfl, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hA, Real.sqrt_eq_rpow],
    show Complex.exp ((Real.pi : ℂ) * Complex.I * ((1 : ℂ) / 2)) = Complex.I by
      rw [show (Real.pi : ℂ) * Complex.I * ((1 : ℂ) / 2) = (Real.pi / 2 : ℂ) * Complex.I by ring,
        Complex.exp_pi_div_two_mul_I], mul_comm]

/-- Complex hyperbolic tangent of a real argument agrees with the real hyperbolic tangent. -/
theorem complex_tanh_ofReal (x : ℝ) : Complex.tanh (x : ℂ) = (Real.tanh x : ℂ) := by
  rw [Complex.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  simp [Complex.ofReal_sinh, Complex.ofReal_cosh]

/-- Squaring $i a - i b$ negates $(a - b)^2$ in $\mathbb{C}$. -/
theorem sq_I_mul_sub (a b : ℂ) : (Complex.I * a - Complex.I * b) ^ 2 = -((a - b) ^ 2) := by
  rw [← mul_sub, mul_pow, Complex.I_sq]; ring

/-- Squaring $-(i a) x + i b y$ negates $(-a x + b y)^2$ in $\mathbb{C}$. -/
theorem sq_neg_I_mul_add (a x b y : ℂ) :
    (-(Complex.I * a) * x + Complex.I * b * y) ^ 2 = -((-a * x + b * y) ^ 2) := by
  rw [show -(Complex.I * a) * x + Complex.I * b * y = Complex.I * (-a * x + b * y) by ring,
    mul_pow, Complex.I_sq]; ring

/-- Dividing $-a$ by $i b$ equals $i (a / b)$ in $\mathbb{C}$. -/
theorem div_I_mul (a b : ℂ) : (-a) / (Complex.I * b) = Complex.I * (a / b) := by
  by_cases hb : b = 0
  · simp [hb]
  · field_simp [hb, Complex.I_ne_zero]; rw [Complex.I_sq]; ring

/-- Unified complex two-soliton formula (``, ``). -/
noncomputable def kdvTwoSolitonComplex (α β A₁ A₂ x t : ℝ) : ℂ :=
  (((A₂ - A₁ : ℝ) : ℂ) *
      ((A₁ : ℂ) * Complex.sech (solitonTheta α β A₁ x t : ℂ) ^ 2 +
        (A₂ : ℂ) * Complex.csch (solitonTheta α β A₂ x t : ℂ) ^ 2)) /
    ((A₁ : ℂ) ^ ((1 : ℂ) / 2) * Complex.tanh (solitonTheta α β A₁ x t : ℂ) -
      (A₂ : ℂ) ^ ((1 : ℂ) / 2) * Complex.coth (solitonTheta α β A₂ x t : ℂ)) ^ 2

theorem kdvTwoSolitonComplex_def (α β A₁ A₂ x t : ℝ) :
    kdvTwoSolitonComplex α β A₁ A₂ x t =
      (((A₂ - A₁ : ℝ) : ℂ) *
          ((A₁ : ℂ) * Complex.sech (solitonTheta α β A₁ x t : ℂ) ^ 2 +
            (A₂ : ℂ) * Complex.csch (solitonTheta α β A₂ x t : ℂ) ^ 2)) /
        ((A₁ : ℂ) ^ ((1 : ℂ) / 2) * Complex.tanh (solitonTheta α β A₁ x t : ℂ) -
          (A₂ : ℂ) ^ ((1 : ℂ) / 2) * Complex.coth (solitonTheta α β A₂ x t : ℂ)) ^ 2 := by rfl

/-- For $A_1, A_2 \ge 0$, `kdvTwoSolitonComplex` coincides with `kdvTwoSoliton`. -/
theorem kdvTwoSolitonComplex_of_nonneg {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (α β x t : ℝ) :
    kdvTwoSolitonComplex α β A₁ A₂ x t = (kdvTwoSoliton α β A₁ A₂ x t : ℂ) := by
  rw [kdvTwoSolitonComplex_def, kdvTwoSoliton_def, cpow_ofReal_half hA₁, cpow_ofReal_half hA₂,
    ← Complex.ofReal_sech, ← Complex.ofReal_csch, complex_tanh_ofReal, Complex.coth_ofReal]
  push_cast; rfl

/-- Under $(A_1, A_2, \alpha) \mapsto (-A_1, -A_2, -\alpha)$, `kdvTwoSolitonComplex` negates. -/
theorem kdvTwoSolitonComplex_neg {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (α β x t : ℝ) :
    kdvTwoSolitonComplex (-α) β (-A₁) (-A₂) x t = -(kdvTwoSoliton α β A₁ A₂ x t : ℂ) := by
  rw [kdvTwoSolitonComplex_def, kdvTwoSoliton_def, solitonTheta_neg, solitonTheta_neg,
    cpow_neg_ofReal_half hA₁, cpow_neg_ofReal_half hA₂, ← Complex.ofReal_sech,
    ← Complex.ofReal_csch, complex_tanh_ofReal, Complex.coth_ofReal,
    mul_assoc Complex.I, mul_assoc Complex.I, sq_I_mul_sub, div_neg]
  push_cast; congr 2; ring

end Papers.arxiv_2107_14237
