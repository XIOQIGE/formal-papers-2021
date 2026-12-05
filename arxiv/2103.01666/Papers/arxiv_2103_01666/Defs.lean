module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei D. Polyanin, Vsevolod G. Sorokin,
   "Exact Solutions and Reductions of Nonlinear Diffusion PDEs of Pantograph Type",
   arXiv:2103.01666 (v1), https://arxiv.org/abs/2103.01666. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Partial Derivative Operators and Calculus Reduction Lemmas for Pantograph PDEs

Defines first- and second-order partial derivative operators (`partialX`, `partialXX`,
`partialT`) for scalar functions `u : ℝ → ℝ → ℝ` and proves reusable chain-rule lemmas for
self-similar, separable, exponential, power-law, logarithmic, implicit, trigonometric, and
hyperbolic solution ansätze used throughout `arXiv:2103.01666v1`.

## Main declarations

- `Papers.«arxiv-2103.01666».partialX`: first spatial partial derivative `∂_x u(x, t)`.
- `Papers.«arxiv-2103.01666».partialXX`: second spatial partial derivative `∂_{xx} u(x, t)`.
- `Papers.«arxiv-2103.01666».partialT`: first time partial derivative `∂_t u(x, t)`.
- Calculus reduction lemmas for self-similar, separable, exponential, power-law, logarithmic,
  implicit, trigonometric, and hyperbolic ansätze.

## Source correspondence

- `arXiv:2103.01666v1`, Section 1.3 (`ss:1.3`) and foundational calculus reductions used in
  Sections 2–5 (`s:2`, `s:3`, `s:4`, `s:5`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_01666

open Filter Topology

/-- First spatial partial derivative `∂_x u(x, t)`. -/
@[expose] noncomputable def partialX (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun x' ↦ u x' t) x

/-- Second spatial partial derivative `∂_{xx} u(x, t)`. -/
@[expose] noncomputable def partialXX (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun x' ↦ partialX u x' t) x

/-- First time partial derivative `∂_t u(x, t)`. -/
@[expose] noncomputable def partialT (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun t' ↦ u x t') t

/-- Definitional equation for `partialX`. -/
theorem partialX_def (u : ℝ → ℝ → ℝ) :
    partialX u = fun x t ↦ deriv (fun x' ↦ u x' t) x :=
  rfl

/-- Definitional equation for `partialXX`. -/
theorem partialXX_def (u : ℝ → ℝ → ℝ) :
    partialXX u = fun x t ↦ deriv (fun x' ↦ partialX u x' t) x :=
  rfl

/-- Definitional equation for `partialT`. -/
theorem partialT_def (u : ℝ → ℝ → ℝ) :
    partialT u = fun x t ↦ deriv (fun t' ↦ u x t') t :=
  rfl

/-- Evaluates `partialX u x t` at arguments `(x, t)`. -/
@[simp]
theorem partialX_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialX u x t = deriv (fun x' ↦ u x' t) x :=
  rfl

/-- Evaluates `partialXX u x t` at arguments `(x, t)`. -/
@[simp]
theorem partialXX_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialXX u x t = deriv (fun x' ↦ partialX u x' t) x :=
  rfl

/-- Evaluates `partialT u x t` at arguments `(x, t)`. -/
@[simp]
theorem partialT_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialT u x t = deriv (fun t' ↦ u x t') t :=
  rfl

/-- Evaluates `partialX u x t` from a `HasDerivAt` witness in `x`. -/
theorem partialX_of_hasDerivAt {u : ℝ → ℝ → ℝ} {x t v : ℝ}
    (h : HasDerivAt (fun x' ↦ u x' t) v x) :
    partialX u x t = v :=
  h.deriv

/-- Evaluates `partialXX u x t` from a `HasDerivAt` witness for `partialX u · t`. -/
theorem partialXX_of_hasDerivAt {u : ℝ → ℝ → ℝ} {x t v : ℝ}
    (h : HasDerivAt (fun x' ↦ partialX u x' t) v x) :
    partialXX u x t = v :=
  h.deriv

/-- Evaluates `partialT u x t` from a `HasDerivAt` witness in `t`. -/
theorem partialT_of_hasDerivAt {u : ℝ → ℝ → ℝ} {x t v : ℝ}
    (h : HasDerivAt (fun t' ↦ u x t') v t) :
    partialT u x t = v :=
  h.deriv

/-- Evaluates `partialXX u x t` when `partialX u · t` agrees near `x` with a differentiable `g`. -/
theorem partialXX_of_eventually_hasDerivAt {u : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {x t v : ℝ}
    (h₁ : ∀ᶠ x' in 𝓝 x, HasDerivAt (fun x'' ↦ u x'' t) (g x') x')
    (h₂ : HasDerivAt g v x) :
    partialXX u x t = v := by
  have heq : (fun x' ↦ partialX u x' t) =ᶠ[𝓝 x] g :=
    h₁.mono fun x' hx' ↦ hx'.deriv
  exact (heq.deriv_eq).trans h₂.deriv

/-- Evaluates `∂_x (G(x) * ∂_x u(x, t))` using local `HasDerivAt` witnesses. -/
theorem partialX_flux_of_eventually {u : ℝ → ℝ → ℝ} {G ux : ℝ → ℝ} {x t v : ℝ}
    (h₁ : ∀ᶠ x' in 𝓝 x, HasDerivAt (fun x'' ↦ u x'' t) (ux x') x')
    (h₂ : HasDerivAt (fun x' ↦ G x' * ux x') v x) :
    partialX (fun x' t' ↦ G x' * partialX u x' t') x t = v := by
  have heq : (fun x' ↦ G x' * partialX u x' t) =ᶠ[𝓝 x] (fun x' ↦ G x' * ux x') :=
    h₁.mono fun x' hx' ↦ congrArg (G x' * ·) (partialX_of_hasDerivAt hx')
  exact (heq.deriv_eq).trans h₂.deriv

/-! ### Self-similar ansätze `u(x, t) = t ^ α * U(x * t ^ r)` -/

/-- `HasDerivAt` in `x` for `u(x, t) = t ^ α * U(x * t ^ r)`. -/
theorem hasDerivAt_x_rpow_selfSimilar {U : ℝ → ℝ} {α r x t : ℝ}
    (hU : DifferentiableAt ℝ U (x * t ^ r)) :
    HasDerivAt (fun x' ↦ t ^ α * U (x' * t ^ r))
      (t ^ α * (deriv U (x * t ^ r) * t ^ r)) x := by
  have h1 : HasDerivAt (fun x' ↦ x' * t ^ r) (1 * t ^ r) x :=
    (hasDerivAt_id x).mul_const (t ^ r)
  simpa using (hU.hasDerivAt.comp x h1).const_mul (t ^ α)

/-- First spatial derivative of `u(x, t) = t ^ α * U(x * t ^ r)` for `0 < t`. -/
theorem partialX_rpow_selfSimilar {U : ℝ → ℝ} {α r x t : ℝ}
    (ht : 0 < t) (hU : DifferentiableAt ℝ U (x * t ^ r)) :
    partialX (fun x' t' ↦ t' ^ α * U (x' * t' ^ r)) x t =
      t ^ (α + r) * deriv U (x * t ^ r) := by
  rw [partialX_of_hasDerivAt (hasDerivAt_x_rpow_selfSimilar hU), Real.rpow_add ht]
  ring

/-- Second spatial derivative of `u(x, t) = t ^ α * U(x * t ^ r)` for `0 < t`. -/
theorem partialXX_rpow_selfSimilar {U : ℝ → ℝ} {α r x t : ℝ}
    (ht : 0 < t) (hU : Differentiable ℝ U) (hU' : DifferentiableAt ℝ (deriv U) (x * t ^ r)) :
    partialXX (fun x' t' ↦ t' ^ α * U (x' * t' ^ r)) x t =
      t ^ (α + 2 * r) * deriv (deriv U) (x * t ^ r) := by
  have h1 : ∀ᶠ x' in 𝓝 x, HasDerivAt (fun x'' ↦ t ^ α * U (x'' * t ^ r))
      (t ^ α * (deriv U (x' * t ^ r) * t ^ r)) x' :=
    Eventually.of_forall fun x' ↦ hasDerivAt_x_rpow_selfSimilar hU.differentiableAt
  have h2 : HasDerivAt (fun x' ↦ t ^ α * (deriv U (x' * t ^ r) * t ^ r))
      (t ^ α * (deriv (deriv U) (x * t ^ r) * t ^ r * t ^ r)) x := by
    have ha : HasDerivAt (fun x' ↦ x' * t ^ r) (1 * t ^ r) x :=
      (hasDerivAt_id x).mul_const (t ^ r)
    simpa using ((hU'.hasDerivAt.comp x ha).mul_const (t ^ r)).const_mul (t ^ α)
  rw [partialXX_of_eventually_hasDerivAt h1 h2]
  have hp : t ^ α * (t ^ r * t ^ r) = t ^ (α + 2 * r) := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht, two_mul]
  calc
    t ^ α * (deriv (deriv U) (x * t ^ r) * t ^ r * t ^ r)
      = (t ^ α * (t ^ r * t ^ r)) * deriv (deriv U) (x * t ^ r) := by ring
    _ = t ^ (α + 2 * r) * deriv (deriv U) (x * t ^ r) := by rw [hp]

/-- First time derivative of `u(x, t) = t ^ α * U(x * t ^ r)` for `0 < t`. -/
theorem partialT_rpow_selfSimilar {U : ℝ → ℝ} {α r x t : ℝ}
    (ht : 0 < t) (hU : DifferentiableAt ℝ U (x * t ^ r)) :
    partialT (fun x' t' ↦ t' ^ α * U (x' * t' ^ r)) x t =
      t ^ (α - 1) * (α * U (x * t ^ r) + r * (x * t ^ r) * deriv U (x * t ^ r)) := by
  have htpow : HasDerivAt (fun t' : ℝ ↦ t' ^ α) (α * t ^ (α - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hrpow : HasDerivAt (fun t' : ℝ ↦ t' ^ r) (r * t ^ (r - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have harg : HasDerivAt (fun t' : ℝ ↦ x * t' ^ r) (x * (r * t ^ (r - 1))) t :=
    hrpow.const_mul x
  have hUcomp : HasDerivAt (fun t' : ℝ ↦ U (x * t' ^ r))
      (deriv U (x * t ^ r) * (x * (r * t ^ (r - 1)))) t :=
    hU.hasDerivAt.comp t harg
  have hprod : HasDerivAt (fun t' ↦ t' ^ α * U (x * t' ^ r))
      (α * t ^ (α - 1) * U (x * t ^ r) +
        t ^ α * (deriv U (x * t ^ r) * (x * (r * t ^ (r - 1))))) t :=
    htpow.mul hUcomp
  rw [partialT_of_hasDerivAt hprod]
  have h1 : t ^ α = t ^ (α - 1) * t := by
    conv_lhs => rw [← sub_add_cancel α 1, Real.rpow_add ht, Real.rpow_one]
  have h2 : t ^ (r - 1) * t = t ^ r := by
    rw [← Real.rpow_add_one ht.ne', sub_add_cancel]
  rw [h1]
  calc
    α * t ^ (α - 1) * U (x * t ^ r) +
        t ^ (α - 1) * t * (deriv U (x * t ^ r) * (x * (r * t ^ (r - 1))))
      = t ^ (α - 1) * (α * U (x * t ^ r) +
          r * (x * (t ^ (r - 1) * t)) * deriv U (x * t ^ r)) := by ring
    _ = t ^ (α - 1) * (α * U (x * t ^ r) + r * (x * t ^ r) * deriv U (x * t ^ r)) := by
      rw [h2]

/-! ### Self-similar ansätze `u(x, t) = U(x * t ^ r) + c * Real.log t` -/

/-- `HasDerivAt` in `x` for `u(x, t) = U(x * t ^ r) + c * Real.log t`. -/
theorem hasDerivAt_x_log_selfSimilar {U : ℝ → ℝ} {c r x t : ℝ}
    (hU : DifferentiableAt ℝ U (x * t ^ r)) :
    HasDerivAt (fun x' ↦ U (x' * t ^ r) + c * Real.log t)
      (deriv U (x * t ^ r) * t ^ r) x := by
  have h1 : HasDerivAt (fun x' ↦ x' * t ^ r) (1 * t ^ r) x :=
    (hasDerivAt_id x).mul_const (t ^ r)
  simpa using (hU.hasDerivAt.comp x h1).add_const (c * Real.log t)

/-- First spatial derivative of `u(x, t) = U(x * t ^ r) + c * Real.log t`. -/
theorem partialX_log_selfSimilar {U : ℝ → ℝ} {c r x t : ℝ}
    (hU : DifferentiableAt ℝ U (x * t ^ r)) :
    partialX (fun x' t' ↦ U (x' * t' ^ r) + c * Real.log t') x t =
      t ^ r * deriv U (x * t ^ r) := by
  rw [partialX_of_hasDerivAt (u := fun x' t' ↦ U (x' * t' ^ r) + c * Real.log t')
    (hasDerivAt_x_log_selfSimilar hU)]
  ring

/-- Second spatial derivative of `u(x, t) = U(x * t ^ r) + c * Real.log t` for `0 < t`. -/
theorem partialXX_log_selfSimilar {U : ℝ → ℝ} {c r x t : ℝ}
    (ht : 0 < t) (hU : Differentiable ℝ U) (hU' : DifferentiableAt ℝ (deriv U) (x * t ^ r)) :
    partialXX (fun x' t' ↦ U (x' * t' ^ r) + c * Real.log t') x t =
      t ^ (2 * r) * deriv (deriv U) (x * t ^ r) := by
  have h1 : ∀ᶠ x' in 𝓝 x, HasDerivAt (fun x'' ↦ U (x'' * t ^ r) + c * Real.log t)
      (deriv U (x' * t ^ r) * t ^ r) x' :=
    Eventually.of_forall fun x' ↦ hasDerivAt_x_log_selfSimilar hU.differentiableAt
  have h2 : HasDerivAt (fun x' ↦ deriv U (x' * t ^ r) * t ^ r)
      (deriv (deriv U) (x * t ^ r) * t ^ r * t ^ r) x := by
    have ha : HasDerivAt (fun x' ↦ x' * t ^ r) (1 * t ^ r) x :=
      (hasDerivAt_id x).mul_const (t ^ r)
    simpa using (hU'.hasDerivAt.comp x ha).mul_const (t ^ r)
  rw [partialXX_of_eventually_hasDerivAt (u := fun x' t' ↦ U (x' * t' ^ r) + c * Real.log t') h1 h2]
  have hp : t ^ r * t ^ r = t ^ (2 * r) := by
    rw [← Real.rpow_add ht, two_mul]
  calc
    deriv (deriv U) (x * t ^ r) * t ^ r * t ^ r
      = (t ^ r * t ^ r) * deriv (deriv U) (x * t ^ r) := by ring
    _ = t ^ (2 * r) * deriv (deriv U) (x * t ^ r) := by rw [hp]

/-- First time derivative of `u(x, t) = U(x * t ^ r) + c * Real.log t` for `0 < t`. -/
theorem partialT_log_selfSimilar {U : ℝ → ℝ} {c r x t : ℝ}
    (ht : 0 < t) (hU : DifferentiableAt ℝ U (x * t ^ r)) :
    partialT (fun x' t' ↦ U (x' * t' ^ r) + c * Real.log t') x t =
      t⁻¹ * (r * (x * t ^ r) * deriv U (x * t ^ r) + c) := by
  have hrpow : HasDerivAt (fun t' : ℝ ↦ t' ^ r) (r * t ^ (r - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hUcomp : HasDerivAt (fun t' : ℝ ↦ U (x * t' ^ r))
      (deriv U (x * t ^ r) * (x * (r * t ^ (r - 1)))) t :=
    hU.hasDerivAt.comp t (hrpow.const_mul x)
  have hlog : HasDerivAt (fun t' : ℝ ↦ c * Real.log t') (c * t⁻¹) t :=
    (Real.hasDerivAt_log ht.ne').const_mul c
  have hsum : HasDerivAt (fun t' ↦ U (x * t' ^ r) + c * Real.log t')
      (deriv U (x * t ^ r) * (x * (r * t ^ (r - 1))) + c * t⁻¹) t :=
    hUcomp.add hlog
  rw [partialT_of_hasDerivAt hsum]
  have h2 : t⁻¹ * t ^ r = t ^ (r - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht]
    ring_nf
  rw [← h2]
  ring

/-! ### Exponential self-similar ansätze `u(x, t) = exp(2λt) * U(exp(-kλt) * x)` -/

/-- `HasDerivAt` in `x` for `u(x, t) = exp(2λt) * U(exp(-kλt) * x)`. -/
theorem hasDerivAt_x_exp_selfSimilar {U : ℝ → ℝ} {k lam x t : ℝ}
    (hU : DifferentiableAt ℝ U (Real.exp (-k * lam * t) * x)) :
    HasDerivAt (fun x' ↦ Real.exp (2 * lam * t) * U (Real.exp (-k * lam * t) * x'))
      (Real.exp (2 * lam * t) * (deriv U (Real.exp (-k * lam * t) * x) *
        Real.exp (-k * lam * t))) x := by
  have h1 : HasDerivAt (fun x' ↦ Real.exp (-k * lam * t) * x')
      (Real.exp (-k * lam * t) * 1) x :=
    (hasDerivAt_id x).const_mul (Real.exp (-k * lam * t))
  simpa using (hU.hasDerivAt.comp x h1).const_mul (Real.exp (2 * lam * t))

/-- First spatial derivative of `u(x, t) = exp(2λt) * U(exp(-kλt) * x)`. -/
theorem partialX_exp_selfSimilar {U : ℝ → ℝ} {k lam x t : ℝ}
    (hU : DifferentiableAt ℝ U (Real.exp (-k * lam * t) * x)) :
    partialX (fun x' t' ↦ Real.exp (2 * lam * t') * U (Real.exp (-k * lam * t') * x')) x t =
      Real.exp ((2 - k) * lam * t) * deriv U (Real.exp (-k * lam * t) * x) := by
  rw [partialX_of_hasDerivAt (hasDerivAt_x_exp_selfSimilar hU)]
  have he : Real.exp (2 * lam * t) * Real.exp (-k * lam * t) = Real.exp ((2 - k) * lam * t) := by
    rw [← Real.exp_add]
    ring_nf
  calc
    Real.exp (2 * lam * t) * (deriv U (Real.exp (-k * lam * t) * x) * Real.exp (-k * lam * t))
      = (Real.exp (2 * lam * t) * Real.exp (-k * lam * t)) *
          deriv U (Real.exp (-k * lam * t) * x) := by ring
    _ = Real.exp ((2 - k) * lam * t) * deriv U (Real.exp (-k * lam * t) * x) := by rw [he]

/-- Second spatial derivative of `u(x, t) = exp(2λt) * U(exp(-kλt) * x)`. -/
theorem partialXX_exp_selfSimilar {U : ℝ → ℝ} {k lam x t : ℝ}
    (hU : Differentiable ℝ U)
    (hU' : DifferentiableAt ℝ (deriv U) (Real.exp (-k * lam * t) * x)) :
    partialXX (fun x' t' ↦ Real.exp (2 * lam * t') * U (Real.exp (-k * lam * t') * x')) x t =
      Real.exp ((2 - 2 * k) * lam * t) * deriv (deriv U) (Real.exp (-k * lam * t) * x) := by
  have h1 : ∀ᶠ x' in 𝓝 x, HasDerivAt
      (fun x'' ↦ Real.exp (2 * lam * t) * U (Real.exp (-k * lam * t) * x''))
      (Real.exp (2 * lam * t) * (deriv U (Real.exp (-k * lam * t) * x') *
        Real.exp (-k * lam * t))) x' :=
    Eventually.of_forall fun x' ↦ hasDerivAt_x_exp_selfSimilar hU.differentiableAt
  have h2 : HasDerivAt
      (fun x' ↦ Real.exp (2 * lam * t) * (deriv U (Real.exp (-k * lam * t) * x') *
        Real.exp (-k * lam * t)))
      (Real.exp (2 * lam * t) * (deriv (deriv U) (Real.exp (-k * lam * t) * x) *
        Real.exp (-k * lam * t) * Real.exp (-k * lam * t))) x := by
    have ha : HasDerivAt (fun x' ↦ Real.exp (-k * lam * t) * x')
        (Real.exp (-k * lam * t) * 1) x :=
      (hasDerivAt_id x).const_mul (Real.exp (-k * lam * t))
    simpa using ((hU'.hasDerivAt.comp x ha).mul_const (Real.exp (-k * lam * t))).const_mul
      (Real.exp (2 * lam * t))
  rw [partialXX_of_eventually_hasDerivAt
    (u := fun x' t' ↦ Real.exp (2 * lam * t') * U (Real.exp (-k * lam * t') * x')) h1 h2]
  have he : Real.exp (2 * lam * t) * Real.exp (-k * lam * t) * Real.exp (-k * lam * t) =
      Real.exp ((2 - 2 * k) * lam * t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  calc
    Real.exp (2 * lam * t) * (deriv (deriv U) (Real.exp (-k * lam * t) * x) *
        Real.exp (-k * lam * t) * Real.exp (-k * lam * t))
      = (Real.exp (2 * lam * t) * Real.exp (-k * lam * t) * Real.exp (-k * lam * t)) *
          deriv (deriv U) (Real.exp (-k * lam * t) * x) := by ring
    _ = Real.exp ((2 - 2 * k) * lam * t) * deriv (deriv U) (Real.exp (-k * lam * t) * x) := by
      rw [he]

/-- First time derivative of `u(x, t) = exp(2λt) * U(exp(-kλt) * x)`. -/
theorem partialT_exp_selfSimilar {U : ℝ → ℝ} {k lam x t : ℝ}
    (hU : DifferentiableAt ℝ U (Real.exp (-k * lam * t) * x)) :
    partialT (fun x' t' ↦ Real.exp (2 * lam * t') * U (Real.exp (-k * lam * t') * x')) x t =
      Real.exp (2 * lam * t) * (2 * lam * U (Real.exp (-k * lam * t) * x) -
        k * lam * (Real.exp (-k * lam * t) * x) * deriv U (Real.exp (-k * lam * t) * x)) := by
  have he1 : HasDerivAt (fun t' : ℝ ↦ Real.exp (2 * lam * t'))
      (Real.exp (2 * lam * t) * (2 * lam)) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * lam)).exp
  have he2 : HasDerivAt (fun t' : ℝ ↦ Real.exp (-k * lam * t') * x)
      (Real.exp (-k * lam * t) * (-k * lam) * x) t := by
    simpa using (((hasDerivAt_id t).const_mul (-k * lam)).exp).mul_const x
  have hprod : HasDerivAt (fun t' ↦ Real.exp (2 * lam * t') * U (Real.exp (-k * lam * t') * x))
      (Real.exp (2 * lam * t) * (2 * lam) * U (Real.exp (-k * lam * t) * x) +
        Real.exp (2 * lam * t) * (deriv U (Real.exp (-k * lam * t) * x) *
          (Real.exp (-k * lam * t) * (-k * lam) * x))) t :=
    he1.mul (hU.hasDerivAt.comp t he2)
  rw [partialT_of_hasDerivAt hprod]
  ring

/-! ### Additive, multiplicative, exponential, power-law, logarithmic, and implicit ansätze -/

/-- First spatial derivative of an additively separable function `φ(x) + ψ(t)`. -/
theorem partialX_add_sep {phi psi : ℝ → ℝ} {x t : ℝ} (hphi : DifferentiableAt ℝ phi x) :
    partialX (fun x' t' ↦ phi x' + psi t') x t = deriv phi x :=
  partialX_of_hasDerivAt (hphi.hasDerivAt.add_const (psi t))

/-- Second spatial derivative of an additively separable function `φ(x) + ψ(t)`. -/
theorem partialXX_add_sep {phi psi : ℝ → ℝ} {x t : ℝ}
    (hphi : Differentiable ℝ phi) (hphi' : DifferentiableAt ℝ (deriv phi) x) :
    partialXX (fun x' t' ↦ phi x' + psi t') x t = deriv (deriv phi) x := by
  have h1 : ∀ᶠ x' in 𝓝 x, HasDerivAt (fun x'' ↦ phi x'' + psi t) (deriv phi x') x' :=
    Eventually.of_forall fun x' ↦ hphi.differentiableAt.hasDerivAt.add_const (psi t)
  exact partialXX_of_eventually_hasDerivAt (u := fun x' t' ↦ phi x' + psi t') h1 hphi'.hasDerivAt

/-- First time derivative of an additively separable function `φ(x) + ψ(t)`. -/
theorem partialT_add_sep {phi psi : ℝ → ℝ} {x t : ℝ} (hpsi : DifferentiableAt ℝ psi t) :
    partialT (fun x' t' ↦ phi x' + psi t') x t = deriv psi t :=
  partialT_of_hasDerivAt (hpsi.hasDerivAt.const_add (phi x))

/-- First spatial derivative of a multiplicatively separable function `φ(x) * ψ(t)`. -/
theorem partialX_mul_sep {phi psi : ℝ → ℝ} {x t : ℝ} (hphi : DifferentiableAt ℝ phi x) :
    partialX (fun x' t' ↦ phi x' * psi t') x t = deriv phi x * psi t :=
  partialX_of_hasDerivAt (hphi.hasDerivAt.mul_const (psi t))

/-- Second spatial derivative of a multiplicatively separable function `φ(x) * ψ(t)`. -/
theorem partialXX_mul_sep {phi psi : ℝ → ℝ} {x t : ℝ}
    (hphi : Differentiable ℝ phi) (hphi' : DifferentiableAt ℝ (deriv phi) x) :
    partialXX (fun x' t' ↦ phi x' * psi t') x t = deriv (deriv phi) x * psi t := by
  have h1 : ∀ᶠ x' in 𝓝 x, HasDerivAt (fun x'' ↦ phi x'' * psi t) (deriv phi x' * psi t) x' :=
    Eventually.of_forall fun x' ↦ hphi.differentiableAt.hasDerivAt.mul_const (psi t)
  exact partialXX_of_eventually_hasDerivAt
    (u := fun x' t' ↦ phi x' * psi t') h1 (hphi'.hasDerivAt.mul_const (psi t))

/-- First time derivative of a multiplicatively separable function `φ(x) * ψ(t)`. -/
theorem partialT_mul_sep {phi psi : ℝ → ℝ} {x t : ℝ} (hpsi : DifferentiableAt ℝ psi t) :
    partialT (fun x' t' ↦ phi x' * psi t') x t = phi x * deriv psi t :=
  partialT_of_hasDerivAt (hpsi.hasDerivAt.const_mul (phi x))

/-- First spatial derivative of `u(x, t) = exp(P(x, t))`. -/
theorem partialX_exp_comp {P : ℝ → ℝ → ℝ} {x t Px : ℝ}
    (hP : HasDerivAt (fun x' ↦ P x' t) Px x) :
    partialX (fun x' t' ↦ Real.exp (P x' t')) x t = Real.exp (P x t) * Px :=
  partialX_of_hasDerivAt hP.exp

/-- Second spatial derivative of `u(x, t) = exp(P(x, t))`. -/
theorem partialXX_exp_comp {P Px : ℝ → ℝ → ℝ} {x t Pxx : ℝ}
    (hPx : ∀ᶠ x' in 𝓝 x, HasDerivAt (fun x'' ↦ P x'' t) (Px x' t) x')
    (hPxx : HasDerivAt (fun x' ↦ Px x' t) Pxx x) :
    partialXX (fun x' t' ↦ Real.exp (P x' t')) x t =
      Real.exp (P x t) * (Pxx + (Px x t) ^ 2) := by
  have h1 : ∀ᶠ x' in 𝓝 x, HasDerivAt (fun x'' ↦ Real.exp (P x'' t))
      (Real.exp (P x' t) * Px x' t) x' :=
    hPx.mono fun x' hx' ↦ hx'.exp
  have h2 : HasDerivAt (fun x' ↦ Real.exp (P x' t) * Px x' t)
      (Real.exp (P x t) * Px x t * Px x t + Real.exp (P x t) * Pxx) x :=
    (hPx.self_of_nhds.exp).mul hPxx
  rw [partialXX_of_eventually_hasDerivAt (u := fun x' t' ↦ Real.exp (P x' t')) h1 h2]
  ring

/-- First time derivative of `u(x, t) = exp(P(x, t))`. -/
theorem partialT_exp_comp {P : ℝ → ℝ → ℝ} {x t Pt : ℝ}
    (hP : HasDerivAt (fun t' ↦ P x t') Pt t) :
    partialT (fun x' t' ↦ Real.exp (P x' t')) x t = Real.exp (P x t) * Pt :=
  partialT_of_hasDerivAt hP.exp

/-- First spatial derivative of `u(x, t) = (Φ(x, t)) ^ α` when `Φ(x, t) ≠ 0`. -/
theorem partialX_rpow_comp {Phi : ℝ → ℝ → ℝ} {α x t Phix : ℝ}
    (hPhi0 : Phi x t ≠ 0) (hPhi : HasDerivAt (fun x' ↦ Phi x' t) Phix x) :
    partialX (fun x' t' ↦ (Phi x' t') ^ α) x t =
      α * (Phi x t) ^ (α - 1) * Phix := by
  rw [partialX_of_hasDerivAt (u := fun x' t' ↦ (Phi x' t') ^ α) (hPhi.rpow_const (Or.inl hPhi0))]
  ring

/-- First time derivative of `u(x, t) = (Φ(x, t)) ^ α` when `Φ(x, t) ≠ 0`. -/
theorem partialT_rpow_comp {Phi : ℝ → ℝ → ℝ} {α x t Phit : ℝ}
    (hPhi0 : Phi x t ≠ 0) (hPhi : HasDerivAt (fun t' ↦ Phi x t') Phit t) :
    partialT (fun x' t' ↦ (Phi x' t') ^ α) x t =
      α * (Phi x t) ^ (α - 1) * Phit := by
  rw [partialT_of_hasDerivAt (hPhi.rpow_const (Or.inl hPhi0))]
  ring

/-- First spatial derivative of `u(x, t) = c * log(Φ(x, t)) + ψ(t)` when `Φ(x, t) ≠ 0`. -/
theorem partialX_log_comp {Phi : ℝ → ℝ → ℝ} {psi : ℝ → ℝ} {c x t Phix : ℝ}
    (hPhi0 : Phi x t ≠ 0) (hPhi : HasDerivAt (fun x' ↦ Phi x' t) Phix x) :
    partialX (fun x' t' ↦ c * Real.log (Phi x' t') + psi t') x t =
      c * (Phix / Phi x t) := by
  have h := (((hPhi.log hPhi0).const_mul c).add_const (psi t)).congr_deriv
    (f' := c * (Phix / Phi x t)) (by rw [div_eq_mul_inv])
  exact partialX_of_hasDerivAt (u := fun x' t' ↦ c * Real.log (Phi x' t') + psi t') h

/-- First time derivative of `u(x, t) = c * log(Φ(x, t)) + ψ(t)` when `Φ(x, t) ≠ 0`. -/
theorem partialT_log_comp {Phi : ℝ → ℝ → ℝ} {psi : ℝ → ℝ} {c x t Phit psit : ℝ}
    (hPhi0 : Phi x t ≠ 0)
    (hPhi : HasDerivAt (fun t' ↦ Phi x t') Phit t)
    (hpsi : HasDerivAt psi psit t) :
    partialT (fun x' t' ↦ c * Real.log (Phi x' t') + psi t') x t =
      c * (Phit / Phi x t) + psit := by
  have h := (((hPhi.log hPhi0).const_mul c).add hpsi).congr_deriv
    (f' := c * (Phit / Phi x t) + psit) (by rw [div_eq_mul_inv])
  exact partialT_of_hasDerivAt (u := fun x' t' ↦ c * Real.log (Phi x' t') + psi t') h

/-- Implicit spatial differentiation: if `f(u(x', t)) = R(x', t)` near `x`, then
`f'(u(x, t)) * ∂_x u(x, t) = ∂_x R(x, t)`. -/
theorem implicit_partialX {f : ℝ → ℝ} {u R : ℝ → ℝ → ℝ} {x t ux df Rx : ℝ}
    (heq : ∀ᶠ x' in 𝓝 x, f (u x' t) = R x' t)
    (hu : HasDerivAt (fun x' ↦ u x' t) ux x)
    (hf : HasDerivAt f df (u x t))
    (hR : HasDerivAt (fun x' ↦ R x' t) Rx x) :
    df * partialX u x t = Rx := by
  have hcomp : HasDerivAt (fun x' ↦ f (u x' t)) (df * ux) x := hf.comp x hu
  have heq' : (fun x' ↦ R x' t) =ᶠ[𝓝 x] (fun x' ↦ f (u x' t)) :=
    heq.mono fun _ h ↦ h.symm
  have hcomp' : HasDerivAt (fun x' ↦ R x' t) (df * ux) x := hcomp.congr_of_eventuallyEq heq'
  rw [partialX_of_hasDerivAt hu, hcomp'.unique hR]

/-- Implicit time differentiation: if `f(u(x, t')) = R(x, t')` near `t`, then
`f'(u(x, t)) * ∂_t u(x, t) = ∂_t R(x, t)`. -/
theorem implicit_partialT {f : ℝ → ℝ} {u R : ℝ → ℝ → ℝ} {x t ut df Rt : ℝ}
    (heq : ∀ᶠ t' in 𝓝 t, f (u x t') = R x t')
    (hu : HasDerivAt (fun t' ↦ u x t') ut t)
    (hf : HasDerivAt f df (u x t))
    (hR : HasDerivAt (fun t' ↦ R x t') Rt t) :
    df * partialT u x t = Rt := by
  have hcomp : HasDerivAt (fun t' ↦ f (u x t')) (df * ut) t := hf.comp t hu
  have heq' : (fun t' ↦ R x t') =ᶠ[𝓝 t] (fun t' ↦ f (u x t')) :=
    heq.mono fun _ h ↦ h.symm
  have hcomp' : HasDerivAt (fun t' ↦ R x t') (df * ut) t := hcomp.congr_of_eventuallyEq heq'
  rw [partialT_of_hasDerivAt hu, hcomp'.unique hR]

/-! ### Trigonometric, hyperbolic, and exponential spatial basis functions -/

/-- Trigonometric basis combination `C₁ * cos(β * x) + C₂ * sin(β * x)`. -/
@[expose] noncomputable def trigBasis (C₁ C₂ β x : ℝ) : ℝ :=
  C₁ * Real.cos (β * x) + C₂ * Real.sin (β * x)

/-- First derivative of `trigBasis C₁ C₂ β`. -/
theorem hasDerivAt_trigBasis (C₁ C₂ β x : ℝ) :
    HasDerivAt (trigBasis C₁ C₂ β)
      (β * (-C₁ * Real.sin (β * x) + C₂ * Real.cos (β * x))) x := by
  have hb : HasDerivAt (fun x' ↦ β * x') (β * 1) x := (hasDerivAt_id x).const_mul β
  have hc : HasDerivAt (fun x' ↦ C₁ * Real.cos (β * x'))
      (C₁ * (-Real.sin (β * x) * (β * 1))) x :=
    ((Real.hasDerivAt_cos (β * x)).comp x hb).const_mul C₁
  have hs : HasDerivAt (fun x' ↦ C₂ * Real.sin (β * x'))
      (C₂ * (Real.cos (β * x) * (β * 1))) x :=
    ((Real.hasDerivAt_sin (β * x)).comp x hb).const_mul C₂
  exact (hc.add hs).congr_deriv (by ring)

/-- Second derivative of `trigBasis C₁ C₂ β`. -/
theorem hasDerivAt_deriv_trigBasis (C₁ C₂ β x : ℝ) :
    HasDerivAt (deriv (trigBasis C₁ C₂ β)) (-(β ^ 2) * trigBasis C₁ C₂ β x) x := by
  have heq : deriv (trigBasis C₁ C₂ β) =
      fun x' ↦ β * (-C₁ * Real.sin (β * x') + C₂ * Real.cos (β * x')) := by
    ext x'
    exact (hasDerivAt_trigBasis C₁ C₂ β x').deriv
  rw [heq]
  have hb : HasDerivAt (fun x' ↦ β * x') (β * 1) x := (hasDerivAt_id x).const_mul β
  have hs : HasDerivAt (fun x' ↦ -C₁ * Real.sin (β * x'))
      (-C₁ * (Real.cos (β * x) * (β * 1))) x :=
    ((Real.hasDerivAt_sin (β * x)).comp x hb).const_mul (-C₁)
  have hc : HasDerivAt (fun x' ↦ C₂ * Real.cos (β * x'))
      (C₂ * (-Real.sin (β * x) * (β * 1))) x :=
    ((Real.hasDerivAt_cos (β * x)).comp x hb).const_mul C₂
  refine ((hs.add hc).const_mul β).congr_deriv ?_
  rw [show trigBasis C₁ C₂ β x = C₁ * Real.cos (β * x) + C₂ * Real.sin (β * x) from rfl]
  ring

/-- Quadratic invariant `(Φ')^2 + β^2 Φ^2 = β^2 (C₁^2 + C₂^2)` for `trigBasis`. -/
theorem deriv_trigBasis_sq_add (C₁ C₂ β x : ℝ) :
    (deriv (trigBasis C₁ C₂ β) x) ^ 2 + β ^ 2 * (trigBasis C₁ C₂ β x) ^ 2 =
      β ^ 2 * (C₁ ^ 2 + C₂ ^ 2) := by
  rw [(hasDerivAt_trigBasis C₁ C₂ β x).deriv,
    show trigBasis C₁ C₂ β x = C₁ * Real.cos (β * x) + C₂ * Real.sin (β * x) from rfl]
  have hsc : Real.sin (β * x) ^ 2 + Real.cos (β * x) ^ 2 = 1 := Real.sin_sq_add_cos_sq (β * x)
  calc
    (β * (-C₁ * Real.sin (β * x) + C₂ * Real.cos (β * x))) ^ 2 +
        β ^ 2 * (C₁ * Real.cos (β * x) + C₂ * Real.sin (β * x)) ^ 2
      = β ^ 2 * (C₁ ^ 2 + C₂ ^ 2) * (Real.sin (β * x) ^ 2 + Real.cos (β * x) ^ 2) := by ring
    _ = β ^ 2 * (C₁ ^ 2 + C₂ ^ 2) := by rw [hsc, mul_one]

/-- Hyperbolic basis combination `C₁ * cosh(β * x) + C₂ * sinh(β * x)`. -/
@[expose] noncomputable def hypBasis (C₁ C₂ β x : ℝ) : ℝ :=
  C₁ * Real.cosh (β * x) + C₂ * Real.sinh (β * x)

/-- First derivative of `hypBasis C₁ C₂ β`. -/
theorem hasDerivAt_hypBasis (C₁ C₂ β x : ℝ) :
    HasDerivAt (hypBasis C₁ C₂ β)
      (β * (C₁ * Real.sinh (β * x) + C₂ * Real.cosh (β * x))) x := by
  have hb : HasDerivAt (fun x' ↦ β * x') (β * 1) x := (hasDerivAt_id x).const_mul β
  have hc : HasDerivAt (fun x' ↦ C₁ * Real.cosh (β * x'))
      (C₁ * (Real.sinh (β * x) * (β * 1))) x :=
    ((Real.hasDerivAt_cosh (β * x)).comp x hb).const_mul C₁
  have hs : HasDerivAt (fun x' ↦ C₂ * Real.sinh (β * x'))
      (C₂ * (Real.cosh (β * x) * (β * 1))) x :=
    ((Real.hasDerivAt_sinh (β * x)).comp x hb).const_mul C₂
  exact (hc.add hs).congr_deriv (by ring)

/-- Second derivative of `hypBasis C₁ C₂ β`. -/
theorem hasDerivAt_deriv_hypBasis (C₁ C₂ β x : ℝ) :
    HasDerivAt (deriv (hypBasis C₁ C₂ β)) (β ^ 2 * hypBasis C₁ C₂ β x) x := by
  have heq : deriv (hypBasis C₁ C₂ β) =
      fun x' ↦ β * (C₁ * Real.sinh (β * x') + C₂ * Real.cosh (β * x')) := by
    ext x'
    exact (hasDerivAt_hypBasis C₁ C₂ β x').deriv
  rw [heq]
  have hb : HasDerivAt (fun x' ↦ β * x') (β * 1) x := (hasDerivAt_id x).const_mul β
  have hs : HasDerivAt (fun x' ↦ C₁ * Real.sinh (β * x'))
      (C₁ * (Real.cosh (β * x) * (β * 1))) x :=
    ((Real.hasDerivAt_sinh (β * x)).comp x hb).const_mul C₁
  have hc : HasDerivAt (fun x' ↦ C₂ * Real.cosh (β * x'))
      (C₂ * (Real.sinh (β * x) * (β * 1))) x :=
    ((Real.hasDerivAt_cosh (β * x)).comp x hb).const_mul C₂
  refine ((hs.add hc).const_mul β).congr_deriv ?_
  rw [show hypBasis C₁ C₂ β x = C₁ * Real.cosh (β * x) + C₂ * Real.sinh (β * x) from rfl]
  ring

/-- Quadratic invariant `(Φ')^2 - β^2 Φ^2 = β^2 (C₂^2 - C₁^2)` for `hypBasis`. -/
theorem deriv_hypBasis_sq_sub (C₁ C₂ β x : ℝ) :
    (deriv (hypBasis C₁ C₂ β) x) ^ 2 - β ^ 2 * (hypBasis C₁ C₂ β x) ^ 2 =
      β ^ 2 * (C₂ ^ 2 - C₁ ^ 2) := by
  rw [(hasDerivAt_hypBasis C₁ C₂ β x).deriv,
    show hypBasis C₁ C₂ β x = C₁ * Real.cosh (β * x) + C₂ * Real.sinh (β * x) from rfl]
  have hcs : Real.cosh (β * x) ^ 2 - Real.sinh (β * x) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (β * x)
  calc
    (β * (C₁ * Real.sinh (β * x) + C₂ * Real.cosh (β * x))) ^ 2 -
        β ^ 2 * (C₁ * Real.cosh (β * x) + C₂ * Real.sinh (β * x)) ^ 2
      = β ^ 2 * (C₂ ^ 2 - C₁ ^ 2) * (Real.cosh (β * x) ^ 2 - Real.sinh (β * x) ^ 2) := by ring
    _ = β ^ 2 * (C₂ ^ 2 - C₁ ^ 2) := by rw [hcs, mul_one]

/-- Exponential basis combination `C₁ * exp(-β * x) + C₂ * exp(β * x)`. -/
@[expose] noncomputable def expBasis (C₁ C₂ β x : ℝ) : ℝ :=
  C₁ * Real.exp (-β * x) + C₂ * Real.exp (β * x)

/-- Evaluates `trigBasis C₁ C₂ β x`. -/
@[simp]
theorem trigBasis_apply (C₁ C₂ β x : ℝ) :
    trigBasis C₁ C₂ β x = C₁ * Real.cos (β * x) + C₂ * Real.sin (β * x) :=
  rfl

/-- Evaluates `hypBasis C₁ C₂ β x`. -/
@[simp]
theorem hypBasis_apply (C₁ C₂ β x : ℝ) :
    hypBasis C₁ C₂ β x = C₁ * Real.cosh (β * x) + C₂ * Real.sinh (β * x) :=
  rfl

/-- Evaluates `expBasis C₁ C₂ β x`. -/
@[simp]
theorem expBasis_apply (C₁ C₂ β x : ℝ) :
    expBasis C₁ C₂ β x = C₁ * Real.exp (-β * x) + C₂ * Real.exp (β * x) :=
  rfl

/-- First derivative of `expBasis C₁ C₂ β`. -/
theorem hasDerivAt_expBasis (C₁ C₂ β x : ℝ) :
    HasDerivAt (expBasis C₁ C₂ β)
      (β * (-C₁ * Real.exp (-β * x) + C₂ * Real.exp (β * x))) x := by
  have hb1 : HasDerivAt (fun x' ↦ -β * x') (-β * 1) x := (hasDerivAt_id x).const_mul (-β)
  have hb2 : HasDerivAt (fun x' ↦ β * x') (β * 1) x := (hasDerivAt_id x).const_mul β
  have he1 : HasDerivAt (fun x' ↦ C₁ * Real.exp (-β * x'))
      (C₁ * (Real.exp (-β * x) * (-β * 1))) x :=
    (hb1.exp).const_mul C₁
  have he2 : HasDerivAt (fun x' ↦ C₂ * Real.exp (β * x'))
      (C₂ * (Real.exp (β * x) * (β * 1))) x :=
    (hb2.exp).const_mul C₂
  exact (he1.add he2).congr_deriv (by ring)

/-- Second derivative of `expBasis C₁ C₂ β`. -/
theorem hasDerivAt_deriv_expBasis (C₁ C₂ β x : ℝ) :
    HasDerivAt (deriv (expBasis C₁ C₂ β)) (β ^ 2 * expBasis C₁ C₂ β x) x := by
  have heq : deriv (expBasis C₁ C₂ β) =
      fun x' ↦ β * (-C₁ * Real.exp (-β * x') + C₂ * Real.exp (β * x')) := by
    ext x'
    exact (hasDerivAt_expBasis C₁ C₂ β x').deriv
  rw [heq]
  have hb1 : HasDerivAt (fun x' ↦ -β * x') (-β * 1) x := (hasDerivAt_id x).const_mul (-β)
  have hb2 : HasDerivAt (fun x' ↦ β * x') (β * 1) x := (hasDerivAt_id x).const_mul β
  have he1 : HasDerivAt (fun x' ↦ -C₁ * Real.exp (-β * x'))
      (-C₁ * (Real.exp (-β * x) * (-β * 1))) x :=
    (hb1.exp).const_mul (-C₁)
  have he2 : HasDerivAt (fun x' ↦ C₂ * Real.exp (β * x'))
      (C₂ * (Real.exp (β * x) * (β * 1))) x :=
    (hb2.exp).const_mul C₂
  refine ((he1.add he2).const_mul β).congr_deriv ?_
  rw [expBasis_apply]
  ring

/-! ### Power-law algebra and additional ansatz calculus lemmas -/

/-- For `0 < c`, `(c * y) ^ p = c ^ p * y ^ p` for every real `y` and `p`. -/
theorem mul_rpow_of_pos_left {c : ℝ} (hc : 0 < c) (y p : ℝ) :
    (c * y) ^ p = c ^ p * y ^ p := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have hcy : c * y < 0 := mul_neg_of_pos_of_neg hc hy
    rw [Real.rpow_def_of_neg hcy, Real.rpow_def_of_neg hy, Real.rpow_def_of_pos hc]
    have hlog : Real.log (c * y) = Real.log c + Real.log y := by
      rw [Real.log_mul hc.ne' hy.ne]
    rw [hlog, add_mul, Real.exp_add]
    ring
  · by_cases hp : p = 0
    · subst hp
      simp
    · simp [hp]
  · exact Real.mul_rpow hc.le hy.le

/-- Evaluates `∂_x (G(x, t) * ∂_x u(x, t))` using local `HasDerivAt` witnesses. -/
theorem partialX_flux2_of_eventually {u G : ℝ → ℝ → ℝ} {ux : ℝ → ℝ} {x t v : ℝ}
    (h₁ : ∀ᶠ x' in 𝓝 x, HasDerivAt (fun x'' ↦ u x'' t) (ux x') x')
    (h₂ : HasDerivAt (fun x' ↦ G x' t * ux x') v x) :
    partialX (fun x' t' ↦ G x' t' * partialX u x' t') x t = v := by
  have heq : (fun x' ↦ G x' t * partialX u x' t) =ᶠ[𝓝 x] (fun x' ↦ G x' t * ux x') :=
    h₁.mono fun x' hx' ↦ congrArg (G x' t * ·) (partialX_of_hasDerivAt hx')
  exact (heq.deriv_eq).trans h₂.deriv

/-- First spatial derivative of a traveling wave `U(k * x - λ * t)`. -/
theorem partialX_travelingWave {U : ℝ → ℝ} {k lam x t : ℝ}
    (hU : DifferentiableAt ℝ U (k * x - lam * t)) :
    partialX (fun x' t' ↦ U (k * x' - lam * t')) x t = k * deriv U (k * x - lam * t) := by
  have h1 : HasDerivAt (fun x' ↦ k * x' - lam * t) (k * 1) x :=
    ((hasDerivAt_id x).const_mul k).sub_const (lam * t)
  rw [partialX_of_hasDerivAt (u := fun x' t' ↦ U (k * x' - lam * t')) (hU.hasDerivAt.comp x h1)]
  ring

/-- First time derivative of a traveling wave `U(k * x - λ * t)`. -/
theorem partialT_travelingWave {U : ℝ → ℝ} {k lam x t : ℝ}
    (hU : DifferentiableAt ℝ U (k * x - lam * t)) :
    partialT (fun x' t' ↦ U (k * x' - lam * t')) x t = -lam * deriv U (k * x - lam * t) := by
  have h1 : HasDerivAt (fun t' ↦ k * x - lam * t') (-lam) t :=
    (((hasDerivAt_id t).const_mul lam).const_sub (k * x)).congr_deriv (by ring)
  rw [partialT_of_hasDerivAt (u := fun x' t' ↦ U (k * x' - lam * t')) (hU.hasDerivAt.comp t h1)]
  ring

/-- First spatial derivative of `u(x, t) = t ^ α * φ(x + λ * log t)`. -/
theorem partialX_rpow_logShift {phi : ℝ → ℝ} {α lam x t : ℝ}
    (hphi : DifferentiableAt ℝ phi (x + lam * Real.log t)) :
    partialX (fun x' t' ↦ t' ^ α * phi (x' + lam * Real.log t')) x t =
      t ^ α * deriv phi (x + lam * Real.log t) := by
  have h1 : HasDerivAt (fun x' ↦ x' + lam * Real.log t) 1 x :=
    (hasDerivAt_id x).add_const (lam * Real.log t)
  rw [partialX_of_hasDerivAt
    (u := fun x' t' ↦ t' ^ α * phi (x' + lam * Real.log t'))
    ((hphi.hasDerivAt.comp x h1).const_mul (t ^ α))]
  ring

/-- First time derivative of `u(x, t) = t ^ α * φ(x + λ * log t)` for `0 < t`. -/
theorem partialT_rpow_logShift {phi : ℝ → ℝ} {α lam x t : ℝ}
    (ht : 0 < t) (hphi : DifferentiableAt ℝ phi (x + lam * Real.log t)) :
    partialT (fun x' t' ↦ t' ^ α * phi (x' + lam * Real.log t')) x t =
      t ^ (α - 1) * (α * phi (x + lam * Real.log t) +
        lam * deriv phi (x + lam * Real.log t)) := by
  have htpow : HasDerivAt (fun t' : ℝ ↦ t' ^ α) (α * t ^ (α - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have harg : HasDerivAt (fun t' ↦ x + lam * Real.log t') (lam * t⁻¹) t :=
    ((Real.hasDerivAt_log ht.ne').const_mul lam).const_add x
  have hprod := htpow.mul (hphi.hasDerivAt.comp t harg)
  rw [partialT_of_hasDerivAt (u := fun x' t' ↦ t' ^ α * phi (x' + lam * Real.log t')) hprod]
  have h1 : t ^ α * t⁻¹ = t ^ (α - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht]
    ring_nf
  calc
    α * t ^ (α - 1) * phi (x + lam * Real.log t) +
        t ^ α * (deriv phi (x + lam * Real.log t) * (lam * t⁻¹))
      = α * t ^ (α - 1) * phi (x + lam * Real.log t) +
          lam * (t ^ α * t⁻¹) * deriv phi (x + lam * Real.log t) := by ring
    _ = t ^ (α - 1) * (α * phi (x + lam * Real.log t) +
          lam * deriv phi (x + lam * Real.log t)) := by
      rw [h1]
      ring

end Papers.arxiv_2103_01666
