module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Doldo, Jamol Pender, "Queues with
   Updating Information: Finding the Amplitude of Oscillations", arXiv:2104.13350 (v1),
   https://arxiv.org/abs/2104.13350, DOI: https://doi.org/10.1142/S0218127422300063. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Two-Queue Multinomial Logit Function, Hyperbolic Derivatives, and Concavity

Formalizes the scalar two-queue multinomial logit function
$f(x) = \frac{e^{-\theta x}}{e^{-\theta x} + e^{-\theta (\rho - x)}} =
\frac{1}{1 + e^{-\theta (\rho - 2x)}}$ and its calculus, reflection symmetry, and
convexity/concavity properties from Section 2.1 of Philip Doldo and Jamol Pender,
*Queues with Updating Information: Finding the Amplitude of Oscillations* (`arXiv:2104.13350v1`):
first and second derivatives expressed both as hyperbolic functions ($\mathrm{sech}^2 = 1 / \cosh^2$
and $\tanh \cdot \mathrm{sech}^2$) and as exponential ratios, evaluations at $x = 0$ and
$x = \rho / 2$, reflection symmetry $f(\rho - x) = 1 - f(x)$, strict concavity on
$(-\infty, \rho / 2]$, strict convexity on $[\rho / 2, \infty)$, and first-order tangent-line upper
bounds on $[0, \rho / 2]$.

## Main declarations

- Scalar two-queue logit map and symmetry: `Papers.arxiv_2104_13350.twoQueueLogit`,
  `Papers.arxiv_2104_13350.twoQueueLogit_eq_inv_one_add`,
  `Papers.arxiv_2104_13350.twoQueueLogit_sub_symm`,
  `Papers.arxiv_2104_13350.twoQueueLogit_zero`,
  `Papers.arxiv_2104_13350.twoQueueLogit_half_rho`.
- First and second derivatives: `Papers.arxiv_2104_13350.twoQueueLogitDeriv`,
  `Papers.arxiv_2104_13350.twoQueueLogitSecondDeriv`,
  `Papers.arxiv_2104_13350.hasDerivAt_twoQueueLogit`,
  `Papers.arxiv_2104_13350.deriv_twoQueueLogit`,
  `Papers.arxiv_2104_13350.twoQueueLogitDeriv_eq_exp`,
  `Papers.arxiv_2104_13350.twoQueueLogitDeriv_zero`,
  `Papers.arxiv_2104_13350.twoQueueLogitDeriv_half_rho`,
  `Papers.arxiv_2104_13350.hasDerivAt_twoQueueLogitDeriv`,
  `Papers.arxiv_2104_13350.deriv_twoQueueLogitDeriv`,
  `Papers.arxiv_2104_13350.iteratedDeriv_two_twoQueueLogit`,
  `Papers.arxiv_2104_13350.twoQueueLogitSecondDeriv_eq_exp`,
  `Papers.arxiv_2104_13350.twoQueueLogitSecondDeriv_zero`,
  `Papers.arxiv_2104_13350.twoQueueLogitSecondDeriv_half_rho`,
  `Papers.arxiv_2104_13350.twoQueueLogitSecondDeriv_zero_neg`.
- Concavity, convexity, and tangent bounds:
  `Papers.arxiv_2104_13350.twoQueueLogitSecondDeriv_neg`,
  `Papers.arxiv_2104_13350.twoQueueLogitSecondDeriv_pos`,
  `Papers.arxiv_2104_13350.twoQueueLogitSecondDeriv_eq_zero_iff`,
  `Papers.arxiv_2104_13350.strictConcaveOn_twoQueueLogit_Iic`,
  `Papers.arxiv_2104_13350.strictConvexOn_twoQueueLogit_Ici`,
  `Papers.arxiv_2104_13350.twoQueueLogit_lt_linear_of_pos_le_half_rho`,
  `Papers.arxiv_2104_13350.twoQueueLogit_le_linear_of_le_half_rho`.

## Source correspondence

`deterministic_update_system.tex`, Section 2.1:
- Multinomial logit function $f$ and derivative evaluations at $L, 0, \rho / 2$ (lines 326–340).
- Inflection point, concavity/convexity split across $\rho / 2$, and tangent inequality $f(L) \le
  f(0) + f'(0)L$ (lines 475–485).

## Formalization Notes

None.
-/

public section

open Real Set

namespace Papers.arxiv_2104_13350

/-- Two-queue multinomial logit function
$f(x) = \frac{e^{-\theta x}}{e^{-\theta x} + e^{-\theta (\rho - x)}}$. -/
noncomputable def twoQueueLogit (θ ρ x : ℝ) : ℝ :=
  Real.exp (-θ * x) / (Real.exp (-θ * x) + Real.exp (-θ * (ρ - x)))

/-- Definitional expansion of `twoQueueLogit`. -/
lemma twoQueueLogit_def (θ ρ x : ℝ) :
    twoQueueLogit θ ρ x =
      Real.exp (-θ * x) / (Real.exp (-θ * x) + Real.exp (-θ * (ρ - x))) := by rfl

/-- Equivalent single-exponential expression $f(x) = \frac{1}{1 + e^{-\theta (\rho - 2x)}}$. -/
@[grind =]
theorem twoQueueLogit_eq_inv_one_add (θ ρ x : ℝ) :
    twoQueueLogit θ ρ x = 1 / (1 + Real.exp (-θ * (ρ - 2 * x))) := by
  rw [twoQueueLogit_def]
  have hexp : Real.exp (-θ * (ρ - x)) = Real.exp (-θ * x) * Real.exp (-θ * (ρ - 2 * x)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, ← mul_one (Real.exp (-θ * x)), mul_assoc, one_mul, ← mul_add]
  exact mul_div_mul_left 1 (1 + Real.exp (-θ * (ρ - 2 * x))) (Real.exp_ne_zero _)

/-- Reflection symmetry of the two-queue multinomial logit weight across $\rho / 2$:
$f(\rho - x) = 1 - f(x)$. -/
theorem twoQueueLogit_sub_symm (θ ρ x : ℝ) :
    twoQueueLogit θ ρ (ρ - x) = 1 - twoQueueLogit θ ρ x := by
  rw [twoQueueLogit_def, twoQueueLogit_def]
  have hsub : ρ - (ρ - x) = x := by ring
  rw [hsub]
  have hden : Real.exp (-θ * x) + Real.exp (-θ * (ρ - x)) ≠ 0 := by positivity
  have hden' : Real.exp (-θ * (ρ - x)) + Real.exp (-θ * x) ≠ 0 := by positivity
  field_simp [hden, hden']
  ring

/-- Pointwise evaluation $f(0) = \frac{1}{1 + e^{-\theta\rho}}$. -/
@[simp, grind =]
theorem twoQueueLogit_zero (θ ρ : ℝ) :
    twoQueueLogit θ ρ 0 = 1 / (1 + Real.exp (-θ * ρ)) := by
  simp [twoQueueLogit_eq_inv_one_add]

/-- Pointwise evaluation $f(\rho / 2) = 1 / 2$. -/
@[simp, grind =]
theorem twoQueueLogit_half_rho (θ ρ : ℝ) :
    twoQueueLogit θ ρ (ρ / 2) = 1 / 2 := by
  rw [twoQueueLogit_eq_inv_one_add]
  have harg : -θ * (ρ - 2 * (ρ / 2)) = 0 := by ring
  rw [harg, Real.exp_zero]; norm_num

/-- First derivative $f'(x) = -\frac{\theta}{2} \cosh^{-2}(\theta x - \theta \frac{\rho}{2})$. -/
noncomputable def twoQueueLogitDeriv (θ ρ x : ℝ) : ℝ :=
  -(θ / 2) * (Real.cosh (θ * x - θ * (ρ / 2)))⁻¹ ^ 2

/-- Definitional expansion of `twoQueueLogitDeriv`. -/
lemma twoQueueLogitDeriv_def (θ ρ x : ℝ) :
    twoQueueLogitDeriv θ ρ x = -(θ / 2) * (Real.cosh (θ * x - θ * (ρ / 2)))⁻¹ ^ 2 := by rfl

/-- Second derivative
$f''(x) = \theta^2 \tanh(\theta x - \theta \frac{\rho}{2})
\cosh^{-2}(\theta x - \theta \frac{\rho}{2})$. -/
noncomputable def twoQueueLogitSecondDeriv (θ ρ x : ℝ) : ℝ :=
  θ ^ 2 * Real.tanh (θ * x - θ * (ρ / 2)) * (Real.cosh (θ * x - θ * (ρ / 2)))⁻¹ ^ 2

/-- Definitional expansion of `twoQueueLogitSecondDeriv`. -/
lemma twoQueueLogitSecondDeriv_def (θ ρ x : ℝ) :
    twoQueueLogitSecondDeriv θ ρ x =
      θ ^ 2 * Real.tanh (θ * x - θ * (ρ / 2)) * (Real.cosh (θ * x - θ * (ρ / 2)))⁻¹ ^ 2 := by rfl

private lemma deriv_exp_eq_sechSq (θ u : ℝ) :
    -2 * θ * Real.exp (-u) / (1 + Real.exp (-u)) ^ 2 =
      -(θ / 2) * (Real.cosh (-u / 2))⁻¹ ^ 2 := by
  have hcosh : Real.cosh (-u / 2) = (Real.exp (-u / 2) + Real.exp (u / 2)) / 2 := by
    rw [Real.cosh_eq]; congr 2; ring_nf
  have hcosh_pos : Real.cosh (-u / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have he_inv : Real.exp (u / 2) * Real.exp (-u / 2) = 1 := by
    rw [← Real.exp_add, show u / 2 + -u / 2 = 0 by ring, Real.exp_zero]
  have he_sq : Real.exp (-u / 2) ^ 2 = Real.exp (-u) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h1 : 1 + Real.exp (-u) = 2 * Real.exp (-u / 2) * Real.cosh (-u / 2) := by
    rw [hcosh]
    calc 1 + Real.exp (-u)
      _ = Real.exp (u / 2) * Real.exp (-u / 2) + Real.exp (-u / 2) ^ 2 := by
          rw [he_inv, he_sq]
      _ = 2 * Real.exp (-u / 2) * ((Real.exp (-u / 2) + Real.exp (u / 2)) / 2) := by ring
  rw [h1, mul_pow, mul_pow, inv_pow, ← he_sq]
  have he_ne : Real.exp (-u) ≠ 0 := Real.exp_ne_zero _
  field_simp [hcosh_pos, he_ne]

/-- Exact first derivative `HasDerivAt (twoQueueLogit θ ρ) (twoQueueLogitDeriv θ ρ x) x`. -/
theorem hasDerivAt_twoQueueLogit (θ ρ x : ℝ) :
    HasDerivAt (twoQueueLogit θ ρ) (twoQueueLogitDeriv θ ρ x) x := by
  have heq : twoQueueLogit θ ρ = fun y ↦ (1 + Real.exp (-θ * (ρ - 2 * y)))⁻¹ := by
    ext y; rw [twoQueueLogit_eq_inv_one_add, one_div]
  rw [heq]
  have hin : HasDerivAt (fun y : ℝ ↦ -θ * (ρ - 2 * y)) (2 * θ) x := by
    have hd : HasDerivAt (fun y : ℝ ↦ ρ - 2 * y) (-2) x := by
      simpa using ((hasDerivAt_const x ρ).fun_sub ((hasDerivAt_id x).const_mul 2))
    simpa [mul_comm] using hd.const_mul (-θ)
  have hden : HasDerivAt (fun y : ℝ ↦ 1 + Real.exp (-θ * (ρ - 2 * y)))
      (Real.exp (-θ * (ρ - 2 * x)) * (2 * θ)) x := by
    simpa using hin.exp.const_add 1
  have hden_ne : 1 + Real.exp (-θ * (ρ - 2 * x)) ≠ 0 := by positivity
  convert hden.inv hden_ne using 1
  rw [twoQueueLogitDeriv_def]
  have hu : -θ * (ρ - 2 * x) = -(θ * ρ - 2 * θ * x) := by ring
  have hv : θ * x - θ * (ρ / 2) = -(θ * ρ - 2 * θ * x) / 2 := by ring
  rw [hu, hv, ← deriv_exp_eq_sechSq θ (θ * ρ - 2 * θ * x)]
  ring

/-- Pointwise `deriv` evaluation for `twoQueueLogit`. -/
@[simp, grind =]
theorem deriv_twoQueueLogit (θ ρ x : ℝ) :
    deriv (twoQueueLogit θ ρ) x = twoQueueLogitDeriv θ ρ x :=
  (hasDerivAt_twoQueueLogit θ ρ x).deriv

/-- Exponential-ratio formula for `twoQueueLogitDeriv`. -/
theorem twoQueueLogitDeriv_eq_exp (θ ρ x : ℝ) :
    twoQueueLogitDeriv θ ρ x =
      -2 * θ * Real.exp (-θ * (ρ - 2 * x)) / (1 + Real.exp (-θ * (ρ - 2 * x))) ^ 2 := by
  rw [twoQueueLogitDeriv_def]
  have hu : -θ * (ρ - 2 * x) = -(θ * ρ - 2 * θ * x) := by ring
  have hv : θ * x - θ * (ρ / 2) = -(θ * ρ - 2 * θ * x) / 2 := by ring
  rw [hu, hv, deriv_exp_eq_sechSq]

/-- Evaluation $f'(0) = -\frac{\theta}{2} \cosh^{-2}(-\rho\theta / 2)$. -/
@[simp, grind =]
theorem twoQueueLogitDeriv_zero (θ ρ : ℝ) :
    twoQueueLogitDeriv θ ρ 0 = -(θ / 2) * (Real.cosh (-(ρ * θ / 2)))⁻¹ ^ 2 := by
  rw [twoQueueLogitDeriv_def]
  congr 2; ring_nf

/-- Evaluation $f'(\rho / 2) = -\theta / 2$. -/
@[simp, grind =]
theorem twoQueueLogitDeriv_half_rho (θ ρ : ℝ) :
    twoQueueLogitDeriv θ ρ (ρ / 2) = -(θ / 2) := by
  rw [twoQueueLogitDeriv_def, show θ * (ρ / 2) - θ * (ρ / 2) = 0 by ring, Real.cosh_zero]
  norm_num

/-- Exact second derivative
`HasDerivAt (twoQueueLogitDeriv θ ρ) (twoQueueLogitSecondDeriv θ ρ x) x`. -/
theorem hasDerivAt_twoQueueLogitDeriv (θ ρ x : ℝ) :
    HasDerivAt (twoQueueLogitDeriv θ ρ) (twoQueueLogitSecondDeriv θ ρ x) x := by
  have heq : twoQueueLogitDeriv θ ρ =
      fun y ↦ -(θ / 2) * ((Real.cosh (θ * y - θ * (ρ / 2)))⁻¹ ^ 2) := rfl
  rw [heq]
  have hin : HasDerivAt (fun y : ℝ ↦ θ * y - θ * (ρ / 2)) θ x := by
    simpa [mul_one] using ((hasDerivAt_id x).const_mul θ).sub_const (θ * (ρ / 2))
  have hcosh_d : HasDerivAt (fun y : ℝ ↦ Real.cosh (θ * y - θ * (ρ / 2)))
      (Real.sinh (θ * x - θ * (ρ / 2)) * θ) x :=
    (Real.hasDerivAt_cosh _).comp x hin
  have hinv := hcosh_d.inv (Real.cosh_pos _).ne'
  have hsq := hinv.pow 2
  convert hsq.const_mul (-(θ / 2)) using 1
  rw [twoQueueLogitSecondDeriv_def, Real.tanh_eq_sinh_div_cosh]
  have hne : Real.cosh (θ * x - θ * (ρ / 2)) ≠ 0 := (Real.cosh_pos _).ne'
  dsimp only [Pi.inv_apply]
  simp only [Nat.add_one_sub_one, pow_one]
  field_simp [hne]
  ring

/-- Pointwise `deriv` evaluation for `twoQueueLogitDeriv`. -/
@[simp, grind =]
theorem deriv_twoQueueLogitDeriv (θ ρ x : ℝ) :
    deriv (twoQueueLogitDeriv θ ρ) x = twoQueueLogitSecondDeriv θ ρ x :=
  (hasDerivAt_twoQueueLogitDeriv θ ρ x).deriv

/-- Second iterated derivative `(deriv^[2] (twoQueueLogit θ ρ)) x` equals
`twoQueueLogitSecondDeriv θ ρ x`. -/
@[simp, grind =]
theorem iteratedDeriv_two_twoQueueLogit (θ ρ x : ℝ) :
    (deriv^[2] (twoQueueLogit θ ρ)) x = twoQueueLogitSecondDeriv θ ρ x := by
  have hd : deriv (twoQueueLogit θ ρ) = twoQueueLogitDeriv θ ρ :=
    funext (deriv_twoQueueLogit θ ρ)
  simp [Function.iterate_succ_apply', hd]

/-- Exponential-ratio formula for `twoQueueLogitSecondDeriv`. -/
theorem twoQueueLogitSecondDeriv_eq_exp (θ ρ x : ℝ) :
    twoQueueLogitSecondDeriv θ ρ x =
      8 * θ ^ 2 * Real.exp (-2 * θ * (ρ - 2 * x)) / (1 + Real.exp (-θ * (ρ - 2 * x))) ^ 3 -
        4 * θ ^ 2 * Real.exp (-θ * (ρ - 2 * x)) / (1 + Real.exp (-θ * (ρ - 2 * x))) ^ 2 := by
  set u := θ * x - θ * (ρ / 2)
  have harg : -θ * (ρ - 2 * x) = 2 * u := by dsimp [u]; ring
  have h2arg : -2 * θ * (ρ - 2 * x) = 4 * u := by dsimp [u]; ring
  have htanh : Real.tanh u = (Real.exp u - Real.exp (-u)) / (Real.exp u + Real.exp (-u)) :=
    Real.tanh_eq u
  have hcosh : Real.cosh u = (Real.exp u + Real.exp (-u)) / 2 := Real.cosh_eq u
  have he_sq : Real.exp (2 * u) = Real.exp u * Real.exp u := by rw [← Real.exp_add]; ring_nf
  have he_4 : Real.exp (4 * u) = Real.exp u ^ 4 := by rw [← Real.exp_nat_mul]; ring_nf
  have he_inv : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  rw [twoQueueLogitSecondDeriv_def, show θ * x - θ * (ρ / 2) = u from rfl, harg, h2arg,
    htanh, hcosh, he_4, he_sq]
  have hden : Real.exp u + Real.exp (-u) ≠ 0 := by positivity
  have h1e : 1 + Real.exp u * Real.exp u = Real.exp u * (Real.exp u + Real.exp (-u)) := by
    calc 1 + Real.exp u * Real.exp u
      _ = Real.exp u * Real.exp (-u) + Real.exp u * Real.exp u := by rw [he_inv]
      _ = Real.exp u * (Real.exp u + Real.exp (-u)) := by ring
  rw [h1e]
  field_simp [hden, Real.exp_ne_zero u]
  ring

/-- Evaluation $f''(0) = \theta^2 \tanh(-\theta\rho/2) \cosh^{-2}(-\theta\rho/2)$. -/
@[simp, grind =]
theorem twoQueueLogitSecondDeriv_zero (θ ρ : ℝ) :
    twoQueueLogitSecondDeriv θ ρ 0 =
      θ ^ 2 * Real.tanh (-(θ * ρ / 2)) * (Real.cosh (-(θ * ρ / 2)))⁻¹ ^ 2 := by
  rw [twoQueueLogitSecondDeriv_def]
  congr 3 <;> ring_nf

/-- Evaluation $f''(\rho / 2) = 0$. -/
@[simp, grind =]
theorem twoQueueLogitSecondDeriv_half_rho (θ ρ : ℝ) :
    twoQueueLogitSecondDeriv θ ρ (ρ / 2) = 0 := by
  rw [twoQueueLogitSecondDeriv_def, show θ * (ρ / 2) - θ * (ρ / 2) = 0 by ring, Real.tanh_zero]
  ring

/-- For $\theta > 0$ and $x < \rho / 2$, $f''(x) < 0$. -/
theorem twoQueueLogitSecondDeriv_neg {θ ρ x : ℝ} (hθ : 0 < θ) (hx : x < ρ / 2) :
    twoQueueLogitSecondDeriv θ ρ x < 0 := by
  rw [twoQueueLogitSecondDeriv_def]
  have harg : θ * x - θ * (ρ / 2) < 0 := by nlinarith
  have htanh : Real.tanh (θ * x - θ * (ρ / 2)) < 0 := Real.tanh_neg_iff.mpr harg
  have hsq : 0 < (Real.cosh (θ * x - θ * (ρ / 2)))⁻¹ ^ 2 :=
    sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos _))
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hθ) htanh) hsq

/-- Whenever $\rho > 0$ and $\theta > 0$, we have $f''(0) < 0$. -/
theorem twoQueueLogitSecondDeriv_zero_neg {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) :
    twoQueueLogitSecondDeriv θ ρ 0 < 0 :=
  twoQueueLogitSecondDeriv_neg hθ (half_pos hρ)

/-- For $\theta > 0$ and $\rho / 2 < x$, $f''(x) > 0$. -/
theorem twoQueueLogitSecondDeriv_pos {θ ρ x : ℝ} (hθ : 0 < θ) (hx : ρ / 2 < x) :
    0 < twoQueueLogitSecondDeriv θ ρ x := by
  rw [twoQueueLogitSecondDeriv_def]
  have harg : 0 < θ * x - θ * (ρ / 2) := by nlinarith
  have htanh : 0 < Real.tanh (θ * x - θ * (ρ / 2)) := by
    rw [← Real.tanh_zero]; exact Real.tanh_strictMono harg
  have hsq : 0 < (Real.cosh (θ * x - θ * (ρ / 2)))⁻¹ ^ 2 :=
    sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos _))
  positivity

/-- For $\theta \neq 0$, $f''(x) = 0 \iff x = \rho / 2$. -/
theorem twoQueueLogitSecondDeriv_eq_zero_iff {θ ρ x : ℝ} (hθ : θ ≠ 0) :
    twoQueueLogitSecondDeriv θ ρ x = 0 ↔ x = ρ / 2 := by
  rw [twoQueueLogitSecondDeriv_def]
  have hcosh_ne : (Real.cosh (θ * x - θ * (ρ / 2)))⁻¹ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (inv_ne_zero (Real.cosh_pos _).ne')
  rw [mul_eq_zero, or_iff_left hcosh_ne, mul_eq_zero, or_iff_right (pow_ne_zero 2 hθ),
    ← Real.tanh_zero, Real.tanh_strictMono.injective.eq_iff]
  constructor <;> intro h
  · linarith [mul_left_cancel₀ hθ (show θ * x = θ * (ρ / 2) by linarith)]
  · subst h; ring

private lemma twoQueueLogitDeriv_strictAnti_lt {θ ρ x y : ℝ} (hθ : 0 < θ)
    (hy : y < ρ / 2) (hxy : x < y) :
    twoQueueLogitDeriv θ ρ y < twoQueueLogitDeriv θ ρ x := by
  have hcont_d : ContinuousOn (twoQueueLogitDeriv θ ρ) (Icc x y) :=
    fun z _ ↦ (hasDerivAt_twoQueueLogitDeriv θ ρ z).continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hc⟩ := exists_deriv_eq_slope (twoQueueLogitDeriv θ ρ) hxy hcont_d
    (fun z _ ↦ (hasDerivAt_twoQueueLogitDeriv θ ρ z).differentiableAt.differentiableWithinAt)
  have hneg : twoQueueLogitSecondDeriv θ ρ c < 0 :=
    twoQueueLogitSecondDeriv_neg hθ (hc_mem.2.trans hy)
  rw [(hasDerivAt_twoQueueLogitDeriv θ ρ c).deriv, eq_comm] at hc
  rw [← hc, div_lt_iff₀ (sub_pos.mpr hxy), zero_mul] at hneg
  linarith

/-- Strict concavity of `twoQueueLogit θ ρ` on $(-\infty, \rho/2]$ when $\theta > 0$. -/
theorem strictConcaveOn_twoQueueLogit_Iic {θ ρ : ℝ} (hθ : 0 < θ) :
    StrictConcaveOn ℝ (Iic (ρ / 2)) (twoQueueLogit θ ρ) := by
  have hcont : ContinuousOn (twoQueueLogit θ ρ) (Iic (ρ / 2)) :=
    fun x _ ↦ (hasDerivAt_twoQueueLogit θ ρ x).continuousAt.continuousWithinAt
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Iic _) hcont ?_
  rw [interior_Iic]
  intro x _ y hy hxy
  rw [(hasDerivAt_twoQueueLogit θ ρ x).deriv, (hasDerivAt_twoQueueLogit θ ρ y).deriv]
  exact twoQueueLogitDeriv_strictAnti_lt hθ hy hxy

/-- Strict convexity of `twoQueueLogit θ ρ` on $[\rho/2, \infty)$ when $\theta > 0$. -/
theorem strictConvexOn_twoQueueLogit_Ici {θ ρ : ℝ} (hθ : 0 < θ) :
    StrictConvexOn ℝ (Ici (ρ / 2)) (twoQueueLogit θ ρ) := by
  have hcont : ContinuousOn (twoQueueLogit θ ρ) (Ici (ρ / 2)) :=
    fun x _ ↦ (hasDerivAt_twoQueueLogit θ ρ x).continuousAt.continuousWithinAt
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici _) hcont ?_
  rw [interior_Ici]
  intro x hx y _ hxy
  rw [(hasDerivAt_twoQueueLogit θ ρ x).deriv, (hasDerivAt_twoQueueLogit θ ρ y).deriv]
  have hcont_d : ContinuousOn (twoQueueLogitDeriv θ ρ) (Icc x y) :=
    fun z _ ↦ (hasDerivAt_twoQueueLogitDeriv θ ρ z).continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hc⟩ := exists_deriv_eq_slope (twoQueueLogitDeriv θ ρ) hxy hcont_d
    (fun z _ ↦ (hasDerivAt_twoQueueLogitDeriv θ ρ z).differentiableAt.differentiableWithinAt)
  have hpos : 0 < twoQueueLogitSecondDeriv θ ρ c :=
    twoQueueLogitSecondDeriv_pos hθ (hx.trans hc_mem.1)
  rw [(hasDerivAt_twoQueueLogitDeriv θ ρ c).deriv, eq_comm] at hc
  rw [← hc, lt_div_iff₀ (sub_pos.mpr hxy), zero_mul] at hpos
  linarith

/-- Strict tangent inequality for $0 < x \le \rho / 2$: $f(x) < f(0) + f'(0) x$. -/
theorem twoQueueLogit_lt_linear_of_pos_le_half_rho {θ ρ x : ℝ} (hθ : 0 < θ) (hx0 : 0 < x)
    (hx : x ≤ ρ / 2) :
    twoQueueLogit θ ρ x < twoQueueLogit θ ρ 0 + twoQueueLogitDeriv θ ρ 0 * x := by
  have hcont : ContinuousOn (twoQueueLogit θ ρ) (Icc 0 x) :=
    fun z _ ↦ (hasDerivAt_twoQueueLogit θ ρ z).continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hc⟩ := exists_deriv_eq_slope (twoQueueLogit θ ρ) hx0 hcont
    (fun z _ ↦ (hasDerivAt_twoQueueLogit θ ρ z).differentiableAt.differentiableWithinAt)
  have hc' : twoQueueLogitDeriv θ ρ c < twoQueueLogitDeriv θ ρ 0 :=
    twoQueueLogitDeriv_strictAnti_lt hθ (hc_mem.2.trans_le hx) hc_mem.1
  rw [(hasDerivAt_twoQueueLogit θ ρ c).deriv, sub_zero, eq_div_iff hx0.ne'] at hc
  nlinarith

/-- First-order tangent upper bound on $[0, \rho/2]$: for $\theta > 0$ and $0 \le x \le \rho/2$,
$f(x) \le f(0) + f'(0) x$. -/
theorem twoQueueLogit_le_linear_of_le_half_rho {θ ρ x : ℝ} (hθ : 0 < θ)
    (hx0 : 0 ≤ x) (hx : x ≤ ρ / 2) :
    twoQueueLogit θ ρ x ≤ twoQueueLogit θ ρ 0 + twoQueueLogitDeriv θ ρ 0 * x := by
  rcases hx0.eq_or_lt with rfl | hpos
  · simp
  · exact (twoQueueLogit_lt_linear_of_pos_le_half_rho hθ hpos hx).le

end Papers.arxiv_2104_13350
