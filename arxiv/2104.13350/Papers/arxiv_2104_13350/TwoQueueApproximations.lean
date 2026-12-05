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

public import Papers.arxiv_2104_13350.TwoQueueLogit

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Closed-Form Taylor Approximations and Upper Bound for Two-Queue Oscillation Amplitude

Formalizes the closed-form first-order and second-order Taylor approximations, equilibrium Taylor
remark, and linear-approximation upper bound from Section 2.1 (`deterministic_update_system.tex`,
lines 342–486) of Philip Doldo and Jamol Pender, *Queues with Updating Information: Finding the
Amplitude of Oscillations* (`arXiv:2104.13350v1`):

1. **First-order Taylor approximation (``)**:
   `linearApproxL` and `linearApproxAmplitude`, strict denominator positivity
   `linearApproxL_denom_pos`, unique solvability of the linearized fixed-point equation around
   $L = 0$ (`linearApproxL_eq_iff`, `linearApproxAmplitude_eq_of_linearized_fixedPt`), and explicit
   closed-form evaluation.
2. **Second-order Taylor approximation (``)**:
   `quadraticApproxL` and `quadraticApproxAmplitude` (with exact second derivative $f''(0)$ in the
   quadratic discriminant) alongside `quadraticApproxLPaper` (with $f'(0)$ in the discriminant as
   printed), and exact bidirectional root equivalence `quadraticApproxL_iff_solves`.
3. **Equilibrium Taylor remark (`lines 462–470`)**:
   second-order Taylor expansion of $f$ around $x = \rho / 2$ yields only $L = \rho / 2$ (zero
   amplitude) away from criticality.
4. **Linear approximation upper bound (`lines 472–485`)**:
   positivity of every fixed-point root (`exactFixedPt_pos`), strict lower bound $L_1^* < L^*$
   whenever $L^* < \rho / 2$, and oscillation amplitude bounds $A < A_1$ and $A \le A_1$.

## Main declarations

- First-order Taylor approximation: `Papers.arxiv_2104_13350.linearApproxL`,
  `Papers.arxiv_2104_13350.linearApproxAmplitude`,
  `Papers.arxiv_2104_13350.linearApproxL_denom_pos`,
  `Papers.arxiv_2104_13350.linearApproxL_eq_iff`,
  `Papers.arxiv_2104_13350.linearApproxL_solves`,
  `Papers.arxiv_2104_13350.linearApproxAmplitude_eq`,
  `Papers.arxiv_2104_13350.linearApproxAmplitude_eq_of_linearized_fixedPt`.
- Second-order Taylor approximation: `Papers.arxiv_2104_13350.quadraticApproxL`,
  `Papers.arxiv_2104_13350.quadraticApproxAmplitude`,
  `Papers.arxiv_2104_13350.quadraticApproxLPaper`,
  `Papers.arxiv_2104_13350.quadraticApproxAmplitude_eq`,
  `Papers.arxiv_2104_13350.quadraticApproxL_solves`,
  `Papers.arxiv_2104_13350.quadraticApproxL_iff_solves`.
- Equilibrium remark and upper bound:
  `Papers.arxiv_2104_13350.equilibriumLinearSol_eq_half_rho`,
  `Papers.arxiv_2104_13350.exactFixedPt_pos`,
  `Papers.arxiv_2104_13350.linearApproxL_lt_of_exact_lt_half_rho`,
  `Papers.arxiv_2104_13350.amplitude_lt_linearApproxAmplitude`,
  `Papers.arxiv_2104_13350.amplitude_le_linearApproxAmplitude`.

## Source correspondence

`deterministic_update_system.tex`, Section 2.1, lines 342–486:
- First-order Taylor approximation (``, lines 342–388).
- Second-order Taylor approximation (``, lines 391–459).
- Equilibrium Taylor remark (lines 462–470).
- Linear approximation upper bound (lines 472–485).

## Formalization Notes

See `README.md#formalization-notes` regarding the discriminant typo ($f'(0)$ printed in place
of $f''(0)$) in `` (`deterministic_update_system.tex:400`).
-/

public section

open Real Set

namespace Papers.arxiv_2104_13350

/-! ### 1. First-Order Taylor Approximation -/

section LinearApprox

/-- First-order Taylor approximation $L_1^*$ for the two-queue steady-state minimum queue
length. -/
noncomputable def linearApproxL (lam μ θ Δ : ℝ) : ℝ :=
  let ρ := lam / μ
  (ρ - ρ * ((1 - Real.exp (-μ * Δ)) / (1 + Real.exp (-ρ * θ)))) /
    (1 + Real.exp (-μ * Δ) -
      (ρ * θ / 2) * (Real.cosh (-(ρ * θ / 2)))⁻¹ ^ 2 * (1 - Real.exp (-μ * Δ)))

/-- First-order Taylor approximation $A_1 = \frac{\rho}{2} - L_1^*$ for the two-queue oscillation
amplitude. -/
noncomputable def linearApproxAmplitude (lam μ θ Δ : ℝ) : ℝ :=
  (lam / μ) / 2 - linearApproxL lam μ θ Δ

/-- Definitional expansion of `linearApproxL`. -/
lemma linearApproxL_def (lam μ θ Δ : ℝ) :
    linearApproxL lam μ θ Δ =
      let ρ := lam / μ
      (ρ - ρ * ((1 - Real.exp (-μ * Δ)) / (1 + Real.exp (-ρ * θ)))) /
        (1 + Real.exp (-μ * Δ) -
          (ρ * θ / 2) * (Real.cosh (-(ρ * θ / 2)))⁻¹ ^ 2 * (1 - Real.exp (-μ * Δ))) := by rfl

/-- Definitional expansion of `linearApproxAmplitude`. -/
lemma linearApproxAmplitude_def (lam μ θ Δ : ℝ) :
    linearApproxAmplitude lam μ θ Δ = (lam / μ) / 2 - linearApproxL lam μ θ Δ := by rfl

private lemma mul_inv_cosh_sq_le_half {x : ℝ} (hx : 0 ≤ x) :
    x * (Real.cosh x)⁻¹ ^ 2 ≤ 1 / 2 := by
  have hsinh : x ≤ Real.sinh x := by
    have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.sinh s - s) (Real.cosh t - 1) t := fun t ↦
      (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
    have hnn : ∀ t : ℝ, 0 ≤ Real.cosh t - 1 := fun t ↦ by linarith [Real.one_le_cosh t]
    have hcont : ContinuousOn (fun s ↦ Real.sinh s - s) (Icc 0 x) :=
      (Real.continuous_sinh.sub continuous_id).continuousOn
    rcases hx.eq_or_lt with rfl | hpos
    · simp
    · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope (fun s ↦ Real.sinh s - s) hpos hcont
        (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt)
      rw [(hd c).deriv] at hc
      have hge : 0 ≤ (Real.sinh x - x - (Real.sinh 0 - 0)) / (x - 0) := by
        rw [← hc]; exact hnn c
      rw [Real.sinh_zero, sub_zero, sub_zero, div_nonneg_iff] at hge
      rcases hge with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  have hsq : 2 * x ≤ Real.cosh x ^ 2 := by
    nlinarith [sq_nonneg (x - 1), Real.cosh_sq_sub_sinh_sq x,
      show x ^ 2 ≤ Real.sinh x ^ 2 by nlinarith]
  have hpos : 0 < Real.cosh x ^ 2 := sq_pos_of_pos (Real.cosh_pos x)
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ hpos]
  linarith

/-- The denominator of `linearApproxL` is strictly positive whenever $\lambda \ge 0$, $\mu > 0$,
$\theta \ge 0$, and $\Delta > 0$ (since $\frac{\rho\theta}{2}\mathrm{sech}^2(-\frac{\rho\theta}{2})
\le \frac{1}{2} < 1$). -/
theorem linearApproxL_denom_pos {lam μ θ Δ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 < μ)
    (hθ : 0 ≤ θ) (hΔ : 0 < Δ) :
    0 < 1 + Real.exp (-μ * Δ) -
      ((lam / μ) * θ / 2) * (Real.cosh (-((lam / μ) * θ / 2)))⁻¹ ^ 2 *
        (1 - Real.exp (-μ * Δ)) := by
  have hρ : 0 ≤ lam / μ := div_nonneg hlam hμ.le
  have hx : 0 ≤ (lam / μ) * θ / 2 := by positivity
  have hsech := mul_inv_cosh_sq_le_half hx
  rw [Real.cosh_neg]
  have he_pos : 0 < Real.exp (-μ * Δ) := Real.exp_pos _
  have he_lt : Real.exp (-μ * Δ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  nlinarith

/-- Exact equivalence between `linearApproxL lam μ θ Δ` and the linearized fixed-point equation. -/
theorem linearApproxL_eq_iff {lam μ θ Δ L : ℝ} (hlam : 0 ≤ lam) (hμ : 0 < μ)
    (hθ : 0 ≤ θ) (hΔ : 0 < Δ) :
    let ρ := lam / μ
    L = linearApproxL lam μ θ Δ ↔
      ρ - L = L * Real.exp (-μ * Δ) +
        ρ * (twoQueueLogit θ ρ 0 + twoQueueLogitDeriv θ ρ 0 * L) *
          (1 - Real.exp (-μ * Δ)) := by
  intro ρ
  have hden_pos := linearApproxL_denom_pos hlam hμ hθ hΔ
  set em : ℝ := Real.exp (-μ * Δ)
  set eθ : ℝ := Real.exp (-ρ * θ)
  set c2 : ℝ := (Real.cosh (-(ρ * θ / 2)))⁻¹ ^ 2
  set den : ℝ := 1 + em - (ρ * θ / 2) * c2 * (1 - em)
  have hden_ne : den ≠ 0 := hden_pos.ne'
  have he_ne : 1 + eθ ≠ 0 := by dsimp [eθ]; positivity
  have hf0 : twoQueueLogit θ ρ 0 = 1 / (1 + eθ) := by
    rw [twoQueueLogit_zero, show -θ * ρ = -ρ * θ by ring]
  have hfd0 : twoQueueLogitDeriv θ ρ 0 = -(θ / 2) * c2 := twoQueueLogitDeriv_zero θ ρ
  have hlin_def : linearApproxL lam μ θ Δ = (ρ - ρ * ((1 - em) / (1 + eθ))) / den := rfl
  rw [hf0, hfd0, hlin_def, eq_div_iff hden_ne]
  have hscale : L * den = ρ - ρ * ((1 - em) / (1 + eθ)) ↔
      (1 + eθ) * (L * den) = (1 + eθ) * (ρ - ρ * ((1 - em) / (1 + eθ))) :=
    (mul_right_inj' he_ne).symm
  have hscale2 : (ρ - L = L * em + ρ * (1 / (1 + eθ) + -(θ / 2) * c2 * L) * (1 - em)) ↔
      (1 + eθ) * (ρ - L) =
        (1 + eθ) * (L * em + ρ * (1 / (1 + eθ) + -(θ / 2) * c2 * L) * (1 - em)) :=
    (mul_right_inj' he_ne).symm
  rw [hscale, hscale2]
  have hid1 : (1 + eθ) * (ρ - ρ * ((1 - em) / (1 + eθ))) = (1 + eθ) * ρ - ρ * (1 - em) := by
    field_simp [he_ne]
  have hid2 : (1 + eθ) * (L * em + ρ * (1 / (1 + eθ) + -(θ / 2) * c2 * L) * (1 - em)) =
      (1 + eθ) * (L * em - ρ * (θ / 2) * c2 * L * (1 - em)) + ρ * (1 - em) := by
    field_simp [he_ne]; ring
  rw [hid1, hid2]
  dsimp only [den]
  constructor <;> intro h <;> linear_combination -h

/-- The first-order Taylor approximation `linearApproxL` solves the linearized fixed-point
equation $\rho - L_1^* = L_1^* e^{-\mu\Delta} + \rho(f(0) + f'(0)L_1^*)(1 - e^{-\mu\Delta})$. -/
theorem linearApproxL_solves {lam μ θ Δ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 < μ)
    (hθ : 0 ≤ θ) (hΔ : 0 < Δ) :
    let ρ := lam / μ
    let L₁ := linearApproxL lam μ θ Δ
    ρ - L₁ = L₁ * Real.exp (-μ * Δ) +
      ρ * (twoQueueLogit θ ρ 0 + twoQueueLogitDeriv θ ρ 0 * L₁) *
        (1 - Real.exp (-μ * Δ)) :=
  (linearApproxL_eq_iff hlam hμ hθ hΔ).mp rfl

/-- Closed-form expression for the first-order Taylor amplitude approximation
`linearApproxAmplitude`. -/
theorem linearApproxAmplitude_eq (lam μ θ Δ : ℝ) :
    let ρ := lam / μ
    linearApproxAmplitude lam μ θ Δ =
      ρ / 2 - (ρ - ρ * ((1 - Real.exp (-μ * Δ)) / (1 + Real.exp (-ρ * θ)))) /
        (1 + Real.exp (-μ * Δ) -
          (ρ * θ / 2) * (Real.cosh (-(ρ * θ / 2)))⁻¹ ^ 2 *
            (1 - Real.exp (-μ * Δ))) := by rfl

/-- Direct derivation of the closed-form first-order Taylor amplitude formula from the linearized
fixed-point equation $\rho - L = L e^{-\mu\Delta} + \rho (f(0) + f'(0) L)(1 - e^{-\mu\Delta})$
expressed using `deriv (twoQueueLogit θ (lam / μ)) 0`. -/
theorem linearApproxAmplitude_eq_of_linearized_fixedPt {lam μ θ Δ L : ℝ}
    (hlam : 0 ≤ lam) (hμ : 0 < μ) (hθ : 0 ≤ θ) (hΔ : 0 < Δ)
    (hsol : (lam / μ) - L = L * Real.exp (-μ * Δ) +
      (lam / μ) * (twoQueueLogit θ (lam / μ) 0 +
        deriv (twoQueueLogit θ (lam / μ)) 0 * L) * (1 - Real.exp (-μ * Δ))) :
    (lam / μ) / 2 - L = linearApproxAmplitude lam μ θ Δ ∧
      (lam / μ) / 2 - L =
        (lam / μ) / 2 - ((lam / μ) - (lam / μ) *
          ((1 - Real.exp (-μ * Δ)) / (1 + Real.exp (-(lam / μ) * θ)))) /
          (1 + Real.exp (-μ * Δ) -
            ((lam / μ) * θ / 2) * (Real.cosh (-((lam / μ) * θ / 2)))⁻¹ ^ 2 *
              (1 - Real.exp (-μ * Δ))) := by
  rw [deriv_twoQueueLogit] at hsol
  have hL : L = linearApproxL lam μ θ Δ := (linearApproxL_eq_iff hlam hμ hθ hΔ).mpr hsol
  rw [hL, ← linearApproxAmplitude_def]
  exact ⟨rfl, linearApproxAmplitude_eq lam μ θ Δ⟩

end LinearApprox

/-! ### 2. Second-Order Taylor Approximation -/

section QuadraticApprox

/-- Repaired second-order Taylor approximation $L^*$ for the minimum queue length using the exact
second derivative $f''(0)$ in the discriminant. -/
noncomputable def quadraticApproxL (lam μ θ Δ : ℝ) (sgn : ℝ := 1) : ℝ :=
  let ρ := lam / μ
  let f₀ := twoQueueLogit θ ρ 0
  let f'₀ := twoQueueLogitDeriv θ ρ 0
  let f''₀ := twoQueueLogitSecondDeriv θ ρ 0
  let em := Real.exp (-μ * Δ)
  let B := 1 + em + ρ * f'₀ * (1 - em)
  let disc := B ^ 2 - 2 * ρ ^ 2 * f''₀ * (1 - em) * (f₀ * (1 - em) - 1)
  (-B + sgn * Real.sqrt disc) / (ρ * f''₀ * (1 - em))

/-- Repaired second-order Taylor approximation for the oscillation amplitude,
$\mathrm{Amplitude} = \rho / 2 - L^*$. -/
noncomputable def quadraticApproxAmplitude (lam μ θ Δ : ℝ) (sgn : ℝ := 1) : ℝ :=
  (lam / μ) / 2 - quadraticApproxL lam μ θ Δ sgn

/-- Literal printed quadratic-formula expression for $L^*$ with $f'(0)$ in place of $f''(0)$ under
the square root. -/
noncomputable def quadraticApproxLPaper (lam μ θ Δ : ℝ) (sgn : ℝ := 1) : ℝ :=
  let ρ := lam / μ
  let f₀ := twoQueueLogit θ ρ 0
  let f'₀ := twoQueueLogitDeriv θ ρ 0
  let f''₀ := twoQueueLogitSecondDeriv θ ρ 0
  let em := Real.exp (-μ * Δ)
  let B := 1 + em + ρ * f'₀ * (1 - em)
  let disc := B ^ 2 - 2 * ρ ^ 2 * f'₀ * (1 - em) * (f₀ * (1 - em) - 1)
  (-B + sgn * Real.sqrt disc) / (ρ * f''₀ * (1 - em))

/-- Definitional expansion of `quadraticApproxL`. -/
lemma quadraticApproxL_def (lam μ θ Δ : ℝ) (sgn : ℝ) :
    quadraticApproxL lam μ θ Δ sgn =
      let ρ := lam / μ; let f₀ := twoQueueLogit θ ρ 0
      let f'₀ := twoQueueLogitDeriv θ ρ 0; let f''₀ := twoQueueLogitSecondDeriv θ ρ 0
      let em := Real.exp (-μ * Δ); let B := 1 + em + ρ * f'₀ * (1 - em)
      let disc := B ^ 2 - 2 * ρ ^ 2 * f''₀ * (1 - em) * (f₀ * (1 - em) - 1)
      (-B + sgn * Real.sqrt disc) / (ρ * f''₀ * (1 - em)) := by rfl

/-- Definitional expansion of `quadraticApproxAmplitude`. -/
lemma quadraticApproxAmplitude_def (lam μ θ Δ : ℝ) (sgn : ℝ) :
    quadraticApproxAmplitude lam μ θ Δ sgn =
      (lam / μ) / 2 - quadraticApproxL lam μ θ Δ sgn := by rfl

/-- Definitional expansion of `quadraticApproxLPaper`. -/
lemma quadraticApproxLPaper_def (lam μ θ Δ : ℝ) (sgn : ℝ) :
    quadraticApproxLPaper lam μ θ Δ sgn =
      let ρ := lam / μ; let f₀ := twoQueueLogit θ ρ 0
      let f'₀ := twoQueueLogitDeriv θ ρ 0; let f''₀ := twoQueueLogitSecondDeriv θ ρ 0
      let em := Real.exp (-μ * Δ); let B := 1 + em + ρ * f'₀ * (1 - em)
      let disc := B ^ 2 - 2 * ρ ^ 2 * f'₀ * (1 - em) * (f₀ * (1 - em) - 1)
      (-B + sgn * Real.sqrt disc) / (ρ * f''₀ * (1 - em)) := by rfl

/-- Closed-form expression for the repaired second-order Taylor amplitude approximation
`quadraticApproxAmplitude`. -/
theorem quadraticApproxAmplitude_eq (lam μ θ Δ sgn : ℝ) :
    let ρ := lam / μ; let f₀ := twoQueueLogit θ ρ 0
    let f'₀ := twoQueueLogitDeriv θ ρ 0; let f''₀ := twoQueueLogitSecondDeriv θ ρ 0
    let em := Real.exp (-μ * Δ); let B := 1 + em + ρ * f'₀ * (1 - em)
    let disc := B ^ 2 - 2 * ρ ^ 2 * f''₀ * (1 - em) * (f₀ * (1 - em) - 1)
    quadraticApproxAmplitude lam μ θ Δ sgn =
      ρ / 2 - (-B + sgn * Real.sqrt disc) / (ρ * f''₀ * (1 - em)) := by rfl

/-- Whenever the discriminant is nonnegative and $\lambda, \mu, \theta, \Delta > 0$, the quadratic
formula `quadraticApproxL` (`sgn = ±1`) solves the second-order Taylor fixed-point equation. -/
theorem quadraticApproxL_solves {lam μ θ Δ sgn : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    (hθ : 0 < θ) (hΔ : 0 < Δ) (hsgn : sgn = 1 ∨ sgn = -1)
    (hdisc : 0 ≤
      (1 + Real.exp (-μ * Δ) + (lam / μ) * twoQueueLogitDeriv θ (lam / μ) 0 *
        (1 - Real.exp (-μ * Δ))) ^ 2 -
        2 * (lam / μ) ^ 2 * twoQueueLogitSecondDeriv θ (lam / μ) 0 *
          (1 - Real.exp (-μ * Δ)) *
          (twoQueueLogit θ (lam / μ) 0 * (1 - Real.exp (-μ * Δ)) - 1)) :
    let ρ := lam / μ
    let L := quadraticApproxL lam μ θ Δ sgn
    ρ - L = L * Real.exp (-μ * Δ) +
      ρ * (twoQueueLogit θ ρ 0 + twoQueueLogitDeriv θ ρ 0 * L +
        (twoQueueLogitSecondDeriv θ ρ 0 / 2) * L ^ 2) * (1 - Real.exp (-μ * Δ)) := by
  intro ρ L
  have hρ : 0 < ρ := div_pos hlam hμ
  have hf'' : twoQueueLogitSecondDeriv θ ρ 0 ≠ 0 :=
    (twoQueueLogitSecondDeriv_zero_neg hρ hθ).ne
  have hem : 1 - Real.exp (-μ * Δ) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))).ne'
  set f₀ := twoQueueLogit θ ρ 0
  set f'₀ := twoQueueLogitDeriv θ ρ 0
  set f''₀ := twoQueueLogitSecondDeriv θ ρ 0
  set em := Real.exp (-μ * Δ)
  set A : ℝ := ρ * f''₀ * (1 - em)
  set B : ℝ := 1 + em + ρ * f'₀ * (1 - em)
  set disc : ℝ := B ^ 2 - 2 * ρ ^ 2 * f''₀ * (1 - em) * (f₀ * (1 - em) - 1)
  have hA_ne : A ≠ 0 := mul_ne_zero (mul_ne_zero hρ.ne' hf'') hem
  have hsqrt : (sgn * Real.sqrt disc) ^ 2 = disc := by
    rw [mul_pow, Real.sq_sqrt hdisc]
    rcases hsgn with rfl | rfl <;> simp
  have hL : L = (-B + sgn * Real.sqrt disc) / A := rfl
  have hL_mul : A * L + B = sgn * Real.sqrt disc := by
    rw [hL, mul_div_cancel₀ _ hA_ne]; ring
  have hquad_scaled :
      (2 * A) * (ρ * (f''₀ / 2) * (1 - em) * L ^ 2 + B * L + (ρ * f₀ * (1 - em) - ρ)) = 0 := by
    calc (2 * A) * (ρ * (f''₀ / 2) * (1 - em) * L ^ 2 + B * L + (ρ * f₀ * (1 - em) - ρ))
      _ = (A * L + B) ^ 2 - disc := by dsimp [A, disc]; ring
      _ = (sgn * Real.sqrt disc) ^ 2 - disc := by rw [hL_mul]
      _ = 0 := sub_eq_zero.mpr hsqrt
  have hquad_L : ρ * (f''₀ / 2) * (1 - em) * L ^ 2 + B * L + (ρ * f₀ * (1 - em) - ρ) = 0 :=
    (mul_eq_zero.mp hquad_scaled).resolve_left (mul_ne_zero two_ne_zero hA_ne)
  change ρ - L = L * em + ρ * (f₀ + f'₀ * L + f''₀ / 2 * L ^ 2) * (1 - em)
  linear_combination -hquad_L

/-- Complete root characterization for the second-order Taylor fixed-point equation around $0$
(expressed via `deriv` and `deriv^[2]` of `twoQueueLogit`): when $\lambda, \mu, \theta, \Delta > 0$
and the repaired discriminant is nonnegative, the real solutions are precisely
`quadraticApproxL lam μ θ Δ 1` and `quadraticApproxL lam μ θ Δ (-1)`. -/
theorem quadraticApproxL_iff_solves {lam μ θ Δ L : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    (hθ : 0 < θ) (hΔ : 0 < Δ)
    (hdisc : 0 ≤
      (1 + Real.exp (-μ * Δ) + (lam / μ) * twoQueueLogitDeriv θ (lam / μ) 0 *
        (1 - Real.exp (-μ * Δ))) ^ 2 -
        2 * (lam / μ) ^ 2 * twoQueueLogitSecondDeriv θ (lam / μ) 0 *
          (1 - Real.exp (-μ * Δ)) *
          (twoQueueLogit θ (lam / μ) 0 * (1 - Real.exp (-μ * Δ)) - 1)) :
    let ρ := lam / μ
    (ρ - L = L * Real.exp (-μ * Δ) +
      ρ * (twoQueueLogit θ ρ 0 + deriv (twoQueueLogit θ ρ) 0 * L +
        ((deriv^[2] (twoQueueLogit θ ρ)) 0 / 2) * L ^ 2) * (1 - Real.exp (-μ * Δ))) ↔
      (L = quadraticApproxL lam μ θ Δ 1 ∨ L = quadraticApproxL lam μ θ Δ (-1)) := by
  intro ρ
  rw [deriv_twoQueueLogit, iteratedDeriv_two_twoQueueLogit]
  constructor
  · intro hsol
    have hρ : 0 < ρ := div_pos hlam hμ
    have hf'' : twoQueueLogitSecondDeriv θ ρ 0 ≠ 0 :=
      (twoQueueLogitSecondDeriv_zero_neg hρ hθ).ne
    have hem : 1 - Real.exp (-μ * Δ) ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))).ne'
    set f₀ := twoQueueLogit θ ρ 0
    set f'₀ := twoQueueLogitDeriv θ ρ 0
    set f''₀ := twoQueueLogitSecondDeriv θ ρ 0
    set em := Real.exp (-μ * Δ)
    set A : ℝ := ρ * f''₀ * (1 - em)
    set B : ℝ := 1 + em + ρ * f'₀ * (1 - em)
    set disc : ℝ := B ^ 2 - 2 * ρ ^ 2 * f''₀ * (1 - em) * (f₀ * (1 - em) - 1)
    have hA_ne : A ≠ 0 := mul_ne_zero (mul_ne_zero hρ.ne' hf'') hem
    have hquad_L : ρ * (f''₀ / 2) * (1 - em) * L ^ 2 + B * L + (ρ * f₀ * (1 - em) - ρ) = 0 := by
      dsimp only [B]; linear_combination -hsol
    have hsq : (A * L + B) ^ 2 = Real.sqrt disc ^ 2 := by
      rw [Real.sq_sqrt hdisc]
      have hmul : (A * L + B) ^ 2 - disc =
          (2 * A) * (ρ * (f''₀ / 2) * (1 - em) * L ^ 2 + B * L + (ρ * f₀ * (1 - em) - ρ)) := by
        dsimp only [A, disc]; ring
      rw [hquad_L, mul_zero, sub_eq_zero] at hmul
      exact hmul
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · left
      rw [quadraticApproxL_def]
      change L = (-B + 1 * Real.sqrt disc) / A
      rw [eq_div_iff hA_ne]; linarith
    · right
      rw [quadraticApproxL_def]
      change L = (-B + (-1) * Real.sqrt disc) / A
      rw [eq_div_iff hA_ne]; linarith
  · rintro (rfl | rfl)
    · exact quadraticApproxL_solves hlam hμ hθ hΔ (Or.inl rfl) hdisc
    · exact quadraticApproxL_solves hlam hμ hθ hΔ (Or.inr rfl) hdisc

end QuadraticApprox

/-! ### 3. Equilibrium Taylor Expansion Remark -/

section EquilibriumRemark

/-- Expanding $f(L)$ to second order around $L = \rho / 2$ yields $f(\rho/2) = 1/2$,
$f'(\rho/2) = -\theta/2$, and $f''(\rho/2) = 0$; whenever
$1 + e^{-\mu\Delta} - \frac{\rho\theta}{2}(1 - e^{-\mu\Delta}) \neq 0$, the resulting equation has
only the equilibrium solution $L = \rho/2$ (zero amplitude). -/
theorem equilibriumLinearSol_eq_half_rho {lam μ θ Δ L : ℝ}
    (hnoncrit : 1 + Real.exp (-μ * Δ) -
      (lam / μ) * (θ / 2) * (1 - Real.exp (-μ * Δ)) ≠ 0) :
    let ρ := lam / μ
    ρ - L = L * Real.exp (-μ * Δ) +
      ρ * (twoQueueLogit θ ρ (ρ / 2) + twoQueueLogitDeriv θ ρ (ρ / 2) * (L - ρ / 2) +
        (twoQueueLogitSecondDeriv θ ρ (ρ / 2) / 2) * (L - ρ / 2) ^ 2) *
        (1 - Real.exp (-μ * Δ)) →
      L = ρ / 2 := by
  intro ρ heq
  rw [twoQueueLogit_half_rho, twoQueueLogitDeriv_half_rho, twoQueueLogitSecondDeriv_half_rho] at heq
  have hfac : (L - ρ / 2) * (1 + Real.exp (-μ * Δ) -
      ρ * (θ / 2) * (1 - Real.exp (-μ * Δ))) = 0 := by
    linear_combination -heq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hnoncrit)

end EquilibriumRemark

/-! ### 4. Linear Approximation Upper Bound -/

section UpperBoundTheorem

/-- Every real solution $L^*$ of the two-queue fixed-point equation with $\lambda, \mu, \Delta > 0$
satisfies $0 < L^*$. -/
theorem exactFixedPt_pos {lam μ θ Δ L : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) (hΔ : 0 < Δ)
    (heq : (lam / μ) - L = L * Real.exp (-μ * Δ) +
      (lam / μ) * twoQueueLogit θ (lam / μ) L * (1 - Real.exp (-μ * Δ))) :
    0 < L := by
  have hρ : 0 < lam / μ := div_pos hlam hμ
  have hem_pos : 0 < Real.exp (-μ * Δ) := Real.exp_pos _
  have hem_lt : Real.exp (-μ * Δ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hf_lt : twoQueueLogit θ (lam / μ) L < 1 := by
    rw [twoQueueLogit_eq_inv_one_add, div_lt_one (by positivity)]
    linarith [Real.exp_pos (-θ * (lam / μ - 2 * L))]
  have hprod_lt : twoQueueLogit θ (lam / μ) L * (1 - Real.exp (-μ * Δ)) < 1 := by
    calc twoQueueLogit θ (lam / μ) L * (1 - Real.exp (-μ * Δ))
      _ < 1 * (1 - Real.exp (-μ * Δ)) := mul_lt_mul_of_pos_right hf_lt (by linarith)
      _ < 1 := by linarith
  have hL_fac : L * (1 + Real.exp (-μ * Δ)) =
      (lam / μ) * (1 - twoQueueLogit θ (lam / μ) L * (1 - Real.exp (-μ * Δ))) := by
    linarith
  have hRHS : 0 < (lam / μ) * (1 - twoQueueLogit θ (lam / μ) L * (1 - Real.exp (-μ * Δ))) :=
    mul_pos hρ (by linarith)
  rw [← hL_fac] at hRHS
  exact (mul_pos_iff_of_pos_right (by linarith)).mp hRHS

/-- If $L^* < \rho / 2$ satisfies the two-queue fixed-point equation with $\lambda, \mu, \theta,
\Delta > 0$, then $L_1^* < L^*$. -/
theorem linearApproxL_lt_of_exact_lt_half_rho {lam μ θ Δ L : ℝ} (hlam : 0 < lam)
    (hμ : 0 < μ) (hθ : 0 < θ) (hΔ : 0 < Δ) (hL : L < (lam / μ) / 2)
    (heq : (lam / μ) - L = L * Real.exp (-μ * Δ) +
      (lam / μ) * twoQueueLogit θ (lam / μ) L * (1 - Real.exp (-μ * Δ))) :
    linearApproxL lam μ θ Δ < L := by
  have hL_pos := exactFixedPt_pos hlam hμ hΔ heq
  have hlin := linearApproxL_solves hlam.le hμ hθ.le hΔ
  set ρ := lam / μ
  set L₁ := linearApproxL lam μ θ Δ
  have hρ : 0 < ρ := div_pos hlam hμ
  have hlt_tan : twoQueueLogit θ ρ L < twoQueueLogit θ ρ 0 + twoQueueLogitDeriv θ ρ 0 * L :=
    twoQueueLogit_lt_linear_of_pos_le_half_rho hθ hL_pos hL.le
  have hem_pos : 0 < 1 - Real.exp (-μ * Δ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hcomb : ρ * twoQueueLogit θ ρ L * (1 - Real.exp (-μ * Δ)) <
      ρ * (twoQueueLogit θ ρ 0 + twoQueueLogitDeriv θ ρ 0 * L) * (1 - Real.exp (-μ * Δ)) :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt_tan hρ) hem_pos
  have hineq : ρ - L < L * Real.exp (-μ * Δ) +
      ρ * (twoQueueLogit θ ρ 0 + twoQueueLogitDeriv θ ρ 0 * L) * (1 - Real.exp (-μ * Δ)) := by
    linarith
  have hden_pos : 0 < 1 + Real.exp (-μ * Δ) +
      ρ * twoQueueLogitDeriv θ ρ 0 * (1 - Real.exp (-μ * Δ)) := by
    have hden := linearApproxL_denom_pos hlam.le hμ hθ.le hΔ
    rw [twoQueueLogitDeriv_zero]
    linarith
  have hdiff : 0 < (L - L₁) * (1 + Real.exp (-μ * Δ) +
      ρ * twoQueueLogitDeriv θ ρ 0 * (1 - Real.exp (-μ * Δ))) := by
    linarith [hlin, hineq]
  exact sub_pos.mp ((mul_pos_iff_of_pos_right hden_pos).mp hdiff)

/-- Whenever the two-queue system has a positive amplitude $A = \rho / 2 - L^* > 0$ from a fixed
point $L^*$ solving the nonlinear fixed-point equation with $\lambda, \mu, \theta, \Delta > 0$, the
first-order Taylor approximation strictly upper-bounds the actual amplitude: $A < A_1$. -/
theorem amplitude_lt_linearApproxAmplitude {lam μ θ Δ L : ℝ} (hlam : 0 < lam)
    (hμ : 0 < μ) (hθ : 0 < θ) (hΔ : 0 < Δ) (hamp : 0 < (lam / μ) / 2 - L)
    (heq : (lam / μ) - L = L * Real.exp (-μ * Δ) +
      (lam / μ) * twoQueueLogit θ (lam / μ) L * (1 - Real.exp (-μ * Δ))) :
    (lam / μ) / 2 - L < linearApproxAmplitude lam μ θ Δ := by
  rw [linearApproxAmplitude_def]
  linarith [linearApproxL_lt_of_exact_lt_half_rho hlam hμ hθ hΔ (by linarith) heq]

/-- Whenever the two-queue system has a positive amplitude $A = \rho / 2 - L^* > 0$ from a fixed
point $L^*$ solving the nonlinear fixed-point equation with $\lambda, \mu, \theta, \Delta > 0$, the
first-order Taylor approximation upper-bounds the actual amplitude: $A \le A_1$. -/
theorem amplitude_le_linearApproxAmplitude {lam μ θ Δ L : ℝ} (hlam : 0 < lam)
    (hμ : 0 < μ) (hθ : 0 < θ) (hΔ : 0 < Δ) (hamp : 0 < (lam / μ) / 2 - L)
    (heq : (lam / μ) - L = L * Real.exp (-μ * Δ) +
      (lam / μ) * twoQueueLogit θ (lam / μ) L * (1 - Real.exp (-μ * Δ))) :
    (lam / μ) / 2 - L ≤ linearApproxAmplitude lam μ θ Δ :=
  (amplitude_lt_linearApproxAmplitude hlam hμ hθ hΔ hamp heq).le

end UpperBoundTheorem

end Papers.arxiv_2104_13350
