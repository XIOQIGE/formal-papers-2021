module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Javani, Marwen Zorgui, Zhiying
   Wang, "Age of Information for Multiple-Source Multiple-Server Networks", arXiv:2106.07247
   (v1), https://arxiv.org/abs/2106.07247. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import «Papers».arxiv_2106_07247.HeterogeneousTwoServers
import Mathlib.Tactic

/-!
# Optimal Arrival-Rate Allocation for Two Heterogeneous Servers

This module formalizes Theorem 6 and Equation (63) from Section IV-D of Alireza Javani, Marwen
Zorgui, and Zhiying Wang,
*Age of Information for Multiple-Source Multiple-Server Networks* (`arXiv:2106.07247v1`),
characterizing the optimal server arrival rates `(\lambda_1^*, \lambda_2^*)` minimizing the
average Age of Information `heteroTwoServerAoI \lambda_1 \lambda_2 \mu_1 \mu_2` under a fixed sum
arrival rate `\lambda_1 + \lambda_2 = \lambda` across all service-rate regimes (`\mu_1 < \mu_2`,
`\mu_1 = \mu_2`, and `\mu_1 > \mu_2`, both interior and boundary allocations), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2106_07247.heteroOptC`, `Papers.arxiv_2106_07247.heteroOptQuad`, and
  `Papers.arxiv_2106_07247.heteroOptRoot1`: the ratio parameter
  `c = \frac{\mu_1(\lambda + \mu_2)}{\mu_2(\lambda + \mu_1)}`, the optimality polynomial
  `P(\lambda_1)`, and its interior root in `(0, \lambda)`.
* `Papers.arxiv_2106_07247.heteroOptLambda1` and `Papers.arxiv_2106_07247.heteroOptLambda2`:
  piecewise closed-form optimal arrival rates `(\lambda_1^*, \lambda_2^*)` across all unequal and
  equal service-rate regimes (`\mu_1 < \mu_2`, `\mu_1 > \mu_2`, and `\mu_1 = \mu_2`).
* `Papers.arxiv_2106_07247.heteroTwoServerAoI_comm`,
  `Papers.arxiv_2106_07247.heteroTwoServerAoI_zero_left`, and
  `Papers.arxiv_2106_07247.heteroTwoServerAoI_zero_right`: server-swap symmetry and boundary
  reductions of `heteroTwoServerAoI` when `\lambda_1 = 0` or `\lambda_2 = 0` to single-server LCFS
  AoI `1 / \lambda + 1 / \mu_2` and `1 / \lambda + 1 / \mu_1`.
* `Papers.arxiv_2106_07247.heteroTwoServerAoI_optimal_lambda`,
  `Papers.arxiv_2106_07247.heteroTwoServerAoI_eq_optimal_iff`, and
  `Papers.arxiv_2106_07247.heteroTwoServerAoI_optimal_eq_service`: global optimality and strict
  uniqueness of `(\lambda_1^*, \lambda_2^*)` across all regimes, including `(\lambda/2, \lambda/2)`
  when `\mu_1 = \mu_2`.

## Source correspondence

* Section IV-D, Theorem 6 (`\label{thm:optimal_lambda_heto_n_2}`, Bullets 1-4, lines 2142-2220 of
  `main.tex`, including `\lambda_2^*` in Bullet 4 at line 2219), Equation (63),
  and equal-service-rate discussion (line 2223 of `main.tex`): `heteroOptC`, `heteroOptQuad`,
  `heteroOptRoot1`, `heteroOptLambda1`, `heteroOptLambda2`, `heteroOptLambda1_bullet1`,
  `heteroOptLambda1_bullet2`, `heteroOptLambda1_bullet3`, `heteroOptLambda1_bullet4`,
  `heteroOptLambda2_bullet4`, `heteroOptLambda1_eq_service`, `heteroOptLambda1_bullet1_root`,
  `heteroOptLambda1_bullet4_root`, `heteroTwoServerAoI_zero_left`, `heteroTwoServerAoI_zero_right`,
  `heteroTwoServerAoI_optimal_lambda`, `heteroTwoServerAoI_eq_optimal_iff`,
  `heteroTwoServerAoI_optimal_eq_service`, `heteroTwoServerAoI_optimal_bullet2`,
  `heteroTwoServerAoI_optimal_bullet3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_07247

/-! ### Boundary AoI Reductions and Symmetry (`n = 2`) -/

/-- Symmetry of `heteroTwoServerAoI` under simultaneous swap of the two servers
`(\lambda_1, \mu_1) \leftrightarrow (\lambda_2, \mu_2)`. -/
theorem heteroTwoServerAoI_comm (lam₁ lam₂ μ₁ μ₂ : ℝ) :
    heteroTwoServerAoI lam₁ lam₂ μ₁ μ₂ = heteroTwoServerAoI lam₂ lam₁ μ₂ μ₁ := by
  rw [heteroTwoServerAoI_def, heteroTwoServerAoI_def]; ring

/-- Boundary reduction of `heteroTwoServerAoI` when Server 1 receives zero arrival rate
(`\lambda_1 = 0, \lambda_2 = \lambda > 0`): all updates traverse Server 2, reducing the average AoI
to the single-server LCFS formula `\frac{1}{\lambda} + \frac{1}{\mu_2}`. -/
theorem heteroTwoServerAoI_zero_left {lam μ₁ μ₂ : ℝ}
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    heteroTwoServerAoI 0 lam μ₁ μ₂ = 1 / lam + 1 / μ₂ := by
  rw [heteroTwoServerAoI_def]
  have : lam ≠ 0 := ne_of_gt hlam
  have : μ₂ ≠ 0 := ne_of_gt hμ₂
  have : μ₁ + μ₂ ≠ 0 := by linarith
  have : lam + μ₁ ≠ 0 := by linarith
  field_simp; ring

/-- Boundary reduction of `heteroTwoServerAoI` when Server 2 receives zero arrival rate
(`\lambda_1 = \lambda > 0, \lambda_2 = 0`): all updates traverse Server 1, reducing the average AoI
to the single-server LCFS formula `\frac{1}{\lambda} + \frac{1}{\mu_1}`. -/
theorem heteroTwoServerAoI_zero_right {lam μ₁ μ₂ : ℝ}
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    heteroTwoServerAoI lam 0 μ₁ μ₂ = 1 / lam + 1 / μ₁ := by
  rw [heteroTwoServerAoI_comm, heteroTwoServerAoI_zero_left hlam hμ₂ hμ₁]

/-! ### Optimality Polynomial and Candidate Regimes -/

/-- Parameter `c = \frac{\mu_1(\lambda + \mu_2)}{\mu_2(\lambda + \mu_1)}` governing the optimal
arrival rate equation for `n = 2` heterogeneous servers under sum constraint
`\lambda_1 + \lambda_2 = \lambda`. -/
noncomputable def heteroOptC (lam μ₁ μ₂ : ℝ) : ℝ := μ₁ * (lam + μ₂) / (μ₂ * (lam + μ₁))

/-- Unfolding lemma for `heteroOptC`. -/
theorem heteroOptC_def (lam μ₁ μ₂ : ℝ) :
    heteroOptC lam μ₁ μ₂ = μ₁ * (lam + μ₂) / (μ₂ * (lam + μ₁)) := by rfl

/-- For `\lambda, \mu_1, \mu_2 > 0`, `heteroOptC \lambda \mu_1 \mu_2 = 1` if and only if
`\mu_1 = \mu_2`. -/
theorem heteroOptC_eq_one_iff {lam μ₁ μ₂ : ℝ}
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    heteroOptC lam μ₁ μ₂ = 1 ↔ μ₁ = μ₂ := by
  rw [heteroOptC_def, div_eq_one_iff_eq (by positivity)]
  constructor <;> (intro h; nlinarith)

/-- For `\lambda, \mu_1, \mu_2 > 0`, `heteroOptC \lambda \mu_1 \mu_2 < 1` if and only if
`\mu_1 < \mu_2`. -/
theorem heteroOptC_lt_one_iff {lam μ₁ μ₂ : ℝ}
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    heteroOptC lam μ₁ μ₂ < 1 ↔ μ₁ < μ₂ := by
  rw [heteroOptC_def, div_lt_one (by positivity)]
  constructor <;> (intro h; nlinarith)

/-- The quadratic polynomial
`P(x) = x^2 (1 - c) + 2x (\mu_2 + c(\lambda + \mu_1)) + \mu_2^2 - c(\lambda + \mu_1)^2`
whose root in `(0, \lambda)` determines the interior optimal arrival rate `\lambda_1^*` for
`n = 2` heterogeneous servers. -/
noncomputable def heteroOptQuad (lam μ₁ μ₂ x : ℝ) : ℝ :=
  x ^ 2 * (1 - heteroOptC lam μ₁ μ₂) + 2 * x * (μ₂ + heteroOptC lam μ₁ μ₂ * (lam + μ₁)) +
    μ₂ ^ 2 - heteroOptC lam μ₁ μ₂ * (lam + μ₁) ^ 2

/-- Unfolding lemma for `heteroOptQuad`. -/
theorem heteroOptQuad_def (lam μ₁ μ₂ x : ℝ) :
    heteroOptQuad lam μ₁ μ₂ x =
      x ^ 2 * (1 - heteroOptC lam μ₁ μ₂) + 2 * x * (μ₂ + heteroOptC lam μ₁ μ₂ * (lam + μ₁)) +
        μ₂ ^ 2 - heteroOptC lam μ₁ μ₂ * (lam + μ₁) ^ 2 := by rfl

/-- Difference-of-squares factorization of `heteroOptQuad`:
`P(x) = (x + \mu_2)^2 - c (\lambda + \mu_1 - x)^2`. -/
theorem heteroOptQuad_eq_sq_sub (lam μ₁ μ₂ x : ℝ) :
    heteroOptQuad lam μ₁ μ₂ x =
      (x + μ₂) ^ 2 - heteroOptC lam μ₁ μ₂ * (lam + μ₁ - x) ^ 2 := by
  rw [heteroOptQuad_def]; ring

/-- When `\mu_1 = \mu_2 = \mu` (`c = 1`), `heteroOptQuad` degenerates to the first-order polynomial
`2 (\lambda + 2\mu) (x - \lambda / 2)` with unique root `x = \lambda / 2`. -/
theorem heteroOptQuad_eq_service {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) (x : ℝ) :
    heteroOptQuad lam μ μ x = 2 * (lam + 2 * μ) * (x - lam / 2) := by
  rw [heteroOptQuad_eq_sq_sub, (heteroOptC_eq_one_iff hlam hμ hμ).mpr rfl]; ring

/-- Closed-form candidate root for `\lambda_1^*` in the interior regime where Server 2 is faster
(`\mu_1 < \mu_2`) and `\mu_2^2 - \frac{\mu_1(\lambda + \mu_1)(\lambda + \mu_2)}{\mu_2} < 0`. -/
noncomputable def heteroOptRoot1 (lam μ₁ μ₂ : ℝ) : ℝ :=
  (-(μ₂ + heteroOptC lam μ₁ μ₂ * (lam + μ₁)) +
    Real.sqrt (μ₁ * (lam + μ₂) * (2 + μ₂ / (lam + μ₁) + (lam + μ₁) / μ₂))) /
    (1 - μ₁ * (lam + μ₂) / (μ₂ * (lam + μ₁)))

/-- Unfolding lemma for `heteroOptRoot1`. -/
theorem heteroOptRoot1_def (lam μ₁ μ₂ : ℝ) :
    heteroOptRoot1 lam μ₁ μ₂ =
      (-(μ₂ + heteroOptC lam μ₁ μ₂ * (lam + μ₁)) +
        Real.sqrt (μ₁ * (lam + μ₂) * (2 + μ₂ / (lam + μ₁) + (lam + μ₁) / μ₂))) /
        (1 - μ₁ * (lam + μ₂) / (μ₂ * (lam + μ₁))) := by rfl

/-- Optimal arrival rate `\lambda_1^*` at Server 1 minimizing the average AoI for `n = 2`
heterogeneous servers subject to `\lambda_1 + \lambda_2 = \lambda` and
`\lambda_1, \lambda_2 \ge 0`. -/
noncomputable def heteroOptLambda1 (lam μ₁ μ₂ : ℝ) : ℝ :=
  if μ₁ < μ₂ then
    if μ₂ ^ 2 - μ₁ * (lam + μ₁) * (lam + μ₂) / μ₂ < 0 then heteroOptRoot1 lam μ₁ μ₂ else 0
  else if μ₂ < μ₁ then
    if μ₁ ^ 2 < μ₂ * (lam + μ₁) * (lam + μ₂) / μ₁ then
      lam - (-(μ₁ + (lam + μ₂) / heteroOptC lam μ₁ μ₂) +
            Real.sqrt (μ₂ * (lam + μ₁) * (2 + μ₁ / (lam + μ₂) + (lam + μ₂) / μ₁))) /
          (1 - μ₂ * (lam + μ₁) / (μ₁ * (lam + μ₂)))
    else lam
  else lam / 2

/-- Unfolding lemma for `heteroOptLambda1`. -/
theorem heteroOptLambda1_def (lam μ₁ μ₂ : ℝ) :
    heteroOptLambda1 lam μ₁ μ₂ =
      if μ₁ < μ₂ then
        if μ₂ ^ 2 - μ₁ * (lam + μ₁) * (lam + μ₂) / μ₂ < 0 then heteroOptRoot1 lam μ₁ μ₂ else 0
      else if μ₂ < μ₁ then
        if μ₁ ^ 2 < μ₂ * (lam + μ₁) * (lam + μ₂) / μ₁ then
          lam - (-(μ₁ + (lam + μ₂) / heteroOptC lam μ₁ μ₂) +
                Real.sqrt (μ₂ * (lam + μ₁) * (2 + μ₁ / (lam + μ₂) + (lam + μ₂) / μ₁))) /
              (1 - μ₂ * (lam + μ₁) / (μ₁ * (lam + μ₂)))
        else lam
      else lam / 2 := by rfl

/-- Optimal arrival rate `\lambda_2^* = \lambda - \lambda_1^*` at Server 2 minimizing the average
AoI for `n = 2` heterogeneous servers. -/
noncomputable def heteroOptLambda2 (lam μ₁ μ₂ : ℝ) : ℝ := lam - heteroOptLambda1 lam μ₁ μ₂

/-- Unfolding lemma for `heteroOptLambda2`. -/
theorem heteroOptLambda2_def (lam μ₁ μ₂ : ℝ) :
    heteroOptLambda2 lam μ₁ μ₂ = lam - heteroOptLambda1 lam μ₁ μ₂ := by rfl

/-- The optimal arrival rates sum to `\lambda`: `\lambda_1^* + \lambda_2^* = \lambda`. -/
theorem heteroOptLambda1_add_lambda2 (lam μ₁ μ₂ : ℝ) :
    heteroOptLambda1 lam μ₁ μ₂ + heteroOptLambda2 lam μ₁ μ₂ = lam := by
  rw [heteroOptLambda2_def]; ring

/-- Interior optimal arrival rate `\lambda_1^*` when Server 2 is faster (`\mu_1 < \mu_2`) and
`\mu_2^2 - \frac{\mu_1(\lambda + \mu_1)(\lambda + \mu_2)}{\mu_2} < 0`. -/
theorem heteroOptLambda1_bullet1 {lam μ₁ μ₂ : ℝ}
    (hμ : μ₁ < μ₂) (hcond : μ₂ ^ 2 - μ₁ * (lam + μ₁) * (lam + μ₂) / μ₂ < 0) :
    heteroOptLambda1 lam μ₁ μ₂ =
      (-(μ₂ + heteroOptC lam μ₁ μ₂ * (lam + μ₁)) +
        Real.sqrt (μ₁ * (lam + μ₂) * (2 + μ₂ / (lam + μ₁) + (lam + μ₁) / μ₂))) /
        (1 - μ₁ * (lam + μ₂) / (μ₂ * (lam + μ₁))) := by
  simp [heteroOptLambda1, heteroOptRoot1, hμ, hcond]

/-- Boundary optimal arrival rates `\lambda_1^* = 0` and `\lambda_2^* = \lambda` when Server 2 is
faster (`\mu_1 < \mu_2`) and
`\mu_2^2 - \frac{\mu_1(\lambda + \mu_1)(\lambda + \mu_2)}{\mu_2} \ge 0`. -/
theorem heteroOptLambda1_bullet2 {lam μ₁ μ₂ : ℝ}
    (hμ : μ₁ < μ₂) (hcond : 0 ≤ μ₂ ^ 2 - μ₁ * (lam + μ₁) * (lam + μ₂) / μ₂) :
    heteroOptLambda1 lam μ₁ μ₂ = 0 ∧ heteroOptLambda2 lam μ₁ μ₂ = lam := by
  have hnot : ¬ (μ₂ ^ 2 - μ₁ * (lam + μ₁) * (lam + μ₂) / μ₂ < 0) := not_lt_of_ge hcond
  simp [heteroOptLambda1, heteroOptLambda2, hμ, hnot]

/-- Boundary optimal arrival rates `\lambda_1^* = \lambda` and `\lambda_2^* = 0` when Server 1 is
faster (`\mu_1 > \mu_2`) and
`\mu_1^2 \ge \frac{\mu_2(\lambda + \mu_1)(\lambda + \mu_2)}{\mu_1}`. -/
theorem heteroOptLambda1_bullet3 {lam μ₁ μ₂ : ℝ}
    (hμ : μ₂ < μ₁) (hcond : μ₂ * (lam + μ₁) * (lam + μ₂) / μ₁ ≤ μ₁ ^ 2) :
    heteroOptLambda1 lam μ₁ μ₂ = lam ∧ heteroOptLambda2 lam μ₁ μ₂ = 0 := by
  have hnot1 : ¬ (μ₁ < μ₂) := not_lt_of_ge (le_of_lt hμ)
  have hnot2 : ¬ (μ₁ ^ 2 < μ₂ * (lam + μ₁) * (lam + μ₂) / μ₁) := not_lt_of_ge hcond
  simp [heteroOptLambda1, heteroOptLambda2, hμ, hnot1, hnot2]

/-- Interior optimal arrival rate `\lambda_1^*` when Server 1 is faster (`\mu_1 > \mu_2`) and
`\mu_1^2 < \frac{\mu_2(\lambda + \mu_1)(\lambda + \mu_2)}{\mu_1}`. -/
theorem heteroOptLambda1_bullet4 {lam μ₁ μ₂ : ℝ}
    (hμ : μ₂ < μ₁) (hcond : μ₁ ^ 2 < μ₂ * (lam + μ₁) * (lam + μ₂) / μ₁) :
    heteroOptLambda1 lam μ₁ μ₂ =
      lam - (-(μ₁ + (lam + μ₂) / heteroOptC lam μ₁ μ₂) +
            Real.sqrt (μ₂ * (lam + μ₁) * (2 + μ₁ / (lam + μ₂) + (lam + μ₂) / μ₁))) /
          (1 - μ₂ * (lam + μ₁) / (μ₁ * (lam + μ₂))) := by
  have hnot1 : ¬ (μ₁ < μ₂) := not_lt_of_ge (le_of_lt hμ)
  simp [heteroOptLambda1, hμ, hnot1, hcond]

/-- Interior optimal arrival rate `\lambda_2^*` when Server 1 is faster (`\mu_1 > \mu_2`) and
`\mu_1^2 < \frac{\mu_2(\lambda + \mu_1)(\lambda + \mu_2)}{\mu_1}`. -/
theorem heteroOptLambda2_bullet4 {lam μ₁ μ₂ : ℝ}
    (hμ : μ₂ < μ₁) (hcond : μ₁ ^ 2 < μ₂ * (lam + μ₁) * (lam + μ₂) / μ₁) :
    heteroOptLambda2 lam μ₁ μ₂ =
      (-(μ₁ + (lam + μ₂) / heteroOptC lam μ₁ μ₂) +
        Real.sqrt (μ₂ * (lam + μ₁) * (2 + μ₁ / (lam + μ₂) + (lam + μ₂) / μ₁))) /
        (1 - μ₂ * (lam + μ₁) / (μ₁ * (lam + μ₂))) := by
  rw [heteroOptLambda2_def, heteroOptLambda1_bullet4 hμ hcond]; ring

/-- Equal service rate regime (`\mu_1 = \mu_2 = \mu`): `\lambda_1^* = \lambda / 2` and
`\lambda_2^* = \lambda / 2`. -/
theorem heteroOptLambda1_eq_service (lam μ : ℝ) :
    heteroOptLambda1 lam μ μ = lam / 2 ∧ heteroOptLambda2 lam μ μ = lam / 2 := by
  simp [heteroOptLambda1, heteroOptLambda2]; ring

/-! ### Root Bounds, Global Optimality, and Strict Uniqueness -/

private theorem heteroOptRoot1_props {lam μ₁ μ₂ : ℝ}
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hμ : μ₁ < μ₂) (hcond : μ₂ ^ 2 - μ₁ * (lam + μ₁) * (lam + μ₂) / μ₂ < 0) :
    0 < heteroOptRoot1 lam μ₁ μ₂ ∧ heteroOptRoot1 lam μ₁ μ₂ < lam ∧
    heteroOptQuad lam μ₁ μ₂ (heteroOptRoot1 lam μ₁ μ₂) = 0 := by
  set c := heteroOptC lam μ₁ μ₂
  have hlamμ1 : 0 < lam + μ₁ := by linarith
  have hlamμ2 : 0 < lam + μ₂ := by linarith
  have hc_pos : 0 < c := by dsimp [c, heteroOptC]; positivity
  have h1mc : 0 < 1 - c := by
    dsimp [c, heteroOptC]; rw [sub_pos, div_lt_iff₀ (by positivity)]; nlinarith
  have hrad_eq :
      μ₁ * (lam + μ₂) * (2 + μ₂ / (lam + μ₁) + (lam + μ₁) / μ₂) =
        (μ₂ + c * (lam + μ₁)) ^ 2 - (1 - c) * (μ₂ ^ 2 - c * (lam + μ₁) ^ 2) := by
    dsimp [c, heteroOptC]
    have : lam + μ₁ ≠ 0 := by linarith
    have : μ₂ ≠ 0 := by linarith
    field_simp; ring
  have hrad_pos : 0 < μ₁ * (lam + μ₂) * (2 + μ₂ / (lam + μ₁) + (lam + μ₁) / μ₂) := by positivity
  set R := Real.sqrt (μ₁ * (lam + μ₂) * (2 + μ₂ / (lam + μ₁) + (lam + μ₁) / μ₂))
  have hR_sq : R ^ 2 = (μ₂ + c * (lam + μ₁)) ^ 2 - (1 - c) * (μ₂ ^ 2 - c * (lam + μ₁) ^ 2) := by
    rw [Real.sq_sqrt (le_of_lt hrad_pos), hrad_eq]
  have hconst_eq : μ₂ ^ 2 - c * (lam + μ₁) ^ 2 = μ₂ ^ 2 - μ₁ * (lam + μ₁) * (lam + μ₂) / μ₂ := by
    dsimp [c, heteroOptC]
    have : lam + μ₁ ≠ 0 := by linarith
    have : μ₂ ≠ 0 := by linarith
    field_simp
  have hconst_neg : μ₂ ^ 2 - c * (lam + μ₁) ^ 2 < 0 := by linarith
  have hroot_def : heteroOptRoot1 lam μ₁ μ₂ = (-(μ₂ + c * (lam + μ₁)) + R) / (1 - c) := rfl
  have hquad : heteroOptQuad lam μ₁ μ₂ (heteroOptRoot1 lam μ₁ μ₂) = 0 := by
    rw [heteroOptQuad_def, hroot_def]
    have : 1 - c ≠ 0 := ne_of_gt h1mc
    have hstep :
        ((-(μ₂ + c * (lam + μ₁)) + R) / (1 - c)) ^ 2 * (1 - c) +
          2 * ((-(μ₂ + c * (lam + μ₁)) + R) / (1 - c)) * (μ₂ + c * (lam + μ₁)) +
          μ₂ ^ 2 - c * (lam + μ₁) ^ 2 =
        (R ^ 2 - ((μ₂ + c * (lam + μ₁)) ^ 2 - (1 - c) * (μ₂ ^ 2 - c * (lam + μ₁) ^ 2))) /
          (1 - c) := by field_simp; ring
    rw [hstep, hR_sq, sub_self, zero_div]
  have hR_gt : μ₂ + c * (lam + μ₁) < R := by
    have : 0 < μ₂ + c * (lam + μ₁) := by positivity
    have : 0 ≤ R := Real.sqrt_nonneg _
    have : (μ₂ + c * (lam + μ₁)) ^ 2 < R ^ 2 := by rw [hR_sq]; nlinarith
    nlinarith
  have hroot_pos : 0 < heteroOptRoot1 lam μ₁ μ₂ := by
    rw [hroot_def]; exact div_pos (by linarith) h1mc
  have hroot_lt : heteroOptRoot1 lam μ₁ μ₂ < lam := by
    have hquad_lam : 0 < heteroOptQuad lam μ₁ μ₂ lam := by
      rw [heteroOptQuad_eq_sq_sub]
      have h1 : c * μ₁ ^ 2 < 1 * μ₁ ^ 2 :=
        mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_pos hμ₁)
      have h2 : μ₁ ^ 2 < (lam + μ₂) ^ 2 := by nlinarith
      have h3 : (lam + μ₁ - lam) ^ 2 = μ₁ ^ 2 := by ring
      linarith
    by_contra hge; push Not at hge
    have hdiff : heteroOptQuad lam μ₁ μ₂ (heteroOptRoot1 lam μ₁ μ₂) - heteroOptQuad lam μ₁ μ₂ lam =
        (heteroOptRoot1 lam μ₁ μ₂ - lam) *
          ((1 - c) * (heteroOptRoot1 lam μ₁ μ₂ + lam) + 2 * (μ₂ + c * (lam + μ₁))) := by
      rw [heteroOptQuad_def, heteroOptQuad_def]; ring
    have hfactor_pos :
        0 < (1 - c) * (heteroOptRoot1 lam μ₁ μ₂ + lam) + 2 * (μ₂ + c * (lam + μ₁)) := by positivity
    have hnonneg :
        0 ≤ heteroOptQuad lam μ₁ μ₂ (heteroOptRoot1 lam μ₁ μ₂) - heteroOptQuad lam μ₁ μ₂ lam := by
      rw [hdiff]; exact mul_nonneg (by linarith) (le_of_lt hfactor_pos)
    linarith
  exact ⟨hroot_pos, hroot_lt, hquad⟩

/-- When Server 2 is faster (`\mu_1 < \mu_2`) and
`\mu_2^2 - \frac{\mu_1(\lambda + \mu_1)(\lambda + \mu_2)}{\mu_2} < 0`, the optimal arrival rate
`\lambda_1^*` lies strictly in `(0, \lambda)` and is a root of `heteroOptQuad`. -/
theorem heteroOptLambda1_bullet1_root {lam μ₁ μ₂ : ℝ}
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hμ : μ₁ < μ₂) (hcond : μ₂ ^ 2 - μ₁ * (lam + μ₁) * (lam + μ₂) / μ₂ < 0) :
    0 < heteroOptLambda1 lam μ₁ μ₂ ∧ heteroOptLambda1 lam μ₁ μ₂ < lam ∧
    heteroOptQuad lam μ₁ μ₂ (heteroOptLambda1 lam μ₁ μ₂) = 0 := by
  have heq : heteroOptLambda1 lam μ₁ μ₂ = heteroOptRoot1 lam μ₁ μ₂ := by
    simp [heteroOptLambda1, hμ, hcond]
  rw [heq]; exact heteroOptRoot1_props hlam hμ₁ hμ₂ hμ hcond

/-- When Server 1 is faster (`\mu_1 > \mu_2`) and
`\mu_1^2 < \frac{\mu_2(\lambda + \mu_1)(\lambda + \mu_2)}{\mu_1}`, the optimal arrival rate
`\lambda_1^*` lies strictly in `(0, \lambda)` and is a root of `heteroOptQuad`. -/
theorem heteroOptLambda1_bullet4_root {lam μ₁ μ₂ : ℝ}
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hμ : μ₂ < μ₁) (hcond : μ₁ ^ 2 < μ₂ * (lam + μ₁) * (lam + μ₂) / μ₁) :
    0 < heteroOptLambda1 lam μ₁ μ₂ ∧ heteroOptLambda1 lam μ₁ μ₂ < lam ∧
    heteroOptQuad lam μ₁ μ₂ (heteroOptLambda1 lam μ₁ μ₂) = 0 := by
  have hcond' : μ₁ ^ 2 - μ₂ * (lam + μ₂) * (lam + μ₁) / μ₁ < 0 := by
    have : μ₂ * (lam + μ₂) * (lam + μ₁) / μ₁ = μ₂ * (lam + μ₁) * (lam + μ₂) / μ₁ := by ring
    linarith
  have hsym : heteroOptLambda1 lam μ₁ μ₂ = lam - heteroOptRoot1 lam μ₂ μ₁ := by
    rw [heteroOptLambda1_bullet4 hμ hcond, heteroOptRoot1_def, heteroOptC_def, heteroOptC_def]
    have : lam + μ₁ ≠ 0 := by linarith
    have : lam + μ₂ ≠ 0 := by linarith
    have : μ₁ ≠ 0 := by linarith
    have : μ₂ ≠ 0 := by linarith
    congr 2; congr 1; congr 1; field_simp
  rcases heteroOptRoot1_props hlam hμ₂ hμ₁ hμ hcond' with ⟨hpos, hlt, hquad⟩
  rw [hsym]; refine ⟨by linarith, by linarith, ?_⟩
  rw [heteroOptQuad_eq_sq_sub] at hquad ⊢; rw [heteroOptC_def] at hquad ⊢
  have : lam + μ₁ ≠ 0 := by linarith
  have : lam + μ₂ ≠ 0 := by linarith
  have : μ₁ ≠ 0 := by linarith
  have : μ₂ ≠ 0 := by linarith
  have hq :
      (heteroOptRoot1 lam μ₂ μ₁ + μ₁) ^ 2 * (μ₁ * (lam + μ₂)) -
        μ₂ * (lam + μ₁) * (lam + μ₂ - heteroOptRoot1 lam μ₂ μ₁) ^ 2 = 0 := by
    have hdiv := hquad; rw [sub_eq_zero] at hdiv ⊢; rw [hdiv]; field_simp
  rw [sub_eq_zero]; field_simp; linarith

/-- Symmetry of the optimal allocation under swapping the two servers:
`\lambda_1^*(\lambda, \mu_2, \mu_1) = \lambda_2^*(\lambda, \mu_1, \mu_2)`. -/
theorem heteroOptLambda1_swap {lam μ₁ μ₂ : ℝ}
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    heteroOptLambda1 lam μ₂ μ₁ = heteroOptLambda2 lam μ₁ μ₂ := by
  rcases lt_trichotomy μ₁ μ₂ with hlt | rfl | hgt
  · by_cases hcond : μ₂ ^ 2 < μ₁ * (lam + μ₂) * (lam + μ₁) / μ₂
    · have hc2 : μ₂ ^ 2 - μ₁ * (lam + μ₁) * (lam + μ₂) / μ₂ < 0 := by
        have : μ₁ * (lam + μ₂) * (lam + μ₁) / μ₂ = μ₁ * (lam + μ₁) * (lam + μ₂) / μ₂ := by ring
        linarith
      rw [heteroOptLambda1_bullet4 hlt hcond, heteroOptLambda2_def,
        heteroOptLambda1_bullet1 hlt hc2, heteroOptC_def, heteroOptC_def]
      have : lam + μ₁ ≠ 0 := by linarith
      have : lam + μ₂ ≠ 0 := by linarith
      have : μ₁ ≠ 0 := by linarith
      have : μ₂ ≠ 0 := by linarith
      congr 1; congr 1; congr 1; field_simp
    · push Not at hcond
      have hc2 : 0 ≤ μ₂ ^ 2 - μ₁ * (lam + μ₁) * (lam + μ₂) / μ₂ := by
        have : μ₁ * (lam + μ₂) * (lam + μ₁) / μ₂ = μ₁ * (lam + μ₁) * (lam + μ₂) / μ₂ := by ring
        linarith
      rw [(heteroOptLambda1_bullet3 hlt hcond).1, (heteroOptLambda1_bullet2 hlt hc2).2]
  · rw [(heteroOptLambda1_eq_service lam μ₁).1, (heteroOptLambda1_eq_service lam μ₁).2]
  · by_cases hcond : μ₁ ^ 2 - μ₂ * (lam + μ₂) * (lam + μ₁) / μ₁ < 0
    · have hc4 : μ₁ ^ 2 < μ₂ * (lam + μ₁) * (lam + μ₂) / μ₁ := by
        have : μ₂ * (lam + μ₂) * (lam + μ₁) / μ₁ = μ₂ * (lam + μ₁) * (lam + μ₂) / μ₁ := by ring
        linarith
      rw [heteroOptLambda1_bullet1 hgt hcond, heteroOptLambda2_bullet4 hgt hc4,
        heteroOptC_def, heteroOptC_def]
      have : lam + μ₁ ≠ 0 := by linarith
      have : lam + μ₂ ≠ 0 := by linarith
      have : μ₁ ≠ 0 := by linarith
      have : μ₂ ≠ 0 := by linarith
      congr 1; congr 1; field_simp
    · push Not at hcond
      have hc3 : μ₂ * (lam + μ₁) * (lam + μ₂) / μ₁ ≤ μ₁ ^ 2 := by
        have : μ₂ * (lam + μ₂) * (lam + μ₁) / μ₁ = μ₂ * (lam + μ₁) * (lam + μ₂) / μ₁ := by ring
        linarith
      rw [(heteroOptLambda1_bullet2 hgt hcond).1, (heteroOptLambda1_bullet3 hgt hc3).2]

/-- Feasibility of the optimal arrival rates: for all `\lambda, \mu_1, \mu_2 > 0`,
`0 \le \lambda_1^* \le \lambda` and `0 \le \lambda_2^* \le \lambda`. -/
theorem heteroOptLambda_mem_Icc {lam μ₁ μ₂ : ℝ}
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    0 ≤ heteroOptLambda1 lam μ₁ μ₂ ∧ heteroOptLambda1 lam μ₁ μ₂ ≤ lam ∧
    0 ≤ heteroOptLambda2 lam μ₁ μ₂ ∧ heteroOptLambda2 lam μ₁ μ₂ ≤ lam := by
  have h01 : 0 ≤ heteroOptLambda1 lam μ₁ μ₂ ∧ heteroOptLambda1 lam μ₁ μ₂ ≤ lam := by
    rcases lt_trichotomy μ₁ μ₂ with hlt | rfl | hgt
    · by_cases hcond : μ₂ ^ 2 - μ₁ * (lam + μ₁) * (lam + μ₂) / μ₂ < 0
      · rcases heteroOptLambda1_bullet1_root hlam hμ₁ hμ₂ hlt hcond with ⟨hp, hl, _⟩
        exact ⟨le_of_lt hp, le_of_lt hl⟩
      · push Not at hcond; rw [(heteroOptLambda1_bullet2 hlt hcond).1]
        exact ⟨le_rfl, le_of_lt hlam⟩
    · rw [(heteroOptLambda1_eq_service lam μ₁).1]; exact ⟨by linarith, by linarith⟩
    · by_cases hcond : μ₁ ^ 2 < μ₂ * (lam + μ₁) * (lam + μ₂) / μ₁
      · rcases heteroOptLambda1_bullet4_root hlam hμ₁ hμ₂ hgt hcond with ⟨hp, hl, _⟩
        exact ⟨le_of_lt hp, le_of_lt hl⟩
      · push Not at hcond; rw [(heteroOptLambda1_bullet3 hgt hcond).1]
        exact ⟨le_of_lt hlam, le_rfl⟩
  rw [heteroOptLambda2_def]; exact ⟨h01.1, h01.2, by linarith, by linarith⟩

private theorem heteroTwoServerAoI_sub_eq {lam μ₁ μ₂ x y : ℝ}
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hx : 0 ≤ x) (hx_le : x ≤ lam) (hy : 0 ≤ y) (hy_le : y ≤ lam) :
    heteroTwoServerAoI x (lam - x) μ₁ μ₂ - heteroTwoServerAoI y (lam - y) μ₁ μ₂ =
      μ₂ * (lam + μ₁) *
        ((x - y) * heteroOptQuad lam μ₁ μ₂ y +
          (x - y) ^ 2 * ((y + μ₂) + heteroOptC lam μ₁ μ₂ * (lam + μ₁ - y))) /
        ((μ₁ + μ₂) * lam * (x + μ₂) * (y + μ₂) * (lam + μ₁ - x) * (lam + μ₁ - y)) := by
  rw [heteroTwoServerAoI_def, heteroTwoServerAoI_def, heteroOptQuad_eq_sq_sub, heteroOptC_def]
  have h1 : x + (lam - x) = lam := by ring
  have h2 : y + (lam - y) = lam := by ring
  have h3 : lam - x + μ₁ = lam + μ₁ - x := by ring
  have h4 : lam - y + μ₁ = lam + μ₁ - y := by ring
  rw [h1, h2, h3, h4]
  have : μ₁ + μ₂ ≠ 0 := by linarith
  have : lam ≠ 0 := by linarith
  have : μ₂ ≠ 0 := by linarith
  have : lam + μ₁ ≠ 0 := by linarith
  have : x + μ₂ ≠ 0 := by linarith
  have : y + μ₂ ≠ 0 := by linarith
  have : lam + μ₁ - x ≠ 0 := by linarith
  have : lam + μ₁ - y ≠ 0 := by linarith
  field_simp; ring

private theorem heteroOptQuad_var_ineq {lam μ₁ μ₂ x : ℝ}
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hx : 0 ≤ x) (hx_le : x ≤ lam) :
    0 ≤ (x - heteroOptLambda1 lam μ₁ μ₂) *
        heteroOptQuad lam μ₁ μ₂ (heteroOptLambda1 lam μ₁ μ₂) := by
  rcases lt_trichotomy μ₁ μ₂ with hlt | rfl | hgt
  · by_cases hcond : μ₂ ^ 2 - μ₁ * (lam + μ₁) * (lam + μ₂) / μ₂ < 0
    · rcases heteroOptLambda1_bullet1_root hlam hμ₁ hμ₂ hlt hcond with ⟨_, _, hq⟩
      rw [hq, mul_zero]
    · push Not at hcond; rw [(heteroOptLambda1_bullet2 hlt hcond).1]
      have hq0 : heteroOptQuad lam μ₁ μ₂ 0 = μ₂ ^ 2 - μ₁ * (lam + μ₁) * (lam + μ₂) / μ₂ := by
        rw [heteroOptQuad_eq_sq_sub, heteroOptC_def]
        have : lam + μ₁ ≠ 0 := by linarith
        have : μ₂ ≠ 0 := by linarith
        field_simp; ring
      rw [sub_zero, hq0]; exact mul_nonneg hx hcond
  · rw [(heteroOptLambda1_eq_service lam μ₁).1]
    have hq_eq : heteroOptQuad lam μ₁ μ₁ (lam / 2) = 0 := by
      rw [heteroOptQuad_eq_service hlam hμ₁]; ring
    rw [hq_eq, mul_zero]
  · by_cases hcond : μ₁ ^ 2 < μ₂ * (lam + μ₁) * (lam + μ₂) / μ₁
    · rcases heteroOptLambda1_bullet4_root hlam hμ₁ hμ₂ hgt hcond with ⟨_, _, hq⟩
      rw [hq, mul_zero]
    · push Not at hcond; rw [(heteroOptLambda1_bullet3 hgt hcond).1]
      have hq_lam :
          heteroOptQuad lam μ₁ μ₂ lam =
            heteroOptC lam μ₁ μ₂ * (μ₂ * (lam + μ₁) * (lam + μ₂) / μ₁ - μ₁ ^ 2) := by
        rw [heteroOptQuad_eq_sq_sub, heteroOptC_def]
        have : lam + μ₁ ≠ 0 := by linarith
        have : μ₁ ≠ 0 := by linarith
        have : μ₂ ≠ 0 := by linarith
        field_simp; ring
      have hq_le : heteroOptQuad lam μ₁ μ₂ lam ≤ 0 := by
        rw [hq_lam, heteroOptC_def]
        have hpos : 0 ≤ μ₁ * (lam + μ₂) / (μ₂ * (lam + μ₁)) := by positivity
        exact mul_nonpos_of_nonneg_of_nonpos hpos (by linarith)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hq_le

/-- Global optimality of `(\lambda_1^*, \lambda_2^*)` for `n = 2` heterogeneous servers: for every
feasible pair `(\lambda_1, \lambda_2)` with `\lambda_1, \lambda_2 \ge 0` and
`\lambda_1 + \lambda_2 = \lambda`,
`\Delta(\lambda_1^*, \lambda_2^*, \mu_1, \mu_2) \le \Delta(\lambda_1, \lambda_2, \mu_1, \mu_2)`. -/
theorem heteroTwoServerAoI_optimal_lambda {lam μ₁ μ₂ lam₁ lam₂ : ℝ}
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hsum : lam₁ + lam₂ = lam) :
    heteroTwoServerAoI (heteroOptLambda1 lam μ₁ μ₂) (heteroOptLambda2 lam μ₁ μ₂) μ₁ μ₂ ≤
      heteroTwoServerAoI lam₁ lam₂ μ₁ μ₂ := by
  have hlam₂_eq : lam₂ = lam - lam₁ := by linarith
  have hlam₁_le : lam₁ ≤ lam := by linarith
  rcases heteroOptLambda_mem_Icc hlam hμ₁ hμ₂ with ⟨hy0, hyle, _, _⟩
  rw [hlam₂_eq, heteroOptLambda2_def, ← sub_nonneg,
    heteroTwoServerAoI_sub_eq hlam hμ₁ hμ₂ hlam₁ hlam₁_le hy0 hyle]
  have hvar := heteroOptQuad_var_ineq hlam hμ₁ hμ₂ hlam₁ hlam₁_le
  have hc_pos : 0 < heteroOptC lam μ₁ μ₂ := by rw [heteroOptC_def]; positivity
  have : 0 < heteroOptLambda1 lam μ₁ μ₂ + μ₂ := by linarith
  have : 0 < lam + μ₁ - heteroOptLambda1 lam μ₁ μ₂ := by linarith
  have hsq_nonneg :
      0 ≤ (lam₁ - heteroOptLambda1 lam μ₁ μ₂) ^ 2 *
          ((heteroOptLambda1 lam μ₁ μ₂ + μ₂) +
            heteroOptC lam μ₁ μ₂ * (lam + μ₁ - heteroOptLambda1 lam μ₁ μ₂)) := by positivity
  have hnum := mul_nonneg (by positivity : 0 ≤ μ₂ * (lam + μ₁)) (add_nonneg hvar hsq_nonneg)
  have : 0 < lam₁ + μ₂ := by linarith
  have : 0 < lam + μ₁ - lam₁ := by linarith
  have hden :
      0 < (μ₁ + μ₂) * lam * (lam₁ + μ₂) * (heteroOptLambda1 lam μ₁ μ₂ + μ₂) *
          (lam + μ₁ - lam₁) * (lam + μ₁ - heteroOptLambda1 lam μ₁ μ₂) := by positivity
  exact div_nonneg hnum (le_of_lt hden)

/-- Strict uniqueness of the optimal arrival rate allocation for `n = 2` heterogeneous servers:
among all feasible pairs `(\lambda_1, \lambda_2)` with `\lambda_1, \lambda_2 \ge 0` and
`\lambda_1 + \lambda_2 = \lambda`, equality
`\Delta(\lambda_1, \lambda_2, \mu_1, \mu_2) = \Delta(\lambda_1^*, \lambda_2^*, \mu_1, \mu_2)`
holds if and only if `\lambda_1 = \lambda_1^*` and `\lambda_2 = \lambda_2^*`. -/
theorem heteroTwoServerAoI_eq_optimal_iff {lam μ₁ μ₂ lam₁ lam₂ : ℝ}
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hsum : lam₁ + lam₂ = lam) :
    heteroTwoServerAoI lam₁ lam₂ μ₁ μ₂ =
      heteroTwoServerAoI (heteroOptLambda1 lam μ₁ μ₂) (heteroOptLambda2 lam μ₁ μ₂) μ₁ μ₂ ↔
      lam₁ = heteroOptLambda1 lam μ₁ μ₂ ∧ lam₂ = heteroOptLambda2 lam μ₁ μ₂ := by
  constructor
  · intro heq
    have hlam₂_eq : lam₂ = lam - lam₁ := by linarith
    have hlam₁_le : lam₁ ≤ lam := by linarith
    rcases heteroOptLambda_mem_Icc hlam hμ₁ hμ₂ with ⟨hy0, hyle, _, _⟩
    have hsub :
        heteroTwoServerAoI lam₁ (lam - lam₁) μ₁ μ₂ -
          heteroTwoServerAoI (heteroOptLambda1 lam μ₁ μ₂)
            (lam - heteroOptLambda1 lam μ₁ μ₂) μ₁ μ₂ = 0 := by
      rw [← hlam₂_eq, ← heteroOptLambda2_def, heq, sub_self]
    rw [heteroTwoServerAoI_sub_eq hlam hμ₁ hμ₂ hlam₁ hlam₁_le hy0 hyle] at hsub
    have : 0 < lam₁ + μ₂ := by linarith
    have : 0 < heteroOptLambda1 lam μ₁ μ₂ + μ₂ := by linarith
    have : 0 < lam + μ₁ - lam₁ := by linarith
    have : 0 < lam + μ₁ - heteroOptLambda1 lam μ₁ μ₂ := by linarith
    have hden :
        0 < (μ₁ + μ₂) * lam * (lam₁ + μ₂) * (heteroOptLambda1 lam μ₁ μ₂ + μ₂) *
            (lam + μ₁ - lam₁) * (lam + μ₁ - heteroOptLambda1 lam μ₁ μ₂) := by positivity
    rw [div_eq_zero_iff] at hsub
    rcases hsub with hnum | hden0
    · have hvar := heteroOptQuad_var_ineq hlam hμ₁ hμ₂ hlam₁ hlam₁_le
      have hc_pos : 0 < heteroOptC lam μ₁ μ₂ := by rw [heteroOptC_def]; positivity
      have hy_term :
          0 < (heteroOptLambda1 lam μ₁ μ₂ + μ₂) +
              heteroOptC lam μ₁ μ₂ * (lam + μ₁ - heteroOptLambda1 lam μ₁ μ₂) := by positivity
      have hμ_pos : 0 < μ₂ * (lam + μ₁) := by positivity
      have hinner :
          (lam₁ - heteroOptLambda1 lam μ₁ μ₂) *
              heteroOptQuad lam μ₁ μ₂ (heteroOptLambda1 lam μ₁ μ₂) +
            (lam₁ - heteroOptLambda1 lam μ₁ μ₂) ^ 2 *
              ((heteroOptLambda1 lam μ₁ μ₂ + μ₂) +
                heteroOptC lam μ₁ μ₂ * (lam + μ₁ - heteroOptLambda1 lam μ₁ μ₂)) = 0 := by
        rcases mul_eq_zero.mp hnum with h0 | h0 <;> linarith
      have hsq_nonneg :
          0 ≤ (lam₁ - heteroOptLambda1 lam μ₁ μ₂) ^ 2 *
              ((heteroOptLambda1 lam μ₁ μ₂ + μ₂) +
                heteroOptC lam μ₁ μ₂ * (lam + μ₁ - heteroOptLambda1 lam μ₁ μ₂)) := by positivity
      have hsq_zero :
          (lam₁ - heteroOptLambda1 lam μ₁ μ₂) ^ 2 *
              ((heteroOptLambda1 lam μ₁ μ₂ + μ₂) +
                heteroOptC lam μ₁ μ₂ * (lam + μ₁ - heteroOptLambda1 lam μ₁ μ₂)) = 0 := by linarith
      have hdiff_sq : (lam₁ - heteroOptLambda1 lam μ₁ μ₂) ^ 2 = 0 := by
        rcases mul_eq_zero.mp hsq_zero with h0 | h0 <;> linarith
      have hdiff : lam₁ - heteroOptLambda1 lam μ₁ μ₂ = 0 := sq_eq_zero_iff.mp hdiff_sq
      refine ⟨by linarith, ?_⟩; rw [heteroOptLambda2_def]; linarith
    · linarith
  · rintro ⟨rfl, rfl⟩; rfl

/-- In the equal-service-rate regime `\mu_1 = \mu_2 = \mu`, splitting the sum arrival rate equally
(`(\lambda / 2, \lambda / 2)`) uniquely minimizes `heteroTwoServerAoI` among all feasible pairs
`(\lambda_1, \lambda_2)` with `\lambda_1, \lambda_2 \ge 0` and
`\lambda_1 + \lambda_2 = \lambda`. -/
theorem heteroTwoServerAoI_optimal_eq_service {lam μ lam₁ lam₂ : ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ) (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (hsum : lam₁ + lam₂ = lam) :
    heteroTwoServerAoI (lam / 2) (lam / 2) μ μ ≤ heteroTwoServerAoI lam₁ lam₂ μ μ ∧
      (heteroTwoServerAoI lam₁ lam₂ μ μ = heteroTwoServerAoI (lam / 2) (lam / 2) μ μ ↔
        lam₁ = lam / 2 ∧ lam₂ = lam / 2) := by
  rcases heteroOptLambda1_eq_service lam μ with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · simpa [h1, h2] using heteroTwoServerAoI_optimal_lambda hlam hμ hμ hlam₁ hlam₂ hsum
  · simpa [h1, h2] using heteroTwoServerAoI_eq_optimal_iff hlam hμ hμ hlam₁ hlam₂ hsum

/-- When Server 2 is faster (`\mu_1 < \mu_2`) and
`\mu_2^2 - \frac{\mu_1(\lambda + \mu_1)(\lambda + \mu_2)}{\mu_2} \ge 0`, the optimal average AoI
equals the single-server AoI `\frac{1}{\lambda} + \frac{1}{\mu_2}` achieved by routing all updates
to Server 2. -/
theorem heteroTwoServerAoI_optimal_bullet2 {lam μ₁ μ₂ : ℝ}
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hμ : μ₁ < μ₂) (hcond : 0 ≤ μ₂ ^ 2 - μ₁ * (lam + μ₁) * (lam + μ₂) / μ₂) :
    heteroTwoServerAoI (heteroOptLambda1 lam μ₁ μ₂) (heteroOptLambda2 lam μ₁ μ₂) μ₁ μ₂ =
      1 / lam + 1 / μ₂ := by
  rcases heteroOptLambda1_bullet2 hμ hcond with ⟨h1, h2⟩
  rw [h1, h2, heteroTwoServerAoI_zero_left hlam hμ₁ hμ₂]

/-- When Server 1 is faster (`\mu_1 > \mu_2`) and
`\mu_1^2 \ge \frac{\mu_2(\lambda + \mu_1)(\lambda + \mu_2)}{\mu_1}`, the optimal average AoI
equals the single-server AoI `\frac{1}{\lambda} + \frac{1}{\mu_1}` achieved by routing all updates
to Server 1. -/
theorem heteroTwoServerAoI_optimal_bullet3 {lam μ₁ μ₂ : ℝ}
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hμ : μ₂ < μ₁) (hcond : μ₂ * (lam + μ₁) * (lam + μ₂) / μ₁ ≤ μ₁ ^ 2) :
    heteroTwoServerAoI (heteroOptLambda1 lam μ₁ μ₂) (heteroOptLambda2 lam μ₁ μ₂) μ₁ μ₂ =
      1 / lam + 1 / μ₁ := by
  rcases heteroOptLambda1_bullet3 hμ hcond with ⟨h1, h2⟩
  rw [h1, h2, heteroTwoServerAoI_zero_right hlam hμ₁ hμ₂]

end Papers.arxiv_2106_07247
end
