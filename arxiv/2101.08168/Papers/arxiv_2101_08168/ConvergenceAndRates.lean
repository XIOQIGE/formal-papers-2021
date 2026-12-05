module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kindermann, "Optimal-order
   convergence of Nesterov acceleration for linear ill-posed problems", arXiv:2101.08168 (v1),
   https://arxiv.org/abs/2101.08168, DOI: https://doi.org/10.1088/1361-6420/abf5bc. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerDecay
public import Papers.arxiv_2101_08168.NesterovIteration

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Convergence Rates, Semi-Saturation, and A Priori Stopping Rules for Linear Nesterov Acceleration

Formalizes Section 3.2 of Stefan Kindermann, *Optimal-order convergence of Nesterov acceleration
for linear ill-posed problems* (`arXiv:2101.08168v1`,
`mainnest.tex`, lines 562–643): the normalized Gegenbauer weighted
decay estimate, Landweber weighted decay, semi-saturation scalar residual bounds in both the
optimal ($\mu \le \frac{\beta + 1}{4}$) and suboptimal ($\mu > \frac{\beta + 1}{4}$) regimes,
Hilbert-space operator source-condition error bounds via diamond-free realification, and the
a priori convergence rate theorem together with a two-sided ceil schedule witness and one-sided
counterexample.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2101.08168»`:

* **Gegenbauer weighted decay**:
  `abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_of_neg_one_lt`,
  `abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_add_one`,
  `exists_abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le`,
  `not_abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_zero`.
* **Landweber weighted decay**:
  `abs_rpow_mul_one_sub_rpow_le`, `abs_rpow_mul_one_sub_pow_le`,
  `exists_abs_rpow_mul_one_sub_pow_le`.
* **Semi-saturation scalar bounds**:
  `nesterovOptimalRateConst`, `nesterovOptimalRateConst_def`,
  `nesterovOptimalRateConst_pos`,
  `abs_rpow_mul_eval_nesterovResidualPoly_le_optimal`,
  `exists_abs_rpow_mul_eval_nesterovResidualPoly_le_optimal`,
  `nesterovSuboptimalRateConst`, `nesterovSuboptimalRateConst_def`,
  `nesterovSuboptimalRateConst_pos`,
  `abs_rpow_mul_eval_nesterovResidualPoly_le_suboptimal`,
  `exists_abs_rpow_mul_eval_nesterovResidualPoly_le_suboptimal`,
  `not_abs_rpow_mul_eval_nesterovResidualPoly_le_zero`.
* **Hilbert-space operator and exact-data bounds**:
  `spectrum_restrictScalars_adjoint_comp_self_subset`,
  `cfc_nesterovResidualPoly_mul_rpow_eq_cfc`,
  `norm_cfc_nesterovResidualPoly_mul_rpow_le_optimal`,
  `norm_cfc_nesterovResidualPoly_mul_rpow_le_suboptimal`,
  `norm_nesterovIterate_apply_sub_le_optimal`,
  `norm_nesterovIterate_apply_sub_le_suboptimal`.
* **A priori convergence rates**:
  `apriori_rate_optimal`, `apriori_rate_suboptimal`,
  `eventually_ceil_rpow_neg_bounds`.

## Source correspondence

* Section 3.2, Proposition 2 (`\label{rateeq}`, lines 566–583):
  `abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_of_neg_one_lt` through
  `not_abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_zero`.
* Section 3.2 (`\label{lwrates}`, lines 588–590):
  `abs_rpow_mul_one_sub_rpow_le`, `abs_rpow_mul_one_sub_pow_le`,
  `exists_abs_rpow_mul_one_sub_pow_le`.
* Section 3.2, semi-saturation scalar bounds (`\label{anest}`, lines 620–630):
  `nesterovOptimalRateConst` through
  `not_abs_rpow_mul_eval_nesterovResidualPoly_le_zero`.
* Section 3.2, Theorem 4 (`\label{th:six}`, `\label{stopor}`, lines 595–643):
  `apriori_rate_optimal`, `apriori_rate_suboptimal`,
  `eventually_ceil_rpow_neg_bounds` (one-sided `O` stopping counterexample on
  `lp (fun _ : ℕ ↦ ℝ) 2` in `NumericalExamples.lean`: `counterexample_apriori_rate_one_sided`).

## Formalization Notes

* Domain note: Proposition 2 (`\label{rateeq}`, line 571) and the semi-saturation bounds
  (`\label{anest}`, lines 621–629) involve negative powers $k^{-p}$ ($p > 0$), so $1 \le k$ is the
  natural positive-degree domain; sharpness at $k = 0$ is recorded in
  `not_abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_zero` and
  `not_abs_rpow_mul_eval_nesterovResidualPoly_le_zero`, alongside the shifted $k + 1$ form
  `abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_add_one`.
* In Section 3.2, Theorem 4 (`\label{th:six}`, `\label{stopor}`, lines 601 and 609), the stopping
  rule is stated as one-sided $k(\delta) = O(\delta^{-p})$, whereas the proof (line 641) relies on
  two-sided exact order $c_1 \delta^{-p} \le k(\delta) \le c_2 \delta^{-p}$ ($c_1, c_2 > 0$). Under
  a merely one-sided upper bound $k(\delta) \le c_2 \delta^{-p}$, the constant positive schedule
  $k(\delta) = 1$ on $\ell^2(\mathbb{N}, \mathbb{R})$ satisfies every standing assumption while
  failing to converge (`counterexample_apriori_rate_one_sided` in `NumericalExamples.lean`).
* In Section 3.2 (lines 634 and 638), `\|\xkd{k} -\xkd{k}\|` is a misprint for
  `\|\xkd{k} -\xk{k}\|`, and the suboptimal stability term omits the factor $\sqrt{2}$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2101_08168

section PolynomialRates

open Polynomial

/-! ### 1. Gegenbauer Weighted Decay Bounds -/

section GegenbauerRates

/-- Normalized Gegenbauer weighted decay bound on `[0, 1]`: for `-1 < β`, `1 ≤ k`, and
`lam ∈ [0, 1]`,
`|(lam ^ ((β + 1) / 4)) * C_k^{((β + 1) / 2)}(√(1 - lam)) / C_k^{((β + 1) / 2)}(1)| ≤
  gegenbauerDecayConst ((β + 1) / 2) * k ^ (-(2 * ((β + 1) / 4)))`. -/
theorem abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_of_neg_one_lt
    {β : ℝ} (hβ : -1 < β) {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    |lam ^ ((β + 1) / 4) *
        ((gegenbauerPoly ℝ ((β + 1) / 2) k).eval (Real.sqrt (1 - lam)) /
          (gegenbauerPoly ℝ ((β + 1) / 2) k).eval 1)| ≤
      gegenbauerDecayConst ((β + 1) / 2) * (k : ℝ) ^ (-(2 * ((β + 1) / 4))) := by
  have hγ : 0 < (β + 1) / 2 := by linarith
  have h := abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_natCast hγ hk hlam
  simpa only [show ((β + 1) / 2) / 2 = (β + 1) / 4 by ring,
    show -((β + 1) / 2) = -(2 * ((β + 1) / 4)) by ring] using h

/-- Shifted normalized Gegenbauer weighted decay bound for all degrees `k : ℕ`: for `-1 < β` and
`lam ∈ [0, 1]`,
`|(lam ^ ((β + 1) / 4)) * C_{k + 1}^{((β + 1) / 2)}(√(1 - lam)) / C_{k + 1}^{((β + 1) / 2)}(1)|
  ≤ gegenbauerDecayConst ((β + 1) / 2) * (k + 1) ^ (-(2 * ((β + 1) / 4)))`. -/
theorem abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_add_one {β : ℝ} (hβ : -1 < β)
    (k : ℕ) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    |lam ^ ((β + 1) / 4) *
        ((gegenbauerPoly ℝ ((β + 1) / 2) (k + 1)).eval (Real.sqrt (1 - lam)) /
          (gegenbauerPoly ℝ ((β + 1) / 2) (k + 1)).eval 1)| ≤
      gegenbauerDecayConst ((β + 1) / 2) * ((k : ℝ) + 1) ^ (-(2 * ((β + 1) / 4))) := by
  have h := abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_of_neg_one_lt hβ
    (show 1 ≤ k + 1 by omega) hlam
  simpa only [Nat.cast_add, Nat.cast_one] using h

/-- Existential normalized Gegenbauer weighted decay bound: for every `-1 < β`, there exists a
constant `c > 0` depending only on `β` such that for all `1 ≤ k` and `lam ∈ [0, 1]`,
`|(lam ^ ((β + 1) / 4)) * C_k^{((β + 1) / 2)}(√(1 - lam)) / C_k^{((β + 1) / 2)}(1)| ≤
  c * k ^ (-(2 * ((β + 1) / 4)))`. -/
theorem exists_abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le {β : ℝ} (hβ : -1 < β) :
    ∃ c > 0, ∀ (k : ℕ), 1 ≤ k → ∀ {lam : ℝ}, lam ∈ Set.Icc (0 : ℝ) 1 →
      |lam ^ ((β + 1) / 4) *
          ((gegenbauerPoly ℝ ((β + 1) / 2) k).eval (Real.sqrt (1 - lam)) /
            (gegenbauerPoly ℝ ((β + 1) / 2) k).eval 1)| ≤
        c * (k : ℝ) ^ (-(2 * ((β + 1) / 4))) :=
  ⟨gegenbauerDecayConst ((β + 1) / 2), gegenbauerDecayConst_pos (by linarith),
    fun _ hk _ hlam ↦
      abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_of_neg_one_lt hβ hk hlam⟩

/-- Sharpness of `1 ≤ k` in the normalized Gegenbauer decay bound: at `k = 0` and `lam = 1`, the
left-hand side equals `1` whereas `c * (0 : ℝ) ^ (-(2 * ((β + 1) / 4))) = 0` for every `-1 < β`
and `c : ℝ`. -/
theorem not_abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_zero {β : ℝ} (hβ : -1 < β)
    (c : ℝ) :
    ¬ |(1 : ℝ) ^ ((β + 1) / 4) *
        ((gegenbauerPoly ℝ ((β + 1) / 2) 0).eval (Real.sqrt (1 - 1)) /
          (gegenbauerPoly ℝ ((β + 1) / 2) 0).eval 1)| ≤
      c * ((0 : ℕ) : ℝ) ^ (-(2 * ((β + 1) / 4))) := by
  have hγ : 0 < (β + 1) / 2 := by linarith
  have h := not_abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_natCast_zero hγ c
  simpa only [show ((β + 1) / 2) / 2 = (β + 1) / 4 by ring,
    show -((β + 1) / 2) = -(2 * ((β + 1) / 4)) by ring] using h

end GegenbauerRates

/-! ### 2. Landweber Weighted Decay Bounds -/

section LandweberRates

/-- Real-exponent Landweber weighted decay bound on `[0, 1]`: for `0 < μ`, `0 ≤ s`, and
`lam ∈ [0, 1]`,
`|lam ^ μ * (1 - lam) ^ s| ≤ max (2 ^ μ) ((2 * μ) ^ μ) * (s + 1) ^ (-μ)`. -/
theorem abs_rpow_mul_one_sub_rpow_le {μ s lam : ℝ} (hμ : 0 < μ) (hs : 0 ≤ s)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    |lam ^ μ * (1 - lam) ^ s| ≤ max (2 ^ μ) ((2 * μ) ^ μ) * (s + 1) ^ (-μ) := by
  have h1mlam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
  have hs1_pos : 0 < s + 1 := by linarith
  have hnonneg : 0 ≤ lam ^ μ * (1 - lam) ^ s :=
    mul_nonneg (Real.rpow_nonneg hlam.1 _) (Real.rpow_nonneg h1mlam _)
  rw [abs_of_nonneg hnonneg]
  by_cases hs1 : s ≤ 1
  · have hlam_le : lam ^ μ ≤ 1 := Real.rpow_le_one hlam.1 hlam.2 hμ.le
    have h1m_le : (1 - lam) ^ s ≤ 1 := Real.rpow_le_one h1mlam (by linarith [hlam.1]) hs
    have hprod_le : lam ^ μ * (1 - lam) ^ s ≤ 1 := by
      calc lam ^ μ * (1 - lam) ^ s ≤ 1 * 1 := mul_le_mul hlam_le h1m_le
            (Real.rpow_nonneg h1mlam _) zero_le_one
        _ = 1 := one_mul 1
    have hpow_ge : (2 : ℝ) ^ (-μ) ≤ (s + 1) ^ (-μ) :=
      Real.rpow_le_rpow_of_nonpos hs1_pos (by linarith) (by linarith)
    have h2_le : 1 ≤ (2 : ℝ) ^ μ * (s + 1) ^ (-μ) := by
      calc (1 : ℝ) = (2 : ℝ) ^ μ * (2 : ℝ) ^ (-μ) := by
            rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
        _ ≤ (2 : ℝ) ^ μ * (s + 1) ^ (-μ) :=
            mul_le_mul_of_nonneg_left hpow_ge (Real.rpow_nonneg zero_le_two _)
    exact hprod_le.trans (h2_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hs1_pos.le _)))
  · have hs_gt1 : 1 < s := lt_of_not_ge hs1
    have hs_pos : 0 < s := lt_trans zero_lt_one hs_gt1
    have hlam0 : 0 ≤ lam := hlam.1
    let u : ℝ := s * lam / μ
    have hu_nonneg : 0 ≤ u := by dsimp only [u]; positivity
    have h1m_exp : (1 - lam) ^ s ≤ Real.exp (-(s * lam)) := by
      have h1 : 1 - lam ≤ Real.exp (-lam) := by linarith [Real.add_one_le_exp (-lam)]
      calc (1 - lam) ^ s ≤ (Real.exp (-lam)) ^ s := Real.rpow_le_rpow h1mlam h1 hs
        _ = Real.exp (-(s * lam)) := by rw [← Real.exp_mul]; ring_nf
    have hu_exp : u ^ μ ≤ Real.exp (s * lam - μ) := by
      have h1 : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
      calc u ^ μ ≤ (Real.exp (u - 1)) ^ μ := Real.rpow_le_rpow hu_nonneg h1 hμ.le
        _ = Real.exp (s * lam - μ) := by
            rw [← Real.exp_mul]
            congr 1
            dsimp only [u]
            field_simp [hμ.ne']
    have hu_prod : u ^ μ * (1 - lam) ^ s ≤ 1 := by
      calc u ^ μ * (1 - lam) ^ s
          ≤ Real.exp (s * lam - μ) * Real.exp (-(s * lam)) :=
            mul_le_mul hu_exp h1m_exp (Real.rpow_nonneg h1mlam _) (Real.exp_pos _).le
        _ = Real.exp (-μ) := by rw [← Real.exp_add]; ring_nf
        _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hfactor : lam ^ μ * (1 - lam) ^ s = (μ / s) ^ μ * (u ^ μ * (1 - lam) ^ s) := by
      have hu_split : u ^ μ = (s / μ) ^ μ * lam ^ μ := by
        rw [show u = (s / μ) * lam by dsimp only [u]; ring, Real.mul_rpow (by positivity) hlam.1]
      rw [hu_split, ← mul_assoc, ← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
        show (μ / s) * (s / μ) = 1 by field_simp [hs_pos.ne', hμ.ne'], Real.one_rpow, one_mul]
    have hmain : lam ^ μ * (1 - lam) ^ s ≤ μ ^ μ * s ^ (-μ) := by
      calc lam ^ μ * (1 - lam) ^ s
          = (μ / s) ^ μ * (u ^ μ * (1 - lam) ^ s) := hfactor
        _ ≤ (μ / s) ^ μ * 1 := mul_le_mul_of_nonneg_left hu_prod (by positivity)
        _ = μ ^ μ * s ^ (-μ) := by
            rw [mul_one, Real.div_rpow hμ.le hs_pos.le, div_eq_mul_inv, Real.rpow_neg hs_pos.le]
    have hs_cmp : (2 * s) ^ (-μ) ≤ (s + 1) ^ (-μ) :=
      Real.rpow_le_rpow_of_nonpos hs1_pos (by linarith) (by linarith)
    have hcomp : μ ^ μ * s ^ (-μ) ≤ (2 * μ) ^ μ * (s + 1) ^ (-μ) := by
      have heq : μ ^ μ * s ^ (-μ) = (2 * μ) ^ μ * (2 * s) ^ (-μ) := by
        rw [Real.mul_rpow two_pos.le hμ.le, Real.mul_rpow two_pos.le hs_pos.le,
          Real.rpow_neg two_pos.le]
        have hcancel : (2 : ℝ) ^ μ * ((2 : ℝ) ^ μ)⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.rpow_pos_of_pos two_pos μ).ne'
        linear_combination μ ^ μ * s ^ (-μ) * hcancel.symm
      rw [heq]
      exact mul_le_mul_of_nonneg_left hs_cmp (by positivity)
    exact (hmain.trans hcomp).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hs1_pos.le _))

/-- Natural-exponent Landweber weighted decay bound on `[0, 1]`: for `0 < μ`, `k : ℕ`, and
`lam ∈ [0, 1]`,
`|lam ^ μ * (1 - lam) ^ k| ≤ max (2 ^ μ) ((2 * μ) ^ μ) * (k + 1) ^ (-μ)`. -/
theorem abs_rpow_mul_one_sub_pow_le {μ : ℝ} (hμ : 0 < μ) (k : ℕ) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    |lam ^ μ * (1 - lam) ^ k| ≤ max (2 ^ μ) ((2 * μ) ^ μ) * ((k : ℝ) + 1) ^ (-μ) := by
  simpa only [Real.rpow_natCast] using
    abs_rpow_mul_one_sub_rpow_le hμ (Nat.cast_nonneg k) hlam

/-- Existential Landweber weighted decay bound on `[0, 1]`: for every `0 < μ`, there exists a
constant `c > 0` depending only on `μ` such that for all `k : ℕ` and `lam ∈ [0, 1]`,
`|lam ^ μ * (1 - lam) ^ k| ≤ c * (k + 1) ^ (-μ)`. -/
theorem exists_abs_rpow_mul_one_sub_pow_le {μ : ℝ} (hμ : 0 < μ) :
    ∃ c > 0, ∀ (k : ℕ) {lam : ℝ}, lam ∈ Set.Icc (0 : ℝ) 1 →
      |lam ^ μ * (1 - lam) ^ k| ≤ c * ((k : ℝ) + 1) ^ (-μ) :=
  ⟨max (2 ^ μ) ((2 * μ) ^ μ),
    lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos μ) (le_max_left _ _),
    fun k _ hlam ↦ abs_rpow_mul_one_sub_pow_le hμ k hlam⟩

end LandweberRates

/-! ### 3. Semi-Saturation Scalar Residual Bounds -/

section SemiSaturation

/-- Explicit constant in the optimal-order scalar residual decay estimate for
`0 < μ ≤ (β + 1) / 4`. -/
def nesterovOptimalRateConst (β μ : ℝ) : ℝ :=
  max 1 (gegenbauerDecayConst ((β + 1) / 2) ^ (4 * μ / (β + 1)) * 2 ^ (2 * μ))

/-- Definitional formula for `nesterovOptimalRateConst`. -/
theorem nesterovOptimalRateConst_def (β μ : ℝ) :
    nesterovOptimalRateConst β μ =
      max 1 (gegenbauerDecayConst ((β + 1) / 2) ^ (4 * μ / (β + 1)) * 2 ^ (2 * μ)) := rfl

/-- Strict positivity of `nesterovOptimalRateConst` for all `β` and `μ`. -/
theorem nesterovOptimalRateConst_pos (β μ : ℝ) : 0 < nesterovOptimalRateConst β μ := by
  rw [nesterovOptimalRateConst_def]
  exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- Optimal-order scalar residual decay bound on `[0, 1]`: for `-1 < β`, `0 < μ`,
`μ ≤ (β + 1) / 4`, `1 ≤ k`, and `lam ∈ [0, 1]`,
`|lam ^ μ * r_k(lam)| ≤ nesterovOptimalRateConst β μ * k ^ (-(2 * μ))`. -/
theorem abs_rpow_mul_eval_nesterovResidualPoly_le_optimal {β μ : ℝ} (hβ : -1 < β) (hμ : 0 < μ)
    (hμβ : μ ≤ (β + 1) / 4) {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    |lam ^ μ * (nesterovResidualPoly (nesterovAlpha β) k).eval lam| ≤
      nesterovOptimalRateConst β μ * (k : ℝ) ^ (-(2 * μ)) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hr1 : |(nesterovResidualPoly (nesterovAlpha β) 1).eval lam| ≤ 1 :=
      abs_eval_nesterovResidualPoly_le_one hβ 1 hlam
    have hlam_le : lam ^ μ ≤ 1 := Real.rpow_le_one hlam.1 hlam.2 hμ.le
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hlam.1 _)]
    have hprod : lam ^ μ * |(nesterovResidualPoly (nesterovAlpha β) 1).eval lam| ≤ 1 := by
      calc lam ^ μ * |(nesterovResidualPoly (nesterovAlpha β) 1).eval lam| ≤ 1 * 1 :=
            mul_le_mul hlam_le hr1 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have h1_le : (1 : ℝ) ≤ nesterovOptimalRateConst β μ := by
      rw [nesterovOptimalRateConst_def]
      exact le_max_left _ _
    simpa only [Nat.cast_one, Real.one_rpow, mul_one] using hprod.trans h1_le
  · have hm_pos : 1 ≤ k - 1 := by omega
    have hm_real : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm_pos
    have hk_real : (0 : ℝ) < (k : ℝ) := by positivity
    have hβ1 : 0 < β + 1 := by linarith
    let ν : ℝ := (β + 1) / 4
    let θ : ℝ := 4 * μ / (β + 1)
    have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
    have hθ_le : θ ≤ 1 := by
      dsimp only [θ]
      rw [div_le_one hβ1]
      linarith
    let Q : ℝ :=
      (gegenbauerPoly ℝ ((β + 1) / 2) (k - 1)).eval (Real.sqrt (1 - lam)) /
        (gegenbauerPoly ℝ ((β + 1) / 2) (k - 1)).eval 1
    have hQ_le : |Q| ≤ 1 := abs_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_one hβ k hlam
    have hQ_rpow : |Q| ≤ |Q| ^ θ := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg Q) hQ_le hθ_pos.le hθ_le
    have h1mlam : (1 - lam) ^ (((k : ℝ) + 1) / 2) ≤ 1 :=
      Real.rpow_le_one (sub_nonneg.mpr hlam.2) (by linarith [hlam.1]) (by positivity)
    have h1mlam_nonneg : 0 ≤ (1 - lam) ^ (((k : ℝ) + 1) / 2) :=
      Real.rpow_nonneg (sub_nonneg.mpr hlam.2) _
    have hrep := eval_nesterovResidualPoly_eq_gegenbauer hβ hk hlam.2
    have hsplit : |lam ^ μ * (nesterovResidualPoly (nesterovAlpha β) k).eval lam| ≤
        lam ^ μ * |Q| := by
      rw [hrep, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hlam.1 _),
        abs_of_nonneg h1mlam_nonneg]
      calc lam ^ μ * ((1 - lam) ^ (((k : ℝ) + 1) / 2) * |Q|)
          ≤ lam ^ μ * (1 * |Q|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1mlam (abs_nonneg Q))
              (Real.rpow_nonneg hlam.1 _)
        _ = lam ^ μ * |Q| := by rw [one_mul]
    have hlam_pow : lam ^ μ = (lam ^ ν) ^ θ := by
      rw [← Real.rpow_mul hlam.1]
      congr 1
      dsimp only [ν, θ]
      field_simp [hβ1.ne']
    have hinterp : lam ^ μ * |Q| ≤ |lam ^ ν * Q| ^ θ := by
      calc lam ^ μ * |Q| ≤ (lam ^ ν) ^ θ * |Q| ^ θ := by
            rw [hlam_pow]
            exact mul_le_mul_of_nonneg_left hQ_rpow (Real.rpow_nonneg (Real.rpow_nonneg hlam.1 _) _)
        _ = (lam ^ ν * |Q|) ^ θ := (Real.mul_rpow (Real.rpow_nonneg hlam.1 _) (abs_nonneg Q)).symm
        _ = |lam ^ ν * Q| ^ θ := by
            rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hlam.1 _)]
    have hgeg :=
      abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_of_neg_one_lt hβ hm_pos hlam
    have hgeg_pow : |lam ^ ν * Q| ^ θ ≤
        gegenbauerDecayConst ((β + 1) / 2) ^ θ *
          (((k - 1 : ℕ) : ℝ) ^ (-(2 * ν))) ^ θ := by
      calc |lam ^ ν * Q| ^ θ
          ≤ (gegenbauerDecayConst ((β + 1) / 2) *
              ((k - 1 : ℕ) : ℝ) ^ (-(2 * ν))) ^ θ :=
            Real.rpow_le_rpow (abs_nonneg _) hgeg hθ_pos.le
        _ = gegenbauerDecayConst ((β + 1) / 2) ^ θ *
              (((k - 1 : ℕ) : ℝ) ^ (-(2 * ν))) ^ θ :=
            Real.mul_rpow (gegenbauerDecayConst_pos (by linarith)).le (by positivity)
    have hexp_m : (((k - 1 : ℕ) : ℝ) ^ (-(2 * ν))) ^ θ = ((k - 1 : ℕ) : ℝ) ^ (-(2 * μ)) := by
      rw [← Real.rpow_mul hm_real.le]
      congr 1
      dsimp only [ν, θ]
      field_simp [hβ1.ne']
    have hk_le_2m : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
      have hk_nat : k ≤ 2 * (k - 1) := by omega
      exact_mod_cast hk_nat
    have hm_rpow_le : ((k - 1 : ℕ) : ℝ) ^ (-(2 * μ)) ≤ 2 ^ (2 * μ) * (k : ℝ) ^ (-(2 * μ)) := by
      have hk2_pos : 0 < (k : ℝ) / 2 := by positivity
      have hk2_le : (k : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) := by linarith
      calc ((k - 1 : ℕ) : ℝ) ^ (-(2 * μ))
          ≤ ((k : ℝ) / 2) ^ (-(2 * μ)) :=
            Real.rpow_le_rpow_of_nonpos hk2_pos hk2_le (by linarith)
        _ = 2 ^ (2 * μ) * (k : ℝ) ^ (-(2 * μ)) := by
            rw [Real.div_rpow hk_real.le two_pos.le, div_eq_mul_inv, Real.rpow_neg two_pos.le,
              inv_inv, mul_comm]
    have hbound : lam ^ μ * |Q| ≤
        (gegenbauerDecayConst ((β + 1) / 2) ^ θ * 2 ^ (2 * μ)) * (k : ℝ) ^ (-(2 * μ)) := by
      calc lam ^ μ * |Q| ≤ |lam ^ ν * Q| ^ θ := hinterp
        _ ≤ gegenbauerDecayConst ((β + 1) / 2) ^ θ *
              (((k - 1 : ℕ) : ℝ) ^ (-(2 * ν))) ^ θ := hgeg_pow
        _ = gegenbauerDecayConst ((β + 1) / 2) ^ θ * ((k - 1 : ℕ) : ℝ) ^ (-(2 * μ)) := by
            rw [hexp_m]
        _ ≤ gegenbauerDecayConst ((β + 1) / 2) ^ θ *
              (2 ^ (2 * μ) * (k : ℝ) ^ (-(2 * μ))) :=
            mul_le_mul_of_nonneg_left hm_rpow_le
              (Real.rpow_nonneg (gegenbauerDecayConst_pos (by linarith)).le _)
        _ = (gegenbauerDecayConst ((β + 1) / 2) ^ θ * 2 ^ (2 * μ)) * (k : ℝ) ^ (-(2 * μ)) := by
            ring
    have hC_ge : gegenbauerDecayConst ((β + 1) / 2) ^ θ * 2 ^ (2 * μ) ≤
        nesterovOptimalRateConst β μ := by
      rw [nesterovOptimalRateConst_def]
      exact le_max_right _ _
    exact (hsplit.trans hbound).trans
      (mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hk_real.le _))

/-- Existential optimal-order scalar residual decay bound on `[0, 1]` for `-1 < β`, `0 < μ`, and
`μ ≤ (β + 1) / 4`. -/
theorem exists_abs_rpow_mul_eval_nesterovResidualPoly_le_optimal {β μ : ℝ} (hβ : -1 < β)
    (hμ : 0 < μ) (hμβ : μ ≤ (β + 1) / 4) :
    ∃ C > 0, ∀ (k : ℕ), 1 ≤ k → ∀ {lam : ℝ}, lam ∈ Set.Icc (0 : ℝ) 1 →
      |lam ^ μ * (nesterovResidualPoly (nesterovAlpha β) k).eval lam| ≤
        C * (k : ℝ) ^ (-(2 * μ)) :=
  ⟨nesterovOptimalRateConst β μ, nesterovOptimalRateConst_pos β μ,
    fun _ hk _ hlam ↦ abs_rpow_mul_eval_nesterovResidualPoly_le_optimal hβ hμ hμβ hk hlam⟩

/-- Explicit constant in the suboptimal-order scalar residual decay estimate for
`(β + 1) / 4 < μ`. -/
def nesterovSuboptimalRateConst (β μ : ℝ) : ℝ :=
  max 1 (max (2 ^ (μ - (β + 1) / 4)) ((2 * (μ - (β + 1) / 4)) ^ (μ - (β + 1) / 4)) *
    gegenbauerDecayConst ((β + 1) / 2) * 2 ^ (μ + (β + 1) / 4))

/-- Definitional formula for `nesterovSuboptimalRateConst`. -/
theorem nesterovSuboptimalRateConst_def (β μ : ℝ) :
    nesterovSuboptimalRateConst β μ =
      max 1 (max (2 ^ (μ - (β + 1) / 4)) ((2 * (μ - (β + 1) / 4)) ^ (μ - (β + 1) / 4)) *
        gegenbauerDecayConst ((β + 1) / 2) * 2 ^ (μ + (β + 1) / 4)) := rfl

/-- Strict positivity of `nesterovSuboptimalRateConst` for all `β` and `μ`. -/
theorem nesterovSuboptimalRateConst_pos (β μ : ℝ) : 0 < nesterovSuboptimalRateConst β μ := by
  rw [nesterovSuboptimalRateConst_def]
  exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- Suboptimal-order scalar residual decay bound on `[0, 1]`: for `-1 < β`, `(β + 1) / 4 < μ`,
`1 ≤ k`, and `lam ∈ [0, 1]`,
`|lam ^ μ * r_k(lam)| ≤ nesterovSuboptimalRateConst β μ * k ^ (-(μ + (β + 1) / 4))`. -/
theorem abs_rpow_mul_eval_nesterovResidualPoly_le_suboptimal {β μ : ℝ} (hβ : -1 < β)
    (hμβ : (β + 1) / 4 < μ) {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    |lam ^ μ * (nesterovResidualPoly (nesterovAlpha β) k).eval lam| ≤
      nesterovSuboptimalRateConst β μ * (k : ℝ) ^ (-(μ + (β + 1) / 4)) := by
  have hν : 0 < (β + 1) / 4 := by linarith
  have hμ : 0 < μ := by linarith
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hr1 : |(nesterovResidualPoly (nesterovAlpha β) 1).eval lam| ≤ 1 :=
      abs_eval_nesterovResidualPoly_le_one hβ 1 hlam
    have hlam_le : lam ^ μ ≤ 1 := Real.rpow_le_one hlam.1 hlam.2 hμ.le
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hlam.1 _)]
    have hprod : lam ^ μ * |(nesterovResidualPoly (nesterovAlpha β) 1).eval lam| ≤ 1 := by
      calc lam ^ μ * |(nesterovResidualPoly (nesterovAlpha β) 1).eval lam| ≤ 1 * 1 :=
            mul_le_mul hlam_le hr1 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have h1_le : (1 : ℝ) ≤ nesterovSuboptimalRateConst β μ := by
      rw [nesterovSuboptimalRateConst_def]
      exact le_max_left _ _
    simpa only [Nat.cast_one, Real.one_rpow, mul_one] using hprod.trans h1_le
  · have hm_pos : 1 ≤ k - 1 := by omega
    have hk_real : (0 : ℝ) < (k : ℝ) := by positivity
    let ν : ℝ := (β + 1) / 4
    let ρ : ℝ := μ - ν
    have hρ : 0 < ρ := by dsimp only [ρ, ν]; linarith
    let s : ℝ := ((k : ℝ) + 1) / 2
    have hs_nonneg : 0 ≤ s := by dsimp only [s]; positivity
    have hlam_split : lam ^ μ = lam ^ ρ * lam ^ ν := by
      rw [← Real.rpow_add' hlam.1 (by linarith)]
      congr 1
      dsimp only [ρ]
      ring
    have hrep := eval_nesterovResidualPoly_eq_gegenbauer hβ hk hlam.2
    have hprod_eq :
        |lam ^ μ * (nesterovResidualPoly (nesterovAlpha β) k).eval lam| =
          |lam ^ ρ * (1 - lam) ^ s| *
            |lam ^ ν *
              ((gegenbauerPoly ℝ ((β + 1) / 2) (k - 1)).eval (Real.sqrt (1 - lam)) /
                (gegenbauerPoly ℝ ((β + 1) / 2) (k - 1)).eval 1)| := by
      rw [hrep, hlam_split, ← abs_mul]
      congr 1
      dsimp only [s]
      ring
    have hlw := abs_rpow_mul_one_sub_rpow_le hρ hs_nonneg hlam
    have hgeg :=
      abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_of_neg_one_lt hβ hm_pos hlam
    have hk2_pos : 0 < (k : ℝ) / 2 := by positivity
    have hs1_le : (s + 1) ^ (-ρ) ≤ 2 ^ ρ * (k : ℝ) ^ (-ρ) := by
      have hk2_le_s1 : (k : ℝ) / 2 ≤ s + 1 := by dsimp only [s]; linarith
      calc (s + 1) ^ (-ρ) ≤ ((k : ℝ) / 2) ^ (-ρ) :=
            Real.rpow_le_rpow_of_nonpos hk2_pos hk2_le_s1 (by linarith)
        _ = 2 ^ ρ * (k : ℝ) ^ (-ρ) := by
            rw [Real.div_rpow hk_real.le two_pos.le, div_eq_mul_inv, Real.rpow_neg two_pos.le,
              inv_inv, mul_comm]
    have hm_le : ((k - 1 : ℕ) : ℝ) ^ (-(2 * ν)) ≤ 2 ^ (2 * ν) * (k : ℝ) ^ (-(2 * ν)) := by
      have hk_nat : k ≤ 2 * (k - 1) := by omega
      have hk_le_2m : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hk_nat
      have hk2_le_m : (k : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) := by linarith
      calc ((k - 1 : ℕ) : ℝ) ^ (-(2 * ν)) ≤ ((k : ℝ) / 2) ^ (-(2 * ν)) :=
            Real.rpow_le_rpow_of_nonpos hk2_pos hk2_le_m (by dsimp only [ν]; linarith)
        _ = 2 ^ (2 * ν) * (k : ℝ) ^ (-(2 * ν)) := by
            rw [Real.div_rpow hk_real.le two_pos.le, div_eq_mul_inv, Real.rpow_neg two_pos.le,
              inv_inv, mul_comm]
    have hlw' : |lam ^ ρ * (1 - lam) ^ s| ≤
        max (2 ^ ρ) ((2 * ρ) ^ ρ) * 2 ^ ρ * (k : ℝ) ^ (-ρ) := by
      calc |lam ^ ρ * (1 - lam) ^ s|
          ≤ max (2 ^ ρ) ((2 * ρ) ^ ρ) * (s + 1) ^ (-ρ) := hlw
        _ ≤ max (2 ^ ρ) ((2 * ρ) ^ ρ) * (2 ^ ρ * (k : ℝ) ^ (-ρ)) :=
            mul_le_mul_of_nonneg_left hs1_le (by positivity)
        _ = max (2 ^ ρ) ((2 * ρ) ^ ρ) * 2 ^ ρ * (k : ℝ) ^ (-ρ) := by ring
    have hgeg' :
        |lam ^ ν *
            ((gegenbauerPoly ℝ ((β + 1) / 2) (k - 1)).eval (Real.sqrt (1 - lam)) /
              (gegenbauerPoly ℝ ((β + 1) / 2) (k - 1)).eval 1)| ≤
          gegenbauerDecayConst ((β + 1) / 2) * 2 ^ (2 * ν) * (k : ℝ) ^ (-(2 * ν)) := by
      calc _ ≤ gegenbauerDecayConst ((β + 1) / 2) * ((k - 1 : ℕ) : ℝ) ^ (-(2 * ν)) := hgeg
        _ ≤ gegenbauerDecayConst ((β + 1) / 2) * (2 ^ (2 * ν) * (k : ℝ) ^ (-(2 * ν))) :=
            mul_le_mul_of_nonneg_left hm_le (gegenbauerDecayConst_pos (by linarith)).le
        _ = gegenbauerDecayConst ((β + 1) / 2) * 2 ^ (2 * ν) * (k : ℝ) ^ (-(2 * ν)) := by ring
    have h2_eq : 2 ^ ρ * 2 ^ (2 * ν) = (2 : ℝ) ^ (μ + ν) := by
      rw [← Real.rpow_add two_pos]
      congr 1
      dsimp only [ρ]
      ring
    have hk_eq : (k : ℝ) ^ (-ρ) * (k : ℝ) ^ (-(2 * ν)) = (k : ℝ) ^ (-(μ + ν)) := by
      rw [← Real.rpow_add hk_real]
      congr 1
      dsimp only [ρ]
      ring
    have hC_ge :
        max (2 ^ ρ) ((2 * ρ) ^ ρ) * gegenbauerDecayConst ((β + 1) / 2) * 2 ^ (μ + ν) ≤
          nesterovSuboptimalRateConst β μ := by
      rw [nesterovSuboptimalRateConst_def]
      exact le_max_right _ _
    calc |lam ^ μ * (nesterovResidualPoly (nesterovAlpha β) k).eval lam|
        ≤ (max (2 ^ ρ) ((2 * ρ) ^ ρ) * 2 ^ ρ * (k : ℝ) ^ (-ρ)) *
            (gegenbauerDecayConst ((β + 1) / 2) * 2 ^ (2 * ν) * (k : ℝ) ^ (-(2 * ν))) := by
          rw [hprod_eq]
          exact mul_le_mul hlw' hgeg' (abs_nonneg _) (by positivity)
      _ = (max (2 ^ ρ) ((2 * ρ) ^ ρ) * gegenbauerDecayConst ((β + 1) / 2) *
            (2 ^ ρ * 2 ^ (2 * ν))) * ((k : ℝ) ^ (-ρ) * (k : ℝ) ^ (-(2 * ν))) := by ring
      _ = (max (2 ^ ρ) ((2 * ρ) ^ ρ) * gegenbauerDecayConst ((β + 1) / 2) *
            2 ^ (μ + ν)) * (k : ℝ) ^ (-(μ + ν)) := by rw [h2_eq, hk_eq]
      _ ≤ nesterovSuboptimalRateConst β μ * (k : ℝ) ^ (-(μ + ν)) :=
          mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hk_real.le _)

/-- Existential suboptimal-order scalar residual decay bound on `[0, 1]` for `-1 < β` and
`(β + 1) / 4 < μ`. -/
theorem exists_abs_rpow_mul_eval_nesterovResidualPoly_le_suboptimal {β μ : ℝ} (hβ : -1 < β)
    (hμβ : (β + 1) / 4 < μ) :
    ∃ C > 0, ∀ (k : ℕ), 1 ≤ k → ∀ {lam : ℝ}, lam ∈ Set.Icc (0 : ℝ) 1 →
      |lam ^ μ * (nesterovResidualPoly (nesterovAlpha β) k).eval lam| ≤
        C * (k : ℝ) ^ (-(μ + (β + 1) / 4)) :=
  ⟨nesterovSuboptimalRateConst β μ, nesterovSuboptimalRateConst_pos β μ,
    fun _ hk _ hlam ↦ abs_rpow_mul_eval_nesterovResidualPoly_le_suboptimal hβ hμβ hk hlam⟩

/-- Sharpness of `1 ≤ k` in the scalar residual decay bounds: at `k = 0` and `lam = 1`,
`|1 ^ μ * r_0(1)| = 1` whereas `C * (0 : ℝ) ^ (-p) = 0` for every `0 < p` and `C : ℝ`. -/
theorem not_abs_rpow_mul_eval_nesterovResidualPoly_le_zero (β μ C : ℝ) {p : ℝ} (hp : 0 < p) :
    ¬ |(1 : ℝ) ^ μ * (nesterovResidualPoly (nesterovAlpha β) 0).eval 1| ≤
      C * ((0 : ℕ) : ℝ) ^ (-p) := by
  rw [Real.one_rpow, nesterovResidualPoly_zero, eval_one, mul_one, abs_one, Nat.cast_zero,
    Real.zero_rpow (by linarith : -p ≠ 0), mul_zero]
  norm_num

end SemiSaturation

end PolynomialRates

/-! ### 4. Hilbert-Space Operator and Exact-Data Source-Condition Bounds -/

section OperatorRates

open ContinuousLinearMap Filter Topology
open scoped InnerProduct InnerProductSpace

section OperatorBounds

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

private lemma isPositive_restrictScalars_adjoint_comp_self (A : X →L[𝕜] Y) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 X
    ((A† ∘L A).restrictScalars ℝ).IsPositive := by
  intro _
  rw [isPositive_def']
  refine ⟨isSelfAdjoint_restrictScalars_iff.2 (isPositive_adjoint_comp_self A).isSelfAdjoint, ?_⟩
  intro x
  exact (isPositive_adjoint_comp_self A).re_inner_nonneg_left x

private lemma nonneg_restrictScalars_adjoint_comp_self (A : X →L[𝕜] Y) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 X
    0 ≤ (A† ∘L A).restrictScalars ℝ := by
  intro _
  exact nonneg_iff_isPositive.mpr (isPositive_restrictScalars_adjoint_comp_self A)

/-- When `‖A† ∘L A‖ ≤ 1`, the real spectrum of `(A† ∘L A).restrictScalars ℝ` (on the realified
Hilbert space `InnerProductSpace.rclikeToReal 𝕜 X`) is contained in `[0, 1]`. -/
theorem spectrum_restrictScalars_adjoint_comp_self_subset {A : X →L[𝕜] Y} (hA : ‖A† ∘L A‖ ≤ 1) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 X
    spectrum ℝ ((A† ∘L A).restrictScalars ℝ) ⊆ Set.Icc (0 : ℝ) 1 := by
  intro _ t ht
  have hpos := isPositive_restrictScalars_adjoint_comp_self A
  have hT0 : 0 ≤ (A† ∘L A).restrictScalars ℝ := nonneg_iff_isPositive.mpr hpos
  have hTsa : IsSelfAdjoint ((A† ∘L A).restrictScalars ℝ) := hpos.isSelfAdjoint
  have hTnorm : ‖(A† ∘L A).restrictScalars ℝ‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    simpa only [one_mul, coe_restrictScalars'] using
      ((A† ∘L A).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hA)
  have hle : ‖t‖ ≤ ‖(A† ∘L A).restrictScalars ℝ‖ :=
    IsometricContinuousFunctionalCalculus.norm_spectrum_le
      ((A† ∘L A).restrictScalars ℝ) ht hTsa
  rw [Real.norm_eq_abs] at hle
  exact ⟨spectrum_nonneg_of_nonneg hT0 ht, (le_abs_self t).trans (hle.trans hTnorm)⟩

/-- Continuous functional calculus composition for positive fractional powers on
`(A† ∘L A).restrictScalars ℝ`: for `0 < μ` and any vector `v : X`,
`r_k((A† ∘L A).restrictScalars ℝ) ((A† ∘L A).restrictScalars ℝ ^ μ v)` equals
`(r_k(·) * · ^ μ)((A† ∘L A).restrictScalars ℝ) v`. -/
theorem cfc_nesterovResidualPoly_mul_rpow_eq_cfc (α : ℕ → ℝ) (A : X →L[𝕜] Y)
    {μ : ℝ} (hμ : 0 < μ) (k : ℕ) (v : X) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 X
    cfc (nesterovResidualPoly α k).eval ((A† ∘L A).restrictScalars ℝ)
        ((((A† ∘L A).restrictScalars ℝ) ^ μ) v) =
      cfc (fun t : ℝ ↦ (nesterovResidualPoly α k).eval t * t ^ μ)
        ((A† ∘L A).restrictScalars ℝ) v := by
  intro _
  let T : X →L[ℝ] X := (A† ∘L A).restrictScalars ℝ
  have hT0 : 0 ≤ T := nonneg_restrictScalars_adjoint_comp_self A
  have hrpow : T ^ μ = cfc (fun t : ℝ ↦ t ^ μ) T := CFC.rpow_eq_cfc_real hT0
  have hcont_poly : ContinuousOn (nesterovResidualPoly α k).eval (spectrum ℝ T) := by
    fun_prop
  have hcont_rpow : ContinuousOn (fun t : ℝ ↦ t ^ μ) (spectrum ℝ T) :=
    (Real.continuous_rpow_const hμ.le).continuousOn
  have hmul :
      cfc (nesterovResidualPoly α k).eval T * cfc (fun t : ℝ ↦ t ^ μ) T =
        cfc (fun t : ℝ ↦ (nesterovResidualPoly α k).eval t * t ^ μ) T :=
    (cfc_mul _ _ T hcont_poly hcont_rpow).symm
  rw [hrpow, ← mul_apply_eq_comp, hmul]

private lemma norm_cfc_nesterovResidualPoly_mul_rpow_le_of_scalar {β μ C : ℝ} {A : X →L[𝕜] Y}
    (hA : ‖A† ∘L A‖ ≤ 1) (hμ : 0 < μ) (hC : 0 ≤ C) (k : ℕ)
    (hscalar : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |t ^ μ * (nesterovResidualPoly (nesterovAlpha β) k).eval t| ≤ C)
    (v : X) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 X
    ‖cfc (nesterovResidualPoly (nesterovAlpha β) k).eval
        ((A† ∘L A).restrictScalars ℝ) ((((A† ∘L A).restrictScalars ℝ) ^ μ) v)‖ ≤
      C * ‖v‖ := by
  intro _
  rw [cfc_nesterovResidualPoly_mul_rpow_eq_cfc (nesterovAlpha β) A hμ k v]
  let T : X →L[ℝ] X := (A† ∘L A).restrictScalars ℝ
  have hspec := spectrum_restrictScalars_adjoint_comp_self_subset hA
  have hcfc : ‖cfc (fun t : ℝ ↦
      (nesterovResidualPoly (nesterovAlpha β) k).eval t * t ^ μ) T‖ ≤ C := by
    refine norm_cfc_le hC fun t ht ↦ ?_
    rw [Real.norm_eq_abs, mul_comm]
    exact hscalar t (hspec ht)
  exact (le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hcfc (norm_nonneg v))

/-- Optimal-order operator residual bound under a fractional power source vector: for `-1 < β`,
`‖A† ∘L A‖ ≤ 1`, `0 < μ ≤ (β + 1) / 4`, `1 ≤ k`, and any `v : X`,
`‖r_k((A† ∘L A).restrictScalars ℝ) ((A† ∘L A).restrictScalars ℝ ^ μ v)‖ ≤
  nesterovOptimalRateConst β μ * k ^ (-(2 * μ)) * ‖v‖`. -/
theorem norm_cfc_nesterovResidualPoly_mul_rpow_le_optimal {β μ : ℝ} (hβ : -1 < β)
    {A : X →L[𝕜] Y} (hA : ‖A† ∘L A‖ ≤ 1) (hμ : 0 < μ) (hμβ : μ ≤ (β + 1) / 4)
    {k : ℕ} (hk : 1 ≤ k) (v : X) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 X
    ‖cfc (nesterovResidualPoly (nesterovAlpha β) k).eval
        ((A† ∘L A).restrictScalars ℝ) ((((A† ∘L A).restrictScalars ℝ) ^ μ) v)‖ ≤
      nesterovOptimalRateConst β μ * (k : ℝ) ^ (-(2 * μ)) * ‖v‖ := by
  have hC : 0 ≤ nesterovOptimalRateConst β μ * (k : ℝ) ^ (-(2 * μ)) :=
    mul_nonneg (nesterovOptimalRateConst_pos β μ).le
      (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  exact norm_cfc_nesterovResidualPoly_mul_rpow_le_of_scalar hA hμ hC k
    (fun t ht ↦ abs_rpow_mul_eval_nesterovResidualPoly_le_optimal hβ hμ hμβ hk ht) v

/-- Suboptimal-order operator residual bound under a fractional power source vector: for `-1 < β`,
`‖A† ∘L A‖ ≤ 1`, `(β + 1) / 4 < μ`, `1 ≤ k`, and any `v : X`,
`‖r_k((A† ∘L A).restrictScalars ℝ) ((A† ∘L A).restrictScalars ℝ ^ μ v)‖ ≤
  nesterovSuboptimalRateConst β μ * k ^ (-(μ + (β + 1) / 4)) * ‖v‖`. -/
theorem norm_cfc_nesterovResidualPoly_mul_rpow_le_suboptimal {β μ : ℝ} (hβ : -1 < β)
    {A : X →L[𝕜] Y} (hA : ‖A† ∘L A‖ ≤ 1) (hμβ : (β + 1) / 4 < μ)
    {k : ℕ} (hk : 1 ≤ k) (v : X) :
    let _ := InnerProductSpace.rclikeToReal 𝕜 X
    ‖cfc (nesterovResidualPoly (nesterovAlpha β) k).eval
        ((A† ∘L A).restrictScalars ℝ) ((((A† ∘L A).restrictScalars ℝ) ^ μ) v)‖ ≤
      nesterovSuboptimalRateConst β μ * (k : ℝ) ^ (-(μ + (β + 1) / 4)) * ‖v‖ := by
  have hμ : 0 < μ := by linarith
  have hC : 0 ≤ nesterovSuboptimalRateConst β μ * (k : ℝ) ^ (-(μ + (β + 1) / 4)) :=
    mul_nonneg (nesterovSuboptimalRateConst_pos β μ).le
      (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  exact norm_cfc_nesterovResidualPoly_mul_rpow_le_of_scalar hA hμ hC k
    (fun t ht ↦ abs_rpow_mul_eval_nesterovResidualPoly_le_suboptimal hβ hμβ hk ht) v

/-- Optimal-order exact-data error bound: if `-1 < β`, `‖A† ∘L A‖ ≤ 1`, `0 < μ ≤ (β + 1) / 4`,
`x_dag = ((A† ∘L A).restrictScalars ℝ ^ μ) ω`, and `1 ≤ k`, then
`‖x_k(A x_dag) - x_dag‖ ≤ nesterovOptimalRateConst β μ * k ^ (-(2 * μ)) * ‖ω‖`. -/
theorem norm_nesterovIterate_apply_sub_le_optimal {β μ : ℝ} (hβ : -1 < β)
    {A : X →L[𝕜] Y} (hA : ‖A† ∘L A‖ ≤ 1) (hμ : 0 < μ) (hμβ : μ ≤ (β + 1) / 4)
    {x_dag ω : X}
    (hsrc : let _ := InnerProductSpace.rclikeToReal 𝕜 X
      x_dag = (((A† ∘L A).restrictScalars ℝ) ^ μ) ω)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖nesterovIterate (nesterovAlpha β) A (A x_dag) k - x_dag‖ ≤
      nesterovOptimalRateConst β μ * (k : ℝ) ^ (-(2 * μ)) * ‖ω‖ := by
  have hres := nesterovIterate_apply_sub_eq_neg_cfc_restrictScalars
    (nesterovAlpha β) A x_dag k
  dsimp only at hres hsrc
  rw [hres, norm_neg, hsrc]
  exact norm_cfc_nesterovResidualPoly_mul_rpow_le_optimal hβ hA hμ hμβ hk ω

/-- Suboptimal-order exact-data error bound: if `-1 < β`, `‖A† ∘L A‖ ≤ 1`, `(β + 1) / 4 < μ`,
`x_dag = ((A† ∘L A).restrictScalars ℝ ^ μ) ω`, and `1 ≤ k`, then
`‖x_k(A x_dag) - x_dag‖ ≤ nesterovSuboptimalRateConst β μ * k ^ (-(μ + (β + 1) / 4)) * ‖ω‖`. -/
theorem norm_nesterovIterate_apply_sub_le_suboptimal {β μ : ℝ} (hβ : -1 < β)
    {A : X →L[𝕜] Y} (hA : ‖A† ∘L A‖ ≤ 1) (hμβ : (β + 1) / 4 < μ)
    {x_dag ω : X}
    (hsrc : let _ := InnerProductSpace.rclikeToReal 𝕜 X
      x_dag = (((A† ∘L A).restrictScalars ℝ) ^ μ) ω)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖nesterovIterate (nesterovAlpha β) A (A x_dag) k - x_dag‖ ≤
      nesterovSuboptimalRateConst β μ * (k : ℝ) ^ (-(μ + (β + 1) / 4)) * ‖ω‖ := by
  have hres := nesterovIterate_apply_sub_eq_neg_cfc_restrictScalars
    (nesterovAlpha β) A x_dag k
  dsimp only at hres hsrc
  rw [hres, norm_neg, hsrc]
  exact norm_cfc_nesterovResidualPoly_mul_rpow_le_suboptimal hβ hA hμβ hk ω

end OperatorBounds

/-! ### 5. A Priori Convergence Rates, Schedule Witness, and Counterexample -/

section APrioriRates

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

private lemma apriori_rate_of_bound {β M q c₁ c₂ : ℝ} (hβ : -1 < β)
    {A : X →L[𝕜] Y} (hA : ‖A† ∘L A‖ ≤ 1) {y : Y} {x_dag : X} (hx : A x_dag = y)
    {yδ : ℝ → Y} (hyδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖yδ δ - y‖ ≤ δ)
    (hM : 0 ≤ M) (hq : 0 < q)
    (hrate : ∀ {k : ℕ}, 1 ≤ k →
      ‖nesterovIterate (nesterovAlpha β) A (A x_dag) k - x_dag‖ ≤ M * (k : ℝ) ^ (-q))
    (hc1 : 0 < c₁) (hc2 : 0 < c₂) {k : ℝ → ℕ}
    (hk : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      c₁ * δ ^ (-(1 / (q + 1))) ≤ (k δ : ℝ) ∧ (k δ : ℝ) ≤ c₂ * δ ^ (-(1 / (q + 1)))) :
    ∃ C > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ‖nesterovIterate (nesterovAlpha β) A (yδ δ) (k δ) - x_dag‖ ≤
        C * δ ^ (q / (q + 1)) := by
  let p : ℝ := 1 / (q + 1)
  have hp : 0 < p := by dsimp only [p]; positivity
  let δ₀ : ℝ := c₁ ^ (1 / p)
  have hδ₀ : 0 < δ₀ := Real.rpow_pos_of_pos hc1 (1 / p)
  have hIoo : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Set.Ioo (0 : ℝ) δ₀ := Ioo_mem_nhdsGT hδ₀
  refine ⟨Real.sqrt 2 * c₂ + M * c₁ ^ (-q), by positivity, ?_⟩
  filter_upwards [hyδ, hk, hIoo] with δ hδ hkδ hδ_mem
  have hδ_pos : 0 < δ := hδ_mem.1
  have hδp_lt : δ ^ p < c₁ := by
    calc δ ^ p < δ₀ ^ p := Real.rpow_lt_rpow hδ_pos.le hδ_mem.2 hp
      _ = c₁ := by dsimp only [δ₀]; rw [one_div, Real.rpow_inv_rpow hc1.le hp.ne']
  have h1_lt_low : 1 < c₁ * δ ^ (-p) := by
    have hmul : δ ^ p * δ ^ (-p) < c₁ * δ ^ (-p) :=
      mul_lt_mul_of_pos_right hδp_lt (Real.rpow_pos_of_pos hδ_pos (-p))
    rwa [← Real.rpow_add hδ_pos, add_neg_cancel, Real.rpow_zero] at hmul
  have hk_ge_one : 1 ≤ k δ := by
    have h1 : (1 : ℝ) ≤ (k δ : ℝ) := h1_lt_low.le.trans hkδ.1
    exact_mod_cast h1
  have hstab :
      ‖nesterovIterate (nesterovAlpha β) A (yδ δ) (k δ) -
          nesterovIterate (nesterovAlpha β) A y (k δ)‖ ≤
        Real.sqrt 2 * c₂ * δ ^ (q / (q + 1)) := by
    have h1 := norm_sub_nesterovIterate_le hβ hA hδ (k δ)
    have hk_ub : Real.sqrt 2 * (k δ : ℝ) * δ ≤ Real.sqrt 2 * (c₂ * δ ^ (-p)) * δ := by
      gcongr
      exact hkδ.2
    have hδ_exp : δ ^ (-p) * δ = δ ^ (q / (q + 1)) := by
      nth_rw 2 [← Real.rpow_one δ]
      rw [← Real.rpow_add hδ_pos]
      congr 1
      dsimp only [p]
      field_simp [show q + 1 ≠ 0 by linarith]
      ring
    refine h1.trans (hk_ub.trans_eq ?_)
    rw [← hδ_exp]
    ring
  have happ :
      ‖nesterovIterate (nesterovAlpha β) A y (k δ) - x_dag‖ ≤
        M * c₁ ^ (-q) * δ ^ (q / (q + 1)) := by
    rw [← hx]
    have h1 := hrate hk_ge_one
    have hlow_pos : 0 < c₁ * δ ^ (-p) := mul_pos hc1 (Real.rpow_pos_of_pos hδ_pos _)
    have hk_pow : (k δ : ℝ) ^ (-q) ≤ (c₁ * δ ^ (-p)) ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos hlow_pos hkδ.1 (by linarith)
    have hrhs_eq : (c₁ * δ ^ (-p)) ^ (-q) = c₁ ^ (-q) * δ ^ (q / (q + 1)) := by
      rw [Real.mul_rpow hc1.le (Real.rpow_nonneg hδ_pos.le _), ← Real.rpow_mul hδ_pos.le]
      congr 2
      dsimp only [p]
      field_simp [show q + 1 ≠ 0 by linarith]
    calc ‖nesterovIterate (nesterovAlpha β) A (A x_dag) (k δ) - x_dag‖
        ≤ M * (k δ : ℝ) ^ (-q) := h1
      _ ≤ M * (c₁ * δ ^ (-p)) ^ (-q) := mul_le_mul_of_nonneg_left hk_pow hM
      _ = M * c₁ ^ (-q) * δ ^ (q / (q + 1)) := by rw [hrhs_eq]; ring
  calc ‖nesterovIterate (nesterovAlpha β) A (yδ δ) (k δ) - x_dag‖
      = ‖(nesterovIterate (nesterovAlpha β) A (yδ δ) (k δ) -
            nesterovIterate (nesterovAlpha β) A y (k δ)) +
          (nesterovIterate (nesterovAlpha β) A y (k δ) - x_dag)‖ := by
        congr 1; abel
    _ ≤ ‖nesterovIterate (nesterovAlpha β) A (yδ δ) (k δ) -
            nesterovIterate (nesterovAlpha β) A y (k δ)‖ +
          ‖nesterovIterate (nesterovAlpha β) A y (k δ) - x_dag‖ := norm_add_le _ _
    _ ≤ Real.sqrt 2 * c₂ * δ ^ (q / (q + 1)) + M * c₁ ^ (-q) * δ ^ (q / (q + 1)) :=
        add_le_add hstab happ
    _ = (Real.sqrt 2 * c₂ + M * c₁ ^ (-q)) * δ ^ (q / (q + 1)) := by ring

/-- **A priori convergence rate in the optimal regime**: if `-1 < β`, `‖A† ∘L A‖ ≤ 1`,
`0 < μ ≤ (β + 1) / 4`, `A x_dag = y`, `x_dag = ((A† ∘L A).restrictScalars ℝ ^ μ) ω`,
`‖yδ δ - y‖ ≤ δ` eventually as `δ → 0⁺`, and `k(δ)` satisfies the two-sided order bounds
`c₁ δ ^ (-(1 / (2 * μ + 1))) ≤ k δ ≤ c₂ δ ^ (-(1 / (2 * μ + 1)))` (`0 < c₁, c₂`), then
`‖x_{k(δ)}^{yδ δ} - x_dag‖ ≤ C δ ^ (2 * μ / (2 * μ + 1))` eventually as `δ → 0⁺`. -/
theorem apriori_rate_optimal {β μ c₁ c₂ : ℝ} (hβ : -1 < β)
    {A : X →L[𝕜] Y} (hA : ‖A† ∘L A‖ ≤ 1) (hμ : 0 < μ) (hμβ : μ ≤ (β + 1) / 4)
    {y : Y} {x_dag ω : X} (hx : A x_dag = y)
    (hsrc : let _ := InnerProductSpace.rclikeToReal 𝕜 X
      x_dag = (((A† ∘L A).restrictScalars ℝ) ^ μ) ω)
    {yδ : ℝ → Y} (hyδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖yδ δ - y‖ ≤ δ)
    (hc1 : 0 < c₁) (hc2 : 0 < c₂) {k : ℝ → ℕ}
    (hk : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      c₁ * δ ^ (-(1 / (2 * μ + 1))) ≤ (k δ : ℝ) ∧
        (k δ : ℝ) ≤ c₂ * δ ^ (-(1 / (2 * μ + 1)))) :
    ∃ C > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ‖nesterovIterate (nesterovAlpha β) A (yδ δ) (k δ) - x_dag‖ ≤
        C * δ ^ (2 * μ / (2 * μ + 1)) :=
  apriori_rate_of_bound hβ hA hx hyδ
    (mul_nonneg (nesterovOptimalRateConst_pos β μ).le (norm_nonneg ω))
    (by linarith)
    (fun hk1 ↦ (norm_nesterovIterate_apply_sub_le_optimal hβ hA hμ hμβ hsrc hk1).trans_eq
      (by ring))
    hc1 hc2 hk

/-- **A priori convergence rate in the suboptimal semi-saturation regime**: if `-1 < β`,
`‖A† ∘L A‖ ≤ 1`, `(β + 1) / 4 < μ`, `A x_dag = y`,
`x_dag = ((A† ∘L A).restrictScalars ℝ ^ μ) ω`, `‖yδ δ - y‖ ≤ δ` eventually as `δ → 0⁺`, and
`k(δ)` satisfies
`c₁ δ ^ (-(1 / (μ + (β + 1) / 4 + 1))) ≤ k δ ≤ c₂ δ ^ (-(1 / (μ + (β + 1) / 4 + 1)))`
(`0 < c₁, c₂`), then
`‖x_{k(δ)}^{yδ δ} - x_dag‖ ≤ C δ ^ ((μ + (β + 1) / 4) / (μ + (β + 1) / 4 + 1))`
eventually as `δ → 0⁺`. -/
theorem apriori_rate_suboptimal {β μ c₁ c₂ : ℝ} (hβ : -1 < β)
    {A : X →L[𝕜] Y} (hA : ‖A† ∘L A‖ ≤ 1) (hμβ : (β + 1) / 4 < μ)
    {y : Y} {x_dag ω : X} (hx : A x_dag = y)
    (hsrc : let _ := InnerProductSpace.rclikeToReal 𝕜 X
      x_dag = (((A† ∘L A).restrictScalars ℝ) ^ μ) ω)
    {yδ : ℝ → Y} (hyδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖yδ δ - y‖ ≤ δ)
    (hc1 : 0 < c₁) (hc2 : 0 < c₂) {k : ℝ → ℕ}
    (hk : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      c₁ * δ ^ (-(1 / (μ + (β + 1) / 4 + 1))) ≤ (k δ : ℝ) ∧
        (k δ : ℝ) ≤ c₂ * δ ^ (-(1 / (μ + (β + 1) / 4 + 1)))) :
    ∃ C > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ‖nesterovIterate (nesterovAlpha β) A (yδ δ) (k δ) - x_dag‖ ≤
        C * δ ^ ((μ + (β + 1) / 4) / (μ + (β + 1) / 4 + 1)) :=
  apriori_rate_of_bound hβ hA hx hyδ
    (mul_nonneg (nesterovSuboptimalRateConst_pos β μ).le (norm_nonneg ω))
    (by linarith)
    (fun hk1 ↦ (norm_nesterovIterate_apply_sub_le_suboptimal hβ hA hμβ hsrc hk1).trans_eq
      (by ring))
    hc1 hc2 hk

end APrioriRates

section ScheduleAndCounterexample

/-- For every `0 < p`, the ceiling schedule `k(δ) = ⌈δ ^ (-p)⌉` satisfies the two-sided order
bounds `1 * δ ^ (-p) ≤ k(δ) ≤ 2 * δ ^ (-p)` eventually as `δ → 0⁺`. -/
theorem eventually_ceil_rpow_neg_bounds {p : ℝ} (hp : 0 < p) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      1 * δ ^ (-p) ≤ (Nat.ceil (δ ^ (-p)) : ℝ) ∧
        (Nat.ceil (δ ^ (-p)) : ℝ) ≤ 2 * δ ^ (-p) := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
  have h1_le : 1 ≤ δ ^ (-p) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ.1 hδ.2.le (by linarith)
  have hceil_ge : δ ^ (-p) ≤ (Nat.ceil (δ ^ (-p)) : ℝ) := Nat.le_ceil _
  have hceil_lt : (Nat.ceil (δ ^ (-p)) : ℝ) < δ ^ (-p) + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  exact ⟨by linarith, by linarith⟩

end ScheduleAndCounterexample

end OperatorRates

end Papers.arxiv_2101_08168

end
