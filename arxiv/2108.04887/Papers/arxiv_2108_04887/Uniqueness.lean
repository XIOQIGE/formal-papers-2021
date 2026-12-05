module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Fefferman, "Invariant Curves for
   Degenerate Hyperbolic Maps of the Plane", arXiv:2108.04887, https://arxiv.org/abs/2108.04887.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04887.ShiftedEstimates

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Local Uniqueness of Invariant Curves (Assertion 9)

Formalizes Section 2.6 (``) of Charles Fefferman, *Invariant Curves for Degenerate
Hyperbolic Maps of the Plane* (`arXiv:2108.04887`).

## Main declarations

- `Papers.arxiv_2108_04887.assertion9_pos`: positive-interval uniqueness `F̃ x = F_N x` on
  `(0, δ]`.
- `Papers.arxiv_2108_04887.assertion9`: Section 2.6, Assertion 9 (``), proving that any
  curve `F̃` on `[0, δ̃]` continuous at `0`, satisfying `x ^ (-2/3) * F̃ x → 0` as `x → 0⁺`, and
  satisfying backward `Φ`-invariance coincides with `F_N` on `[0, δ]` for some `δ > 0`.
- `Papers.arxiv_2108_04887.assertion9_localPreimage`: local-preimage variant of Assertion 9 for
  curves `F̃` continuous at `0` on `[0, δ̃]` satisfying `x ^ (-2/3) * F̃ x → 0` as `x → 0⁺` and
  `(W̃ ∩ U) ∩ Φ ⁻¹' graphOn F̃ δ̃ ⊆ graphOn F̃ δ̃` on an open neighborhood `W̃` of `(0, 0)`.
- `Papers.arxiv_2108_04887.assertion9_zero_counterexample`: counterexample showing that the
  literal `[0, δ]` equality in Assertion 9 (``) fails at `x = 0` when continuity of `F̃`
  at `0` is omitted.

## Source correspondence

Corresponds to `main1.tex`:
- Section 2.6, Assertion 9 (``, `\eqref{eq:50}`–`\eqref{eq:53}`): `assertion9_pos`,
  `assertion9`, `assertion9_localPreimage`, `assertion9_zero_counterexample`.

## Formalization Notes

In `main1.tex` (Assertion 9, ``), the statement asserts
`F̃ = F_N` on `[0, δ]` assuming only `x ^ (-2/3) * F̃(x) → 0` as `x → 0⁺` and backward invariance
on `[0, δ̃]`, without continuity of `F̃` at `0` (while the proof proves `F̃(x₀) = 0` for
`x₀ > 0`). `assertion9_zero_counterexample` constructs an explicit map `Φ` satisfying
`IsDegenerateHyperbolic` and a discontinuous function `F̃` satisfying all unamended hypotheses of
`` for which `F̃ 0 = 1 ≠ 0 = F_N 0`. `assertion9_pos` proves the unamended conclusion on
`(0, δ]`, and `assertion9` proves the `[0, δ]` conclusion under
`ContinuousWithinAt F̃ (Icc 0 δ̃) 0`.
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2108_04887

/-! ### Helper Bounds and Two-Step Backward Contraction -/

/-- Weighted `x ^ (-2/3)` decay for `F_N` from `|F_N x| ≤ C_N * x ^ 3` and difference decay for
`yTilde = FTilde - F_N`. -/
private lemma tendsto_rpow_neg_two_thirds_mul_sub {δ_N C_N : ℝ} {F_N FTilde : ℝ → ℝ}
    (hδN : 0 < δ_N)
    (hFN_tang : ∀ x ∈ Icc 0 δ_N, |F_N x| ≤ C_N * x ^ 3)
    (hFTilde_lim : Tendsto (fun x : ℝ ↦ Real.rpow x (-(2 / 3 : ℝ)) * FTilde x) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ x ^ (-(2 / 3 : ℝ)) * (FTilde x - F_N x)) (𝓝[>] 0) (𝓝 0) := by
  have hFN_lim : Tendsto (fun x : ℝ ↦ x ^ (-(2 / 3 : ℝ)) * F_N x) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let B : ℝ := |C_N| + 1
    have hB : 0 < B := by positivity
    refine ⟨min (min δ_N 1) (ε / B), by positivity, fun x hx hdist ↦ ?_⟩
    rw [mem_Ioi] at hx
    rw [Real.dist_eq, sub_zero, abs_of_pos hx] at hdist
    have hx_δN : x ≤ δ_N := hdist.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hx_1 : x ≤ 1 := hdist.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hx_ε : x < ε / B := hdist.trans_le (min_le_right _ _)
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx _)]
    have hFNx : |F_N x| ≤ B * x ^ 3 := by
      have h1 := hFN_tang x ⟨hx.le, hx_δN⟩
      have h2 : C_N ≤ B := (le_abs_self C_N).trans (by dsimp only [B]; linarith)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    have hrpow_le : x ^ (-(2 / 3 : ℝ)) * x ^ 3 ≤ x := by
      have h3 : x ^ 3 = x ^ (3 : ℝ) := (Real.rpow_natCast x 3).symm
      rw [h3, ← Real.rpow_add hx]
      have hle : x ^ (-(2 / 3 : ℝ) + 3) ≤ x ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hx hx_1 (by norm_num)
      simpa using hle
    calc x ^ (-(2 / 3 : ℝ)) * |F_N x|
        ≤ x ^ (-(2 / 3 : ℝ)) * (B * x ^ 3) :=
          mul_le_mul_of_nonneg_left hFNx (Real.rpow_nonneg hx.le _)
      _ = B * (x ^ (-(2 / 3 : ℝ)) * x ^ 3) := by ring
      _ ≤ B * x := mul_le_mul_of_nonneg_left hrpow_le hB.le
      _ < B * (ε / B) := mul_lt_mul_of_pos_left hx_ε hB
      _ = ε := mul_div_cancel₀ ε hB.ne'
  simpa [mul_sub] using hFTilde_lim.sub hFN_lim

/-- From `x ^ (-2/3) * f x → 0` as `x → 0⁺`, deduce `f x → 0` as `x → 0⁺`. -/
private lemma tendsto_zero_of_rpow_neg_two_thirds_mul {f : ℝ → ℝ}
    (hf : Tendsto (fun x : ℝ ↦ Real.rpow x (-(2 / 3 : ℝ)) * f x) (𝓝[>] 0) (𝓝 0)) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  have hpow : Tendsto (fun x : ℝ ↦ Real.rpow x ((2 : ℝ) / 3)) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨min 1 (ε ^ 2), by positivity, fun x hx hdist ↦ ?_⟩
    rw [mem_Ioi] at hx
    rw [Real.dist_eq, sub_zero, abs_of_pos hx] at hdist
    have hx_le1 : x ≤ 1 := hdist.le.trans (min_le_left _ _)
    have hx_lt_sq : x < ε ^ 2 := hdist.trans_le (min_le_right _ _)
    have h1 : x ^ ((2 : ℝ) / 3) ≤ x ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hx hx_le1 (by norm_num)
    have h2 : x ^ ((1 : ℝ) / 2) < (ε ^ 2) ^ ((1 : ℝ) / 2) :=
      Real.rpow_lt_rpow hx.le hx_lt_sq (by norm_num)
    have h3 : (ε ^ 2) ^ ((1 : ℝ) / 2) = ε := by
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]
      norm_num
    have hpos0 : 0 < Real.rpow x ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hx _
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos0]
    exact h1.trans_lt (h2.trans_eq h3)
  have hprod := hpow.mul hf
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [mem_Ioi] at hx
  have hinv : x ^ ((2 : ℝ) / 3) * x ^ (-(2 / 3 : ℝ)) = 1 := by
    rw [← Real.rpow_add hx]
    norm_num
  calc x ^ ((2 : ℝ) / 3) * (x ^ (-(2 / 3 : ℝ)) * f x)
      = (x ^ ((2 : ℝ) / 3) * x ^ (-(2 / 3 : ℝ))) * f x := by ring
    _ = f x := by rw [hinv, one_mul]

/-- Auxiliary cube bound `(ε₀ * v ^ (2/3)) ^ 3` on `|yv|` when `v ≤ k * x`. -/
private lemma rpow_two_thirds_cube_mul_le {ε₀ k x v yv : ℝ}
    (hε₀ : 0 < ε₀) (hε1 : ε₀ ≤ 1) (hv : 0 < v) (hvk : v ≤ k * x)
    (hyv : |yv| ≤ ε₀ * v ^ ((2 : ℝ) / 3)) :
    |yv| ^ 3 ≤ k ^ 2 * ε₀ * x ^ 2 := by
  have h1 : |yv| ^ 3 ≤ (ε₀ * v ^ ((2 : ℝ) / 3)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hyv 3
  have h2 : (v ^ ((2 : ℝ) / 3)) ^ 3 = v ^ 2 := by
    rw [← Real.rpow_natCast (v ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul hv.le]
    norm_num
  have hε3 : ε₀ ^ 3 ≤ ε₀ := by
    calc ε₀ ^ 3 = ε₀ * (ε₀ * ε₀) := by ring
      _ ≤ ε₀ * (1 * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul hε1 hε1 hε₀.le zero_le_one) hε₀.le
      _ = ε₀ := by ring
  have hv2 : v ^ 2 ≤ k ^ 2 * x ^ 2 := by
    calc v ^ 2 ≤ (k * x) ^ 2 := pow_le_pow_left₀ hv.le hvk 2
      _ = k ^ 2 * x ^ 2 := by ring
  calc |yv| ^ 3 ≤ ε₀ ^ 3 * (v ^ ((2 : ℝ) / 3)) ^ 3 := by
        linarith [show (ε₀ * v ^ ((2 : ℝ) / 3)) ^ 3 = ε₀ ^ 3 * (v ^ ((2 : ℝ) / 3)) ^ 3 by ring]
    _ = ε₀ ^ 3 * v ^ 2 := by rw [h2]
    _ ≤ ε₀ * (k ^ 2 * x ^ 2) := mul_le_mul hε3 hv2 (sq_nonneg v) hε₀.le
    _ = k ^ 2 * ε₀ * x ^ 2 := by ring

/-- Lower bound `(7 / 8) * u ≤ v` for a single step `u = (Φ (v, F_N v + yv)).1` when
`0 < v ≤ 2 * u`. -/
private lemma one_step_x_lower_bound {C₁ μ ε₀ u v yv : ℝ}
    (hε₀ : 0 < ε₀) (hε1 : ε₀ ≤ 1)
    (hu : 0 < u) (hv : 0 < v) (hvu : v ≤ 2 * u)
    (hu_C1 : u ≤ 1 / (256 * C₁)) (hu_128 : u ≤ 1 / 128)
    (hε_C1 : ε₀ ≤ 1 / (128 * C₁)) (hμε : |μ| * ε₀ ≤ 1 / 64)
    (hyv : |yv| ≤ ε₀ * v ^ ((2 : ℝ) / 3)) (hyv_eps : |yv| ≤ ε₀)
    (hrem : |u - (v + v ^ 2 + μ * v * yv)| ≤ C₁ * (v ^ 3 + |yv| ^ 3)) :
    (7 / 8) * u ≤ v := by
  have hC₁ : 0 < C₁ := by
    by_contra hle
    push Not at hle
    have h1 : 0 < 256 * C₁ := one_div_pos.mp (hu.trans_le hu_C1)
    linarith
  have hu_le1 : u ≤ 1 := hu_128.trans (by norm_num)
  have hv3 : v ^ 3 ≤ 8 * u * u ^ 2 := by
    calc v ^ 3 ≤ (2 * u) ^ 3 := pow_le_pow_left₀ hv.le hvu 3
      _ = 8 * u * u ^ 2 := by ring
  have hyv_cube : |yv| ^ 3 ≤ 4 * ε₀ * u ^ 2 := by
    have h1 := rpow_two_thirds_cube_mul_le hε₀ hε1 hv hvu hyv
    linarith
  have hrem_u : |u - (v + v ^ 2 + μ * v * yv)| ≤ (1 / 16) * u := by
    have hC1_sum : C₁ * (8 * u + 4 * ε₀) ≤ 1 / 16 := by
      have h8u : 8 * C₁ * u ≤ 1 / 32 := by
        calc 8 * C₁ * u ≤ 8 * C₁ * (1 / (256 * C₁)) := by gcongr
          _ = 1 / 32 := by field_simp [hC₁.ne']; ring
      have h4ε : 4 * C₁ * ε₀ ≤ 1 / 32 := by
        calc 4 * C₁ * ε₀ ≤ 4 * C₁ * (1 / (128 * C₁)) := by gcongr
          _ = 1 / 32 := by field_simp [hC₁.ne']; ring
      linarith
    have hu2 : u ^ 2 ≤ u := by
      calc u ^ 2 = u * u := sq u
        _ ≤ 1 * u := mul_le_mul_of_nonneg_right hu_le1 hu.le
        _ = u := one_mul u
    calc |u - (v + v ^ 2 + μ * v * yv)| ≤ C₁ * (v ^ 3 + |yv| ^ 3) := hrem
      _ ≤ C₁ * ((8 * u + 4 * ε₀) * u ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hC₁.le
          linarith
      _ = (C₁ * (8 * u + 4 * ε₀)) * u ^ 2 := by ring
      _ ≤ (1 / 16) * u ^ 2 := mul_le_mul_of_nonneg_right hC1_sum (sq_nonneg u)
      _ ≤ (1 / 16) * u := mul_le_mul_of_nonneg_left hu2 (by norm_num)
  have hv2_u : v ^ 2 ≤ (1 / 32) * u := by
    calc v ^ 2 ≤ (2 * u) ^ 2 := pow_le_pow_left₀ hv.le hvu 2
      _ = (4 * u) * u := by ring
      _ ≤ (4 * (1 / 128)) * u := by gcongr
      _ = (1 / 32) * u := by ring
  have hμv_u : |μ * v * yv| ≤ (1 / 32) * u := by
    rw [abs_mul, abs_mul, abs_of_pos hv]
    calc |μ| * v * |yv| ≤ |μ| * (2 * u) * ε₀ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hvu (abs_nonneg μ)) hyv_eps (abs_nonneg _)
            (by positivity)
      _ = 2 * (|μ| * ε₀) * u := by ring
      _ ≤ 2 * (1 / 64) * u := by gcongr
      _ = (1 / 32) * u := by ring
  have ha1 := (abs_sub_le_iff.mp hrem_u).1
  have ha2 := (abs_le.mp hμv_u).2
  linarith

/-- Difference bound `|x₁ - x₂| ≤ (16 * |μ| + 32 * C₁ + 16) * x ^ (5/3)` for two-step
preimages `x₁ ≤ 2 * x` and `x₂ ≤ 4 * x`. -/
private lemma two_step_dx_bound {C₁ μ ε₀ x x₁ x₂ y₂ : ℝ}
    (hC₁1 : 1 ≤ C₁) (hε₀ : 0 < ε₀) (hε1 : ε₀ ≤ 1)
    (hx_pos : 0 < x) (hx_le1 : x ≤ 1)
    (hx₂_pos : 0 < x₂) (hx₂_le1 : x₂ ≤ 1) (hx_4x : x₂ ≤ 4 * x)
    (hy₂_ε : |y₂| ≤ ε₀ * x₂ ^ ((2 : ℝ) / 3)) (hy₂_1 : |y₂| ≤ x₂ ^ ((2 : ℝ) / 3))
    (hX₂_rem : |x₁ - (x₂ + x₂ ^ 2 + μ * x₂ * y₂)| ≤ C₁ * (x₂ ^ 3 + |y₂| ^ 3)) :
    |x₁ - x₂| ≤ (16 * |μ| + 32 * C₁ + 16) * x ^ ((5 : ℝ) / 3) := by
  have hsplit : x₁ - x₂ = (x₁ - (x₂ + x₂ ^ 2 + μ * x₂ * y₂)) + x₂ ^ 2 + μ * x₂ * y₂ := by ring
  rw [hsplit]
  have hx2_sq_le : x₂ ^ 2 ≤ 16 * x ^ 2 := by
    calc x₂ ^ 2 ≤ (4 * x) ^ 2 := pow_le_pow_left₀ hx₂_pos.le hx_4x 2
      _ = 16 * x ^ 2 := by ring
  have hrem2 : |x₁ - (x₂ + x₂ ^ 2 + μ * x₂ * y₂)| ≤ 32 * C₁ * x ^ 2 := by
    have hx2_cube : x₂ ^ 3 ≤ 16 * x ^ 2 := by
      calc x₂ ^ 3 = x₂ ^ 2 * x₂ := by ring
        _ ≤ x₂ ^ 2 * 1 := mul_le_mul_of_nonneg_left hx₂_le1 (sq_nonneg x₂)
        _ = x₂ ^ 2 := mul_one _
        _ ≤ 16 * x ^ 2 := hx2_sq_le
    have hy2_cube : |y₂| ^ 3 ≤ 16 * x ^ 2 := by
      have h1 := rpow_two_thirds_cube_mul_le hε₀ hε1 hx₂_pos hx_4x hy₂_ε
      have h2 : (4 : ℝ) ^ 2 * ε₀ * x ^ 2 ≤ 16 * x ^ 2 := by
        calc (4 : ℝ) ^ 2 * ε₀ * x ^ 2 = 16 * ε₀ * x ^ 2 := by ring
          _ ≤ 16 * 1 * x ^ 2 := by gcongr
          _ = 16 * x ^ 2 := by ring
      linarith
    have h1 : x₂ ^ 3 + |y₂| ^ 3 ≤ 32 * x ^ 2 := by linarith
    calc |x₁ - (x₂ + x₂ ^ 2 + μ * x₂ * y₂)|
        ≤ C₁ * (x₂ ^ 3 + |y₂| ^ 3) := hX₂_rem
      _ ≤ C₁ * (32 * x ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 32 * C₁ * x ^ 2 := by ring
  have hμ2 : |μ * x₂ * y₂| ≤ 16 * |μ| * x ^ ((5 : ℝ) / 3) := by
    rw [abs_mul, abs_mul, abs_of_pos hx₂_pos]
    have hx2_rpow23 : x₂ ^ ((2 : ℝ) / 3) ≤ 4 * x ^ ((2 : ℝ) / 3) := by
      have h1 : x₂ ^ ((2 : ℝ) / 3) ≤ (4 * x) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow hx₂_pos.le hx_4x (by norm_num)
      have h2 : (4 * x) ^ ((2 : ℝ) / 3) = (4 : ℝ) ^ ((2 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) :=
        Real.mul_rpow (by norm_num) hx_pos.le
      have h3 : (4 : ℝ) ^ ((2 : ℝ) / 3) ≤ 4 := by
        calc (4 : ℝ) ^ ((2 : ℝ) / 3) ≤ (4 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) (by norm_num)
          _ = 4 := Real.rpow_one 4
      calc x₂ ^ ((2 : ℝ) / 3) ≤ (4 : ℝ) ^ ((2 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) := h1.trans_eq h2
        _ ≤ 4 * x ^ ((2 : ℝ) / 3) := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hx_pos.le _)
    have h1 : |y₂| ≤ 4 * x ^ ((2 : ℝ) / 3) := hy₂_1.trans hx2_rpow23
    have hpow53 : x * x ^ ((2 : ℝ) / 3) = x ^ ((5 : ℝ) / 3) := by
      calc x * x ^ ((2 : ℝ) / 3) = x ^ (1 : ℝ) * x ^ ((2 : ℝ) / 3) := by rw [Real.rpow_one]
        _ = x ^ ((1 : ℝ) + (2 : ℝ) / 3) := (Real.rpow_add hx_pos _ _).symm
        _ = x ^ ((5 : ℝ) / 3) := by norm_num
    calc |μ| * x₂ * |y₂|
        ≤ |μ| * (4 * x) * (4 * x ^ ((2 : ℝ) / 3)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hx_4x (abs_nonneg μ)) h1 (abs_nonneg _)
            (by positivity)
      _ = 16 * |μ| * (x * x ^ ((2 : ℝ) / 3)) := by ring
      _ = 16 * |μ| * x ^ ((5 : ℝ) / 3) := by rw [hpow53]
  have hx53_ge_x2 : x ^ 2 ≤ x ^ ((5 : ℝ) / 3) := by
    have h2 : x ^ 2 = x ^ (2 : ℝ) := (Real.rpow_natCast x 2).symm
    rw [h2]
    exact Real.rpow_le_rpow_of_exponent_ge hx_pos hx_le1 (by norm_num)
  calc |(x₁ - (x₂ + x₂ ^ 2 + μ * x₂ * y₂)) + x₂ ^ 2 + μ * x₂ * y₂|
      ≤ |x₁ - (x₂ + x₂ ^ 2 + μ * x₂ * y₂)| + |x₂ ^ 2| + |μ * x₂ * y₂| := by
        linarith [abs_add_le ((x₁ - (x₂ + x₂ ^ 2 + μ * x₂ * y₂)) + x₂ ^ 2) (μ * x₂ * y₂),
          abs_add_le (x₁ - (x₂ + x₂ ^ 2 + μ * x₂ * y₂)) (x₂ ^ 2)]
    _ ≤ 32 * C₁ * x ^ 2 + 16 * x ^ 2 + 16 * |μ| * x ^ ((5 : ℝ) / 3) := by
        rw [abs_of_nonneg (sq_nonneg x₂)]
        linarith
    _ = (32 * C₁ + 16) * x ^ 2 + 16 * |μ| * x ^ ((5 : ℝ) / 3) := by ring
    _ ≤ (32 * C₁ + 16) * x ^ ((5 : ℝ) / 3) + 16 * |μ| * x ^ ((5 : ℝ) / 3) := by gcongr
    _ = (16 * |μ| + 32 * C₁ + 16) * x ^ ((5 : ℝ) / 3) := by ring

/-- Two-step `x`-shift quadratic estimate `|x - (x₂ + 2 * x₂ ^ 2)| ≤ (1 / 4) * x ^ 2`. -/
private lemma two_step_x_shift_bound {C₁ C₂ μ lam ε₀ x x₁ x₂ y₁ y₂ R_Y₂ : ℝ}
    (hC₁1 : 1 ≤ C₁) (hC₁_C₂ : 512 * C₁ * (|μ| + 1) ^ 2 ≤ C₂)
    (hlam_C₂ : 256 * (|μ| + 1) * (lam + 1) ≤ C₂) (hlam : 0 < lam)
    (hε₀ : 0 < ε₀) (hε1 : ε₀ ≤ 1) (hε_C₂ : ε₀ ≤ 1 / (512 * C₂))
    (hx_pos : 0 < x) (hx_le1 : x ≤ 1) (hx_C₁ : x ≤ 1 / (2048 * C₁))
    (hx23_C₂ : x ^ ((2 : ℝ) / 3) ≤ 1 / (512 * C₂))
    (hx₁_pos : 0 < x₁) (hx₁_2x : x₁ ≤ 2 * x)
    (hx₂_pos : 0 < x₂) (hx_4x : x₂ ≤ 4 * x)
    (hy₁_ε : |y₁| ≤ ε₀ * x₁ ^ ((2 : ℝ) / 3))
    (hy₂_ε : |y₂| ≤ ε₀ * x₂ ^ ((2 : ℝ) / 3)) (hy₂_eps : |y₂| ≤ ε₀)
    (hRY₂_lam : |R_Y₂| ≤ (1 / 4) * lam * x₂)
    (hX₁_rem : |x - (x₁ + x₁ ^ 2 + μ * x₁ * y₁)| ≤ C₁ * (x₁ ^ 3 + |y₁| ^ 3))
    (hX₂_rem : |x₁ - (x₂ + x₂ ^ 2 + μ * x₂ * y₂)| ≤ C₁ * (x₂ ^ 3 + |y₂| ^ 3))
    (hY₂_eq : y₁ = -y₂ * (1 - lam * x₂ + R_Y₂))
    (hdx_bound : |x₁ - x₂| ≤ (16 * |μ| + 32 * C₁ + 16) * x ^ ((5 : ℝ) / 3)) :
    |x - (x₂ + 2 * x₂ ^ 2)| ≤ (1 / 4) * x ^ 2 := by
  let t1 : ℝ := x - (x₁ + x₁ ^ 2 + μ * x₁ * y₁)
  let t2 : ℝ := x₁ - (x₂ + x₂ ^ 2 + μ * x₂ * y₂)
  let t3 : ℝ := (x₁ - x₂) * (x₁ + x₂)
  let t4 : ℝ := μ * (x₁ - x₂) * y₁
  let t5 : ℝ := μ * x₂ * (lam * x₂ * y₂ - y₂ * R_Y₂)
  have hid : x - (x₂ + 2 * x₂ ^ 2) = (t1 + t2) + (t3 + (t4 + t5)) := by
    dsimp only [t1, t2, t3, t4, t5]
    rw [hY₂_eq]
    ring
  have h512_le : 512 * C₁ ≤ C₂ := by
    have h1 : 1 ≤ (|μ| + 1) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg μ])
    have h2 : 512 * C₁ ≤ 512 * C₁ * (|μ| + 1) ^ 2 := le_mul_of_one_le_right (by positivity) h1
    linarith
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le (by positivity) h512_le
  have hε_small_512 : ε₀ ≤ 1 / (512 * C₁) :=
    hε_C₂.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  have ht1 : |t1| ≤ (1 / 16) * x ^ 2 := by
    have hx1_cube : x₁ ^ 3 ≤ 8 * x * x ^ 2 := by
      calc x₁ ^ 3 ≤ (2 * x) ^ 3 := pow_le_pow_left₀ hx₁_pos.le hx₁_2x 3
        _ = 8 * x * x ^ 2 := by ring
    have hy1_cube :=
      rpow_two_thirds_cube_mul_le hε₀ hε1 hx₁_pos hx₁_2x hy₁_ε
    have hsum : x₁ ^ 3 + |y₁| ^ 3 ≤ (8 * x + 4 * ε₀) * x ^ 2 := by linarith
    have hC1_xe : C₁ * (8 * x + 4 * ε₀) ≤ 1 / 16 := by
      have h8 : 8 * C₁ * x ≤ 1 / 256 := by
        calc 8 * C₁ * x ≤ 8 * C₁ * (1 / (2048 * C₁)) := by gcongr
          _ = 1 / 256 := by field_simp [show C₁ ≠ 0 by positivity]; ring
      have h4 : 4 * C₁ * ε₀ ≤ 1 / 128 := by
        calc 4 * C₁ * ε₀ ≤ 4 * C₁ * (1 / (512 * C₁)) := by gcongr
          _ = 1 / 128 := by field_simp [show C₁ ≠ 0 by positivity]; ring
      linarith
    calc |t1| ≤ C₁ * (x₁ ^ 3 + |y₁| ^ 3) := hX₁_rem
      _ ≤ C₁ * ((8 * x + 4 * ε₀) * x ^ 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (C₁ * (8 * x + 4 * ε₀)) * x ^ 2 := by ring
      _ ≤ (1 / 16) * x ^ 2 := mul_le_mul_of_nonneg_right hC1_xe (sq_nonneg x)
  have ht2 : |t2| ≤ (1 / 16) * x ^ 2 := by
    have hx2_cube : x₂ ^ 3 ≤ 64 * x * x ^ 2 := by
      calc x₂ ^ 3 ≤ (4 * x) ^ 3 := pow_le_pow_left₀ hx₂_pos.le hx_4x 3
        _ = 64 * x * x ^ 2 := by ring
    have hy2_cube :=
      rpow_two_thirds_cube_mul_le hε₀ hε1 hx₂_pos hx_4x hy₂_ε
    have hsum : x₂ ^ 3 + |y₂| ^ 3 ≤ (64 * x + 16 * ε₀) * x ^ 2 := by linarith
    have hC1_xe : C₁ * (64 * x + 16 * ε₀) ≤ 1 / 16 := by
      have h64 : 64 * C₁ * x ≤ 1 / 32 := by
        calc 64 * C₁ * x ≤ 64 * C₁ * (1 / (2048 * C₁)) := by gcongr
          _ = 1 / 32 := by field_simp [show C₁ ≠ 0 by positivity]; ring
      have h16 : 16 * C₁ * ε₀ ≤ 1 / 32 := by
        calc 16 * C₁ * ε₀ ≤ 16 * C₁ * (1 / (512 * C₁)) := by gcongr
          _ = 1 / 32 := by field_simp [show C₁ ≠ 0 by positivity]; ring
      linarith
    calc |t2| ≤ C₁ * (x₂ ^ 3 + |y₂| ^ 3) := hX₂_rem
      _ ≤ C₁ * ((64 * x + 16 * ε₀) * x ^ 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (C₁ * (64 * x + 16 * ε₀)) * x ^ 2 := by ring
      _ ≤ (1 / 16) * x ^ 2 := mul_le_mul_of_nonneg_right hC1_xe (sq_nonneg x)
  have ht3 : |t3| ≤ (1 / 16) * x ^ 2 := by
    dsimp only [t3]
    rw [abs_mul, abs_of_pos (by linarith : 0 < x₁ + x₂)]
    have hC_le3 : 6 * (16 * |μ| + 32 * C₁ + 16) ≤ C₂ := by
      have hμ_sq : |μ| + 1 ≤ (|μ| + 1) ^ 2 := by nlinarith [abs_nonneg μ]
      have h1 : 96 * |μ| ≤ 96 * C₁ * (|μ| + 1) ^ 2 := by nlinarith
      have h2 : 192 * C₁ ≤ 192 * C₁ * (|μ| + 1) ^ 2 :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [abs_nonneg μ]))
      have h3 : 96 ≤ 224 * C₁ * (|μ| + 1) ^ 2 := by
        have : 1 ≤ C₁ * (|μ| + 1) ^ 2 :=
          one_le_mul_of_one_le_of_one_le hC₁1 (one_le_pow₀ (by linarith [abs_nonneg μ]))
        linarith
      linarith
    have hpow : x ^ ((5 : ℝ) / 3) * (x₁ + x₂) ≤ 6 * x ^ ((2 : ℝ) / 3) * x ^ 2 := by
      have h1 : x ^ ((5 : ℝ) / 3) * (x₁ + x₂) ≤ x ^ ((5 : ℝ) / 3) * (6 * x) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hx_pos.le _)
      have h2 : x ^ ((5 : ℝ) / 3) * (6 * x) = 6 * x ^ ((2 : ℝ) / 3) * x ^ 2 := by
        have hx1 : x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        have hx2r : x ^ 2 = x ^ (2 : ℝ) := (Real.rpow_natCast x 2).symm
        calc x ^ ((5 : ℝ) / 3) * (6 * x)
            = 6 * (x ^ ((5 : ℝ) / 3) * x ^ (1 : ℝ)) := by rw [← hx1]; ring
          _ = 6 * x ^ ((5 : ℝ) / 3 + 1) := by rw [← Real.rpow_add hx_pos]
          _ = 6 * x ^ ((2 : ℝ) / 3 + 2) := by norm_num
          _ = 6 * (x ^ ((2 : ℝ) / 3) * x ^ (2 : ℝ)) := by rw [Real.rpow_add hx_pos]
          _ = 6 * x ^ ((2 : ℝ) / 3) * x ^ 2 := by rw [← hx2r]; ring
      exact h1.trans_eq h2
    calc |x₁ - x₂| * (x₁ + x₂)
        ≤ ((16 * |μ| + 32 * C₁ + 16) * x ^ ((5 : ℝ) / 3)) * (x₁ + x₂) :=
          mul_le_mul_of_nonneg_right hdx_bound (by linarith)
      _ = (16 * |μ| + 32 * C₁ + 16) * (x ^ ((5 : ℝ) / 3) * (x₁ + x₂)) := by ring
      _ ≤ (16 * |μ| + 32 * C₁ + 16) * (6 * x ^ ((2 : ℝ) / 3) * x ^ 2) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (6 * (16 * |μ| + 32 * C₁ + 16) * x ^ ((2 : ℝ) / 3)) * x ^ 2 := by ring
      _ ≤ (C₂ * (1 / (512 * C₂))) * x ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hC_le3 hx23_C₂ (by positivity) (by positivity))
            (sq_nonneg x)
      _ = (1 / 512) * x ^ 2 := by field_simp [hC₂_pos.ne']
      _ ≤ (1 / 16) * x ^ 2 := by linarith [sq_nonneg x]
  have ht4 : |t4| ≤ (1 / 32) * x ^ 2 := by
    dsimp only [t4]
    rw [abs_mul, abs_mul]
    have hx1_rpow23 : x₁ ^ ((2 : ℝ) / 3) ≤ 2 * x ^ ((2 : ℝ) / 3) := by
      have h1 : x₁ ^ ((2 : ℝ) / 3) ≤ (2 * x) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow hx₁_pos.le hx₁_2x (by norm_num)
      have h2 : (2 * x) ^ ((2 : ℝ) / 3) = (2 : ℝ) ^ ((2 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) :=
        Real.mul_rpow (by norm_num) hx_pos.le
      have h3 : (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 := by
        calc (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
          _ = 2 := Real.rpow_one 2
      calc x₁ ^ ((2 : ℝ) / 3) ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) := h1.trans_eq h2
        _ ≤ 2 * x ^ ((2 : ℝ) / 3) := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hx_pos.le _)
    have hy1_2x : |y₁| ≤ 2 * ε₀ * x ^ ((2 : ℝ) / 3) := by
      calc |y₁| ≤ ε₀ * x₁ ^ ((2 : ℝ) / 3) := hy₁_ε
        _ ≤ ε₀ * (2 * x ^ ((2 : ℝ) / 3)) := mul_le_mul_of_nonneg_left hx1_rpow23 hε₀.le
        _ = 2 * ε₀ * x ^ ((2 : ℝ) / 3) := by ring
    have hpow : x ^ ((5 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) ≤ x ^ 2 := by
      rw [← Real.rpow_add hx_pos]
      have h1 : x ^ ((5 : ℝ) / 3 + (2 : ℝ) / 3) ≤ x ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hx_pos hx_le1 (by norm_num)
      simpa using h1
    have hC_le : 2 * |μ| * (16 * |μ| + 32 * C₁ + 16) ≤ C₂ := by
      have h1 : |μ| ≤ |μ| + 1 := by linarith
      have h2 : 16 * |μ| + 32 * C₁ + 16 ≤ 64 * C₁ * (|μ| + 1) := by
        have hμC : |μ| ≤ C₁ * |μ| := le_mul_of_one_le_left (abs_nonneg μ) hC₁1
        have hCμ : 0 ≤ C₁ * |μ| := by positivity
        linarith
      have h3 : 2 * |μ| * (16 * |μ| + 32 * C₁ + 16) ≤ 128 * C₁ * (|μ| + 1) ^ 2 := by
        calc 2 * |μ| * (16 * |μ| + 32 * C₁ + 16)
            ≤ 2 * (|μ| + 1) * (64 * C₁ * (|μ| + 1)) :=
              mul_le_mul (by linarith) h2 (by positivity) (by positivity)
          _ = 128 * C₁ * (|μ| + 1) ^ 2 := by ring
      have h4 : (0 : ℝ) ≤ 384 * (C₁ * (|μ| + 1) ^ 2) := by positivity
      linarith
    calc |μ| * |x₁ - x₂| * |y₁|
        ≤ |μ| * ((16 * |μ| + 32 * C₁ + 16) * x ^ ((5 : ℝ) / 3)) *
            (2 * ε₀ * x ^ ((2 : ℝ) / 3)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdx_bound (abs_nonneg μ))
            hy1_2x (abs_nonneg _) (by positivity)
      _ = (2 * |μ| * (16 * |μ| + 32 * C₁ + 16) * ε₀) *
            (x ^ ((5 : ℝ) / 3) * x ^ ((2 : ℝ) / 3)) := by ring
      _ ≤ (C₂ * (1 / (512 * C₂))) * x ^ 2 :=
          mul_le_mul (mul_le_mul hC_le hε_C₂ hε₀.le (by positivity))
            hpow (by positivity) (by positivity)
      _ = (1 / 512) * x ^ 2 := by field_simp [hC₂_pos.ne']
      _ ≤ (1 / 32) * x ^ 2 := by linarith [sq_nonneg x]
  have ht5 : |t5| ≤ (1 / 32) * x ^ 2 := by
    have hfac_eq : t5 = μ * x₂ * y₂ * (lam * x₂ - R_Y₂) := by
      dsimp only [t5]; ring
    rw [hfac_eq, abs_mul, abs_mul, abs_mul, abs_of_pos hx₂_pos]
    have hlin_b : |lam * x₂ - R_Y₂| ≤ 8 * lam * x := by
      have h1 : |lam * x₂| ≤ 4 * lam * x := by
        rw [abs_mul, abs_of_pos hlam, abs_of_pos hx₂_pos]
        calc lam * x₂ ≤ lam * (4 * x) := mul_le_mul_of_nonneg_left hx_4x hlam.le
          _ = 4 * lam * x := by ring
      have h2 : |R_Y₂| ≤ lam * x := by
        calc |R_Y₂| ≤ (1 / 4) * lam * x₂ := hRY₂_lam
          _ ≤ (1 / 4) * lam * (4 * x) := mul_le_mul_of_nonneg_left hx_4x (by positivity)
          _ = lam * x := by ring
      have h3 : |lam * x₂ - R_Y₂| ≤ |lam * x₂| + |R_Y₂| := by
        rw [sub_eq_add_neg]
        exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      have hnn_lx : 0 ≤ lam * x := by positivity
      linarith
    have hC_le : 32 * |μ| * lam ≤ C₂ := by
      have h1 : 32 * |μ| * lam ≤ 32 * (|μ| + 1) * (lam + 1) := by
        calc 32 * |μ| * lam = 32 * (|μ| * lam) := by ring
          _ ≤ 32 * ((|μ| + 1) * (lam + 1)) := mul_le_mul_of_nonneg_left
              (mul_le_mul (by linarith) (by linarith) hlam.le (by positivity)) (by norm_num)
          _ = 32 * (|μ| + 1) * (lam + 1) := by ring
      have hnn : 0 ≤ (|μ| + 1) * (lam + 1) := by positivity
      linarith
    calc |μ| * x₂ * |y₂| * |lam * x₂ - R_Y₂|
        ≤ |μ| * (4 * x) * ε₀ * (8 * lam * x) :=
          mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left hx_4x (abs_nonneg μ))
              hy₂_eps (abs_nonneg _) (by positivity))
            hlin_b (abs_nonneg _) (by positivity)
      _ = (32 * |μ| * lam * ε₀) * x ^ 2 := by ring
      _ ≤ (C₂ * (1 / (512 * C₂))) * x ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hC_le hε_C₂ hε₀.le (by positivity))
            (sq_nonneg x)
      _ = (1 / 512) * x ^ 2 := by field_simp [hC₂_pos.ne']
      _ ≤ (1 / 32) * x ^ 2 := by linarith [sq_nonneg x]
  rw [hid]
  have htri : |(t1 + t2) + (t3 + (t4 + t5))| ≤ |t1| + |t2| + |t3| + |t4| + |t5| := by
    linarith [abs_add_le (t1 + t2) (t3 + (t4 + t5)), abs_add_le t1 t2,
      abs_add_le t3 (t4 + t5), abs_add_le t4 t5]
  linarith

/-- Core two-step backward contraction (`\eqref{eq:51}`–`\eqref{eq:53}`): produces `δ₂ > 0` such
that any single step `0 < u ≤ 2 * δ₂`, `0 < x₁ ≤ 4 * δ₂` satisfies `x₁ ≤ 2 * u`, and any
two-step chain `0 < x ≤ δ₂`, `0 < x₁ ≤ 2 * x`, `0 < x₂ ≤ 2 * x₁` yields
`x₂ < x - (1 / 2) * x ^ 2` and `|FTilde x - F_N x| ≤ |FTilde x₂ - F_N x₂|`. -/
private lemma two_step_contraction_core {Φ : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {μ lam : ℝ}
    {N : ℕ} (hN : 100 ≤ N) (hΦ : IsDegenerateHyperbolic Φ U μ lam)
    {δ_N C_N : ℝ} {F_N : ℝ → ℝ}
    (hδN : 0 < δ_N)
    (hFN_cd : ContDiffOn ℝ (N : ℕ∞) F_N (Icc 0 δ_N))
    (hFN_tang : ∀ x ∈ Icc 0 δ_N, |F_N x| ≤ C_N * x ^ 3)
    (hFN_inv : ∀ xBar ∈ Icc 0 δ_N, ∃ xHat ∈ Icc 0 xBar,
      (xHat, F_N xHat) ∈ U ∧ (xBar, F_N xBar) = Φ (xHat, F_N xHat))
    {δTilde : ℝ} {FTilde : ℝ → ℝ}
    (hδTilde : 0 < δTilde)
    (hFTilde_lim : Tendsto (fun x : ℝ ↦ Real.rpow x (-(2 / 3 : ℝ)) * FTilde x) (𝓝[>] 0) (𝓝 0)) :
    ∃ δ₂ > 0, δ₂ ≤ min (δ_N / 4) (δTilde / 4) ∧
      (∀ u x₁ : ℝ, 0 < u → u ≤ 2 * δ₂ → 0 < x₁ → x₁ ≤ 4 * δ₂ →
        (u, FTilde u) = Φ (x₁, FTilde x₁) → x₁ ≤ 2 * u) ∧
      (∀ x x₁ x₂ : ℝ, 0 < x → x ≤ δ₂ → 0 < x₁ → x₁ ≤ 2 * x → 0 < x₂ → x₂ ≤ 2 * x₁ →
        (x, FTilde x) = Φ (x₁, FTilde x₁) → (x₁, FTilde x₁) = Φ (x₂, FTilde x₂) →
        x₂ < x - (1 / 2) * x ^ 2 ∧ |FTilde x - F_N x| ≤ |FTilde x₂ - F_N x₂|) := by
  obtain ⟨_, _, _, hlam, _, _⟩ := (isDegenerateHyperbolic_def Φ U μ lam).mp hΦ
  obtain ⟨δ₁, C₁, hδ₁, hδ₁_le, hC₁1, hShift⟩ :=
    shifted_map_estimates hN hΦ hδN hFN_cd hFN_tang hFN_inv
  let yTilde : ℝ → ℝ := fun x ↦ FTilde x - F_N x
  have hyTilde_lim := tendsto_rpow_neg_two_thirds_mul_sub hδN hFN_tang hFTilde_lim
  let C₂ : ℝ := 512 * C₁ * (|μ| + 1) ^ 2 + 256 * (|μ| + 1) * (lam + 1) + 512
  have hC₂1 : 1 ≤ C₂ := by
    have : 0 ≤ 512 * C₁ * (|μ| + 1) ^ 2 + 256 * (|μ| + 1) * (lam + 1) := by positivity
    dsimp only [C₂]; linarith
  have hC₁_C₂ : 512 * C₁ * (|μ| + 1) ^ 2 ≤ C₂ := by
    have : 0 ≤ 256 * (|μ| + 1) * (lam + 1) + 512 := by positivity
    dsimp only [C₂]; linarith
  have hlam_C₂ : 256 * (|μ| + 1) * (lam + 1) ≤ C₂ := by
    have : 0 ≤ 512 * C₁ * (|μ| + 1) ^ 2 + 512 := by positivity
    dsimp only [C₂]; linarith
  let ε₀ : ℝ := min (1 / 4) (1 / (512 * C₂))
  have hε₀ : 0 < ε₀ := by positivity
  have hε1 : ε₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hε_C₂ : ε₀ ≤ 1 / (512 * C₂) := min_le_right _ _
  rw [Metric.tendsto_nhdsWithin_nhds] at hyTilde_lim
  obtain ⟨η, hη, hη_bound⟩ := hyTilde_lim ε₀ hε₀
  let δ₂ : ℝ := min (min (δ₁ / 4) (δTilde / 4)) (min (η / 8)
    (min ((lam / (8 * C₁ + 1)) ^ 3 / 4)
      (min (1 / (512 * (lam + 1) * C₂)) ((1 / (512 * C₂)) ^ 2 / 4))))
  have hδ₂_pos : 0 < δ₂ := by positivity
  have hδ₂_δ₁ : δ₂ ≤ δ₁ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have h4δ₂_δ₁ : 4 * δ₂ ≤ δ₁ := by linarith
  have hδ₂_δT : δ₂ ≤ δTilde / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have h4δ₂_δT : 4 * δ₂ ≤ δTilde := by linarith
  have hδ₂_η : δ₂ ≤ η / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have h4δ₂_η : 4 * δ₂ ≤ η / 2 := by linarith
  have hδ₂_lam3 : δ₂ ≤ (lam / (8 * C₁ + 1)) ^ 3 / 4 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have h4δ₂_lam3 : 4 * δ₂ ≤ (lam / (8 * C₁ + 1)) ^ 3 := by linarith
  have hδ₂_C₂ : δ₂ ≤ 1 / (512 * (lam + 1) * C₂) :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have h4δ₂_C₂ : 4 * δ₂ ≤ 1 / (128 * (lam + 1) * C₂) := by
    calc 4 * δ₂ ≤ 4 * (1 / (512 * (lam + 1) * C₂)) := by gcongr
      _ = 1 / (128 * (lam + 1) * C₂) := by
          field_simp [show lam + 1 ≠ 0 by positivity, show C₂ ≠ 0 by positivity]
          ring
  have hδ₂_C₂sq : δ₂ ≤ (1 / (512 * C₂)) ^ 2 / 4 :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)
  have h4δ₂_C₂sq : 4 * δ₂ ≤ (1 / (512 * C₂)) ^ 2 := by linarith
  have h4δ₂_le1 : 4 * δ₂ ≤ 1 := h4δ₂_C₂.trans (by
    have hden : (1 : ℝ) ≤ 128 * (lam + 1) * C₂ := by
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ 128 * (lam + 1) * C₂ := mul_le_mul
            (mul_le_mul (by norm_num) (by linarith) zero_le_one (by norm_num))
            hC₂1 zero_le_one (by positivity)
    simpa using one_div_le_one_div_of_le zero_lt_one hden)
  have hδ₂_le_min : δ₂ ≤ min (δ_N / 4) (δTilde / 4) := by
    have h1 : δ₁ ≤ δ_N / 4 := hδ₁_le.trans (min_le_left _ _)
    exact le_min (by linarith) hδ₂_δT
  have hC1_le_C2 : 512 * C₁ ≤ C₂ := by
    have h1 : 1 ≤ (|μ| + 1) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg μ])
    have h2 : 512 * C₁ ≤ 512 * C₁ * (|μ| + 1) ^ 2 := le_mul_of_one_le_right (by positivity) h1
    linarith
  have hμ_le_C2 : |μ| ≤ C₂ := by
    have h1 : |μ| ≤ (|μ| + 1) ^ 2 := by nlinarith [abs_nonneg μ]
    have h2 : |μ| ≤ 512 * C₁ * (|μ| + 1) ^ 2 := by nlinarith
    linarith
  have hu_small_C1 : ∀ {u : ℝ}, 0 < u → u ≤ 2 * δ₂ →
      u ≤ 1 / (2048 * C₁) ∧ u ≤ 1 / (256 * C₁) ∧ u ≤ 1 / 128 := by
    intro u hu hu_le
    have hu_C2 : u ≤ 1 / (256 * (lam + 1) * C₂) := by
      calc u ≤ 2 * δ₂ := hu_le
        _ ≤ 2 * (1 / (512 * (lam + 1) * C₂)) := by gcongr
        _ = 1 / (256 * (lam + 1) * C₂) := by
            field_simp [show lam + 1 ≠ 0 by positivity, show C₂ ≠ 0 by positivity]
            ring
    have h2048 : u ≤ 1 / (2048 * C₁) := by
      have hden : 2048 * C₁ ≤ 512 * (lam + 1) * C₂ := by
        have h1 : (4 : ℝ) ≤ 512 * (lam + 1) := by linarith
        calc 2048 * C₁ = 4 * (512 * C₁) := by ring
          _ ≤ (512 * (lam + 1)) * C₂ := mul_le_mul h1 hC1_le_C2 (by positivity) (by positivity)
          _ = 512 * (lam + 1) * C₂ := by ring
      have hδ₂_2048 : δ₂ ≤ 1 / (2048 * C₁) :=
        hδ₂_C₂.trans (one_div_le_one_div_of_le (by positivity) hden)
      have hu_C2_full : u ≤ 1 / (256 * (lam + 1) * C₂) := hu_C2
      have hden2 : 2048 * C₁ ≤ 256 * (lam + 1) * C₂ := by
        have h1 : (4 : ℝ) ≤ 256 * (lam + 1) := by linarith
        calc 2048 * C₁ = 4 * (512 * C₁) := by ring
          _ ≤ (256 * (lam + 1)) * C₂ := mul_le_mul h1 hC1_le_C2 (by positivity) (by positivity)
          _ = 256 * (lam + 1) * C₂ := by ring
      exact hu_C2_full.trans (one_div_le_one_div_of_le (by positivity) hden2)
    have h256 : u ≤ 1 / (256 * C₁) := h2048.trans (one_div_le_one_div_of_le (by positivity)
      (by linarith))
    have h128 : u ≤ 1 / 128 := h256.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
    exact ⟨h2048, h256, h128⟩
  have hε_small_C1 : ε₀ ≤ 1 / (128 * C₁) := hε_C₂.trans (by
    have hden : 128 * C₁ ≤ 512 * C₂ := by linarith
    exact one_div_le_one_div_of_le (by positivity) hden)
  have hμε : |μ| * ε₀ ≤ 1 / 64 := by
    calc |μ| * ε₀ ≤ C₂ * (1 / (512 * C₂)) :=
          mul_le_mul hμ_le_C2 hε_C₂ hε₀.le (by positivity)
      _ = 1 / 512 := by field_simp [show C₂ ≠ 0 by positivity]
      _ ≤ 1 / 64 := by norm_num
  have hy_small : ∀ u : ℝ, 0 < u → u ≤ 4 * δ₂ →
      |yTilde u| ≤ ε₀ * u ^ ((2 : ℝ) / 3) ∧ |yTilde u| ≤ u ^ ((2 : ℝ) / 3) ∧ |yTilde u| ≤ ε₀ := by
    intro u hu hu_le
    have hu_dist : dist u 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu]
      linarith
    have h1 := hη_bound hu hu_dist
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu _)] at h1
    have hrpow_pos : 0 < u ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hu _
    have hmul : (u ^ (-(2 / 3 : ℝ)) * |yTilde u|) * u ^ ((2 : ℝ) / 3) ≤
        ε₀ * u ^ ((2 : ℝ) / 3) := mul_le_mul_of_nonneg_right h1.le hrpow_pos.le
    have hinv : u ^ (-(2 / 3 : ℝ)) * u ^ ((2 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add hu]; norm_num
    have h2 : |yTilde u| ≤ ε₀ * u ^ ((2 : ℝ) / 3) := by
      calc |yTilde u| = (u ^ (-(2 / 3 : ℝ)) * |yTilde u|) * u ^ ((2 : ℝ) / 3) := by
            rw [mul_comm (u ^ (-(2 / 3 : ℝ))) _, mul_assoc, hinv, mul_one]
        _ ≤ ε₀ * u ^ ((2 : ℝ) / 3) := hmul
    have hu_le1 : u ≤ 1 := hu_le.trans h4δ₂_le1
    have hrpow_le1 : u ^ ((2 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hu.le hu_le1 (by norm_num)
    exact ⟨h2, h2.trans (mul_le_of_le_one_left hrpow_pos.le hε1),
      h2.trans (mul_le_of_le_one_right hε₀.le hrpow_le1)⟩
  have hRY_lam_bound : ∀ u : ℝ, 0 < u → u ≤ 4 * δ₂ → ∀ R : ℝ,
      |R| ≤ C₁ * (u ^ 2 + yTilde u ^ 2) → |R| ≤ (1 / 4) * lam * u := by
    intro u hu hu_le R hR
    have hu_le1 : u ≤ 1 := hu_le.trans h4δ₂_le1
    have hyu := (hy_small u hu hu_le).2.1
    have hyu_sq : yTilde u ^ 2 ≤ u * u ^ ((1 : ℝ) / 3) := by
      have h1 : |yTilde u| ^ 2 ≤ (u ^ ((2 : ℝ) / 3)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hyu 2
      have h2 : (u ^ ((2 : ℝ) / 3)) ^ 2 = u * u ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast (u ^ ((2 : ℝ) / 3)) 2, ← Real.rpow_mul hu.le]
        have hsum : ((2 : ℝ) / 3) * (2 : ℕ) = (1 : ℝ) + (1 : ℝ) / 3 := by norm_num
        rw [hsum, Real.rpow_add hu, Real.rpow_one]
      rw [← sq_abs]
      exact h1.trans_eq h2
    have hu_sq : u ^ 2 ≤ u * u ^ ((1 : ℝ) / 3) := by
      have h1 : u ^ (1 : ℝ) ≤ u ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_ge hu hu_le1 (by norm_num)
      rw [Real.rpow_one] at h1
      calc u ^ 2 = u * u := sq u
        _ ≤ u * u ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_left h1 hu.le
    have hu13 : u ^ ((1 : ℝ) / 3) ≤ lam / (8 * C₁ + 1) := by
      have h1 : u ^ ((1 : ℝ) / 3) ≤ ((lam / (8 * C₁ + 1)) ^ 3) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow hu.le (hu_le.trans h4δ₂_lam3) (by norm_num)
      have h2 : ((lam / (8 * C₁ + 1)) ^ 3) ^ ((1 : ℝ) / 3) = lam / (8 * C₁ + 1) := by
        rw [← Real.rpow_natCast (lam / (8 * C₁ + 1)) 3, ← Real.rpow_mul (by positivity)]
        norm_num
      exact h1.trans_eq h2
    have hsum_sq : u ^ 2 + yTilde u ^ 2 ≤ 2 * u * u ^ ((1 : ℝ) / 3) := by
      have h2u : 2 * u * u ^ ((1 : ℝ) / 3) =
          u * u ^ ((1 : ℝ) / 3) + u * u ^ ((1 : ℝ) / 3) := by ring
      linarith
    calc |R| ≤ C₁ * (u ^ 2 + yTilde u ^ 2) := hR
      _ ≤ C₁ * (2 * u * u ^ ((1 : ℝ) / 3)) := mul_le_mul_of_nonneg_left hsum_sq (by positivity)
      _ ≤ C₁ * (2 * u * (lam / (8 * C₁ + 1))) := by gcongr
      _ = ((2 * C₁) / (8 * C₁ + 1)) * lam * u := by ring
      _ ≤ (1 / 4) * lam * u := by
          have hfrac : (2 * C₁) / (8 * C₁ + 1) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hfrac hlam.le) hu.le
  refine ⟨δ₂, hδ₂_pos, hδ₂_le_min, ?_, ?_⟩
  · intro u x₁ _ _ hx₁_pos hx₁_le hEq
    have hy₁ := (hy_small x₁ hx₁_pos hx₁_le).2.1
    obtain ⟨_, hlo, _, _, _, _, _, _⟩ := hShift hx₁_pos (hx₁_le.trans h4δ₂_δ₁) hy₁
    have hΦ1 : (Φ (x₁, F_N x₁ + yTilde x₁)).1 = u := by
      have : F_N x₁ + yTilde x₁ = FTilde x₁ := by dsimp only [yTilde]; ring
      rw [this]; exact (congrArg Prod.fst hEq).symm
    rw [hΦ1] at hlo
    linarith
  · intro x x₁ x₂ hx_pos hx_le hx₁_pos hx₁_2x hx₂_pos hx₂_2x₁ hx_eq hx₁_eq
    have hx₁_le_2δ : x₁ ≤ 2 * δ₂ := hx₁_2x.trans (by linarith)
    have hx₁_le_4δ : x₁ ≤ 4 * δ₂ := by linarith
    have hx₂_le_4δ : x₂ ≤ 4 * δ₂ := hx₂_2x₁.trans (by linarith)
    obtain ⟨hy₁_ε, hy₁_1, hy₁_eps⟩ := hy_small x₁ hx₁_pos hx₁_le_4δ
    obtain ⟨hy₂_ε, hy₂_1, hy₂_eps⟩ := hy_small x₂ hx₂_pos hx₂_le_4δ
    obtain ⟨_, _, _, _, hX₁_rem, R_Y₁, hRY₁_bnd, hY₁_eq⟩ :=
      hShift hx₁_pos (hx₁_le_4δ.trans h4δ₂_δ₁) hy₁_1
    obtain ⟨_, _, _, _, hX₂_rem, R_Y₂, hRY₂_bnd, hY₂_eq⟩ :=
      hShift hx₂_pos (hx₂_le_4δ.trans h4δ₂_δ₁) hy₂_1
    have hΦx₁_1 : (Φ (x₁, F_N x₁ + yTilde x₁)).1 = x := by
      have : F_N x₁ + yTilde x₁ = FTilde x₁ := by dsimp only [yTilde]; ring
      rw [this]; exact (congrArg Prod.fst hx_eq).symm
    have hΦx₁_2 : (Φ (x₁, F_N x₁ + yTilde x₁)).2 - F_N x = yTilde x := by
      have : F_N x₁ + yTilde x₁ = FTilde x₁ := by dsimp only [yTilde]; ring
      rw [this, (congrArg Prod.snd hx_eq).symm]
    have hΦx₂_1 : (Φ (x₂, F_N x₂ + yTilde x₂)).1 = x₁ := by
      have : F_N x₂ + yTilde x₂ = FTilde x₂ := by dsimp only [yTilde]; ring
      rw [this]; exact (congrArg Prod.fst hx₁_eq).symm
    have hΦx₂_2 : (Φ (x₂, F_N x₂ + yTilde x₂)).2 - F_N x₁ = yTilde x₁ := by
      have : F_N x₂ + yTilde x₂ = FTilde x₂ := by dsimp only [yTilde]; ring
      rw [this, (congrArg Prod.snd hx₁_eq).symm]
    rw [hΦx₁_1] at hX₁_rem hY₁_eq
    rw [hΦx₁_2] at hY₁_eq
    rw [hΦx₂_1] at hX₂_rem hY₂_eq
    rw [hΦx₂_2] at hY₂_eq
    have hRY₁_lam := hRY_lam_bound x₁ hx₁_pos hx₁_le_4δ R_Y₁ hRY₁_bnd
    have hRY₂_lam := hRY_lam_bound x₂ hx₂_pos hx₂_le_4δ R_Y₂ hRY₂_bnd
    have hfac_bound : ∀ u R : ℝ, 0 < u → u ≤ 4 * δ₂ → |R| ≤ (1 / 4) * lam * u →
        |1 - lam * u + R| ≤ 1 := by
      intro u R hu hu_le hR
      have hlamu : lam * u ≤ 1 / 4 := by
        have hu_lam : u ≤ 1 / (128 * (lam + 1)) := hu_le.trans (h4δ₂_C₂.trans (by
          have hden : 128 * (lam + 1) ≤ 128 * (lam + 1) * C₂ :=
            le_mul_of_one_le_right (by positivity) hC₂1
          exact one_div_le_one_div_of_le (by positivity) hden))
        calc lam * u ≤ (lam + 1) * (1 / (128 * (lam + 1))) := by gcongr; linarith
          _ = 1 / 128 := by field_simp [show lam + 1 ≠ 0 by positivity]
          _ ≤ 1 / 4 := by norm_num
      have hR_abs := abs_le.mp hR
      have hlamu_nn : 0 ≤ lam * u := mul_nonneg hlam.le hu.le
      rw [abs_le]; constructor <;> linarith
    have hy_mono : |yTilde x| ≤ |yTilde x₂| := by
      have hprod : yTilde x = yTilde x₂ * ((1 - lam * x₁ + R_Y₁) * (1 - lam * x₂ + R_Y₂)) := by
        rw [hY₁_eq, hY₂_eq]; ring
      rw [hprod, abs_mul, abs_mul]
      have hf1 := hfac_bound x₁ R_Y₁ hx₁_pos hx₁_le_4δ hRY₁_lam
      have hf2 := hfac_bound x₂ R_Y₂ hx₂_pos hx₂_le_4δ hRY₂_lam
      calc |yTilde x₂| * (|1 - lam * x₁ + R_Y₁| * |1 - lam * x₂ + R_Y₂|)
          ≤ |yTilde x₂| * (1 * 1) := mul_le_mul_of_nonneg_left
              (mul_le_mul hf1 hf2 (abs_nonneg _) zero_le_one) (abs_nonneg _)
        _ = |yTilde x₂| := by ring
    have hx_4x : x₂ ≤ 4 * x := by linarith
    have hx_le1 : x ≤ 1 := hx_le.trans (by linarith [h4δ₂_le1])
    have hx₂_le1 : x₂ ≤ 1 := hx₂_le_4δ.trans h4δ₂_le1
    obtain ⟨hx_2048, hx_256, hx_128⟩ := hu_small_C1 hx_pos (by linarith)
    obtain ⟨_, hx1_256, hx1_128⟩ := hu_small_C1 hx₁_pos hx₁_le_2δ
    have hx₁_ge : (7 / 8) * x ≤ x₁ :=
      one_step_x_lower_bound hε₀ hε1 hx_pos hx₁_pos hx₁_2x hx_256 hx_128 hε_small_C1 hμε
        hy₁_ε hy₁_eps hX₁_rem
    have hx₂_ge_x₁ : (7 / 8) * x₁ ≤ x₂ :=
      one_step_x_lower_bound hε₀ hε1 hx₁_pos hx₂_pos hx₂_2x₁ hx1_256 hx1_128 hε_small_C1 hμε
        hy₂_ε hy₂_eps hX₂_rem
    have hx₂_ge : (3 / 4) * x ≤ x₂ := by linarith
    have hx23_C₂ : x ^ ((2 : ℝ) / 3) ≤ 1 / (512 * C₂) := by
      have h1 : x ^ ((2 : ℝ) / 3) ≤ x ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hx_pos hx_le1 (by norm_num)
      have h2 : x ^ ((1 : ℝ) / 2) ≤ ((1 / (512 * C₂)) ^ 2) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow hx_pos.le (by linarith [h4δ₂_C₂sq]) (by norm_num)
      have h3 : ((1 / (512 * C₂)) ^ 2) ^ ((1 : ℝ) / 2) = 1 / (512 * C₂) := by
        rw [← Real.rpow_natCast (1 / (512 * C₂)) 2, ← Real.rpow_mul (by positivity)]
        norm_num
      exact h1.trans (h2.trans_eq h3)
    have hdx_bound := two_step_dx_bound hC₁1 hε₀ hε1 hx_pos hx_le1 hx₂_pos hx₂_le1 hx_4x
      hy₂_ε hy₂_1 hX₂_rem
    have h2step_err := two_step_x_shift_bound hC₁1 hC₁_C₂ hlam_C₂ hlam hε₀ hε1 hε_C₂
      hx_pos hx_le1 hx_2048 hx23_C₂ hx₁_pos hx₁_2x hx₂_pos hx_4x hy₁_ε hy₂_ε hy₂_eps
      hRY₂_lam hX₁_rem hX₂_rem hY₂_eq hdx_bound
    have hx₂_lt : x₂ < x - (1 / 2) * x ^ 2 := by
      have herr_lo := (abs_sub_le_iff.mp h2step_err).2
      have hsq : (9 / 16) * x ^ 2 ≤ x₂ ^ 2 := by
        calc (9 / 16) * x ^ 2 = ((3 / 4) * x) * ((3 / 4) * x) := by ring
          _ ≤ x₂ * x₂ := mul_le_mul hx₂_ge hx₂_ge (by positivity) hx₂_pos.le
          _ = x₂ ^ 2 := (sq x₂).symm
      have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
      linarith
    exact ⟨hx₂_lt, hy_mono⟩

/-- Infinite-descent contradiction from a two-step contraction `hStep` on `(0, δ₀]`. -/
private lemma eq_on_Ioc_of_two_step_contraction {δ₀ δ_N C_N : ℝ} {F_N FTilde : ℝ → ℝ}
    (hδN : 0 < δ_N)
    (hFN_tang : ∀ x ∈ Icc 0 δ_N, |F_N x| ≤ C_N * x ^ 3)
    (hFTilde_lim : Tendsto (fun x : ℝ ↦ Real.rpow x (-(2 / 3 : ℝ)) * FTilde x) (𝓝[>] 0) (𝓝 0))
    (hStep : ∀ x : ℝ, 0 < x → x ≤ δ₀ →
      ∃ x₂ : ℝ, 0 < x₂ ∧ x₂ < x - (1 / 2) * x ^ 2 ∧
        |FTilde x - F_N x| ≤ |FTilde x₂ - F_N x₂|) :
    ∀ x ∈ Ioc 0 δ₀, FTilde x = F_N x := by
  let yTilde : ℝ → ℝ := fun x ↦ FTilde x - F_N x
  have hyTilde_lim := tendsto_rpow_neg_two_thirds_mul_sub hδN hFN_tang hFTilde_lim
  intro x₀ hx₀
  by_contra hne
  have hy₀_pos : 0 < |yTilde x₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let nextX : ℝ → ℝ := fun u ↦
    if h : 0 < u ∧ u ≤ δ₀ then Classical.choose (hStep u h.1 h.2) else 0
  let xseq : ℕ → ℝ := fun k ↦ nextX^[k] x₀
  have hxseq_prop : ∀ k : ℕ, 0 < xseq k ∧ xseq k ≤ δ₀ ∧ |yTilde x₀| ≤ |yTilde (xseq k)| ∧
      xseq (k + 1) < xseq k - (1 / 2) * (xseq k) ^ 2 := by
    intro k
    induction k with
    | zero =>
      have hcond : 0 < x₀ ∧ x₀ ≤ δ₀ := ⟨hx₀.1, hx₀.2⟩
      have h1 : xseq 1 = Classical.choose (hStep x₀ hcond.1 hcond.2) := by
        dsimp only [xseq, nextX]
        rw [Function.iterate_one]
        split_ifs
        rfl
      have hspec := Classical.choose_spec (hStep x₀ hcond.1 hcond.2)
      refine ⟨hx₀.1, hx₀.2, le_rfl, ?_⟩
      simpa only [xseq, Function.iterate_zero, id_eq, h1] using hspec.2.1
    | succ k ih =>
      obtain ⟨hk_pos, hk_le, hk_y, _⟩ := ih
      have hcond : 0 < xseq k ∧ xseq k ≤ δ₀ := ⟨hk_pos, hk_le⟩
      have h1 : xseq (k + 1) = Classical.choose (hStep (xseq k) hcond.1 hcond.2) := by
        rw [show xseq (k + 1) = nextX (xseq k) from Function.iterate_succ_apply' nextX k x₀]
        dsimp only [nextX]
        split_ifs
        rfl
      have hspec := Classical.choose_spec (hStep (xseq k) hcond.1 hcond.2)
      have hk1_pos : 0 < xseq (k + 1) := h1 ▸ hspec.1
      have hk1_le : xseq (k + 1) ≤ δ₀ := by
        have hk1_lt := h1 ▸ hspec.2.1
        nlinarith [sq_nonneg (xseq k)]
      have hk1_y : |yTilde x₀| ≤ |yTilde (xseq (k + 1))| := by
        rw [h1]
        exact hk_y.trans hspec.2.2
      have hcond1 : 0 < xseq (k + 1) ∧ xseq (k + 1) ≤ δ₀ := ⟨hk1_pos, hk1_le⟩
      have h2 : xseq (k + 2) = Classical.choose (hStep (xseq (k + 1)) hcond1.1 hcond1.2) := by
        rw [show xseq (k + 2) = nextX (xseq (k + 1)) from
          Function.iterate_succ_apply' nextX (k + 1) x₀]
        dsimp only [nextX]
        split_ifs
        rfl
      refine ⟨hk1_pos, hk1_le, hk1_y, ?_⟩
      rw [h2]
      exact (Classical.choose_spec (hStep (xseq (k + 1)) hcond1.1 hcond1.2)).2.1
  have hxseq_anti : Antitone xseq := antitone_nat_of_succ_le fun k ↦ by
    have h1 := (hxseq_prop k).2.2.2
    nlinarith [sq_nonneg (xseq k)]
  have hxseq_bdd : BddBelow (range xseq) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hxseq_prop k).1.le⟩
  let L : ℝ := ⨅ i, xseq i
  have hL_lim : Tendsto xseq atTop (𝓝 L) := tendsto_atTop_ciInf hxseq_anti hxseq_bdd
  have hL_nonneg : 0 ≤ L := ge_of_tendsto' hL_lim fun k ↦ (hxseq_prop k).1.le
  have hL_eq0 : L = 0 := by
    have hlim_rhs : Tendsto (fun k ↦ xseq k - (1 / 2) * (xseq k) ^ 2) atTop
        (𝓝 (L - (1 / 2) * L ^ 2)) :=
      hL_lim.sub (tendsto_const_nhds.mul (hL_lim.pow 2))
    have hlim_lhs : Tendsto (fun k ↦ xseq (k + 1)) atTop (𝓝 L) :=
      hL_lim.comp (tendsto_add_atTop_nat 1)
    have hle : L ≤ L - (1 / 2) * L ^ 2 :=
      le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
        (Eventually.of_forall fun k ↦ (hxseq_prop k).2.2.2.le)
    nlinarith
  rw [hL_eq0] at hL_lim
  have hxseq_nhds : Tendsto xseq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hL_lim, Eventually.of_forall fun k ↦ (hxseq_prop k).1⟩
  have hcontr : Tendsto (fun k ↦ xseq k ^ (-(2 / 3 : ℝ)) * yTilde (xseq k)) atTop (𝓝 0) :=
    hyTilde_lim.comp hxseq_nhds
  rw [Metric.tendsto_nhds] at hcontr
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hcontr (|yTilde x₀|) hy₀_pos)
  rw [Metric.tendsto_nhds] at hL_lim
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hL_lim 1 zero_lt_one)
  let k : ℕ := max K₀ K₁
  have hk_dist := hK₀ k (le_max_left _ _)
  rw [Real.dist_eq, sub_zero, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (hxseq_prop k).1 _)] at hk_dist
  have hxk_lt1 : xseq k < 1 := by
    have h1 := hK₁ k (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hxseq_prop k).1] at h1
    exact h1
  have hrpow_ge1 : 1 ≤ xseq k ^ (-(2 / 3 : ℝ)) := by
    have h1 : xseq k ^ (0 : ℝ) ≤ xseq k ^ (-(2 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge (hxseq_prop k).1 hxk_lt1.le (by norm_num)
    simpa using h1
  have hge : |yTilde x₀| ≤ xseq k ^ (-(2 / 3 : ℝ)) * |yTilde (xseq k)| := by
    calc |yTilde x₀| = 1 * |yTilde x₀| := (one_mul _).symm
      _ ≤ xseq k ^ (-(2 / 3 : ℝ)) * |yTilde (xseq k)| :=
          mul_le_mul hrpow_ge1 (hxseq_prop k).2.2.1 (abs_nonneg _) (by positivity)
  linarith

/-- Strict Fréchet derivative `diag(1, -1)` at `(0, 0)` for a degenerate hyperbolic map `Φ`
of the form (2). -/
private lemma hasStrictFDerivAt_zero_of_isDegenerateHyperbolic {Φ : ℝ × ℝ → ℝ × ℝ}
    {U : Set (ℝ × ℝ)} {μ lam : ℝ} (hΦ : IsDegenerateHyperbolic Φ U μ lam) :
    let L₀Equiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      { toFun := fun p ↦ (p.1, -p.2)
        invFun := fun p ↦ (p.1, -p.2)
        left_inv := fun p ↦ by ext <;> simp
        right_inv := fun p ↦ by ext <;> simp
        map_add' := fun p q ↦ by ext <;> simp; ring
        map_smul' := fun c p ↦ by ext <;> simp
        continuous_toFun := continuous_fst.prodMk continuous_snd.neg
        continuous_invFun := continuous_fst.prodMk continuous_snd.neg }
    HasStrictFDerivAt Φ (L₀Equiv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) := by
  intro L₀Equiv
  obtain ⟨hU, h0, hsmooth, _, hO1, hO2⟩ := (isDegenerateHyperbolic_def Φ U μ lam).mp hΦ
  have hΦ0 : Φ (0, 0) = (0, 0) := hΦ.map_zero
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ (Φ p).1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
    rw [hasFDerivAt_iff_isLittleO]
    have h0_1 : (Φ (0, 0)).1 = 0 := congrArg Prod.fst hΦ0
    have hlin : (fun p : ℝ × ℝ ↦ (Φ p).1 - (Φ (0, 0)).1 -
        ContinuousLinearMap.fst ℝ ℝ ℝ (p - ((0 : ℝ), (0 : ℝ)))) =
        (fun p ↦ (Φ p).1 - (p.1 + p.1 ^ 2 + μ * p.1 * p.2)) +
        (fun p ↦ p.1 ^ 2 + μ * p.1 * p.2) := by
      ext p; simp [h0_1]; ring
    rw [hlin]
    refine Asymptotics.IsLittleO.add ?_ ?_
    · refine hO1.trans_isLittleO ?_
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), (0 : ℝ))
        (lt_min one_pos (Real.sqrt_pos.mpr hc))] with p hp
      rw [Metric.mem_ball, show dist p ((0 : ℝ), (0 : ℝ)) = ‖p‖ from dist_zero_right _] at hp
      have hp_sub : p - ((0 : ℝ), (0 : ℝ)) = p := by ext <;> simp
      have hsq : ‖p‖ ^ 2 ≤ c := by
        calc ‖p‖ ^ 2 ≤ (Real.sqrt c) ^ 2 := by gcongr; exact (hp.trans_le (min_le_right _ _)).le
          _ = c := Real.sq_sqrt hc.le
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3), hp_sub]
      calc ‖p‖ ^ 3 = ‖p‖ ^ 2 * ‖p‖ := by ring
        _ ≤ c * ‖p‖ := mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
    · rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), (0 : ℝ))
        (lt_min one_pos (div_pos hc (by positivity : (0 : ℝ) < |μ| + 2)))] with p hp
      rw [Metric.mem_ball, show dist p ((0 : ℝ), (0 : ℝ)) = ‖p‖ from dist_zero_right _] at hp
      have hp_sub : p - ((0 : ℝ), (0 : ℝ)) = p := by ext <;> simp
      have hp_lt : ‖p‖ < c / (|μ| + 2) := hp.trans_le (min_le_right _ _)
      have hx : |p.1| ≤ ‖p‖ := Real.norm_eq_abs p.1 ▸ norm_fst_le p
      have hy : |p.2| ≤ ‖p‖ := Real.norm_eq_abs p.2 ▸ norm_snd_le p
      rw [Real.norm_eq_abs, hp_sub]
      have h1' : |p.1 ^ 2 + μ * p.1 * p.2| ≤ (|μ| + 2) * ‖p‖ ^ 2 := by
        calc |p.1 ^ 2 + μ * p.1 * p.2| ≤ |p.1 ^ 2| + |μ * p.1 * p.2| := abs_add_le _ _
          _ = |p.1| ^ 2 + |μ| * |p.1| * |p.2| := by simp only [abs_pow, abs_mul]
          _ ≤ ‖p‖ ^ 2 + |μ| * ‖p‖ * ‖p‖ := by gcongr
          _ ≤ (|μ| + 2) * ‖p‖ ^ 2 := by nlinarith [sq_nonneg ‖p‖]
      have h2' : (|μ| + 2) * ‖p‖ ≤ c := by
        calc (|μ| + 2) * ‖p‖ ≤ (|μ| + 2) * (c / (|μ| + 2)) :=
              mul_le_mul_of_nonneg_left hp_lt.le (by positivity)
          _ = c := mul_div_cancel₀ c (by positivity)
      calc |p.1 ^ 2 + μ * p.1 * p.2| ≤ ((|μ| + 2) * ‖p‖) * ‖p‖ := by
            linarith [(show (|μ| + 2) * ‖p‖ ^ 2 = ((|μ| + 2) * ‖p‖) * ‖p‖ by ring)]
        _ ≤ c * ‖p‖ := mul_le_mul_of_nonneg_right h2' (norm_nonneg _)
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ (Φ p).2) (-ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
    rw [hasFDerivAt_iff_isLittleO]
    have h0_2 : (Φ (0, 0)).2 = 0 := congrArg Prod.snd hΦ0
    have hlin : (fun p : ℝ × ℝ ↦ (Φ p).2 - (Φ (0, 0)).2 -
        (-ContinuousLinearMap.snd ℝ ℝ ℝ) (p - ((0 : ℝ), (0 : ℝ)))) =
        (fun p ↦ (Φ p).2 - (-p.2 + lam * p.1 * p.2)) +
        (fun p ↦ lam * p.1 * p.2) := by
      ext p; simp [h0_2]; ring
    rw [hlin]
    refine Asymptotics.IsLittleO.add ?_ ?_
    · refine hO2.trans_isLittleO ?_
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), (0 : ℝ))
        (lt_min one_pos (Real.sqrt_pos.mpr hc))] with p hp
      rw [Metric.mem_ball, show dist p ((0 : ℝ), (0 : ℝ)) = ‖p‖ from dist_zero_right _] at hp
      have hp_sub : p - ((0 : ℝ), (0 : ℝ)) = p := by ext <;> simp
      have hsq : ‖p‖ ^ 2 ≤ c := by
        calc ‖p‖ ^ 2 ≤ (Real.sqrt c) ^ 2 := by gcongr; exact (hp.trans_le (min_le_right _ _)).le
          _ = c := Real.sq_sqrt hc.le
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3), hp_sub]
      calc ‖p‖ ^ 3 = ‖p‖ ^ 2 * ‖p‖ := by ring
        _ ≤ c * ‖p‖ := mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
    · rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), (0 : ℝ))
        (lt_min one_pos (div_pos hc (by positivity : (0 : ℝ) < |lam| + 1)))] with p hp
      rw [Metric.mem_ball, show dist p ((0 : ℝ), (0 : ℝ)) = ‖p‖ from dist_zero_right _] at hp
      have hp_sub : p - ((0 : ℝ), (0 : ℝ)) = p := by ext <;> simp
      have hp_lt : ‖p‖ < c / (|lam| + 1) := hp.trans_le (min_le_right _ _)
      have hx : |p.1| ≤ ‖p‖ := Real.norm_eq_abs p.1 ▸ norm_fst_le p
      have hy : |p.2| ≤ ‖p‖ := Real.norm_eq_abs p.2 ▸ norm_snd_le p
      rw [Real.norm_eq_abs, hp_sub]
      have h1' : |lam * p.1 * p.2| ≤ (|lam| + 1) * ‖p‖ ^ 2 := by
        calc |lam * p.1 * p.2| = |lam| * |p.1| * |p.2| := by simp only [abs_mul]
          _ ≤ |lam| * ‖p‖ * ‖p‖ := by gcongr
          _ ≤ (|lam| + 1) * ‖p‖ ^ 2 := by nlinarith [sq_nonneg ‖p‖]
      have h2' : (|lam| + 1) * ‖p‖ ≤ c := by
        calc (|lam| + 1) * ‖p‖ ≤ (|lam| + 1) * (c / (|lam| + 1)) :=
              mul_le_mul_of_nonneg_left hp_lt.le (by positivity)
          _ = c := mul_div_cancel₀ c (by positivity)
      calc |lam * p.1 * p.2| ≤ ((|lam| + 1) * ‖p‖) * ‖p‖ := by
            linarith [(show (|lam| + 1) * ‖p‖ ^ 2 = ((|lam| + 1) * ‖p‖) * ‖p‖ by ring)]
        _ ≤ c * ‖p‖ := mul_le_mul_of_nonneg_right h2' (norm_nonneg _)
  have hfd : HasFDerivAt Φ (L₀Equiv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) := by
    convert h1.prodMk h2 using 1
    apply ContinuousLinearMap.ext
    intro p
    ext <;> simp [L₀Equiv]
  exact (hsmooth.contDiffAt (hU.mem_nhds h0)).hasStrictFDerivAt hfd (by simp)

/-! ### Assertion 9 and Local-Preimage / Counterexample Theorems -/

/-- Positive-interval uniqueness in Assertion 9: `F̃ x = F_N x` for all `x ∈ (0, δ]`. -/
theorem assertion9_pos {Φ : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {μ lam : ℝ} {N : ℕ}
    (hN : 100 ≤ N) (hΦ : IsDegenerateHyperbolic Φ U μ lam)
    {δ_N C_N : ℝ} {F_N : ℝ → ℝ}
    (hδN : 0 < δ_N)
    (hFN_cd : ContDiffOn ℝ (N : ℕ∞) F_N (Icc 0 δ_N))
    (hFN_tang : ∀ x ∈ Icc 0 δ_N, |F_N x| ≤ C_N * x ^ 3)
    (hFN_inv : ∀ xBar ∈ Icc 0 δ_N, ∃ xHat ∈ Icc 0 xBar,
      (xHat, F_N xHat) ∈ U ∧ (xBar, F_N xBar) = Φ (xHat, F_N xHat))
    {δTilde : ℝ} {FTilde : ℝ → ℝ}
    (hδTilde : 0 < δTilde)
    (hFTilde_lim : Tendsto (fun x : ℝ ↦ Real.rpow x (-(2 / 3 : ℝ)) * FTilde x) (𝓝[>] 0) (𝓝 0))
    (hFTilde_inv : ∀ xBar ∈ Icc 0 δTilde, ∃ xHat ∈ Icc 0 xBar,
      (xHat, FTilde xHat) ∈ U ∧ (xBar, FTilde xBar) = Φ (xHat, FTilde xHat)) :
    ∃ δ > 0, δ ≤ min δ_N δTilde ∧ ∀ x ∈ Ioc 0 δ, FTilde x = F_N x := by
  obtain ⟨δ₂, hδ₂, hδ₂_min, _, hTwo⟩ :=
    two_step_contraction_core hN hΦ hδN hFN_cd hFN_tang hFN_inv hδTilde hFTilde_lim
  have hδ₂_δT : δ₂ ≤ δTilde := (hδ₂_min.trans (min_le_right _ _)).trans (by linarith)
  have hStep : ∀ x : ℝ, 0 < x → x ≤ δ₂ →
      ∃ x₂ : ℝ, 0 < x₂ ∧ x₂ < x - (1 / 2) * x ^ 2 ∧
        |FTilde x - F_N x| ≤ |FTilde x₂ - F_N x₂| := by
    intro x hx_pos hx_le
    have hpre_pos : ∀ {u : ℝ}, 0 < u → u ≤ δTilde →
        ∃ v : ℝ, 0 < v ∧ v ≤ u ∧ (u, FTilde u) = Φ (v, FTilde v) := by
      intro u hu hu_le
      obtain ⟨v, hv_in, _, hu_eq⟩ := hFTilde_inv u ⟨hu.le, hu_le⟩
      have hv_pos : 0 < v := by
        by_contra hle
        have hv0 : v = 0 := le_antisymm (not_lt.mp hle) hv_in.1
        subst hv0
        obtain ⟨z₀, hz₀_in, _, hz₀_eq⟩ := hFTilde_inv 0 ⟨le_rfl, hδTilde.le⟩
        have hz₀0 : z₀ = 0 := le_antisymm hz₀_in.2 hz₀_in.1
        subst hz₀0
        have hu0 : u = (Φ (0, FTilde 0)).1 := congrArg Prod.fst hu_eq
        rw [← hz₀_eq] at hu0
        linarith
      exact ⟨v, hv_pos, hv_in.2, hu_eq⟩
    obtain ⟨x₁, hx₁_pos, hx₁_le_x, hx_eq⟩ := hpre_pos hx_pos (hx_le.trans hδ₂_δT)
    obtain ⟨x₂, hx₂_pos, hx₂_le_x₁, hx₁_eq⟩ :=
      hpre_pos hx₁_pos ((hx₁_le_x.trans hx_le).trans hδ₂_δT)
    have htwo := hTwo x x₁ x₂ hx_pos hx_le hx₁_pos (by linarith) hx₂_pos (by linarith) hx_eq hx₁_eq
    exact ⟨x₂, hx₂_pos, htwo.1, htwo.2⟩
  refine ⟨δ₂, hδ₂, ?_, eq_on_Ioc_of_two_step_contraction hδN hFN_tang hFTilde_lim hStep⟩
  exact le_min ((hδ₂_min.trans (min_le_left _ _)).trans (by linarith)) hδ₂_δT

/-- **Assertion 9** (Section 2.6, ``): Let `Φ` be a degenerate hyperbolic map of the
form (2) (`IsDegenerateHyperbolic Φ U μ lam`), let `N ≥ 100`, and let `F_N` on `[0, δ_N]` satisfy
the conclusions of Assertion 8. Suppose `F̃ : ℝ → ℝ` on `[0, δ̃]` (`δ̃ > 0`) is continuous at `0`,
satisfies `x ^ (-2/3) * F̃ x → 0` as `x → 0⁺`, and satisfies backward `Φ`-invariance on `[0, δ̃]`.
Then there exists `δ > 0` with `δ ≤ min δ_N δ̃` such that `F̃ x = F_N x` for all `x ∈ [0, δ]`. -/
theorem assertion9 {Φ : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {μ lam : ℝ} {N : ℕ}
    (hN : 100 ≤ N) (hΦ : IsDegenerateHyperbolic Φ U μ lam)
    {δ_N C_N : ℝ} {F_N : ℝ → ℝ}
    (hδN : 0 < δ_N)
    (hFN_cd : ContDiffOn ℝ (N : ℕ∞) F_N (Icc 0 δ_N))
    (hFN_tang : ∀ x ∈ Icc 0 δ_N, |F_N x| ≤ C_N * x ^ 3)
    (hFN_inv : ∀ xBar ∈ Icc 0 δ_N, ∃ xHat ∈ Icc 0 xBar,
      (xHat, F_N xHat) ∈ U ∧ (xBar, F_N xBar) = Φ (xHat, F_N xHat))
    {δTilde : ℝ} {FTilde : ℝ → ℝ}
    (hδTilde : 0 < δTilde)
    (hFTilde_cont0 : ContinuousWithinAt FTilde (Icc 0 δTilde) 0)
    (hFTilde_lim : Tendsto (fun x : ℝ ↦ Real.rpow x (-(2 / 3 : ℝ)) * FTilde x) (𝓝[>] 0) (𝓝 0))
    (hFTilde_inv : ∀ xBar ∈ Icc 0 δTilde, ∃ xHat ∈ Icc 0 xBar,
      (xHat, FTilde xHat) ∈ U ∧ (xBar, FTilde xBar) = Φ (xHat, FTilde xHat)) :
    ∃ δ > 0, δ ≤ min δ_N δTilde ∧ ∀ x ∈ Icc 0 δ, FTilde x = F_N x := by
  obtain ⟨δ, hδ, hδ_le, hpos⟩ :=
    assertion9_pos hN hΦ hδN hFN_cd hFN_tang hFN_inv hδTilde hFTilde_lim hFTilde_inv
  have hFN0 : F_N 0 = 0 := (derivWithin_quadratic_bound hN hδN hFN_cd hFN_tang).1
  have hFT0 : FTilde 0 = 0 := by
    have hlim_FT : Tendsto FTilde (𝓝[>] 0) (𝓝 0) :=
      tendsto_zero_of_rpow_neg_two_thirds_mul hFTilde_lim
    have hlim_FT' : Tendsto FTilde (𝓝[>] 0) (𝓝 (FTilde 0)) :=
      hFTilde_cont0.tendsto.mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hδTilde) Ioo_subset_Icc_self))
    exact tendsto_nhds_unique hlim_FT' hlim_FT
  refine ⟨δ, hδ, hδ_le, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rw [hFT0, hFN0]
  · exact hpos x ⟨hx_pos, hx.2⟩

/-- Local-preimage uniqueness for Assertion 9 / Theorem 1.1 (III): if `F̃` on `[0, δ̃]`
(`δ̃ > 0`) is continuous at `0`, satisfies `x ^ (-2/3) * F̃ x → 0` as `x → 0⁺`, and satisfies
local preimage invariance `(W̃ ∩ U) ∩ Φ ⁻¹' graphOn F̃ δ̃ ⊆ graphOn F̃ δ̃` on an open neighborhood
`W̃` of `(0, 0)`, then `F̃ = F_N` on `[0, δ]` for some `δ > 0`. -/
theorem assertion9_localPreimage {Φ : ℝ × ℝ → ℝ × ℝ} {U WTilde : Set (ℝ × ℝ)} {μ lam : ℝ}
    {N : ℕ} (hN : 100 ≤ N) (hΦ : IsDegenerateHyperbolic Φ U μ lam)
    {δ_N C_N : ℝ} {F_N : ℝ → ℝ}
    (hδN : 0 < δ_N)
    (hFN_cd : ContDiffOn ℝ (N : ℕ∞) F_N (Icc 0 δ_N))
    (hFN_tang : ∀ x ∈ Icc 0 δ_N, |F_N x| ≤ C_N * x ^ 3)
    (hFN_inv : ∀ xBar ∈ Icc 0 δ_N, ∃ xHat ∈ Icc 0 xBar,
      (xHat, F_N xHat) ∈ U ∧ (xBar, F_N xBar) = Φ (xHat, F_N xHat))
    {δTilde : ℝ} {FTilde : ℝ → ℝ}
    (hδTilde : 0 < δTilde) (hWT : IsOpen WTilde) (h0WT : ((0 : ℝ), (0 : ℝ)) ∈ WTilde)
    (hWT_pre : (WTilde ∩ U) ∩ Φ ⁻¹' graphOn FTilde δTilde ⊆ graphOn FTilde δTilde)
    (hFTilde_cont0 : ContinuousWithinAt FTilde (Icc 0 δTilde) 0)
    (hFTilde_lim : Tendsto (fun x : ℝ ↦ Real.rpow x (-(2 / 3 : ℝ)) * FTilde x) (𝓝[>] 0) (𝓝 0)) :
    ∃ δ > 0, δ ≤ min δ_N δTilde ∧ ∀ x ∈ Icc 0 δ, FTilde x = F_N x := by
  obtain ⟨hU, h0U, _, _, _, _⟩ := (isDegenerateHyperbolic_def Φ U μ lam).mp hΦ
  have hFN0 : F_N 0 = 0 := (derivWithin_quadratic_bound hN hδN hFN_cd hFN_tang).1
  have hFT_tend : Tendsto FTilde (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_of_rpow_neg_two_thirds_mul hFTilde_lim
  have hFT0 : FTilde 0 = 0 := by
    have h1 : Tendsto FTilde (𝓝[>] 0) (𝓝 (FTilde 0)) :=
      hFTilde_cont0.tendsto.mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hδTilde) Ioo_subset_Icc_self))
    exact tendsto_nhds_unique h1 hFT_tend
  obtain ⟨δ₂, hδ₂, hδ₂_min, hX₁_2u, hTwo⟩ :=
    two_step_contraction_core hN hΦ hδN hFN_cd hFN_tang hFN_inv hδTilde hFTilde_lim
  have hδ₂_δN : δ₂ ≤ δ_N := (hδ₂_min.trans (min_le_left _ _)).trans (by linarith)
  have hδ₂_δT : δ₂ ≤ δTilde := (hδ₂_min.trans (min_le_right _ _)).trans (by linarith)
  let L₀Equiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun p ↦ (p.1, -p.2)
      invFun := fun p ↦ (p.1, -p.2)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp
      map_add' := fun p q ↦ by ext <;> simp; ring
      map_smul' := fun c p ↦ by ext <;> simp
      continuous_toFun := continuous_fst.prodMk continuous_snd.neg
      continuous_invFun := continuous_fst.prodMk continuous_snd.neg }
  have hStrict : HasStrictFDerivAt Φ (L₀Equiv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) :=
    hasStrictFDerivAt_zero_of_isDegenerateHyperbolic hΦ
  let Φinv := hStrict.localInverse Φ L₀Equiv (0, 0)
  have hΦ0 : Φ (0, 0) = (0, 0) := hΦ.map_zero
  obtain ⟨r_w, hr_w, hball_w⟩ :=
    Metric.isOpen_iff.mp (hWT.inter hU) ((0 : ℝ), (0 : ℝ)) ⟨h0WT, h0U⟩
  let r_loc : ℝ := min r_w (4 * δ₂)
  have hr_loc : 0 < r_loc := lt_min hr_w (by positivity)
  have hloc_ev : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)),
      Φinv q ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r_loc ∧ Φ (Φinv q) = q := by
    have h1 : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)),
        Φinv q ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r_loc := by
      have ht := hStrict.localInverse_tendsto
      rw [hΦ0] at ht
      exact ht (Metric.ball_mem_nhds (0, 0) hr_loc)
    have h2 : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), Φ (Φinv q) = q := by
      simpa only [hΦ0] using hStrict.eventually_right_inverse
    exact h1.and h2
  obtain ⟨r_v, hr_v, hrv_prop⟩ := Metric.eventually_nhds_iff_ball.mp hloc_ev
  rw [Metric.tendsto_nhdsWithin_nhds] at hFT_tend
  obtain ⟨η_v, hη_v, hη_v_prop⟩ := hFT_tend r_v hr_v
  let δ₃ : ℝ := min (min δ₂ (δTilde / 2)) (min (r_v / 4) (η_v / 4))
  have hδ₃_pos : 0 < δ₃ := by positivity
  have hδ₃_δ₂ : δ₃ ≤ δ₂ := (min_le_left _ _).trans (min_le_left _ _)
  have h2δ₃_δT : 2 * δ₃ ≤ δTilde := by
    have h1 : δ₃ ≤ δTilde / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have h2δ₃_rv : 2 * δ₃ < r_v := by
    have h1 : δ₃ ≤ r_v / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have h2δ₃_ηv : 2 * δ₃ < η_v := by
    have h1 : δ₃ ≤ η_v / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hpre_step : ∀ {u : ℝ}, 0 < u → u ≤ 2 * δ₃ →
      ∃ v : ℝ, 0 < v ∧ v ≤ 2 * u ∧ v ≤ δTilde ∧ (u, FTilde u) = Φ (v, FTilde v) := by
    intro u hu hu_le
    have hu_η : dist u 0 < η_v := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu]
      exact hu_le.trans_lt h2δ₃_ηv
    have hFTu_rv : |FTilde u| < r_v := by
      have h1 := hη_v_prop hu hu_η
      rwa [Real.dist_eq, sub_zero] at h1
    have hq_ball : (u, FTilde u) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r_v := by
      rw [Metric.mem_ball, show dist (u, FTilde u) ((0 : ℝ), (0 : ℝ)) = ‖(u, FTilde u)‖ from
        dist_zero_right _, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hu]
      exact ⟨hu_le.trans_lt h2δ₃_rv, hFTu_rv⟩
    obtain ⟨hp_ball, hΦp⟩ := hrv_prop (u, FTilde u) hq_ball
    let p := Φinv (u, FTilde u)
    have hp_WTU : p ∈ WTilde ∩ U := hball_w (Metric.ball_subset_ball (min_le_left _ _) hp_ball)
    have hq_gr : Φ p ∈ graphOn FTilde δTilde := by
      rw [hΦp]
      exact mem_graphOn_iff.mpr ⟨⟨hu.le, hu_le.trans h2δ₃_δT⟩, rfl⟩
    have hp_gr : p ∈ graphOn FTilde δTilde := hWT_pre ⟨hp_WTU, hq_gr⟩
    obtain ⟨hp1_in, hp2_eq⟩ := mem_graphOn_iff.mp hp_gr
    have hp1_pos : 0 < p.1 := by
      by_contra hle
      have hp1_0 : p.1 = 0 := le_antisymm (not_lt.mp hle) hp1_in.1
      have hp_eq0 : Φinv (u, FTilde u) = (0, 0) :=
        Prod.ext hp1_0 (by rw [hp2_eq, hp1_0, hFT0])
      rw [hp_eq0, hΦ0] at hΦp
      have : (0 : ℝ) = u := congrArg Prod.fst hΦp
      linarith
    have hp1_lt_4δ₂ : p.1 ≤ 4 * δ₂ := by
      have h1 : ‖p‖ < r_loc := by
        dsimp only [p]
        rwa [Metric.mem_ball,
          show dist (Φinv (u, FTilde u)) ((0 : ℝ), (0 : ℝ)) = ‖Φinv (u, FTilde u)‖ from
            dist_zero_right _] at hp_ball
      have h2 : |p.1| ≤ ‖p‖ := Real.norm_eq_abs p.1 ▸ norm_fst_le p
      have h3 : r_loc ≤ 4 * δ₂ := min_le_right _ _
      rw [abs_of_pos hp1_pos] at h2
      linarith
    have hΦ_eq : (u, FTilde u) = Φ (p.1, FTilde p.1) := by
      have hpeq : (p.1, FTilde p.1) = p := Prod.ext rfl hp2_eq.symm
      rw [hpeq, hΦp]
    have hp1_2u : p.1 ≤ 2 * u :=
      hX₁_2u u p.1 hu (hu_le.trans (by linarith)) hp1_pos hp1_lt_4δ₂ hΦ_eq
    exact ⟨p.1, hp1_pos, hp1_2u, hp1_in.2, hΦ_eq⟩
  have hStep : ∀ x : ℝ, 0 < x → x ≤ δ₃ →
      ∃ x₂ : ℝ, 0 < x₂ ∧ x₂ < x - (1 / 2) * x ^ 2 ∧
        |FTilde x - F_N x| ≤ |FTilde x₂ - F_N x₂| := by
    intro x hx_pos hx_le
    obtain ⟨x₁, hx₁_pos, hx₁_2x, _, hx_eq⟩ := hpre_step hx_pos (by linarith)
    obtain ⟨x₂, hx₂_pos, hx₂_2x₁, _, hx₁_eq⟩ := hpre_step hx₁_pos (by linarith)
    obtain ⟨hx₂_lt, hy_mono⟩ :=
      hTwo x x₁ x₂ hx_pos (hx_le.trans hδ₃_δ₂) hx₁_pos hx₁_2x hx₂_pos hx₂_2x₁ hx_eq hx₁_eq
    exact ⟨x₂, hx₂_pos, hx₂_lt, hy_mono⟩
  have hpos := eq_on_Ioc_of_two_step_contraction hδN hFN_tang hFTilde_lim hStep
  refine ⟨δ₃, hδ₃_pos, le_min (hδ₃_δ₂.trans hδ₂_δN) (by linarith), fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rw [hFT0, hFN0]
  · exact hpos x ⟨hx_pos, hx.2⟩

/-- Counterexample demonstrating that the literal `[0, δ]` conclusion of Assertion 9 (``)
in `main1.tex` fails at `x = 0` without continuity of `F̃` at `0`:
for `Φ(x, y) = (x + x ^ 2, -y + x * y + 2 * y ^ 3)` (`μ = 0, lam = 1`, `U = univ`), any `N ≥ 100`,
and `F_N` produced by `assertion8`, the function `F̃ x = if x = 0 then 1 else 0` satisfies all
hypotheses of `` on `[0, 1]` (as well as local preimage invariance on
`Metric.ball (0, 0) (1 / 2)` and `[0, 1 / 4]`), yet `F̃ 0 = 1 ≠ 0 = F_N 0`. -/
theorem assertion9_zero_counterexample {N : ℕ} (hN : 100 ≤ N) :
    let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 + p.1 ^ 2, -p.2 + p.1 * p.2 + 2 * p.2 ^ 3)
    let FTilde : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 0
    IsDegenerateHyperbolic Φ univ 0 1 ∧
    ∃ (δ_N C_N : ℝ) (F_N : ℝ → ℝ),
      0 < δ_N ∧ 0 < C_N ∧
      ContDiffOn ℝ (N : ℕ∞) F_N (Icc 0 δ_N) ∧
      (∀ x ∈ Icc 0 δ_N, |F_N x| ≤ C_N * x ^ 3) ∧
      (∀ xBar ∈ Icc 0 δ_N, ∃ xHat ∈ Icc 0 xBar,
        (xHat, F_N xHat) ∈ (univ : Set (ℝ × ℝ)) ∧ (xBar, F_N xBar) = Φ (xHat, F_N xHat)) ∧
      Tendsto (fun x : ℝ ↦ Real.rpow x (-(2 / 3 : ℝ)) * FTilde x) (𝓝[>] 0) (𝓝 0) ∧
      (∀ xBar ∈ Icc (0 : ℝ) 1, ∃ xHat ∈ Icc 0 xBar,
        (xHat, FTilde xHat) ∈ (univ : Set (ℝ × ℝ)) ∧
        (xBar, FTilde xBar) = Φ (xHat, FTilde xHat)) ∧
      (Metric.ball ((0 : ℝ), (0 : ℝ)) (1 / 2) ∩ Φ ⁻¹' graphOn FTilde (1 / 4) ⊆
        graphOn FTilde (1 / 4)) ∧
      (∀ δ : ℝ, 0 < δ → ∃ x ∈ Icc 0 δ, FTilde x ≠ F_N x) := by
  intro Φ FTilde
  have hΦ : IsDegenerateHyperbolic Φ univ 0 1 := by
    rw [isDegenerateHyperbolic_def]
    refine ⟨isOpen_univ, mem_univ _, ?_, zero_lt_one, ?_, ?_⟩
    · have hx : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.1) := contDiff_fst
      have hy : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.2) := contDiff_snd
      exact (((hx.add (hx.pow 2))).prodMk
        ((hy.neg.add (hx.mul hy)).add (contDiff_const.mul (hy.pow 3)))).contDiffOn
    · have hzero : (fun p : ℝ × ℝ ↦ (Φ p).1 - (p.1 + p.1 ^ 2 + 0 * p.1 * p.2)) = 0 := by
        ext p; simp [Φ]
      rw [hzero]
      exact Asymptotics.isBigO_zero _ _
    · rw [Asymptotics.isBigO_iff]
      refine ⟨2, Eventually.of_forall fun p ↦ ?_⟩
      have hdiff : (Φ p).2 - (-p.2 + 1 * p.1 * p.2) = 2 * p.2 ^ 3 := by
        dsimp only [Φ]; ring
      rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos, abs_pow,
        Real.norm_of_nonneg (pow_nonneg (norm_nonneg p) 3)]
      have hy_le : |p.2| ≤ ‖p‖ := Real.norm_eq_abs p.2 ▸ norm_snd_le p
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy_le 3) two_pos.le
  obtain ⟨δ_N, C_N, F_N, _, _, hδN, hCN, _, hFN_cd, _, _, hFN_tang, _, hFN_inv⟩ :=
    assertion8 hN hΦ
  have hFT_lim :
      Tendsto (fun x : ℝ ↦ Real.rpow x (-(2 / 3 : ℝ)) * FTilde x) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [mem_Ioi] at hx
    simp [FTilde, hx.ne']
  have hFT_inv : ∀ xBar ∈ Icc (0 : ℝ) 1, ∃ xHat ∈ Icc 0 xBar,
      (xHat, FTilde xHat) ∈ (univ : Set (ℝ × ℝ)) ∧
      (xBar, FTilde xBar) = Φ (xHat, FTilde xHat) := by
    intro xBar hxBar
    rcases eq_or_lt_of_le hxBar.1 with rfl | hxBar_pos
    · refine ⟨0, ⟨le_rfl, le_rfl⟩, mem_univ _, ?_⟩
      ext <;> simp [Φ, FTilde]; norm_num
    · have hcont : ContinuousOn (fun t : ℝ ↦ t + t ^ 2) (Icc 0 xBar) :=
        (continuous_id.add (continuous_id.pow 2)).continuousOn
      have hmem : xBar ∈ Icc ((0 : ℝ) + 0 ^ 2) (xBar + xBar ^ 2) :=
        ⟨by norm_num; exact hxBar.1, by nlinarith [sq_nonneg xBar]⟩
      obtain ⟨xHat, hxHat_in, hxHat_eq⟩ := intermediate_value_Icc hxBar.1 hcont hmem
      have hxHat_ne : xHat ≠ 0 := by
        intro h0
        rw [h0] at hxHat_eq
        linarith
      refine ⟨xHat, hxHat_in, mem_univ _, ?_⟩
      ext
      · exact hxHat_eq.symm
      · simp [Φ, FTilde, hxBar_pos.ne', hxHat_ne]
  have hW_pre : Metric.ball ((0 : ℝ), (0 : ℝ)) (1 / 2) ∩ Φ ⁻¹' graphOn FTilde (1 / 4) ⊆
      graphOn FTilde (1 / 4) := by
    rintro ⟨x, y⟩ ⟨hp, hΦp⟩
    rw [Metric.mem_ball, show dist (x, y) ((0 : ℝ), (0 : ℝ)) = ‖(x, y)‖ from dist_zero_right _,
      Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hp
    obtain ⟨hx_lt, hy_lt⟩ := hp
    obtain ⟨hΦ1, hΦ2⟩ := mem_graphOn_iff.mp hΦp
    have hΦ1_ne0 : (Φ (x, y)).1 ≠ 0 := by
      intro h0
      have hfac : x * (1 + x) = 0 := by
        calc x * (1 + x) = (Φ (x, y)).1 := by dsimp only [Φ]; ring
          _ = 0 := h0
      rcases mul_eq_zero.mp hfac with hx0 | h1x
      · have hx_eq0 : x = 0 := hx0
        have hΦ2_val : (Φ (x, y)).2 = 1 := by
          simpa [FTilde, h0] using hΦ2
        have hy_bnd : |(Φ (x, y)).2| < 1 := by
          dsimp only at hy_lt
          have hy3 : |y| ^ 3 ≤ (1 / 2) ^ 3 :=
            pow_le_pow_left₀ (abs_nonneg _) hy_lt.le 3
          norm_num at hy3
          have heq : (Φ (x, y)).2 = -y + 2 * y ^ 3 := by
            dsimp only [Φ]; rw [hx_eq0]; ring
          calc |(Φ (x, y)).2| = |-y + 2 * y ^ 3| := by rw [heq]
            _ ≤ |-y| + |2 * y ^ 3| := abs_add_le _ _
            _ = |y| + 2 * |y| ^ 3 := by
                rw [abs_neg, abs_mul, abs_two, abs_pow]
            _ < 1 / 2 + 2 * (1 / 8) := by linarith
            _ < 1 := by norm_num
        rw [hΦ2_val, abs_one] at hy_bnd
        linarith
      · linarith [(abs_lt.mp hx_lt).1]
    have hΦ1_pos : 0 < (Φ (x, y)).1 := lt_of_le_of_ne hΦ1.1 hΦ1_ne0.symm
    have hx_pos : 0 < x := by
      have hmul : 0 < x * (1 + x) := by
        calc 0 < (Φ (x, y)).1 := hΦ1_pos
          _ = x * (1 + x) := by dsimp only [Φ]; ring
      have h1x : 0 < 1 + x := by linarith [(abs_lt.mp hx_lt).1]
      exact pos_of_mul_pos_left hmul h1x.le
    have hx_le : x ≤ 1 / 4 := by
      have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
      have : x + x ^ 2 ≤ 1 / 4 := hΦ1.2
      linarith
    have hy0 : y = 0 := by
      have hFT0' : FTilde (Φ (x, y)).1 = 0 := by simp [FTilde, hΦ1_ne0]
      rw [hFT0'] at hΦ2
      have hfac : y * (-1 + x + 2 * y ^ 2) = 0 := by
        calc y * (-1 + x + 2 * y ^ 2) = (Φ (x, y)).2 := by dsimp only [Φ]; ring
          _ = 0 := hΦ2
      rcases mul_eq_zero.mp hfac with rfl | hneg
      · rfl
      · have hy2 : y ^ 2 < 1 / 4 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg y]
        linarith
    exact mem_graphOn_iff.mpr ⟨⟨hx_pos.le, hx_le⟩, by simp [FTilde, hx_pos.ne', hy0]⟩
  refine ⟨hΦ, δ_N, C_N, F_N, hδN, hCN, hFN_cd, hFN_tang, hFN_inv, hFT_lim, hFT_inv, hW_pre, ?_⟩
  intro δ hδ
  refine ⟨0, ⟨le_rfl, hδ.le⟩, ?_⟩
  have hFN0 : F_N 0 = 0 := by
    have h0 := hFN_tang 0 ⟨le_rfl, hδN.le⟩
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h0
    exact abs_nonpos_iff.mp h0
  simp [FTilde, hFN0]

end Papers.arxiv_2108_04887

end
