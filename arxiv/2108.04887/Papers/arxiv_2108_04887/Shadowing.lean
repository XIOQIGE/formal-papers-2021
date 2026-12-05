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

public import Papers.arxiv_2108_04887.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Compactness.Compact

/-!
# Shadowing Lemma for Degenerate Hyperbolic Maps

Formalizes Lemma 1.2 / Section 2.3 (Shadowing) of Charles Fefferman, *Invariant Curves for
Degenerate Hyperbolic Maps of the Plane* (`arXiv:2108.04887`).

## Main declarations

- `Papers.arxiv_2108_04887.shadowDist`: the weighted shadowing metric expression
  `(|x - x̂| + (x ^ 3)⁻¹ * |y - ŷ|) / x ^ 8`.
- `Papers.arxiv_2108_04887.exists_bound_and_lipschitz_on_closedBall`: uniform `C⁰` and Lipschitz
  bound for a `C^∞` planar function on a closed ball in an open set.
- `Papers.arxiv_2108_04887.exists_normalForm_lipschitz_bounds`: uniform `C⁰` and Lipschitz bounds
  on the normal-form coefficient functions `θA, θB, θC, θD, θE` on a closed ball `⊆ U`.
- `Papers.arxiv_2108_04887.shadowing_lemma`: Lemma 1.2 / Section 2.3 (``),
  contraction of `shadowDist` under `Φ` for sufficiently small `δ > 0`.
- `Papers.arxiv_2108_04887.shadowing_iterate`: repeated application of the shadowing lemma along
  an orbit of length `ν`.

## Source correspondence

Corresponds to `main1.tex`:
- Section 1, Lemma 1.2 (``) and Section 2.3 (`\eqref{eqn:-1}`–`\eqref{eqn:18}`):
  `shadowDist`, `shadowing_lemma`, `shadowing_iterate`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2108_04887

/-- The weighted shadowing discrepancy `(|x - x̂| + (x ^ 3)⁻¹ * |y - ŷ|) / x ^ 8` from
Lemma 1.2 / Section 2.3. -/
noncomputable def shadowDist (p q : ℝ × ℝ) : ℝ :=
  (|p.1 - q.1| + (p.1 ^ 3)⁻¹ * |p.2 - q.2|) / p.1 ^ 8

@[simp, grind =]
theorem shadowDist_def (p q : ℝ × ℝ) :
    shadowDist p q = (|p.1 - q.1| + (p.1 ^ 3)⁻¹ * |p.2 - q.2|) / p.1 ^ 8 := by
  unfold shadowDist
  rfl

/-- Nonnegativity of `shadowDist p q` when `0 < p.1`. -/
theorem shadowDist_nonneg {p q : ℝ × ℝ} (hp : 0 < p.1) : 0 ≤ shadowDist p q := by
  rw [shadowDist_def]
  positivity

/-- Uniform value and Lipschitz bound for a `C^∞` function on a closed ball `Metric.closedBall 0 r`
contained in an open set `U`. -/
theorem exists_bound_and_lipschitz_on_closedBall {θ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {r : ℝ}
    (hU : IsOpen U) (hr : 0 < r) (hsub : Metric.closedBall ((0 : ℝ), (0 : ℝ)) r ⊆ U)
    (hθ : ContDiffOn ℝ ∞ θ U) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ p ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r, |θ p| ≤ M) ∧
      (∀ p ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r,
        ∀ q ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r,
        |θ p - θ q| ≤ M * (|p.1 - q.1| + |p.2 - q.2|)) := by
  have hcomp : IsCompact (Metric.closedBall ((0 : ℝ), (0 : ℝ)) r) := isCompact_closedBall _ _
  have hne : (Metric.closedBall ((0 : ℝ), (0 : ℝ)) r).Nonempty :=
    ⟨(0, 0), by simpa [Metric.mem_closedBall, dist_zero_right] using hr.le⟩
  have hcont0 : ContinuousOn (fun p ↦ |θ p|) (Metric.closedBall (0, 0) r) :=
    (hθ.continuousOn.mono hsub).abs
  obtain ⟨p₀, hp₀, hmax0⟩ := hcomp.exists_isMaxOn hne hcont0
  have hfderiv : ContinuousOn (fun p ↦ ‖fderiv ℝ θ p‖) (Metric.closedBall (0, 0) r) := by
    have h1 : ContDiffOn ℝ (0 : ℕ∞) (fderiv ℝ θ) U :=
      hθ.fderiv_of_isOpen hU (by simp)
    exact (h1.continuousOn.mono hsub).norm
  obtain ⟨p₁, hp₁, hmax1⟩ := hcomp.exists_isMaxOn hne hfderiv
  let M : ℝ := max (|θ p₀|) (‖fderiv ℝ θ p₁‖)
  refine ⟨M, le_trans (abs_nonneg _) (le_max_left _ _), fun p hp ↦ ?_, fun p hp q hq ↦ ?_⟩
  · exact (hmax0 hp).trans (le_max_left _ _)
  · have hconv : Convex ℝ (Metric.closedBall ((0 : ℝ), (0 : ℝ)) r) := convex_closedBall _ _
    have hfd : ∀ z ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r,
        HasFDerivWithinAt θ (fderiv ℝ θ z) (Metric.closedBall (0, 0) r) z := fun z hz ↦
      (((hθ.contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt
        (by simp)).hasFDerivAt).hasFDerivWithinAt
    have hfb : ∀ z ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r, ‖fderiv ℝ θ z‖ ≤ M := fun z hz ↦
      (hmax1 hz).trans (le_max_right _ _)
    have hmvt := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hfd hfb hq hp
    rw [Real.norm_eq_abs] at hmvt
    have hnorm_le : ‖p - q‖ ≤ |p.1 - q.1| + |p.2 - q.2| := by
      rw [Prod.norm_def, max_le_iff]
      exact ⟨by simp [Real.norm_eq_abs], by simp [Real.norm_eq_abs]⟩
    exact hmvt.trans
      (mul_le_mul_of_nonneg_left hnorm_le (le_trans (abs_nonneg _) (le_max_left _ _)))

/-- Uniform value and Lipschitz constant `M ≥ 1` for all five coefficient functions of a map
in normal form on a closed ball `Metric.closedBall (0, 0) r₀ ⊆ U`. -/
theorem exists_normalForm_lipschitz_bounds {Φ : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)}
    {lam : ℝ} {N : ℕ} (hΦ : IsNormalForm Φ U lam N) :
    ∃ (r₀ M : ℝ) (θA θB θC θD θE : ℝ × ℝ → ℝ),
      0 < r₀ ∧ 1 ≤ M ∧ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r₀ ⊆ U ∧
      ContDiffOn ℝ ∞ θA U ∧ ContDiffOn ℝ ∞ θB U ∧ ContDiffOn ℝ ∞ θC U ∧
      ContDiffOn ℝ ∞ θD U ∧ ContDiffOn ℝ ∞ θE U ∧
      (∀ p ∈ U,
        (Φ p).1 = p.1 + p.1 ^ 2 + p.1 ^ 3 * θA p + p.2 * θB p ∧
        (Φ p).2 = -p.2 * (1 - lam * p.1 + p.2 * θC p + p.1 ^ 2 * θD p) + p.1 ^ N * θE p) ∧
      (∀ p ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r₀,
        |θA p| ≤ M ∧ |θB p| ≤ M ∧ |θC p| ≤ M ∧ |θD p| ≤ M ∧ |θE p| ≤ M) ∧
      (∀ p ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r₀,
        ∀ q ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r₀,
        |θA p - θA q| ≤ M * (|p.1 - q.1| + |p.2 - q.2|) ∧
        |θB p - θB q| ≤ M * (|p.1 - q.1| + |p.2 - q.2|) ∧
        |θC p - θC q| ≤ M * (|p.1 - q.1| + |p.2 - q.2|) ∧
        |θD p - θD q| ≤ M * (|p.1 - q.1| + |p.2 - q.2|) ∧
        |θE p - θE q| ≤ M * (|p.1 - q.1| + |p.2 - q.2|)) := by
  rw [isNormalForm_def] at hΦ
  obtain ⟨hU, h0, _, θA, θB, θC, θD, θE, hA, hB, hC, hD, hE, hEq⟩ := hΦ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU (0, 0) h0
  let r₀ : ℝ := r / 2
  have hr₀ : 0 < r₀ := half_pos hr
  have hsub : Metric.closedBall ((0 : ℝ), (0 : ℝ)) r₀ ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp only [r₀]; linarith : r₀ < r)).trans hball
  obtain ⟨MA, _, hMA0, hMA1⟩ := exists_bound_and_lipschitz_on_closedBall hU hr₀ hsub hA
  obtain ⟨MB, _, hMB0, hMB1⟩ := exists_bound_and_lipschitz_on_closedBall hU hr₀ hsub hB
  obtain ⟨MC, _, hMC0, hMC1⟩ := exists_bound_and_lipschitz_on_closedBall hU hr₀ hsub hC
  obtain ⟨MD, _, hMD0, hMD1⟩ := exists_bound_and_lipschitz_on_closedBall hU hr₀ hsub hD
  obtain ⟨ME, _, hME0, hME1⟩ := exists_bound_and_lipschitz_on_closedBall hU hr₀ hsub hE
  let M : ℝ := max 1 (max MA (max MB (max MC (max MD ME))))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMA : MA ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMB : MB ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hMC : MC ≤ M := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)
  have hMD : MD ≤ M := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  have hME : ME ≤ M := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  refine ⟨r₀, M, θA, θB, θC, θD, θE, hr₀, hM1, hsub, hA, hB, hC, hD, hE, hEq, ?_, ?_⟩
  · intro p hp
    exact ⟨(hMA0 p hp).trans hMA, (hMB0 p hp).trans hMB, (hMC0 p hp).trans hMC,
      (hMD0 p hp).trans hMD, (hME0 p hp).trans hME⟩
  · intro p hp q hq
    have hnn : 0 ≤ |p.1 - q.1| + |p.2 - q.2| := by positivity
    exact ⟨(hMA1 p hp q hq).trans (mul_le_mul_of_nonneg_right hMA hnn),
      (hMB1 p hp q hq).trans (mul_le_mul_of_nonneg_right hMB hnn),
      (hMC1 p hp q hq).trans (mul_le_mul_of_nonneg_right hMC hnn),
      (hMD1 p hp q hq).trans (mul_le_mul_of_nonneg_right hMD hnn),
      (hME1 p hp q hq).trans (mul_le_mul_of_nonneg_right hME hnn)⟩

/-- Difference of powers bound: for `0 ≤ a, b ≤ B` and `k ≥ 1`,
`|a ^ k - b ^ k| ≤ k * B ^ (k - 1) * |a - b|`. -/
private lemma abs_pow_sub_pow_le {a b B : ℝ} {k : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haB : a ≤ B) (hbB : b ≤ B) (hk : 1 ≤ k) :
    |a ^ k - b ^ k| ≤ (k : ℝ) * B ^ (k - 1) * |a - b| := by
  have hB : 0 ≤ B := ha.trans haB
  have hgeom : a ^ k - b ^ k = (a - b) * ∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i) := by
    have := geom_sum₂_mul a b k
    linarith [this]
  rw [hgeom, abs_mul]
  have hsum_le : |∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i)| ≤ (k : ℝ) * B ^ (k - 1) := by
    calc |∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i)|
        ≤ ∑ i ∈ Finset.range k, |a ^ i * b ^ (k - 1 - i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range k, B ^ (k - 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          rw [abs_of_nonneg (mul_nonneg (pow_nonneg ha i) (pow_nonneg hb _))]
          calc a ^ i * b ^ (k - 1 - i)
              ≤ B ^ i * B ^ (k - 1 - i) :=
                mul_le_mul (pow_le_pow_left₀ ha haB i) (pow_le_pow_left₀ hb hbB _)
                  (pow_nonneg hb _) (pow_nonneg hB i)
            _ = B ^ (i + (k - 1 - i)) := (pow_add B i _).symm
            _ = B ^ (k - 1) := by congr 1; omega
      _ = (k : ℝ) * B ^ (k - 1) := by simp
  calc |a - b| * |∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i)|
      ≤ |a - b| * ((k : ℝ) * B ^ (k - 1)) := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
    _ = (k : ℝ) * B ^ (k - 1) * |a - b| := by ring

/-- Helper: `|X - Xh|` estimate (Eq. 11) from Section 2.3. -/
private lemma shadowing_x_diff_bound {x y xh yh M A_p A_q B_p B_q X Xh : ℝ} {N : ℕ}
    (hN : 100 ≤ N) (hM : 1 ≤ M) (hx_pos : 0 < x) (hx1 : x ≤ 1 / 100)
    (hy_le : |y| ≤ x ^ N) (hdx : |x - xh| ≤ x ^ 8) (hxh_pos : 0 < xh) (hxh_hi : xh ≤ 2 * x)
    (hX : X = x + x ^ 2 + x ^ 3 * A_p + y * B_p)
    (hXh : Xh = xh + xh ^ 2 + xh ^ 3 * A_q + yh * B_q)
    (hAq : |A_q| ≤ M) (hBq : |B_q| ≤ M)
    (hAL : |A_p - A_q| ≤ M * (|x - xh| + |y - yh|))
    (hBL : |B_p - B_q| ≤ M * (|x - xh| + |y - yh|)) :
    |X - Xh| ≤ (1 + 2 * x + 16 * M * x ^ 2) * |x - xh| + 3 * M * |y - yh| := by
  have hx_lt1 : x < 1 := by linarith
  have hx3_pos : 0 < x ^ 3 := pow_pos hx_pos 3
  have hxN_x2 : x ^ N ≤ x ^ 2 := pow_le_pow_of_le_one hx_pos.le hx_lt1.le (by omega)
  have hx8_x2 : x ^ 8 ≤ x ^ 2 := pow_le_pow_of_le_one hx_pos.le hx_lt1.le (by omega)
  have hx3_1 : x ^ 3 ≤ 1 := pow_le_one₀ hx_pos.le hx_lt1.le
  have hxN_1 : x ^ N ≤ 1 := pow_le_one₀ hx_pos.le hx_lt1.le
  have h85 : |(x + x ^ 2) - (xh + xh ^ 2)| ≤ (1 + 2 * x + x ^ 8) * |x - xh| := by
    have hfac : (x + x ^ 2) - (xh + xh ^ 2) = (x - xh) * (1 + x + xh) := by ring
    rw [hfac, abs_mul, abs_of_pos (by linarith : 0 < 1 + x + xh), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have := (abs_sub_le_iff.mp hdx).2
    linarith
  have h9 : |x ^ 3 * A_p - xh ^ 3 * A_q| ≤
      13 * M * x ^ 2 * |x - xh| + M * x ^ 3 * |y - yh| := by
    have hsplit : x ^ 3 * A_p - xh ^ 3 * A_q =
        (x ^ 3 - xh ^ 3) * A_q + x ^ 3 * (A_p - A_q) := by ring
    rw [hsplit]
    have hpow3 : |x ^ 3 - xh ^ 3| ≤ 12 * x ^ 2 * |x - xh| := by
      have h := abs_pow_sub_pow_le hx_pos.le hxh_pos.le (by linarith : x ≤ 2 * x) hxh_hi
        (by omega : 1 ≤ 3)
      calc |x ^ 3 - xh ^ 3| ≤ (3 : ℝ) * (2 * x) ^ 2 * |x - xh| := by simpa using h
        _ = 12 * x ^ 2 * |x - xh| := by ring
    have h1 : |(x ^ 3 - xh ^ 3) * A_q + x ^ 3 * (A_p - A_q)| ≤
        (12 * M * x ^ 2 + M * x ^ 3) * |x - xh| + M * x ^ 3 * |y - yh| := by
      calc |(x ^ 3 - xh ^ 3) * A_q + x ^ 3 * (A_p - A_q)|
          ≤ |(x ^ 3 - xh ^ 3) * A_q| + |x ^ 3 * (A_p - A_q)| := abs_add_le _ _
        _ = |x ^ 3 - xh ^ 3| * |A_q| + x ^ 3 * |A_p - A_q| := by
            rw [abs_mul, abs_mul, abs_of_pos hx3_pos]
        _ ≤ (12 * x ^ 2 * |x - xh|) * M + x ^ 3 * (M * (|x - xh| + |y - yh|)) :=
            add_le_add (mul_le_mul hpow3 hAq (abs_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_left hAL hx3_pos.le)
        _ = (12 * M * x ^ 2 + M * x ^ 3) * |x - xh| + M * x ^ 3 * |y - yh| := by ring
    have hx3_le_x2 : M * x ^ 3 ≤ M * x ^ 2 := by
      have : x ^ 3 ≤ x ^ 2 := pow_le_pow_of_le_one hx_pos.le hx_lt1.le (by omega)
      exact mul_le_mul_of_nonneg_left this (by linarith)
    refine h1.trans (add_le_add ?_ le_rfl)
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have h10 : |y * B_p - yh * B_q| ≤ M * x ^ N * |x - xh| + 2 * M * |y - yh| := by
    have hsplit : y * B_p - yh * B_q = (y - yh) * B_q + y * (B_p - B_q) := by ring
    rw [hsplit]
    have h1 : |(y - yh) * B_q + y * (B_p - B_q)| ≤
        M * x ^ N * |x - xh| + (M + M * x ^ N) * |y - yh| := by
      calc |(y - yh) * B_q + y * (B_p - B_q)|
          ≤ |(y - yh) * B_q| + |y * (B_p - B_q)| := abs_add_le _ _
        _ = |y - yh| * |B_q| + |y| * |B_p - B_q| := by rw [abs_mul, abs_mul]
        _ ≤ |y - yh| * M + x ^ N * (M * (|x - xh| + |y - yh|)) :=
            add_le_add (mul_le_mul_of_nonneg_left hBq (abs_nonneg _))
              (mul_le_mul hy_le hBL (abs_nonneg _) (pow_nonneg hx_pos.le N))
        _ = M * x ^ N * |x - xh| + (M + M * x ^ N) * |y - yh| := by ring
    refine h1.trans (add_le_add le_rfl ?_)
    have hMxN : M * x ^ N ≤ M := mul_le_of_le_one_right (by linarith) hxN_1
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hsplit : X - Xh = ((x + x ^ 2) - (xh + xh ^ 2)) +
      (x ^ 3 * A_p - xh ^ 3 * A_q) + (y * B_p - yh * B_q) := by linarith
  rw [hsplit]
  have htri : |((x + x ^ 2) - (xh + xh ^ 2)) + (x ^ 3 * A_p - xh ^ 3 * A_q) +
        (y * B_p - yh * B_q)| ≤
      |(x + x ^ 2) - (xh + xh ^ 2)| + |x ^ 3 * A_p - xh ^ 3 * A_q| + |y * B_p - yh * B_q| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hsum : |(x + x ^ 2) - (xh + xh ^ 2)| + |x ^ 3 * A_p - xh ^ 3 * A_q| + |y * B_p - yh * B_q| ≤
      (1 + 2 * x + x ^ 8 + 13 * M * x ^ 2 + M * x ^ N) * |x - xh| +
        (M * x ^ 3 + 2 * M) * |y - yh| := by
    linarith
  refine htri.trans (hsum.trans (add_le_add ?_ ?_))
  · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hx8_M : x ^ 8 ≤ M * x ^ 2 := hx8_x2.trans (le_mul_of_one_le_left (sq_nonneg x) hM)
    have hMN : M * x ^ N ≤ M * x ^ 2 := mul_le_mul_of_nonneg_left hxN_x2 (by linarith)
    have hM2_nn : 0 ≤ M * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg x)
    linarith
  · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hM3 : M * x ^ 3 ≤ M := mul_le_of_le_one_right (by linarith) hx3_1
    linarith

/-- Helper: `|x ^ (N + 100) * E_p - xh ^ (N + 100) * E_q|` estimate (Eq. 8) from Section 2.3. -/
private lemma shadowing_E_diff_bound {x y xh yh M E_p E_q : ℝ} {N : ℕ}
    (hM : 1 ≤ M) (hx_pos : 0 < x) (hx1 : x ≤ 1 / 100)
    (hdx : |x - xh| ≤ x ^ 8) (hxh_pos : 0 < xh)
    (hNx : ((N : ℝ) + 100) * x ≤ 1 / 1000) (hMx : M * x ≤ 1 / 100000)
    (hEq : |E_q| ≤ M) (hEL : |E_p - E_q| ≤ M * (|x - xh| + |y - yh|)) :
    |x ^ (N + 100) * E_p - xh ^ (N + 100) * E_q| ≤ x ^ N * (|x - xh| + |y - yh|) := by
  have hx_lt1 : x < 1 := by linarith
  let B : ℝ := x * (1 + x ^ 7)
  have hxB : x ≤ B := by
    dsimp only [B]
    have h7 : 0 ≤ x ^ 7 := pow_nonneg hx_pos.le 7
    have : x * 1 ≤ x * (1 + x ^ 7) := mul_le_mul_of_nonneg_left (by linarith) hx_pos.le
    linarith
  have hxhB : xh ≤ B := by
    have h1 := (abs_sub_le_iff.mp hdx).2
    dsimp only [B]
    have h8 : x ^ 8 = x * x ^ 7 := by ring
    linarith
  have hpowE : |x ^ (N + 100) - xh ^ (N + 100)| ≤
      ((N + 100 : ℕ) : ℝ) * B ^ (N + 99) * |x - xh| := by
    have := abs_pow_sub_pow_le hx_pos.le hxh_pos.le hxB hxhB (by omega : 1 ≤ N + 100)
    simpa using this
  have hx6 : x ^ 6 ≤ 1 := pow_le_one₀ hx_pos.le hx_lt1.le
  have harg : ((N + 99 : ℕ) : ℝ) * x ^ 7 ≤ 1 := by
    have h1 : ((N + 99 : ℕ) : ℝ) ≤ (N : ℝ) + 100 := by push_cast; linarith
    calc ((N + 99 : ℕ) : ℝ) * x ^ 7
        ≤ ((N : ℝ) + 100) * x ^ 7 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hx_pos.le 7)
      _ = (((N : ℝ) + 100) * x) * x ^ 6 := by ring
      _ ≤ (1 / 1000) * 1 := mul_le_mul hNx hx6 (pow_nonneg hx_pos.le 6) (by norm_num)
      _ ≤ 1 := by norm_num
  have h1x7 : (1 + x ^ 7) ^ (N + 99) ≤ 3 := by
    have hexp1 : 1 + x ^ 7 ≤ Real.exp (x ^ 7) := by
      linarith [Real.add_one_le_exp (x ^ 7)]
    have hexp2 : (1 + x ^ 7) ^ (N + 99) ≤ (Real.exp (x ^ 7)) ^ (N + 99) :=
      pow_le_pow_left₀ (by positivity) hexp1 (N + 99)
    rw [← Real.exp_nat_mul] at hexp2
    have he3 : Real.exp 1 ≤ 3 := (le_of_lt Real.exp_one_lt_d9).trans (by norm_num)
    exact hexp2.trans ((Real.exp_le_exp.mpr harg).trans he3)
  have hB_pow : B ^ (N + 99) ≤ 3 * x ^ (N + 99) := by
    dsimp only [B]
    rw [mul_pow, mul_comm (x ^ (N + 99))]
    exact mul_le_mul_of_nonneg_right h1x7 (pow_nonneg hx_pos.le (N + 99))
  have hcoeff1 : ((N + 100 : ℕ) : ℝ) * (3 * x ^ (N + 99)) * M ≤ x ^ N / 2 := by
    have hNcast : ((N + 100 : ℕ) : ℝ) = (N : ℝ) + 100 := by push_cast; ring
    rw [hNcast, pow_add]
    have hx97 : x ^ 97 ≤ 1 := pow_le_one₀ hx_pos.le hx_lt1.le
    have hprod1 : 3 * (((N : ℝ) + 100) * x) * (M * x) ≤ 1 / 2 := by
      have h1 : ((N : ℝ) + 100) * x * (M * x) ≤ (1 / 1000) * (1 / 100000) :=
        mul_le_mul hNx hMx (by positivity) (by norm_num)
      linarith
    have hprod2 : 3 * (((N : ℝ) + 100) * x) * (M * x) * x ^ 97 ≤ 1 / 2 :=
      (mul_le_of_le_one_right (by positivity) hx97).trans hprod1
    calc ((N : ℝ) + 100) * (3 * (x ^ N * x ^ 99)) * M
        = x ^ N * (3 * (((N : ℝ) + 100) * x) * (M * x) * x ^ 97) := by ring
      _ ≤ x ^ N * (1 / 2) := mul_le_mul_of_nonneg_left hprod2 (pow_nonneg hx_pos.le N)
      _ = x ^ N / 2 := by ring
  have hcoeff2 : x ^ (N + 100) * M ≤ x ^ N / 2 := by
    rw [pow_add]
    have hx99 : x ^ 99 ≤ 1 := pow_le_one₀ hx_pos.le hx_lt1.le
    have hprod : (M * x) * x ^ 99 ≤ 1 / 2 :=
      (mul_le_of_le_one_right (by positivity) hx99).trans (by linarith)
    calc x ^ N * x ^ 100 * M = x ^ N * ((M * x) * x ^ 99) := by ring
      _ ≤ x ^ N * (1 / 2) := mul_le_mul_of_nonneg_left hprod (pow_nonneg hx_pos.le N)
      _ = x ^ N / 2 := by ring
  have hsplit : x ^ (N + 100) * E_p - xh ^ (N + 100) * E_q =
      (x ^ (N + 100) - xh ^ (N + 100)) * E_q + x ^ (N + 100) * (E_p - E_q) := by ring
  rw [hsplit]
  have h1 : |x ^ (N + 100) - xh ^ (N + 100)| ≤
      ((N + 100 : ℕ) : ℝ) * (3 * x ^ (N + 99)) * |x - xh| :=
    hpowE.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hB_pow (Nat.cast_nonneg _)) (abs_nonneg _))
  calc |(x ^ (N + 100) - xh ^ (N + 100)) * E_q + x ^ (N + 100) * (E_p - E_q)|
      ≤ |(x ^ (N + 100) - xh ^ (N + 100)) * E_q| + |x ^ (N + 100) * (E_p - E_q)| := abs_add_le _ _
    _ = |x ^ (N + 100) - xh ^ (N + 100)| * |E_q| + x ^ (N + 100) * |E_p - E_q| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx_pos.le _)]
    _ ≤ (((N + 100 : ℕ) : ℝ) * (3 * x ^ (N + 99)) * |x - xh|) * M +
          x ^ (N + 100) * (M * (|x - xh| + |y - yh|)) :=
        add_le_add (mul_le_mul h1 hEq (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left hEL (pow_nonneg hx_pos.le _))
    _ = (((N + 100 : ℕ) : ℝ) * (3 * x ^ (N + 99)) * M) * |x - xh| +
          (x ^ (N + 100) * M) * (|x - xh| + |y - yh|) := by ring
    _ ≤ (x ^ N / 2) * |x - xh| + (x ^ N / 2) * (|x - xh| + |y - yh|) :=
        add_le_add (mul_le_mul_of_nonneg_right hcoeff1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hcoeff2 (by positivity))
    _ ≤ x ^ N * (|x - xh| + |y - yh|) := by
        have hnn : 0 ≤ (x ^ N / 2) * |y - yh| := by positivity
        linarith

/-- Helper: `|Y - Yh|` estimate (Eq. 14) from Section 2.3. -/
private lemma shadowing_y_diff_bound {x y xh yh lam M C_p C_q D_p D_q E_p E_q Y Yh : ℝ} {N : ℕ}
    (hM : 1 ≤ M) (hlam : 0 < lam) (hx_pos : 0 < x) (hx1 : x ≤ 1 / 100)
    (hy_le : |y| ≤ x ^ N) (hdx : |x - xh| ≤ x ^ 8)
    (hxh_lo : x / 2 ≤ xh) (hxh_hi : xh ≤ 2 * x) (hyh_le : |yh| ≤ 2 * x ^ 11)
    (hlam_x : lam * x ≤ 1 / 100) (h12Mx_lam : 12 * M * x ≤ lam)
    (hNx : ((N : ℝ) + 100) * x ≤ 1 / 1000) (hMx : M * x ≤ 1 / 100000)
    (hY : Y = -y * (1 - lam * x + y * C_p + x ^ 2 * D_p) + x ^ (N + 100) * E_p)
    (hYh : Yh = -yh * (1 - lam * xh + yh * C_q + xh ^ 2 * D_q) + xh ^ (N + 100) * E_q)
    (hCq : |C_q| ≤ M) (hDq : |D_q| ≤ M) (hEq : |E_q| ≤ M)
    (hCL : |C_p - C_q| ≤ M * (|x - xh| + |y - yh|))
    (hDL : |D_p - D_q| ≤ M * (|x - xh| + |y - yh|))
    (hEL : |E_p - E_q| ≤ M * (|x - xh| + |y - yh|)) :
    |Y - Yh| ≤ (1 + (lam + 5 * M + 1) * x ^ N) * |y - yh| +
      (lam + 5 * M + 1) * x ^ N * |x - xh| := by
  have hx_lt1 : x < 1 := by linarith
  have hxh_pos : 0 < xh := by linarith
  have h7 : |(-lam * x + y * C_p + x ^ 2 * D_p) - (-lam * xh + yh * C_q + xh ^ 2 * D_q)| ≤
      (lam + 5 * M) * (|x - xh| + |y - yh|) := by
    have hsplit : (-lam * x + y * C_p + x ^ 2 * D_p) - (-lam * xh + yh * C_q + xh ^ 2 * D_q) =
        (-lam * (x - xh)) + ((y - yh) * C_q + y * (C_p - C_q)) +
        ((x ^ 2 - xh ^ 2) * D_q + x ^ 2 * (D_p - D_q)) := by ring
    rw [hsplit]
    have h1 : |-lam * (x - xh)| = lam * |x - xh| := by
      rw [abs_mul, abs_neg, abs_of_pos hlam]
    have hy1 : |y| ≤ 1 := hy_le.trans (pow_le_one₀ hx_pos.le hx_lt1.le)
    have h2 : |(y - yh) * C_q + y * (C_p - C_q)| ≤
        M * |y - yh| + M * (|x - xh| + |y - yh|) := by
      calc |(y - yh) * C_q + y * (C_p - C_q)|
          ≤ |(y - yh) * C_q| + |y * (C_p - C_q)| := abs_add_le _ _
        _ = |y - yh| * |C_q| + |y| * |C_p - C_q| := by rw [abs_mul, abs_mul]
        _ ≤ |y - yh| * M + 1 * (M * (|x - xh| + |y - yh|)) :=
            add_le_add (mul_le_mul_of_nonneg_left hCq (abs_nonneg _))
              (mul_le_mul hy1 hCL (abs_nonneg _) zero_le_one)
        _ = M * |y - yh| + M * (|x - xh| + |y - yh|) := by ring
    have hx2_1 : x ^ 2 ≤ 1 := pow_le_one₀ hx_pos.le hx_lt1.le
    have h3 : |(x ^ 2 - xh ^ 2) * D_q + x ^ 2 * (D_p - D_q)| ≤
        M * |x - xh| + M * (|x - xh| + |y - yh|) := by
      have hx2_diff : |x ^ 2 - xh ^ 2| ≤ |x - xh| := by
        rw [show x ^ 2 - xh ^ 2 = (x - xh) * (x + xh) by ring, abs_mul,
          abs_of_pos (by linarith : 0 < x + xh)]
        exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
      calc |(x ^ 2 - xh ^ 2) * D_q + x ^ 2 * (D_p - D_q)|
          ≤ |(x ^ 2 - xh ^ 2) * D_q| + |x ^ 2 * (D_p - D_q)| := abs_add_le _ _
        _ = |x ^ 2 - xh ^ 2| * |D_q| + x ^ 2 * |D_p - D_q| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x)]
        _ ≤ |x - xh| * M + 1 * (M * (|x - xh| + |y - yh|)) :=
            add_le_add (mul_le_mul hx2_diff hDq (abs_nonneg _) (abs_nonneg _))
              (mul_le_mul hx2_1 hDL (abs_nonneg _) zero_le_one)
        _ = M * |x - xh| + M * (|x - xh| + |y - yh|) := by ring
    have htri : |-lam * (x - xh) + ((y - yh) * C_q + y * (C_p - C_q)) +
          ((x ^ 2 - xh ^ 2) * D_q + x ^ 2 * (D_p - D_q))| ≤
        |-lam * (x - xh)| + |(y - yh) * C_q + y * (C_p - C_q)| +
          |(x ^ 2 - xh ^ 2) * D_q + x ^ 2 * (D_p - D_q)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hM_nn : 0 ≤ M * |x - xh| := by positivity
    have hlam_nn : 0 ≤ lam * |y - yh| := by positivity
    have hMy_nn : 0 ≤ M * |y - yh| := by positivity
    linarith
  have h8 := shadowing_E_diff_bound hM hx_pos hx1 hdx hxh_pos hNx hMx hEq hEL
  have h13_factor : |1 - lam * xh + yh * C_q + xh ^ 2 * D_q| ≤ 1 := by
    have hyh_bound : |yh * C_q| ≤ 2 * M * x ^ 11 := by
      rw [abs_mul]
      calc |yh| * |C_q| ≤ (2 * x ^ 11) * M := mul_le_mul hyh_le hCq (abs_nonneg _) (by positivity)
        _ = 2 * M * x ^ 11 := by ring
    have hxh2_bound : |xh ^ 2 * D_q| ≤ 4 * M * x ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg xh)]
      have hsq : xh ^ 2 ≤ 4 * x ^ 2 := by
        have := mul_le_mul hxh_hi hxh_hi hxh_pos.le (by linarith)
        linarith
      calc xh ^ 2 * |D_q| ≤ (4 * x ^ 2) * M := mul_le_mul hsq hDq (abs_nonneg _) (by positivity)
        _ = 4 * M * x ^ 2 := by ring
    have hx11_x2 : x ^ 11 ≤ x ^ 2 := pow_le_pow_of_le_one hx_pos.le hx_lt1.le (by omega)
    have h2Mx11 : 2 * M * x ^ 11 ≤ 2 * M * x ^ 2 :=
      mul_le_mul_of_nonneg_left hx11_x2 (by linarith)
    have h6Mx2_le : 6 * M * x ^ 2 ≤ lam * xh := by
      calc 6 * M * x ^ 2 = (12 * M * x) * (x / 2) := by ring
        _ ≤ lam * xh := mul_le_mul h12Mx_lam hxh_lo (by linarith) hlam.le
    have hlam_xh : lam * xh ≤ 1 / 2 := by
      have : lam * xh ≤ lam * (2 * x) := mul_le_mul_of_nonneg_left hxh_hi hlam.le
      linarith
    have h1 := abs_le.mp hyh_bound
    have h2 := abs_le.mp hxh2_bound
    rw [abs_le]
    constructor <;> linarith
  have hsplit : Y - Yh = -(y - yh) * (1 - lam * xh + yh * C_q + xh ^ 2 * D_q) +
      (-y) * ((-lam * x + y * C_p + x ^ 2 * D_p) - (-lam * xh + yh * C_q + xh ^ 2 * D_q)) +
      (x ^ (N + 100) * E_p - xh ^ (N + 100) * E_q) := by linarith
  rw [hsplit]
  have htri : |-(y - yh) * (1 - lam * xh + yh * C_q + xh ^ 2 * D_q) +
        (-y) * ((-lam * x + y * C_p + x ^ 2 * D_p) - (-lam * xh + yh * C_q + xh ^ 2 * D_q)) +
        (x ^ (N + 100) * E_p - xh ^ (N + 100) * E_q)| ≤
      |y - yh| * |1 - lam * xh + yh * C_q + xh ^ 2 * D_q| +
      |y| * |(-lam * x + y * C_p + x ^ 2 * D_p) - (-lam * xh + yh * C_q + xh ^ 2 * D_q)| +
      |x ^ (N + 100) * E_p - xh ^ (N + 100) * E_q| := by
    have hstep : |-(y - yh) * (1 - lam * xh + yh * C_q + xh ^ 2 * D_q) +
          (-y) * ((-lam * x + y * C_p + x ^ 2 * D_p) - (-lam * xh + yh * C_q + xh ^ 2 * D_q)) +
          (x ^ (N + 100) * E_p - xh ^ (N + 100) * E_q)| ≤
        |-(y - yh) * (1 - lam * xh + yh * C_q + xh ^ 2 * D_q)| +
        |(-y) * ((-lam * x + y * C_p + x ^ 2 * D_p) - (-lam * xh + yh * C_q + xh ^ 2 * D_q))| +
        |x ^ (N + 100) * E_p - xh ^ (N + 100) * E_q| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    simpa only [abs_mul, abs_neg] using hstep
  calc |-(y - yh) * (1 - lam * xh + yh * C_q + xh ^ 2 * D_q) +
          (-y) * ((-lam * x + y * C_p + x ^ 2 * D_p) - (-lam * xh + yh * C_q + xh ^ 2 * D_q)) +
          (x ^ (N + 100) * E_p - xh ^ (N + 100) * E_q)|
      ≤ |y - yh| * 1 + x ^ N * ((lam + 5 * M) * (|x - xh| + |y - yh|)) +
        x ^ N * (|x - xh| + |y - yh|) := by
        refine htri.trans (add_le_add (add_le_add ?_ ?_) h8)
        · exact mul_le_mul_of_nonneg_left h13_factor (abs_nonneg _)
        · exact mul_le_mul hy_le h7 (abs_nonneg _) (pow_nonneg hx_pos.le N)
    _ = (1 + (lam + 5 * M + 1) * x ^ N) * |y - yh| +
        (lam + 5 * M + 1) * x ^ N * |x - xh| := by ring

/-- **Lemma 1.2 / Section 2.3 (Shadowing Lemma)**: Let `Φ` be in normal form of order `N + 100`
(`N ≥ 100`) on `U` with `lam > 0`. Then there exists `δ₀ > 0` such that whenever
`(x, y), (x̂, ŷ) ∈ ℝ × ℝ` satisfy `0 < x ≤ δ₀`, `|y| ≤ x ^ N`, and
`shadowDist (x, y) (x̂, ŷ) ≤ 1`, both `(x, y)` and `(x̂, ŷ)` lie in `U`,
`x ≤ (Φ (x, y)).1 ≤ x + 2 * x ^ 2`, `|(Φ (x, y)).2| ≤ (Φ (x, y)).1 ^ N`, and
`shadowDist (Φ (x, y)) (Φ (x̂, ŷ)) ≤ shadowDist (x, y) (x̂, ŷ)`. -/
theorem shadowing_lemma {Φ : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {lam : ℝ} {N : ℕ}
    (hN : 100 ≤ N) (hΦ : IsNormalForm Φ U lam (N + 100)) :
    ∃ δ₀ > 0, Metric.closedBall ((0 : ℝ), (0 : ℝ)) (4 * δ₀) ⊆ U ∧
      ∀ p q : ℝ × ℝ, 0 < p.1 → p.1 ≤ δ₀ → |p.2| ≤ p.1 ^ N →
        shadowDist p q ≤ 1 →
        p ∈ U ∧ q ∈ U ∧
        p.1 ≤ (Φ p).1 ∧
        (Φ p).1 ≤ p.1 + 2 * p.1 ^ 2 ∧
        |(Φ p).2| ≤ (Φ p).1 ^ N ∧
        shadowDist (Φ p) (Φ q) ≤ shadowDist p q := by
  have hlam : 0 < lam := by
    rw [isNormalForm_def] at hΦ
    exact hΦ.2.2.1
  obtain ⟨r₀, M, θA, θB, θC, θD, θE, hr₀, hM1, hsub, _, _, _, _, _, hEq, hBnd, hLip⟩ :=
    exists_normalForm_lipschitz_bounds hΦ
  let K : ℝ := 100 * (M + lam + (N : ℝ) + 100)
  have hK_pos : 0 < K := by positivity
  let δ₀ : ℝ := min (min (r₀ / 4) (1 / 100))
    (min (lam / (10 * K)) (1 / (1000 * K)))
  have hδ₀_pos : 0 < δ₀ := by
    refine lt_min (lt_min (by linarith) (by norm_num))
      (lt_min (div_pos hlam (by positivity)) (div_pos one_pos (by positivity)))
  have hδ₀_r : 4 * δ₀ ≤ r₀ := by
    have : δ₀ ≤ r₀ / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hδ₀_small : δ₀ ≤ 1 / 100 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₀_lam : δ₀ ≤ lam / (10 * K) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₀_K : δ₀ ≤ 1 / (1000 * K) := (min_le_right _ _).trans (min_le_right _ _)
  have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hKM : M ≤ K / 100 := by dsimp only [K]; linarith
  have hKlam : lam ≤ K / 100 := by dsimp only [K]; linarith
  have hKN : (N : ℝ) + 100 ≤ K / 100 := by dsimp only [K]; linarith
  have hKδ : K * δ₀ ≤ 1 / 1000 := by
    calc K * δ₀ ≤ K * (1 / (1000 * K)) := mul_le_mul_of_nonneg_left hδ₀_K hK_pos.le
      _ = 1 / 1000 := by field_simp [hK_pos.ne']
  have hMδ : M * δ₀ ≤ 1 / 100000 := by
    calc M * δ₀ ≤ (K / 100) * δ₀ := mul_le_mul_of_nonneg_right hKM hδ₀_pos.le
      _ = (K * δ₀) / 100 := by ring
      _ ≤ (1 / 1000) / 100 := div_le_div_of_nonneg_right hKδ (by norm_num)
      _ = 1 / 100000 := by norm_num
  have hKδ_lam : 10 * K * δ₀ ≤ lam := by
    calc 10 * K * δ₀ ≤ 10 * K * (lam / (10 * K)) :=
          mul_le_mul_of_nonneg_left hδ₀_lam (by positivity)
      _ = lam := by field_simp [hK_pos.ne']
  refine ⟨δ₀, hδ₀_pos, (Metric.closedBall_subset_closedBall hδ₀_r).trans hsub,
    fun p q hx_pos hx_le hy_le hsh ↦ ?_⟩
  set x := p.1
  set y := p.2
  set xh := q.1
  set yh := q.2
  have hx1 : x ≤ 1 / 100 := hx_le.trans hδ₀_small
  have hx_lt1 : x < 1 := by linarith
  have hx8_pos : 0 < x ^ 8 := pow_pos hx_pos 8
  have hx3_pos : 0 < x ^ 3 := pow_pos hx_pos 3
  have hsh_mul : |x - xh| + (x ^ 3)⁻¹ * |y - yh| ≤ x ^ 8 := by
    rw [shadowDist_def, div_le_one hx8_pos] at hsh
    exact hsh
  have hdx : |x - xh| ≤ x ^ 8 := by
    have hnn : 0 ≤ (x ^ 3)⁻¹ * |y - yh| := by positivity
    linarith
  have hdy : |y - yh| ≤ x ^ 11 := by
    have h1 : (x ^ 3)⁻¹ * |y - yh| ≤ x ^ 8 := by linarith [abs_nonneg (x - xh)]
    have h2 : |y - yh| ≤ x ^ 3 * x ^ 8 := by
      have := mul_le_mul_of_nonneg_left h1 hx3_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hx3_pos.ne', one_mul] at this
    simpa [← pow_add] using h2
  have hx8_le_half : x ^ 8 ≤ x / 2 := by
    have hpow7 : x ^ 7 ≤ (1 / 100 : ℝ) ^ 7 := pow_le_pow_left₀ hx_pos.le hx1 7
    have h7 : (1 / 100 : ℝ) ^ 7 ≤ 1 / 2 := by norm_num
    calc x ^ 8 = x * x ^ 7 := by ring
      _ ≤ x * (1 / 2) := mul_le_mul_of_nonneg_left (hpow7.trans h7) hx_pos.le
      _ = x / 2 := by ring
  have hxh_lo : x / 2 ≤ xh := by
    have := (abs_sub_le_iff.mp hdx).1
    linarith
  have hxh_hi : xh ≤ 2 * x := by
    have := (abs_sub_le_iff.mp hdx).2
    linarith
  have hxh_pos : 0 < xh := by linarith
  have hxN_le_x11 : x ^ N ≤ x ^ 11 := pow_le_pow_of_le_one hx_pos.le hx_lt1.le (by omega)
  have hxN_le_x3 : x ^ N ≤ x ^ 3 := pow_le_pow_of_le_one hx_pos.le hx_lt1.le (by omega)
  have hxN_le_x2 : x ^ N ≤ x ^ 2 := pow_le_pow_of_le_one hx_pos.le hx_lt1.le (by omega)
  have hyh_le : |yh| ≤ 2 * x ^ 11 := by
    have h1 : |yh| ≤ |y| + |y - yh| := by
      calc |yh| = |y - (y - yh)| := by ring_nf
        _ ≤ |y| + |y - yh| := abs_sub _ _
    linarith [hy_le.trans hxN_le_x11, hdy]
  have hp_ball : p ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r₀ := by
    rw [Metric.mem_closedBall, show dist p (0, 0) = ‖p‖ from dist_zero_right p,
      Prod.norm_def, max_le_iff]
    constructor
    · rw [Real.norm_eq_abs, abs_of_pos hx_pos]; linarith
    · rw [Real.norm_eq_abs]
      have : x ^ N ≤ x := (pow_le_pow_of_le_one hx_pos.le hx_lt1.le (by omega)).trans_eq (pow_one x)
      linarith
  have hq_ball : q ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r₀ := by
    rw [Metric.mem_closedBall, show dist q (0, 0) = ‖q‖ from dist_zero_right q,
      Prod.norm_def, max_le_iff]
    constructor
    · rw [Real.norm_eq_abs, abs_of_pos hxh_pos]; linarith
    · rw [Real.norm_eq_abs]
      have h11 : 2 * x ^ 11 ≤ 2 * x := by
        have := (pow_le_pow_of_le_one hx_pos.le hx_lt1.le (by omega : 1 ≤ 11)).trans_eq (pow_one x)
        linarith
      linarith
  have hpU : p ∈ U := hsub hp_ball
  have hqU : q ∈ U := hsub hq_ball
  obtain ⟨hX_eq, hY_eq⟩ := hEq p hpU
  obtain ⟨hXh_eq, hYh_eq⟩ := hEq q hqU
  obtain ⟨hA_p, hB_p, hC_p, hD_p, hE_p⟩ := hBnd p hp_ball
  obtain ⟨hA_q, hB_q, hC_q, hD_q, hE_q⟩ := hBnd q hq_ball
  obtain ⟨hA_L, hB_L, hC_L, hD_L, hE_L⟩ := hLip p hp_ball q hq_ball
  set X := (Φ p).1
  set Y := (Φ p).2
  set Xh := (Φ q).1
  set Yh := (Φ q).2
  have hKx : K * x ≤ 1 / 1000 := (mul_le_mul_of_nonneg_left hx_le hK_pos.le).trans hKδ
  have hMx : M * x ≤ 1 / 100000 := (mul_le_mul_of_nonneg_left hx_le (by linarith)).trans hMδ
  have hlam_x : lam * x ≤ 1 / 100 := by
    have : lam * x ≤ (K / 100) * x := mul_le_mul_of_nonneg_right hKlam hx_pos.le
    linarith
  have hNx : ((N : ℝ) + 100) * x ≤ 1 / 1000 := by
    have : ((N : ℝ) + 100) * x ≤ (K / 100) * x := mul_le_mul_of_nonneg_right hKN hx_pos.le
    linarith
  have h12Mx_lam : 12 * M * x ≤ lam := by
    have h1 : 10 * K * x ≤ lam := (mul_le_mul_of_nonneg_left hx_le (by positivity)).trans hKδ_lam
    have h2 : 12 * M * x ≤ 10 * K * x := by
      have : 12 * M ≤ 10 * K := by linarith
      exact mul_le_mul_of_nonneg_right this hx_pos.le
    linarith
  have hX_err : |X - (x + x ^ 2)| ≤ 2 * M * x ^ 3 := by
    have hdiff : X - (x + x ^ 2) = x ^ 3 * θA p + y * θB p := by linarith
    rw [hdiff]
    calc |x ^ 3 * θA p + y * θB p|
        ≤ |x ^ 3 * θA p| + |y * θB p| := abs_add_le _ _
      _ = x ^ 3 * |θA p| + |y| * |θB p| := by rw [abs_mul, abs_mul, abs_of_pos hx3_pos]
      _ ≤ x ^ 3 * M + x ^ 3 * M := add_le_add (mul_le_mul_of_nonneg_left hA_p hx3_pos.le)
          (mul_le_mul (hy_le.trans hxN_le_x3) hB_p (abs_nonneg _) hx3_pos.le)
      _ = 2 * M * x ^ 3 := by ring
  have h2Mx_le_half : 2 * M * x ≤ 1 / 2 := by linarith
  have hX_lo1 : x + x ^ 2 - 2 * M * x ^ 3 ≤ X := by linarith [(abs_sub_le_iff.mp hX_err).2]
  have hX_hi1 : X ≤ x + x ^ 2 + 2 * M * x ^ 3 := by linarith [(abs_sub_le_iff.mp hX_err).1]
  have h2Mx3_half : 2 * M * x ^ 3 ≤ x ^ 2 / 2 := by
    calc 2 * M * x ^ 3 = (2 * M * x) * x ^ 2 := by ring
      _ ≤ (1 / 2) * x ^ 2 := mul_le_mul_of_nonneg_right h2Mx_le_half (sq_nonneg x)
      _ = x ^ 2 / 2 := by ring
  have hX_ge_x : x ≤ X := by linarith [sq_nonneg x]
  have hX_le_quad : X ≤ x + 2 * x ^ 2 := by linarith [sq_nonneg x]
  have hX_pos : 0 < X := hx_pos.trans_le hX_ge_x
  have hY_le_xN : |Y| ≤ x ^ N := by
    rw [hY_eq]
    have h1 : |y * θC p| ≤ M * x ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul (hy_le.trans hxN_le_x2) hC_p (abs_nonneg _) (sq_nonneg x)).trans_eq
        (mul_comm _ _)
    have h2 : |x ^ 2 * θD p| ≤ M * x ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
      exact (mul_le_mul_of_nonneg_left hD_p (sq_nonneg x)).trans_eq (mul_comm _ _)
    have hMx2 : M * x ^ 2 ≤ 1 / 100 := by
      calc M * x ^ 2 = (M * x) * x := by ring
        _ ≤ (1 / 100000) * (1 / 100) := mul_le_mul hMx hx1 hx_pos.le (by norm_num)
        _ ≤ 1 / 100 := by norm_num
    have hcoeff_nonneg : 0 ≤ 1 - lam * x + y * θC p + x ^ 2 * θD p := by
      linarith [(abs_le.mp h1).1, (abs_le.mp h2).1]
    have hcoeff_le : 1 - lam * x + y * θC p + x ^ 2 * θD p ≤ 1 - lam * x + 2 * M * x ^ 2 := by
      linarith [(abs_le.mp h1).2, (abs_le.mp h2).2]
    have hxN100_le : x ^ (N + 100) * |θE p| ≤ M * x ^ 2 * x ^ N := by
      have hx100_2 : x ^ 100 ≤ x ^ 2 := pow_le_pow_of_le_one hx_pos.le hx_lt1.le (by omega)
      calc x ^ (N + 100) * |θE p| = x ^ 100 * |θE p| * x ^ N := by rw [pow_add]; ring
        _ ≤ x ^ 2 * M * x ^ N := mul_le_mul_of_nonneg_right
            (mul_le_mul hx100_2 hE_p (abs_nonneg _) (sq_nonneg x)) (pow_nonneg hx_pos.le N)
        _ = M * x ^ 2 * x ^ N := by ring
    have h3Mx_le_lam : 3 * M * x ≤ lam := by linarith
    calc |-y * (1 - lam * x + y * θC p + x ^ 2 * θD p) + x ^ (N + 100) * θE p|
        ≤ |-y * (1 - lam * x + y * θC p + x ^ 2 * θD p)| + |x ^ (N + 100) * θE p| := abs_add_le _ _
      _ = |y| * (1 - lam * x + y * θC p + x ^ 2 * θD p) + x ^ (N + 100) * |θE p| := by
          rw [abs_mul, abs_neg, abs_of_nonneg hcoeff_nonneg, abs_mul,
            abs_of_nonneg (pow_nonneg hx_pos.le _)]
      _ ≤ x ^ N * (1 - lam * x + 2 * M * x ^ 2) + M * x ^ 2 * x ^ N :=
          add_le_add (mul_le_mul hy_le hcoeff_le hcoeff_nonneg (pow_nonneg hx_pos.le N)) hxN100_le
      _ = x ^ N * (1 - (lam - 3 * M * x) * x) := by ring
      _ ≤ x ^ N * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hx_pos.le N)
          have : 0 ≤ (lam - 3 * M * x) * x := mul_nonneg (by linarith) hx_pos.le
          linarith
      _ = x ^ N := mul_one _
  have hY_le_XN : |Y| ≤ X ^ N := hY_le_xN.trans (pow_le_pow_left₀ hx_pos.le hX_ge_x N)
  refine ⟨hpU, hqU, hX_ge_x, hX_le_quad, hY_le_XN, ?_⟩
  have h11 := shadowing_x_diff_bound hN hM1 hx_pos hx1 hy_le hdx hxh_pos hxh_hi hX_eq hXh_eq
    hA_q hB_q hA_L hB_L
  have h14 := shadowing_y_diff_bound hM1 hlam hx_pos hx1 hy_le hdx hxh_lo hxh_hi hyh_le
    hlam_x h12Mx_lam hNx hMx hY_eq hYh_eq hC_q hD_q hE_q hC_L hD_L hE_L
  let CY : ℝ := lam + 5 * M + 1
  have hCY_pos : 0 < CY := by positivity
  have hCY_K : CY ≤ K := by dsimp only [CY, K]; linarith
  have hCYx : CY * x ≤ 1 / 1000 := (mul_le_mul_of_nonneg_right hCY_K hx_pos.le).trans hKx
  have hX3_inv : (X ^ 3)⁻¹ ≤ (x ^ 3)⁻¹ :=
    inv_anti₀ hx3_pos (pow_le_pow_left₀ hx_pos.le hX_ge_x 3)
  have h16 : (X ^ 3)⁻¹ * |Y - Yh| ≤
      CY * x ^ (N - 3) * |x - xh| + (1 + CY * x ^ N) * ((x ^ 3)⁻¹ * |y - yh|) := by
    have hpow_sub : (x ^ 3)⁻¹ * x ^ N = x ^ (N - 3) := by
      have hN3 : N = 3 + (N - 3) := by omega
      conv_lhs => rw [hN3, pow_add]
      rw [← mul_assoc, inv_mul_cancel₀ hx3_pos.ne', one_mul]
    calc (X ^ 3)⁻¹ * |Y - Yh|
        ≤ (x ^ 3)⁻¹ * |Y - Yh| := mul_le_mul_of_nonneg_right hX3_inv (abs_nonneg _)
      _ ≤ (x ^ 3)⁻¹ * ((1 + CY * x ^ N) * |y - yh| + CY * x ^ N * |x - xh|) :=
          mul_le_mul_of_nonneg_left h14 (inv_nonneg.mpr hx3_pos.le)
      _ = CY * ((x ^ 3)⁻¹ * x ^ N) * |x - xh| + (1 + CY * x ^ N) * ((x ^ 3)⁻¹ * |y - yh|) := by
          ring
      _ = CY * x ^ (N - 3) * |x - xh| + (1 + CY * x ^ N) * ((x ^ 3)⁻¹ * |y - yh|) := by
          rw [hpow_sub]
  have h17 : |X - Xh| + (X ^ 3)⁻¹ * |Y - Yh| ≤
      (1 + 3 * x) * (|x - xh| + (x ^ 3)⁻¹ * |y - yh|) := by
    have hcoeff_x : 1 + 2 * x + 16 * M * x ^ 2 + CY * x ^ (N - 3) ≤ 1 + 3 * x := by
      have hN3_le : x ^ (N - 3) ≤ x ^ 2 := pow_le_pow_of_le_one hx_pos.le hx_lt1.le (by omega)
      have h16Mx2 : 16 * M * x ^ 2 ≤ x / 2 := by
        calc 16 * M * x ^ 2 = (16 * (M * x)) * x := by ring
          _ ≤ (1 / 2) * x := mul_le_mul_of_nonneg_right (by linarith) hx_pos.le
          _ = x / 2 := by ring
      have hCYx2 : CY * x ^ (N - 3) ≤ x / 2 := by
        calc CY * x ^ (N - 3) ≤ CY * x ^ 2 := mul_le_mul_of_nonneg_left hN3_le hCY_pos.le
          _ = (CY * x) * x := by ring
          _ ≤ (1 / 2) * x := mul_le_mul_of_nonneg_right (by linarith) hx_pos.le
          _ = x / 2 := by ring
      linarith
    have hcoeff_y : 3 * M * x ^ 3 + (1 + CY * x ^ N) ≤ 1 + 3 * x := by
      have h3Mx3 : 3 * M * x ^ 3 ≤ x := by
        calc 3 * M * x ^ 3 = (3 * (M * x) * x) * x := by ring
          _ ≤ 1 * x := by
              refine mul_le_mul_of_nonneg_right ?_ hx_pos.le
              have : 3 * (M * x) ≤ 1 := by linarith
              exact (mul_le_of_le_one_right (by positivity) hx_lt1.le).trans this
          _ = x := one_mul x
      have hCYxN : CY * x ^ N ≤ x := by
        calc CY * x ^ N ≤ CY * x ^ 2 := mul_le_mul_of_nonneg_left hxN_le_x2 hCY_pos.le
          _ = (CY * x) * x := by ring
          _ ≤ 1 * x := mul_le_mul_of_nonneg_right (by linarith) hx_pos.le
          _ = x := one_mul x
      linarith
    have hy_rewrite : 3 * M * |y - yh| = (3 * M * x ^ 3) * ((x ^ 3)⁻¹ * |y - yh|) := by
      field_simp [hx3_pos.ne']
    calc |X - Xh| + (X ^ 3)⁻¹ * |Y - Yh|
        ≤ ((1 + 2 * x + 16 * M * x ^ 2) * |x - xh| + 3 * M * |y - yh|) +
          (CY * x ^ (N - 3) * |x - xh| + (1 + CY * x ^ N) * ((x ^ 3)⁻¹ * |y - yh|)) :=
          add_le_add h11 h16
      _ = (1 + 2 * x + 16 * M * x ^ 2 + CY * x ^ (N - 3)) * |x - xh| +
          (3 * M * x ^ 3 + (1 + CY * x ^ N)) * ((x ^ 3)⁻¹ * |y - yh|) := by
          rw [hy_rewrite]; ring
      _ ≤ (1 + 3 * x) * |x - xh| + (1 + 3 * x) * ((x ^ 3)⁻¹ * |y - yh|) :=
          add_le_add (mul_le_mul_of_nonneg_right hcoeff_x (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hcoeff_y (by positivity))
      _ = (1 + 3 * x) * (|x - xh| + (x ^ 3)⁻¹ * |y - yh|) := by ring
  have hX_lo2 : x * (1 + x / 2) ≤ X := by linarith
  have hpow8_ge : (1 + 3 * x) * x ^ 8 ≤ X ^ 8 := by
    have hbern : 1 + 3 * x ≤ (1 + x / 2) ^ 8 := by
      have h1 : 1 + 8 * (x / 2) ≤ (1 + x / 2) ^ 8 :=
        one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ x / 2) 8
      linarith
    calc (1 + 3 * x) * x ^ 8
        ≤ (1 + x / 2) ^ 8 * x ^ 8 := mul_le_mul_of_nonneg_right hbern hx8_pos.le
      _ = (x * (1 + x / 2)) ^ 8 := by rw [← mul_pow, mul_comm]
      _ ≤ X ^ 8 := pow_le_pow_left₀ (by positivity) hX_lo2 8
  rw [shadowDist_def, shadowDist_def, div_le_div_iff₀ (pow_pos hX_pos 8) hx8_pos]
  calc (|X - Xh| + (X ^ 3)⁻¹ * |Y - Yh|) * x ^ 8
      ≤ (1 + 3 * x) * (|x - xh| + (x ^ 3)⁻¹ * |y - yh|) * x ^ 8 :=
        mul_le_mul_of_nonneg_right h17 hx8_pos.le
    _ = (|x - xh| + (x ^ 3)⁻¹ * |y - yh|) * ((1 + 3 * x) * x ^ 8) := by ring
    _ ≤ (|x - xh| + (x ^ 3)⁻¹ * |y - yh|) * X ^ 8 :=
        mul_le_mul_of_nonneg_left hpow8_ge (by positivity)

/-- Iterated shadowing along orbits of length `ν`: if `p_k = Φ^[k] p` stays in `[0, δ₀]` for all
`k < ν`, with `0 < p.1`, `|p.2| ≤ p.1 ^ N`, and `shadowDist p q ≤ 1`, then
`shadowDist (Φ^[ν] p) (Φ^[ν] q) ≤ shadowDist p q`. -/
theorem shadowing_iterate {Φ : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {N : ℕ}
    {δ₀ : ℝ}
    (hstep : ∀ p q : ℝ × ℝ, 0 < p.1 → p.1 ≤ δ₀ → |p.2| ≤ p.1 ^ N →
      shadowDist p q ≤ 1 →
      p ∈ U ∧ q ∈ U ∧
      p.1 ≤ (Φ p).1 ∧ (Φ p).1 ≤ p.1 + 2 * p.1 ^ 2 ∧
      |(Φ p).2| ≤ (Φ p).1 ^ N ∧
      shadowDist (Φ p) (Φ q) ≤ shadowDist p q)
    {p q : ℝ × ℝ} (ν : ℕ)
    (hp_pos : 0 < p.1) (hp_y : |p.2| ≤ p.1 ^ N) (hsh : shadowDist p q ≤ 1)
    (horbit : ∀ k < ν, (Φ^[k] p).1 ≤ δ₀) :
    0 < (Φ^[ν] p).1 ∧ |(Φ^[ν] p).2| ≤ (Φ^[ν] p).1 ^ N ∧
      shadowDist (Φ^[ν] p) (Φ^[ν] q) ≤ shadowDist p q := by
  induction ν with
  | zero =>
    exact ⟨hp_pos, hp_y, le_rfl⟩
  | succ k ih =>
    obtain ⟨hk_pos, hk_y, hk_sh⟩ := ih (fun j hj ↦ horbit j (by omega))
    have hk_le : (Φ^[k] p).1 ≤ δ₀ := horbit k (by omega)
    obtain ⟨_, _, hge, _, hy_next, hsh_next⟩ :=
      hstep (Φ^[k] p) (Φ^[k] q) hk_pos hk_le hk_y (hk_sh.trans hsh)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨hk_pos.trans_le hge, hy_next, hsh_next.trans hk_sh⟩

end Papers.arxiv_2108_04887

end
