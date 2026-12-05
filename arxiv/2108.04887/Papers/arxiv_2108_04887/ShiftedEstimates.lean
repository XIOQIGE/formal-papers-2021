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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2108_04887.ApproxLimit

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Shifted-Coordinate Taylor Estimates for Uniqueness

Establishes derivative vanishing and normal-form Taylor remainder estimates in the straightened
coordinates `(x, y#) = (x, y - F_N(x))` for Section 2.6 of Charles Fefferman, *Invariant Curves
for Degenerate Hyperbolic Maps of the Plane* (`arXiv:2108.04887`).

## Main declarations

- `Papers.arxiv_2108_04887.derivWithin_quadratic_bound`: quadratic derivative bound
  `|derivWithin F_N (Icc 0 δ_N) x| ≤ C_F * x ^ 2` from `|F_N x| ≤ C_N * x ^ 3`.
- `Papers.arxiv_2108_04887.shifted_map_estimates`: Taylor expansion of `Φ` in shifted
  coordinates `(x, y#) = (x, y - F_N(x))`.

## Source correspondence

Corresponds to `main1.tex`:
- Section 2.6, coordinate change `y# = y - F_N(x)`, `Y# = Y - F_N(X)`: `shifted_map_estimates`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2108_04887

/-! ### Derivative Vanishing and Shifted-Coordinate Taylor Estimates -/

/-- If `F_N` is `C^N` (`N ≥ 100`) on `[0, δ_N]` (`δ_N > 0`) and satisfies `|F_N x| ≤ C_N * x ^ 3`,
then `F_N 0 = 0` and its first derivative within `[0, δ_N]` satisfies
`|derivWithin F_N (Icc 0 δ_N) x| ≤ C_F * x ^ 2` for a uniform constant `C_F ≥ 1`. -/
theorem derivWithin_quadratic_bound {N : ℕ} {δ_N C_N : ℝ} {F_N : ℝ → ℝ}
    (hN : 100 ≤ N) (hδN : 0 < δ_N)
    (hFN_cd : ContDiffOn ℝ (N : ℕ∞) F_N (Icc 0 δ_N))
    (hFN_tang : ∀ x ∈ Icc 0 δ_N, |F_N x| ≤ C_N * x ^ 3) :
    F_N 0 = 0 ∧ ∃ C_F : ℝ, 1 ≤ C_F ∧
      ∀ x ∈ Icc 0 δ_N, |derivWithin F_N (Icc 0 δ_N) x| ≤ C_F * x ^ 2 := by
  have huniq : UniqueDiffOn ℝ (Icc 0 δ_N) := uniqueDiffOn_Icc hδN
  have hF0 : F_N 0 = 0 := by
    have h0 := hFN_tang 0 ⟨le_rfl, hδN.le⟩
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h0
    exact abs_nonpos_iff.mp h0
  let d1 : ℝ → ℝ := derivWithin F_N (Icc 0 δ_N)
  let d2 : ℝ → ℝ := derivWithin d1 (Icc 0 δ_N)
  let d3 : ℝ → ℝ := derivWithin d2 (Icc 0 δ_N)
  have hd1_cd : ContDiffOn ℝ 2 d1 (Icc 0 δ_N) := by
    have h1 : ContDiffOn ℝ (((2 : ℕ) + 1 : ℕ) : ℕ∞) F_N (Icc 0 δ_N) :=
      hFN_cd.of_le (by exact_mod_cast (by omega : 3 ≤ N))
    exact h1.derivWithin huniq le_rfl
  have hd2_cd : ContDiffOn ℝ 1 d2 (Icc 0 δ_N) := by
    have h1 : ContDiffOn ℝ (((1 : ℕ) + 1 : ℕ) : ℕ∞) d1 (Icc 0 δ_N) := hd1_cd
    exact h1.derivWithin huniq le_rfl
  have hd3_cd : ContDiffOn ℝ 0 d3 (Icc 0 δ_N) := by
    have h1 : ContDiffOn ℝ (((0 : ℕ) + 1 : ℕ) : ℕ∞) d2 (Icc 0 δ_N) := hd2_cd
    exact h1.derivWithin huniq le_rfl
  have hd1_0 : d1 0 = 0 := by
    by_contra hne
    let a : ℝ := |d1 0|
    have ha : 0 < a := abs_pos.mpr hne
    have hcont : ContinuousWithinAt d1 (Icc 0 δ_N) 0 :=
      hd1_cd.continuousOn 0 ⟨le_rfl, hδN.le⟩
    rw [Metric.continuousWithinAt_iff] at hcont
    obtain ⟨η, hη, hball⟩ := hcont (a / 2) (by positivity)
    let t : ℝ := min (min (min (δ_N / 2) (η / 2)) (1 : ℝ)) (a / (4 * (|C_N| + 1)))
    have ht_pos : 0 < t := by positivity
    have ht_lt_δ : t < δ_N := by
      have : t ≤ δ_N / 2 :=
        ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
      linarith
    have ht_lt_η : t < η := by
      have : t ≤ η / 2 :=
        ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
      linarith
    have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hdiff : ∀ u ∈ Ioo 0 t, HasDerivAt F_N (d1 u) u := fun u hu ↦ by
      have hu_in : u ∈ Ioo 0 δ_N := ⟨hu.1, hu.2.trans ht_lt_δ⟩
      exact ((hFN_cd.differentiableOn (by exact_mod_cast (by omega : N ≠ 0))) u
        (Ioo_subset_Icc_self hu_in)).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hu_in.1 hu_in.2)
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope F_N d1 ht_pos
      (hFN_cd.continuousOn.mono (Icc_subset_Icc_right ht_lt_δ.le)) hdiff
    have hc_cc : c ∈ Icc 0 δ_N := ⟨hc.1.le, hc.2.le.trans ht_lt_δ.le⟩
    have hc_dist : dist c 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hc.1.le]
      exact hc.2.trans ht_lt_η
    have hd1_c : a / 2 ≤ |d1 c| := by
      have h1 := hball hc_cc hc_dist
      rw [Real.dist_eq] at h1
      have h2 := abs_sub_abs_le_abs_sub (d1 0) (d1 c)
      rw [abs_sub_comm] at h2
      dsimp only [a] at h1 h2 ⊢
      linarith
    have hFt_eq : F_N t = t * d1 c := by
      rw [hF0, sub_zero] at hmv
      have h1 := congrArg (fun z : ℝ ↦ z * t) hmv
      simp only [sub_zero, div_mul_cancel₀ _ ht_pos.ne'] at h1
      linarith
    have hFt_lo : (a / 2) * t ≤ |F_N t| := by
      rw [hFt_eq, abs_mul, abs_of_pos ht_pos]
      nlinarith
    have hFt_hi : |F_N t| ≤ (|C_N| + 1) * t ^ 3 := by
      have h1 := hFN_tang t ⟨ht_pos.le, ht_lt_δ.le⟩
      have h2 : C_N ≤ |C_N| + 1 := by linarith [le_abs_self C_N]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    have ht_le : t ≤ a / (4 * (|C_N| + 1)) := min_le_right _ _
    have h1 : (|C_N| + 1) * t ≤ a / 4 := by
      calc (|C_N| + 1) * t ≤ (|C_N| + 1) * (a / (4 * (|C_N| + 1))) :=
            mul_le_mul_of_nonneg_left ht_le (by positivity)
        _ = a / 4 := by field_simp [show |C_N| + 1 ≠ 0 by positivity]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have h2 : (|C_N| + 1) * t ^ 3 ≤ (a / 4) * t := by
      calc (|C_N| + 1) * t ^ 3 = ((|C_N| + 1) * t) * t ^ 2 := by ring
        _ ≤ (a / 4) * t ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg t)
        _ ≤ (a / 4) * t := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    nlinarith
  have hd2_0 : d2 0 = 0 := by
    by_contra hne
    let a : ℝ := |d2 0|
    have ha : 0 < a := abs_pos.mpr hne
    have hcont : ContinuousWithinAt d2 (Icc 0 δ_N) 0 :=
      hd2_cd.continuousOn 0 ⟨le_rfl, hδN.le⟩
    rw [Metric.continuousWithinAt_iff] at hcont
    obtain ⟨η, hη, hball⟩ := hcont (a / 2) (by positivity)
    let t : ℝ := min (min (min (δ_N / 2) (η / 2)) (1 / 2)) (a / (32 * (|C_N| + 1)))
    have ht_pos : 0 < t := by positivity
    have ht_lt_δ : t < δ_N := by
      have : t ≤ δ_N / 2 :=
        ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
      linarith
    have ht_lt_η : t < η := by
      have : t ≤ η / 2 :=
        ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
      linarith
    have ht_le_half : t ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hd2_ge : ∀ u ∈ Icc 0 t, a / 2 ≤ |d2 u| := fun u hu ↦ by
      have hu_cc : u ∈ Icc 0 δ_N := ⟨hu.1, hu.2.trans ht_lt_δ.le⟩
      have hu_dist : dist u 0 < η := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
        exact hu.2.trans_lt ht_lt_η
      have h1 := hball hu_cc hu_dist
      rw [Real.dist_eq] at h1
      have h2 := abs_sub_abs_le_abs_sub (d2 0) (d2 u)
      rw [abs_sub_comm] at h2
      dsimp only [a] at h1 h2 ⊢
      linarith
    have hd1_ge : ∀ u ∈ Icc (t / 2) t, (a / 4) * t ≤ |d1 u| := fun u hu ↦ by
      have hu_pos : 0 < u := by linarith [hu.1, ht_pos]
      have hu_lt_δ : u < δ_N := hu.2.trans_lt ht_lt_δ
      have hdiff : ∀ s ∈ Ioo 0 u, HasDerivAt d1 (d2 s) s := fun s hs ↦ by
        have hs_in : s ∈ Ioo 0 δ_N := ⟨hs.1, hs.2.trans hu_lt_δ⟩
        exact ((hd1_cd.differentiableOn (by simp)) s
          (Ioo_subset_Icc_self hs_in)).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds hs_in.1 hs_in.2)
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope d1 d2 hu_pos
        (hd1_cd.continuousOn.mono (Icc_subset_Icc_right hu_lt_δ.le)) hdiff
      have hc_cc : c ∈ Icc 0 t := ⟨hc.1.le, hc.2.le.trans hu.2⟩
      have hd1_eq : |d1 u| = u * |d2 c| := by
        rw [hd1_0, sub_zero] at hmv
        have h1 := congrArg (fun z : ℝ ↦ z * u) hmv
        simp only [sub_zero, div_mul_cancel₀ _ hu_pos.ne'] at h1
        have h2 : d1 u = u * d2 c := by linarith
        rw [h2, abs_mul, abs_of_pos hu_pos]
      rw [hd1_eq]
      nlinarith [hd2_ge c hc_cc, hu.1]
    have hdiffF : ∀ u ∈ Ioo 0 t, HasDerivAt F_N (d1 u) u := fun u hu ↦ by
      have hu_in : u ∈ Ioo 0 δ_N := ⟨hu.1, hu.2.trans ht_lt_δ⟩
      exact ((hFN_cd.differentiableOn (by exact_mod_cast (by omega : N ≠ 0))) u
        (Ioo_subset_Icc_self hu_in)).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hu_in.1 hu_in.2)
    have hhalf_pos : 0 < t / 2 := by positivity
    have hhalf_lt : t / 2 < t := by linarith
    obtain ⟨ξ, hξ, hmvF⟩ := exists_hasDerivAt_eq_slope F_N d1 hhalf_lt
      (hFN_cd.continuousOn.mono (Icc_subset_Icc hhalf_pos.le ht_lt_δ.le))
      (fun u hu ↦ hdiffF u ⟨hhalf_pos.trans hu.1, hu.2⟩)
    have hξ_cc : ξ ∈ Icc (t / 2) t := ⟨hξ.1.le, hξ.2.le⟩
    have hdiff_eq : |F_N t - F_N (t / 2)| = (t / 2) * |d1 ξ| := by
      have hsub : t - t / 2 = t / 2 := by ring
      rw [hsub] at hmvF
      have h1 := congrArg (fun z : ℝ ↦ z * (t / 2)) hmvF
      simp only [div_mul_cancel₀ _ hhalf_pos.ne'] at h1
      have h2 : F_N t - F_N (t / 2) = (t / 2) * d1 ξ := by linarith
      rw [h2, abs_mul, abs_of_pos hhalf_pos]
    have hF_sum : (a / 8) * t ^ 2 ≤ |F_N t| + |F_N (t / 2)| := by
      have htri : |F_N t - F_N (t / 2)| ≤ |F_N t| + |F_N (t / 2)| := abs_sub _ _
      rw [hdiff_eq] at htri
      nlinarith [hd1_ge ξ hξ_cc]
    have hC1 : C_N ≤ |C_N| + 1 := by linarith [le_abs_self C_N]
    have hFt_hi : |F_N t| ≤ (|C_N| + 1) * t ^ 3 :=
      (hFN_tang t ⟨ht_pos.le, ht_lt_δ.le⟩).trans (mul_le_mul_of_nonneg_right hC1 (by positivity))
    have hFh_hi : |F_N (t / 2)| ≤ (|C_N| + 1) * t ^ 3 := by
      have h1 := hFN_tang (t / 2) ⟨hhalf_pos.le, by linarith⟩
      have h2 : (t / 2) ^ 3 ≤ t ^ 3 := by nlinarith [sq_nonneg t]
      exact h1.trans ((mul_le_mul_of_nonneg_right hC1 (by positivity)).trans
        (mul_le_mul_of_nonneg_left h2 (by positivity)))
    have ht_le : t ≤ a / (32 * (|C_N| + 1)) := min_le_right _ _
    have h1 : 2 * (|C_N| + 1) * t ≤ a / 16 := by
      calc 2 * (|C_N| + 1) * t ≤ 2 * (|C_N| + 1) * (a / (32 * (|C_N| + 1))) :=
            mul_le_mul_of_nonneg_left ht_le (by positivity)
        _ = a / 16 := by field_simp [show |C_N| + 1 ≠ 0 by positivity]; norm_num
    have h2 : 2 * (|C_N| + 1) * t ^ 3 ≤ (a / 16) * t ^ 2 := by
      calc 2 * (|C_N| + 1) * t ^ 3 = (2 * (|C_N| + 1) * t) * t ^ 2 := by ring
        _ ≤ (a / 16) * t ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg t)
    have hat2 : 0 < a * t ^ 2 := mul_pos ha (sq_pos_of_pos ht_pos)
    linarith
  have hcomp : IsCompact (Icc 0 δ_N) := isCompact_Icc
  have hne : (Icc 0 δ_N).Nonempty := ⟨0, ⟨le_rfl, hδN.le⟩⟩
  obtain ⟨x₀, _, hmax3⟩ := hcomp.exists_isMaxOn hne hd3_cd.continuousOn.abs
  let B₃ : ℝ := max 1 (|d3 x₀|)
  have hB3_1 : 1 ≤ B₃ := le_max_left _ _
  have hd3_bnd : ∀ u ∈ Icc 0 δ_N, |d3 u| ≤ B₃ := fun u hu ↦
    (hmax3 hu).trans (le_max_right _ _)
  have hd2_bnd : ∀ u ∈ Icc 0 δ_N, |d2 u| ≤ B₃ * u := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · simp [hd2_0]
    · have hdiff : ∀ s ∈ Ioo 0 u, HasDerivAt d2 (d3 s) s := fun s hs ↦ by
        have hs_in : s ∈ Ioo 0 δ_N := ⟨hs.1, hs.2.trans_le hu.2⟩
        exact ((hd2_cd.differentiableOn (by simp)) s
          (Ioo_subset_Icc_self hs_in)).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds hs_in.1 hs_in.2)
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope d2 d3 hu_pos
        (hd2_cd.continuousOn.mono (Icc_subset_Icc_right hu.2)) hdiff
      rw [hd2_0, sub_zero] at hmv
      have h1 := congrArg (fun z : ℝ ↦ z * u) hmv
      simp only [sub_zero, div_mul_cancel₀ _ hu_pos.ne'] at h1
      have h2 : d2 u = u * d3 c := by linarith
      rw [h2, abs_mul, abs_of_pos hu_pos]
      have hc_cc : c ∈ Icc 0 δ_N := ⟨hc.1.le, hc.2.le.trans hu.2⟩
      nlinarith [hd3_bnd c hc_cc]
  refine ⟨hF0, B₃, hB3_1, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simp [d1, hd1_0]
  · have hdiff : ∀ s ∈ Ioo 0 x, HasDerivAt d1 (d2 s) s := fun s hs ↦ by
      have hs_in : s ∈ Ioo 0 δ_N := ⟨hs.1, hs.2.trans_le hx.2⟩
      exact ((hd1_cd.differentiableOn (by simp)) s
        (Ioo_subset_Icc_self hs_in)).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hs_in.1 hs_in.2)
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope d1 d2 hx_pos
      (hd1_cd.continuousOn.mono (Icc_subset_Icc_right hx.2)) hdiff
    rw [hd1_0, sub_zero] at hmv
    have h1 := congrArg (fun z : ℝ ↦ z * x) hmv
    simp only [sub_zero, div_mul_cancel₀ _ hx_pos.ne'] at h1
    have h2 : d1 x = x * d2 c := by linarith
    change |d1 x| ≤ B₃ * x ^ 2
    rw [h2, abs_mul, abs_of_pos hx_pos]
    have hc_cc : c ∈ Icc 0 δ_N := ⟨hc.1.le, hc.2.le.trans hx.2⟩
    have hc_bnd := hd2_bnd c hc_cc
    calc x * |d2 c| ≤ x * (B₃ * c) := mul_le_mul_of_nonneg_left hc_bnd hx_pos.le
      _ ≤ x * (B₃ * x) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hc.2.le (by positivity)) hx_pos.le
      _ = B₃ * x ^ 2 := by ring

/-- Taylor remainder bounds near `(0, 0)` for a degenerate hyperbolic map `Φ` of the form (2):
on a small closed ball `Metric.closedBall (0, 0) r₀ ⊆ U`:
1. `|(Φ (x, y)).1 - (x + x ^ 2 + μ * x * y)| ≤ C₀ * (|x| ^ 3 + |y| ^ 3)`,
2. `|(Φ (x, y)).2 - (-y * (1 - lam * x))| ≤ C₀ * (|x| ^ 3 + |y| ^ 3)`,
3. `|fderiv ℝ (fun p ↦ (Φ p).1) p (0, 1)| ≤ C₀`,
4. `|fderiv ℝ (fun p ↦ (Φ p).2) p (0, 1) - (-1 + lam * p.1)| ≤ C₀ * (p.1 ^ 2 + p.2 ^ 2)`,
5. `|fderiv ℝ (fun p ↦ (Φ p).1) p (1, 0) - 1| ≤ C₀ * (|p.1| + |p.2|)`. -/
private lemma degenerateHyperbolic_taylor_bounds {Φ : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)}
    {μ lam : ℝ} (hΦ : IsDegenerateHyperbolic Φ U μ lam) :
    ∃ r₀ C₀ : ℝ, 0 < r₀ ∧ 1 ≤ C₀ ∧ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r₀ ⊆ U ∧
      ∀ p ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r₀,
        |(Φ p).1 - (p.1 + p.1 ^ 2 + μ * p.1 * p.2)| ≤ C₀ * (|p.1| ^ 3 + |p.2| ^ 3) ∧
        |(Φ p).2 - (-p.2 * (1 - lam * p.1))| ≤ C₀ * (|p.1| ^ 3 + |p.2| ^ 3) ∧
        |fderiv ℝ (fun q ↦ (Φ q).1) p (0, 1)| ≤ C₀ ∧
        |fderiv ℝ (fun q ↦ (Φ q).2) p (0, 1) - (-1 + lam * p.1)| ≤ C₀ * (p.1 ^ 2 + p.2 ^ 2) ∧
        |fderiv ℝ (fun q ↦ (Φ q).1) p (1, 0) - 1| ≤ C₀ * (|p.1| + |p.2|) := by
  obtain ⟨hU, h0, hsmooth, _, hO1, hO2⟩ := (isDegenerateHyperbolic_def Φ U μ lam).mp hΦ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU (0, 0) h0
  let r₀ : ℝ := min (r / 2) 1
  have hr₀ : 0 < r₀ := by positivity
  have hr₀_lt : r₀ < r := by
    have : r₀ ≤ r / 2 := min_le_left _ _
    linarith
  have hr₀_le1 : r₀ ≤ 1 := min_le_right _ _
  have hsub : Metric.closedBall ((0 : ℝ), (0 : ℝ)) r₀ ⊆ U :=
    (Metric.closedBall_subset_ball hr₀_lt).trans hball
  let R1 : ℝ × ℝ → ℝ := fun p ↦ (Φ p).1 - (p.1 + p.1 ^ 2 + μ * p.1 * p.2)
  let R2 : ℝ × ℝ → ℝ := fun p ↦ (Φ p).2 - (-p.2 + lam * p.1 * p.2)
  have hx : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ p.1) (Metric.ball (0, 0) r) := contDiff_fst.contDiffOn
  have hy : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ p.2) (Metric.ball (0, 0) r) := contDiff_snd.contDiffOn
  have hΦ_ball : ContDiffOn ℝ ∞ Φ (Metric.ball (0, 0) r) := hsmooth.mono hball
  have hΦ1_ball : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (Φ p).1) (Metric.ball (0, 0) r) :=
    contDiff_fst.comp_contDiffOn hΦ_ball
  have hΦ2_ball : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (Φ p).2) (Metric.ball (0, 0) r) :=
    contDiff_snd.comp_contDiffOn hΦ_ball
  have hR1 : ContDiffOn ℝ ∞ R1 (Metric.ball (0, 0) r) :=
    hΦ1_ball.sub ((hx.add (hx.pow 2)).add ((contDiffOn_const.mul hx).mul hy))
  have hR2 : ContDiffOn ℝ ∞ R2 (Metric.ball (0, 0) r) :=
    hΦ2_ball.sub (hy.neg.add ((contDiffOn_const.mul hx).mul hy))
  obtain ⟨aA, aB, aC, aD, haA, haB, haC, haD, hEq1⟩ := exists_hadamard_order_three hr hR1 hO1
  obtain ⟨bA, bB, bC, bD, hbA, hbB, hbC, hbD, hEq2⟩ := exists_hadamard_order_three hr hR2 hO2
  have hcb_ball : Metric.closedBall ((0 : ℝ), (0 : ℝ)) r₀ ⊆ Metric.ball (0, 0) r :=
    Metric.closedBall_subset_ball hr₀_lt
  obtain ⟨BaA, _, haA_b⟩ := exists_bound_and_lipschitz_on_closedBall Metric.isOpen_ball hr₀
    hcb_ball haA
  obtain ⟨BaB, _, haB_b⟩ := exists_bound_and_lipschitz_on_closedBall Metric.isOpen_ball hr₀
    hcb_ball haB
  obtain ⟨BaC, _, haC_b⟩ := exists_bound_and_lipschitz_on_closedBall Metric.isOpen_ball hr₀
    hcb_ball haC
  obtain ⟨BaD, _, haD_b⟩ := exists_bound_and_lipschitz_on_closedBall Metric.isOpen_ball hr₀
    hcb_ball haD
  obtain ⟨BbA, _, hbA_b⟩ := exists_bound_and_lipschitz_on_closedBall Metric.isOpen_ball hr₀
    hcb_ball hbA
  obtain ⟨BbB, _, hbB_b⟩ := exists_bound_and_lipschitz_on_closedBall Metric.isOpen_ball hr₀
    hcb_ball hbB
  obtain ⟨BbC, _, hbC_b⟩ := exists_bound_and_lipschitz_on_closedBall Metric.isOpen_ball hr₀
    hcb_ball hbC
  obtain ⟨BbD, _, hbD_b⟩ := exists_bound_and_lipschitz_on_closedBall Metric.isOpen_ball hr₀
    hcb_ball hbD
  let dy : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := fun g p ↦ fderiv ℝ g p (0, 1)
  have hdy_cd : ∀ g : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ g (Metric.ball (0, 0) r) →
      ContDiffOn ℝ ∞ (dy g) (Metric.ball (0, 0) r) := fun g hg ↦
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn
      (hg.fderiv_of_isOpen Metric.isOpen_ball (by simp))
  let d1y : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ (fun q ↦ (Φ q).1) p (0, 1)
  have hd1y : ContDiffOn ℝ ∞ d1y U :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn
      ((contDiff_fst.comp_contDiffOn hsmooth).fderiv_of_isOpen hU (by simp))
  obtain ⟨Bd1, _, hd1_b⟩ := exists_bound_and_lipschitz_on_closedBall hU hr₀ hsub hd1y
  let d1x : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ (fun q ↦ (Φ q).1) p (1, 0)
  have hd1x : ContDiffOn ℝ ∞ d1x U :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
      ((contDiff_fst.comp_contDiffOn hsmooth).fderiv_of_isOpen hU (by simp))
  obtain ⟨Bd1x, _, hd1x_b⟩ := exists_bound_and_lipschitz_on_closedBall hU hr₀ hsub hd1x
  have hd1x_0 : d1x (0, 0) = 1 := by
    have hR1_fd : HasFDerivAt R1 (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
      rw [hasFDerivAt_iff_isLittleO]
      have ho : R1 =o[𝓝 ((0 : ℝ), (0 : ℝ))] (fun p : ℝ × ℝ ↦ ‖p‖) := by
        refine hO1.trans_isLittleO ?_
        rw [Asymptotics.isLittleO_iff]
        intro c hc
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ)
          (lt_min one_pos (Real.sqrt_pos.mpr hc))] with p hp
        rw [Metric.mem_ball, dist_zero_right] at hp
        have hp_lt : ‖p‖ < Real.sqrt c := hp.trans_le (min_le_right _ _)
        have hsq : ‖p‖ ^ 2 ≤ c := by
          calc ‖p‖ ^ 2 ≤ (Real.sqrt c) ^ 2 := by gcongr
            _ = c := Real.sq_sqrt hc.le
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3),
          Real.norm_of_nonneg (norm_nonneg _)]
        calc ‖p‖ ^ 3 = ‖p‖ ^ 2 * ‖p‖ := by ring
          _ ≤ c * ‖p‖ := mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
      have h0R : R1 (0, 0) = 0 := by
        obtain ⟨C, hC⟩ := hO1.bound
        simpa [R1] using hC.self_of_nhds
      have hfun : (fun x' : ℝ × ℝ ↦
          R1 x' - R1 (0, 0) - (0 : (ℝ × ℝ) →L[ℝ] ℝ) (x' - (0, 0))) = R1 := by
        ext p; simp [h0R]
      have hfun2 : (fun x' : ℝ × ℝ ↦ x' - ((0 : ℝ), (0 : ℝ))) = fun p ↦ p := by ext p <;> simp
      rw [hfun, hfun2]
      exact Asymptotics.isLittleO_norm_right.mp ho
    have hΦ1_eq : (fun q : ℝ × ℝ ↦ (Φ q).1) =
        (fun q ↦ q.1 + q.1 ^ 2 + μ * q.1 * q.2) + R1 := by
      ext q; dsimp only [R1, Pi.add_apply]; ring
    have hlin1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 + q.1 ^ 2 + μ * q.1 * q.2)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
      have hfst0 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
        hasFDerivAt_fst
      have hsnd0 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
        hasFDerivAt_snd
      have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2)
          ((2 * (0 : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
        simpa [Nat.cast_ofNat] using hfst0.pow 2
      have h3 : HasFDerivAt (fun q : ℝ × ℝ ↦ (μ * q.1) * q.2)
          ((μ * (0 : ℝ)) • ContinuousLinearMap.snd ℝ ℝ ℝ +
            (0 : ℝ) • (μ • ContinuousLinearMap.fst ℝ ℝ ℝ)) (0, 0) := by
        convert (hfst0.const_mul μ).mul hsnd0 using 1
      convert (hfst0.add h2).add h3 using 1
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp
    have hsum := hlin1.add hR1_fd
    rw [← hΦ1_eq] at hsum
    simp [d1x, hsum.fderiv]
  obtain ⟨D1, _, hD1_b⟩ := exists_bound_and_lipschitz_on_closedBall Metric.isOpen_ball hr₀
    hcb_ball (hdy_cd bA hbA)
  obtain ⟨D2, _, hD2_b⟩ := exists_bound_and_lipschitz_on_closedBall Metric.isOpen_ball hr₀
    hcb_ball (hdy_cd bB hbB)
  obtain ⟨D3, _, hD3_b⟩ := exists_bound_and_lipschitz_on_closedBall Metric.isOpen_ball hr₀
    hcb_ball (hdy_cd bC hbC)
  obtain ⟨D4, _, hD4_b⟩ := exists_bound_and_lipschitz_on_closedBall Metric.isOpen_ball hr₀
    hcb_ball (hdy_cd bD hbD)
  let B : ℝ := max 1 (BaA + BaB + BaC + BaD + BbA + BbB + BbC + BbD +
    Bd1 + Bd1x + D1 + D2 + D3 + D4)
  let C₀ : ℝ := 20 * B
  have hB1 : 1 ≤ B := le_max_left _ _
  have hC₀1 : 1 ≤ C₀ := by dsimp only [C₀]; linarith
  have hBaA_le : BaA ≤ B := (le_max_right _ _).trans' (by linarith)
  have hBaB_le : BaB ≤ B := (le_max_right _ _).trans' (by linarith)
  have hBaC_le : BaC ≤ B := (le_max_right _ _).trans' (by linarith)
  have hBaD_le : BaD ≤ B := (le_max_right _ _).trans' (by linarith)
  have hBbA_le : BbA ≤ B := (le_max_right _ _).trans' (by linarith)
  have hBbB_le : BbB ≤ B := (le_max_right _ _).trans' (by linarith)
  have hBbC_le : BbC ≤ B := (le_max_right _ _).trans' (by linarith)
  have hBbD_le : BbD ≤ B := (le_max_right _ _).trans' (by linarith)
  have hBd1_le : Bd1 ≤ B := (le_max_right _ _).trans' (by linarith)
  have hBd1x_le : Bd1x ≤ B := (le_max_right _ _).trans' (by linarith)
  have hD1_le : D1 ≤ B := (le_max_right _ _).trans' (by linarith)
  have hD2_le : D2 ≤ B := (le_max_right _ _).trans' (by linarith)
  have hD3_le : D3 ≤ B := (le_max_right _ _).trans' (by linarith)
  have hD4_le : D4 ≤ B := (le_max_right _ _).trans' (by linarith)
  refine ⟨r₀, C₀, hr₀, hC₀1, hsub, fun p hp ↦ ?_⟩
  have hp_ball : p ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r := hcb_ball hp
  have hp_norm : ‖p‖ ≤ r₀ := by
    rw [Metric.mem_closedBall, dist_eq_norm, Prod.mk_sub_mk, sub_zero, sub_zero] at hp
    exact hp
  have hx_le : |p.1| ≤ r₀ := (Real.norm_eq_abs p.1 ▸ norm_fst_le p).trans hp_norm
  have hy_le : |p.2| ≤ r₀ := (Real.norm_eq_abs p.2 ▸ norm_snd_le p).trans hp_norm
  have hx_le1 : |p.1| ≤ 1 := hx_le.trans hr₀_le1
  have hy_le1 : |p.2| ≤ 1 := hy_le.trans hr₀_le1
  have hxy3 : |p.1| ^ 2 * |p.2| ≤ |p.1| ^ 3 + |p.2| ^ 3 ∧
      |p.1| * |p.2| ^ 2 ≤ |p.1| ^ 3 + |p.2| ^ 3 := by
    rcases le_total |p.1| |p.2| with hle | hle
    · have h1 : |p.1| ^ 2 * |p.2| ≤ |p.2| ^ 3 := by
        calc |p.1| ^ 2 * |p.2| ≤ |p.2| ^ 2 * |p.2| :=
              mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by rwa [abs_abs, abs_abs])) (abs_nonneg _)
          _ = |p.2| ^ 3 := by ring
      have h2 : |p.1| * |p.2| ^ 2 ≤ |p.2| ^ 3 := by
        calc |p.1| * |p.2| ^ 2 ≤ |p.2| * |p.2| ^ 2 :=
              mul_le_mul_of_nonneg_right hle (sq_nonneg _)
          _ = |p.2| ^ 3 := by ring
      exact ⟨by linarith [pow_nonneg (abs_nonneg p.1) 3],
        by linarith [pow_nonneg (abs_nonneg p.1) 3]⟩
    · have h1 : |p.1| ^ 2 * |p.2| ≤ |p.1| ^ 3 := by
        calc |p.1| ^ 2 * |p.2| ≤ |p.1| ^ 2 * |p.1| :=
              mul_le_mul_of_nonneg_left hle (sq_nonneg _)
          _ = |p.1| ^ 3 := by ring
      have h2 : |p.1| * |p.2| ^ 2 ≤ |p.1| ^ 3 := by
        calc |p.1| * |p.2| ^ 2 ≤ |p.1| * |p.1| ^ 2 :=
              mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by rwa [abs_abs, abs_abs])) (abs_nonneg _)
          _ = |p.1| ^ 3 := by ring
      exact ⟨by linarith [pow_nonneg (abs_nonneg p.2) 3],
        by linarith [pow_nonneg (abs_nonneg p.2) 3]⟩
  have hxy3_B1 : |p.1| ^ 2 * |p.2| * B ≤ (|p.1| ^ 3 + |p.2| ^ 3) * B :=
    mul_le_mul_of_nonneg_right hxy3.1 (by positivity)
  have hxy3_B2 : |p.1| * |p.2| ^ 2 * B ≤ (|p.1| ^ 3 + |p.2| ^ 3) * B :=
    mul_le_mul_of_nonneg_right hxy3.2 (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change |R1 p| ≤ C₀ * (|p.1| ^ 3 + |p.2| ^ 3)
    rw [hEq1 p hp_ball]
    calc |p.1 ^ 3 * aA p + p.1 ^ 2 * p.2 * aB p + p.1 * p.2 ^ 2 * aC p + p.2 ^ 3 * aD p|
        ≤ |p.1 ^ 3 * aA p| + |p.1 ^ 2 * p.2 * aB p| + |p.1 * p.2 ^ 2 * aC p| +
            |p.2 ^ 3 * aD p| := by
          linarith [abs_add_le (p.1 ^ 3 * aA p + p.1 ^ 2 * p.2 * aB p + p.1 * p.2 ^ 2 * aC p)
            (p.2 ^ 3 * aD p),
            abs_add_le (p.1 ^ 3 * aA p + p.1 ^ 2 * p.2 * aB p) (p.1 * p.2 ^ 2 * aC p),
            abs_add_le (p.1 ^ 3 * aA p) (p.1 ^ 2 * p.2 * aB p)]
      _ = |p.1| ^ 3 * |aA p| + |p.1| ^ 2 * |p.2| * |aB p| +
            |p.1| * |p.2| ^ 2 * |aC p| + |p.2| ^ 3 * |aD p| := by
          simp only [abs_mul, abs_pow]
      _ ≤ |p.1| ^ 3 * B + |p.1| ^ 2 * |p.2| * B + |p.1| * |p.2| ^ 2 * B + |p.2| ^ 3 * B := by
          gcongr
          · exact (haA_b.1 p hp).trans hBaA_le
          · exact (haB_b.1 p hp).trans hBaB_le
          · exact (haC_b.1 p hp).trans hBaC_le
          · exact (haD_b.1 p hp).trans hBaD_le
      _ ≤ C₀ * (|p.1| ^ 3 + |p.2| ^ 3) := by
          have h1 : |p.1| ^ 3 * B + |p.1| ^ 2 * |p.2| * B + |p.1| * |p.2| ^ 2 * B + |p.2| ^ 3 * B ≤
              3 * ((|p.1| ^ 3 + |p.2| ^ 3) * B) := by
            have hid : |p.1| ^ 3 * B + |p.2| ^ 3 * B = (|p.1| ^ 3 + |p.2| ^ 3) * B := by ring
            linarith
          have h2 : 3 * ((|p.1| ^ 3 + |p.2| ^ 3) * B) ≤ 20 * ((|p.1| ^ 3 + |p.2| ^ 3) * B) := by
            have : 0 ≤ (|p.1| ^ 3 + |p.2| ^ 3) * B := by positivity
            linarith
          have h3 : 20 * ((|p.1| ^ 3 + |p.2| ^ 3) * B) = C₀ * (|p.1| ^ 3 + |p.2| ^ 3) := by
            dsimp only [C₀]; ring
          linarith
  · have hsub_eq : (Φ p).2 - (-p.2 * (1 - lam * p.1)) = R2 p := by
      dsimp only [R2]; ring
    rw [hsub_eq, hEq2 p hp_ball]
    calc |p.1 ^ 3 * bA p + p.1 ^ 2 * p.2 * bB p + p.1 * p.2 ^ 2 * bC p + p.2 ^ 3 * bD p|
        ≤ |p.1 ^ 3 * bA p| + |p.1 ^ 2 * p.2 * bB p| + |p.1 * p.2 ^ 2 * bC p| +
            |p.2 ^ 3 * bD p| := by
          linarith [abs_add_le (p.1 ^ 3 * bA p + p.1 ^ 2 * p.2 * bB p + p.1 * p.2 ^ 2 * bC p)
            (p.2 ^ 3 * bD p),
            abs_add_le (p.1 ^ 3 * bA p + p.1 ^ 2 * p.2 * bB p) (p.1 * p.2 ^ 2 * bC p),
            abs_add_le (p.1 ^ 3 * bA p) (p.1 ^ 2 * p.2 * bB p)]
      _ = |p.1| ^ 3 * |bA p| + |p.1| ^ 2 * |p.2| * |bB p| +
            |p.1| * |p.2| ^ 2 * |bC p| + |p.2| ^ 3 * |bD p| := by
          simp only [abs_mul, abs_pow]
      _ ≤ |p.1| ^ 3 * B + |p.1| ^ 2 * |p.2| * B + |p.1| * |p.2| ^ 2 * B + |p.2| ^ 3 * B := by
          gcongr
          · exact (hbA_b.1 p hp).trans hBbA_le
          · exact (hbB_b.1 p hp).trans hBbB_le
          · exact (hbC_b.1 p hp).trans hBbC_le
          · exact (hbD_b.1 p hp).trans hBbD_le
      _ ≤ C₀ * (|p.1| ^ 3 + |p.2| ^ 3) := by
          have h1 : |p.1| ^ 3 * B + |p.1| ^ 2 * |p.2| * B + |p.1| * |p.2| ^ 2 * B + |p.2| ^ 3 * B ≤
              3 * ((|p.1| ^ 3 + |p.2| ^ 3) * B) := by
            have hid : |p.1| ^ 3 * B + |p.2| ^ 3 * B = (|p.1| ^ 3 + |p.2| ^ 3) * B := by ring
            linarith
          have h2 : 3 * ((|p.1| ^ 3 + |p.2| ^ 3) * B) ≤ 20 * ((|p.1| ^ 3 + |p.2| ^ 3) * B) := by
            have : 0 ≤ (|p.1| ^ 3 + |p.2| ^ 3) * B := by positivity
            linarith
          have h3 : 20 * ((|p.1| ^ 3 + |p.2| ^ 3) * B) = C₀ * (|p.1| ^ 3 + |p.2| ^ 3) := by
            dsimp only [C₀]; ring
          linarith
  · exact (hd1_b.1 p hp).trans (hBd1_le.trans (by dsimp only [C₀]; linarith))
  · let P2 : ℝ × ℝ → ℝ := fun q ↦
      q.1 ^ 3 * bA q + q.1 ^ 2 * q.2 * bB q + q.1 * q.2 ^ 2 * bC q + q.2 ^ 3 * bD q
    have hR2_eq : ∀ᶠ q in 𝓝 p, R2 q = P2 q := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hp_ball] with q hq
      exact hEq2 q hq
    have hfderiv_eq : fderiv ℝ R2 p = fderiv ℝ P2 p := Filter.EventuallyEq.fderiv_eq hR2_eq
    have hΦ2_eq : (fun q : ℝ × ℝ ↦ (Φ q).2) =
        (fun q ↦ -q.2 + lam * q.1 * q.2) + R2 := by
      ext q; dsimp only [R2, Pi.add_apply]; ring
    have hfst_p : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      hasFDerivAt_fst
    have hsnd_p : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      hasFDerivAt_snd
    have hlin_fd : HasFDerivAt (fun q : ℝ × ℝ ↦ -q.2 + lam * q.1 * q.2)
        ((-ContinuousLinearMap.snd ℝ ℝ ℝ) +
          (lam * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (lam * p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ -q.2) (-ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        hsnd_p.neg
      have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ (lam * q.1) * q.2)
          ((lam * p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ +
            p.2 • (lam • ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
        (hfst_p.const_mul lam).mul hsnd_p
      convert h1.add h2 using 1
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring
    have hR2_diff : DifferentiableAt ℝ R2 p :=
      ((hR2.contDiffAt (Metric.isOpen_ball.mem_nhds hp_ball)).differentiableAt (by simp))
    have hΦ2_fd : fderiv ℝ (fun q : ℝ × ℝ ↦ (Φ q).2) p (0, 1) =
        (-1 + lam * p.1) + fderiv ℝ P2 p (0, 1) := by
      rw [hΦ2_eq, fderiv_add hlin_fd.differentiableAt hR2_diff,
        add_apply, hlin_fd.fderiv, hfderiv_eq]
      simp
    have hd_fn : ∀ g : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ g (Metric.ball (0, 0) r) →
        HasFDerivAt g (fderiv ℝ g p) p := fun g hg ↦
      ((hg.contDiffAt (Metric.isOpen_ball.mem_nhds hp_ball)).differentiableAt (by simp)).hasFDerivAt
    have hP2_fd : HasFDerivAt P2
        ((p.1 ^ 3 • fderiv ℝ bA p +
            bA p • (((3 : ℝ) * p.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ)) +
          ((p.1 ^ 2 * p.2) • fderiv ℝ bB p +
            bB p • (p.1 ^ 2 • ContinuousLinearMap.snd ℝ ℝ ℝ +
              p.2 • (((2 : ℝ) * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ))) +
          ((p.1 * p.2 ^ 2) • fderiv ℝ bC p +
            bC p • (p.1 • (((2 : ℝ) * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
              p.2 ^ 2 • ContinuousLinearMap.fst ℝ ℝ ℝ)) +
          (p.2 ^ 3 • fderiv ℝ bD p +
            bD p • (((3 : ℝ) * p.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ))) p := by
      have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 3 * bA q)
          (p.1 ^ 3 • fderiv ℝ bA p +
            bA p • (((3 : ℝ) * p.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
        convert (hfst_p.pow 3).mul (hd_fn bA hbA) using 1; norm_num
      have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1 ^ 2 * q.2) * bB q)
          ((p.1 ^ 2 * p.2) • fderiv ℝ bB p +
            bB p • (p.1 ^ 2 • ContinuousLinearMap.snd ℝ ℝ ℝ +
              p.2 • (((2 : ℝ) * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ))) p := by
        have h2a : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2 * q.2)
            (p.1 ^ 2 • ContinuousLinearMap.snd ℝ ℝ ℝ +
              p.2 • (((2 : ℝ) * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
          convert (hfst_p.pow 2).mul hsnd_p using 1; norm_num
        exact h2a.mul (hd_fn bB hbB)
      have h3 : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1 * q.2 ^ 2) * bC q)
          ((p.1 * p.2 ^ 2) • fderiv ℝ bC p +
            bC p • (p.1 • (((2 : ℝ) * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
              p.2 ^ 2 • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
        have h3a : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 * q.2 ^ 2)
            (p.1 • (((2 : ℝ) * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
              p.2 ^ 2 • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
          convert hfst_p.mul (hsnd_p.pow 2) using 1; norm_num
        exact h3a.mul (hd_fn bC hbC)
      have h4 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 ^ 3 * bD q)
          (p.2 ^ 3 • fderiv ℝ bD p +
            bD p • (((3 : ℝ) * p.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
        convert (hsnd_p.pow 3).mul (hd_fn bD hbD) using 1; norm_num
      exact ((h1.add h2).add h3).add h4
    have hP2_val : fderiv ℝ P2 p (0, 1) =
        p.1 ^ 3 * dy bA p + p.1 ^ 2 * bB p + p.1 ^ 2 * p.2 * dy bB p +
        2 * p.1 * p.2 * bC p + p.1 * p.2 ^ 2 * dy bC p +
        3 * p.2 ^ 2 * bD p + p.2 ^ 3 * dy bD p := by
      rw [hP2_fd.fderiv]
      simp only [dy, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring
    rw [hΦ2_fd, add_sub_cancel_left, hP2_val]
    set dyA : ℝ := dy bA p
    set dyB : ℝ := dy bB p
    set dyC : ℝ := dy bC p
    set dyD : ℝ := dy bD p
    have hxy_sq : |p.1 * p.2| ≤ p.1 ^ 2 + p.2 ^ 2 := by
      rw [abs_mul]
      have hsq : 0 ≤ (|p.1| - |p.2|) ^ 2 := sq_nonneg _
      have h1 : 2 * (|p.1| * |p.2|) ≤ |p.1| ^ 2 + |p.2| ^ 2 := by
        linarith [(show (|p.1| - |p.2|) ^ 2 =
          |p.1| ^ 2 - 2 * (|p.1| * |p.2|) + |p.2| ^ 2 by ring)]
      rw [sq_abs, sq_abs] at h1
      linarith [mul_nonneg (abs_nonneg p.1) (abs_nonneg p.2)]
    have ht1 : |p.1 ^ 3 * dyA| ≤ B * p.1 ^ 2 := by
      rw [abs_mul, abs_pow]
      have h1 : |p.1| ^ 3 ≤ p.1 ^ 2 := by
        calc |p.1| ^ 3 = |p.1| ^ 2 * |p.1| := by ring
          _ ≤ |p.1| ^ 2 * 1 := mul_le_mul_of_nonneg_left hx_le1 (sq_nonneg _)
          _ = p.1 ^ 2 := by rw [mul_one, sq_abs]
      have hD1p : |dyA| ≤ B := (hD1_b.1 p hp).trans hD1_le
      calc |p.1| ^ 3 * |dyA| ≤ p.1 ^ 2 * B :=
            mul_le_mul h1 hD1p (abs_nonneg _) (sq_nonneg _)
        _ = B * p.1 ^ 2 := by ring
    have ht2 : |p.1 ^ 2 * bB p| ≤ B * p.1 ^ 2 := by
      rw [abs_mul, abs_pow, sq_abs]
      have hbBp : |bB p| ≤ B := (hbB_b.1 p hp).trans hBbB_le
      calc p.1 ^ 2 * |bB p| ≤ p.1 ^ 2 * B := mul_le_mul_of_nonneg_left hbBp (sq_nonneg _)
        _ = B * p.1 ^ 2 := by ring
    have ht3 : |p.1 ^ 2 * p.2 * dyB| ≤ B * p.1 ^ 2 := by
      rw [abs_mul, abs_mul, abs_pow, sq_abs]
      have hD2p : |dyB| ≤ B := (hD2_b.1 p hp).trans hD2_le
      calc p.1 ^ 2 * |p.2| * |dyB| ≤ p.1 ^ 2 * 1 * B :=
            mul_le_mul (mul_le_mul_of_nonneg_left hy_le1 (sq_nonneg _))
              hD2p (abs_nonneg _) (mul_nonneg (sq_nonneg _) zero_le_one)
        _ = B * p.1 ^ 2 := by ring
    have ht4 : |2 * p.1 * p.2 * bC p| ≤ 2 * B * (p.1 ^ 2 + p.2 ^ 2) := by
      have h1 : 2 * p.1 * p.2 * bC p = 2 * ((p.1 * p.2) * bC p) := by ring
      rw [h1, abs_mul, abs_of_pos two_pos, abs_mul]
      have hbCp : |bC p| ≤ B := (hbC_b.1 p hp).trans hBbC_le
      calc 2 * (|p.1 * p.2| * |bC p|) ≤ 2 * ((p.1 ^ 2 + p.2 ^ 2) * B) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hxy_sq hbCp (abs_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
              two_pos.le
        _ = 2 * B * (p.1 ^ 2 + p.2 ^ 2) := by ring
    have ht5 : |p.1 * p.2 ^ 2 * dyC| ≤ B * p.2 ^ 2 := by
      rw [abs_mul, abs_mul, abs_pow, sq_abs]
      have hD3p : |dyC| ≤ B := (hD3_b.1 p hp).trans hD3_le
      calc |p.1| * p.2 ^ 2 * |dyC| ≤ 1 * p.2 ^ 2 * B :=
            mul_le_mul (mul_le_mul_of_nonneg_right hx_le1 (sq_nonneg _))
              hD3p (abs_nonneg _) (mul_nonneg zero_le_one (sq_nonneg _))
        _ = B * p.2 ^ 2 := by ring
    have ht6 : |3 * p.2 ^ 2 * bD p| ≤ 3 * B * p.2 ^ 2 := by
      have h1 : 3 * p.2 ^ 2 * bD p = 3 * (p.2 ^ 2 * bD p) := by ring
      rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_mul, abs_pow, sq_abs]
      have hbDp : |bD p| ≤ B := (hbD_b.1 p hp).trans hBbD_le
      calc 3 * (p.2 ^ 2 * |bD p|) ≤ 3 * (p.2 ^ 2 * B) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbDp (sq_nonneg _)) (by norm_num)
        _ = 3 * B * p.2 ^ 2 := by ring
    have ht7 : |p.2 ^ 3 * dyD| ≤ B * p.2 ^ 2 := by
      rw [abs_mul, abs_pow]
      have h1 : |p.2| ^ 3 ≤ p.2 ^ 2 := by
        calc |p.2| ^ 3 = |p.2| ^ 2 * |p.2| := by ring
          _ ≤ |p.2| ^ 2 * 1 := mul_le_mul_of_nonneg_left hy_le1 (sq_nonneg _)
          _ = p.2 ^ 2 := by rw [mul_one, sq_abs]
      have hD4p : |dyD| ≤ B := (hD4_b.1 p hp).trans hD4_le
      calc |p.2| ^ 3 * |dyD| ≤ p.2 ^ 2 * B :=
            mul_le_mul h1 hD4p (abs_nonneg _) (sq_nonneg _)
        _ = B * p.2 ^ 2 := by ring
    have htri : |p.1 ^ 3 * dyA + p.1 ^ 2 * bB p + p.1 ^ 2 * p.2 * dyB +
        2 * p.1 * p.2 * bC p + p.1 * p.2 ^ 2 * dyC +
        3 * p.2 ^ 2 * bD p + p.2 ^ 3 * dyD| ≤
        |p.1 ^ 3 * dyA| + |p.1 ^ 2 * bB p| + |p.1 ^ 2 * p.2 * dyB| +
        |2 * p.1 * p.2 * bC p| + |p.1 * p.2 ^ 2 * dyC| +
        |3 * p.2 ^ 2 * bD p| + |p.2 ^ 3 * dyD| := by
      linarith [abs_add_le (p.1 ^ 3 * dyA + p.1 ^ 2 * bB p + p.1 ^ 2 * p.2 * dyB +
        2 * p.1 * p.2 * bC p + p.1 * p.2 ^ 2 * dyC + 3 * p.2 ^ 2 * bD p)
        (p.2 ^ 3 * dyD),
        abs_add_le (p.1 ^ 3 * dyA + p.1 ^ 2 * bB p + p.1 ^ 2 * p.2 * dyB +
        2 * p.1 * p.2 * bC p + p.1 * p.2 ^ 2 * dyC) (3 * p.2 ^ 2 * bD p),
        abs_add_le (p.1 ^ 3 * dyA + p.1 ^ 2 * bB p + p.1 ^ 2 * p.2 * dyB +
        2 * p.1 * p.2 * bC p) (p.1 * p.2 ^ 2 * dyC),
        abs_add_le (p.1 ^ 3 * dyA + p.1 ^ 2 * bB p + p.1 ^ 2 * p.2 * dyB)
        (2 * p.1 * p.2 * bC p),
        abs_add_le (p.1 ^ 3 * dyA + p.1 ^ 2 * bB p) (p.1 ^ 2 * p.2 * dyB),
        abs_add_le (p.1 ^ 3 * dyA) (p.1 ^ 2 * bB p)]
    have hsum_le : |p.1 ^ 3 * dyA| + |p.1 ^ 2 * bB p| + |p.1 ^ 2 * p.2 * dyB| +
        |2 * p.1 * p.2 * bC p| + |p.1 * p.2 ^ 2 * dyC| +
        |3 * p.2 ^ 2 * bD p| + |p.2 ^ 3 * dyD| ≤ 20 * B * (p.1 ^ 2 + p.2 ^ 2) := by
      have hB_nn : 0 ≤ B * p.1 ^ 2 := mul_nonneg (zero_le_one.trans hB1) (sq_nonneg _)
      have hB_nn2 : 0 ≤ B * p.2 ^ 2 := mul_nonneg (zero_le_one.trans hB1) (sq_nonneg _)
      have hid : 20 * B * (p.1 ^ 2 + p.2 ^ 2) = 20 * (B * p.1 ^ 2) + 20 * (B * p.2 ^ 2) := by ring
      have h4 : 2 * B * (p.1 ^ 2 + p.2 ^ 2) = 2 * (B * p.1 ^ 2) + 2 * (B * p.2 ^ 2) := by ring
      linarith
    have hC₀_eq : 20 * B * (p.1 ^ 2 + p.2 ^ 2) = C₀ * (p.1 ^ 2 + p.2 ^ 2) := by
      dsimp only [C₀]
    linarith
  · have h1 : |d1x p - d1x (0, 0)| ≤ Bd1x * (|p.1| + |p.2|) := by
      simpa using hd1x_b.2 p hp (0, 0)
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hr₀.le)
    rw [hd1x_0] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (hBd1x_le.trans (by dsimp only [C₀]; linarith)) (by positivity))

/-- First-coordinate bounds in straightened coordinates `(x, y#) = (x, y - F_N x)` for
`x ∈ [0, 2 * δ₁]` and `|y#| ≤ x ^ (2/3)`. -/
private lemma shifted_x_estimates {Φ : ℝ × ℝ → ℝ × ℝ} {μ lam : ℝ}
    {δ_N r₀ C₀ C_A : ℝ} {F_N : ℝ → ℝ}
    (hδN : 0 < δ_N) (hr₀ : 0 < r₀) (hC₀1 : 1 ≤ C₀) (hCA1 : 1 ≤ C_A)
    (hFN_bnd : ∀ x ∈ Icc 0 δ_N, |F_N x| ≤ C_A * x ^ 3)
    (hTay : ∀ p ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r₀,
      |(Φ p).1 - (p.1 + p.1 ^ 2 + μ * p.1 * p.2)| ≤ C₀ * (|p.1| ^ 3 + |p.2| ^ 3) ∧
      |(Φ p).2 - (-p.2 * (1 - lam * p.1))| ≤ C₀ * (|p.1| ^ 3 + |p.2| ^ 3) ∧
      |fderiv ℝ (fun q ↦ (Φ q).1) p (0, 1)| ≤ C₀ ∧
      |fderiv ℝ (fun q ↦ (Φ q).2) p (0, 1) - (-1 + lam * p.1)| ≤ C₀ * (p.1 ^ 2 + p.2 ^ 2) ∧
      |fderiv ℝ (fun q ↦ (Φ q).1) p (1, 0) - 1| ≤ C₀ * (|p.1| + |p.2|)) :
    let C₁ : ℝ := 16 * C₀ * C_A ^ 3 + 4 * |μ| * C_A + 4
    let δ₁ : ℝ := min (min (δ_N / 4) 1)
      (min (min (r₀ / (8 * C_A)) ((r₀ / 4) ^ 2))
        (min ((1 / (16 * (|μ| + 1))) ^ 2) (1 / (64 * C₁ * C_A))))
    1 ≤ C₁ ∧ 0 < δ₁ ∧ δ₁ ≤ min (δ_N / 4) 1 ∧ 2 * δ₁ ≤ 1 ∧
      (∀ x ∈ Icc 0 (2 * δ₁), ∀ y_s : ℝ, |y_s| ≤ x ^ ((2 : ℝ) / 3) →
        (x, F_N x + y_s) ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r₀ ∧
        (1 / 2) * x ≤ (Φ (x, F_N x + y_s)).1 ∧
        (Φ (x, F_N x + y_s)).1 ≤ 2 * x ∧
        (Φ (x, F_N x + y_s)).1 ≤ δ_N ∧
        |(Φ (x, F_N x + y_s)).1 - (x + x ^ 2 + μ * x * y_s)| ≤ C₁ * (x ^ 3 + |y_s| ^ 3)) := by
  intro C₁ δ₁
  have hC₁1 : 1 ≤ C₁ := by
    have : 0 ≤ 16 * C₀ * C_A ^ 3 + 4 * |μ| * C_A := by positivity
    dsimp only [C₁]; linarith
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hδ₁_le : δ₁ ≤ min (δ_N / 4) 1 := min_le_left _ _
  have hδ₁_δN4 : δ₁ ≤ δ_N / 4 := hδ₁_le.trans (min_le_left _ _)
  have hδ₁_r₀ : δ₁ ≤ r₀ / (8 * C_A) :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ₁_r₀2 : δ₁ ≤ (r₀ / 4) ^ 2 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ₁_μ : δ₁ ≤ (1 / (16 * (|μ| + 1))) ^ 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₁_C₁ : δ₁ ≤ 1 / (64 * C₁ * C_A) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h2δ₁_le1 : 2 * δ₁ ≤ 1 := by
    have h1 : δ₁ ≤ 1 / 64 := hδ₁_C₁.trans (by
      have hden : (64 : ℝ) ≤ 64 * C₁ * C_A := by nlinarith
      exact one_div_le_one_div_of_le (by norm_num) hden)
    linarith
  have hsqrt_r₀ : ∀ x ∈ Icc 0 (2 * δ₁), Real.sqrt x ≤ r₀ / 2 := fun x hx ↦ by
    have h2 : 2 * δ₁ ≤ (r₀ / 2) ^ 2 := by
      have : (r₀ / 4) ^ 2 = r₀ ^ 2 / 16 := by ring
      have : (r₀ / 2) ^ 2 = r₀ ^ 2 / 4 := by ring
      nlinarith [sq_nonneg r₀]
    calc Real.sqrt x ≤ Real.sqrt ((r₀ / 2) ^ 2) := Real.sqrt_le_sqrt (hx.2.trans h2)
      _ = r₀ / 2 := Real.sqrt_sq (by positivity)
  have hsqrt_μ : ∀ x ∈ Icc 0 (2 * δ₁), Real.sqrt x ≤ 1 / (8 * (|μ| + 1)) := fun x hx ↦ by
    have h2 : 2 * δ₁ ≤ (1 / (8 * (|μ| + 1))) ^ 2 := by
      have h1 : (1 / (16 * (|μ| + 1))) ^ 2 * 4 = (1 / (8 * (|μ| + 1))) ^ 2 := by
        field_simp [show |μ| + 1 ≠ 0 by positivity]
        ring
      have : δ₁ ≤ (1 / (16 * (|μ| + 1))) ^ 2 := hδ₁_μ
      nlinarith [sq_nonneg (1 / (16 * (|μ| + 1)))]
    calc Real.sqrt x ≤ Real.sqrt ((1 / (8 * (|μ| + 1))) ^ 2) := Real.sqrt_le_sqrt (hx.2.trans h2)
      _ = 1 / (8 * (|μ| + 1)) := Real.sqrt_sq (by positivity)
  have hrpow_sqrt : ∀ x ∈ Icc 0 (2 * δ₁), x ^ ((2 : ℝ) / 3) ≤ Real.sqrt x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · simp
    · rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge hx_pos (hx.2.trans h2δ₁_le1) (by norm_num)
  have hrpow_cube : ∀ x ∈ Icc 0 (2 * δ₁), (x ^ ((2 : ℝ) / 3)) ^ 3 = x ^ 2 := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · simp
    · rw [← Real.rpow_natCast (x ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul hx_pos.le]
      norm_num
  refine ⟨hC₁1, hδ₁_pos, hδ₁_le, h2δ₁_le1, fun x hx y_s hys ↦ ?_⟩
  have hx_δN : x ∈ Icc 0 δ_N := ⟨hx.1, by linarith [hx.2]⟩
  have hx_le1 : x ≤ 1 := hx.2.trans h2δ₁_le1
  have hFNx : |F_N x| ≤ C_A * x ^ 3 := hFN_bnd x hx_δN
  have hFNx_r₀ : |F_N x| ≤ r₀ / 2 := by
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx_le1]
    have h2 : x ^ 3 ≤ x := by nlinarith [sq_nonneg x, hx.1, hx_le1]
    calc |F_N x| ≤ C_A * x := hFNx.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ ≤ C_A * (2 * δ₁) := mul_le_mul_of_nonneg_left hx.2 (by positivity)
      _ ≤ C_A * (2 * (r₀ / (8 * C_A))) := by gcongr
      _ = r₀ / 4 := by field_simp [show C_A ≠ 0 by positivity]; ring
      _ ≤ r₀ / 2 := by linarith
  have hys_r₀ : |y_s| ≤ r₀ / 2 :=
    hys.trans ((hrpow_sqrt x hx).trans (hsqrt_r₀ x hx))
  have hx_r₀ : x ≤ r₀ := by
    have : 2 * δ₁ ≤ r₀ / 4 := by
      calc 2 * δ₁ ≤ 2 * (r₀ / (8 * C_A)) := by gcongr
        _ ≤ 2 * (r₀ / 8) := by
          have h1 : r₀ / (8 * C_A) ≤ r₀ / 8 :=
            div_le_div_of_nonneg_left hr₀.le (by norm_num) (by nlinarith)
          linarith
        _ = r₀ / 4 := by ring
    linarith [hx.2]
  have hp : (x, F_N x + y_s) ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r₀ := by
    rw [Metric.mem_closedBall, dist_eq_norm, Prod.mk_sub_mk, sub_zero, sub_zero,
      Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact ⟨hx_r₀, (abs_add_le _ _).trans (by linarith)⟩
  obtain ⟨hTay1, _, _, _, _⟩ := hTay (x, F_N x + y_s) hp
  have hcube : |F_N x + y_s| ^ 3 ≤ 4 * C_A ^ 3 * x ^ 3 + 4 * |y_s| ^ 3 := by
    have h1 : |F_N x + y_s| ≤ |F_N x| + |y_s| := abs_add_le _ _
    have h2 : (|F_N x| + |y_s|) ^ 3 ≤ 4 * |F_N x| ^ 3 + 4 * |y_s| ^ 3 := by
      nlinarith [sq_nonneg (|F_N x| - |y_s|), abs_nonneg (F_N x), abs_nonneg y_s]
    have h3 : |F_N x| ^ 3 ≤ C_A ^ 3 * x ^ 3 := by
      have h3a : |F_N x| ^ 3 ≤ (C_A * x ^ 3) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hFNx 3
      have hx3_le1 : x ^ 3 ≤ 1 := pow_le_one₀ hx.1 hx_le1
      have h3b : (x ^ 3) ^ 3 ≤ x ^ 3 := by
        calc (x ^ 3) ^ 3 = (x ^ 3) ^ 2 * x ^ 3 := by ring
          _ ≤ 1 ^ 2 * x ^ 3 := mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (pow_nonneg hx.1 3) hx3_le1 2) (pow_nonneg hx.1 3)
          _ = x ^ 3 := by ring
      calc |F_N x| ^ 3 ≤ C_A ^ 3 * (x ^ 3) ^ 3 := by
            linarith [(show (C_A * x ^ 3) ^ 3 = C_A ^ 3 * (x ^ 3) ^ 3 by ring)]
        _ ≤ C_A ^ 3 * x ^ 3 := mul_le_mul_of_nonneg_left h3b (by positivity)
    calc |F_N x + y_s| ^ 3 ≤ (|F_N x| + |y_s|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h1 3
      _ ≤ 4 * |F_N x| ^ 3 + 4 * |y_s| ^ 3 := h2
      _ ≤ 4 * (C_A ^ 3 * x ^ 3) + 4 * |y_s| ^ 3 := by gcongr
      _ = 4 * C_A ^ 3 * x ^ 3 + 4 * |y_s| ^ 3 := by ring
  have hX_rem : |(Φ (x, F_N x + y_s)).1 - (x + x ^ 2 + μ * x * y_s)| ≤
      C₁ * (x ^ 3 + |y_s| ^ 3) := by
    have hsplit : (Φ (x, F_N x + y_s)).1 - (x + x ^ 2 + μ * x * y_s) =
        ((Φ (x, F_N x + y_s)).1 - (x + x ^ 2 + μ * x * (F_N x + y_s))) +
        μ * x * F_N x := by ring
    rw [hsplit]
    have hterm2 : |μ * x * F_N x| ≤ |μ| * C_A * x ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hx.1]
      have hx4 : x * (C_A * x ^ 3) ≤ C_A * x ^ 3 := by
        have hnn : 0 ≤ C_A * x ^ 3 := mul_nonneg (by positivity) (pow_nonneg hx.1 3)
        nlinarith [hx.1, hx_le1]
      have hstep1 : |μ| * x * |F_N x| ≤ |μ| * x * (C_A * x ^ 3) :=
        mul_le_mul_of_nonneg_left hFNx (mul_nonneg (abs_nonneg μ) hx.1)
      calc |μ| * x * |F_N x| ≤ |μ| * (x * (C_A * x ^ 3)) := by linarith
        _ ≤ |μ| * (C_A * x ^ 3) := mul_le_mul_of_nonneg_left hx4 (abs_nonneg _)
        _ = |μ| * C_A * x ^ 3 := by ring
    have hTay1' : |(Φ (x, F_N x + y_s)).1 - (x + x ^ 2 + μ * x * (F_N x + y_s))| ≤
        C₀ * (x ^ 3 + |F_N x + y_s| ^ 3) := by
      simpa [abs_of_nonneg hx.1] using hTay1
    have hx3_nn : 0 ≤ x ^ 3 := pow_nonneg hx.1 3
    have hy3_nn : 0 ≤ |y_s| ^ 3 := pow_nonneg (abs_nonneg y_s) 3
    have hCA3 : C₀ ≤ C₀ * C_A ^ 3 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hCA1)
    have hcoeff : C₀ + 4 * C₀ * C_A ^ 3 + |μ| * C_A ≤ C₁ := by
      calc C₀ + 4 * C₀ * C_A ^ 3 + |μ| * C_A
          ≤ C₀ * C_A ^ 3 + 4 * C₀ * C_A ^ 3 + |μ| * C_A := by linarith
        _ ≤ 16 * C₀ * C_A ^ 3 + 4 * |μ| * C_A + 4 := by
            have : 0 ≤ 11 * (C₀ * C_A ^ 3) + 3 * (|μ| * C_A) + 4 := by positivity
            linarith
        _ = C₁ := rfl
    have hcoeff_y : 4 * C₀ ≤ C₁ := by
      calc 4 * C₀ ≤ 4 * (C₀ * C_A ^ 3) := by linarith
        _ ≤ 16 * C₀ * C_A ^ 3 + 4 * |μ| * C_A + 4 := by
            have : 0 ≤ 12 * (C₀ * C_A ^ 3) + 4 * |μ| * C_A + 4 := by positivity
            linarith
        _ = C₁ := rfl
    calc |((Φ (x, F_N x + y_s)).1 - (x + x ^ 2 + μ * x * (F_N x + y_s))) + μ * x * F_N x|
        ≤ |(Φ (x, F_N x + y_s)).1 - (x + x ^ 2 + μ * x * (F_N x + y_s))| +
          |μ * x * F_N x| := abs_add_le _ _
      _ ≤ C₀ * (x ^ 3 + (4 * C_A ^ 3 * x ^ 3 + 4 * |y_s| ^ 3)) +
          |μ| * C_A * x ^ 3 := by
            linarith [mul_le_mul_of_nonneg_left hcube (by positivity : 0 ≤ C₀)]
      _ = (C₀ + 4 * C₀ * C_A ^ 3 + |μ| * C_A) * x ^ 3 + (4 * C₀) * |y_s| ^ 3 := by ring
      _ ≤ C₁ * x ^ 3 + C₁ * |y_s| ^ 3 :=
          add_le_add (mul_le_mul_of_nonneg_right hcoeff hx3_nn)
            (mul_le_mul_of_nonneg_right hcoeff_y hy3_nn)
      _ = C₁ * (x ^ 3 + |y_s| ^ 3) := by ring
  have hys_cube : |y_s| ^ 3 ≤ x ^ 2 := by
    calc |y_s| ^ 3 ≤ (x ^ ((2 : ℝ) / 3)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hys 3
      _ = x ^ 2 := hrpow_cube x hx
  have hμ_term : |μ * x * y_s| ≤ (1 / 8) * x := by
    rw [abs_mul, abs_mul, abs_of_nonneg hx.1]
    have hys_s : |y_s| ≤ 1 / (8 * (|μ| + 1)) :=
      hys.trans ((hrpow_sqrt x hx).trans (hsqrt_μ x hx))
    have hμ_le : |μ| ≤ |μ| + 1 := by linarith
    have hμx_nn : 0 ≤ (|μ| + 1) * x := mul_nonneg (by positivity) hx.1
    calc |μ| * x * |y_s| ≤ (|μ| + 1) * x * (1 / (8 * (|μ| + 1))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hμ_le hx.1) hys_s (abs_nonneg _) hμx_nn
      _ = (1 / 8) * x := by field_simp [show |μ| + 1 ≠ 0 by positivity]
  have hC1_term : C₁ * (x ^ 3 + |y_s| ^ 3) ≤ (1 / 8) * x := by
    have hx3_le : x ^ 3 ≤ x ^ 2 := by
      calc x ^ 3 = x ^ 2 * x := by ring
        _ ≤ x ^ 2 * 1 := mul_le_mul_of_nonneg_left hx_le1 (sq_nonneg x)
        _ = x ^ 2 := mul_one _
    have hx32 : x ^ 3 + |y_s| ^ 3 ≤ 2 * x ^ 2 := by linarith
    have hx_2δ : x ≤ 1 / (32 * C₁) := by
      have h1 : 2 * δ₁ ≤ 1 / (32 * C₁) := by
        have hden : 32 * C₁ ≤ 32 * C₁ * C_A :=
          le_mul_of_one_le_right (by positivity) hCA1
        have hinv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 32 * C₁) hden
        calc 2 * δ₁ ≤ 2 * (1 / (64 * C₁ * C_A)) := by linarith [hδ₁_C₁]
          _ = 1 / (32 * C₁ * C_A) := by
              field_simp [show C₁ ≠ 0 by positivity, show C_A ≠ 0 by positivity]; ring
          _ ≤ 1 / (32 * C₁) := hinv
      exact hx.2.trans h1
    calc C₁ * (x ^ 3 + |y_s| ^ 3) ≤ C₁ * (2 * x ^ 2) :=
          mul_le_mul_of_nonneg_left hx32 (by positivity)
      _ = (2 * C₁ * x) * x := by ring
      _ ≤ (2 * C₁ * (1 / (32 * C₁))) * x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_2δ (by positivity)) hx.1
      _ = (1 / 16) * x := by field_simp [show C₁ ≠ 0 by positivity]; ring
      _ ≤ (1 / 8) * x := by linarith [hx.1]
  have herr_abs := abs_sub_le_iff.mp hX_rem
  have hμ_abs := abs_le.mp hμ_term
  have hx2_le : x ^ 2 ≤ (1 / 4) * x := by
    have hx_quarter : x ≤ 1 / 4 := by
      have h1 : 2 * δ₁ ≤ 1 / 32 := by
        have hden : (32 : ℝ) ≤ 32 * C₁ * C_A := by
          calc (32 : ℝ) = 32 * 1 * 1 := by ring
            _ ≤ 32 * C₁ * C_A := mul_le_mul (mul_le_mul_of_nonneg_left hC₁1 (by norm_num))
                hCA1 zero_le_one (by positivity)
        have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 32) hden
        calc 2 * δ₁ ≤ 2 * (1 / (64 * C₁ * C_A)) := by linarith [hδ₁_C₁]
          _ = 1 / (32 * C₁ * C_A) := by
              field_simp [show C₁ ≠ 0 by positivity, show C_A ≠ 0 by positivity]; ring
          _ ≤ 1 / 32 := hinv
      linarith [hx.2]
    calc x ^ 2 = x * x := sq x
      _ ≤ (1 / 4) * x := mul_le_mul_of_nonneg_right hx_quarter hx.1
  exact ⟨hp, by linarith [sq_nonneg x], by linarith, by linarith [hx.2], hX_rem⟩

/-- Normal-form expansion in the straightened coordinates `(x, y#) = (x, y - F_N x)`:
for `0 < x ≤ δ₁` and `|y#| ≤ x ^ (2/3)`:
1. `(x, F_N x + y#) ∈ U`,
2. `(1 / 2) * x ≤ X#` and `X# ≤ 2 * x` and `X# ≤ δ_N` where `X# = (Φ (x, F_N x + y#)).1`,
3. `|X# - (x + x ^ 2 + μ * x * y#)| ≤ C₁ * (x ^ 3 + |y#| ^ 3)`,
4. `Y# = -y# * (1 - lam * x + R_Y)` for some `R_Y` with `|R_Y| ≤ C₁ * (x ^ 2 + y# ^ 2)`,
   where `Y# = (Φ (x, F_N x + y#)).2 - F_N X#`. -/
theorem shifted_map_estimates {Φ : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {μ lam : ℝ} {N : ℕ}
    (hN : 100 ≤ N) (hΦ : IsDegenerateHyperbolic Φ U μ lam)
    {δ_N C_N : ℝ} {F_N : ℝ → ℝ}
    (hδN : 0 < δ_N)
    (hFN_cd : ContDiffOn ℝ (N : ℕ∞) F_N (Icc 0 δ_N))
    (hFN_tang : ∀ x ∈ Icc 0 δ_N, |F_N x| ≤ C_N * x ^ 3)
    (hFN_inv : ∀ xBar ∈ Icc 0 δ_N, ∃ xHat ∈ Icc 0 xBar,
      (xHat, F_N xHat) ∈ U ∧ (xBar, F_N xBar) = Φ (xHat, F_N xHat)) :
    ∃ δ₁ C₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ min (δ_N / 4) 1 ∧ 1 ≤ C₁ ∧
      ∀ {x y_s : ℝ}, 0 < x → x ≤ δ₁ → |y_s| ≤ Real.rpow x ((2 : ℝ) / 3) →
        let X_s := (Φ (x, F_N x + y_s)).1
        let Y_s := (Φ (x, F_N x + y_s)).2 - F_N X_s
        (x, F_N x + y_s) ∈ U ∧
        (1 / 2) * x ≤ X_s ∧ X_s ≤ 2 * x ∧ X_s ≤ δ_N ∧
        |X_s - (x + x ^ 2 + μ * x * y_s)| ≤ C₁ * (x ^ 3 + |y_s| ^ 3) ∧
        ∃ R_Y : ℝ, |R_Y| ≤ C₁ * (x ^ 2 + y_s ^ 2) ∧ Y_s = -y_s * (1 - lam * x + R_Y) := by
  obtain ⟨hU, h0, hsmooth, _, _, _⟩ := (isDegenerateHyperbolic_def Φ U μ lam).mp hΦ
  obtain ⟨hF0, C_F, hCF1, hdF_bnd⟩ := derivWithin_quadratic_bound hN hδN hFN_cd hFN_tang
  obtain ⟨r₀, C₀, hr₀, hC₀1, hsub, hTay⟩ := degenerateHyperbolic_taylor_bounds hΦ
  let C_A : ℝ := max (|C_N| + 1) C_F
  have hCA1 : 1 ≤ C_A := le_trans hCF1 (le_max_right _ _)
  have hFN_bnd : ∀ x ∈ Icc 0 δ_N, |F_N x| ≤ C_A * x ^ 3 := fun x hx ↦ by
    have h1 := hFN_tang x hx
    have h2 : C_N ≤ C_A := (le_abs_self C_N).trans ((by linarith : |C_N| ≤ |C_N| + 1).trans
      (le_max_left _ _))
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg hx.1 3))
  obtain ⟨hC₁1, hδ₁_pos, hδ₁_le, h2δ₁_le1, hX_all⟩ :=
    shifted_x_estimates hδN hr₀ hC₀1 hCA1 hFN_bnd hTay
  let C₁ : ℝ := 16 * C₀ * C_A ^ 3 + 4 * |μ| * C_A + 4
  let δ₁ : ℝ := min (min (δ_N / 4) 1)
    (min (min (r₀ / (8 * C_A)) ((r₀ / 4) ^ 2))
      (min ((1 / (16 * (|μ| + 1))) ^ 2) (1 / (64 * C₁ * C_A))))
  have hδ₁_δN4 : δ₁ ≤ δ_N / 4 := hδ₁_le.trans (min_le_left _ _)
  have hδ₁_1 : δ₁ ≤ 1 := hδ₁_le.trans (min_le_right _ _)
  have hδ₁_C₁ : δ₁ ≤ 1 / (64 * C₁ * C_A) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hpt_ball : ∀ x ∈ Icc 0 (2 * δ₁), ∀ y_s : ℝ, |y_s| ≤ x ^ ((2 : ℝ) / 3) →
      (x, F_N x + y_s) ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r₀ := fun x hx y_s hys ↦
    (hX_all x hx y_s hys).1
  have hX_est : ∀ x ∈ Icc 0 (2 * δ₁), ∀ y_s : ℝ, |y_s| ≤ x ^ ((2 : ℝ) / 3) →
      (1 / 2) * x ≤ (Φ (x, F_N x + y_s)).1 ∧
      (Φ (x, F_N x + y_s)).1 ≤ 2 * x ∧
      (Φ (x, F_N x + y_s)).1 ≤ δ_N ∧
      |(Φ (x, F_N x + y_s)).1 - (x + x ^ 2 + μ * x * y_s)| ≤ C₁ * (x ^ 3 + |y_s| ^ 3) :=
    fun x hx y_s hys ↦ (hX_all x hx y_s hys).2
  have hY_zero : ∀ x ∈ Icc 0 δ₁, (Φ (x, F_N x)).2 - F_N (Φ (x, F_N x)).1 = 0 := by
    let g : ℝ → ℝ := fun t ↦ (Φ (t, F_N t)).1
    have hg_cd : ContDiffOn ℝ 2 g (Icc 0 (2 * δ₁)) := by
      have hsub2 : Icc 0 (2 * δ₁) ⊆ Icc 0 δ_N := Icc_subset_Icc_right (by linarith)
      have hFN2 : ContDiffOn ℝ 2 F_N (Icc 0 (2 * δ₁)) :=
        (hFN_cd.of_le
          (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega : 2 ≤ N)))).mono hsub2
      have hpair : ContDiffOn ℝ 2 (fun t ↦ (t, F_N t)) (Icc 0 (2 * δ₁)) :=
        contDiff_id.contDiffOn.prodMk hFN2
      refine (contDiff_fst.comp_contDiffOn (hsmooth.of_le (by simp))).comp hpair fun t ht ↦ ?_
      exact hsub
        (by simpa using hpt_ball t ht 0 (by simpa using Real.rpow_nonneg ht.1 ((2 : ℝ) / 3)))
    have hg_deriv : ∀ t ∈ Ioo 0 (2 * δ₁), 1 / 4 ≤ deriv g t := by
      intro t ht
      have ht_cc : t ∈ Icc 0 (2 * δ₁) := Ioo_subset_Icc_self ht
      have ht_δN : t ∈ Ioo 0 δ_N := ⟨ht.1, by linarith [ht.2]⟩
      have hp := hpt_ball t ht_cc 0 (by simpa using Real.rpow_nonneg ht.1.le ((2 : ℝ) / 3))
      obtain ⟨_, _, hd1y_b, _, hd1x_b⟩ := hTay (t, F_N t + 0) hp
      simp only [add_zero] at hd1y_b hd1x_b
      have hF_hd : HasDerivAt F_N (derivWithin F_N (Icc 0 δ_N) t) t :=
        ((hFN_cd.differentiableOn (by exact_mod_cast (by omega : N ≠ 0))) t
          (Ioo_subset_Icc_self ht_δN)).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds ht_δN.1 ht_δN.2)
      have hpair_hd : HasDerivAt (fun s ↦ (s, F_N s)) (1, derivWithin F_N (Icc 0 δ_N) t) t :=
        (hasDerivAt_id t).prodMk hF_hd
      have hΦ_fd : HasFDerivAt Φ (fderiv ℝ Φ (t, F_N t)) (t, F_N t) :=
        ((hsmooth.contDiffAt (hU.mem_nhds (hsub (by simpa using hp)))).differentiableAt
          (by simp)).hasFDerivAt
      have hΦg_hd : HasDerivAt (fun s ↦ Φ (s, F_N s))
          (fderiv ℝ Φ (t, F_N t) (1, derivWithin F_N (Icc 0 δ_N) t)) t :=
        hΦ_fd.comp_hasDerivAt t hpair_hd
      have hg_hd : HasDerivAt g
          (fderiv ℝ (fun q : ℝ × ℝ ↦ (Φ q).1) (t, F_N t) (1, derivWithin F_N (Icc 0 δ_N) t)) t := by
        convert (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt t hΦg_hd using 1
        · rfl
        · have hfc := congrArg (fun L ↦ L (1, derivWithin F_N (Icc 0 δ_N) t))
            (fderiv_comp (t, F_N t) differentiableAt_fst hΦ_fd.differentiableAt)
          simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
            (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).fderiv] using hfc
      rw [hg_hd.deriv]
      have hlin : fderiv ℝ (fun q : ℝ × ℝ ↦ (Φ q).1) (t, F_N t)
          (1, derivWithin F_N (Icc 0 δ_N) t) =
          fderiv ℝ (fun q : ℝ × ℝ ↦ (Φ q).1) (t, F_N t) (1, 0) +
          derivWithin F_N (Icc 0 δ_N) t *
            fderiv ℝ (fun q : ℝ × ℝ ↦ (Φ q).1) (t, F_N t) (0, 1) := by
        have hv : ((1 : ℝ), derivWithin F_N (Icc 0 δ_N) t) =
            (1, 0) + derivWithin F_N (Icc 0 δ_N) t • (0, 1) := by ext <;> simp
        rw [hv, map_add, map_smul, smul_eq_mul]
      rw [hlin]
      have hdF_t : |derivWithin F_N (Icc 0 δ_N) t| ≤ C_A * t ^ 2 :=
        (hdF_bnd t (Ioo_subset_Icc_self ht_δN)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg t))
      have ht_le1 : t ≤ 1 := ht_cc.2.trans h2δ₁_le1
      have hterm1 : |fderiv ℝ (fun q : ℝ × ℝ ↦ (Φ q).1) (t, F_N t) (1, 0) - 1| ≤ 1 / 2 := by
        have hFN_t : |F_N t| ≤ C_A * t ^ 3 := hFN_bnd t (Ioo_subset_Icc_self ht_δN)
        have hsum_t : |t| + |F_N t| ≤ 2 * C_A * t := by
          rw [abs_of_pos ht.1]
          have ht2_le1 : t ^ 2 ≤ 1 := by
            calc t ^ 2 = t * t := sq t
              _ ≤ 1 * 1 := mul_le_mul ht_le1 ht_le1 ht.1.le zero_le_one
              _ = 1 := one_mul 1
          have ht3 : t ^ 3 ≤ t := by
            calc t ^ 3 = t ^ 2 * t := by ring
              _ ≤ 1 * t := mul_le_mul_of_nonneg_right ht2_le1 ht.1.le
              _ = t := one_mul t
          have h1 : t ≤ C_A * t := le_mul_of_one_le_left ht.1.le hCA1
          have h2 : C_A * t ^ 3 ≤ C_A * t := mul_le_mul_of_nonneg_left ht3 (by positivity)
          linarith
        have h2δ_small : 2 * δ₁ ≤ 1 / (8 * C₀ * C_A) := by
          have hC0_le_C1 : C₀ ≤ C₁ := by
            have hC0A3 : C₀ ≤ C₀ * C_A ^ 3 :=
              le_mul_of_one_le_right (by positivity) (one_le_pow₀ hCA1)
            have hrem : 0 ≤ 15 * (C₀ * C_A ^ 3) + 4 * |μ| * C_A + 4 := by positivity
            dsimp only [C₁]; linarith
          have hden : 8 * C₀ * C_A ≤ 32 * C₁ * C_A := by
            calc 8 * C₀ * C_A ≤ 32 * C₀ * C_A := by nlinarith
              _ = (32 * C_A) * C₀ := by ring
              _ ≤ (32 * C_A) * C₁ := mul_le_mul_of_nonneg_left hC0_le_C1 (by positivity)
              _ = 32 * C₁ * C_A := by ring
          have hinv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 8 * C₀ * C_A) hden
          calc 2 * δ₁ ≤ 2 * (1 / (64 * C₁ * C_A)) := by linarith [hδ₁_C₁]
            _ = 1 / (32 * C₁ * C_A) := by
                field_simp [show C₁ ≠ 0 by positivity, show C_A ≠ 0 by positivity]; ring
            _ ≤ 1 / (8 * C₀ * C_A) := hinv
        calc |fderiv ℝ (fun q : ℝ × ℝ ↦ (Φ q).1) (t, F_N t) (1, 0) - 1|
            ≤ C₀ * (|t| + |F_N t|) := hd1x_b
          _ ≤ C₀ * (2 * C_A * t) := mul_le_mul_of_nonneg_left hsum_t (by positivity)
          _ ≤ C₀ * (2 * C_A * (2 * δ₁)) := by gcongr; exact ht.2.le
          _ ≤ C₀ * (2 * C_A * (1 / (8 * C₀ * C_A))) := by gcongr
          _ = 1 / 4 := by
              field_simp [show C₀ ≠ 0 by positivity, show C_A ≠ 0 by positivity]
              norm_num
          _ ≤ 1 / 2 := by norm_num
      have hterm2 : |derivWithin F_N (Icc 0 δ_N) t *
          fderiv ℝ (fun q : ℝ × ℝ ↦ (Φ q).1) (t, F_N t) (0, 1)| ≤ 1 / 4 := by
        rw [abs_mul]
        have ht2 : t ^ 2 ≤ t := by
          calc t ^ 2 = t * t := sq t
            _ ≤ 1 * t := mul_le_mul_of_nonneg_right ht_le1 ht.1.le
            _ = t := one_mul t
        have h2δ_small : 2 * δ₁ ≤ 1 / (4 * C₀ * C_A) := by
          have hC0_le_C1 : C₀ ≤ C₁ := by
            have hC0A3 : C₀ ≤ C₀ * C_A ^ 3 :=
              le_mul_of_one_le_right (by positivity) (one_le_pow₀ hCA1)
            have hrem : 0 ≤ 15 * (C₀ * C_A ^ 3) + 4 * |μ| * C_A + 4 := by positivity
            dsimp only [C₁]; linarith
          have hden : 4 * C₀ * C_A ≤ 32 * C₁ * C_A := by
            calc 4 * C₀ * C_A ≤ 32 * C₀ * C_A := by nlinarith
              _ = (32 * C_A) * C₀ := by ring
              _ ≤ (32 * C_A) * C₁ := mul_le_mul_of_nonneg_left hC0_le_C1 (by positivity)
              _ = 32 * C₁ * C_A := by ring
          have hinv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 4 * C₀ * C_A) hden
          calc 2 * δ₁ ≤ 2 * (1 / (64 * C₁ * C_A)) := by linarith [hδ₁_C₁]
            _ = 1 / (32 * C₁ * C_A) := by
                field_simp [show C₁ ≠ 0 by positivity, show C_A ≠ 0 by positivity]; ring
            _ ≤ 1 / (4 * C₀ * C_A) := hinv
        calc |derivWithin F_N (Icc 0 δ_N) t| *
              |fderiv ℝ (fun q : ℝ × ℝ ↦ (Φ q).1) (t, F_N t) (0, 1)|
            ≤ (C_A * t ^ 2) * C₀ := mul_le_mul hdF_t hd1y_b (abs_nonneg _) (by positivity)
          _ ≤ (C_A * t) * C₀ := by gcongr
          _ ≤ (C_A * (2 * δ₁)) * C₀ := by gcongr; exact ht.2.le
          _ ≤ (C_A * (1 / (4 * C₀ * C_A))) * C₀ := by gcongr
          _ = 1 / 4 := by field_simp [show C₀ ≠ 0 by positivity, show C_A ≠ 0 by positivity]
      have h1 := (abs_le.mp hterm1).1
      have h2 := (abs_le.mp hterm2).1
      linarith
    have hg_strict : StrictMonoOn g (Icc 0 (2 * δ₁)) := by
      intro x₁ hx₁ x₂ hx₂ hlt
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt
        (hg_cd.continuousOn.mono (Icc_subset_Icc hx₁.1 hx₂.2))
        (fun s hs ↦ (((hg_cd.differentiableOn (by simp)) s
          (Icc_subset_Icc hx₁.1 hx₂.2 (Ioo_subset_Icc_self hs))).differentiableAt
          (Icc_mem_nhds (hx₁.1.trans_lt hs.1) (hs.2.trans_le hx₂.2))).hasDerivAt)
      have hc_in : c ∈ Ioo 0 (2 * δ₁) := ⟨hx₁.1.trans_lt hc.1, hc.2.trans_le hx₂.2⟩
      have hd_pos : 0 < deriv g c := by linarith [hg_deriv c hc_in]
      have hsub_pos : 0 < x₂ - x₁ := sub_pos.mpr hlt
      have hmul : 0 < ((g x₂ - g x₁) / (x₂ - x₁)) * (x₂ - x₁) :=
        mul_pos (hmv ▸ hd_pos) hsub_pos
      rw [div_mul_cancel₀ _ hsub_pos.ne'] at hmul
      linarith
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · simp [hF0, hΦ.map_zero]
    · let xBar : ℝ := g x
      have hx_2δ : x ∈ Icc 0 (2 * δ₁) := ⟨hx.1, by linarith [hx.2]⟩
      obtain ⟨hxBar_lo, hxBar_hi, hxBar_δN, _⟩ :=
        hX_est x hx_2δ 0 (by simpa using Real.rpow_nonneg hx_pos.le ((2 : ℝ) / 3))
      simp only [add_zero] at hxBar_lo hxBar_hi hxBar_δN
      have hxBar_cc : xBar ∈ Icc 0 δ_N := ⟨by linarith [hx.1, hxBar_lo], hxBar_δN⟩
      obtain ⟨xHat, hxHat_in, _, hxBar_eq⟩ := hFN_inv xBar hxBar_cc
      have hxHat_2δ : xHat ∈ Icc 0 (2 * δ₁) :=
        ⟨hxHat_in.1, hxHat_in.2.trans (hxBar_hi.trans (by linarith [hx.2]))⟩
      have hg_eq : g xHat = g x := by
        dsimp only [g, xBar]
        rw [← hxBar_eq]
      have hxHat_eq : xHat = x := hg_strict.injOn hxHat_2δ hx_2δ hg_eq
      rw [hxHat_eq] at hxBar_eq
      have h2 := congrArg Prod.snd hxBar_eq
      dsimp only [xBar, g] at h2
      linarith
  refine ⟨δ₁, C₁, hδ₁_pos, hδ₁_le, hC₁1, fun {x y_s} hx_pos hx_le hys ↦ ?_⟩
  have hx_cc : x ∈ Icc 0 δ₁ := ⟨hx_pos.le, hx_le⟩
  have hx_2δ : x ∈ Icc 0 (2 * δ₁) := ⟨hx_pos.le, by linarith⟩
  have hp := hpt_ball x hx_2δ y_s hys
  obtain ⟨hX_lo, hX_hi, hX_δN, hX_rem⟩ := hX_est x hx_2δ y_s hys
  refine ⟨hsub hp, hX_lo, hX_hi, hX_δN, hX_rem, ?_⟩
  rcases eq_or_lt_of_le (abs_nonneg y_s) with hy0 | _
  · have hys0 : y_s = 0 := abs_eq_zero.mp hy0.symm
    subst hys0
    refine ⟨0, ?_, ?_⟩
    · simp only [abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      positivity
    · simp [hY_zero x hx_cc]
  · let φ : ℝ → ℝ := fun t ↦ (Φ (x, F_N x + t * y_s)).2 - F_N (Φ (x, F_N x + t * y_s)).1
    let dY : ℝ → ℝ := fun t ↦
      fderiv ℝ (fun q : ℝ × ℝ ↦ (Φ q).2) (x, F_N x + t * y_s) (0, 1) -
      derivWithin F_N (Icc 0 δ_N) (Φ (x, F_N x + t * y_s)).1 *
        fderiv ℝ (fun q : ℝ × ℝ ↦ (Φ q).1) (x, F_N x + t * y_s) (0, 1)
    have ht_prop : ∀ t ∈ Icc (0 : ℝ) 1,
        |t * y_s| ≤ x ^ ((2 : ℝ) / 3) ∧
        (x, F_N x + t * y_s) ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) r₀ ∧
        (Φ (x, F_N x + t * y_s)).1 ∈ Ioo 0 δ_N := by
      intro t ht
      have h1 : |t * y_s| ≤ |y_s| := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (abs_nonneg _) ht.2
      have h2 := h1.trans hys
      obtain ⟨hlo, hhi, _, _⟩ := hX_est x hx_2δ (t * y_s) h2
      refine ⟨h2, hpt_ball x hx_2δ (t * y_s) h2, ?_, ?_⟩
      · linarith
      · linarith [hδ₁_δN4]
    have hφ_cont : ContinuousOn φ (Icc 0 1) := by
      have hline : Continuous (fun t : ℝ ↦ (x, F_N x + t * y_s)) :=
        continuous_const.prodMk (continuous_const.add (continuous_id.mul continuous_const))
      have hΦ_line : ContinuousOn (fun t : ℝ ↦ Φ (x, F_N x + t * y_s)) (Icc 0 1) :=
        hsmooth.continuousOn.comp hline.continuousOn fun t ht ↦ hsub (ht_prop t ht).2.1
      have hX_maps : MapsTo (fun t : ℝ ↦ (Φ (x, F_N x + t * y_s)).1) (Icc 0 1) (Icc 0 δ_N) :=
        fun t ht ↦ Ioo_subset_Icc_self (ht_prop t ht).2.2
      exact (continuous_snd.comp_continuousOn hΦ_line).sub
        (hFN_cd.continuousOn.comp (continuous_fst.comp_continuousOn hΦ_line) hX_maps)
    have hφ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (y_s * dY t) t := by
      intro t ht
      have ht_cc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
      obtain ⟨_, hp_t, hX_ioo⟩ := ht_prop t ht_cc
      have hline_hd : HasDerivAt (fun s : ℝ ↦ (x, F_N x + s * y_s)) (0, y_s) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ F_N x + s * y_s) y_s t := by
          simpa using ((hasDerivAt_id t).mul_const y_s).const_add (F_N x)
        exact (hasDerivAt_const t x).prodMk h1
      have hΦ1_fd : HasFDerivAt (fun q : ℝ × ℝ ↦ (Φ q).1)
          (fderiv ℝ (fun q : ℝ × ℝ ↦ (Φ q).1) (x, F_N x + t * y_s)) (x, F_N x + t * y_s) :=
        ((contDiff_fst.comp_contDiffOn hsmooth).contDiffAt
          (hU.mem_nhds (hsub hp_t))).differentiableAt (by simp) |>.hasFDerivAt
      have hΦ2_fd : HasFDerivAt (fun q : ℝ × ℝ ↦ (Φ q).2)
          (fderiv ℝ (fun q : ℝ × ℝ ↦ (Φ q).2) (x, F_N x + t * y_s)) (x, F_N x + t * y_s) :=
        ((contDiff_snd.comp_contDiffOn hsmooth).contDiffAt
          (hU.mem_nhds (hsub hp_t))).differentiableAt (by simp) |>.hasFDerivAt
      have hX_hd : HasDerivAt (fun s : ℝ ↦ (Φ (x, F_N x + s * y_s)).1)
          (y_s * fderiv ℝ (fun q : ℝ × ℝ ↦ (Φ q).1) (x, F_N x + t * y_s) (0, 1)) t := by
        have h1 := hΦ1_fd.comp_hasDerivAt t hline_hd
        have hv : ((0 : ℝ), y_s) = y_s • (0, 1) := by ext <;> simp
        rw [hv, map_smul, smul_eq_mul] at h1
        exact h1
      have hY_hd : HasDerivAt (fun s : ℝ ↦ (Φ (x, F_N x + s * y_s)).2)
          (y_s * fderiv ℝ (fun q : ℝ × ℝ ↦ (Φ q).2) (x, F_N x + t * y_s) (0, 1)) t := by
        have h1 := hΦ2_fd.comp_hasDerivAt t hline_hd
        have hv : ((0 : ℝ), y_s) = y_s • (0, 1) := by ext <;> simp
        rw [hv, map_smul, smul_eq_mul] at h1
        exact h1
      have hFN_hd : HasDerivAt F_N
          (derivWithin F_N (Icc 0 δ_N) (Φ (x, F_N x + t * y_s)).1)
          (Φ (x, F_N x + t * y_s)).1 :=
        ((hFN_cd.differentiableOn (by exact_mod_cast (by omega : N ≠ 0))) _
          (Ioo_subset_Icc_self hX_ioo)).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds hX_ioo.1 hX_ioo.2)
      have hcomp_hd : HasDerivAt (fun s : ℝ ↦ F_N (Φ (x, F_N x + s * y_s)).1)
          (derivWithin F_N (Icc 0 δ_N) (Φ (x, F_N x + t * y_s)).1 *
            (y_s * fderiv ℝ (fun q : ℝ × ℝ ↦ (Φ q).1) (x, F_N x + t * y_s) (0, 1))) t :=
        hFN_hd.comp t hX_hd
      convert hY_hd.sub hcomp_hd using 1
      dsimp only [dY]
      ring
    obtain ⟨t₀, ht₀, hmv⟩ := exists_hasDerivAt_eq_slope φ (fun t ↦ y_s * dY t)
      zero_lt_one hφ_cont hφ_deriv
    have hφ0 : φ 0 = 0 := by
      dsimp only [φ]
      simpa using hY_zero x hx_cc
    have hφ1 : φ 1 = (Φ (x, F_N x + y_s)).2 - F_N (Φ (x, F_N x + y_s)).1 := by
      dsimp only [φ]; simp
    rw [hφ0, hφ1, sub_zero, sub_zero, div_one] at hmv
    let R_Y : ℝ := -(dY t₀ - (-1 + lam * x))
    have ht₀_cc : t₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht₀
    obtain ⟨_, hp_t₀, hX_ioo_t₀⟩ := ht_prop t₀ ht₀_cc
    obtain ⟨_, _, hd1y_b, hd2y_b, _⟩ := hTay (x, F_N x + t₀ * y_s) hp_t₀
    have hdF_t₀ : |derivWithin F_N (Icc 0 δ_N) (Φ (x, F_N x + t₀ * y_s)).1| ≤
        C_A * (2 * x) ^ 2 := by
      have h1 := (hdF_bnd _ (Ioo_subset_Icc_self hX_ioo_t₀)).trans
        (mul_le_mul_of_nonneg_right (le_max_right (|C_N| + 1) C_F : C_F ≤ C_A) (sq_nonneg _))
      have hX_le := (hX_est x hx_2δ (t₀ * y_s) (ht_prop t₀ ht₀_cc).1).2.1
      have hX_nn := hX_ioo_t₀.1.le
      calc |derivWithin F_N (Icc 0 δ_N) (Φ (x, F_N x + t₀ * y_s)).1|
          ≤ C_A * (Φ (x, F_N x + t₀ * y_s)).1 ^ 2 := h1
        _ ≤ C_A * (2 * x) ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hX_nn hX_le 2) (by positivity)
    have hFNx : |F_N x| ≤ C_A * x ^ 3 := hFN_bnd x ⟨hx_pos.le, by linarith [hx_le]⟩
    have hx_le1 : x ≤ 1 := hx_le.trans hδ₁_1
    have hys_sq_bnd : (F_N x + t₀ * y_s) ^ 2 ≤ 2 * C_A ^ 2 * x ^ 2 + 2 * y_s ^ 2 := by
      have h1 : |t₀ * y_s| ≤ |y_s| := by
        rw [abs_mul, abs_of_nonneg ht₀_cc.1]
        exact mul_le_of_le_one_left (abs_nonneg _) ht₀_cc.2
      have h2 : (F_N x + t₀ * y_s) ^ 2 ≤ 2 * (F_N x) ^ 2 + 2 * (t₀ * y_s) ^ 2 := by
        have hsq : 0 ≤ (F_N x - t₀ * y_s) ^ 2 := sq_nonneg _
        linarith [(show (F_N x + t₀ * y_s) ^ 2 + (F_N x - t₀ * y_s) ^ 2 =
          2 * (F_N x) ^ 2 + 2 * (t₀ * y_s) ^ 2 by ring)]
      have h3 : (F_N x) ^ 2 ≤ C_A ^ 2 * x ^ 2 := by
        have h3a : (F_N x) ^ 2 ≤ (C_A * x ^ 3) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hFNx 2
        have hx4 : x ^ 4 ≤ 1 := pow_le_one₀ hx_pos.le hx_le1
        have h3b : (x ^ 3) ^ 2 ≤ x ^ 2 := by
          calc (x ^ 3) ^ 2 = x ^ 2 * x ^ 4 := by ring
            _ ≤ x ^ 2 * 1 := mul_le_mul_of_nonneg_left hx4 (sq_nonneg x)
            _ = x ^ 2 := mul_one _
        calc (F_N x) ^ 2 ≤ C_A ^ 2 * (x ^ 3) ^ 2 := by
              linarith [(show (C_A * x ^ 3) ^ 2 = C_A ^ 2 * (x ^ 3) ^ 2 by ring)]
          _ ≤ C_A ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_left h3b (by positivity)
      have h4 : (t₀ * y_s) ^ 2 ≤ y_s ^ 2 := by
        rw [← sq_abs (t₀ * y_s), ← sq_abs y_s]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h5 : 2 * (F_N x) ^ 2 ≤ 2 * C_A ^ 2 * x ^ 2 := by
        calc 2 * (F_N x) ^ 2 ≤ 2 * (C_A ^ 2 * x ^ 2) :=
              mul_le_mul_of_nonneg_left h3 (by norm_num)
          _ = 2 * C_A ^ 2 * x ^ 2 := by ring
      have h6 : 2 * (t₀ * y_s) ^ 2 ≤ 2 * y_s ^ 2 :=
        mul_le_mul_of_nonneg_left h4 (by norm_num)
      exact h2.trans (add_le_add h5 h6)
    have hRY_bnd : |R_Y| ≤ C₁ * (x ^ 2 + y_s ^ 2) := by
      dsimp only [R_Y, dY]
      rw [abs_neg]
      have hsplit : (fderiv ℝ (fun q : ℝ × ℝ ↦ (Φ q).2) (x, F_N x + t₀ * y_s) (0, 1) -
          derivWithin F_N (Icc 0 δ_N) (Φ (x, F_N x + t₀ * y_s)).1 *
            fderiv ℝ (fun q : ℝ × ℝ ↦ (Φ q).1) (x, F_N x + t₀ * y_s) (0, 1)) -
          (-1 + lam * x) =
          (fderiv ℝ (fun q : ℝ × ℝ ↦ (Φ q).2) (x, F_N x + t₀ * y_s) (0, 1) - (-1 + lam * x)) -
          derivWithin F_N (Icc 0 δ_N) (Φ (x, F_N x + t₀ * y_s)).1 *
            fderiv ℝ (fun q : ℝ × ℝ ↦ (Φ q).1) (x, F_N x + t₀ * y_s) (0, 1) := by ring
      rw [hsplit]
      have hCA2_le3 : C_A ^ 2 ≤ C_A ^ 3 := by
        calc C_A ^ 2 = C_A ^ 2 * 1 := by ring
          _ ≤ C_A ^ 2 * C_A := mul_le_mul_of_nonneg_left hCA1 (sq_nonneg C_A)
          _ = C_A ^ 3 := by ring
      have hCA_le2 : C_A ≤ C_A ^ 2 := by
        calc C_A = C_A * 1 := by ring
          _ ≤ C_A * C_A := mul_le_mul_of_nonneg_left hCA1 (zero_le_one.trans hCA1)
          _ = C_A ^ 2 := (sq C_A).symm
      have hCA_le3 : C_A ≤ C_A ^ 3 := hCA_le2.trans hCA2_le3
      have hcoeff_bound : C₀ * (1 + 2 * C_A ^ 2) + 4 * C₀ * C_A ≤ C₁ := by
        have hpos : 0 ≤ C₀ := by positivity
        have hC0_le : C₀ ≤ C₀ * C_A ^ 3 :=
          le_mul_of_one_le_right hpos (one_le_pow₀ hCA1)
        have hC0A2 : C₀ * C_A ^ 2 ≤ C₀ * C_A ^ 3 :=
          mul_le_mul_of_nonneg_left hCA2_le3 hpos
        have hC0A : C₀ * C_A ≤ C₀ * C_A ^ 3 :=
          mul_le_mul_of_nonneg_left hCA_le3 hpos
        have hrem : 0 ≤ 9 * (C₀ * C_A ^ 3) + 4 * |μ| * C_A + 4 := by positivity
        calc C₀ * (1 + 2 * C_A ^ 2) + 4 * C₀ * C_A
            = C₀ + 2 * (C₀ * C_A ^ 2) + 4 * (C₀ * C_A) := by ring
          _ ≤ C₀ * C_A ^ 3 + 2 * (C₀ * C_A ^ 3) + 4 * (C₀ * C_A ^ 3) :=
              add_le_add (add_le_add hC0_le (mul_le_mul_of_nonneg_left hC0A2 (by norm_num)))
                (mul_le_mul_of_nonneg_left hC0A (by norm_num))
          _ ≤ (C₀ * C_A ^ 3 + 2 * (C₀ * C_A ^ 3) + 4 * (C₀ * C_A ^ 3)) +
              (9 * (C₀ * C_A ^ 3) + 4 * |μ| * C_A + 4) := le_add_of_nonneg_right hrem
          _ = C₁ := by dsimp only [C₁]; ring
      have hcoeff_y : 2 * C₀ ≤ C₁ := by
        have hC0_le : C₀ ≤ C₀ * C_A ^ 3 :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ hCA1)
        have hrem : 0 ≤ 14 * (C₀ * C_A ^ 3) + 4 * |μ| * C_A + 4 := by positivity
        calc 2 * C₀ ≤ 2 * (C₀ * C_A ^ 3) := mul_le_mul_of_nonneg_left hC0_le (by norm_num)
          _ ≤ 2 * (C₀ * C_A ^ 3) + (14 * (C₀ * C_A ^ 3) + 4 * |μ| * C_A + 4) :=
              le_add_of_nonneg_right hrem
          _ = C₁ := by dsimp only [C₁]; ring
      calc |(fderiv ℝ (fun q : ℝ × ℝ ↦ (Φ q).2) (x, F_N x + t₀ * y_s) (0, 1) - (-1 + lam * x)) -
            derivWithin F_N (Icc 0 δ_N) (Φ (x, F_N x + t₀ * y_s)).1 *
              fderiv ℝ (fun q : ℝ × ℝ ↦ (Φ q).1) (x, F_N x + t₀ * y_s) (0, 1)|
          ≤ |fderiv ℝ (fun q : ℝ × ℝ ↦ (Φ q).2) (x, F_N x + t₀ * y_s) (0, 1) - (-1 + lam * x)| +
            |derivWithin F_N (Icc 0 δ_N) (Φ (x, F_N x + t₀ * y_s)).1| *
              |fderiv ℝ (fun q : ℝ × ℝ ↦ (Φ q).1) (x, F_N x + t₀ * y_s) (0, 1)| := by
            rw [← abs_mul]
            exact abs_sub _ _
        _ ≤ C₀ * (x ^ 2 + (F_N x + t₀ * y_s) ^ 2) + (C_A * (2 * x) ^ 2) * C₀ :=
            add_le_add hd2y_b (mul_le_mul hdF_t₀ hd1y_b (abs_nonneg _) (by positivity))
        _ ≤ C₀ * (x ^ 2 + (2 * C_A ^ 2 * x ^ 2 + 2 * y_s ^ 2)) + 4 * C₀ * C_A * x ^ 2 := by
            have h1 : C₀ * (x ^ 2 + (F_N x + t₀ * y_s) ^ 2) ≤
                C₀ * (x ^ 2 + (2 * C_A ^ 2 * x ^ 2 + 2 * y_s ^ 2)) :=
              mul_le_mul_of_nonneg_left (add_le_add le_rfl hys_sq_bnd) (by positivity)
            have h2 : (C_A * (2 * x) ^ 2) * C₀ = 4 * C₀ * C_A * x ^ 2 := by ring
            have h3 := add_le_add_right h1 ((C_A * (2 * x) ^ 2) * C₀)
            linarith
        _ = (C₀ * (1 + 2 * C_A ^ 2) + 4 * C₀ * C_A) * x ^ 2 + (2 * C₀) * y_s ^ 2 := by ring
        _ ≤ C₁ * x ^ 2 + C₁ * y_s ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right hcoeff_bound (sq_nonneg x))
              (mul_le_mul_of_nonneg_right hcoeff_y (sq_nonneg y_s))
        _ = C₁ * (x ^ 2 + y_s ^ 2) := by ring
    refine ⟨R_Y, hRY_bnd, ?_⟩
    dsimp only [R_Y]
    linarith

end Papers.arxiv_2108_04887

end
