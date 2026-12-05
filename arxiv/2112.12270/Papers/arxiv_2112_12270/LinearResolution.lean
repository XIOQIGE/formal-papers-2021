module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnold D. Kim, Chrysoula Tsogka,
   "High-resolution, quantitative signal subspace imaging for synthetic aperture radar",
   arXiv:2112.12270, https://arxiv.org/abs/2112.12270. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2112_12270.FresnelGeometry
public import Papers.arxiv_2112_12270.Resolution

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Linear Flight Path Cross-Range and Range Resolution Asymptotics (`arXiv:2112.12270`, §5)

Formalization of the non-asymptotic and asymptotic cross-range (`Δx* = O(√ε (c/B) (L/a))`) and
range (`Δy* = O(√ε (c/B) (L/R))`) full-width/half-maximum estimates, and the corrected asymptotic
leading constants `3 / π` and `√3 / (2 π)` for Kim and Tsogka (`arXiv:2112.12270`, §5).

## Main declarations

All declarations live in `Papers.arxiv_2112_12270`:

* Cross-range resolution analysis: `crossRange_sliceSensitivity_bounds`,
  `crossRange_fwhm_spec`, `crossRange_fwhm_tendsto_core`, `crossRange_fwhm_isBigO`,
  `crossRange_fwhm_leading_const`, `crossRange_fwhm_tendsto_ratio`,
  `crossRange_fwhm_isBigO_nhdsWithin`.
* Range resolution analysis: `range_sliceSensitivity_bounds`, `range_fwhm_spec`,
  `range_fwhm_tendsto_core`, `range_fwhm_isBigO`, `range_fwhm_leading_const`,
  `range_fwhm_tendsto_ratio`, `range_fwhm_isBigO_nhdsWithin`.

## Source correspondence

Corresponds to `KimTsogka2021-arxiv.tex`:
* `\label{sec:resolution}`:
  `crossRange_fwhm_spec`, `crossRange_fwhm_isBigO`, `crossRange_fwhm_leading_const`,
  `range_fwhm_spec`, `range_fwhm_isBigO`, `range_fwhm_leading_const`.

## Formalization Notes

* In `\label{eq:Fresnel}` and `\label{thm:resolution}` (`KimTsogka2021-arxiv.tex`, lines 663–668,
  697–706, and 726–740), omitting the round-trip factor `2` in `Δτ_n` and interchanging `sin θ` and
  `cos θ` yields cross-range constant `6 / π` and range constant `√3 / π` in place of the exact
  values `3 / π` (`crossRange_fwhm_leading_const`) and `√3 / (2 π)` (`range_fwhm_leading_const`).
-/

public section

open Finset Filter
open scoped Topology

noncomputable section

namespace Papers.arxiv_2112_12270

/-! ### Section 1: Cross-range resolution analysis -/

section CrossRangeResolution

/-- Non-asymptotic bounds on cross-range directional sensitivity `κ_x`, projection cosine `μ_x`,
curvature `A_x`, step scale `s_max = √(2 / A_x)`, and dimensionless parameter `u₂ ≤ √6` along
`linearFlightPos a R H N`. -/
theorem crossRange_sliceSensitivity_bounds {a R H x₀ y₀c B c : ℝ} {M N : ℕ}
    (hM : 2 ≤ M) (hN : 2 ≤ N) (ha : 0 < a) (hB : 0 < B) (hc : 0 < c) :
    let L := Real.sqrt (R ^ 2 + H ^ 2)
    let x := linearFlightPos a R H N
    let y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x₀, y₀c, 0]
    let e_x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let d := a / 2 + |x₀| + |y₀c|
    let V_x := (a ^ 2 / 12) * (((N : ℝ) + 1) / ((N : ℝ) - 1)) + x₀ ^ 2
    let κ_x := sliceSensitivity x y₀ e_x
    let A_x := stretchedAlpha B M * (4 / c ^ 2) * κ_x
    let μ_max := (a + 2 * |x₀|) / L
    0 < L → d ≤ L / 2 →
      (∀ n : Fin N, x n ≠ y₀) ∧
      (∀ n : Fin N, L / 2 ≤ ‖x n - y₀‖) ∧
      (∀ n : Fin N, |@inner ℝ _ _ (x n - y₀) e_x| / ‖x n - y₀‖ ≤ μ_max) ∧
      (V_x / (L + d) ^ 2 ≤ κ_x ∧ κ_x ≤ V_x / (L - d) ^ 2) ∧
      (4 / 9) * (V_x / L ^ 2) ≤ κ_x ∧
      0 < A_x ∧
      Real.sqrt (2 / A_x) ≤ 3 * (c / B) * (L / a) ∧
      B * Real.sqrt (2 / A_x) * μ_max / c ≤ Real.sqrt 6 := by
  intro L x y₀ e_x d V_x κ_x A_x μ_max hL hd
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    linarith
  obtain ⟨hdev, hdist⟩ := linearFlightPos_dist_bounds (R := R) (H := H) (x₀ := x₀) (y₀c := y₀c)
    hN ha.le
  have hr_min : ∀ n : Fin N, L / 2 ≤ ‖x n - y₀‖ := fun n ↦ (hdist hd n).1
  have hx_neq : ∀ n : Fin N, x n ≠ y₀ := fun n heq ↦ by
    have h0 : ‖x n - y₀‖ = 0 := by simp [heq]
    linarith [hr_min n]
  have hinner : ∀ n : Fin N, @inner ℝ _ _ (x n - y₀) e_x = x n 0 - x₀ := fun n ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    dsimp only [y₀, e_x]; simp [Matrix.vecHead]
  have hxn_bd : ∀ n : Fin N, |x n 0| ≤ a / 2 := fun n ↦ by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n.val
    have hn1 : (n : ℝ) ≤ (N : ℝ) - 1 := by
      have : (n : ℝ) + 1 ≤ N := by exact_mod_cast n.isLt
      linarith
    have hfrac0 : 0 ≤ (n : ℝ) / ((N : ℝ) - 1) := div_nonneg hn0 hN1.le
    have hfrac1 : (n : ℝ) / ((N : ℝ) - 1) ≤ 1 := (div_le_one hN1).mpr hn1
    dsimp only [x]; rw [linearFlightPos_x, abs_le, mul_div_assoc]
    have ha0 : 0 ≤ a * ((n : ℝ) / ((N : ℝ) - 1)) := mul_nonneg ha.le hfrac0
    have ha1 : a * ((n : ℝ) / ((N : ℝ) - 1)) ≤ a := mul_le_of_le_one_right ha.le hfrac1
    constructor <;> linarith
  have hμ : ∀ n : Fin N, |@inner ℝ _ _ (x n - y₀) e_x| / ‖x n - y₀‖ ≤ μ_max := fun n ↦ by
    rw [hinner n]
    have hnum : |x n 0 - x₀| ≤ (a + 2 * |x₀|) / 2 :=
      (abs_sub _ _).trans (by linarith [hxn_bd n])
    calc |x n 0 - x₀| / ‖x n - y₀‖ ≤ ((a + 2 * |x₀|) / 2) / (L / 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) (hr_min n)
      _ = μ_max := by dsimp [μ_max]; ring
  have hV_eq : (1 / (N : ℝ)) * ∑ n : Fin N, (@inner ℝ _ _ (x n - y₀) e_x) ^ 2 = V_x := by
    simp_rw [hinner]
    exact aperture_x_variance a R H x₀ hN
  have hLpd_pos : 0 < L + d := by dsimp [d]; positivity
  have hLmd_pos : 0 < L - d := by linarith
  have hdev_n : ∀ n : Fin N, L - d ≤ ‖x n - y₀‖ ∧ ‖x n - y₀‖ ≤ L + d := fun n ↦ by
    dsimp only [d, x, y₀]; rw [show L = Real.sqrt (R ^ 2 + H ^ 2) from rfl]
    obtain ⟨h1, h2⟩ := abs_le.mp (hdev n)
    exact ⟨by linarith, by linarith⟩
  have hκ_bounds : V_x / (L + d) ^ 2 ≤ κ_x ∧ κ_x ≤ V_x / (L - d) ^ 2 := by
    have hpt_lo : ∀ n : Fin N, (@inner ℝ _ _ (x n - y₀) e_x) ^ 2 / (L + d) ^ 2 ≤
        (@inner ℝ _ _ (x n - y₀) e_x / ‖x n - y₀‖) ^ 2 := fun n ↦ by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _)
        (sq_pos_of_pos (lt_of_lt_of_le (by linarith) (hr_min n)))
        (pow_le_pow_left₀ (norm_nonneg _) (hdev_n n).2 2)
    have hpt_hi : ∀ n : Fin N, (@inner ℝ _ _ (x n - y₀) e_x / ‖x n - y₀‖) ^ 2 ≤
        (@inner ℝ _ _ (x n - y₀) e_x) ^ 2 / (L - d) ^ 2 := fun n ↦ by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hLmd_pos)
        (pow_le_pow_left₀ hLmd_pos.le (hdev_n n).1 2)
    constructor
    · calc V_x / (L + d) ^ 2
          = (1 / (N : ℝ)) * ((∑ n : Fin N, (@inner ℝ _ _ (x n - y₀) e_x) ^ 2) / (L + d) ^ 2) := by
            rw [← hV_eq]; ring
        _ = (1 / (N : ℝ)) * ∑ n : Fin N, (@inner ℝ _ _ (x n - y₀) e_x) ^ 2 / (L + d) ^ 2 := by
            rw [Finset.sum_div]
        _ ≤ (1 / (N : ℝ)) * ∑ n : Fin N, (@inner ℝ _ _ (x n - y₀) e_x / ‖x n - y₀‖) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hpt_lo n) (by positivity)
        _ = κ_x := by dsimp only [κ_x]; rw [sliceSensitivity_def]
    · calc κ_x = (1 / (N : ℝ)) * ∑ n : Fin N, (@inner ℝ _ _ (x n - y₀) e_x / ‖x n - y₀‖) ^ 2 := by
            dsimp only [κ_x]; rw [sliceSensitivity_def]
        _ ≤ (1 / (N : ℝ)) * ∑ n : Fin N, (@inner ℝ _ _ (x n - y₀) e_x) ^ 2 / (L - d) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hpt_hi n) (by positivity)
        _ = (1 / (N : ℝ)) * ((∑ n : Fin N, (@inner ℝ _ _ (x n - y₀) e_x) ^ 2) / (L - d) ^ 2) := by
            rw [Finset.sum_div]
        _ = V_x / (L - d) ^ 2 := by rw [← hV_eq]; ring
  have hκ_third : (4 / 9) * (V_x / L ^ 2) ≤ κ_x := by
    have hLpd_le : L + d ≤ (3 / 2) * L := by linarith
    calc (4 / 9) * (V_x / L ^ 2) = V_x / ((3 / 2) * L) ^ 2 := by ring
      _ ≤ V_x / (L + d) ^ 2 :=
          div_le_div_of_nonneg_left (by dsimp [V_x]; positivity) (sq_pos_of_pos hLpd_pos)
            (pow_le_pow_left₀ hLpd_pos.le hLpd_le 2)
      _ ≤ κ_x := hκ_bounds.1
  have hN_ratio : 1 ≤ ((N : ℝ) + 1) / ((N : ℝ) - 1) := (one_le_div hN1).mpr (by linarith)
  have hV_ge_base : a ^ 2 / 12 + x₀ ^ 2 ≤ V_x := by dsimp only [V_x]; nlinarith [sq_nonneg a]
  have hα_ge : Real.pi ^ 2 * B ^ 2 / 3 ≤ stretchedAlpha B M := stretchedAlpha_ge_third B hM
  have hα_nn : 0 ≤ stretchedAlpha B M := (by positivity : 0 ≤ Real.pi ^ 2 * B ^ 2 / 3).trans hα_ge
  have hA_low_pi : (16 * Real.pi ^ 2 / 27) * (B ^ 2 / c ^ 2) * ((a ^ 2 / 12 + x₀ ^ 2) / L ^ 2) ≤
      A_x := by
    dsimp only [A_x]
    have hk49 : (4 / 9) * ((a ^ 2 / 12 + x₀ ^ 2) / L ^ 2) ≤ κ_x :=
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hV_ge_base (sq_nonneg L))
        (by norm_num)).trans hκ_third
    calc (16 * Real.pi ^ 2 / 27) * (B ^ 2 / c ^ 2) * ((a ^ 2 / 12 + x₀ ^ 2) / L ^ 2)
        = (Real.pi ^ 2 * B ^ 2 / 3) * (4 / c ^ 2) *
            ((4 / 9) * ((a ^ 2 / 12 + x₀ ^ 2) / L ^ 2)) := by ring
      _ ≤ stretchedAlpha B M * (4 / c ^ 2) * κ_x := by gcongr
  have hA_pos : 0 < A_x := lt_of_lt_of_le (by positivity) hA_low_pi
  have hs_max_le : Real.sqrt (2 / A_x) ≤ 3 * (c / B) * (L / a) := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hA_ge : (4 / 9) * (B * a / (c * L)) ^ 2 ≤ A_x := by
      calc (4 / 9) * (B * a / (c * L)) ^ 2
          = (16 * 3 ^ 2 / 27) * (B ^ 2 / c ^ 2) * ((a ^ 2 / 12) / L ^ 2) := by ring
        _ ≤ (16 * Real.pi ^ 2 / 27) * (B ^ 2 / c ^ 2) * ((a ^ 2 / 12 + x₀ ^ 2) / L ^ 2) := by
            gcongr; exact le_add_of_nonneg_right (sq_nonneg x₀)
        _ ≤ A_x := hA_low_pi
    have h2div : 2 / A_x ≤ (3 * (c / B) * (L / a)) ^ 2 := by
      have hsq : 2 / A_x ≤ (9 / 2) * (c * L / (B * a)) ^ 2 := by
        rw [div_le_iff₀ hA_pos]
        calc (2 : ℝ) = (9 / 2) * (c * L / (B * a)) ^ 2 * ((4 / 9) * (B * a / (c * L)) ^ 2) := by
              field_simp [ha.ne', hB.ne', hc.ne', hL.ne']; ring
          _ ≤ (9 / 2) * (c * L / (B * a)) ^ 2 * A_x := by gcongr
      calc 2 / A_x ≤ (9 / 2) * (c * L / (B * a)) ^ 2 := hsq
        _ ≤ 9 * (c * L / (B * a)) ^ 2 := by nlinarith [sq_nonneg (c * L / (B * a))]
        _ = (3 * (c / B) * (L / a)) ^ 2 := by ring
    exact Real.sqrt_le_iff.mpr ⟨by positivity, h2div⟩
  have hu₂_le : B * Real.sqrt (2 / A_x) * μ_max / c ≤ Real.sqrt 6 := by
    have hquad_poly : (a + 2 * |x₀|) ^ 2 ≤ 16 * (a ^ 2 / 12 + x₀ ^ 2) := by
      nlinarith [sq_nonneg (a - 6 * |x₀|), sq_abs x₀]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi9 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    have hu₂_sq : (B * Real.sqrt (2 / A_x) * μ_max / c) ^ 2 ≤ 6 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hfac : B ^ 2 * (2 / A_x) * μ_max ^ 2 / c ^ 2 =
          (2 * (B ^ 2 / c ^ 2) * ((a + 2 * |x₀|) ^ 2 / L ^ 2)) / A_x := by
        dsimp only [μ_max]; ring
      rw [hfac, div_le_iff₀ hA_pos]
      calc 2 * (B ^ 2 / c ^ 2) * ((a + 2 * |x₀|) ^ 2 / L ^ 2)
          ≤ 2 * (B ^ 2 / c ^ 2) * ((16 * (a ^ 2 / 12 + x₀ ^ 2)) / L ^ 2) := by gcongr
        _ = 6 * ((16 * 9 / 27) * (B ^ 2 / c ^ 2) * ((a ^ 2 / 12 + x₀ ^ 2) / L ^ 2)) := by ring
        _ ≤ 6 * ((16 * Real.pi ^ 2 / 27) * (B ^ 2 / c ^ 2) * ((a ^ 2 / 12 + x₀ ^ 2) / L ^ 2)) := by
            gcongr
        _ ≤ 6 * A_x := mul_le_mul_of_nonneg_left hA_low_pi (by norm_num)
    exact Real.le_sqrt_of_sq_le hu₂_sq
  exact ⟨hx_neq, hr_min, hμ, hκ_bounds, hκ_third, hA_pos, hs_max_le, hu₂_le⟩

/-- Non-asymptotic specification and two-sided bounds for `crossRangeFWHM` along
`linearFlightPos a R H N`. -/
theorem crossRange_fwhm_spec {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N)
    (ω₀ β B c a R H x₀ y₀c : ℝ) (hbw : ω₀ * β = 2 * Real.pi * B) (hB : 0 < B) (hc : 0 < c)
    (ha : 0 < a) {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hL_pos : 0 < Real.sqrt (R ^ 2 + H ^ 2))
    (hgeom : a / 2 + |x₀| + |y₀c| ≤ Real.sqrt (R ^ 2 + H ^ 2) / 2)
    (hstep : 3 * (c / B) * (Real.sqrt (R ^ 2 + H ^ 2) / a) * Real.sqrt ε ≤
      Real.sqrt (R ^ 2 + H ^ 2) / 4)
    (herr :
      let L := Real.sqrt (R ^ 2 + H ^ 2)
      let x := linearFlightPos a R H N
      let y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x₀, y₀c, 0]
      let e_x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
      let A := stretchedAlpha B M * (4 / c ^ 2) * sliceSensitivity x y₀ e_x
      sliceErrorBound B c M (L / 2) ((a + 2 * |x₀|) / L) (Real.sqrt (2 / A)) ε + 2 * ε < 1) :
    let L := Real.sqrt (R ^ 2 + H ^ 2)
    let x := linearFlightPos a R H N
    let y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x₀, y₀c, 0]
    let e_x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let A := stretchedAlpha B M * (4 / c ^ 2) * sliceSensitivity x y₀ e_x
    let err := sliceErrorBound B c M (L / 2) ((a + 2 * |x₀|) / L) (Real.sqrt (2 / A)) ε + 2 * ε
    let Δx := crossRangeFWHM M ω₀ β c ρ₀ x y₀ ε
    0 < Δx ∧ (∀ n : Fin N, x n ≠ y₀ + Δx • e_x) ∧
      Real.sqrt ((1 - err) / A) * Real.sqrt ε ≤ Δx ∧
      Δx ≤ Real.sqrt ((1 + err) / A) * Real.sqrt ε ∧
      1 / fullFunctionalF N M ‖ρ₀‖ ε
        (fun n ↦ ‖x n - y₀‖ ^ 2 / ‖x n - (y₀ + Δx • e_x)‖ ^ 2) (equispacedFreqs ω₀ β M)
        (fun n ↦ 2 * (‖x n - (y₀ + Δx • e_x)‖ - ‖x n - y₀‖) / c) = ‖ρ₀‖ / 2 := by
  intro L x y₀ e_x A err Δx
  have hN_pos : 0 < N := lt_of_lt_of_le (by omega) hN
  obtain ⟨hx_neq, hr_min, hμ, _, _, hA_pos, hs_max_le, _⟩ :=
    crossRange_sliceSensitivity_bounds hM hN ha hB hc hL_pos hgeom
  have hA_sq : A * Real.sqrt (2 / A) ^ 2 = 2 := by
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ 2 hA_pos.ne']
  have herr' : sliceErrorBound B c M (L / 2) ((a + 2 * |x₀|) / L) (Real.sqrt (2 / A)) ε +
      A * Real.sqrt (2 / A) ^ 2 * ε < 1 := by
    rw [hA_sq]; exact herr
  have hstep' : Real.sqrt (2 / A) * Real.sqrt ε ≤ (L / 2) / 2 :=
    (mul_le_mul_of_nonneg_right hs_max_le (Real.sqrt_nonneg ε)).trans
      (hstep.trans_eq (by ring))
  have hspec := sliceFWHM_spec hN_pos hM ω₀ β B c hbw hc hρ₀ x y₀ e_x eX_norm hx_neq
    (by positivity : 0 < L / 2) hr_min (by positivity : 0 ≤ (a + 2 * |x₀|) / L) hμ
    hε_pos hε_le hA_pos hstep' herr'
  dsimp only [A] at hA_sq
  dsimp only at hspec
  rw [hA_sq] at hspec
  dsimp only [Δx, err, A, e_x]
  simpa only [crossRangeFWHM_def] using hspec

/-- Core filter-level convergence of `crossRangeFWHM / (√ε / √A_x)` to `1` along
`linearFlightPos`. -/
theorem crossRange_fwhm_tendsto_core {ι : Type*} {l : Filter ι}
    {M N : ι → ℕ} {ω₀ β B c a R H x₀ y₀c ε : ι → ℝ} {ρ₀ : ι → ℂ}
    (hM : ∀ᶠ i in l, 2 ≤ M i) (hN : ∀ᶠ i in l, 2 ≤ N i)
    (hbw : ∀ᶠ i in l, ω₀ i * β i = 2 * Real.pi * B i)
    (hB : ∀ᶠ i in l, 0 < B i) (hc : ∀ᶠ i in l, 0 < c i) (ha : ∀ᶠ i in l, 0 < a i)
    (hρ : ∀ᶠ i in l, ρ₀ i ≠ 0)
    (hL_pos : ∀ᶠ i in l, 0 < Real.sqrt (R i ^ 2 + H i ^ 2))
    (hgeom : ∀ᶠ i in l, a i / 2 + |x₀ i| + |y₀c i| ≤ Real.sqrt (R i ^ 2 + H i ^ 2) / 2)
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε_le : ∀ᶠ i in l, ε i ≤ 1)
    (hε_lim : Tendsto ε l (𝓝 0))
    (hres_lim : Tendsto (fun i ↦
      (c i * Real.sqrt (R i ^ 2 + H i ^ 2) / (B i * a i ^ 2)) * Real.sqrt (ε i)) l (𝓝 0)) :
    let x : ∀ i, Fin (N i) → EuclideanSpace ℝ (Fin 3) := fun i ↦
      linearFlightPos (a i) (R i) (H i) (N i)
    let y₀ : ι → EuclideanSpace ℝ (Fin 3) := fun i ↦ WithLp.toLp 2 ![x₀ i, y₀c i, 0]
    let e_x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let A_x : ι → ℝ := fun i ↦
      stretchedAlpha (B i) (M i) * (4 / c i ^ 2) * sliceSensitivity (x i) (y₀ i) e_x
    Tendsto (fun i ↦ crossRangeFWHM (M i) (ω₀ i) (β i) (c i) (ρ₀ i) (x i) (y₀ i) (ε i) /
      (Real.sqrt (ε i) / Real.sqrt (A_x i))) l (𝓝 1) := by
  intro x y₀ e_x A_x
  let L : ι → ℝ := fun i ↦ Real.sqrt (R i ^ 2 + H i ^ 2)
  let x_raw : ι → ℕ → EuclideanSpace ℝ (Fin 3) := fun i n ↦
    WithLp.toLp 2 ![-a i / 2 + a i * (n : ℝ) / ((N i : ℝ) - 1), R i, H i]
  have hx_eq : ∀ i, (fun n : Fin (N i) ↦ x_raw i n) = x i := fun i ↦ by
    ext n; simp [x_raw, x, linearFlightPos_def]
  have ha_le_L : ∀ᶠ i in l, a i ≤ L i := by
    filter_upwards [hgeom] with i hi
    have h0 : 0 ≤ |x₀ i| + |y₀c i| := by positivity
    dsimp [L]; linarith
  have hbounds : ∀ᶠ i in l,
      (∀ n : Fin (N i), x i n ≠ y₀ i) ∧
      (∀ n : Fin (N i), L i / 2 ≤ ‖x i n - y₀ i‖) ∧
      (∀ n : Fin (N i), |@inner ℝ _ _ (x i n - y₀ i) e_x| / ‖x i n - y₀ i‖ ≤
        (a i + 2 * |x₀ i|) / L i) ∧
      0 < A_x i ∧
      Real.sqrt (2 / A_x i) ≤ 3 * (c i / B i) * (L i / a i) ∧
      B i * Real.sqrt (2 / A_x i) * ((a i + 2 * |x₀ i|) / L i) / c i ≤ Real.sqrt 6 := by
    filter_upwards [hM, hN, ha, hB, hc, hL_pos, hgeom] with i hMi hNi hai hBi hci hLi hgi
    obtain ⟨h1, h2, h3, _, _, h6, h7, h8⟩ :=
      crossRange_sliceSensitivity_bounds hMi hNi hai hBi hci hLi hgi
    exact ⟨h1, h2, h3, h6, h7, h8⟩
  have hres_u₁ : Tendsto (fun i ↦
      (3 * (c i / B i) * (L i / a i)) * Real.sqrt (ε i) / (L i / 2)) l (𝓝 0) := by
    have hup : Tendsto (fun i ↦
        6 * ((c i * L i / (B i * a i ^ 2)) * Real.sqrt (ε i))) l (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (6 : ℝ))).mul hres_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [ha, hB, hc, hL_pos, hε_pos] with i hai hBi hci hLi hεi; positivity
    · filter_upwards [ha, hB, hc, hL_pos, ha_le_L, hε_pos] with i hai hBi hci hLi haLi hεi
      have hLi' : L i ≠ 0 := hLi.ne'
      have h1 : (3 * (c i / B i) * (L i / a i)) * Real.sqrt (ε i) / (L i / 2) =
          6 * (c i / (B i * a i)) * Real.sqrt (ε i) := by
        field_simp [hBi.ne', hai.ne', hLi']; ring
      rw [h1]
      calc 6 * (c i / (B i * a i)) * Real.sqrt (ε i)
          ≤ 6 * (c i * L i / (B i * a i ^ 2)) * Real.sqrt (ε i) := by
            have hle : c i / (B i * a i) ≤ c i * L i / (B i * a i ^ 2) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              calc c i * (B i * a i ^ 2) = c i * (B i * a i) * a i := by ring
                _ ≤ c i * (B i * a i) * L i :=
                    mul_le_mul_of_nonneg_left haLi (by positivity)
                _ = c i * L i * (B i * a i) := by ring
            gcongr
        _ = 6 * ((c i * L i / (B i * a i ^ 2)) * Real.sqrt (ε i)) := by ring
  have hres_u₃ : Tendsto (fun i ↦
      B i * (8 / (3 * c i * (L i / 2))) * (3 * (c i / B i) * (L i / a i)) ^ 2 *
        Real.sqrt (ε i)) l (𝓝 0) := by
    have hup : Tendsto (fun i ↦
        48 * ((c i * L i / (B i * a i ^ 2)) * Real.sqrt (ε i))) l (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (48 : ℝ))).mul hres_lim
    refine hup.congr' ?_
    filter_upwards [hB, hc, ha, hL_pos] with i hBi hci hai hLi
    have hLi' : L i ≠ 0 := hLi.ne'
    field_simp [hBi.ne', hci.ne', hai.ne', hLi']; ring
  have herr_lim : Tendsto (fun i ↦
      sliceErrorBound (B i) (c i) (M i) (L i / 2) ((a i + 2 * |x₀ i|) / L i)
          (Real.sqrt (2 / A_x i)) (ε i) +
        A_x i * (Real.sqrt (2 / A_x i)) ^ 2 * ε i) l (𝓝 0) := by
    have hdom := sliceErrorBound_tendsto_zero_of_dominators
      (μ_max := fun i ↦ (a i + 2 * |x₀ i|) / L i)
      (s_max := fun i ↦ Real.sqrt (2 / A_x i))
      (s_up := fun i ↦ 3 * (c i / B i) * (L i / a i)) (u₂_up := fun _ ↦ Real.sqrt 6)
      hM hB hc (by filter_upwards [hL_pos] with i hLi; positivity)
      (by filter_upwards [ha, hL_pos] with i hai hLi; positivity)
      (by filter_upwards [hbounds] with i ⟨_, _, _, hAi, _, _⟩; positivity)
      (by filter_upwards [hbounds] with i ⟨_, _, _, _, hs, _⟩; exact hs)
      (by filter_upwards [hB, hbounds] with i hBi ⟨_, _, _, _, _, hu₂⟩
          rw [abs_of_pos hBi]; exact hu₂)
      hε_pos hε_lim hres_u₁ hres_u₃
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := Real.sqrt 6 ^ 2)).mul hres_u₁)
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := Real.sqrt 6)).mul hres_u₃)
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := Real.sqrt 6 ^ 4)).mul hε_lim)
    refine hdom.congr' ?_
    filter_upwards [hbounds] with i ⟨_, _, _, hAi, _, _⟩
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ 2 hAi.ne']
  have hstep_ev : ∀ᶠ i in l, Real.sqrt (2 / A_x i) * Real.sqrt (ε i) ≤ (L i / 2) / 2 := by
    have hdiv : Tendsto (fun i ↦
        Real.sqrt (2 / A_x i) * Real.sqrt (ε i) / (L i / 2)) l (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hres_u₁ ?_ ?_
      · filter_upwards [hL_pos, hε_pos] with i hLi hεi; positivity
      · filter_upwards [hL_pos, hbounds, hε_pos] with i hLi ⟨_, _, _, _, hs, _⟩ hεi; gcongr
    filter_upwards [hdiv (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), hL_pos] with i hi hLi
    exact (div_le_iff₀ (by positivity : 0 < L i / 2)).mp hi |>.trans_eq (by ring)
  have hmain := (sliceFWHM_tendsto_of_bounds (l := l) (M := M) (N := N) (ω₀ := ω₀) (β := β)
    (B := B) (c := c) (ρ₀ := ρ₀) (x := x_raw) (y₀ := y₀) (e := fun _ ↦ e_x)
    (r_min := fun i ↦ L i / 2) (μ_max := fun i ↦ (a i + 2 * |x₀ i|) / L i) (ε := ε)
    (by filter_upwards [hN] with i hNi; omega) hM hbw hc hρ
    (Eventually.of_forall fun _ ↦ eX_norm)
    (by filter_upwards [hbounds] with i ⟨h1, _⟩ n
        have hxi : x_raw i n = x i n := congr_fun (hx_eq i) n
        rw [hxi]; exact h1 n)
    (by filter_upwards [hL_pos] with i hLi; positivity)
    (by filter_upwards [hbounds] with i ⟨_, h2, _⟩ n
        have hxi : x_raw i n = x i n := congr_fun (hx_eq i) n
        rw [hxi]; exact h2 n)
    (by filter_upwards [ha, hL_pos] with i hai hLi; positivity)
    (by filter_upwards [hbounds] with i ⟨_, _, h3, _⟩ n
        have hxi : x_raw i n = x i n := congr_fun (hx_eq i) n
        rw [hxi]; exact h3 n)
    hε_pos hε_le
    (by filter_upwards [hbounds] with i ⟨_, _, _, h4, _⟩; simpa only [hx_eq i] using h4)
    (by filter_upwards [hstep_ev] with i hi; simpa only [hx_eq i] using hi)
    (by refine herr_lim.congr' ?_
        exact Eventually.of_forall fun i ↦ by simp only [hx_eq i, A_x])).2
  refine hmain.congr' ?_
  exact Eventually.of_forall fun i ↦ by simp only [crossRangeFWHM_def, hx_eq i, e_x, A_x]

/-- Cross-range FWHM asymptotic bound `Δx* = O(√ε (c / B) (L / a))`. -/
theorem crossRange_fwhm_isBigO {ι : Type*} {l : Filter ι}
    {M N : ι → ℕ} {ω₀ β B c a R H x₀ y₀c ε : ι → ℝ} {ρ₀ : ι → ℂ}
    (hM : ∀ᶠ i in l, 2 ≤ M i) (hN : ∀ᶠ i in l, 2 ≤ N i)
    (hbw : ∀ᶠ i in l, ω₀ i * β i = 2 * Real.pi * B i)
    (hB : ∀ᶠ i in l, 0 < B i) (hc : ∀ᶠ i in l, 0 < c i) (ha : ∀ᶠ i in l, 0 < a i)
    (hρ : ∀ᶠ i in l, ρ₀ i ≠ 0)
    (hL_pos : ∀ᶠ i in l, 0 < Real.sqrt (R i ^ 2 + H i ^ 2))
    (hgeom : ∀ᶠ i in l, a i / 2 + |x₀ i| + |y₀c i| ≤ Real.sqrt (R i ^ 2 + H i ^ 2) / 2)
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε_le : ∀ᶠ i in l, ε i ≤ 1)
    (hε_lim : Tendsto ε l (𝓝 0))
    (hres_lim : Tendsto (fun i ↦
      (c i * Real.sqrt (R i ^ 2 + H i ^ 2) / (B i * a i ^ 2)) * Real.sqrt (ε i)) l (𝓝 0)) :
    (fun i ↦ crossRangeFWHM (M i) (ω₀ i) (β i) (c i) (ρ₀ i)
      (linearFlightPos (a i) (R i) (H i) (N i)) (WithLp.toLp 2 ![x₀ i, y₀c i, 0]) (ε i)) =O[l]
      (fun i ↦ Real.sqrt (ε i) * (c i / B i) * (Real.sqrt (R i ^ 2 + H i ^ 2) / a i)) := by
  let L : ι → ℝ := fun i ↦ Real.sqrt (R i ^ 2 + H i ^ 2)
  let x := fun i ↦ linearFlightPos (a i) (R i) (H i) (N i)
  let y₀ : ι → EuclideanSpace ℝ (Fin 3) := fun i ↦ WithLp.toLp 2 ![x₀ i, y₀c i, 0]
  let e_x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let A_x : ι → ℝ := fun i ↦
    stretchedAlpha (B i) (M i) * (4 / c i ^ 2) * sliceSensitivity (x i) (y₀ i) e_x
  have hlim := crossRange_fwhm_tendsto_core hM hN hbw hB hc ha hρ hL_pos hgeom hε_pos hε_le hε_lim
    hres_lim
  rw [Asymptotics.isBigO_iff]
  refine ⟨6, ?_⟩
  have hband := hlim (Icc_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
  filter_upwards [hband, hM, hN, ha, hB, hc, hL_pos, hgeom, hε_pos] with
    i hi hMi hNi hai hBi hci hLi hgi hεi
  obtain ⟨_, _, _, _, _, hAi, hs_max_le, _⟩ :=
    crossRange_sliceSensitivity_bounds hMi hNi hai hBi hci hLi hgi
  have hA_rt : 1 / Real.sqrt (A_x i) ≤ 3 * (c i / B i) * (L i / a i) := by
    have h1 : 1 / Real.sqrt (A_x i) ≤ Real.sqrt (2 / A_x i) := by
      rw [one_div, ← Real.sqrt_inv]
      have hdiv : (A_x i)⁻¹ ≤ 2 / A_x i := by
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right one_le_two hAi.le
      exact Real.sqrt_le_sqrt hdiv
    dsimp only [A_x, L] at hs_max_le ⊢
    exact h1.trans hs_max_le
  have hratio_pos : 0 < Real.sqrt (ε i) / Real.sqrt (A_x i) :=
    div_pos (Real.sqrt_pos.mpr hεi) (Real.sqrt_pos.mpr hAi)
  have hfw_nn : 0 ≤ crossRangeFWHM (M i) (ω₀ i) (β i) (c i) (ρ₀ i) (x i) (y₀ i) (ε i) := by
    have hmul : 0 ≤ (crossRangeFWHM (M i) (ω₀ i) (β i) (c i) (ρ₀ i) (x i) (y₀ i) (ε i) /
        (Real.sqrt (ε i) / Real.sqrt (A_x i))) * (Real.sqrt (ε i) / Real.sqrt (A_x i)) :=
      mul_nonneg hi.1 hratio_pos.le
    rwa [div_mul_cancel₀ _ hratio_pos.ne'] at hmul
  have hfw_le : crossRangeFWHM (M i) (ω₀ i) (β i) (c i) (ρ₀ i) (x i) (y₀ i) (ε i) ≤
      2 * (Real.sqrt (ε i) / Real.sqrt (A_x i)) := (div_le_iff₀ hratio_pos).mp hi.2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hfw_nn,
    abs_of_nonneg (by positivity)]
  calc crossRangeFWHM (M i) (ω₀ i) (β i) (c i) (ρ₀ i) (x i) (y₀ i) (ε i)
      ≤ 2 * (Real.sqrt (ε i) * (1 / Real.sqrt (A_x i))) := by
        rw [one_div, ← div_eq_mul_inv]; exact hfw_le
    _ ≤ 2 * (Real.sqrt (ε i) * (3 * (c i / B i) * (L i / a i))) := by gcongr
    _ = 6 * (Real.sqrt (ε i) * (c i / B i) * (L i / a i)) := by ring

/-- Exact cross-range FWHM asymptotic limit with leading constant `3 / π` (correcting the
`6 / π` constant of `\label{thm:resolution}`):
`Δx* / (√ε (c / B) (L / a) √((M - 1)/(M + 1)) √((N - 1)/(N + 1))) → 3 / π`. -/
theorem crossRange_fwhm_leading_const {ι : Type*} {l : Filter ι}
    {M N : ι → ℕ} {ω₀ β B c a R H x₀ y₀c ε : ι → ℝ} {ρ₀ : ι → ℂ}
    (hM : ∀ᶠ i in l, 2 ≤ M i) (hN : ∀ᶠ i in l, 2 ≤ N i)
    (hbw : ∀ᶠ i in l, ω₀ i * β i = 2 * Real.pi * B i)
    (hB : ∀ᶠ i in l, 0 < B i) (hc : ∀ᶠ i in l, 0 < c i) (ha : ∀ᶠ i in l, 0 < a i)
    (hρ : ∀ᶠ i in l, ρ₀ i ≠ 0)
    (hL_pos : ∀ᶠ i in l, 0 < Real.sqrt (R i ^ 2 + H i ^ 2))
    (hgeom : ∀ᶠ i in l, a i / 2 + |x₀ i| + |y₀c i| ≤ Real.sqrt (R i ^ 2 + H i ^ 2) / 2)
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε_le : ∀ᶠ i in l, ε i ≤ 1)
    (hε_lim : Tendsto ε l (𝓝 0))
    (hres_lim : Tendsto (fun i ↦
      (c i * Real.sqrt (R i ^ 2 + H i ^ 2) / (B i * a i ^ 2)) * Real.sqrt (ε i)) l (𝓝 0))
    (hdL_lim : Tendsto (fun i ↦
      (a i / 2 + |x₀ i| + |y₀c i|) / Real.sqrt (R i ^ 2 + H i ^ 2)) l (𝓝 0))
    (hx₀a_lim : Tendsto (fun i ↦ x₀ i / a i) l (𝓝 0)) :
    Tendsto (fun i ↦
      crossRangeFWHM (M i) (ω₀ i) (β i) (c i) (ρ₀ i)
          (linearFlightPos (a i) (R i) (H i) (N i)) (WithLp.toLp 2 ![x₀ i, y₀c i, 0]) (ε i) /
        (Real.sqrt (ε i) * (c i / B i) * (Real.sqrt (R i ^ 2 + H i ^ 2) / a i) *
          Real.sqrt (((M i : ℝ) - 1) / ((M i : ℝ) + 1)) *
          Real.sqrt (((N i : ℝ) - 1) / ((N i : ℝ) + 1)))) l (𝓝 (3 / Real.pi)) := by
  let L : ι → ℝ := fun i ↦ Real.sqrt (R i ^ 2 + H i ^ 2)
  let x := fun i ↦ linearFlightPos (a i) (R i) (H i) (N i)
  let y₀ : ι → EuclideanSpace ℝ (Fin 3) := fun i ↦ WithLp.toLp 2 ![x₀ i, y₀c i, 0]
  let e_x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let κ_x : ι → ℝ := fun i ↦ sliceSensitivity (x i) (y₀ i) e_x
  let A_x : ι → ℝ := fun i ↦ stretchedAlpha (B i) (M i) * (4 / c i ^ 2) * κ_x i
  let V_x : ι → ℝ := fun i ↦ (a i ^ 2 / 12) * (((N i : ℝ) + 1) / ((N i : ℝ) - 1)) + x₀ i ^ 2
  let V_x0 : ι → ℝ := fun i ↦ (a i ^ 2 / 12) * (((N i : ℝ) + 1) / ((N i : ℝ) - 1))
  let target : ι → ℝ := fun i ↦
    Real.sqrt (ε i) * (c i / B i) * (L i / a i) *
      Real.sqrt (((M i : ℝ) - 1) / ((M i : ℝ) + 1)) *
      Real.sqrt (((N i : ℝ) - 1) / ((N i : ℝ) + 1))
  have hcore := crossRange_fwhm_tendsto_core hM hN hbw hB hc ha hρ hL_pos hgeom hε_pos hε_le hε_lim
    hres_lim
  have hκ_ratio : Tendsto (fun i ↦ (L i ^ 2 * κ_x i) / V_x i) l (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (inv_one_add_sq_tendsto_one hdL_lim) (inv_one_sub_sq_tendsto_one hdL_lim) ?_ ?_
    · filter_upwards [hM, hN, ha, hB, hc, hL_pos, hgeom] with i hMi hNi hai hBi hci hLi hgi
      obtain ⟨_, _, _, hκ, _⟩ := crossRange_sliceSensitivity_bounds hMi hNi hai hBi hci hLi hgi
      have hV : 0 < V_x i := by
        have hN1 : (0 : ℝ) < (N i : ℝ) - 1 := by
          have : (1 : ℝ) < N i := by exact_mod_cast (by omega : 1 < N i)
          linarith
        dsimp [V_x]; positivity
      exact (squeeze_ratio_from_inv_bounds hLi hgi hV hκ.1 hκ.2).1
    · filter_upwards [hM, hN, ha, hB, hc, hL_pos, hgeom] with i hMi hNi hai hBi hci hLi hgi
      obtain ⟨_, _, _, hκ, _⟩ := crossRange_sliceSensitivity_bounds hMi hNi hai hBi hci hLi hgi
      have hV : 0 < V_x i := by
        have hN1 : (0 : ℝ) < (N i : ℝ) - 1 := by
          have : (1 : ℝ) < N i := by exact_mod_cast (by omega : 1 < N i)
          linarith
        dsimp [V_x]; positivity
      exact (squeeze_ratio_from_inv_bounds hLi hgi hV hκ.1 hκ.2).2
  have hV_ratio : Tendsto (fun i ↦ V_x i / V_x0 i) l (𝓝 1) := by
    have hxsq : Tendsto (fun i ↦ 12 * (x₀ i / a i) ^ 2) l (𝓝 0) := by
      simpa only [zero_pow two_ne_zero, mul_zero] using
        (tendsto_const_nhds (x := (12 : ℝ))).mul (hx₀a_lim.pow 2)
    have hhi : Tendsto (fun i ↦ 1 + 12 * (x₀ i / a i) ^ 2) l (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hxsq
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [hN, ha] with i hNi hai
      have hN1 : (0 : ℝ) < (N i : ℝ) - 1 := by
        have : (1 : ℝ) < N i := by exact_mod_cast (by omega : 1 < N i)
        linarith
      have hV0 : 0 < V_x0 i := by dsimp [V_x0]; positivity
      dsimp [V_x, V_x0]
      exact (one_le_div hV0).mpr (le_add_of_nonneg_right (sq_nonneg _))
    · filter_upwards [hN, ha] with i hNi hai
      have hN1 : (0 : ℝ) < (N i : ℝ) - 1 := by
        have : (1 : ℝ) < N i := by exact_mod_cast (by omega : 1 < N i)
        linarith
      have hNr : 1 ≤ ((N i : ℝ) + 1) / ((N i : ℝ) - 1) := (one_le_div hN1).mpr (by linarith)
      have hV0_ge : a i ^ 2 / 12 ≤ V_x0 i := by
        dsimp [V_x0]; nlinarith [sq_nonneg (a i)]
      have hV0_pos : 0 < V_x0 i := by dsimp [V_x0]; positivity
      have hx0_le : x₀ i ^ 2 / V_x0 i ≤ 12 * (x₀ i / a i) ^ 2 := by
        rw [div_le_iff₀ hV0_pos]
        calc x₀ i ^ 2 = 12 * (x₀ i / a i) ^ 2 * (a i ^ 2 / 12) := by
              field_simp [hai.ne']
          _ ≤ 12 * (x₀ i / a i) ^ 2 * V_x0 i := by gcongr
      have hsplit : V_x i / V_x0 i = 1 + x₀ i ^ 2 / V_x0 i := by
        dsimp [V_x, V_x0]; field_simp [hV0_pos.ne']
      rw [hsplit]; linarith
  have hden_lim : Tendsto (fun i ↦ Real.sqrt ((L i ^ 2 * κ_x i) / V_x i) *
      Real.sqrt (V_x i / V_x0 i)) l (𝓝 1) := by
    simpa only [one_mul] using (sqrt_tendsto_one hκ_ratio).mul (sqrt_tendsto_one hV_ratio)
  have hscale_lim : Tendsto (fun i ↦ (Real.sqrt (ε i) / Real.sqrt (A_x i)) / target i) l
      (𝓝 (3 / Real.pi)) := by
    have hq : Tendsto (fun i ↦ (3 / Real.pi) /
        (Real.sqrt ((L i ^ 2 * κ_x i) / V_x i) * Real.sqrt (V_x i / V_x0 i))) l
        (𝓝 (3 / Real.pi)) := by
      have hinv : Tendsto (fun i ↦
          (Real.sqrt ((L i ^ 2 * κ_x i) / V_x i) * Real.sqrt (V_x i / V_x0 i))⁻¹) l (𝓝 1) := by
        simpa only [inv_one] using hden_lim.inv₀ one_ne_zero
      simpa only [div_eq_mul_inv, mul_one] using hinv.const_mul (3 / Real.pi)
    refine hq.congr' ?_
    filter_upwards [hM, hN, ha, hB, hc, hL_pos, hgeom, hε_pos] with
      i hMi hNi hai hBi hci hLi hgi hεi
    obtain ⟨_, _, _, _, _, hAi, _, _⟩ :=
      crossRange_sliceSensitivity_bounds hMi hNi hai hBi hci hLi hgi
    have hM1 : (0 : ℝ) < (M i : ℝ) - 1 := by
      have : (1 : ℝ) < M i := by exact_mod_cast (by omega : 1 < M i)
      linarith
    have hN1 : (0 : ℝ) < (N i : ℝ) - 1 := by
      have : (1 : ℝ) < N i := by exact_mod_cast (by omega : 1 < N i)
      linarith
    have hLi' : L i ≠ 0 := hLi.ne'
    have hV0_pos : 0 < V_x0 i := by dsimp [V_x0]; positivity
    have hV_pos : 0 < V_x i := by dsimp [V_x]; positivity
    have hκ_pos : 0 < κ_x i := by
      have hα_pos : 0 < stretchedAlpha (B i) (M i) := stretchedAlpha_pos hBi.ne' hMi
      dsimp only [A_x] at hAi
      exact pos_of_mul_pos_right hAi (by positivity)
    have hεrt_sq : Real.sqrt (ε i) ^ 2 = ε i := Real.sq_sqrt hεi.le
    have hMrt_sq : Real.sqrt (((M i : ℝ) - 1) / ((M i : ℝ) + 1)) ^ 2 =
        ((M i : ℝ) - 1) / ((M i : ℝ) + 1) := Real.sq_sqrt (by positivity)
    have hNrt_sq : Real.sqrt (((N i : ℝ) - 1) / ((N i : ℝ) + 1)) ^ 2 =
        ((N i : ℝ) - 1) / ((N i : ℝ) + 1) := Real.sq_sqrt (by positivity)
    have hκrt_sq : Real.sqrt ((L i ^ 2 * κ_x i) / V_x i) ^ 2 = (L i ^ 2 * κ_x i) / V_x i :=
      Real.sq_sqrt (by positivity)
    have hVrt_sq : Real.sqrt (V_x i / V_x0 i) ^ 2 = V_x i / V_x0 i :=
      Real.sq_sqrt (by positivity)
    have hArt_sq : Real.sqrt (A_x i) ^ 2 = A_x i := Real.sq_sqrt hAi.le
    have hprod_sq : A_x i * (target i ^ 2 / ε i) =
        (Real.pi / 3) ^ 2 * ((L i ^ 2 * κ_x i) / V_x i * (V_x i / V_x0 i)) := by
      dsimp only [A_x, target, V_x0]
      rw [stretchedAlpha_def, mul_pow, mul_pow, mul_pow, mul_pow, hεrt_sq, hMrt_sq, hNrt_sq]
      field_simp [hBi.ne', hci.ne', hai.ne', hLi', hM1.ne', hN1.ne', hV_pos.ne', hεi.ne']
      ring
    have hsqrt_eq : Real.sqrt (A_x i) * (target i / Real.sqrt (ε i)) =
        (Real.pi / 3) * (Real.sqrt ((L i ^ 2 * κ_x i) / V_x i) * Real.sqrt (V_x i / V_x0 i)) := by
      have hL1 : (Real.sqrt (A_x i) * (target i / Real.sqrt (ε i))) ^ 2 =
          A_x i * (target i ^ 2 / ε i) := by
        rw [mul_pow, div_pow, hArt_sq, hεrt_sq]
      have hR1 : ((Real.pi / 3) * (Real.sqrt ((L i ^ 2 * κ_x i) / V_x i) *
          Real.sqrt (V_x i / V_x0 i))) ^ 2 =
          (Real.pi / 3) ^ 2 * ((L i ^ 2 * κ_x i) / V_x i * (V_x i / V_x0 i)) := by
        rw [mul_pow, mul_pow, hκrt_sq, hVrt_sq]
      have h1 : (Real.sqrt (A_x i) * (target i / Real.sqrt (ε i))) ^ 2 =
          ((Real.pi / 3) * (Real.sqrt ((L i ^ 2 * κ_x i) / V_x i) *
            Real.sqrt (V_x i / V_x0 i))) ^ 2 := by
        rw [hL1, hR1, hprod_sq]
      have hpos1 : 0 ≤ Real.sqrt (A_x i) * (target i / Real.sqrt (ε i)) := by
        dsimp [target]; positivity
      have hpos2 : 0 ≤ (Real.pi / 3) *
          (Real.sqrt ((L i ^ 2 * κ_x i) / V_x i) * Real.sqrt (V_x i / V_x0 i)) := by positivity
      exact (sq_eq_sq₀ hpos1 hpos2).mp h1
    have hden_ne : Real.sqrt ((L i ^ 2 * κ_x i) / V_x i) * Real.sqrt (V_x i / V_x0 i) ≠ 0 :=
      mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' (Real.sqrt_pos.mpr (by positivity)).ne'
    have htar_ne : target i ≠ 0 := by
      dsimp [target]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr hεi).ne'
        (div_ne_zero hci.ne' hBi.ne')) (div_ne_zero hLi' hai.ne'))
        (Real.sqrt_pos.mpr (by positivity)).ne') (Real.sqrt_pos.mpr (by positivity)).ne'
    have hArt_ne : Real.sqrt (A_x i) ≠ 0 := (Real.sqrt_pos.mpr hAi).ne'
    have hεrt_ne : Real.sqrt (ε i) ≠ 0 := (Real.sqrt_pos.mpr hεi).ne'
    have hpi_ne : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    calc (3 / Real.pi) / (Real.sqrt ((L i ^ 2 * κ_x i) / V_x i) * Real.sqrt (V_x i / V_x0 i))
        = 1 / ((Real.pi / 3) *
            (Real.sqrt ((L i ^ 2 * κ_x i) / V_x i) * Real.sqrt (V_x i / V_x0 i))) := by
          field_simp [hpi_ne, hden_ne]
      _ = 1 / (Real.sqrt (A_x i) * (target i / Real.sqrt (ε i))) := by rw [← hsqrt_eq]
      _ = (Real.sqrt (ε i) / Real.sqrt (A_x i)) / target i := by
          field_simp [hArt_ne, hεrt_ne, htar_ne]
  have hprod : Tendsto (fun i ↦
      (crossRangeFWHM (M i) (ω₀ i) (β i) (c i) (ρ₀ i) (x i) (y₀ i) (ε i) /
          (Real.sqrt (ε i) / Real.sqrt (A_x i))) *
        ((Real.sqrt (ε i) / Real.sqrt (A_x i)) / target i)) l (𝓝 (3 / Real.pi)) := by
    simpa only [one_mul] using hcore.mul hscale_lim
  refine hprod.congr' ?_
  filter_upwards [hM, hN, ha, hB, hc, hL_pos, hgeom, hε_pos] with
    i hMi hNi hai hBi hci hLi hgi hεi
  obtain ⟨_, _, _, _, _, hAi, _, _⟩ :=
    crossRange_sliceSensitivity_bounds hMi hNi hai hBi hci hLi hgi
  have hArt : Real.sqrt (A_x i) ≠ 0 := (Real.sqrt_pos.mpr hAi).ne'
  have hεrt : Real.sqrt (ε i) ≠ 0 := (Real.sqrt_pos.mpr hεi).ne'
  have hsub_ne : Real.sqrt (ε i) / Real.sqrt (A_x i) ≠ 0 := div_ne_zero hεrt hArt
  rw [← mul_div_assoc, div_mul_cancel₀ _ hsub_ne]

/-- Fixed-geometry `ε → 0⁺` asymptotic limit for `crossRangeFWHM / √ε`. -/
theorem crossRange_fwhm_tendsto_ratio {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N)
    (ω₀ β B c a R H x₀ y₀c : ℝ) (hbw : ω₀ * β = 2 * Real.pi * B) (hB : 0 < B) (hc : 0 < c)
    (ha : 0 < a) {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0)
    (hL_pos : 0 < Real.sqrt (R ^ 2 + H ^ 2))
    (hgeom : a / 2 + |x₀| + |y₀c| ≤ Real.sqrt (R ^ 2 + H ^ 2) / 2) :
    let x := linearFlightPos a R H N
    let y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x₀, y₀c, 0]
    let e_x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let A_x := stretchedAlpha B M * (4 / c ^ 2) * sliceSensitivity x y₀ e_x
    Tendsto (fun ε : ℝ ↦ crossRangeFWHM M ω₀ β c ρ₀ x y₀ ε / Real.sqrt ε) (𝓝[>] 0)
      (𝓝 (1 / Real.sqrt A_x)) := by
  intro x y₀ e_x A_x
  have hN_pos : 0 < N := lt_of_lt_of_le (by omega) hN
  obtain ⟨hx_neq, _, _, _, _, hA_pos, _, _⟩ :=
    crossRange_sliceSensitivity_bounds hM hN ha hB hc hL_pos hgeom
  simpa only [crossRangeFWHM_def] using
    sliceFWHM_tendsto_ratio hN_pos hM ω₀ β B c hbw hc hρ₀ x y₀ e_x eX_norm hx_neq hA_pos

/-- Fixed-geometry `ε → 0⁺` asymptotic rate `crossRangeFWHM = O(√ε (c / B) (L / a))`. -/
theorem crossRange_fwhm_isBigO_nhdsWithin {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N)
    (ω₀ β B c a R H x₀ y₀c : ℝ) (hbw : ω₀ * β = 2 * Real.pi * B) (hB : 0 < B) (hc : 0 < c)
    (ha : 0 < a) {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0)
    (hL_pos : 0 < Real.sqrt (R ^ 2 + H ^ 2))
    (hgeom : a / 2 + |x₀| + |y₀c| ≤ Real.sqrt (R ^ 2 + H ^ 2) / 2) :
    (fun ε : ℝ ↦ crossRangeFWHM M ω₀ β c ρ₀ (linearFlightPos a R H N)
      (WithLp.toLp 2 ![x₀, y₀c, 0]) ε) =O[𝓝[>] 0]
      (fun ε : ℝ ↦ Real.sqrt ε * (c / B) * (Real.sqrt (R ^ 2 + H ^ 2) / a)) := by
  have hε_lim : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id.tendsto
  have hrt_lim : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  exact crossRange_fwhm_isBigO (l := 𝓝[>] (0 : ℝ))
    (Eventually.of_forall fun _ ↦ hM) (Eventually.of_forall fun _ ↦ hN)
    (Eventually.of_forall fun _ ↦ hbw) (Eventually.of_forall fun _ ↦ hB)
    (Eventually.of_forall fun _ ↦ hc) (Eventually.of_forall fun _ ↦ ha)
    (Eventually.of_forall fun _ ↦ hρ₀) (Eventually.of_forall fun _ ↦ hL_pos)
    (Eventually.of_forall fun _ ↦ hgeom) eventually_mem_nhdsWithin
    (hε_lim (Iic_mem_nhds zero_lt_one)) hε_lim
    (by simpa only [mul_zero] using tendsto_const_nhds.mul hrt_lim)

end CrossRangeResolution

/-! ### Section 2: Range resolution analysis -/

section RangeResolution

/-- Non-asymptotic bounds on range directional sensitivity `κ_y`, curvature `A_y`, step scale
`s_max = √(2 / A_y) ≤ 2 (c / B) (L / R)`, and dimensionless parameter `u₂ ≤ 2 (L / R)` along
`linearFlightPos a R H N`. -/
theorem range_sliceSensitivity_bounds {a R H x₀ y₀c B c : ℝ} {M N : ℕ}
    (hM : 2 ≤ M) (hN : 2 ≤ N) (ha : 0 ≤ a) (hR : 0 < R) (hB : 0 < B) (hc : 0 < c)
    (hy₀ : |y₀c| ≤ R / 2) :
    let L := Real.sqrt (R ^ 2 + H ^ 2)
    let x := linearFlightPos a R H N
    let y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x₀, y₀c, 0]
    let e_y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    let d := a / 2 + |x₀| + |y₀c|
    let κ_y := sliceSensitivity x y₀ e_y
    let A_y := stretchedAlpha B M * (4 / c ^ 2) * κ_y
    0 < L → d ≤ L / 2 →
      (∀ n : Fin N, x n ≠ y₀) ∧
      (∀ n : Fin N, L / 2 ≤ ‖x n - y₀‖) ∧
      (∀ n : Fin N, |@inner ℝ _ _ (x n - y₀) e_y| / ‖x n - y₀‖ ≤ 1) ∧
      ((R - y₀c) ^ 2 / (L + d) ^ 2 ≤ κ_y ∧ κ_y ≤ (R - y₀c) ^ 2 / (L - d) ^ 2) ∧
      (1 / 9) * (R / L) ^ 2 ≤ κ_y ∧
      0 < A_y ∧
      Real.sqrt (2 / A_y) ≤ 2 * (c / B) * (L / R) ∧
      B * Real.sqrt (2 / A_y) * 1 / c ≤ 2 * (L / R) := by
  intro L x y₀ e_y d κ_y A_y hL hd
  have hN_pos : 0 < N := lt_of_lt_of_le (by omega) hN
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  obtain ⟨hdev, hdist⟩ := linearFlightPos_dist_bounds (R := R) (H := H) (x₀ := x₀) (y₀c := y₀c)
    hN ha
  have hr_min : ∀ n : Fin N, L / 2 ≤ ‖x n - y₀‖ := fun n ↦ (hdist hd n).1
  have hx_neq : ∀ n : Fin N, x n ≠ y₀ := fun n heq ↦ by
    have h0 : ‖x n - y₀‖ = 0 := by simp [heq]
    linarith [hr_min n]
  have hinner : ∀ n : Fin N, @inner ℝ _ _ (x n - y₀) e_y = R - y₀c := fun n ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    dsimp only [x, y₀, e_y]
    simp only [PiLp.sub_apply, linearFlightPos_x, linearFlightPos_y, linearFlightPos_z,
      star_trivial]
    simp
  have hμ : ∀ n : Fin N, |@inner ℝ _ _ (x n - y₀) e_y| / ‖x n - y₀‖ ≤ 1 := fun n ↦ by
    have hrn : 0 < ‖x n - y₀‖ := lt_of_lt_of_le (by linarith) (hr_min n)
    rw [div_le_one hrn]
    calc |@inner ℝ _ _ (x n - y₀) e_y| ≤ ‖x n - y₀‖ * ‖e_y‖ := abs_real_inner_le_norm (x n - y₀) e_y
      _ = ‖x n - y₀‖ := by rw [show e_y = WithLp.toLp 2 ![0, 1, 0] from rfl, eY_norm, mul_one]
  have hLpd_pos : 0 < L + d := by dsimp [d]; positivity
  have hLmd_pos : 0 < L - d := by linarith
  have hdev_n : ∀ n : Fin N, L - d ≤ ‖x n - y₀‖ ∧ ‖x n - y₀‖ ≤ L + d := fun n ↦ by
    dsimp only [d, x, y₀]; rw [show L = Real.sqrt (R ^ 2 + H ^ 2) from rfl]
    obtain ⟨h1, h2⟩ := abs_le.mp (hdev n)
    exact ⟨by linarith, by linarith⟩
  have hκ_bounds : (R - y₀c) ^ 2 / (L + d) ^ 2 ≤ κ_y ∧ κ_y ≤ (R - y₀c) ^ 2 / (L - d) ^ 2 := by
    have hpt_lo : ∀ n : Fin N, (R - y₀c) ^ 2 / (L + d) ^ 2 ≤
        (@inner ℝ _ _ (x n - y₀) e_y / ‖x n - y₀‖) ^ 2 := fun n ↦ by
      rw [hinner n, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _)
        (sq_pos_of_pos (lt_of_lt_of_le (by linarith) (hr_min n)))
        (pow_le_pow_left₀ (norm_nonneg _) (hdev_n n).2 2)
    have hpt_hi : ∀ n : Fin N, (@inner ℝ _ _ (x n - y₀) e_y / ‖x n - y₀‖) ^ 2 ≤
        (R - y₀c) ^ 2 / (L - d) ^ 2 := fun n ↦ by
      rw [hinner n, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hLmd_pos)
        (pow_le_pow_left₀ hLmd_pos.le (hdev_n n).1 2)
    constructor
    · calc (R - y₀c) ^ 2 / (L + d) ^ 2
          = (1 / (N : ℝ)) * ∑ _n : Fin N, (R - y₀c) ^ 2 / (L + d) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hN_real.ne']
        _ ≤ κ_y := by
            dsimp only [κ_y]; rw [sliceSensitivity_def]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hpt_lo n) (by positivity)
    · calc κ_y = (1 / (N : ℝ)) * ∑ n : Fin N, (@inner ℝ _ _ (x n - y₀) e_y / ‖x n - y₀‖) ^ 2 := by
            dsimp only [κ_y]; rw [sliceSensitivity_def]
        _ ≤ (1 / (N : ℝ)) * ∑ _n : Fin N, (R - y₀c) ^ 2 / (L - d) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hpt_hi n) (by positivity)
        _ = (R - y₀c) ^ 2 / (L - d) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hN_real.ne']
  have hRy : R / 2 ≤ R - y₀c := by linarith [(abs_le.mp hy₀).2]
  have hκ_ninth : (1 / 9) * (R / L) ^ 2 ≤ κ_y := by
    have hLpd_le : L + d ≤ (3 / 2) * L := by linarith
    calc (1 / 9) * (R / L) ^ 2 = (R / 2) ^ 2 / ((3 / 2) * L) ^ 2 := by ring
      _ ≤ (R - y₀c) ^ 2 / (L + d) ^ 2 :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hRy 2)
            (sq_pos_of_pos hLpd_pos) (pow_le_pow_left₀ hLpd_pos.le hLpd_le 2)
      _ ≤ κ_y := hκ_bounds.1
  have hα_ge : Real.pi ^ 2 * B ^ 2 / 3 ≤ stretchedAlpha B M := stretchedAlpha_ge_third B hM
  have hα_nn : 0 ≤ stretchedAlpha B M := (by positivity : 0 ≤ Real.pi ^ 2 * B ^ 2 / 3).trans hα_ge
  have hA_low_pi : (4 * Real.pi ^ 2 / 27) * (B * R / (c * L)) ^ 2 ≤ A_y := by
    dsimp only [A_y]
    calc (4 * Real.pi ^ 2 / 27) * (B * R / (c * L)) ^ 2
        = (Real.pi ^ 2 * B ^ 2 / 3) * (4 / c ^ 2) * ((1 / 9) * (R / L) ^ 2) := by ring
      _ ≤ stretchedAlpha B M * (4 / c ^ 2) * κ_y := by gcongr
  have hA_pos : 0 < A_y := lt_of_lt_of_le (by positivity) hA_low_pi
  have hs_max_le : Real.sqrt (2 / A_y) ≤ 2 * (c / B) * (L / R) := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hA_ge : (4 / 3) * (B * R / (c * L)) ^ 2 ≤ A_y := by
      calc (4 / 3) * (B * R / (c * L)) ^ 2 = (4 * 3 ^ 2 / 27) * (B * R / (c * L)) ^ 2 := by ring
        _ ≤ (4 * Real.pi ^ 2 / 27) * (B * R / (c * L)) ^ 2 := by gcongr
        _ ≤ A_y := hA_low_pi
    have h2div : 2 / A_y ≤ (2 * (c / B) * (L / R)) ^ 2 := by
      have hsq : 2 / A_y ≤ (3 / 2) * (c * L / (B * R)) ^ 2 := by
        rw [div_le_iff₀ hA_pos]
        calc (2 : ℝ) = (3 / 2) * (c * L / (B * R)) ^ 2 * ((4 / 3) * (B * R / (c * L)) ^ 2) := by
              field_simp [hB.ne', hR.ne', hc.ne', hL.ne']; ring
          _ ≤ (3 / 2) * (c * L / (B * R)) ^ 2 * A_y := by gcongr
      calc 2 / A_y ≤ (3 / 2) * (c * L / (B * R)) ^ 2 := hsq
        _ ≤ 4 * (c * L / (B * R)) ^ 2 := by nlinarith [sq_nonneg (c * L / (B * R))]
        _ = (2 * (c / B) * (L / R)) ^ 2 := by ring
    exact Real.sqrt_le_iff.mpr ⟨by positivity, h2div⟩
  have hu₂_le : B * Real.sqrt (2 / A_y) * 1 / c ≤ 2 * (L / R) := by
    calc B * Real.sqrt (2 / A_y) * 1 / c ≤ B * (2 * (c / B) * (L / R)) * 1 / c := by gcongr
      _ = 2 * (L / R) := by field_simp [hB.ne', hc.ne']
  exact ⟨hx_neq, hr_min, hμ, hκ_bounds, hκ_ninth, hA_pos, hs_max_le, hu₂_le⟩

/-- Non-asymptotic specification and two-sided bounds for `rangeFWHM` along
`linearFlightPos a R H N`. -/
theorem range_fwhm_spec {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N)
    (ω₀ β B c a R H x₀ y₀c : ℝ) (hbw : ω₀ * β = 2 * Real.pi * B) (hB : 0 < B) (hc : 0 < c)
    (ha : 0 ≤ a) (hR : 0 < R) (hy₀ : |y₀c| ≤ R / 2) {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hL_pos : 0 < Real.sqrt (R ^ 2 + H ^ 2))
    (hgeom : a / 2 + |x₀| + |y₀c| ≤ Real.sqrt (R ^ 2 + H ^ 2) / 2)
    (hstep : 2 * (c / B) * (Real.sqrt (R ^ 2 + H ^ 2) / R) * Real.sqrt ε ≤
      Real.sqrt (R ^ 2 + H ^ 2) / 4)
    (herr :
      let L := Real.sqrt (R ^ 2 + H ^ 2)
      let x := linearFlightPos a R H N
      let y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x₀, y₀c, 0]
      let e_y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
      let A := stretchedAlpha B M * (4 / c ^ 2) * sliceSensitivity x y₀ e_y
      sliceErrorBound B c M (L / 2) 1 (Real.sqrt (2 / A)) ε + 2 * ε < 1) :
    let L := Real.sqrt (R ^ 2 + H ^ 2)
    let x := linearFlightPos a R H N
    let y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x₀, y₀c, 0]
    let e_y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    let A := stretchedAlpha B M * (4 / c ^ 2) * sliceSensitivity x y₀ e_y
    let err := sliceErrorBound B c M (L / 2) 1 (Real.sqrt (2 / A)) ε + 2 * ε
    let Δy := rangeFWHM M ω₀ β c ρ₀ x y₀ ε
    0 < Δy ∧ (∀ n : Fin N, x n ≠ y₀ + Δy • e_y) ∧
      Real.sqrt ((1 - err) / A) * Real.sqrt ε ≤ Δy ∧
      Δy ≤ Real.sqrt ((1 + err) / A) * Real.sqrt ε ∧
      1 / fullFunctionalF N M ‖ρ₀‖ ε
        (fun n ↦ ‖x n - y₀‖ ^ 2 / ‖x n - (y₀ + Δy • e_y)‖ ^ 2) (equispacedFreqs ω₀ β M)
        (fun n ↦ 2 * (‖x n - (y₀ + Δy • e_y)‖ - ‖x n - y₀‖) / c) = ‖ρ₀‖ / 2 := by
  intro L x y₀ e_y A err Δy
  have hN_pos : 0 < N := lt_of_lt_of_le (by omega) hN
  obtain ⟨hx_neq, hr_min, hμ, _, _, hA_pos, hs_max_le, _⟩ :=
    range_sliceSensitivity_bounds hM hN ha hR hB hc hy₀ hL_pos hgeom
  have hA_sq : A * Real.sqrt (2 / A) ^ 2 = 2 := by
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ 2 hA_pos.ne']
  have herr' : sliceErrorBound B c M (L / 2) 1 (Real.sqrt (2 / A)) ε +
      A * Real.sqrt (2 / A) ^ 2 * ε < 1 := by
    rw [hA_sq]; exact herr
  have hstep' : Real.sqrt (2 / A) * Real.sqrt ε ≤ (L / 2) / 2 :=
    (mul_le_mul_of_nonneg_right hs_max_le (Real.sqrt_nonneg ε)).trans
      (hstep.trans_eq (by ring))
  have hspec := sliceFWHM_spec hN_pos hM ω₀ β B c hbw hc hρ₀ x y₀ e_y eY_norm hx_neq
    (by positivity : 0 < L / 2) hr_min zero_le_one hμ
    hε_pos hε_le hA_pos hstep' herr'
  dsimp only [A] at hA_sq
  dsimp only at hspec
  rw [hA_sq] at hspec
  dsimp only [Δy, err, A, e_y]
  simpa only [rangeFWHM_def] using hspec

/-- Core filter-level convergence of `rangeFWHM / (√ε / √A_y)` to `1` along
`linearFlightPos`. -/
theorem range_fwhm_tendsto_core {ι : Type*} {l : Filter ι}
    {M N : ι → ℕ} {ω₀ β B c a R H x₀ y₀c ε : ι → ℝ} {ρ₀ : ι → ℂ}
    (hM : ∀ᶠ i in l, 2 ≤ M i) (hN : ∀ᶠ i in l, 2 ≤ N i)
    (hbw : ∀ᶠ i in l, ω₀ i * β i = 2 * Real.pi * B i)
    (hB : ∀ᶠ i in l, 0 < B i) (hc : ∀ᶠ i in l, 0 < c i) (ha : ∀ᶠ i in l, 0 ≤ a i)
    (hR : ∀ᶠ i in l, 0 < R i) (hy₀ : ∀ᶠ i in l, |y₀c i| ≤ R i / 2)
    (hρ : ∀ᶠ i in l, ρ₀ i ≠ 0)
    (hL_pos : ∀ᶠ i in l, 0 < Real.sqrt (R i ^ 2 + H i ^ 2))
    (hgeom : ∀ᶠ i in l, a i / 2 + |x₀ i| + |y₀c i| ≤ Real.sqrt (R i ^ 2 + H i ^ 2) / 2)
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε_le : ∀ᶠ i in l, ε i ≤ 1)
    (hLook_lim : Tendsto (fun i ↦
      (Real.sqrt (R i ^ 2 + H i ^ 2) / R i) ^ 4 * ε i) l (𝓝 0))
    (hres_lim : Tendsto (fun i ↦
      (c i * Real.sqrt (R i ^ 2 + H i ^ 2) ^ 2 / (B i * R i ^ 3)) * Real.sqrt (ε i)) l (𝓝 0)) :
    let x : ∀ i, Fin (N i) → EuclideanSpace ℝ (Fin 3) := fun i ↦
      linearFlightPos (a i) (R i) (H i) (N i)
    let y₀ : ι → EuclideanSpace ℝ (Fin 3) := fun i ↦ WithLp.toLp 2 ![x₀ i, y₀c i, 0]
    let e_y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    let A_y : ι → ℝ := fun i ↦
      stretchedAlpha (B i) (M i) * (4 / c i ^ 2) * sliceSensitivity (x i) (y₀ i) e_y
    Tendsto (fun i ↦ rangeFWHM (M i) (ω₀ i) (β i) (c i) (ρ₀ i) (x i) (y₀ i) (ε i) /
      (Real.sqrt (ε i) / Real.sqrt (A_y i))) l (𝓝 1) := by
  intro x y₀ e_y A_y
  let L : ι → ℝ := fun i ↦ Real.sqrt (R i ^ 2 + H i ^ 2)
  let x_raw : ι → ℕ → EuclideanSpace ℝ (Fin 3) := fun i n ↦
    WithLp.toLp 2 ![-a i / 2 + a i * (n : ℝ) / ((N i : ℝ) - 1), R i, H i]
  have hx_eq : ∀ i, (fun n : Fin (N i) ↦ x_raw i n) = x i := fun i ↦ by
    ext n; simp [x_raw, x, linearFlightPos_def]
  have hR_le_L : ∀ᶠ i in l, R i ≤ L i := by
    filter_upwards [hR] with i hRi
    rw [← Real.sqrt_sq hRi.le]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg (H i)))
  have hone_le_ratio : ∀ᶠ i in l, 1 ≤ L i / R i := by
    filter_upwards [hR, hR_le_L] with i hRi hRLi
    exact (one_le_div hRi).mpr hRLi
  have hε_lim : Tendsto ε l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLook_lim ?_ ?_
    · filter_upwards [hε_pos] with i hεi; exact hεi.le
    · filter_upwards [hone_le_ratio, hε_pos] with i h1 hεi
      have hpow : 1 ≤ (L i / R i) ^ 4 := one_le_pow₀ h1
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow hεi.le
  have hbounds : ∀ᶠ i in l,
      (∀ n : Fin (N i), x i n ≠ y₀ i) ∧
      (∀ n : Fin (N i), L i / 2 ≤ ‖x i n - y₀ i‖) ∧
      (∀ n : Fin (N i), |@inner ℝ _ _ (x i n - y₀ i) e_y| / ‖x i n - y₀ i‖ ≤ 1) ∧
      0 < A_y i ∧
      Real.sqrt (2 / A_y i) ≤ 2 * (c i / B i) * (L i / R i) ∧
      B i * Real.sqrt (2 / A_y i) * 1 / c i ≤ 2 * (L i / R i) := by
    filter_upwards [hM, hN, ha, hR, hB, hc, hy₀, hL_pos, hgeom] with
      i hMi hNi hai hRi hBi hci hy₀i hLi hgi
    obtain ⟨h1, h2, h3, _, _, h6, h7, h8⟩ :=
      range_sliceSensitivity_bounds hMi hNi hai hRi hBi hci hy₀i hLi hgi
    exact ⟨h1, h2, h3, h6, h7, h8⟩
  have hres_u₁ : Tendsto (fun i ↦
      (2 * (c i / B i) * (L i / R i)) * Real.sqrt (ε i) / (L i / 2)) l (𝓝 0) := by
    have hup : Tendsto (fun i ↦
        4 * ((c i * L i ^ 2 / (B i * R i ^ 3)) * Real.sqrt (ε i))) l (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (4 : ℝ))).mul hres_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hR, hB, hc, hL_pos, hε_pos] with i hRi hBi hci hLi hεi; positivity
    · filter_upwards [hR, hB, hc, hL_pos, hR_le_L, hε_pos] with i hRi hBi hci hLi hRLi hεi
      have hLi' : L i ≠ 0 := hLi.ne'
      have h1 : (2 * (c i / B i) * (L i / R i)) * Real.sqrt (ε i) / (L i / 2) =
          4 * (c i / (B i * R i)) * Real.sqrt (ε i) := by
        field_simp [hBi.ne', hRi.ne', hLi']; ring
      rw [h1]
      have hle : c i / (B i * R i) ≤ c i * L i ^ 2 / (B i * R i ^ 3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq : R i ^ 2 ≤ L i ^ 2 := pow_le_pow_left₀ hRi.le hRLi 2
        calc c i * (B i * R i ^ 3) = c i * (B i * R i) * R i ^ 2 := by ring
          _ ≤ c i * (B i * R i) * L i ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = c i * L i ^ 2 * (B i * R i) := by ring
      calc 4 * (c i / (B i * R i)) * Real.sqrt (ε i)
          ≤ 4 * (c i * L i ^ 2 / (B i * R i ^ 3)) * Real.sqrt (ε i) := by gcongr
        _ = 4 * ((c i * L i ^ 2 / (B i * R i ^ 3)) * Real.sqrt (ε i)) := by ring
  have hres_u₃ : Tendsto (fun i ↦
      B i * (8 / (3 * c i * (L i / 2))) * (2 * (c i / B i) * (L i / R i)) ^ 2 *
        Real.sqrt (ε i)) l (𝓝 0) := by
    have hup : Tendsto (fun i ↦
        (64 / 3 : ℝ) * ((c i * L i ^ 2 / (B i * R i ^ 3)) * Real.sqrt (ε i))) l (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (64 / 3 : ℝ))).mul hres_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hR, hB, hc, hL_pos, hε_pos] with i hRi hBi hci hLi hεi; positivity
    · filter_upwards [hR, hB, hc, hL_pos, hR_le_L, hε_pos] with i hRi hBi hci hLi hRLi hεi
      have hLi' : L i ≠ 0 := hLi.ne'
      have h1 : B i * (8 / (3 * c i * (L i / 2))) * (2 * (c i / B i) * (L i / R i)) ^ 2 *
            Real.sqrt (ε i) =
          (64 / 3 : ℝ) * (c i * L i / (B i * R i ^ 2)) * Real.sqrt (ε i) := by
        field_simp [hBi.ne', hci.ne', hRi.ne', hLi']; ring
      rw [h1]
      have hle : c i * L i / (B i * R i ^ 2) ≤ c i * L i ^ 2 / (B i * R i ^ 3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc c i * L i * (B i * R i ^ 3) = c i * L i * (B i * R i ^ 2) * R i := by ring
          _ ≤ c i * L i * (B i * R i ^ 2) * L i := mul_le_mul_of_nonneg_left hRLi (by positivity)
          _ = c i * L i ^ 2 * (B i * R i ^ 2) := by ring
      calc (64 / 3 : ℝ) * (c i * L i / (B i * R i ^ 2)) * Real.sqrt (ε i)
          ≤ (64 / 3 : ℝ) * (c i * L i ^ 2 / (B i * R i ^ 3)) * Real.sqrt (ε i) := by gcongr
        _ = (64 / 3 : ℝ) * ((c i * L i ^ 2 / (B i * R i ^ 3)) * Real.sqrt (ε i)) := by ring
  have hu₂₁_lim : Tendsto (fun i ↦
      (2 * (L i / R i)) ^ 2 * ((2 * (c i / B i) * (L i / R i)) * Real.sqrt (ε i) / (L i / 2))) l
      (𝓝 0) := by
    have hup : Tendsto (fun i ↦
        16 * ((c i * L i ^ 2 / (B i * R i ^ 3)) * Real.sqrt (ε i))) l (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (16 : ℝ))).mul hres_lim
    refine hup.congr' ?_
    filter_upwards [hR, hB, hc, hL_pos] with i hRi hBi hci hLi
    have hLi' : L i ≠ 0 := hLi.ne'
    field_simp [hRi.ne', hBi.ne', hci.ne', hLi']; ring
  have hu₂₃_lim : Tendsto (fun i ↦
      (2 * (L i / R i)) * (B i * (8 / (3 * c i * (L i / 2))) *
        (2 * (c i / B i) * (L i / R i)) ^ 2 * Real.sqrt (ε i))) l (𝓝 0) := by
    have hup : Tendsto (fun i ↦
        (128 / 3 : ℝ) * ((c i * L i ^ 2 / (B i * R i ^ 3)) * Real.sqrt (ε i))) l (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (128 / 3 : ℝ))).mul hres_lim
    refine hup.congr' ?_
    filter_upwards [hR, hB, hc, hL_pos] with i hRi hBi hci hLi
    have hLi' : L i ≠ 0 := hLi.ne'
    field_simp [hRi.ne', hBi.ne', hci.ne', hLi']; ring
  have hu₂ε_lim : Tendsto (fun i ↦ (2 * (L i / R i)) ^ 4 * ε i) l (𝓝 0) := by
    have hup : Tendsto (fun i ↦ 16 * ((L i / R i) ^ 4 * ε i)) l (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (16 : ℝ))).mul hLook_lim
    refine hup.congr' ?_
    exact Eventually.of_forall fun i ↦ by ring
  have herr_lim : Tendsto (fun i ↦
      sliceErrorBound (B i) (c i) (M i) (L i / 2) 1 (Real.sqrt (2 / A_y i)) (ε i) +
        A_y i * (Real.sqrt (2 / A_y i)) ^ 2 * ε i) l (𝓝 0) := by
    have hdom := sliceErrorBound_tendsto_zero_of_dominators
      (μ_max := fun _ ↦ 1)
      (s_max := fun i ↦ Real.sqrt (2 / A_y i))
      (s_up := fun i ↦ 2 * (c i / B i) * (L i / R i)) (u₂_up := fun i ↦ 2 * (L i / R i))
      hM hB hc (by filter_upwards [hL_pos] with i hLi; positivity)
      (Eventually.of_forall fun _ ↦ zero_le_one)
      (by filter_upwards [hbounds] with i ⟨_, _, _, hAi, _, _⟩; positivity)
      (by filter_upwards [hbounds] with i ⟨_, _, _, _, hs, _⟩; exact hs)
      (by filter_upwards [hB, hbounds] with i hBi ⟨_, _, _, _, _, hu₂⟩
          rw [abs_of_pos hBi]; exact hu₂)
      hε_pos hε_lim hres_u₁ hres_u₃ hu₂₁_lim hu₂₃_lim hu₂ε_lim
    refine hdom.congr' ?_
    filter_upwards [hbounds] with i ⟨_, _, _, hAi, _, _⟩
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ 2 hAi.ne']
  have hstep_ev : ∀ᶠ i in l, Real.sqrt (2 / A_y i) * Real.sqrt (ε i) ≤ (L i / 2) / 2 := by
    have hdiv : Tendsto (fun i ↦
        Real.sqrt (2 / A_y i) * Real.sqrt (ε i) / (L i / 2)) l (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hres_u₁ ?_ ?_
      · filter_upwards [hL_pos, hε_pos] with i hLi hεi; positivity
      · filter_upwards [hL_pos, hbounds, hε_pos] with i hLi ⟨_, _, _, _, hs, _⟩ hεi; gcongr
    filter_upwards [hdiv (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), hL_pos] with i hi hLi
    exact (div_le_iff₀ (by positivity : 0 < L i / 2)).mp hi |>.trans_eq (by ring)
  have hmain := (sliceFWHM_tendsto_of_bounds (l := l) (M := M) (N := N) (ω₀ := ω₀) (β := β)
    (B := B) (c := c) (ρ₀ := ρ₀) (x := x_raw) (y₀ := y₀) (e := fun _ ↦ e_y)
    (r_min := fun i ↦ L i / 2) (μ_max := fun _ ↦ 1) (ε := ε)
    (by filter_upwards [hN] with i hNi; omega) hM hbw hc hρ
    (Eventually.of_forall fun _ ↦ eY_norm)
    (by filter_upwards [hbounds] with i ⟨h1, _⟩ n
        have hxi : x_raw i n = x i n := congr_fun (hx_eq i) n
        rw [hxi]; exact h1 n)
    (by filter_upwards [hL_pos] with i hLi; positivity)
    (by filter_upwards [hbounds] with i ⟨_, h2, _⟩ n
        have hxi : x_raw i n = x i n := congr_fun (hx_eq i) n
        rw [hxi]; exact h2 n)
    (Eventually.of_forall fun _ ↦ zero_le_one)
    (by filter_upwards [hbounds] with i ⟨_, _, h3, _⟩ n
        have hxi : x_raw i n = x i n := congr_fun (hx_eq i) n
        rw [hxi]; exact h3 n)
    hε_pos hε_le
    (by filter_upwards [hbounds] with i ⟨_, _, _, h4, _⟩; simpa only [hx_eq i] using h4)
    (by filter_upwards [hstep_ev] with i hi; simpa only [hx_eq i] using hi)
    (by refine herr_lim.congr' ?_
        exact Eventually.of_forall fun i ↦ by simp only [hx_eq i, A_y])).2
  refine hmain.congr' ?_
  exact Eventually.of_forall fun i ↦ by simp only [rangeFWHM_def, hx_eq i, e_y, A_y]

/-- Range FWHM asymptotic bound `Δy* = O(√ε (c / B) (L / R))`. -/
theorem range_fwhm_isBigO {ι : Type*} {l : Filter ι}
    {M N : ι → ℕ} {ω₀ β B c a R H x₀ y₀c ε : ι → ℝ} {ρ₀ : ι → ℂ}
    (hM : ∀ᶠ i in l, 2 ≤ M i) (hN : ∀ᶠ i in l, 2 ≤ N i)
    (hbw : ∀ᶠ i in l, ω₀ i * β i = 2 * Real.pi * B i)
    (hB : ∀ᶠ i in l, 0 < B i) (hc : ∀ᶠ i in l, 0 < c i) (ha : ∀ᶠ i in l, 0 ≤ a i)
    (hR : ∀ᶠ i in l, 0 < R i) (hy₀ : ∀ᶠ i in l, |y₀c i| ≤ R i / 2)
    (hρ : ∀ᶠ i in l, ρ₀ i ≠ 0)
    (hL_pos : ∀ᶠ i in l, 0 < Real.sqrt (R i ^ 2 + H i ^ 2))
    (hgeom : ∀ᶠ i in l, a i / 2 + |x₀ i| + |y₀c i| ≤ Real.sqrt (R i ^ 2 + H i ^ 2) / 2)
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε_le : ∀ᶠ i in l, ε i ≤ 1)
    (hLook_lim : Tendsto (fun i ↦
      (Real.sqrt (R i ^ 2 + H i ^ 2) / R i) ^ 4 * ε i) l (𝓝 0))
    (hres_lim : Tendsto (fun i ↦
      (c i * Real.sqrt (R i ^ 2 + H i ^ 2) ^ 2 / (B i * R i ^ 3)) * Real.sqrt (ε i)) l (𝓝 0)) :
    (fun i ↦ rangeFWHM (M i) (ω₀ i) (β i) (c i) (ρ₀ i)
      (linearFlightPos (a i) (R i) (H i) (N i)) (WithLp.toLp 2 ![x₀ i, y₀c i, 0]) (ε i)) =O[l]
      (fun i ↦ Real.sqrt (ε i) * (c i / B i) * (Real.sqrt (R i ^ 2 + H i ^ 2) / R i)) := by
  let L : ι → ℝ := fun i ↦ Real.sqrt (R i ^ 2 + H i ^ 2)
  let x := fun i ↦ linearFlightPos (a i) (R i) (H i) (N i)
  let y₀ : ι → EuclideanSpace ℝ (Fin 3) := fun i ↦ WithLp.toLp 2 ![x₀ i, y₀c i, 0]
  let e_y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  let A_y : ι → ℝ := fun i ↦
    stretchedAlpha (B i) (M i) * (4 / c i ^ 2) * sliceSensitivity (x i) (y₀ i) e_y
  have hlim := range_fwhm_tendsto_core hM hN hbw hB hc ha hR hy₀ hρ hL_pos hgeom hε_pos hε_le
    hLook_lim hres_lim
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, ?_⟩
  have hband := hlim (Icc_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
  filter_upwards [hband, hM, hN, ha, hR, hB, hc, hy₀, hL_pos, hgeom, hε_pos] with
    i hi hMi hNi hai hRi hBi hci hy₀i hLi hgi hεi
  obtain ⟨_, _, _, _, _, hAi, hs_max_le, _⟩ :=
    range_sliceSensitivity_bounds hMi hNi hai hRi hBi hci hy₀i hLi hgi
  have hA_rt : 1 / Real.sqrt (A_y i) ≤ 2 * (c i / B i) * (L i / R i) := by
    have h1 : 1 / Real.sqrt (A_y i) ≤ Real.sqrt (2 / A_y i) := by
      rw [one_div, ← Real.sqrt_inv]
      have hdiv : (A_y i)⁻¹ ≤ 2 / A_y i := by
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right one_le_two hAi.le
      exact Real.sqrt_le_sqrt hdiv
    dsimp only [A_y, L] at hs_max_le ⊢
    exact h1.trans hs_max_le
  have hratio_pos : 0 < Real.sqrt (ε i) / Real.sqrt (A_y i) :=
    div_pos (Real.sqrt_pos.mpr hεi) (Real.sqrt_pos.mpr hAi)
  have hfw_nn : 0 ≤ rangeFWHM (M i) (ω₀ i) (β i) (c i) (ρ₀ i) (x i) (y₀ i) (ε i) := by
    have hmul : 0 ≤ (rangeFWHM (M i) (ω₀ i) (β i) (c i) (ρ₀ i) (x i) (y₀ i) (ε i) /
        (Real.sqrt (ε i) / Real.sqrt (A_y i))) * (Real.sqrt (ε i) / Real.sqrt (A_y i)) :=
      mul_nonneg hi.1 hratio_pos.le
    rwa [div_mul_cancel₀ _ hratio_pos.ne'] at hmul
  have hfw_le : rangeFWHM (M i) (ω₀ i) (β i) (c i) (ρ₀ i) (x i) (y₀ i) (ε i) ≤
      2 * (Real.sqrt (ε i) / Real.sqrt (A_y i)) := (div_le_iff₀ hratio_pos).mp hi.2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hfw_nn,
    abs_of_nonneg (by positivity)]
  calc rangeFWHM (M i) (ω₀ i) (β i) (c i) (ρ₀ i) (x i) (y₀ i) (ε i)
      ≤ 2 * (Real.sqrt (ε i) * (1 / Real.sqrt (A_y i))) := by
        rw [one_div, ← div_eq_mul_inv]; exact hfw_le
    _ ≤ 2 * (Real.sqrt (ε i) * (2 * (c i / B i) * (L i / R i))) := by gcongr
    _ = 4 * (Real.sqrt (ε i) * (c i / B i) * (L i / R i)) := by ring

/-- Exact range FWHM asymptotic limit with leading constant `√3 / (2 π)` (correcting the
`√3 / π` constant of `\label{thm:resolution}`):
`Δy* / (√ε (c / B) (L / R) √((M - 1)/(M + 1))) → √3 / (2 π)`. -/
theorem range_fwhm_leading_const {ι : Type*} {l : Filter ι}
    {M N : ι → ℕ} {ω₀ β B c a R H x₀ y₀c ε : ι → ℝ} {ρ₀ : ι → ℂ}
    (hM : ∀ᶠ i in l, 2 ≤ M i) (hN : ∀ᶠ i in l, 2 ≤ N i)
    (hbw : ∀ᶠ i in l, ω₀ i * β i = 2 * Real.pi * B i)
    (hB : ∀ᶠ i in l, 0 < B i) (hc : ∀ᶠ i in l, 0 < c i) (ha : ∀ᶠ i in l, 0 ≤ a i)
    (hR : ∀ᶠ i in l, 0 < R i) (hy₀ : ∀ᶠ i in l, |y₀c i| ≤ R i / 2)
    (hρ : ∀ᶠ i in l, ρ₀ i ≠ 0)
    (hL_pos : ∀ᶠ i in l, 0 < Real.sqrt (R i ^ 2 + H i ^ 2))
    (hgeom : ∀ᶠ i in l, a i / 2 + |x₀ i| + |y₀c i| ≤ Real.sqrt (R i ^ 2 + H i ^ 2) / 2)
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε_le : ∀ᶠ i in l, ε i ≤ 1)
    (hLook_lim : Tendsto (fun i ↦
      (Real.sqrt (R i ^ 2 + H i ^ 2) / R i) ^ 4 * ε i) l (𝓝 0))
    (hres_lim : Tendsto (fun i ↦
      (c i * Real.sqrt (R i ^ 2 + H i ^ 2) ^ 2 / (B i * R i ^ 3)) * Real.sqrt (ε i)) l (𝓝 0))
    (hdL_lim : Tendsto (fun i ↦
      (a i / 2 + |x₀ i| + |y₀c i|) / Real.sqrt (R i ^ 2 + H i ^ 2)) l (𝓝 0))
    (hy₀R_lim : Tendsto (fun i ↦ y₀c i / R i) l (𝓝 0)) :
    Tendsto (fun i ↦
      rangeFWHM (M i) (ω₀ i) (β i) (c i) (ρ₀ i)
          (linearFlightPos (a i) (R i) (H i) (N i)) (WithLp.toLp 2 ![x₀ i, y₀c i, 0]) (ε i) /
        (Real.sqrt (ε i) * (c i / B i) * (Real.sqrt (R i ^ 2 + H i ^ 2) / R i) *
          Real.sqrt (((M i : ℝ) - 1) / ((M i : ℝ) + 1)))) l
      (𝓝 (Real.sqrt 3 / (2 * Real.pi))) := by
  let L : ι → ℝ := fun i ↦ Real.sqrt (R i ^ 2 + H i ^ 2)
  let x := fun i ↦ linearFlightPos (a i) (R i) (H i) (N i)
  let y₀ : ι → EuclideanSpace ℝ (Fin 3) := fun i ↦ WithLp.toLp 2 ![x₀ i, y₀c i, 0]
  let e_y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  let κ_y : ι → ℝ := fun i ↦ sliceSensitivity (x i) (y₀ i) e_y
  let A_y : ι → ℝ := fun i ↦ stretchedAlpha (B i) (M i) * (4 / c i ^ 2) * κ_y i
  let target : ι → ℝ := fun i ↦
    Real.sqrt (ε i) * (c i / B i) * (L i / R i) *
      Real.sqrt (((M i : ℝ) - 1) / ((M i : ℝ) + 1))
  have hcore := range_fwhm_tendsto_core hM hN hbw hB hc ha hR hy₀ hρ hL_pos hgeom hε_pos hε_le
    hLook_lim hres_lim
  have hκ_ratio : Tendsto (fun i ↦ (L i ^ 2 * κ_y i) / (R i - y₀c i) ^ 2) l (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (inv_one_add_sq_tendsto_one hdL_lim) (inv_one_sub_sq_tendsto_one hdL_lim) ?_ ?_
    · filter_upwards [hM, hN, ha, hR, hB, hc, hy₀, hL_pos, hgeom] with
        i hMi hNi hai hRi hBi hci hy₀i hLi hgi
      obtain ⟨_, _, _, hκ, _⟩ :=
        range_sliceSensitivity_bounds hMi hNi hai hRi hBi hci hy₀i hLi hgi
      have hRy_ge : R i / 2 ≤ R i - y₀c i := by linarith [(abs_le.mp hy₀i).2]
      have hRy_pos : 0 < (R i - y₀c i) ^ 2 := pow_pos (by linarith) 2
      exact (squeeze_ratio_from_inv_bounds hLi hgi hRy_pos hκ.1 hκ.2).1
    · filter_upwards [hM, hN, ha, hR, hB, hc, hy₀, hL_pos, hgeom] with
        i hMi hNi hai hRi hBi hci hy₀i hLi hgi
      obtain ⟨_, _, _, hκ, _⟩ :=
        range_sliceSensitivity_bounds hMi hNi hai hRi hBi hci hy₀i hLi hgi
      have hRy_ge : R i / 2 ≤ R i - y₀c i := by linarith [(abs_le.mp hy₀i).2]
      have hRy_pos : 0 < (R i - y₀c i) ^ 2 := pow_pos (by linarith) 2
      exact (squeeze_ratio_from_inv_bounds hLi hgi hRy_pos hκ.1 hκ.2).2
  have hRy_lim : Tendsto (fun i ↦ 1 - y₀c i / R i) l (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hy₀R_lim
  have hden_lim : Tendsto (fun i ↦ Real.sqrt ((L i ^ 2 * κ_y i) / (R i - y₀c i) ^ 2) *
      (1 - y₀c i / R i)) l (𝓝 1) := by
    simpa only [one_mul] using (sqrt_tendsto_one hκ_ratio).mul hRy_lim
  have hscale_lim : Tendsto (fun i ↦ (Real.sqrt (ε i) / Real.sqrt (A_y i)) / target i) l
      (𝓝 (Real.sqrt 3 / (2 * Real.pi))) := by
    have hq : Tendsto (fun i ↦ (Real.sqrt 3 / (2 * Real.pi)) /
        (Real.sqrt ((L i ^ 2 * κ_y i) / (R i - y₀c i) ^ 2) * (1 - y₀c i / R i))) l
        (𝓝 (Real.sqrt 3 / (2 * Real.pi))) := by
      have hinv : Tendsto (fun i ↦
          (Real.sqrt ((L i ^ 2 * κ_y i) / (R i - y₀c i) ^ 2) *
            (1 - y₀c i / R i))⁻¹) l (𝓝 1) := by
        simpa only [inv_one] using hden_lim.inv₀ one_ne_zero
      simpa only [div_eq_mul_inv, mul_one] using hinv.const_mul (Real.sqrt 3 / (2 * Real.pi))
    refine hq.congr' ?_
    filter_upwards [hM, hN, ha, hR, hB, hc, hy₀, hL_pos, hgeom, hε_pos] with
      i hMi hNi hai hRi hBi hci hy₀i hLi hgi hεi
    obtain ⟨_, _, _, _, _, hAi, _, _⟩ :=
      range_sliceSensitivity_bounds hMi hNi hai hRi hBi hci hy₀i hLi hgi
    have hM1 : (0 : ℝ) < (M i : ℝ) - 1 := by
      have : (1 : ℝ) < M i := by exact_mod_cast (by omega : 1 < M i)
      linarith
    have hLi' : L i ≠ 0 := hLi.ne'
    have hLi_pos : 0 < L i := hLi
    have hκ_pos : 0 < κ_y i := by
      have hα_pos : 0 < stretchedAlpha (B i) (M i) := stretchedAlpha_pos hBi.ne' hMi
      dsimp only [A_y] at hAi
      exact pos_of_mul_pos_right hAi (by positivity)
    have hRy_pos : 0 < R i - y₀c i := by linarith [(abs_le.mp hy₀i).2]
    have h1y_pos : 0 < 1 - y₀c i / R i := by
      rw [show 1 - y₀c i / R i = (R i - y₀c i) / R i from by field_simp [hRi.ne']]
      exact div_pos hRy_pos hRi
    have hεrt_sq : Real.sqrt (ε i) ^ 2 = ε i := Real.sq_sqrt hεi.le
    have hMrt_sq : Real.sqrt (((M i : ℝ) - 1) / ((M i : ℝ) + 1)) ^ 2 =
        ((M i : ℝ) - 1) / ((M i : ℝ) + 1) := Real.sq_sqrt (by positivity)
    have hκrt_sq : Real.sqrt ((L i ^ 2 * κ_y i) / (R i - y₀c i) ^ 2) ^ 2 =
        (L i ^ 2 * κ_y i) / (R i - y₀c i) ^ 2 := Real.sq_sqrt (by positivity)
    have hArt_sq : Real.sqrt (A_y i) ^ 2 = A_y i := Real.sq_sqrt hAi.le
    have hprod_sq : A_y i * (target i ^ 2 / ε i) =
        (4 * Real.pi ^ 2 / 3) *
          (((L i ^ 2 * κ_y i) / (R i - y₀c i) ^ 2) * (1 - y₀c i / R i) ^ 2) := by
      dsimp only [A_y, target]
      rw [stretchedAlpha_def, mul_pow, mul_pow, mul_pow,
        hεrt_sq, hMrt_sq,
        show 1 - y₀c i / R i = (R i - y₀c i) / R i from by field_simp [hRi.ne']]
      field_simp [hBi.ne', hci.ne', hRi.ne', hLi', hM1.ne', hRy_pos.ne', hεi.ne']
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
    have hsqrt_eq : Real.sqrt (A_y i) * (target i / Real.sqrt (ε i)) =
        (2 * Real.pi / Real.sqrt 3) *
          (Real.sqrt ((L i ^ 2 * κ_y i) / (R i - y₀c i) ^ 2) * (1 - y₀c i / R i)) := by
      have hL1 : (Real.sqrt (A_y i) * (target i / Real.sqrt (ε i))) ^ 2 =
          A_y i * (target i ^ 2 / ε i) := by
        rw [mul_pow, div_pow, hArt_sq, hεrt_sq]
      have hR1 : ((2 * Real.pi / Real.sqrt 3) *
          (Real.sqrt ((L i ^ 2 * κ_y i) / (R i - y₀c i) ^ 2) * (1 - y₀c i / R i))) ^ 2 =
          (4 * Real.pi ^ 2 / 3) *
            (((L i ^ 2 * κ_y i) / (R i - y₀c i) ^ 2) * (1 - y₀c i / R i) ^ 2) := by
        rw [mul_pow, div_pow, mul_pow, mul_pow, hs3_sq, hκrt_sq]
        ring
      have h1 : (Real.sqrt (A_y i) * (target i / Real.sqrt (ε i))) ^ 2 =
          ((2 * Real.pi / Real.sqrt 3) *
            (Real.sqrt ((L i ^ 2 * κ_y i) / (R i - y₀c i) ^ 2) * (1 - y₀c i / R i))) ^ 2 := by
        rw [hL1, hR1, hprod_sq]
      have hpos1 : 0 ≤ Real.sqrt (A_y i) * (target i / Real.sqrt (ε i)) := by
        dsimp [target]; positivity
      have hpos2 : 0 ≤ (2 * Real.pi / Real.sqrt 3) *
          (Real.sqrt ((L i ^ 2 * κ_y i) / (R i - y₀c i) ^ 2) * (1 - y₀c i / R i)) := by
        have : 0 ≤ Real.pi := Real.pi_pos.le
        have := h1y_pos.le
        positivity
      exact (sq_eq_sq₀ hpos1 hpos2).mp h1
    have hden_ne : Real.sqrt ((L i ^ 2 * κ_y i) / (R i - y₀c i) ^ 2) * (1 - y₀c i / R i) ≠ 0 :=
      mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' h1y_pos.ne'
    have htar_ne : target i ≠ 0 := by
      dsimp [target]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr hεi).ne'
        (div_ne_zero hci.ne' hBi.ne')) (div_ne_zero hLi' hRi.ne'))
        (Real.sqrt_pos.mpr (by positivity)).ne'
    have hArt_ne : Real.sqrt (A_y i) ≠ 0 := (Real.sqrt_pos.mpr hAi).ne'
    have hεrt_ne : Real.sqrt (ε i) ≠ 0 := (Real.sqrt_pos.mpr hεi).ne'
    have hpi_ne : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    calc (Real.sqrt 3 / (2 * Real.pi)) /
          (Real.sqrt ((L i ^ 2 * κ_y i) / (R i - y₀c i) ^ 2) * (1 - y₀c i / R i))
        = 1 / ((2 * Real.pi / Real.sqrt 3) *
            (Real.sqrt ((L i ^ 2 * κ_y i) / (R i - y₀c i) ^ 2) * (1 - y₀c i / R i))) := by
          field_simp [hpi_ne, hs3_ne, hden_ne]
      _ = 1 / (Real.sqrt (A_y i) * (target i / Real.sqrt (ε i))) := by rw [← hsqrt_eq]
      _ = (Real.sqrt (ε i) / Real.sqrt (A_y i)) / target i := by
          field_simp [hArt_ne, hεrt_ne, htar_ne]
  have hprod : Tendsto (fun i ↦
      (rangeFWHM (M i) (ω₀ i) (β i) (c i) (ρ₀ i) (x i) (y₀ i) (ε i) /
          (Real.sqrt (ε i) / Real.sqrt (A_y i))) *
        ((Real.sqrt (ε i) / Real.sqrt (A_y i)) / target i)) l
      (𝓝 (Real.sqrt 3 / (2 * Real.pi))) := by
    simpa only [one_mul] using hcore.mul hscale_lim
  refine hprod.congr' ?_
  filter_upwards [hM, hN, ha, hR, hB, hc, hy₀, hL_pos, hgeom, hε_pos] with
    i hMi hNi hai hRi hBi hci hy₀i hLi hgi hεi
  obtain ⟨_, _, _, _, _, hAi, _, _⟩ :=
    range_sliceSensitivity_bounds hMi hNi hai hRi hBi hci hy₀i hLi hgi
  have hArt : Real.sqrt (A_y i) ≠ 0 := (Real.sqrt_pos.mpr hAi).ne'
  have hεrt : Real.sqrt (ε i) ≠ 0 := (Real.sqrt_pos.mpr hεi).ne'
  have hsub_ne : Real.sqrt (ε i) / Real.sqrt (A_y i) ≠ 0 := div_ne_zero hεrt hArt
  rw [← mul_div_assoc, div_mul_cancel₀ _ hsub_ne]

/-- Fixed-geometry `ε → 0⁺` asymptotic limit for `rangeFWHM / √ε`. -/
theorem range_fwhm_tendsto_ratio {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N)
    (ω₀ β B c a R H x₀ y₀c : ℝ) (hbw : ω₀ * β = 2 * Real.pi * B) (hB : 0 < B) (hc : 0 < c)
    (ha : 0 ≤ a) (hR : 0 < R) (hy₀ : |y₀c| ≤ R / 2) {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0)
    (hL_pos : 0 < Real.sqrt (R ^ 2 + H ^ 2))
    (hgeom : a / 2 + |x₀| + |y₀c| ≤ Real.sqrt (R ^ 2 + H ^ 2) / 2) :
    let x := linearFlightPos a R H N
    let y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x₀, y₀c, 0]
    let e_y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    let A_y := stretchedAlpha B M * (4 / c ^ 2) * sliceSensitivity x y₀ e_y
    Tendsto (fun ε : ℝ ↦ rangeFWHM M ω₀ β c ρ₀ x y₀ ε / Real.sqrt ε) (𝓝[>] 0)
      (𝓝 (1 / Real.sqrt A_y)) := by
  intro x y₀ e_y A_y
  have hN_pos : 0 < N := lt_of_lt_of_le (by omega) hN
  obtain ⟨hx_neq, _, _, _, _, hA_pos, _, _⟩ :=
    range_sliceSensitivity_bounds hM hN ha hR hB hc hy₀ hL_pos hgeom
  simpa only [rangeFWHM_def] using
    sliceFWHM_tendsto_ratio hN_pos hM ω₀ β B c hbw hc hρ₀ x y₀ e_y eY_norm hx_neq hA_pos

/-- Fixed-geometry `ε → 0⁺` asymptotic rate `rangeFWHM = O(√ε (c / B) (L / R))`. -/
theorem range_fwhm_isBigO_nhdsWithin {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N)
    (ω₀ β B c a R H x₀ y₀c : ℝ) (hbw : ω₀ * β = 2 * Real.pi * B) (hB : 0 < B) (hc : 0 < c)
    (ha : 0 ≤ a) (hR : 0 < R) (hy₀ : |y₀c| ≤ R / 2) {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0)
    (hL_pos : 0 < Real.sqrt (R ^ 2 + H ^ 2))
    (hgeom : a / 2 + |x₀| + |y₀c| ≤ Real.sqrt (R ^ 2 + H ^ 2) / 2) :
    (fun ε : ℝ ↦ rangeFWHM M ω₀ β c ρ₀ (linearFlightPos a R H N)
      (WithLp.toLp 2 ![x₀, y₀c, 0]) ε) =O[𝓝[>] 0]
      (fun ε : ℝ ↦ Real.sqrt ε * (c / B) * (Real.sqrt (R ^ 2 + H ^ 2) / R)) := by
  have hε_lim : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id.tendsto
  have hrt_lim : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  exact range_fwhm_isBigO (l := 𝓝[>] (0 : ℝ))
    (Eventually.of_forall fun _ ↦ hM) (Eventually.of_forall fun _ ↦ hN)
    (Eventually.of_forall fun _ ↦ hbw) (Eventually.of_forall fun _ ↦ hB)
    (Eventually.of_forall fun _ ↦ hc) (Eventually.of_forall fun _ ↦ ha)
    (Eventually.of_forall fun _ ↦ hR) (Eventually.of_forall fun _ ↦ hy₀)
    (Eventually.of_forall fun _ ↦ hρ₀) (Eventually.of_forall fun _ ↦ hL_pos)
    (Eventually.of_forall fun _ ↦ hgeom) eventually_mem_nhdsWithin
    (hε_lim (Iic_mem_nhds zero_lt_one))
    (by simpa only [mul_zero] using tendsto_const_nhds.mul hε_lim)
    (by simpa only [mul_zero] using tendsto_const_nhds.mul hrt_lim)

end RangeResolution

end Papers.arxiv_2112_12270
