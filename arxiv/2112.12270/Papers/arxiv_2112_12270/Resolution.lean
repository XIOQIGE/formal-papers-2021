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
public import Papers.arxiv_2112_12270.PronySAR
public import Papers.arxiv_2112_12270.RandomMedia
public import Papers.arxiv_2112_12270.RandomTravelTime

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Directional Slice Resolution Analysis and Fresnel Erratum (`arXiv:2112.12270`, §5)

Formalization of the exact equispaced Dirichlet kernel ratio, linear flight path geometry,
unified directional slice FWHM theory (both non-asymptotic bounds and general filter limits),
and the `\label{eq:Fresnel}` travel-time derivative and step-denominator discrepancy witnesses
from Kim and Tsogka (`arXiv:2112.12270`, §5). Companion modules `LinearResolution` and
`SubspaceExtrema` build on these slice bounds for the cross-range and range asymptotic theorems,
two-stage quantitative recovery benchmarks, and `\label{thm:resolution}` maximum counterexamples.

## Main declarations

All declarations live in `Papers.arxiv_2112_12270`:

* Equispaced Dirichlet kernel and linear flight path: `phiFactor_equispaced_geom_sum`,
  `phiSqExact_equispaced_sin_ratio`, `linearFlightPos`, `aperture_x_centroid_zero`,
  `aperture_x_variance`, `linearFlightPos_L677_typo_counterexample`,
  `linearFlightPos_dist_bounds`.
* Unified directional slice FWHM theory: `sliceSensitivity`, `sliceFWHM`, `sliceErrorBound`,
  `fullFunctionalF_equispaced_eq_imagingFunctionalFOfData`, `sliceFWHM_spec`,
  `sliceErrorBound_tendsto_zero`, `sliceFWHM_tendsto_of_bounds`, `sliceFWHM_tendsto_ratio`,
  `crossRangeFWHM`, `rangeFWHM`, `fresnel_L663_L665_L726_erratum_witness`.

## Source correspondence

Corresponds to `KimTsogka2021-arxiv.tex`:
* `\label{sec:resolution}` (`\label{eq:Phi_n}`,
  `\label{thm:resolution}` directional slice foundations): `phiFactor_equispaced_geom_sum`,
  `phiSqExact_equispaced_sin_ratio`, `linearFlightPos`, `aperture_x_centroid_zero`,
  `aperture_x_variance`, `sliceSensitivity`, `sliceFWHM`, `sliceFWHM_spec`,
  `sliceFWHM_tendsto_ratio`, `crossRangeFWHM`, `rangeFWHM`.

## Formalization Notes

* In `\label{sec:resolution}` (`KimTsogka2021-arxiv.tex`, line 677), the aperture step is written
  with denominator `N + 1` instead of `N - 1`; see `linearFlightPos_L677_typo_counterexample`.
* In the proof of `\label{thm:resolution}` (`KimTsogka2021-arxiv.tex`, lines 663–665 and 726),
  the displayed expansion of `Δτ_n` omits the round-trip factor `2` and
  uses `cos θ` in place of `-2 sin θ = -2 R / L` (even writing `\cos θ = R / L` on line 726),
  producing asymptotic FWHM constants `6 / π` and `√3 / π` instead of `3 / π` and
  `√3 / (2 π)`. See `fresnel_L663_L665_L726_erratum_witness`.
-/

@[expose] public section

open Finset Filter
open scoped Matrix Topology ComplexConjugate

noncomputable section

namespace Papers.arxiv_2112_12270

/-! ### Section 1: Exact Dirichlet kernel and linear flight path -/

section DirichletAndFlightPath

/-- Closed-form geometric sum for the phase-correlation factor `phiFactor` on equispaced
frequencies `ω₀ * (1 + β * (m / (M - 1) - 1 / 2))` with `ω₀ * β = 2 * π * B`. -/
theorem phiFactor_equispaced_geom_sum {M : ℕ} (hM : 2 ≤ M) (ω₀ β B c : ℝ)
    (hbw : ω₀ * β = 2 * Real.pi * B) (x y₀ y : EuclideanSpace ℝ (Fin 3))
    (hden : Complex.exp (Complex.I *
        ((2 * Real.pi * B / ((M : ℝ) - 1) * (2 * (‖x - y‖ - ‖x - y₀‖) / c) : ℝ) : ℂ)) ≠ 1) :
    let Δτ := 2 * (‖x - y‖ - ‖x - y₀‖) / c
    let δ := (2 * Real.pi * B / ((M : ℝ) - 1)) * Δτ
    phiFactor (equispacedFreqs ω₀ β M) c x y₀ y =
      (Complex.exp (Complex.I * ((ω₀ * (1 - β / 2) * Δτ : ℝ) : ℂ)) / (M : ℂ)) *
        ((1 - Complex.exp (Complex.I * (((M : ℝ) * δ : ℝ) : ℂ))) /
          (1 - Complex.exp (Complex.I * (δ : ℂ)))) := by
  intro Δτ δ
  have hM_pos : 0 < M := lt_of_lt_of_le (by omega) hM
  have hM1 : ((M : ℝ) - 1) ≠ 0 := by
    have h1 : (1 : ℝ) < M := by exact_mod_cast (by omega : 1 < M)
    linarith
  let z : ℂ := Complex.exp (Complex.I * (δ : ℂ))
  have hz_ne : z ≠ 1 := hden
  have hterm : ∀ m : Fin M,
      Complex.exp (Complex.I *
          ((equispacedFreqs ω₀ β M m * Δτ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((ω₀ * (1 - β / 2) * Δτ : ℝ) : ℂ)) * z ^ m.val := by
    intro m
    have harg : equispacedFreqs ω₀ β M m * Δτ =
        ω₀ * (1 - β / 2) * Δτ + (m.val : ℝ) * δ := by
      rw [equispacedFreqs_apply]
      dsimp only [δ]
      calc ω₀ * (1 + β * ((m.val : ℝ) / ((M : ℝ) - 1) - 1 / 2)) * Δτ
          = ω₀ * (1 - β / 2) * Δτ + (ω₀ * β) * ((m.val : ℝ) / ((M : ℝ) - 1)) * Δτ := by ring
        _ = ω₀ * (1 - β / 2) * Δτ + (m.val : ℝ) * (2 * Real.pi * B / ((M : ℝ) - 1) * Δτ) := by
            rw [hbw]; ring
    rw [harg, Complex.ofReal_add, mul_add, Complex.exp_add]
    congr 1
    dsimp only [z]
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_left_comm, Complex.exp_nat_mul]
  rw [phiFactor_def]
  change (1 / (M : ℂ)) * ∑ m : Fin M,
      Complex.exp (Complex.I * ((equispacedFreqs ω₀ β M m * Δτ : ℝ) : ℂ)) = _
  simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  rw [geom_sum_eq hz_ne]
  have hzM : z ^ M = Complex.exp (Complex.I * (((M : ℝ) * δ : ℝ) : ℂ)) := by
    dsimp only [z]
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hzM]
  have hneg : (z ^ M - 1) / (z - 1) = (1 - z ^ M) / (1 - z) := by
    rw [show z ^ M - 1 = -(1 - z ^ M) by ring, show z - 1 = -(1 - z) by ring, neg_div_neg_eq]
  rw [← hzM, hneg]
  ring

private lemma norm_sq_one_sub_exp_I_two_mul (u : ℝ) :
    ‖1 - Complex.exp (Complex.I * ((2 * u : ℝ) : ℂ))‖ ^ 2 = 4 * Real.sin u ^ 2 := by
  have hre : (1 - Complex.exp (Complex.I * ((2 * u : ℝ) : ℂ))).re = 1 - Real.cos (2 * u) := by
    rw [Complex.sub_re, Complex.one_re, mul_comm Complex.I _, Complex.exp_ofReal_mul_I_re]
  have him : (1 - Complex.exp (Complex.I * ((2 * u : ℝ) : ℂ))).im = -Real.sin (2 * u) := by
    rw [Complex.sub_im, Complex.one_im, mul_comm Complex.I _, Complex.exp_ofReal_mul_I_im,
      zero_sub]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, neg_mul_neg, ← sq, ← sq,
    Real.cos_two_mul, Real.sin_two_mul]
  have hcs := Real.cos_sq_add_sin_sq u
  have h1 : 1 - (2 * Real.cos u ^ 2 - 1) = 2 * Real.sin u ^ 2 := by linarith
  rw [h1]
  calc (2 * Real.sin u ^ 2) ^ 2 + (2 * Real.sin u * Real.cos u) ^ 2
      = 4 * Real.sin u ^ 2 * (Real.cos u ^ 2 + Real.sin u ^ 2) := by ring
    _ = 4 * Real.sin u ^ 2 := by rw [hcs, mul_one]

/-- Exact Dirichlet kernel ratio formula `|Φ_n|² = (1 / M²) sin²(M θ) / sin²(θ)` for
`θ = π B Δτ_n / (M - 1)` when `sin θ ≠ 0`, and `|Φ_n|² = 1` when `sin θ = 0`. -/
theorem phiSqExact_equispaced_sin_ratio {M N : ℕ} (hM : 2 ≤ M) (ω₀ β B : ℝ)
    (hbw : ω₀ * β = 2 * Real.pi * B) (Δτ : Fin N → ℝ) (n : Fin N) :
    let θ := Real.pi * B * Δτ n / ((M : ℝ) - 1)
    (Real.sin θ ≠ 0 →
        phiSqExact (equispacedFreqs ω₀ β M) Δτ n =
          (1 / (M : ℝ) ^ 2) * (Real.sin ((M : ℝ) * θ) ^ 2 / Real.sin θ ^ 2)) ∧
      (Real.sin θ = 0 → phiSqExact (equispacedFreqs ω₀ β M) Δτ n = 1) := by
  intro θ
  have hM_pos : 0 < M := lt_of_lt_of_le (by omega) hM
  have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hM1 : ((M : ℝ) - 1) ≠ 0 := by
    have h1 : (1 : ℝ) < M := by exact_mod_cast (by omega : 1 < M)
    linarith
  let z : ℂ := Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ))
  have harg : ∀ m : Fin M,
      equispacedFreqs ω₀ β M m * Δτ n =
        ω₀ * (1 - β / 2) * Δτ n + (m.val : ℝ) * (2 * θ) := fun m ↦ by
    rw [equispacedFreqs_apply]
    dsimp only [θ]
    calc ω₀ * (1 + β * ((m.val : ℝ) / ((M : ℝ) - 1) - 1 / 2)) * Δτ n
        = ω₀ * (1 - β / 2) * Δτ n + (ω₀ * β) * ((m.val : ℝ) / ((M : ℝ) - 1)) * Δτ n := by ring
      _ = ω₀ * (1 - β / 2) * Δτ n + (m.val : ℝ) * (2 * (Real.pi * B * Δτ n / ((M : ℝ) - 1))) := by
          rw [hbw]; ring
  have hsum : ∑ m : Fin M, Complex.exp (Complex.I * ((equispacedFreqs ω₀ β M m : ℂ) *
        (Δτ n : ℂ))) =
      Complex.exp (Complex.I * ((ω₀ * (1 - β / 2) * Δτ n : ℝ) : ℂ)) *
        ∑ m ∈ range M, z ^ m := by
    have ht : ∀ m : Fin M,
        Complex.exp (Complex.I * ((equispacedFreqs ω₀ β M m : ℂ) * (Δτ n : ℂ))) =
          Complex.exp (Complex.I * ((ω₀ * (1 - β / 2) * Δτ n : ℝ) : ℂ)) * z ^ m.val := fun m ↦ by
      rw [← Complex.ofReal_mul, harg m, Complex.ofReal_add, mul_add, Complex.exp_add]
      congr 1; dsimp only [z]
      rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_left_comm, Complex.exp_nat_mul]
    simp_rw [ht, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  have hbase_norm : phiSqExact (equispacedFreqs ω₀ β M) Δτ n =
      (1 / (M : ℝ) ^ 2) * ‖∑ m ∈ range M, z ^ m‖ ^ 2 := by
    rw [phiSqExact_def, hsum, norm_mul, norm_mul]
    rw [show ‖Complex.exp (Complex.I * ((ω₀ * (1 - β / 2) * Δτ n : ℝ) : ℂ))‖ = 1 from by
      rw [mul_comm Complex.I _]; exact Complex.norm_exp_ofReal_mul_I _]
    rw [one_mul, mul_pow]
    congr 1
    rw [one_div, norm_inv, Complex.norm_natCast, inv_pow, one_div]
  constructor
  · intro hsin
    have hgeom : ‖1 - z‖ ^ 2 * ‖∑ m ∈ range M, z ^ m‖ ^ 2 = ‖1 - z ^ M‖ ^ 2 := by
      rw [← mul_pow, ← norm_mul,
        show (1 - z) * ∑ m ∈ range M, z ^ m = 1 - z ^ M from by
          calc (1 - z) * ∑ m ∈ range M, z ^ m = -((∑ m ∈ range M, z ^ m) * (z - 1)) := by ring
            _ = -(z ^ M - 1) := by rw [geom_sum_mul]
            _ = 1 - z ^ M := by ring]
    have hden_sq : ‖1 - z‖ ^ 2 = 4 * Real.sin θ ^ 2 := norm_sq_one_sub_exp_I_two_mul θ
    have hnum_sq : ‖1 - z ^ M‖ ^ 2 = 4 * Real.sin ((M : ℝ) * θ) ^ 2 := by
      have hzM : z ^ M = Complex.exp (Complex.I * ((2 * ((M : ℝ) * θ) : ℝ) : ℂ)) := by
        dsimp only [z]
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [hzM]; exact norm_sq_one_sub_exp_I_two_mul ((M : ℝ) * θ)
    have hden_ne : 4 * Real.sin θ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hsin)
    rw [hbase_norm]
    have hnorm_eq : ‖∑ m ∈ range M, z ^ m‖ ^ 2 =
        Real.sin ((M : ℝ) * θ) ^ 2 / Real.sin θ ^ 2 := by
      rw [hden_sq, hnum_sq] at hgeom
      have hdiv := eq_div_of_mul_eq hden_ne (by linarith : ‖∑ m ∈ range M, z ^ m‖ ^ 2 *
        (4 * Real.sin θ ^ 2) = 4 * Real.sin ((M : ℝ) * θ) ^ 2)
      rw [hdiv]; field_simp
    rw [hnorm_eq]
  · intro hsin
    have hcos : Real.cos (2 * θ) = 1 := by
      have hcs := Real.cos_sq_add_sin_sq θ
      rw [hsin, zero_pow two_ne_zero, add_zero] at hcs
      rw [Real.cos_two_mul, hcs]; norm_num
    have hsin2 : Real.sin (2 * θ) = 0 := by
      rw [Real.sin_two_mul, hsin]; ring
    have hz1 : z = 1 := by
      dsimp only [z]
      apply Complex.ext
      · rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I_re, Complex.one_re, hcos]
      · rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I_im, Complex.one_im, hsin2]
    rw [hbase_norm, hz1]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Complex.norm_natCast]
    field_simp [hM_real.ne']

/-- Linear flight path antenna position `x_n = (-a / 2 + a * n / (N - 1), R, H)` along the
`x`-axis at range offset `R` and height `H` (0-indexed `n = 0, ..., N - 1`). -/
def linearFlightPos (a R H : ℝ) (N : ℕ) (n : Fin N) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-a / 2 + a * (n : ℝ) / ((N : ℝ) - 1), R, H]

/-- Definitional unfolding of `linearFlightPos`. -/
lemma linearFlightPos_def (a R H : ℝ) (N : ℕ) (n : Fin N) :
    linearFlightPos a R H N n =
      WithLp.toLp 2 ![-a / 2 + a * (n : ℝ) / ((N : ℝ) - 1), R, H] := rfl

/-- Cross-range coordinate of `linearFlightPos`. -/
@[simp] lemma linearFlightPos_x (a R H : ℝ) (N : ℕ) (n : Fin N) :
    linearFlightPos a R H N n 0 = -a / 2 + a * (n : ℝ) / ((N : ℝ) - 1) := rfl

/-- Range coordinate of `linearFlightPos`. -/
@[simp] lemma linearFlightPos_y (a R H : ℝ) (N : ℕ) (n : Fin N) :
    linearFlightPos a R H N n 1 = R := rfl

/-- Altitude coordinate of `linearFlightPos`. -/
@[simp] lemma linearFlightPos_z (a R H : ℝ) (N : ℕ) (n : Fin N) :
    linearFlightPos a R H N n 2 = H := rfl

private lemma sum_fin_id_res (N : ℕ) :
    ∑ n : Fin N, (n : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; push_cast; ring

private lemma sum_fin_sq_res (N : ℕ) :
    ∑ n : Fin N, (n : ℝ) ^ 2 = (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / 6 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; push_cast; ring

/-- The cross-range antenna positions along `linearFlightPos` have centroid `0` for `2 ≤ N`. -/
lemma aperture_x_centroid_zero (a R H : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    ∑ n : Fin N, linearFlightPos a R H N n 0 = 0 := by
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have h1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    linarith
  simp_rw [linearFlightPos_x]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.sum_div, ← Finset.mul_sum, sum_fin_id_res]
  field_simp [hN1]; ring

/-- Closed-form cross-range aperture variance around `x₀`:
`(1 / N) ∑ (x_n - x₀)² = (a² / 12) ((N + 1) / (N - 1)) + x₀²` for `2 ≤ N`. -/
theorem aperture_x_variance (a R H x₀ : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    (1 / (N : ℝ)) * ∑ n : Fin N, (linearFlightPos a R H N n 0 - x₀) ^ 2 =
      (a ^ 2 / 12) * (((N : ℝ) + 1) / ((N : ℝ) - 1)) + x₀ ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hN)
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have h1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    linarith
  have hcent := aperture_x_centroid_zero a R H hN
  have hsq_exp : ∑ n : Fin N, (linearFlightPos a R H N n 0 - x₀) ^ 2 =
      ∑ n : Fin N, linearFlightPos a R H N n 0 ^ 2 -
        2 * x₀ * ∑ n : Fin N, linearFlightPos a R H N n 0 + (N : ℝ) * x₀ ^ 2 := by
    have hpt : ∀ n : Fin N, (linearFlightPos a R H N n 0 - x₀) ^ 2 =
        linearFlightPos a R H N n 0 ^ 2 - 2 * x₀ * linearFlightPos a R H N n 0 + x₀ ^ 2 :=
      fun n ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hsum_sq : ∑ n : Fin N, linearFlightPos a R H N n 0 ^ 2 =
      (N : ℝ) * (a ^ 2 / 12) * (((N : ℝ) + 1) / ((N : ℝ) - 1)) := by
    have hpt : ∀ n : Fin N, linearFlightPos a R H N n 0 ^ 2 =
        a ^ 2 / 4 - a ^ 2 / ((N : ℝ) - 1) * (n : ℝ) +
          a ^ 2 / ((N : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2 := fun n ↦ by
      rw [linearFlightPos_x]; field_simp [hN1]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, sum_fin_id_res, sum_fin_sq_res]
    field_simp [hN1]; ring
  rw [hsq_exp, hcent, mul_zero, sub_zero, hsum_sq]
  field_simp [hN_pos.ne', hN1]

/-- Counterexample for the step-denominator typo `x_n = -a/2 + a (n - 1) / (N + 1)` in
Section 5 (`KimTsogka2021-arxiv.tex`, line 677): for `a = 1`, `N = 2`, `x₀ = 0`, the `(N + 1)`
step yields average squared distance `5 / 36`, whereas `(a² / 12)((N + 1) / (N - 1)) + x₀² = 1 / 4`
(which agrees with `linearFlightPos` using `N - 1`). -/
theorem linearFlightPos_L677_typo_counterexample :
    let xTypo : Fin 2 → ℝ := fun n ↦ -(1 : ℝ) / 2 + 1 * (n : ℝ) / ((2 : ℝ) + 1)
    (1 / (2 : ℝ)) * ∑ n : Fin 2, (xTypo n - 0) ^ 2 = 5 / 36 ∧
      (1 / (2 : ℝ)) * ∑ n : Fin 2, (linearFlightPos 1 0 0 2 n 0 - 0) ^ 2 = 1 / 4 ∧
      (5 / 36 : ℝ) ≠ 1 / 4 := by
  intro xTypo
  refine ⟨?_, ?_, by norm_num⟩
  · simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, xTypo]; norm_num
  · simpa using (aperture_x_variance 1 0 0 0 (by decide : 2 ≤ 2)).trans (by norm_num)

end DirichletAndFlightPath

/-! ### Section 2: Unified directional slice FWHM and cross-range/range estimates -/

section ResolutionBounds

/-- Directional travel-time sensitivity `κ(e) = (1 / N) ∑ ⟨x_n - y₀, e⟩² / ‖x_n - y₀‖²`. -/
def sliceSensitivity {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (y₀ e : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / (N : ℝ)) * ∑ n : Fin N, (@inner ℝ _ _ (x n - y₀) e / ‖x n - y₀‖) ^ 2

/-- Definitional unfolding of `sliceSensitivity`. -/
lemma sliceSensitivity_def {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (y₀ e : EuclideanSpace ℝ (Fin 3)) :
    sliceSensitivity x y₀ e =
      (1 / (N : ℝ)) * ∑ n : Fin N, (@inner ℝ _ _ (x n - y₀) e / ‖x n - y₀‖) ^ 2 := rfl

/-- Nonnegativity of `sliceSensitivity`. -/
lemma sliceSensitivity_nonneg {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (y₀ e : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ sliceSensitivity x y₀ e :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Canonical first positive half-maximum crossing `t > 0` along the ray `y₀ + t • e`, where
`2 / ‖ρ₀‖ ≤ F_ε(y₀ + t • e)` (so `1 / F_ε(y₀ + t • e) = ‖ρ₀‖ / 2` in the asymptotic regime). -/
def sliceFWHM (M : ℕ) {N : ℕ} (ω₀ β c : ℝ) (ρ₀ : ℂ) (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (y₀ e : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ 2 / ‖ρ₀‖ ≤
    fullFunctionalF N M ‖ρ₀‖ ε (fun n ↦ ‖x n - y₀‖ ^ 2 / ‖x n - (y₀ + t • e)‖ ^ 2)
      (equispacedFreqs ω₀ β M) (fun n ↦ 2 * (‖x n - (y₀ + t • e)‖ - ‖x n - y₀‖) / c)}

/-- Definitional unfolding of `sliceFWHM`. -/
lemma sliceFWHM_def (M : ℕ) {N : ℕ} (ω₀ β c : ℝ) (ρ₀ : ℂ) (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (y₀ e : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) :
    sliceFWHM M ω₀ β c ρ₀ x y₀ e ε =
      sInf {t : ℝ | 0 < t ∧ 2 / ‖ρ₀‖ ≤
        fullFunctionalF N M ‖ρ₀‖ ε (fun n ↦ ‖x n - y₀‖ ^ 2 / ‖x n - (y₀ + t • e)‖ ^ 2)
          (equispacedFreqs ω₀ β M)
          (fun n ↦ 2 * (‖x n - (y₀ + t • e)‖ - ‖x n - y₀‖) / c)} := rfl

private lemma norm_sub_sq_add_smul (u e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1) (t : ℝ) :
    ‖u - t • e‖ ^ 2 - ‖u‖ ^ 2 = t ^ 2 - 2 * t * @inner ℝ _ _ u e := by
  rw [norm_sub_sq_real u (t • e), norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs,
    inner_smul_right]
  ring

private lemma slice_continuousOn {M N : ℕ} (hM : 0 < M) (absρ₀ ε : ℝ)
    (ω_freq : Fin M → ℝ) (c : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (y₀ e : EuclideanSpace ℝ (Fin 3)) {a b : ℝ} (hneq : ∀ t ∈ Set.Icc a b, ∀ n, x n ≠ y₀ + t • e) :
    ContinuousOn (fun t : ℝ ↦
      fullFunctionalF N M absρ₀ ε (fun n ↦ ‖x n - y₀‖ ^ 2 / ‖x n - (y₀ + t • e)‖ ^ 2)
        ω_freq (fun n ↦ 2 * (‖x n - (y₀ + t • e)‖ - ‖x n - y₀‖) / c)) (Set.Icc a b) := by
  have heq : (fun t : ℝ ↦
      fullFunctionalF N M absρ₀ ε (fun n ↦ ‖x n - y₀‖ ^ 2 / ‖x n - (y₀ + t • e)‖ ^ 2)
        ω_freq (fun n ↦ 2 * (‖x n - (y₀ + t • e)‖ - ‖x n - y₀‖) / c)) =
      fun t : ℝ ↦ (1 / absρ₀) * ((1 / (N : ℝ)) * ∑ n : Fin N,
        (ε⁻¹ - (ε⁻¹ - 1) * phiSqReal ω_freq (2 * (‖x n - (y₀ + t • e)‖ - ‖x n - y₀‖) / c)) *
          (‖x n - y₀‖ ^ 2 / ‖x n - (y₀ + t • e)‖ ^ 2)) := by
    ext t; rw [fullFunctionalF_def]; congr 2
    exact Finset.sum_congr rfl fun n _ ↦ by rw [phiSqExact_eq_phiSqReal hM]
  rw [heq]
  refine ContinuousOn.const_mul (ContinuousOn.const_mul
    (continuousOn_finsetSum Finset.univ fun n _ ↦ ?_) _) _
  have hnorm_cont : Continuous (fun t : ℝ ↦ ‖x n - (y₀ + t • e)‖) :=
    (continuous_const.sub (continuous_const.add (continuous_id.smul continuous_const))).norm
  have hphi_cont : Continuous (fun t : ℝ ↦
      phiSqReal ω_freq (2 * (‖x n - (y₀ + t • e)‖ - ‖x n - y₀‖) / c)) := by
    simp_rw [phiSqReal_def]
    exact (continuous_finsetSum Finset.univ fun m _ ↦
      continuous_finsetSum Finset.univ fun k _ ↦
        Real.continuous_cos.comp (continuous_const.mul
          (((hnorm_cont.sub continuous_const).const_mul 2).div_const c))).const_mul _
  refine ContinuousOn.mul (continuousOn_const.sub (continuousOn_const.mul hphi_cont.continuousOn))
    (ContinuousOn.div continuousOn_const (hnorm_cont.pow 2).continuousOn fun t ht ↦ ?_)
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hneq t ht n)))

/-- Non-asymptotic uniform local quadratic approximation error bound for `sliceFWHM`. -/
def sliceErrorBound (B c : ℝ) (M : ℕ) (r_min μ_max s_max ε : ℝ) : ℝ :=
  let α := stretchedAlpha B M
  let Cτ := 8 / (3 * c * r_min)
  let Kτ := 2 * s_max * μ_max / c + Cτ * s_max ^ 2 * Real.sqrt ε
  (1 + α * Kτ ^ 2 + (2 / 3) * Real.pi ^ 4 * B ^ 4 * Kτ ^ 4 * ε) *
      (8 * s_max * Real.sqrt ε / r_min) +
    α * (4 * s_max * μ_max / c + Cτ * s_max ^ 2 * Real.sqrt ε) * Cτ * s_max ^ 2 * Real.sqrt ε +
    (2 / 3) * Real.pi ^ 4 * B ^ 4 * Kτ ^ 4 * ε

/-- Definitional unfolding of `sliceErrorBound`. -/
lemma sliceErrorBound_def (B c : ℝ) (M : ℕ) (r_min μ_max s_max ε : ℝ) :
    sliceErrorBound B c M r_min μ_max s_max ε =
      let α := stretchedAlpha B M
      let Cτ := 8 / (3 * c * r_min)
      let Kτ := 2 * s_max * μ_max / c + Cτ * s_max ^ 2 * Real.sqrt ε
      (1 + α * Kτ ^ 2 + (2 / 3) * Real.pi ^ 4 * B ^ 4 * Kτ ^ 4 * ε) *
          (8 * s_max * Real.sqrt ε / r_min) +
        α * (4 * s_max * μ_max / c + Cτ * s_max ^ 2 * Real.sqrt ε) * Cτ * s_max ^ 2 *
          Real.sqrt ε +
        (2 / 3) * Real.pi ^ 4 * B ^ 4 * Kτ ^ 4 * ε := rfl

/-- Nonnegativity of `sliceErrorBound` under standard positive/nonnegative parameter signs. -/
lemma sliceErrorBound_nonneg {B c : ℝ} {M : ℕ} (hM : 2 ≤ M) (hc : 0 ≤ c)
    {r_min μ_max s_max ε : ℝ} (hr : 0 ≤ r_min) (hμ : 0 ≤ μ_max) (hs : 0 ≤ s_max)
    (hε : 0 ≤ ε) :
    0 ≤ sliceErrorBound B c M r_min μ_max s_max ε := by
  rw [sliceErrorBound_def]
  have hα : 0 ≤ stretchedAlpha B M := stretchedAlpha_nonneg B hM
  positivity

private lemma slice_uniform_error_bound {M N : ℕ} (hN : 0 < N) (hM : 2 ≤ M)
    (ω₀ β B c : ℝ) (hbw : ω₀ * β = 2 * Real.pi * B) (hc : 0 < c)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y₀ e : EuclideanSpace ℝ (Fin 3))
    (he : ‖e‖ = 1) (hx : ∀ n, x n ≠ y₀) {r_min μ_max s_max ε : ℝ}
    (hr_min : ∀ n, r_min ≤ ‖x n - y₀‖) (hr_pos : 0 < r_min)
    (hμ_nn : 0 ≤ μ_max) (hμ : ∀ n, |@inner ℝ _ _ (x n - y₀) e| / ‖x n - y₀‖ ≤ μ_max)
    (hs_max : 0 ≤ s_max) (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hstep : s_max * Real.sqrt ε ≤ r_min / 2) :
    let α := stretchedAlpha B M
    let κ := sliceSensitivity x y₀ e
    let A := α * (4 / c ^ 2) * κ
    let E₀ := sliceErrorBound B c M r_min μ_max s_max ε
    (∀ t, 0 ≤ t → t ≤ s_max * Real.sqrt ε → ∀ n, x n ≠ y₀ + t • e) ∧
    (∀ s, 0 ≤ s → s ≤ s_max →
      let t := s * Real.sqrt ε
      let Fval := fullFunctionalF N M 1 ε (fun n ↦ ‖x n - y₀‖ ^ 2 / ‖x n - (y₀ + t • e)‖ ^ 2)
        (equispacedFreqs ω₀ β M) (fun n ↦ 2 * (‖x n - (y₀ + t • e)‖ - ‖x n - y₀‖) / c)
      |Fval - (1 + A * s ^ 2)| ≤ E₀ + A * s_max ^ 2 * ε) := by
  intro α κ A E₀
  let Cτ := 8 / (3 * c * r_min)
  let Kτ := 2 * s_max * μ_max / c + Cτ * s_max ^ 2 * Real.sqrt ε
  have hM_pos : 0 < M := lt_of_lt_of_le (by omega) hM
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hα_nn : 0 ≤ α := stretchedAlpha_nonneg B hM
  have hκ_nn : 0 ≤ κ := sliceSensitivity_nonneg x y₀ e
  have hA_nn : 0 ≤ A := mul_nonneg (mul_nonneg hα_nn (by positivity)) hκ_nn
  have hneq : ∀ t, 0 ≤ t → t ≤ s_max * Real.sqrt ε → ∀ n, x n ≠ y₀ + t • e := by
    intro t ht0 htb n heq
    have h1 : ‖x n - y₀‖ = t := by
      have hsub : x n - y₀ = t • e := by rw [heq]; simp
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, he, mul_one]
    linarith [hr_min n]
  refine ⟨hneq, fun s hs0 hs_le ↦ ?_⟩
  intro t Fval
  have ht0 : 0 ≤ t := mul_nonneg hs0 (Real.sqrt_nonneg ε)
  have htb : t ≤ s_max * Real.sqrt ε := mul_le_mul_of_nonneg_right hs_le (Real.sqrt_nonneg ε)
  have ht_half : t ≤ r_min / 2 := htb.trans hstep
  have hsq_rt : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε_pos.le
  let g_ratio : Fin N → ℝ := fun n ↦ ‖x n - y₀‖ ^ 2 / ‖x n - (y₀ + t • e)‖ ^ 2
  let Δτ : Fin N → ℝ := fun n ↦ 2 * (‖x n - (y₀ + t • e)‖ - ‖x n - y₀‖) / c
  have hr_bd : ∀ n : Fin N, r_min / 2 ≤ ‖x n - (y₀ + t • e)‖ ∧
      (3 / 2) * r_min ≤ ‖x n - (y₀ + t • e)‖ + ‖x n - y₀‖ := fun n ↦ by
    have htri : ‖x n - y₀‖ - t ≤ ‖x n - (y₀ + t • e)‖ := by
      have hid : (x n - y₀) - t • e = x n - (y₀ + t • e) := by abel
      calc ‖x n - y₀‖ - t = ‖x n - y₀‖ - ‖t • e‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, he, mul_one]
        _ ≤ ‖(x n - y₀) - t • e‖ := norm_sub_norm_le _ _
        _ = ‖x n - (y₀ + t • e)‖ := by rw [hid]
    have hlow : r_min / 2 ≤ ‖x n - (y₀ + t • e)‖ := by linarith [hr_min n]
    exact ⟨hlow, by linarith [hr_min n]⟩
  have hgr_bd : ∀ n : Fin N, |g_ratio n - 1| ≤ 8 * s_max * Real.sqrt ε / r_min := fun n ↦ by
    have hrn_pos : 0 < ‖x n - (y₀ + t • e)‖ := lt_of_lt_of_le (by linarith) (hr_bd n).1
    have hr₀_nn : 0 ≤ ‖x n - y₀‖ := norm_nonneg _
    have hdiff_r : |‖x n - y₀‖ - ‖x n - (y₀ + t • e)‖| ≤ t := by
      have hid : (x n - y₀) - (x n - (y₀ + t • e)) = t • e := by abel
      calc |‖x n - y₀‖ - ‖x n - (y₀ + t • e)‖|
          ≤ ‖(x n - y₀) - (x n - (y₀ + t • e))‖ := abs_norm_sub_norm_le _ _
        _ = t := by rw [hid, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, he, mul_one]
    have hsum_r : ‖x n - y₀‖ + ‖x n - (y₀ + t • e)‖ ≤ 2 * ‖x n - (y₀ + t • e)‖ + t := by
      linarith [(abs_le.mp hdiff_r).2]
    have hprod_le : |‖x n - y₀‖ ^ 2 - ‖x n - (y₀ + t • e)‖ ^ 2| ≤
        t * (2 * ‖x n - (y₀ + t • e)‖ + t) := by
      rw [show ‖x n - y₀‖ ^ 2 - ‖x n - (y₀ + t • e)‖ ^ 2 =
          (‖x n - y₀‖ - ‖x n - (y₀ + t • e)‖) * (‖x n - y₀‖ + ‖x n - (y₀ + t • e)‖) by ring,
        abs_mul, abs_of_nonneg (add_nonneg hr₀_nn hrn_pos.le)]
      exact mul_le_mul hdiff_r hsum_r (add_nonneg hr₀_nn hrn_pos.le) ht0
    have ht_le_rn : t ≤ ‖x n - (y₀ + t • e)‖ := ht_half.trans (hr_bd n).1
    calc |g_ratio n - 1|
        = |‖x n - y₀‖ ^ 2 - ‖x n - (y₀ + t • e)‖ ^ 2| / ‖x n - (y₀ + t • e)‖ ^ 2 := by
          dsimp only [g_ratio]
          rw [show ‖x n - y₀‖ ^ 2 / ‖x n - (y₀ + t • e)‖ ^ 2 - 1 =
              (‖x n - y₀‖ ^ 2 - ‖x n - (y₀ + t • e)‖ ^ 2) / ‖x n - (y₀ + t • e)‖ ^ 2 by
            field_simp [hrn_pos.ne'], abs_div, abs_of_pos (sq_pos_of_pos hrn_pos)]
      _ ≤ (t * (2 * ‖x n - (y₀ + t • e)‖ + t)) / ‖x n - (y₀ + t • e)‖ ^ 2 :=
          div_le_div_of_nonneg_right hprod_le (sq_nonneg _)
      _ ≤ (t * (3 * ‖x n - (y₀ + t • e)‖)) / ‖x n - (y₀ + t • e)‖ ^ 2 := by
          gcongr; linarith
      _ = 3 * t / ‖x n - (y₀ + t • e)‖ := by field_simp [hrn_pos.ne']
      _ ≤ 3 * (s_max * Real.sqrt ε) / (r_min / 2) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) (hr_bd n).1
      _ ≤ 8 * s_max * Real.sqrt ε / r_min := by
          rw [show 3 * (s_max * Real.sqrt ε) / (r_min / 2) =
              6 * s_max * Real.sqrt ε / r_min by ring]
          exact div_le_div_of_nonneg_right (by linarith [mul_nonneg hs_max (Real.sqrt_nonneg ε)])
            hr_pos.le
  have hτ_err : ∀ n : Fin N,
      let linτ := -2 * t * (@inner ℝ _ _ (x n - y₀) e / ‖x n - y₀‖) / c
      |Δτ n - linτ| ≤ Cτ * t ^ 2 ∧ |linτ| ≤ (2 * s_max * μ_max / c) * Real.sqrt ε ∧
        |Δτ n| ≤ Kτ * Real.sqrt ε := by
    intro n linτ
    have hr₀_pos : 0 < ‖x n - y₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hx n))
    have hrn_nn : 0 ≤ ‖x n - (y₀ + t • e)‖ := norm_nonneg _
    have hsum_pos : 0 < ‖x n - (y₀ + t • e)‖ + ‖x n - y₀‖ := by linarith
    have hid_sub : x n - (y₀ + t • e) = (x n - y₀) - t • e := by abel
    have hnum_diff : ‖x n - (y₀ + t • e)‖ - ‖x n - y₀‖ =
        (t ^ 2 - 2 * t * @inner ℝ _ _ (x n - y₀) e) /
          (‖x n - (y₀ + t • e)‖ + ‖x n - y₀‖) := by
      have hsq : ‖x n - (y₀ + t • e)‖ ^ 2 - ‖x n - y₀‖ ^ 2 =
          t ^ 2 - 2 * t * @inner ℝ _ _ (x n - y₀) e := by
        rw [hid_sub]; exact norm_sub_sq_add_smul (x n - y₀) e he t
      rw [← hsq]; field_simp [hsum_pos.ne']; ring
    have hlin_diff : Δτ n - linτ =
        (2 / c) * (t ^ 2 / (‖x n - (y₀ + t • e)‖ + ‖x n - y₀‖) +
          t * @inner ℝ _ _ (x n - y₀) e * (‖x n - (y₀ + t • e)‖ - ‖x n - y₀‖) /
            (‖x n - y₀‖ * (‖x n - (y₀ + t • e)‖ + ‖x n - y₀‖))) := by
      dsimp only [Δτ, linτ]
      conv_lhs => rw [hnum_diff]
      field_simp [hc.ne', hsum_pos.ne', hr₀_pos.ne']; ring
    have hcs : |@inner ℝ _ _ (x n - y₀) e| ≤ ‖x n - y₀‖ := by
      simpa [he] using abs_real_inner_le_norm (x n - y₀) e
    have hdiff_r : |‖x n - (y₀ + t • e)‖ - ‖x n - y₀‖| ≤ t := by
      have hid2 : (x n - (y₀ + t • e)) - (x n - y₀) = (-t) • e := by simp [hid_sub]
      calc |‖x n - (y₀ + t • e)‖ - ‖x n - y₀‖|
          ≤ ‖(x n - (y₀ + t • e)) - (x n - y₀)‖ := abs_norm_sub_norm_le _ _
        _ = t := by rw [hid2, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht0, he, mul_one]
    have hden_ge : (3 / 2) * r_min ≤ ‖x n - (y₀ + t • e)‖ + ‖x n - y₀‖ := (hr_bd n).2
    have hterm1 : |t ^ 2 / (‖x n - (y₀ + t • e)‖ + ‖x n - y₀‖)| ≤ t ^ 2 / ((3 / 2) * r_min) := by
      rw [abs_div, abs_of_nonneg (sq_nonneg t), abs_of_pos hsum_pos]
      exact div_le_div₀ (sq_nonneg t) le_rfl (by positivity) hden_ge
    have hterm2 : |t * @inner ℝ _ _ (x n - y₀) e * (‖x n - (y₀ + t • e)‖ - ‖x n - y₀‖) /
        (‖x n - y₀‖ * (‖x n - (y₀ + t • e)‖ + ‖x n - y₀‖))| ≤ t ^ 2 / ((3 / 2) * r_min) := by
      rw [abs_div, abs_of_pos (mul_pos hr₀_pos hsum_pos), abs_mul, abs_mul, abs_of_nonneg ht0]
      have hnum : t * |@inner ℝ _ _ (x n - y₀) e| * |‖x n - (y₀ + t • e)‖ - ‖x n - y₀‖| ≤
          ‖x n - y₀‖ * t ^ 2 := by
        calc t * |@inner ℝ _ _ (x n - y₀) e| * |‖x n - (y₀ + t • e)‖ - ‖x n - y₀‖|
            ≤ t * ‖x n - y₀‖ * t := by gcongr
          _ = ‖x n - y₀‖ * t ^ 2 := by ring
      calc (t * |@inner ℝ _ _ (x n - y₀) e| * |‖x n - (y₀ + t • e)‖ - ‖x n - y₀‖|) /
            (‖x n - y₀‖ * (‖x n - (y₀ + t • e)‖ + ‖x n - y₀‖))
          ≤ (‖x n - y₀‖ * t ^ 2) / (‖x n - y₀‖ * ((3 / 2) * r_min)) :=
            div_le_div₀ (by positivity) hnum (by positivity)
              (mul_le_mul_of_nonneg_left hden_ge hr₀_pos.le)
        _ = t ^ 2 / ((3 / 2) * r_min) := by field_simp [hr₀_pos.ne']
    have herr1 : |Δτ n - linτ| ≤ Cτ * t ^ 2 := by
      rw [hlin_diff, abs_mul, abs_of_pos (by positivity : 0 < 2 / c)]
      have hsum_abs := (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
      calc (2 / c) * |t ^ 2 / _ + _| ≤ (2 / c) * (t ^ 2 / ((3 / 2) * r_min) +
              t ^ 2 / ((3 / 2) * r_min)) := mul_le_mul_of_nonneg_left hsum_abs (by positivity)
        _ = Cτ * t ^ 2 := by dsimp only [Cτ]; ring
    have hlin_abs : |linτ| ≤ (2 * s_max * μ_max / c) * Real.sqrt ε := by
      dsimp only [linτ]
      rw [abs_div, abs_of_pos hc, abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg ht0,
        abs_div, abs_of_pos hr₀_pos]
      have hfrac : |@inner ℝ _ _ (x n - y₀) e| / ‖x n - y₀‖ ≤ μ_max := hμ n
      calc 2 * t * (|@inner ℝ _ _ (x n - y₀) e| / ‖x n - y₀‖) / c
          ≤ 2 * (s_max * Real.sqrt ε) * μ_max / c := by gcongr
        _ = (2 * s_max * μ_max / c) * Real.sqrt ε := by ring
    have herr2 : |Δτ n| ≤ Kτ * Real.sqrt ε := by
      calc |Δτ n| ≤ |linτ| + |Δτ n - linτ| := by
            simpa [sub_eq_add_neg, add_comm] using abs_add_le linτ (Δτ n - linτ)
        _ ≤ (2 * s_max * μ_max / c) * Real.sqrt ε + Cτ * (s_max * Real.sqrt ε) ^ 2 := by
            gcongr; exact herr1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 htb 2)
              (by positivity))
        _ = Kτ * Real.sqrt ε := by
            dsimp only [Kτ]; rw [add_mul, mul_pow, mul_assoc (Cτ * s_max ^ 2), ← sq, hsq_rt]; ring
    exact ⟨herr1, hlin_abs, herr2⟩
  have hfac_err : ∀ n : Fin N,
      let linτ := -2 * t * (@inner ℝ _ _ (x n - y₀) e / ‖x n - y₀‖) / c
      let q_n := 1 + α * linτ ^ 2 / ε
      let f_n := ε⁻¹ - (ε⁻¹ - 1) * phiSqExact (equispacedFreqs ω₀ β M) Δτ n
      |f_n - q_n + α * linτ ^ 2| ≤
          α * (4 * s_max * μ_max / c + Cτ * s_max ^ 2 * Real.sqrt ε) * Cτ * s_max ^ 2 *
            Real.sqrt ε +
          (2 / 3) * Real.pi ^ 4 * B ^ 4 * Kτ ^ 4 * ε ∧
        |f_n| ≤ 1 + α * Kτ ^ 2 + (2 / 3) * Real.pi ^ 4 * B ^ 4 * Kτ ^ 4 * ε := by
    intro n linτ q_n f_n
    obtain ⟨h1, hlin_abs, h2⟩ := hτ_err n
    have hphi := phiSqExact_equispaced_taylor hM ω₀ β B hbw Δτ n
    have hΔsq : Δτ n ^ 2 ≤ Kτ ^ 2 * ε := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h2 2
      rwa [sq_abs, mul_pow, hsq_rt] at hsq
    have hΔ4 : Δτ n ^ 4 ≤ Kτ ^ 4 * ε ^ 2 := by
      have hsq : (Δτ n ^ 2) ^ 2 ≤ (Kτ ^ 2 * ε) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hΔsq 2
      simpa [← pow_mul, mul_pow] using hsq
    have h1m_bd : |1 - phiSqExact (equispacedFreqs ω₀ β M) Δτ n - α * Δτ n ^ 2| ≤
        (2 / 3) * Real.pi ^ 4 * B ^ 4 * Kτ ^ 4 * ε ^ 2 := by
      rw [show 1 - phiSqExact (equispacedFreqs ω₀ β M) Δτ n - α * Δτ n ^ 2 =
          -(phiSqExact (equispacedFreqs ω₀ β M) Δτ n - (1 - α * Δτ n ^ 2)) by ring, abs_neg]
      calc |phiSqExact (equispacedFreqs ω₀ β M) Δτ n - (1 - α * Δτ n ^ 2)|
          ≤ (2 / 3) * Real.pi ^ 4 * B ^ 4 * Δτ n ^ 4 := hphi
        _ ≤ (2 / 3) * Real.pi ^ 4 * B ^ 4 * (Kτ ^ 4 * ε ^ 2) := by
            exact mul_le_mul_of_nonneg_left hΔ4 (by positivity)
        _ = (2 / 3) * Real.pi ^ 4 * B ^ 4 * Kτ ^ 4 * ε ^ 2 := by ring
    have hf_eq : f_n - 1 = (ε⁻¹ - 1) * (1 - phiSqExact (equispacedFreqs ω₀ β M) Δτ n) := by
      dsimp only [f_n]; ring
    have hf_nn : 0 ≤ f_n := by
      have h1m : 0 ≤ 1 - phiSqExact (equispacedFreqs ω₀ β M) Δτ n :=
        sub_nonneg.mpr (phiSqExact_le_one hM_pos _ _ _)
      have hε1 : 0 ≤ ε⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hε_pos).mpr hε_le)
      linarith [mul_nonneg hε1 h1m]
    have hf_abs : |f_n| ≤ 1 + α * Kτ ^ 2 + (2 / 3) * Real.pi ^ 4 * B ^ 4 * Kτ ^ 4 * ε := by
      rw [abs_of_nonneg hf_nn]
      have h1m_le : 1 - phiSqExact (equispacedFreqs ω₀ β M) Δτ n ≤
          α * Δτ n ^ 2 + (2 / 3) * Real.pi ^ 4 * B ^ 4 * Kτ ^ 4 * ε ^ 2 :=
        by linarith [(abs_le.mp h1m_bd).2]
      have h1m_nn : 0 ≤ 1 - phiSqExact (equispacedFreqs ω₀ β M) Δτ n :=
        sub_nonneg.mpr (phiSqExact_le_one hM_pos _ _ _)
      have hmul := mul_le_mul (by linarith : ε⁻¹ - 1 ≤ ε⁻¹) h1m_le h1m_nn (by positivity)
      rw [mul_add, ← hf_eq] at hmul
      have hs1 : ε⁻¹ * (α * Δτ n ^ 2) ≤ α * Kτ ^ 2 := by
        calc ε⁻¹ * (α * Δτ n ^ 2) ≤ ε⁻¹ * (α * (Kτ ^ 2 * ε)) := by gcongr
          _ = α * Kτ ^ 2 := by field_simp [hε_pos.ne']
      have hs2 : ε⁻¹ * ((2 / 3) * Real.pi ^ 4 * B ^ 4 * Kτ ^ 4 * ε ^ 2) =
          (2 / 3) * Real.pi ^ 4 * B ^ 4 * Kτ ^ 4 * ε := by field_simp [hε_pos.ne']
      linarith
    have hsq_diff : |Δτ n ^ 2 - linτ ^ 2| ≤
        (4 * s_max * μ_max / c + Cτ * s_max ^ 2 * Real.sqrt ε) * Cτ * s_max ^ 2 *
          (Real.sqrt ε * ε) := by
      have hsum_τ : |Δτ n + linτ| ≤
          (4 * s_max * μ_max / c + Cτ * s_max ^ 2 * Real.sqrt ε) * Real.sqrt ε := by
        calc |Δτ n + linτ| ≤ |Δτ n| + |linτ| := abs_add_le _ _
          _ ≤ Kτ * Real.sqrt ε + (2 * s_max * μ_max / c) * Real.sqrt ε :=
              add_le_add h2 hlin_abs
          _ = (4 * s_max * μ_max / c + Cτ * s_max ^ 2 * Real.sqrt ε) * Real.sqrt ε := by
              dsimp only [Kτ]; ring
      have ht_le_sq : t ^ 2 ≤ s_max ^ 2 * ε := by
        dsimp only [t]; rw [mul_pow, hsq_rt]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs0 hs_le 2) hε_pos.le
      have herr_t : |Δτ n - linτ| ≤ Cτ * s_max ^ 2 * ε :=
        (h1.trans (mul_le_mul_of_nonneg_left ht_le_sq (by positivity))).trans_eq (by ring)
      rw [show Δτ n ^ 2 - linτ ^ 2 = (Δτ n + linτ) * (Δτ n - linτ) by ring, abs_mul]
      calc |Δτ n + linτ| * |Δτ n - linτ|
          ≤ ((4 * s_max * μ_max / c + Cτ * s_max ^ 2 * Real.sqrt ε) * Real.sqrt ε) *
              (Cτ * s_max ^ 2 * ε) :=
            mul_le_mul hsum_τ herr_t (abs_nonneg _) (by positivity)
        _ = (4 * s_max * μ_max / c + Cτ * s_max ^ 2 * Real.sqrt ε) * Cτ * s_max ^ 2 *
              (Real.sqrt ε * ε) := by ring
    have heps_diff : |f_n - q_n + α * linτ ^ 2| ≤
        α * (4 * s_max * μ_max / c + Cτ * s_max ^ 2 * Real.sqrt ε) * Cτ * s_max ^ 2 *
          Real.sqrt ε +
          (2 / 3) * Real.pi ^ 4 * B ^ 4 * Kτ ^ 4 * ε := by
      have hid : f_n - q_n + α * linτ ^ 2 =
          (ε⁻¹ - 1) * (1 - phiSqExact (equispacedFreqs ω₀ β M) Δτ n - α * Δτ n ^ 2) +
            (ε⁻¹ - 1) * (α * (Δτ n ^ 2 - linτ ^ 2)) := by
        rw [show f_n - q_n + α * linτ ^ 2 = (f_n - 1) - α * linτ ^ 2 / ε + α * linτ ^ 2 from by
          dsimp only [q_n]; ring, hf_eq]
        field_simp [hε_pos.ne']; ring
      have hterm1 : |(ε⁻¹ - 1) * (1 - phiSqExact (equispacedFreqs ω₀ β M) Δτ n - α * Δτ n ^ 2)| ≤
          (2 / 3) * Real.pi ^ 4 * B ^ 4 * Kτ ^ 4 * ε := by
        have hε_bd : |ε⁻¹ - 1| ≤ ε⁻¹ := by
          rw [abs_of_nonneg (sub_nonneg.mpr ((one_le_inv₀ hε_pos).mpr hε_le))]; linarith
        rw [abs_mul]
        calc |ε⁻¹ - 1| * |1 - phiSqExact _ _ _ - α * Δτ n ^ 2|
            ≤ ε⁻¹ * ((2 / 3) * Real.pi ^ 4 * B ^ 4 * Kτ ^ 4 * ε ^ 2) :=
              mul_le_mul hε_bd h1m_bd (abs_nonneg _) (by positivity)
          _ = (2 / 3) * Real.pi ^ 4 * B ^ 4 * Kτ ^ 4 * ε := by field_simp [hε_pos.ne']
      have hterm2 : |(ε⁻¹ - 1) * (α * (Δτ n ^ 2 - linτ ^ 2))| ≤
          α * (4 * s_max * μ_max / c + Cτ * s_max ^ 2 * Real.sqrt ε) * Cτ * s_max ^ 2 *
            Real.sqrt ε := by
        have hε_bd : |ε⁻¹ - 1| ≤ ε⁻¹ := by
          rw [abs_of_nonneg (sub_nonneg.mpr ((one_le_inv₀ hε_pos).mpr hε_le))]; linarith
        rw [abs_mul, abs_mul, abs_of_nonneg hα_nn]
        calc |ε⁻¹ - 1| * (α * |Δτ n ^ 2 - linτ ^ 2|)
            ≤ ε⁻¹ * (α * ((4 * s_max * μ_max / c + Cτ * s_max ^ 2 * Real.sqrt ε) * Cτ *
                s_max ^ 2 * (Real.sqrt ε * ε))) :=
              mul_le_mul hε_bd (mul_le_mul_of_nonneg_left hsq_diff hα_nn) (by positivity)
                (by positivity)
          _ = α * (4 * s_max * μ_max / c + Cτ * s_max ^ 2 * Real.sqrt ε) * Cτ * s_max ^ 2 *
                Real.sqrt ε := by field_simp [hε_pos.ne']
      calc |f_n - q_n + α * linτ ^ 2|
          = |(ε⁻¹ - 1) * (1 - phiSqExact (equispacedFreqs ω₀ β M) Δτ n - α * Δτ n ^ 2) +
              (ε⁻¹ - 1) * (α * (Δτ n ^ 2 - linτ ^ 2))| := by rw [hid]
        _ ≤ _ := (abs_add_le _ _).trans (by linarith [hterm1, hterm2])
    exact ⟨heps_diff, hf_abs⟩
  have havg_q : (1 / (N : ℝ)) * ∑ n : Fin N,
      (1 + α * (-2 * t * (@inner ℝ _ _ (x n - y₀) e / ‖x n - y₀‖) / c) ^ 2 / ε) =
      1 + A * s ^ 2 := by
    have hpt : ∀ n : Fin N,
        1 + α * (-2 * t * (@inner ℝ _ _ (x n - y₀) e / ‖x n - y₀‖) / c) ^ 2 / ε =
          1 + α * (4 / c ^ 2) * s ^ 2 * (@inner ℝ _ _ (x n - y₀) e / ‖x n - y₀‖) ^ 2 := fun n ↦ by
      dsimp only [t]
      calc 1 + α * (-2 * (s * Real.sqrt ε) *
              (@inner ℝ _ _ (x n - y₀) e / ‖x n - y₀‖) / c) ^ 2 / ε
          = 1 + α * (4 / c ^ 2) * s ^ 2 * (Real.sqrt ε ^ 2 / ε) *
              (@inner ℝ _ _ (x n - y₀) e / ‖x n - y₀‖) ^ 2 := by ring
        _ = 1 + α * (4 / c ^ 2) * s ^ 2 * (@inner ℝ _ _ (x n - y₀) e / ‖x n - y₀‖) ^ 2 := by
            rw [hsq_rt, div_self hε_pos.ne', mul_one]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, mul_add]
    rw [show (1 / (N : ℝ)) * ((N : ℝ) * 1) = 1 by field_simp [hN_pos.ne']]
    dsimp only [A, κ, sliceSensitivity]; ring
  have havg_lin : (1 / (N : ℝ)) * ∑ n : Fin N,
      α * (-2 * t * (@inner ℝ _ _ (x n - y₀) e / ‖x n - y₀‖) / c) ^ 2 =
      A * s ^ 2 * ε := by
    have hpt : ∀ n : Fin N,
        α * (-2 * t * (@inner ℝ _ _ (x n - y₀) e / ‖x n - y₀‖) / c) ^ 2 =
          α * (4 / c ^ 2) * (s ^ 2 * ε) *
            (@inner ℝ _ _ (x n - y₀) e / ‖x n - y₀‖) ^ 2 := fun n ↦ by
      dsimp only [t]
      calc α * (-2 * (s * Real.sqrt ε) * (@inner ℝ _ _ (x n - y₀) e / ‖x n - y₀‖) / c) ^ 2
          = α * (4 / c ^ 2) * (s ^ 2 * Real.sqrt ε ^ 2) *
              (@inner ℝ _ _ (x n - y₀) e / ‖x n - y₀‖) ^ 2 := by ring
        _ = _ := by rw [hsq_rt]
    simp_rw [hpt, ← Finset.mul_sum]
    dsimp only [A, κ, sliceSensitivity]; ring
  let errTerm : Fin N → ℝ := fun n ↦
    (ε⁻¹ - (ε⁻¹ - 1) * phiSqExact (equispacedFreqs ω₀ β M) Δτ n) * (g_ratio n - 1) +
      ((ε⁻¹ - (ε⁻¹ - 1) * phiSqExact (equispacedFreqs ω₀ β M) Δτ n) -
        (1 + α * (-2 * t * (@inner ℝ _ _ (x n - y₀) e / ‖x n - y₀‖) / c) ^ 2 / ε) +
        α * (-2 * t * (@inner ℝ _ _ (x n - y₀) e / ‖x n - y₀‖) / c) ^ 2)
  have hF_split : Fval - (1 + A * s ^ 2) =
      (1 / (N : ℝ)) * ∑ n : Fin N, errTerm n - A * s ^ 2 * ε := by
    dsimp only [Fval, errTerm]
    rw [fullFunctionalF_def, ← havg_q, ← havg_lin]
    simp only [one_div, inv_one, one_mul]
    rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 2; ext n; dsimp only [Δτ, g_ratio]; ring
  have herr_pt : ∀ n : Fin N, |errTerm n| ≤ E₀ := fun n ↦ by
    obtain ⟨heps_d, hf_a⟩ := hfac_err n
    have hg_d := hgr_bd n
    dsimp only [errTerm]
    calc |_ * (g_ratio n - 1) + _|
        ≤ |_ * (g_ratio n - 1)| + |_| := abs_add_le _ _
      _ = |_| * |g_ratio n - 1| + |_| := by rw [abs_mul]
      _ ≤ (1 + α * Kτ ^ 2 + (2 / 3) * Real.pi ^ 4 * B ^ 4 * Kτ ^ 4 * ε) *
              (8 * s_max * Real.sqrt ε / r_min) +
            (α * (4 * s_max * μ_max / c + Cτ * s_max ^ 2 * Real.sqrt ε) * Cτ * s_max ^ 2 *
                Real.sqrt ε +
              (2 / 3) * Real.pi ^ 4 * B ^ 4 * Kτ ^ 4 * ε) :=
          add_le_add (mul_le_mul hf_a hg_d (abs_nonneg _) (by positivity)) heps_d
      _ = E₀ := by dsimp only [E₀, sliceErrorBound, Cτ, Kτ, α]; ring
  have havg_err : |(1 / (N : ℝ)) * ∑ n : Fin N, errTerm n| ≤ E₀ := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (1 / (N : ℝ)) * |∑ n : Fin N, errTerm n|
        ≤ (1 / (N : ℝ)) * ∑ n : Fin N, |errTerm n| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (N : ℝ)) * ∑ _n : Fin N, E₀ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ herr_pt n) (by positivity)
      _ = E₀ := by simp [Finset.sum_const, nsmul_eq_mul, hN_pos.ne']
  have hlin_bd : |A * s ^ 2 * ε| ≤ A * s_max ^ 2 * ε := by
    rw [abs_of_nonneg (by positivity)]
    have hs_sq : s ^ 2 ≤ s_max ^ 2 := pow_le_pow_left₀ hs0 hs_le 2
    gcongr
  calc |Fval - (1 + A * s ^ 2)|
      = |(1 / (N : ℝ)) * ∑ n : Fin N, errTerm n - A * s ^ 2 * ε| := by rw [hF_split]
    _ ≤ |(1 / (N : ℝ)) * ∑ n : Fin N, errTerm n| + |A * s ^ 2 * ε| := abs_sub _ _
    _ ≤ E₀ + A * s_max ^ 2 * ε := add_le_add havg_err hlin_bd

/-- Direct bridge between `fullFunctionalF` on `equispacedFreqs ω₀ β M` and
`imagingFunctionalFOfData` on single-target Born Prony blocks. -/
theorem fullFunctionalF_equispaced_eq_imagingFunctionalFOfData {M N : ℕ} (hM : 0 < M)
    (ω₀ β c ε : ℝ) {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y₀ y : EuclideanSpace ℝ (Fin 3))
    (hx : ∀ n, x n ≠ y₀) :
    let ω₁ := ω₀ * (1 - β / 2)
    let Δω := ω₀ * β / ((M : ℝ) - 1)
    ((fullFunctionalF N M ‖ρ₀‖ ε (fun n ↦ ‖x n - y₀‖ ^ 2 / ‖x n - y‖ ^ 2)
        (equispacedFreqs ω₀ β M) (fun n ↦ 2 * (‖x n - y‖ - ‖x n - y₀‖) / c) : ℝ) : ℂ) =
      imagingFunctionalFOfData
        (fun n ↦ pronyBlock M (bornSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ (x n) y₀))
        ε 1 (equispacedFreqs ω₀ β M) c x y := by
  intro ω₁ Δω
  have hfreq : equispacedFreqs ω₀ β M = fun m : Fin M ↦ uniformFreq ω₁ Δω m.val := by
    ext m; rw [equispacedFreqs_eq_centeredFreq, centeredFreq_eq_uniformFreq]
  rw [hfreq]
  exact fullFunctionalF_eq_imagingFunctionalFOfData hM ω₁ Δω c ε hρ₀ x y₀ y hx

private lemma fullFunctionalF_at_zero_slice {M N : ℕ} (hN : 0 < N) (hM : 0 < M)
    (absρ₀ ε : ℝ) (ω_freq : Fin M → ℝ) (c : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (y₀ e : EuclideanSpace ℝ (Fin 3)) (hx : ∀ n, x n ≠ y₀) :
    fullFunctionalF N M absρ₀ ε
        (fun n ↦ ‖x n - y₀‖ ^ 2 / ‖x n - (y₀ + (0 : ℝ) • e)‖ ^ 2) ω_freq
        (fun n ↦ 2 * (‖x n - (y₀ + (0 : ℝ) • e)‖ - ‖x n - y₀‖) / c) =
      1 / absρ₀ := by
  have hg : (fun n : Fin N ↦ ‖x n - y₀‖ ^ 2 / ‖x n - (y₀ + (0 : ℝ) • e)‖ ^ 2) = fun _ ↦ 1 := by
    ext n; simp only [zero_smul, add_zero]
    exact div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx n))))
  have hτ : (fun n : Fin N ↦ 2 * (‖x n - (y₀ + (0 : ℝ) • e)‖ - ‖x n - y₀‖) / c) =
      fun _ ↦ 0 := by
    ext n; simp
  rw [hg, hτ]
  exact fullFunctionalF_at_target N M hN hM absρ₀ ε ω_freq

/-- Non-asymptotic specification for `sliceFWHM`: under `hstep` and `err < 1` at
`s_max = √(2 / A)`, `sliceFWHM` is strictly positive, avoids every antenna location, attains exact
half-maximum `1 / F_ε(y₀ + sliceFWHM • e) = ‖ρ₀‖ / 2`, and satisfies the sharp two-sided bound
`√((1 - err) / A) * √ε ≤ sliceFWHM ≤ √((1 + err) / A) * √ε`. -/
theorem sliceFWHM_spec {M N : ℕ} (hN : 0 < N) (hM : 2 ≤ M)
    (ω₀ β B c : ℝ) (hbw : ω₀ * β = 2 * Real.pi * B) (hc : 0 < c)
    {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0) (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (y₀ e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1) (hx : ∀ n, x n ≠ y₀)
    {r_min μ_max ε : ℝ} (hr_pos : 0 < r_min) (hr_min : ∀ n, r_min ≤ ‖x n - y₀‖)
    (hμ_nn : 0 ≤ μ_max) (hμ : ∀ n, |@inner ℝ _ _ (x n - y₀) e| / ‖x n - y₀‖ ≤ μ_max)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hA_pos : 0 < stretchedAlpha B M * (4 / c ^ 2) * sliceSensitivity x y₀ e)
    (hstep : Real.sqrt (2 / (stretchedAlpha B M * (4 / c ^ 2) * sliceSensitivity x y₀ e)) *
      Real.sqrt ε ≤ r_min / 2)
    (herr : sliceErrorBound B c M r_min μ_max
        (Real.sqrt (2 / (stretchedAlpha B M * (4 / c ^ 2) * sliceSensitivity x y₀ e))) ε +
      (stretchedAlpha B M * (4 / c ^ 2) * sliceSensitivity x y₀ e) *
        Real.sqrt (2 / (stretchedAlpha B M * (4 / c ^ 2) * sliceSensitivity x y₀ e)) ^ 2 * ε < 1) :
    let A := stretchedAlpha B M * (4 / c ^ 2) * sliceSensitivity x y₀ e
    let s_max := Real.sqrt (2 / A)
    let err := sliceErrorBound B c M r_min μ_max s_max ε + A * s_max ^ 2 * ε
    let t_star := sliceFWHM M ω₀ β c ρ₀ x y₀ e ε
    0 < t_star ∧ (∀ n, x n ≠ y₀ + t_star • e) ∧
      Real.sqrt ((1 - err) / A) * Real.sqrt ε ≤ t_star ∧
      t_star ≤ Real.sqrt ((1 + err) / A) * Real.sqrt ε ∧
      1 / fullFunctionalF N M ‖ρ₀‖ ε
        (fun n ↦ ‖x n - y₀‖ ^ 2 / ‖x n - (y₀ + t_star • e)‖ ^ 2) (equispacedFreqs ω₀ β M)
        (fun n ↦ 2 * (‖x n - (y₀ + t_star • e)‖ - ‖x n - y₀‖) / c) = ‖ρ₀‖ / 2 := by
  intro A s_max err t_star
  have hM_pos : 0 < M := lt_of_lt_of_le (by omega) hM
  have hρ_pos : 0 < ‖ρ₀‖ := norm_pos_iff.mpr hρ₀
  have hs_max_pos : 0 < s_max := Real.sqrt_pos.mpr (div_pos two_pos hA_pos)
  have ht_max_pos : 0 < s_max * Real.sqrt ε :=
    mul_pos hs_max_pos (Real.sqrt_pos.mpr hε_pos)
  obtain ⟨hneq, huni⟩ := slice_uniform_error_bound hN hM ω₀ β B c hbw hc x y₀ e he hx hr_min
    hr_pos hμ_nn hμ hs_max_pos.le hε_pos hε_le hstep
  let f : ℝ → ℝ := fun t ↦ fullFunctionalF N M ‖ρ₀‖ ε
    (fun n ↦ ‖x n - y₀‖ ^ 2 / ‖x n - (y₀ + t • e)‖ ^ 2) (equispacedFreqs ω₀ β M)
    (fun n ↦ 2 * (‖x n - (y₀ + t • e)‖ - ‖x n - y₀‖) / c)
  let F₁ : ℝ → ℝ := fun t ↦ fullFunctionalF N M 1 ε
    (fun n ↦ ‖x n - y₀‖ ^ 2 / ‖x n - (y₀ + t • e)‖ ^ 2) (equispacedFreqs ω₀ β M)
    (fun n ↦ 2 * (‖x n - (y₀ + t • e)‖ - ‖x n - y₀‖) / c)
  have hf_eq : ∀ t, f t = (1 / ‖ρ₀‖) * F₁ t := fun t ↦ by
    dsimp only [f, F₁]; rw [fullFunctionalF_def, fullFunctionalF_def]; simp [one_div]
  have hf0 : f 0 = 1 / ‖ρ₀‖ := fullFunctionalF_at_zero_slice hN hM_pos ‖ρ₀‖ ε _ c x y₀ e hx
  have hA_sq : A * s_max ^ 2 = 2 := by
    dsimp only [s_max]; rw [Real.sq_sqrt (div_nonneg zero_le_two hA_pos.le)]
    exact mul_div_cancel₀ 2 hA_pos.ne'
  have hF_top : |F₁ (s_max * Real.sqrt ε) - 3| ≤ err := by
    have hb := huni s_max hs_max_pos.le le_rfl
    change |F₁ (s_max * Real.sqrt ε) - (1 + A * s_max ^ 2)| ≤ err at hb
    rw [hA_sq, show (1 : ℝ) + 2 = 3 by norm_num] at hb
    exact hb
  have hf_top : 2 / ‖ρ₀‖ < f (s_max * Real.sqrt ε) := by
    have hF2 : 2 < F₁ (s_max * Real.sqrt ε) := by linarith [(abs_le.mp hF_top).1]
    rw [hf_eq, show 2 / ‖ρ₀‖ = (1 / ‖ρ₀‖) * 2 by ring]
    exact mul_lt_mul_of_pos_left hF2 (one_div_pos.mpr hρ_pos)
  let S : Set ℝ := {t : ℝ | 0 < t ∧ 2 / ‖ρ₀‖ ≤ f t}
  let K : Set ℝ := Set.Icc 0 (s_max * Real.sqrt ε) ∩ f ⁻¹' Set.Ici (2 / ‖ρ₀‖)
  have hcont : ContinuousOn f (Set.Icc 0 (s_max * Real.sqrt ε)) :=
    slice_continuousOn hM_pos ‖ρ₀‖ ε (equispacedFreqs ω₀ β M) c x y₀ e
      fun t ht ↦ hneq t ht.1 ht.2
  have hK_closed : IsClosed K :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have htop_mem : s_max * Real.sqrt ε ∈ K := ⟨⟨ht_max_pos.le, le_rfl⟩, hf_top.le⟩
  have hK_ne : K.Nonempty := ⟨s_max * Real.sqrt ε, htop_mem⟩
  have hK_sub_S : K ⊆ S := by
    intro t ht
    have ht_ne0 : t ≠ 0 := by
      intro ht0; subst ht0
      have : 2 / ‖ρ₀‖ ≤ 1 / ‖ρ₀‖ := hf0 ▸ ht.2
      linarith [div_pos one_pos hρ_pos, show 2 / ‖ρ₀‖ = 2 * (1 / ‖ρ₀‖) by ring]
    exact ⟨lt_of_le_of_ne ht.1.1 (Ne.symm ht_ne0), ht.2⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.le⟩
  have hK_bdd : BddBelow K := hS_bdd.mono hK_sub_S
  have ht_eq_inf : t_star = sInf K := by
    apply le_antisymm
    · exact csInf_le_csInf hS_bdd hK_ne hK_sub_S
    · refine le_csInf ⟨s_max * Real.sqrt ε, hK_sub_S htop_mem⟩ fun t ht ↦ ?_
      by_cases hle : t ≤ s_max * Real.sqrt ε
      · exact csInf_le hK_bdd ⟨⟨ht.1.le, hle⟩, ht.2⟩
      · exact (csInf_le hK_bdd htop_mem).trans (le_of_not_ge hle)
  have ht_mem_K : t_star ∈ K := ht_eq_inf ▸ hK_closed.csInf_mem hK_ne hK_bdd
  have ht_mem_S : t_star ∈ S := hK_sub_S ht_mem_K
  have ht_pos : 0 < t_star := ht_mem_S.1
  have ht_le : t_star ≤ s_max * Real.sqrt ε := ht_mem_K.1.2
  have ht_neq : ∀ n, x n ≠ y₀ + t_star • e := hneq t_star ht_pos.le ht_le
  have hf_half : f t_star = 2 / ‖ρ₀‖ := by
    have hcont_sub : ContinuousOn f (Set.Icc 0 t_star) :=
      hcont.mono (Set.Icc_subset_Icc_right ht_le)
    have hmem_Icc : 2 / ‖ρ₀‖ ∈ Set.Icc (f 0) (f t_star) :=
      ⟨by rw [hf0]; exact div_le_div_of_nonneg_right (by norm_num) hρ_pos.le, ht_mem_K.2⟩
    obtain ⟨t', ht'_mem, ht'_eq⟩ := intermediate_value_Icc ht_pos.le hcont_sub hmem_Icc
    have ht'_K : t' ∈ K := ⟨⟨ht'_mem.1, ht'_mem.2.trans ht_le⟩, ht'_eq.ge⟩
    have hle1 : t_star ≤ t' := ht_eq_inf ▸ csInf_le hK_bdd ht'_K
    rw [le_antisymm ht'_mem.2 hle1] at ht'_eq
    exact ht'_eq
  let s_star : ℝ := t_star / Real.sqrt ε
  have hs_star_nn : 0 ≤ s_star := div_nonneg ht_pos.le (Real.sqrt_nonneg ε)
  have hs_star_le : s_star ≤ s_max :=
    (div_le_iff₀ (Real.sqrt_pos.mpr hε_pos)).mpr ht_le
  have ht_eq_mul : t_star = s_star * Real.sqrt ε :=
    (div_mul_cancel₀ t_star (Real.sqrt_pos.mpr hε_pos).ne').symm
  have hF_star_eq : F₁ t_star = 2 := by
    have hf2 : (1 / ‖ρ₀‖) * F₁ t_star = (1 / ‖ρ₀‖) * 2 := by
      rw [← hf_eq, hf_half]; ring
    exact mul_left_cancel₀ (one_div_pos.mpr hρ_pos).ne' hf2
  have hbd_star : |2 - (1 + A * s_star ^ 2)| ≤ err := by
    have hb := huni s_star hs_star_nn hs_star_le
    change |F₁ (s_star * Real.sqrt ε) - (1 + A * s_star ^ 2)| ≤ err at hb
    rwa [← ht_eq_mul, hF_star_eq] at hb
  have hAsq_lo : 1 - err ≤ A * s_star ^ 2 := by linarith [(abs_le.mp hbd_star).2]
  have hAsq_hi : A * s_star ^ 2 ≤ 1 + err := by linarith [(abs_le.mp hbd_star).1]
  have hs_lo : Real.sqrt ((1 - err) / A) ≤ s_star := by
    rw [Real.sqrt_le_iff]
    exact ⟨hs_star_nn, (div_le_iff₀ hA_pos).mpr (by linarith)⟩
  have hs_hi : s_star ≤ Real.sqrt ((1 + err) / A) := by
    rw [← Real.sqrt_sq hs_star_nn]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ hA_pos).mpr (by linarith))
  refine ⟨ht_pos, ht_neq, ?_, ?_, ?_⟩
  · rw [ht_eq_mul]; exact mul_le_mul_of_nonneg_right hs_lo (Real.sqrt_nonneg ε)
  · rw [ht_eq_mul]; exact mul_le_mul_of_nonneg_right hs_hi (Real.sqrt_nonneg ε)
  · change 1 / f t_star = ‖ρ₀‖ / 2
    rw [hf_half, one_div_div]

private lemma add_sq_le_two_mul_sq {a b : ℝ} : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma add_pow_four_le {a b : ℝ} : (a + b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := by
  have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    linarith [add_sq_le_two_mul_sq (a := a) (b := b)]
  have h2 : ((a + b) ^ 2) ^ 2 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h1 2
  have h3 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 2) ^ 2 + 2 * (b ^ 2) ^ 2 := add_sq_le_two_mul_sq
  nlinarith

/-- Upper curvature bound `stretchedAlpha B M ≤ π² B²` for `2 ≤ M`. -/
lemma stretchedAlpha_le_pi_sq_mul_sq (B : ℝ) {M : ℕ} (hM : 2 ≤ M) :
    stretchedAlpha B M ≤ Real.pi ^ 2 * B ^ 2 := by
  rw [stretchedAlpha_def]
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (1 : ℝ) < M := by exact_mod_cast (by omega : 1 < M)
    linarith
  have hM_ratio : ((M : ℝ) + 1) / ((M : ℝ) - 1) ≤ 3 := by
    rw [div_le_iff₀ hM1]
    have h2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  calc Real.pi ^ 2 * B ^ 2 * ((M : ℝ) + 1) / (3 * ((M : ℝ) - 1))
      = (Real.pi ^ 2 * B ^ 2 / 3) * (((M : ℝ) + 1) / ((M : ℝ) - 1)) := by
        field_simp [hM1.ne']
    _ ≤ (Real.pi ^ 2 * B ^ 2 / 3) * 3 :=
        mul_le_mul_of_nonneg_left hM_ratio (by positivity)
    _ = Real.pi ^ 2 * B ^ 2 := by ring

/-- Lower curvature bound `π² B² / 3 ≤ stretchedAlpha B M` for `2 ≤ M`. -/
lemma stretchedAlpha_ge_third (B : ℝ) {M : ℕ} (hM : 2 ≤ M) :
    Real.pi ^ 2 * B ^ 2 / 3 ≤ stretchedAlpha B M := by
  rw [stretchedAlpha_def]
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (1 : ℝ) < M := by exact_mod_cast (by omega : 1 < M)
    linarith
  have hM_ratio : 1 ≤ ((M : ℝ) + 1) / ((M : ℝ) - 1) := (one_le_div hM1).mpr (by linarith)
  calc Real.pi ^ 2 * B ^ 2 / 3 = (Real.pi ^ 2 * B ^ 2 / 3) * 1 := by ring
    _ ≤ (Real.pi ^ 2 * B ^ 2 / 3) * (((M : ℝ) + 1) / ((M : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hM_ratio (by positivity)
    _ = Real.pi ^ 2 * B ^ 2 * ((M : ℝ) + 1) / (3 * ((M : ℝ) - 1)) := by
        field_simp [hM1.ne']

/-- Asymptotic convergence `sliceErrorBound → 0` under dimensionless small-parameter limits
`ε → 0`, `u₁ → 0`, `u₃ → 0`, `u₂² u₁ → 0`, `u₂ u₃ → 0`, and `u₂⁴ ε → 0`. -/
lemma sliceErrorBound_tendsto_zero {ι : Type*} {l : Filter ι}
    {M : ι → ℕ} {B c r_min μ_max s_max ε : ι → ℝ}
    (hM : ∀ᶠ i in l, 2 ≤ M i) (hc : ∀ᶠ i in l, 0 < c i) (hr : ∀ᶠ i in l, 0 < r_min i)
    (hμ : ∀ᶠ i in l, 0 ≤ μ_max i) (hs : ∀ᶠ i in l, 0 ≤ s_max i)
    (hε_pos : ∀ᶠ i in l, 0 < ε i)
    (hε_lim : Tendsto ε l (𝓝 0))
    (hu₁_lim : Tendsto (fun i ↦ s_max i * Real.sqrt (ε i) / r_min i) l (𝓝 0))
    (hu₃_lim : Tendsto (fun i ↦
      |B i| * (8 / (3 * c i * r_min i)) * s_max i ^ 2 * Real.sqrt (ε i)) l (𝓝 0))
    (hu₂₁_lim : Tendsto (fun i ↦
      (|B i| * s_max i * μ_max i / c i) ^ 2 * (s_max i * Real.sqrt (ε i) / r_min i)) l (𝓝 0))
    (hu₂₃_lim : Tendsto (fun i ↦
      (|B i| * s_max i * μ_max i / c i) *
        (|B i| * (8 / (3 * c i * r_min i)) * s_max i ^ 2 * Real.sqrt (ε i))) l (𝓝 0))
    (hu₂ε_lim : Tendsto (fun i ↦ (|B i| * s_max i * μ_max i / c i) ^ 4 * ε i) l (𝓝 0)) :
    Tendsto (fun i ↦ sliceErrorBound (B i) (c i) (M i) (r_min i) (μ_max i) (s_max i) (ε i))
      l (𝓝 0) := by
  let u₁ : ι → ℝ := fun i ↦ s_max i * Real.sqrt (ε i) / r_min i
  let u₂ : ι → ℝ := fun i ↦ |B i| * s_max i * μ_max i / c i
  let u₃ : ι → ℝ := fun i ↦ |B i| * (8 / (3 * c i * r_min i)) * s_max i ^ 2 * Real.sqrt (ε i)
  let upper : ι → ℝ := fun i ↦
    8 * u₁ i + 64 * Real.pi ^ 2 * (u₂ i ^ 2 * u₁ i) + 16 * Real.pi ^ 2 * (u₃ i ^ 2 * u₁ i) +
      (16 / 3) * Real.pi ^ 4 * (128 * (u₂ i ^ 4 * ε i) * u₁ i + 8 * u₃ i ^ 4 * ε i * u₁ i) +
      4 * Real.pi ^ 2 * (u₂ i * u₃ i) + Real.pi ^ 2 * u₃ i ^ 2 +
      (2 / 3) * Real.pi ^ 4 * (128 * (u₂ i ^ 4 * ε i) + 8 * u₃ i ^ 4 * ε i)
  have hup_lim : Tendsto upper l (𝓝 0) := by
    have h0 : (0 : ℝ) = 8 * 0 + 64 * Real.pi ^ 2 * 0 + 16 * Real.pi ^ 2 * (0 ^ 2 * 0) +
        (16 / 3) * Real.pi ^ 4 * (128 * 0 * 0 + 8 * 0 ^ 4 * 0 * 0) +
        4 * Real.pi ^ 2 * 0 + Real.pi ^ 2 * 0 ^ 2 +
        (2 / 3) * Real.pi ^ 4 * (128 * 0 + 8 * 0 ^ 4 * 0) := by ring
    rw [h0]
    refine ((((((tendsto_const_nhds.mul hu₁_lim).add
      (tendsto_const_nhds.mul hu₂₁_lim)).add
      (tendsto_const_nhds.mul ((hu₃_lim.pow 2).mul hu₁_lim))).add
      (tendsto_const_nhds.mul (((tendsto_const_nhds.mul hu₂ε_lim).mul hu₁_lim).add
        (((tendsto_const_nhds.mul (hu₃_lim.pow 4)).mul hε_lim).mul hu₁_lim)))).add
      (tendsto_const_nhds.mul hu₂₃_lim)).add
      (tendsto_const_nhds.mul (hu₃_lim.pow 2))).add
      (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hu₂ε_lim).add
        ((tendsto_const_nhds.mul (hu₃_lim.pow 4)).mul hε_lim)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim ?_ ?_
  · filter_upwards [hM, hc, hr, hμ, hs, hε_pos] with i hMi hci hri hμi hsi hεi
    exact sliceErrorBound_nonneg hMi hci.le hri.le hμi hsi hεi.le
  · filter_upwards [hM, hc, hr, hμ, hs, hε_pos] with i hMi hci hri hμi hsi hεi
    rw [sliceErrorBound_def]
    set α := stretchedAlpha (B i) (M i)
    set Cτ := 8 / (3 * c i * r_min i)
    set Kτ := 2 * s_max i * μ_max i / c i + Cτ * s_max i ^ 2 * Real.sqrt (ε i)
    have hα_nn : 0 ≤ α := stretchedAlpha_nonneg (B i) hMi
    have hα_le : α ≤ Real.pi ^ 2 * B i ^ 2 := stretchedAlpha_le_pi_sq_mul_sq (B i) hMi
    have hKτ_nn : 0 ≤ Kτ := by positivity
    have hBK : |B i| * Kτ = 2 * u₂ i + u₃ i := by
      dsimp only [Kτ, Cτ, u₂, u₃]; ring
    have hBK2 : B i ^ 2 * Kτ ^ 2 ≤ 8 * u₂ i ^ 2 + 2 * u₃ i ^ 2 := by
      rw [show B i ^ 2 * Kτ ^ 2 = (|B i| * Kτ) ^ 2 by rw [mul_pow, sq_abs], hBK]
      calc (2 * u₂ i + u₃ i) ^ 2 ≤ 2 * (2 * u₂ i) ^ 2 + 2 * u₃ i ^ 2 := add_sq_le_two_mul_sq
        _ = 8 * u₂ i ^ 2 + 2 * u₃ i ^ 2 := by ring
    have hBK4 : B i ^ 4 * Kτ ^ 4 ≤ 128 * u₂ i ^ 4 + 8 * u₃ i ^ 4 := by
      rw [show B i ^ 4 * Kτ ^ 4 = (|B i| * Kτ) ^ 4 by
        rw [mul_pow, show |B i| ^ 4 = B i ^ 4 from by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]], hBK]
      calc (2 * u₂ i + u₃ i) ^ 4 ≤ 8 * (2 * u₂ i) ^ 4 + 8 * u₃ i ^ 4 := add_pow_four_le
        _ = 128 * u₂ i ^ 4 + 8 * u₃ i ^ 4 := by ring
    have hαK2 : α * Kτ ^ 2 ≤ Real.pi ^ 2 * (8 * u₂ i ^ 2 + 2 * u₃ i ^ 2) :=
      (mul_le_mul_of_nonneg_right hα_le (sq_nonneg Kτ)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hBK2 (by positivity))
    have hB4ε : (2 / 3) * Real.pi ^ 4 * B i ^ 4 * Kτ ^ 4 * ε i ≤
        (2 / 3) * Real.pi ^ 4 * (128 * (u₂ i ^ 4 * ε i) + 8 * u₃ i ^ 4 * ε i) := by
      have h1 : B i ^ 4 * Kτ ^ 4 * ε i ≤ 128 * (u₂ i ^ 4 * ε i) + 8 * u₃ i ^ 4 * ε i :=
        (mul_le_mul_of_nonneg_right hBK4 hεi.le).trans_eq (by ring)
      calc (2 / 3) * Real.pi ^ 4 * B i ^ 4 * Kτ ^ 4 * ε i
          = (2 / 3) * Real.pi ^ 4 * (B i ^ 4 * Kτ ^ 4 * ε i) := by ring
        _ ≤ (2 / 3) * Real.pi ^ 4 * (128 * (u₂ i ^ 4 * ε i) + 8 * u₃ i ^ 4 * ε i) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    have hmid : α * (4 * s_max i * μ_max i / c i + Cτ * s_max i ^ 2 * Real.sqrt (ε i)) * Cτ *
          s_max i ^ 2 * Real.sqrt (ε i) ≤
        4 * Real.pi ^ 2 * (u₂ i * u₃ i) + Real.pi ^ 2 * u₃ i ^ 2 := by
      have hfac_nn : 0 ≤ (4 * s_max i * μ_max i / c i + Cτ * s_max i ^ 2 * Real.sqrt (ε i)) *
          Cτ * s_max i ^ 2 * Real.sqrt (ε i) := by positivity
      calc α * (4 * s_max i * μ_max i / c i + Cτ * s_max i ^ 2 * Real.sqrt (ε i)) * Cτ *
            s_max i ^ 2 * Real.sqrt (ε i)
          = α * ((4 * s_max i * μ_max i / c i + Cτ * s_max i ^ 2 * Real.sqrt (ε i)) * Cτ *
              s_max i ^ 2 * Real.sqrt (ε i)) := by ring
        _ ≤ (Real.pi ^ 2 * B i ^ 2) *
              ((4 * s_max i * μ_max i / c i + Cτ * s_max i ^ 2 * Real.sqrt (ε i)) * Cτ *
                s_max i ^ 2 * Real.sqrt (ε i)) := mul_le_mul_of_nonneg_right hα_le hfac_nn
        _ = Real.pi ^ 2 * (4 * u₂ i + u₃ i) * u₃ i := by
            have hB2 : B i ^ 2 = |B i| * |B i| := by rw [← sq, sq_abs]
            rw [hB2]; dsimp only [u₂, u₃, Cτ]; ring
        _ = 4 * Real.pi ^ 2 * (u₂ i * u₃ i) + Real.pi ^ 2 * u₃ i ^ 2 := by ring
    have hu₁_nn : 0 ≤ u₁ i := by dsimp only [u₁]; positivity
    have ht1 : (1 + α * Kτ ^ 2 + (2 / 3) * Real.pi ^ 4 * B i ^ 4 * Kτ ^ 4 * ε i) *
          (8 * s_max i * Real.sqrt (ε i) / r_min i) ≤
        8 * u₁ i + 64 * Real.pi ^ 2 * (u₂ i ^ 2 * u₁ i) + 16 * Real.pi ^ 2 * (u₃ i ^ 2 * u₁ i) +
          (16 / 3) * Real.pi ^ 4 * (128 * (u₂ i ^ 4 * ε i) * u₁ i + 8 * u₃ i ^ 4 * ε i * u₁ i) := by
      rw [show 8 * s_max i * Real.sqrt (ε i) / r_min i = 8 * u₁ i from by dsimp only [u₁]; ring]
      calc (1 + α * Kτ ^ 2 + (2 / 3) * Real.pi ^ 4 * B i ^ 4 * Kτ ^ 4 * ε i) * (8 * u₁ i)
          ≤ (1 + Real.pi ^ 2 * (8 * u₂ i ^ 2 + 2 * u₃ i ^ 2) +
              (2 / 3) * Real.pi ^ 4 * (128 * (u₂ i ^ 4 * ε i) + 8 * u₃ i ^ 4 * ε i)) *
              (8 * u₁ i) := by gcongr
        _ = _ := by ring
    calc _ ≤ _ := add_le_add (add_le_add ht1 hmid) hB4ε
      _ = upper i := by dsimp only [upper]; ring

/-- General filter-level directional slice FWHM bounds and relative limit
`sliceFWHM / (√ε / √A) → 1`. -/
lemma sliceFWHM_tendsto_of_bounds {ι : Type*} {l : Filter ι}
    {M N : ι → ℕ} {ω₀ β B c : ι → ℝ} {ρ₀ : ι → ℂ}
    {x : ι → (n : ℕ) → EuclideanSpace ℝ (Fin 3)}
    {y₀ e : ι → EuclideanSpace ℝ (Fin 3)}
    {r_min μ_max ε : ι → ℝ}
    (hN : ∀ᶠ i in l, 0 < N i) (hM : ∀ᶠ i in l, 2 ≤ M i)
    (hbw : ∀ᶠ i in l, ω₀ i * β i = 2 * Real.pi * B i) (hc : ∀ᶠ i in l, 0 < c i)
    (hρ : ∀ᶠ i in l, ρ₀ i ≠ 0) (he : ∀ᶠ i in l, ‖e i‖ = 1)
    (hx : ∀ᶠ i in l, ∀ n : Fin (N i), x i n ≠ y₀ i)
    (hr_pos : ∀ᶠ i in l, 0 < r_min i)
    (hr_min : ∀ᶠ i in l, ∀ n : Fin (N i), r_min i ≤ ‖x i n - y₀ i‖)
    (hμ_nn : ∀ᶠ i in l, 0 ≤ μ_max i)
    (hμ : ∀ᶠ i in l, ∀ n : Fin (N i),
      |@inner ℝ _ _ (x i n - y₀ i) (e i)| / ‖x i n - y₀ i‖ ≤ μ_max i)
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε_le : ∀ᶠ i in l, ε i ≤ 1)
    (hA_pos : ∀ᶠ i in l,
      0 < stretchedAlpha (B i) (M i) * (4 / c i ^ 2) *
        sliceSensitivity (fun n : Fin (N i) ↦ x i n) (y₀ i) (e i))
    (hstep : ∀ᶠ i in l,
      Real.sqrt (2 / (stretchedAlpha (B i) (M i) * (4 / c i ^ 2) *
        sliceSensitivity (fun n : Fin (N i) ↦ x i n) (y₀ i) (e i))) * Real.sqrt (ε i) ≤
        r_min i / 2)
    (herr_lim : Tendsto (fun i ↦
      sliceErrorBound (B i) (c i) (M i) (r_min i) (μ_max i)
        (Real.sqrt (2 / (stretchedAlpha (B i) (M i) * (4 / c i ^ 2) *
          sliceSensitivity (fun n : Fin (N i) ↦ x i n) (y₀ i) (e i)))) (ε i) +
      (stretchedAlpha (B i) (M i) * (4 / c i ^ 2) *
          sliceSensitivity (fun n : Fin (N i) ↦ x i n) (y₀ i) (e i)) *
        (Real.sqrt (2 / (stretchedAlpha (B i) (M i) * (4 / c i ^ 2) *
          sliceSensitivity (fun n : Fin (N i) ↦ x i n) (y₀ i) (e i)))) ^ 2 * ε i)
      l (𝓝 0)) :
    (∀ᶠ i in l,
      let A := stretchedAlpha (B i) (M i) * (4 / c i ^ 2) *
        sliceSensitivity (fun n : Fin (N i) ↦ x i n) (y₀ i) (e i)
      let err := sliceErrorBound (B i) (c i) (M i) (r_min i) (μ_max i)
        (Real.sqrt (2 / A)) (ε i) + A * (Real.sqrt (2 / A)) ^ 2 * ε i
      err < 1 ∧
      Real.sqrt ((1 - err) / A) * Real.sqrt (ε i) ≤
        sliceFWHM (M i) (ω₀ i) (β i) (c i) (ρ₀ i) (fun n : Fin (N i) ↦ x i n) (y₀ i) (e i)
          (ε i) ∧
      sliceFWHM (M i) (ω₀ i) (β i) (c i) (ρ₀ i) (fun n : Fin (N i) ↦ x i n) (y₀ i) (e i) (ε i) ≤
        Real.sqrt ((1 + err) / A) * Real.sqrt (ε i)) ∧
    Tendsto (fun i ↦
      sliceFWHM (M i) (ω₀ i) (β i) (c i) (ρ₀ i) (fun n : Fin (N i) ↦ x i n) (y₀ i) (e i) (ε i) /
        (Real.sqrt (ε i) / Real.sqrt (stretchedAlpha (B i) (M i) * (4 / c i ^ 2) *
          sliceSensitivity (fun n : Fin (N i) ↦ x i n) (y₀ i) (e i)))) l (𝓝 1) := by
  let A_fn : ι → ℝ := fun i ↦
    stretchedAlpha (B i) (M i) * (4 / c i ^ 2) *
      sliceSensitivity (fun n : Fin (N i) ↦ x i n) (y₀ i) (e i)
  let err_fn : ι → ℝ := fun i ↦
    sliceErrorBound (B i) (c i) (M i) (r_min i) (μ_max i) (Real.sqrt (2 / A_fn i)) (ε i) +
      A_fn i * (Real.sqrt (2 / A_fn i)) ^ 2 * ε i
  have herr_lt : ∀ᶠ i in l, err_fn i < 1 := herr_lim (Iio_mem_nhds zero_lt_one)
  have hspec_ev : ∀ᶠ i in l, err_fn i < 1 ∧
      Real.sqrt ((1 - err_fn i) / A_fn i) * Real.sqrt (ε i) ≤
        sliceFWHM (M i) (ω₀ i) (β i) (c i) (ρ₀ i) (fun n : Fin (N i) ↦ x i n) (y₀ i) (e i)
          (ε i) ∧
      sliceFWHM (M i) (ω₀ i) (β i) (c i) (ρ₀ i) (fun n : Fin (N i) ↦ x i n) (y₀ i) (e i) (ε i) ≤
        Real.sqrt ((1 + err_fn i) / A_fn i) * Real.sqrt (ε i) := by
    filter_upwards [hN, hM, hbw, hc, hρ, he, hx, hr_pos, hr_min, hμ_nn, hμ, hε_pos, hε_le,
      hA_pos, hstep, herr_lt] with i hNi hMi hbwi hci hρi hei hxi hri hrmi hμnni hμi hεpi hεli
      hAi hstepi herri
    obtain ⟨_, _, hlo, hhi, _⟩ := sliceFWHM_spec hNi hMi (ω₀ i) (β i) (B i) (c i) hbwi hci hρi
      (fun n : Fin (N i) ↦ x i n) (y₀ i) (e i) hei hxi hri hrmi hμnni hμi hεpi hεli hAi
      hstepi herri
    exact ⟨herri, hlo, hhi⟩
  refine ⟨hspec_ev, ?_⟩
  have h1sub : Tendsto (fun i ↦ 1 - err_fn i) l (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub herr_lim
  have h1add : Tendsto (fun i ↦ 1 + err_fn i) l (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add herr_lim
  have hlo_lim : Tendsto (fun i ↦ Real.sqrt (1 - err_fn i)) l (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp h1sub
    rwa [Real.sqrt_one] at h
  have hhi_lim : Tendsto (fun i ↦ Real.sqrt (1 + err_fn i)) l (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp h1add
    rwa [Real.sqrt_one] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [hspec_ev, hε_pos, hA_pos] with i ⟨herri, hlo, _⟩ hεpi hAi
    have hεrt : 0 < Real.sqrt (ε i) := Real.sqrt_pos.mpr hεpi
    have hArt : 0 < Real.sqrt (A_fn i) := Real.sqrt_pos.mpr hAi
    have hid : Real.sqrt ((1 - err_fn i) / A_fn i) * Real.sqrt (ε i) =
        Real.sqrt (1 - err_fn i) * (Real.sqrt (ε i) / Real.sqrt (A_fn i)) := by
      rw [Real.sqrt_div (by linarith)]; ring
    rw [le_div_iff₀ (div_pos hεrt hArt), ← hid]
    exact hlo
  · filter_upwards [hspec_ev, hM, hc, hr_pos, hμ_nn, hε_pos, hA_pos] with
      i ⟨_, _, hhi⟩ hMi hci hri hμnni hεpi hAi
    have hεrt : 0 < Real.sqrt (ε i) := Real.sqrt_pos.mpr hεpi
    have hArt : 0 < Real.sqrt (A_fn i) := Real.sqrt_pos.mpr hAi
    have herr_nn : 0 ≤ err_fn i := add_nonneg
      (sliceErrorBound_nonneg hMi hci.le hri.le hμnni (Real.sqrt_nonneg _) hεpi.le) (by positivity)
    have hid : Real.sqrt ((1 + err_fn i) / A_fn i) * Real.sqrt (ε i) =
        Real.sqrt (1 + err_fn i) * (Real.sqrt (ε i) / Real.sqrt (A_fn i)) := by
      rw [Real.sqrt_div (by linarith)]; ring
    rw [div_le_iff₀ (div_pos hεrt hArt), ← hid]
    exact hhi

/-- Fixed-geometry `ε → 0⁺` asymptotic limit `sliceFWHM / √ε → 1 / √A`. -/
theorem sliceFWHM_tendsto_ratio {M N : ℕ} (hN : 0 < N) (hM : 2 ≤ M)
    (ω₀ β B c : ℝ) (hbw : ω₀ * β = 2 * Real.pi * B) (hc : 0 < c)
    {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0) (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (y₀ e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1) (hx : ∀ n, x n ≠ y₀)
    (hA_pos : 0 < stretchedAlpha B M * (4 / c ^ 2) * sliceSensitivity x y₀ e) :
    Tendsto (fun ε : ℝ ↦ sliceFWHM M ω₀ β c ρ₀ x y₀ e ε / Real.sqrt ε) (𝓝[>] 0)
      (𝓝 (1 / Real.sqrt (stretchedAlpha B M * (4 / c ^ 2) * sliceSensitivity x y₀ e))) := by
  let A := stretchedAlpha B M * (4 / c ^ 2) * sliceSensitivity x y₀ e
  let s_max := Real.sqrt (2 / A)
  let r_min := Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun n ↦ ‖x n - y₀‖)
  have hr_pos : 0 < r_min := (Finset.lt_inf'_iff ⟨⟨0, hN⟩, Finset.mem_univ _⟩).mpr fun n _ ↦
    norm_pos_iff.mpr (sub_ne_zero.mpr (hx n))
  have hr_min : ∀ n : Fin N, r_min ≤ ‖x n - y₀‖ := fun n ↦
    Finset.inf'_le (fun k ↦ ‖x k - y₀‖) (Finset.mem_univ n)
  have hμ : ∀ n : Fin N, |@inner ℝ _ _ (x n - y₀) e| / ‖x n - y₀‖ ≤ 1 := fun n ↦ by
    have hrn : 0 < ‖x n - y₀‖ := lt_of_lt_of_le hr_pos (hr_min n)
    rw [div_le_one hrn]
    simpa [he] using abs_real_inner_le_norm (x n - y₀) e
  have hs_max_nn : 0 ≤ s_max := Real.sqrt_nonneg _
  have hε_lim : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    continuousWithinAt_id.tendsto
  have hrt_lim : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hε_pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := eventually_mem_nhdsWithin
  have hε_le : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ 1 := hε_lim (Iic_mem_nhds zero_lt_one)
  have hstep : ∀ᶠ ε : ℝ in 𝓝[>] 0, s_max * Real.sqrt ε ≤ r_min / 2 := by
    have hlim : Tendsto (fun ε : ℝ ↦ s_max * Real.sqrt ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hrt_lim
    exact hlim.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < r_min / 2))
  have hu₁ : Tendsto (fun ε : ℝ ↦ s_max * Real.sqrt ε / r_min) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hrt_lim).div_const r_min
  have hu₃ : Tendsto (fun ε : ℝ ↦
      |B| * (8 / (3 * c * r_min)) * s_max ^ 2 * Real.sqrt ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hrt_lim
  have herr_lim : Tendsto (fun ε : ℝ ↦
      sliceErrorBound B c M r_min 1 s_max ε + A * s_max ^ 2 * ε) (𝓝[>] 0) (𝓝 0) := by
    have hseb := sliceErrorBound_tendsto_zero (l := 𝓝[>] (0 : ℝ))
      (Eventually.of_forall fun _ ↦ hM) (Eventually.of_forall fun _ ↦ hc)
      (Eventually.of_forall fun _ ↦ hr_pos) (Eventually.of_forall fun _ ↦ zero_le_one)
      (Eventually.of_forall fun _ ↦ hs_max_nn) hε_pos hε_lim hu₁ hu₃
      (by simpa using tendsto_const_nhds.mul hu₁)
      (by simpa using tendsto_const_nhds.mul hu₃)
      (by simpa using tendsto_const_nhds.mul hε_lim)
    simpa using hseb.add (tendsto_const_nhds.mul hε_lim)
  have hx_eq : (fun n : Fin N ↦ if hn : n.val < N then x ⟨n.val, hn⟩ else 0) = x := by
    ext n; simp [n.isLt]
  have hmain := (sliceFWHM_tendsto_of_bounds (l := 𝓝[>] (0 : ℝ))
    (M := fun _ ↦ M) (N := fun _ ↦ N) (ω₀ := fun _ ↦ ω₀) (β := fun _ ↦ β)
    (B := fun _ ↦ B) (c := fun _ ↦ c) (ρ₀ := fun _ ↦ ρ₀)
    (x := fun _ n ↦ if hn : n < N then x ⟨n, hn⟩ else 0)
    (y₀ := fun _ ↦ y₀) (e := fun _ ↦ e) (r_min := fun _ ↦ r_min) (μ_max := fun _ ↦ 1)
    (ε := fun ε ↦ ε)
    (Eventually.of_forall fun _ ↦ hN) (Eventually.of_forall fun _ ↦ hM)
    (Eventually.of_forall fun _ ↦ hbw) (Eventually.of_forall fun _ ↦ hc)
    (Eventually.of_forall fun _ ↦ hρ₀) (Eventually.of_forall fun _ ↦ he)
    (Eventually.of_forall fun _ n ↦ by simp only [n.isLt, ↓reduceDIte]; exact hx n)
    (Eventually.of_forall fun _ ↦ hr_pos)
    (Eventually.of_forall fun _ n ↦ by simp only [n.isLt, ↓reduceDIte]; exact hr_min n)
    (Eventually.of_forall fun _ ↦ zero_le_one)
    (Eventually.of_forall fun _ n ↦ by simp only [n.isLt, ↓reduceDIte]; exact hμ n)
    hε_pos hε_le (Eventually.of_forall fun _ ↦ by
      have hsub : (fun n : Fin N ↦ if hn : n.val < N then x ⟨n.val, hn⟩ else 0) = x := hx_eq
      simpa [hsub] using hA_pos)
    (by convert hstep using 1; ext ε; simp [s_max, A])
    (by convert herr_lim using 1; ext ε; simp [s_max, A])).2
  have hmain' : Tendsto (fun ε : ℝ ↦ sliceFWHM M ω₀ β c ρ₀ x y₀ e ε /
      (Real.sqrt ε / Real.sqrt A)) (𝓝[>] 0) (𝓝 1) := by
    simpa [hx_eq, A] using hmain
  have hmul : Tendsto (fun ε : ℝ ↦
      (sliceFWHM M ω₀ β c ρ₀ x y₀ e ε / (Real.sqrt ε / Real.sqrt A)) *
        (1 / Real.sqrt A)) (𝓝[>] 0) (𝓝 (1 / Real.sqrt A)) := by
    simpa using hmain'.mul (tendsto_const_nhds (x := 1 / Real.sqrt A))
  refine hmul.congr' ?_
  filter_upwards [hε_pos] with ε hεp
  have hεrt : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hεp).ne'
  have hArt : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
  field_simp [hεrt, hArt]

/-- Cross-range positive half-maximum crossing `Δx* > 0` along the cross-range unit vector
`e_x = (1, 0, 0)`. -/
def crossRangeFWHM (M : ℕ) {N : ℕ} (ω₀ β c : ℝ) (ρ₀ : ℂ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y₀ : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) : ℝ :=
  sliceFWHM M ω₀ β c ρ₀ x y₀ (WithLp.toLp 2 ![1, 0, 0]) ε

/-- Definitional unfolding of `crossRangeFWHM`. -/
lemma crossRangeFWHM_def (M : ℕ) {N : ℕ} (ω₀ β c : ℝ) (ρ₀ : ℂ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y₀ : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) :
    crossRangeFWHM M ω₀ β c ρ₀ x y₀ ε =
      sliceFWHM M ω₀ β c ρ₀ x y₀ (WithLp.toLp 2 ![1, 0, 0]) ε := rfl

/-- Range positive half-maximum crossing `Δy* > 0` along the range unit vector
`e_y = (0, 1, 0)`. -/
def rangeFWHM (M : ℕ) {N : ℕ} (ω₀ β c : ℝ) (ρ₀ : ℂ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y₀ : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) : ℝ :=
  sliceFWHM M ω₀ β c ρ₀ x y₀ (WithLp.toLp 2 ![0, 1, 0]) ε

/-- Definitional unfolding of `rangeFWHM`. -/
lemma rangeFWHM_def (M : ℕ) {N : ℕ} (ω₀ β c : ℝ) (ρ₀ : ℂ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y₀ : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) :
    rangeFWHM M ω₀ β c ρ₀ x y₀ ε =
      sliceFWHM M ω₀ β c ρ₀ x y₀ (WithLp.toLp 2 ![0, 1, 0]) ε := rfl

/-- Uniform distance deviation bound `|‖linearFlightPos a R H N n - y₀‖ - √(R² + H²)| ≤
a / 2 + |x₀| + |y₀c|` and two-sided distance bounds `L / 2 ≤ ‖x_n - y₀‖ ≤ (3 / 2) * L`
whenever `a / 2 + |x₀| + |y₀c| ≤ L / 2`. -/
lemma linearFlightPos_dist_bounds {a R H x₀ y₀c : ℝ} {N : ℕ} (hN : 2 ≤ N) (ha : 0 ≤ a) :
    let L := Real.sqrt (R ^ 2 + H ^ 2)
    let y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x₀, y₀c, 0]
    (∀ n : Fin N, |‖linearFlightPos a R H N n - y₀‖ - L| ≤ a / 2 + |x₀| + |y₀c|) ∧
      (a / 2 + |x₀| + |y₀c| ≤ L / 2 →
        ∀ n : Fin N, L / 2 ≤ ‖linearFlightPos a R H N n - y₀‖ ∧
          ‖linearFlightPos a R H N n - y₀‖ ≤ (3 / 2) * L) := by
  intro L y₀
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    linarith
  let xCenter : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, R, H]
  have hxCenter_norm : ‖xCenter‖ = L := by
    have hsq : ‖xCenter‖ ^ 2 = R ^ 2 + H ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [xCenter, Fin.sum_univ_three]
    rw [← Real.sqrt_sq (norm_nonneg xCenter), hsq]
  have hdev : ∀ n : Fin N, |‖linearFlightPos a R H N n - y₀‖ - L| ≤ a / 2 + |x₀| + |y₀c| := by
    intro n
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n.val
    have hn1 : (n : ℝ) ≤ (N : ℝ) - 1 := by
      have : (n : ℝ) + 1 ≤ N := by exact_mod_cast n.isLt
      linarith
    have hfrac0 : 0 ≤ (n : ℝ) / ((N : ℝ) - 1) := div_nonneg hn0 hN1.le
    have hfrac1 : (n : ℝ) / ((N : ℝ) - 1) ≤ 1 := (div_le_one hN1).mpr hn1
    have hxn_bd : |linearFlightPos a R H N n 0| ≤ a / 2 := by
      rw [linearFlightPos_x, abs_le]
      have ha_frac0 : 0 ≤ a * ((n : ℝ) / ((N : ℝ) - 1)) := mul_nonneg ha hfrac0
      have ha_frac1 : a * ((n : ℝ) / ((N : ℝ) - 1)) ≤ a := mul_le_of_le_one_right ha hfrac1
      rw [mul_div_assoc]
      constructor <;> linarith
    have hx_sub : |linearFlightPos a R H N n 0 - x₀| ≤ a / 2 + |x₀| :=
      (abs_sub _ _).trans (add_le_add hxn_bd le_rfl)
    have hdiff_sq : ‖(linearFlightPos a R H N n - y₀) - xCenter‖ ^ 2 ≤
        (a / 2 + |x₀| + |y₀c|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∑ i : Fin 3, ‖((linearFlightPos a R H N n - y₀) - xCenter) i‖ ^ 2 =
          (linearFlightPos a R H N n 0 - x₀) ^ 2 + (-y₀c) ^ 2 := by
        rw [Fin.sum_univ_three]
        simp [linearFlightPos_y, linearFlightPos_z, y₀, xCenter]
      rw [hcoord, neg_sq]
      have hsq1 : (linearFlightPos a R H N n 0 - x₀) ^ 2 ≤ (a / 2 + |x₀|) ^ 2 := by
        rw [← sq_abs (linearFlightPos a R H N n 0 - x₀)]
        exact pow_le_pow_left₀ (abs_nonneg _) hx_sub 2
      have h1 : 0 ≤ a / 2 + |x₀| := by positivity
      nlinarith [sq_abs y₀c, abs_nonneg y₀c]
    have hdiff_norm : ‖(linearFlightPos a R H N n - y₀) - xCenter‖ ≤ a / 2 + |x₀| + |y₀c| := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ a / 2 + |x₀| + |y₀c|)]
      exact Real.sqrt_le_sqrt hdiff_sq
    calc |‖linearFlightPos a R H N n - y₀‖ - L|
        = |‖linearFlightPos a R H N n - y₀‖ - ‖xCenter‖| := by rw [hxCenter_norm]
      _ ≤ ‖(linearFlightPos a R H N n - y₀) - xCenter‖ := abs_norm_sub_norm_le _ _
      _ ≤ a / 2 + |x₀| + |y₀c| := hdiff_norm
  refine ⟨hdev, fun hgeom n ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hdev n)
  exact ⟨by linarith, by linarith⟩

/-- Witness for the `\label{eq:Fresnel}` discrepancies in `KimTsogka2021-arxiv.tex`
(lines 663–665 and 726) on the GOTCHA parameter configuration (`R = 3550`, `H = 7300`, `c = 3e8`):
`cos θ = H / L ≠ R / L = sin θ`, the exact centered range derivative of the round-trip
travel-time difference `2 (|x_n - y| - |x_n - y₀|) / c` at `y = (0, t, 0)` is
`-2 (R / L) / c` rather than `+(H / L) / c` or `+(R / L) / c`, and the repaired asymptotic
FWHM leading constants `3 / π` and `√3 / (2 π)` differ from `6 / π` and `√3 / π`. -/
theorem fresnel_L663_L665_L726_erratum_witness :
    let R : ℝ := 3550
    let H : ℝ := 7300
    let c : ℝ := 3e8
    let L : ℝ := Real.sqrt (R ^ 2 + H ^ 2)
    let xCenter : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, R, H]
    let eY : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    H / L ≠ R / L ∧
      HasDerivAt (fun t : ℝ ↦ 2 * (‖xCenter - t • eY‖ - ‖xCenter‖) / c)
        (-2 * (R / L) / c) 0 ∧
      -2 * (R / L) / c ≠ (H / L) / c ∧
      -2 * (R / L) / c ≠ (R / L) / c ∧
      (3 / Real.pi : ℝ) ≠ 6 / Real.pi ∧
      Real.sqrt 3 / (2 * Real.pi) ≠ Real.sqrt 3 / Real.pi := by
  intro R H c L xCenter eY
  have hR : R = 3550 := rfl
  have hH : H = 7300 := rfl
  have hc : c = 3e8 := rfl
  have hL_eq : L = Real.sqrt (R ^ 2 + H ^ 2) := rfl
  have hL_pos : 0 < L := by rw [hL_eq, hR, hH]; positivity
  have hx_norm_eq : ‖xCenter‖ = L := by
    have hsq : ‖xCenter‖ ^ 2 = R ^ 2 + H ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [xCenter, Fin.sum_univ_three]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, hL_eq]
  have hnorm_fun : (fun t : ℝ ↦ ‖xCenter - t • eY‖) =
      fun t : ℝ ↦ Real.sqrt (L ^ 2 - 2 * R * t + t ^ 2) := by
    ext t
    have hsq : ‖xCenter - t • eY‖ ^ 2 = L ^ 2 - 2 * R * t + t ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, hL_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
      simp [xCenter, eY]
      ring
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hrad_deriv : HasDerivAt (fun t : ℝ ↦ L ^ 2 - 2 * R * t + t ^ 2) (-2 * R) 0 := by
    have h1 := ((hasDerivAt_const (0 : ℝ) (L ^ 2)).fun_sub
      ((hasDerivAt_id 0).const_mul (2 * R))).fun_add ((hasDerivAt_id 0).fun_pow 2)
    simpa using h1
  have hsqrt_deriv : HasDerivAt (fun t : ℝ ↦ ‖xCenter - t • eY‖) (-R / L) 0 := by
    rw [hnorm_fun]
    have hrad0 : L ^ 2 - 2 * R * 0 + 0 ^ 2 ≠ 0 := by simp [pow_ne_zero 2 hL_pos.ne']
    have hs := hrad_deriv.sqrt hrad0
    refine hs.congr_deriv ?_
    simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, Real.sqrt_sq hL_pos.le]
    field_simp [hL_pos.ne']
  have hτ_deriv : HasDerivAt (fun t : ℝ ↦ 2 * (‖xCenter - t • eY‖ - ‖xCenter‖) / c)
      (-2 * (R / L) / c) 0 := by
    have hlin := (((hsqrt_deriv.sub (hasDerivAt_const 0 ‖xCenter‖)).const_mul 2).div_const c)
    refine hlin.congr_deriv ?_
    ring
  refine ⟨?_, hτ_deriv, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hHR : H = R := (div_left_inj₀ hL_pos.ne').mp heq
    linarith [hH, hR]
  · intro heq
    have h1 : -2 * (R / L) = H / L := by
      have hc0 : c ≠ 0 := by rw [hc]; norm_num
      exact (div_left_inj₀ hc0).mp heq
    have h2 : -2 * R = H := (div_left_inj₀ hL_pos.ne').mp
      (by rw [show (-2 * R) / L = -2 * (R / L) by ring, h1])
    linarith [hH, hR]
  · intro heq
    have h1 : -2 * (R / L) = R / L := by
      have hc0 : c ≠ 0 := by rw [hc]; norm_num
      exact (div_left_inj₀ hc0).mp heq
    have h2 : -2 * R = R := (div_left_inj₀ hL_pos.ne').mp
      (by rw [show (-2 * R) / L = -2 * (R / L) by ring, h1])
    linarith [hR]
  · intro heq
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h1 : (3 : ℝ) = 6 := (div_left_inj₀ hpi).mp heq
    norm_num at h1
  · intro heq
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h1 : Real.sqrt 3 / 2 = Real.sqrt 3 := by
      have h2 := congrArg (· * Real.pi) heq
      field_simp [hpi] at h2 ⊢; exact h2
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

end ResolutionBounds
end Papers.arxiv_2112_12270


