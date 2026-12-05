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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2112_12270.PronySAR
public import Papers.arxiv_2112_12270.RandomTravelTime

import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exact Trigonometric Stability and Random Media Model (`arXiv:2112.12270`)

Formalization of the exact trigonometric imaging functional `1 / F_ε`, its uniform `O(σ² / ε)`
stability under random travel-time perturbations in a `√ε` target neighborhood, direct bridges
to the Prony-SVD Born functional `imagingFunctionalFOfData` with travel-time-perturbed Green's
functions `\label{eq:random_green_func}`, and the random media ray-integral travel-time
perturbation model `\label{eq:rtt}` from Kim and Tsogka (`arXiv:2112.12270`, §§6–7). Companion
module `Benchmarks` provides the §7 numerical geometry checks and joint non-vacuity witnesses.

## Main declarations

All declarations live in `Papers.arxiv_2112_12270`:

* Exact trigonometric imaging functional and Prony-SVD bridges: `fullFunctionalF`,
  `fullHomogImage`, `fullPerturbedImage`, `phiSqExact_eq_norm_sq_phiFactor`,
  `fullFunctionalF_eq_imagingFunctionalFOfData`, `bornPerturbedSingleTargetData`,
  `pronyBlock_bornPerturbedSingleTarget`,
  `imagingFunctionalFOfData_bornPerturbed_eq_fullFunctionalF`,
  `inv_re_imagingFunctionalFOfData_bornPerturbed_eq_fullPerturbedImage`.
* Uniform `O(σ² / ε)` stability and `σ² ≪ ε` selection for `1 / F_ε`:
  `fullImage_expectation_sub_le`, `fullImage_variance_le`, `fullImage_expectation_isBigO`,
  `fullImage_variance_isBigO`, `fullImage_tune_epsilon`, `fullImage_sigma_epsilon_exists`.
* Random media ray-integral travel-time model and Prony-SVD bridge: `randomMediaSigma0`,
  `randomMediaSigmaTilde`, `sigma_tilde_variance_scaling`, `rayTravelTimePerturbation`,
  `rayTravelTimePerturbation_mean_zero`, `rayTravelTimePerturbation_second_moment_le`,
  `bornPerturbed_rayMedia_stability`.

## Source correspondence

Corresponds to `KimTsogka2021-arxiv.tex`:
* `\label{sec:random}`: `fullFunctionalF`, `fullImage_expectation_sub_le`,
  `fullImage_variance_le`, `fullImage_expectation_isBigO`, `fullImage_variance_isBigO`,
  `fullImage_tune_epsilon`, `fullImage_sigma_epsilon_exists`.
* `\label{sec:results}`:
  `bornPerturbedSingleTargetData`, `rayTravelTimePerturbation`,
  `rayTravelTimePerturbation_mean_zero`, `rayTravelTimePerturbation_second_moment_le`,
  `bornPerturbed_rayMedia_stability`, `randomMediaSigma0`, `randomMediaSigmaTilde`,
  `sigma_tilde_variance_scaling`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Matrix Topology ComplexConjugate

noncomputable section

namespace Papers.arxiv_2112_12270

/-! ### Section 1: Exact trigonometric imaging functional and Prony-SVD Born bridges -/

section ExactImagingBridges

/-- Exact single-target imaging functional `F_ε` using the full frequency-sum kernel `|Φ_n|²`
and spatial propagation weight ratio `g_ratio n = |x_n - y₀|² / |x_n - y|²`. -/
def fullFunctionalF (N M : ℕ) (absρ₀ ε : ℝ) (g_ratio : Fin N → ℝ) (ω_freq : Fin M → ℝ)
    (Δτ : Fin N → ℝ) : ℝ :=
  (1 / absρ₀) * ((1 / (N : ℝ)) * ∑ n : Fin N,
    (ε⁻¹ - (ε⁻¹ - 1) * phiSqExact ω_freq Δτ n) * g_ratio n)

/-- Definitional unfolding of `fullFunctionalF`. -/
lemma fullFunctionalF_def (N M : ℕ) (absρ₀ ε : ℝ) (g_ratio : Fin N → ℝ) (ω_freq : Fin M → ℝ)
    (Δτ : Fin N → ℝ) :
    fullFunctionalF N M absρ₀ ε g_ratio ω_freq Δτ =
      (1 / absρ₀) * ((1 / (N : ℝ)) * ∑ n : Fin N,
        (ε⁻¹ - (ε⁻¹ - 1) * phiSqExact ω_freq Δτ n) * g_ratio n) := rfl

/-- Unperturbed homogeneous exact image `1 / F_ε(y; Δτ⁰)`. -/
def fullHomogImage (N M : ℕ) (absρ₀ ε : ℝ) (g_ratio : Fin N → ℝ) (ω_freq : Fin M → ℝ)
    (Δτ₀ : Fin N → ℝ) : ℝ :=
  (fullFunctionalF N M absρ₀ ε g_ratio ω_freq Δτ₀)⁻¹

/-- Definitional unfolding of `fullHomogImage`. -/
lemma fullHomogImage_def (N M : ℕ) (absρ₀ ε : ℝ) (g_ratio : Fin N → ℝ) (ω_freq : Fin M → ℝ)
    (Δτ₀ : Fin N → ℝ) :
    fullHomogImage N M absρ₀ ε g_ratio ω_freq Δτ₀ =
      (fullFunctionalF N M absρ₀ ε g_ratio ω_freq Δτ₀)⁻¹ := rfl

/-- Random travel-time perturbed exact image `1 / F_ε(y; Δτ⁰ + ν(ω))`. -/
def fullPerturbedImage {Ω : Type*} (N M : ℕ) (absρ₀ ε : ℝ) (g_ratio : Fin N → ℝ)
    (ω_freq : Fin M → ℝ) (Δτ₀ : Fin N → ℝ) (ν : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  (fullFunctionalF N M absρ₀ ε g_ratio ω_freq (fun n ↦ Δτ₀ n + ν n ω))⁻¹

/-- Definitional unfolding of `fullPerturbedImage`. -/
lemma fullPerturbedImage_def {Ω : Type*} (N M : ℕ) (absρ₀ ε : ℝ) (g_ratio : Fin N → ℝ)
    (ω_freq : Fin M → ℝ) (Δτ₀ : Fin N → ℝ) (ν : Fin N → Ω → ℝ) (ω : Ω) :
    fullPerturbedImage N M absρ₀ ε g_ratio ω_freq Δτ₀ ν ω =
      (fullFunctionalF N M absρ₀ ε g_ratio ω_freq (fun n ↦ Δτ₀ n + ν n ω))⁻¹ := rfl

/-- Exact identification between `equispacedFreqs` and `centeredFreq`. -/
lemma equispacedFreqs_eq_centeredFreq (ω₀ β : ℝ) (M : ℕ) (m : Fin M) :
    equispacedFreqs ω₀ β M m = centeredFreq ω₀ β M m.val := by
  rw [equispacedFreqs_apply, centeredFreq_apply]

/-- Exact equality `phiSqExact = ‖phiFactor‖²` for round-trip travel-time differences. -/
theorem phiSqExact_eq_norm_sq_phiFactor {M N : ℕ} (ω_freq : Fin M → ℝ) (c : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y₀ y : EuclideanSpace ℝ (Fin 3)) (n : Fin N) :
    phiSqExact ω_freq (fun k ↦ 2 * (‖x k - y‖ - ‖x k - y₀‖) / c) n =
      ‖phiFactor ω_freq c (x n) y₀ y‖ ^ 2 := by
  rw [phiSqExact_def, phiFactor_def]
  congr 2
  refine congr_arg ((1 / (M : ℂ)) * ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
  congr 1; push_cast; ring

/-- Exact equivalence between `fullFunctionalF` and the Prony-SVD Born functional
`imagingFunctionalFOfData` for single-target Born data. -/
theorem fullFunctionalF_eq_imagingFunctionalFOfData {M N : ℕ} (hM : 0 < M)
    (ω₁ Δω c ε : ℝ) {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y₀ y : EuclideanSpace ℝ (Fin 3))
    (hx : ∀ n, x n ≠ y₀) :
    ((fullFunctionalF N M ‖ρ₀‖ ε (fun n ↦ ‖x n - y₀‖ ^ 2 / ‖x n - y‖ ^ 2)
        (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val)
        (fun n ↦ 2 * (‖x n - y‖ - ‖x n - y₀‖) / c) : ℝ) : ℂ) =
      imagingFunctionalFOfData
        (fun n ↦ pronyBlock M (bornSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ (x n) y₀))
        ε 1 (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c x y := by
  rw [imagingFunctionalFOfData_eq_ofReal hM ω₁ Δω c ε hρ₀ x y₀ y hx, fullFunctionalF_def]
  congr 1; simp only [one_div]
  congr 2
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [phiSqExact_eq_norm_sq_phiFactor]

/-- Target value `fullFunctionalF ... (fun _ ↦ 0) = 1 / absρ₀` for unit range ratio. -/
lemma fullFunctionalF_at_target (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (absρ₀ ε : ℝ)
    (ω_freq : Fin M → ℝ) :
    fullFunctionalF N M absρ₀ ε (fun _ ↦ 1) ω_freq (fun _ ↦ 0) = 1 / absρ₀ := by
  rw [fullFunctionalF_def]
  have hphi : ∀ n : Fin N, phiSqExact ω_freq (fun _ : Fin N ↦ (0 : ℝ)) n = 1 := fun n ↦ by
    rw [phiSqExact_eq_phiSqReal hM, phiSqReal_zero hM]
  simp_rw [hphi]
  simp only [mul_one, sub_sub_cancel, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [(Nat.cast_pos.mpr hN).ne']

/-- Uniform positive lower bound `c₁ / absρ₀ ≤ fullFunctionalF` when `c₁ ≤ g_ratio n`. -/
lemma fullFunctionalF_lower_bound {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {absρ₀ ε c₁ : ℝ} (hρ : 0 < absρ₀) (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hc₁ : 0 ≤ c₁)
    {g_ratio : Fin N → ℝ} (hg : ∀ n, c₁ ≤ g_ratio n) (ω_freq : Fin M → ℝ)
    (Δτ : Fin N → ℝ) :
    c₁ / absρ₀ ≤ fullFunctionalF N M absρ₀ ε g_ratio ω_freq Δτ := by
  rw [fullFunctionalF_def]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hε_inv : 0 ≤ ε⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hε_pos).mpr hε_le)
  have hterm : ∀ n : Fin N,
      c₁ ≤ (ε⁻¹ - (ε⁻¹ - 1) * phiSqExact ω_freq Δτ n) * g_ratio n := fun n ↦ by
    have h1 : 1 ≤ ε⁻¹ - (ε⁻¹ - 1) * phiSqExact ω_freq Δτ n := by
      nlinarith [phiSqExact_le_one hM ω_freq Δτ n]
    exact le_trans (by linarith) (mul_le_mul h1 (hg n) hc₁ (by linarith))
  calc c₁ / absρ₀ = (1 / absρ₀) * ((1 / (N : ℝ)) * ∑ _n : Fin N, c₁) := by
        simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hN_pos.ne']
    _ ≤ (1 / absρ₀) * ((1 / (N : ℝ)) *
          ∑ n : Fin N, (ε⁻¹ - (ε⁻¹ - 1) * phiSqExact ω_freq Δτ n) * g_ratio n) := by
        gcongr with n _; exact hterm n

/-- Uniform upper bound on `fullFunctionalF` in a `√ε` neighborhood of the target. -/
lemma fullFunctionalF_upper_bound_near_target {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {absρ₀ ε c₂ BΔ K : ℝ} (hρ : 0 < absρ₀) (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hc₂ : 0 ≤ c₂) {g_ratio : Fin N → ℝ} (hg : ∀ n, g_ratio n ≤ c₂)
    {ω_freq : Fin M → ℝ} (hB : ∀ m k, |ω_freq m - ω_freq k| ≤ BΔ)
    {Δτ₀ : Fin N → ℝ} (hΔ : ∀ n, |Δτ₀ n| ≤ K * Real.sqrt ε) :
    fullFunctionalF N M absρ₀ ε g_ratio ω_freq Δτ₀ ≤
      (c₂ / absρ₀) * (1 + BΔ ^ 2 * K ^ 2 / 2) := by
  rw [fullFunctionalF_def]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hε_inv : 0 ≤ ε⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hε_pos).mpr hε_le)
  have hterm : ∀ n : Fin N,
      (ε⁻¹ - (ε⁻¹ - 1) * phiSqExact ω_freq Δτ₀ n) * g_ratio n ≤
        c₂ * (1 + BΔ ^ 2 * K ^ 2 / 2) := by
    intro n; rw [phiSqExact_eq_phiSqReal hM]
    have hΔsq : Δτ₀ n ^ 2 ≤ K ^ 2 * ε := by
      have hsq : |Δτ₀ n| ^ 2 ≤ (K * Real.sqrt ε) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hΔ n) 2
      rwa [sq_abs, mul_pow, Real.sq_sqrt hε_pos.le] at hsq
    have h1m_bd : 1 - phiSqReal ω_freq (Δτ₀ n) ≤ BΔ ^ 2 * K ^ 2 * ε / 2 :=
      (one_sub_phiSqReal_le hM ω_freq hB (Δτ₀ n)).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΔsq (sq_nonneg BΔ) |>.trans_eq
          (by ring)) (by norm_num))
    have h1m_nn : 0 ≤ 1 - phiSqReal ω_freq (Δτ₀ n) := sub_nonneg.mpr (phiSqReal_le_one hM _ _)
    have hid : ε⁻¹ - (ε⁻¹ - 1) * phiSqReal ω_freq (Δτ₀ n) =
        1 + (ε⁻¹ - 1) * (1 - phiSqReal ω_freq (Δτ₀ n)) := by ring
    have hfac_bd : ε⁻¹ - (ε⁻¹ - 1) * phiSqReal ω_freq (Δτ₀ n) ≤ 1 + BΔ ^ 2 * K ^ 2 / 2 := by
      rw [hid]
      have hsub := mul_le_mul (by linarith : ε⁻¹ - 1 ≤ ε⁻¹) h1m_bd h1m_nn (by positivity)
      rw [show ε⁻¹ * (BΔ ^ 2 * K ^ 2 * ε / 2) = BΔ ^ 2 * K ^ 2 / 2 from by
        field_simp [hε_pos.ne']] at hsub
      linarith
    have hfac_nn : 0 ≤ ε⁻¹ - (ε⁻¹ - 1) * phiSqReal ω_freq (Δτ₀ n) := by
      rw [hid]; exact add_nonneg zero_le_one (mul_nonneg hε_inv h1m_nn)
    rcases le_or_gt 0 (g_ratio n) with hg0 | hg0
    · exact (mul_le_mul hfac_bd (hg n) hg0 (by positivity)).trans_eq (by ring)
    · exact (mul_nonpos_of_nonneg_of_nonpos hfac_nn hg0.le).trans (by positivity)
  calc (1 / absρ₀) * ((1 / (N : ℝ)) *
        ∑ n : Fin N, (ε⁻¹ - (ε⁻¹ - 1) * phiSqExact ω_freq Δτ₀ n) * g_ratio n)
      ≤ (1 / absρ₀) * ((1 / (N : ℝ)) * ∑ _n : Fin N, (c₂ * (1 + BΔ ^ 2 * K ^ 2 / 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hterm n)
          (by positivity)) (by positivity)
    _ = (c₂ / absρ₀) * (1 + BΔ ^ 2 * K ^ 2 / 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hN_pos.ne']

/-- Travel-time-perturbed Born scattered SAR response matching the random-medium Green's function
`\label{eq:random_green_func}` `G(x, y₀; ω) = G₀(x, y₀; ω) exp (i ω ν)` (so the round-trip Born
scattering `ρ₀ G²` acquires `exp (2 i ω ν)`). -/
def bornPerturbedSingleTargetData (ω : ℕ → ℝ) (c : ℝ) (ρ₀ : ℂ)
    (x y₀ : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) (m : ℕ) : ℂ :=
  bornSingleTargetData ω c ρ₀ x y₀ m * Complex.exp (Complex.I * ((2 * ω m * ν : ℝ) : ℂ))

/-- Definitional unfolding of `bornPerturbedSingleTargetData`. -/
lemma bornPerturbedSingleTargetData_def (ω : ℕ → ℝ) (c : ℝ) (ρ₀ : ℂ)
    (x y₀ : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) (m : ℕ) :
    bornPerturbedSingleTargetData ω c ρ₀ x y₀ ν m =
      bornSingleTargetData ω c ρ₀ x y₀ m *
        Complex.exp (Complex.I * ((2 * ω m * ν : ℝ) : ℂ)) := rfl

/-- Expresses `bornPerturbedSingleTargetData` as `ρ₀` times the square of the travel-time-perturbed
spherical Green's function `sphericalGreen (ω m) c x y₀ * exp (i ω_m ν)`. -/
theorem bornPerturbedSingleTargetData_eq_mul_perturbedGreen (ω : ℕ → ℝ) (c : ℝ) (ρ₀ : ℂ)
    (x y₀ : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) (m : ℕ) :
    bornPerturbedSingleTargetData ω c ρ₀ x y₀ ν m =
      ρ₀ * (sphericalGreen (ω m) c x y₀ *
        Complex.exp (Complex.I * ((ω m * ν : ℝ) : ℂ))) ^ 2 := by
  rw [bornPerturbedSingleTargetData_def, bornSingleTargetData_eq_mul_sphericalGreen]
  have hexp :
      (Complex.exp (Complex.I * ((ω m * ν : ℝ) : ℂ))) ^ 2 =
        Complex.exp (Complex.I * ((2 * ω m * ν : ℝ) : ℂ)) := by
    rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [mul_pow, ← mul_assoc, hexp]; ring

/-- Perturbed left unit singular vector of a travel-time-perturbed Born Prony block. -/
def uVecPerturbed (ω₁ Δω c θ₀ : ℝ) (x y₀ : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) (M : ℕ) :
    Fin M → ℂ :=
  fun j ↦ uVec ω₁ Δω c θ₀ x y₀ M j *
    Complex.exp (Complex.I * ((2 * uniformFreq ω₁ Δω j.val * ν : ℝ) : ℂ))

/-- Definitional unfolding of `uVecPerturbed`. -/
lemma uVecPerturbed_def (ω₁ Δω c θ₀ : ℝ) (x y₀ : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) (M : ℕ) :
    uVecPerturbed ω₁ Δω c θ₀ x y₀ ν M =
      fun j ↦ uVec ω₁ Δω c θ₀ x y₀ M j *
        Complex.exp (Complex.I * ((2 * uniformFreq ω₁ Δω j.val * ν : ℝ) : ℂ)) := rfl

/-- Entry formula for `uVecPerturbed`. -/
@[simp, grind =] lemma uVecPerturbed_apply (ω₁ Δω c θ₀ : ℝ) (x y₀ : EuclideanSpace ℝ (Fin 3))
    (ν : ℝ) (M : ℕ) (j : Fin M) :
    uVecPerturbed ω₁ Δω c θ₀ x y₀ ν M j =
      uVec ω₁ Δω c θ₀ x y₀ M j *
        Complex.exp (Complex.I * ((2 * uniformFreq ω₁ Δω j.val * ν : ℝ) : ℂ)) := rfl

/-- Perturbed right unit singular vector of a travel-time-perturbed Born Prony block. -/
def vVecPerturbed (Δω c θ₀ : ℝ) (x y₀ : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) (M : ℕ) :
    Fin M → ℂ :=
  fun k ↦ vVec Δω c θ₀ x y₀ M k *
    Complex.exp (-Complex.I * ((2 * (k.val : ℝ) * Δω * ν : ℝ) : ℂ))

/-- Definitional unfolding of `vVecPerturbed`. -/
lemma vVecPerturbed_def (Δω c θ₀ : ℝ) (x y₀ : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) (M : ℕ) :
    vVecPerturbed Δω c θ₀ x y₀ ν M =
      fun k ↦ vVec Δω c θ₀ x y₀ M k *
        Complex.exp (-Complex.I * ((2 * (k.val : ℝ) * Δω * ν : ℝ) : ℂ)) := rfl

/-- Entry formula for `vVecPerturbed`. -/
@[simp, grind =] lemma vVecPerturbed_apply (Δω c θ₀ : ℝ) (x y₀ : EuclideanSpace ℝ (Fin 3))
    (ν : ℝ) (M : ℕ) (k : Fin M) :
    vVecPerturbed Δω c θ₀ x y₀ ν M k =
      vVec Δω c θ₀ x y₀ M k *
        Complex.exp (-Complex.I * ((2 * (k.val : ℝ) * Δω * ν : ℝ) : ℂ)) := rfl

private lemma norm_exp_neg_I_mul_real (r : ℝ) :
    ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = Complex.I * ((-r : ℝ) : ℂ) from by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal]

private lemma star_uVecPerturbed_dotProduct {M : ℕ} (hM : 0 < M) (ω₁ Δω c θ₀ : ℝ)
    (x y₀ : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) :
    star (uVecPerturbed ω₁ Δω c θ₀ x y₀ ν M) ⬝ᵥ uVecPerturbed ω₁ Δω c θ₀ x y₀ ν M = 1 := by
  rw [dotProduct]
  have hterm : ∀ j : Fin M,
      star (uVecPerturbed ω₁ Δω c θ₀ x y₀ ν M j) * uVecPerturbed ω₁ Δω c θ₀ x y₀ ν M j =
        star (uVec ω₁ Δω c θ₀ x y₀ M j) * uVec ω₁ Δω c θ₀ x y₀ M j := fun j ↦ by
    rw [uVecPerturbed_apply, star_mul]
    rw [show star (Complex.exp (Complex.I * ((2 * uniformFreq ω₁ Δω j.val * ν : ℝ) : ℂ))) =
        Complex.exp (-Complex.I * ((2 * uniformFreq ω₁ Δω j.val * ν : ℝ) : ℂ)) from by
      rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I, map_ofNat]]
    have hexp : Complex.exp (-Complex.I * ((2 * uniformFreq ω₁ Δω j.val * ν : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * uniformFreq ω₁ Δω j.val * ν : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    calc (Complex.exp (-Complex.I * ((2 * uniformFreq ω₁ Δω j.val * ν : ℝ) : ℂ)) *
            star (uVec ω₁ Δω c θ₀ x y₀ M j)) *
          (uVec ω₁ Δω c θ₀ x y₀ M j *
            Complex.exp (Complex.I * ((2 * uniformFreq ω₁ Δω j.val * ν : ℝ) : ℂ)))
        = (star (uVec ω₁ Δω c θ₀ x y₀ M j) * uVec ω₁ Δω c θ₀ x y₀ M j) *
            (Complex.exp (-Complex.I * ((2 * uniformFreq ω₁ Δω j.val * ν : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((2 * uniformFreq ω₁ Δω j.val * ν : ℝ) : ℂ))) := by ring
      _ = star (uVec ω₁ Δω c θ₀ x y₀ M j) * uVec ω₁ Δω c θ₀ x y₀ M j := by rw [hexp, mul_one]
  change ∑ j : Fin M,
      star (uVecPerturbed ω₁ Δω c θ₀ x y₀ ν M j) * uVecPerturbed ω₁ Δω c θ₀ x y₀ ν M j = 1
  simp_rw [hterm]
  exact star_uVec_dotProduct_uVec hM ω₁ Δω c θ₀ x y₀

private lemma star_vVecPerturbed_dotProduct {M : ℕ} (hM : 0 < M) (Δω c θ₀ : ℝ)
    (x y₀ : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) :
    star (vVecPerturbed Δω c θ₀ x y₀ ν M) ⬝ᵥ vVecPerturbed Δω c θ₀ x y₀ ν M = 1 := by
  rw [dotProduct]
  have hterm : ∀ k : Fin M,
      star (vVecPerturbed Δω c θ₀ x y₀ ν M k) * vVecPerturbed Δω c θ₀ x y₀ ν M k =
        star (vVec Δω c θ₀ x y₀ M k) * vVec Δω c θ₀ x y₀ M k := fun k ↦ by
    rw [vVecPerturbed_apply, star_mul]
    rw [show star (Complex.exp (-Complex.I * ((2 * (k.val : ℝ) * Δω * ν : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((2 * (k.val : ℝ) * Δω * ν : ℝ) : ℂ)) from by
      rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I, map_ofNat]]
    have hexp : Complex.exp (Complex.I * ((2 * (k.val : ℝ) * Δω * ν : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((2 * (k.val : ℝ) * Δω * ν : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    calc (Complex.exp (Complex.I * ((2 * (k.val : ℝ) * Δω * ν : ℝ) : ℂ)) *
            star (vVec Δω c θ₀ x y₀ M k)) *
          (vVec Δω c θ₀ x y₀ M k *
            Complex.exp (-Complex.I * ((2 * (k.val : ℝ) * Δω * ν : ℝ) : ℂ)))
        = (star (vVec Δω c θ₀ x y₀ M k) * vVec Δω c θ₀ x y₀ M k) *
            (Complex.exp (Complex.I * ((2 * (k.val : ℝ) * Δω * ν : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((2 * (k.val : ℝ) * Δω * ν : ℝ) : ℂ))) := by ring
      _ = star (vVec Δω c θ₀ x y₀ M k) * vVec Δω c θ₀ x y₀ M k := by rw [hexp, mul_one]
  change ∑ k : Fin M,
      star (vVecPerturbed Δω c θ₀ x y₀ ν M k) * vVecPerturbed Δω c θ₀ x y₀ ν M k = 1
  simp_rw [hterm]
  exact star_vVec_dotProduct_vVec hM Δω c θ₀ x y₀

/-- Rank-one outer-product factorization of a travel-time-perturbed single-target Born Prony
block `pronyBlock M (bornPerturbedSingleTargetData ...)`. -/
theorem pronyBlock_bornPerturbedSingleTarget {M : ℕ} (ω₁ Δω c θ₀ : ℝ) {ρ₀ : ℂ}
    (hρ₀ : ρ₀ = (‖ρ₀‖ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)))
    (x y₀ : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) :
    pronyBlock M (bornPerturbedSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ x y₀ ν) =
      (targetSingularValue M ρ₀ x y₀ : ℂ) •
        Matrix.vecMulVec (uVecPerturbed ω₁ Δω c θ₀ x y₀ ν M)
          (star (vVecPerturbed Δω c θ₀ x y₀ ν M)) := by
  have hbase := pronyBlock_bornSingleTarget (M := M) ω₁ Δω c θ₀ hρ₀ x y₀
  ext j k
  have hjk := congrFun (congrFun hbase j) k
  rw [pronyBlock_apply, bornPerturbedSingleTargetData_def]
  rw [pronyBlock_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
    at hjk
  rw [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
    uVecPerturbed_apply, vVecPerturbed_apply, star_mul]
  rw [show star (Complex.exp (-Complex.I * ((2 * (k.val : ℝ) * Δω * ν : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((2 * (k.val : ℝ) * Δω * ν : ℝ) : ℂ)) from by
    rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I, map_ofNat]]
  have hexp : Complex.exp (Complex.I * ((2 * uniformFreq ω₁ Δω j.val * ν : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((2 * (k.val : ℝ) * Δω * ν : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * uniformFreq ω₁ Δω (j.val + k.val) * ν : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, uniformFreq_add]; congr 1; push_cast; ring
  calc bornSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ x y₀ (j.val + k.val) *
        Complex.exp (Complex.I * ((2 * uniformFreq ω₁ Δω (j.val + k.val) * ν : ℝ) : ℂ))
      = ((targetSingularValue M ρ₀ x y₀ : ℂ) *
          (uVec ω₁ Δω c θ₀ x y₀ M j * star (vVec Δω c θ₀ x y₀ M k))) *
          (Complex.exp (Complex.I * ((2 * uniformFreq ω₁ Δω j.val * ν : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((2 * (k.val : ℝ) * Δω * ν : ℝ) : ℂ))) := by
        rw [hjk, hexp]
    _ = (targetSingularValue M ρ₀ x y₀ : ℂ) *
          (uVec ω₁ Δω c θ₀ x y₀ M j *
            Complex.exp (Complex.I * ((2 * uniformFreq ω₁ Δω j.val * ν : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((2 * (k.val : ℝ) * Δω * ν : ℝ) : ℂ)) *
              star (vVec Δω c θ₀ x y₀ M k))) := by ring

private lemma star_aBlock_mul_vecMulVec_uVecPerturbed {M : ℕ} (hM : 0 < M)
    (ω₁ Δω c θ₀ : ℝ) (x y₀ y : EuclideanSpace ℝ (Fin 3)) (ν : ℝ) :
    star (illuminationABlock (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c x y) ⬝ᵥ
        Matrix.vecMulVec (uVecPerturbed ω₁ Δω c θ₀ x y₀ ν M)
          (star (uVecPerturbed ω₁ Δω c θ₀ x y₀ ν M)) *ᵥ
          illuminationABlock (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c x y =
      ((M : ℝ) / (4 * Real.pi * ‖x - y‖) ^ 2 *
        phiSqExact (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val)
          (fun _ : Fin 1 ↦ 2 * (‖x - y‖ - ‖x - y₀‖) / c - 2 * ν) 0 : ℝ) := by
  let a := illuminationABlock (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c x y
  let u := uVecPerturbed ω₁ Δω c θ₀ x y₀ ν M
  have hsqrt : ((Real.sqrt M : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hM))
  have hsqrt_sq : ((Real.sqrt M : ℝ) : ℂ) * ((Real.sqrt M : ℝ) : ℂ) = (M : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg M)]; simp
  have hu_a : star u ⬝ᵥ a =
      (Complex.exp (-Complex.I * ((θ₀ / 2 : ℝ) : ℂ)) * ((Real.sqrt M : ℝ) : ℂ) /
        ((4 * Real.pi * ‖x - y‖ : ℝ) : ℂ)) *
      ((1 / (M : ℂ)) * ∑ m : Fin M, Complex.exp (Complex.I *
        ((uniformFreq ω₁ Δω m.val : ℂ) * ((2 * (‖x - y‖ - ‖x - y₀‖) / c - 2 * ν : ℝ) : ℂ)))) := by
    rw [dotProduct]
    have hsum : ∑ m : Fin M, star (u m) * a m =
        ∑ m : Fin M, (Complex.exp (-Complex.I * ((θ₀ / 2 : ℝ) : ℂ)) /
            (((Real.sqrt M : ℝ) : ℂ) * ((4 * Real.pi * ‖x - y‖ : ℝ) : ℂ))) *
          Complex.exp (Complex.I *
            ((uniformFreq ω₁ Δω m.val : ℂ) *
              ((2 * (‖x - y‖ - ‖x - y₀‖) / c - 2 * ν : ℝ) : ℂ))) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [u, a]
      rw [uVecPerturbed_apply, illuminationABlock_apply, uVec_apply, star_mul, star_mul, star_div₀]
      rw [show star (Complex.exp (Complex.I * ((θ₀ / 2 : ℝ) : ℂ))) =
          Complex.exp (-Complex.I * ((θ₀ / 2 : ℝ) : ℂ)) from by
        rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
          neg_mul]]
      rw [show star (Complex.exp (Complex.I *
            ((2 * uniformFreq ω₁ Δω m.val * ‖x - y₀‖ / c : ℝ) : ℂ))) =
          Complex.exp (-Complex.I *
            ((2 * uniformFreq ω₁ Δω m.val * ‖x - y₀‖ / c : ℝ) : ℂ)) from by
        rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
          neg_mul]]
      rw [show star (Complex.exp (Complex.I * ((2 * uniformFreq ω₁ Δω m.val * ν : ℝ) : ℂ))) =
          Complex.exp (-Complex.I * ((2 * uniformFreq ω₁ Δω m.val * ν : ℝ) : ℂ)) from by
        rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
          neg_mul]]
      rw [Complex.star_def, Complex.conj_ofReal]
      have hexp :
          Complex.exp (-Complex.I * ((2 * uniformFreq ω₁ Δω m.val * ‖x - y₀‖ / c : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((2 * uniformFreq ω₁ Δω m.val * ν : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((2 * uniformFreq ω₁ Δω m.val * ‖x - y‖ / c : ℝ) : ℂ)) =
          Complex.exp (Complex.I *
            ((uniformFreq ω₁ Δω m.val : ℂ) *
              ((2 * (‖x - y‖ - ‖x - y₀‖) / c - 2 * ν : ℝ) : ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [← hexp]; ring
    change ∑ m : Fin M, star (u m) * a m = _
    rw [hsum, ← Finset.mul_sum]
    have hcoeff : Complex.exp (-Complex.I * ((θ₀ / 2 : ℝ) : ℂ)) /
          (((Real.sqrt M : ℝ) : ℂ) * ((4 * Real.pi * ‖x - y‖ : ℝ) : ℂ)) =
        (Complex.exp (-Complex.I * ((θ₀ / 2 : ℝ) : ℂ)) * ((Real.sqrt M : ℝ) : ℂ) /
          ((4 * Real.pi * ‖x - y‖ : ℝ) : ℂ)) * (1 / (M : ℂ)) := by
      rw [← hsqrt_sq]; field_simp [hsqrt]
    rw [hcoeff, mul_assoc]
  have h1 : star a ⬝ᵥ Matrix.vecMulVec u (star u) *ᵥ a = (star (star u ⬝ᵥ a)) * (star u ⬝ᵥ a) := by
    have hmul : Matrix.vecMulVec u (star u) *ᵥ a = (star u ⬝ᵥ a) • u := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, dotProduct_smul, smul_eq_mul]
    have hcomm : star a ⬝ᵥ u = star (star u ⬝ᵥ a) := by simp [dotProduct, mul_comm]
    rw [hcomm, mul_comm]
  rw [h1, Complex.star_def, Complex.conj_mul', hu_a, phiSqExact_def, ← Complex.ofReal_pow,
    norm_mul, norm_div, norm_mul, norm_exp_neg_I_mul_real, one_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg M),
    Real.norm_of_nonneg (by positivity), mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg M)]

private lemma star_aBlock_dotProduct_aBlock_local {M : ℕ} (ω : Fin M → ℝ) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    star (illuminationABlock ω c x y) ⬝ᵥ illuminationABlock ω c x y =
      ((M : ℝ) / (4 * Real.pi * ‖x - y‖) ^ 2 : ℝ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  have hterm : ∀ m : Fin M, ((‖illuminationABlock ω c x y m‖ ^ 2 : ℝ) : ℂ) =
      ((((4 * Real.pi * ‖x - y‖) ^ 2)⁻¹ : ℝ) : ℂ) := fun m ↦ by
    rw [illuminationABlock_apply, norm_mul, norm_div, norm_one,
      Complex.norm_exp_I_mul_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), one_div, mul_one, inv_pow]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_eq_mul_inv]; push_cast; rfl

/-- Exact equality between the travel-time-perturbed Born Prony-SVD functional
`imagingFunctionalFOfData` (with random-medium Green's function phase `exp (i ω ν)`) and
`fullFunctionalF` evaluated at `Δτ₀ n - 2 * ν n`. -/
theorem imagingFunctionalFOfData_bornPerturbed_eq_fullFunctionalF {M N : ℕ} (hM : 0 < M)
    (ω₁ Δω c ε : ℝ) {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y₀ y : EuclideanSpace ℝ (Fin 3))
    (hx : ∀ n, x n ≠ y₀) (ν : Fin N → ℝ) :
    imagingFunctionalFOfData
        (fun n ↦ pronyBlock M (bornPerturbedSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ (x n) y₀
          (ν n)))
        ε 1 (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c x y =
      ((fullFunctionalF N M ‖ρ₀‖ ε (fun n ↦ ‖x n - y₀‖ ^ 2 / ‖x n - y‖ ^ 2)
        (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val)
        (fun n ↦ 2 * (‖x n - y‖ - ‖x n - y₀‖) / c - 2 * ν n) : ℝ) : ℂ) := by
  let ωVec : Fin M → ℝ := fun m ↦ uniformFreq ω₁ Δω m.val
  let θ₀ := targetPhase ρ₀
  have hρ₀_polar := polar_repr_targetPhase ρ₀
  rw [imagingFunctionalFOfData_eq_sum]
  have hsum :
      ∑ n : Fin N, star (illuminationA ωVec c x y n) ⬝ᵥ
          ((svdLeftUnitary (pronyBlock M (bornPerturbedSingleTargetData (uniformFreq ω₁ Δω)
              c ρ₀ (x n) y₀ (ν n))) : Matrix (Fin M) (Fin M) ℂ) *
            Matrix.diagonal (regSingularDiagInv ε 1 (svdSingularValues (pronyBlock M
              (bornPerturbedSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ (x n) y₀ (ν n))))) *
            (svdLeftUnitary (pronyBlock M (bornPerturbedSingleTargetData (uniformFreq ω₁ Δω)
              c ρ₀ (x n) y₀ (ν n))) : Matrix (Fin M) (Fin M) ℂ)ᴴ) *ᵥ
            illuminationA ωVec c x y n =
        ∑ n : Fin N, (1 / (‖ρ₀‖ : ℂ)) * ((1 / (ε : ℂ) - (1 / (ε : ℂ) - 1) *
            ((phiSqExact ωVec (fun k ↦ 2 * (‖x k - y‖ - ‖x k - y₀‖) / c - 2 * ν k) n : ℝ) :
              ℂ)) *
            (((‖x n - y₀‖ ^ 2 / ‖x n - y‖ ^ 2 : ℝ) : ℂ))) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    let σ₀ := targetSingularValue M ρ₀ (x n) y₀
    have hσ₀_pos : 0 < σ₀ := targetSingularValue_pos hM hρ₀ (hx n)
    have hDn := (pronyBlock_bornPerturbedSingleTarget (M := M) ω₁ Δω c θ₀ hρ₀_polar
      (x n) y₀ (ν n)).symm.trans (svd_eq_mul_diagonal_mul_conjTranspose _)
    have hreg := rankOne_svd_regInv_left hM ε hσ₀_pos
      (star_uVecPerturbed_dotProduct hM ω₁ Δω c θ₀ (x n) y₀ (ν n))
      (star_vVecPerturbed_dotProduct hM Δω c θ₀ (x n) y₀ (ν n))
      (svdSingularValues_nonneg _) (svdSingularValues_antitone _) hDn
    rw [illuminationA_apply, hreg, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, star_aBlock_dotProduct_aBlock_local,
      star_aBlock_mul_vecMulVec_uVecPerturbed hM ω₁ Δω c θ₀ (x n) y₀ y (ν n)]
    have hphi_eq : phiSqExact ωVec (fun _ : Fin 1 ↦ 2 * (‖x n - y‖ - ‖x n - y₀‖) / c - 2 * ν n) 0 =
        phiSqExact ωVec (fun k ↦ 2 * (‖x k - y‖ - ‖x k - y₀‖) / c - 2 * ν k) n := by
      simp only [phiSqExact_def]
    rw [hphi_eq]
    have hM' : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hM.ne')
    have hnormρ : (‖ρ₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hρ₀)
    have hpi : (4 * (Real.pi : ℂ)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hr₀ : (‖x n - y₀‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx n)))
    simp only [σ₀, targetSingularValue_def]; push_cast
    by_cases hy : x n = y
    · have hzero : ‖x n - y‖ = 0 := by simp [hy]
      simp [hzero]
    · have hry : (‖x n - y‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy))
      field_simp [hM', hnormρ, hpi, hr₀, hry]; ring
  rw [hsum, ← Finset.mul_sum, fullFunctionalF_def]
  push_cast
  simp only [one_div]
  ring

/-- Direct equality between the inverted real part of the travel-time-perturbed Prony-SVD image
`(imagingFunctionalFOfData ...).re⁻¹` and `fullPerturbedImage` at `-2 * ν n`. -/
theorem inv_re_imagingFunctionalFOfData_bornPerturbed_eq_fullPerturbedImage {Ω : Type*} {M N : ℕ}
    (hM : 0 < M) (ω₁ Δω c ε : ℝ) {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y₀ y : EuclideanSpace ℝ (Fin 3))
    (hx : ∀ n, x n ≠ y₀) (ν : Fin N → Ω → ℝ) (ω : Ω) :
    ((imagingFunctionalFOfData
        (fun n ↦ pronyBlock M (bornPerturbedSingleTargetData (uniformFreq ω₁ Δω) c ρ₀ (x n) y₀
          (ν n ω)))
        ε 1 (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c x y).re)⁻¹ =
      fullPerturbedImage N M ‖ρ₀‖ ε (fun n ↦ ‖x n - y₀‖ ^ 2 / ‖x n - y‖ ^ 2)
        (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val)
        (fun n ↦ 2 * (‖x n - y‖ - ‖x n - y₀‖) / c) (fun n ω ↦ -2 * ν n ω) ω := by
  rw [imagingFunctionalFOfData_bornPerturbed_eq_fullFunctionalF hM ω₁ Δω c ε hρ₀ x y₀ y hx,
    Complex.ofReal_re, fullPerturbedImage_def]
  congr 2; ext n; ring

end ExactImagingBridges

/-! ### Section 2: Uniform `O(σ² / ε)` stability and tuning for the exact functional -/

section ExactStability

/-- Explicit `O(1)` expectation-error constant for the exact trigonometric functional `1 / F_ε`
in a `√ε` neighborhood of the target. -/
def fullImageExpConst (absρ₀ c₁ c₂ BΔ K : ℝ) : ℝ :=
  let Fmin := c₁ / absρ₀
  let Fmax := (c₂ / absρ₀) * (1 + BΔ ^ 2 * K ^ 2 / 2)
  let CL := c₂ * BΔ ^ 2 * K / absρ₀
  let CR := c₂ * BΔ ^ 2 / absρ₀
  max ((CL ^ 2 + CL * CR + Fmax * CR) / Fmin ^ 3) (absρ₀ / c₁ + CL / Fmin ^ 2)

/-- Definitional unfolding of `fullImageExpConst`. -/
lemma fullImageExpConst_def (absρ₀ c₁ c₂ BΔ K : ℝ) :
    fullImageExpConst absρ₀ c₁ c₂ BΔ K =
      let Fmin := c₁ / absρ₀
      let Fmax := (c₂ / absρ₀) * (1 + BΔ ^ 2 * K ^ 2 / 2)
      let CL := c₂ * BΔ ^ 2 * K / absρ₀
      let CR := c₂ * BΔ ^ 2 / absρ₀
      max ((CL ^ 2 + CL * CR + Fmax * CR) / Fmin ^ 3) (absρ₀ / c₁ + CL / Fmin ^ 2) := rfl

/-- Explicit `O(1)` variance constant for the exact trigonometric functional `1 / F_ε`
in a `√ε` neighborhood of the target. -/
def fullImageVarConst (absρ₀ c₁ c₂ BΔ K : ℝ) : ℝ :=
  let Fmin := c₁ / absρ₀
  let CL := c₂ * BΔ ^ 2 * K / absρ₀
  let CR := c₂ * BΔ ^ 2 / absρ₀
  max (((CL + CR) / Fmin ^ 2) ^ 2) ((absρ₀ / c₁) ^ 2)

/-- Definitional unfolding of `fullImageVarConst`. -/
lemma fullImageVarConst_def (absρ₀ c₁ c₂ BΔ K : ℝ) :
    fullImageVarConst absρ₀ c₁ c₂ BΔ K =
      let Fmin := c₁ / absρ₀
      let CL := c₂ * BΔ ^ 2 * K / absρ₀
      let CR := c₂ * BΔ ^ 2 / absρ₀
      max (((CL + CR) / Fmin ^ 2) ^ 2) ((absρ₀ / c₁) ^ 2) := rfl

/-- Nonnegativity of `fullImageExpConst`. -/
lemma fullImageExpConst_nonneg {absρ₀ c₁ c₂ BΔ K : ℝ} (hρ : 0 < absρ₀) (hc₁ : 0 < c₁)
    (hc₂ : 0 ≤ c₂) (hK : 0 ≤ K) :
    0 ≤ fullImageExpConst absρ₀ c₁ c₂ BΔ K := by
  rw [fullImageExpConst_def]; dsimp only; exact le_max_of_le_right (by positivity)

/-- Nonnegativity of `fullImageVarConst`. -/
lemma fullImageVarConst_nonneg (absρ₀ c₁ c₂ BΔ K : ℝ) :
    0 ≤ fullImageVarConst absρ₀ c₁ c₂ BΔ K := by
  rw [fullImageVarConst_def]; dsimp only; exact le_max_of_le_right (sq_nonneg _)

private lemma aestronglyMeasurable_fullPerturbedImage {Ω : Type*} [MeasurableSpace Ω]
    {N M : ℕ} (hN : 0 < N) (hM : 0 < M) {absρ₀ ε c₁ : ℝ}
    (hρ : 0 < absρ₀) (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hc₁ : 0 < c₁)
    {g_ratio : Fin N → ℝ} (hg : ∀ n, c₁ ≤ g_ratio n) (ω_freq : Fin M → ℝ)
    (Δτ₀ : Fin N → ℝ) {P : Measure Ω} {ν : Fin N → Ω → ℝ}
    (hν_meas : ∀ n, AEStronglyMeasurable (ν n) P) :
    AEStronglyMeasurable (fullPerturbedImage N M absρ₀ ε g_ratio ω_freq Δτ₀ ν) P := by
  have hphi_meas : ∀ n : Fin N, AEStronglyMeasurable
      (fun ω ↦ phiSqReal ω_freq (Δτ₀ n + ν n ω)) P := fun n ↦ by
    simp_rw [phiSqReal_def]
    exact (Finset.univ.aestronglyMeasurable_fun_sum fun m _ ↦
      Finset.univ.aestronglyMeasurable_fun_sum fun k _ ↦
        Real.continuous_cos.comp_aestronglyMeasurable
          ((aestronglyMeasurable_const.add (hν_meas n)).const_mul _)).const_mul _
  have hF_meas : AEStronglyMeasurable
      (fun ω ↦ fullFunctionalF N M absρ₀ ε g_ratio ω_freq (fun n ↦ Δτ₀ n + ν n ω)) P := by
    have heq : (fun ω ↦ fullFunctionalF N M absρ₀ ε g_ratio ω_freq (fun n ↦ Δτ₀ n + ν n ω)) =
        fun ω ↦ (1 / absρ₀) * ((1 / (N : ℝ)) * ∑ n : Fin N,
          (ε⁻¹ - (ε⁻¹ - 1) * phiSqReal ω_freq (Δτ₀ n + ν n ω)) * g_ratio n) := by
      ext ω; rw [fullFunctionalF_def]; congr 2
      exact Finset.sum_congr rfl fun n _ ↦ by rw [phiSqExact_eq_phiSqReal hM]
    rw [heq]
    exact ((Finset.univ.aestronglyMeasurable_fun_sum fun n _ ↦
      (aestronglyMeasurable_const.sub ((hphi_meas n).const_mul _)).mul_const _).const_mul
        _).const_mul _
  have hinv_cont : Continuous (fun x : ℝ ↦ (max (c₁ / absρ₀) x)⁻¹) :=
    Continuous.inv₀ (continuous_const.max continuous_id)
      fun x ↦ (lt_of_lt_of_le (div_pos hc₁ hρ) (le_max_left _ x)).ne'
  refine (hinv_cont.comp_aestronglyMeasurable hF_meas).congr (Eventually.of_forall fun ω ↦ ?_)
  have hlow := fullFunctionalF_lower_bound hN hM hρ hε_pos hε_le hc₁.le hg ω_freq
    (fun n ↦ Δτ₀ n + ν n ω)
  dsimp only
  rw [max_eq_right hlow, fullPerturbedImage_def]

/-- `L²` membership of `fullPerturbedImage` on any probability space under measurable noise. -/
lemma memLp_fullPerturbedImage {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ} (hN : 0 < N)
    (hM : 0 < M) {absρ₀ ε c₁ : ℝ} (hρ : 0 < absρ₀) (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hc₁ : 0 < c₁) {g_ratio : Fin N → ℝ} (hg : ∀ n, c₁ ≤ g_ratio n) (ω_freq : Fin M → ℝ)
    (Δτ₀ : Fin N → ℝ) {P : Measure Ω} [IsProbabilityMeasure P] {ν : Fin N → Ω → ℝ}
    (hν_meas : ∀ n, AEStronglyMeasurable (ν n) P) :
    MemLp (fullPerturbedImage N M absρ₀ ε g_ratio ω_freq Δτ₀ ν) 2 P := by
  refine memLp_of_bounded (a := 0) (b := absρ₀ / c₁) (Eventually.of_forall fun ω ↦ ?_)
    (aestronglyMeasurable_fullPerturbedImage hN hM hρ hε_pos hε_le hc₁ hg ω_freq Δτ₀ hν_meas) 2
  have hlow := fullFunctionalF_lower_bound hN hM hρ hε_pos hε_le hc₁.le hg ω_freq
    (fun n ↦ Δτ₀ n + ν n ω)
  have hF_pos : 0 < fullFunctionalF N M absρ₀ ε g_ratio ω_freq (fun n ↦ Δτ₀ n + ν n ω) :=
    lt_of_lt_of_le (div_pos hc₁ hρ) hlow
  exact ⟨inv_nonneg.mpr hF_pos.le,
    (inv_anti₀ (div_pos hc₁ hρ) hlow).trans_eq (by simp [div_eq_mul_inv])⟩

/-- Integrability of `fullPerturbedImage` on any probability space under measurable noise. -/
lemma integrable_fullPerturbedImage {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ} (hN : 0 < N)
    (hM : 0 < M) {absρ₀ ε c₁ : ℝ} (hρ : 0 < absρ₀) (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hc₁ : 0 < c₁) {g_ratio : Fin N → ℝ} (hg : ∀ n, c₁ ≤ g_ratio n) (ω_freq : Fin M → ℝ)
    (Δτ₀ : Fin N → ℝ) {P : Measure Ω} [IsProbabilityMeasure P] {ν : Fin N → Ω → ℝ}
    (hν_meas : ∀ n, AEStronglyMeasurable (ν n) P) :
    Integrable (fullPerturbedImage N M absρ₀ ε g_ratio ω_freq Δτ₀ ν) P :=
  (memLp_fullPerturbedImage hN hM hρ hε_pos hε_le hc₁ hg ω_freq Δτ₀ hν_meas).integrable one_le_two

private def fullLinTerm (N M : ℕ) (absρ₀ ε : ℝ) (g_ratio : Fin N → ℝ) (ω_freq : Fin M → ℝ)
    (Δτ₀ v : Fin N → ℝ) : ℝ :=
  -((ε⁻¹ - 1) / (absρ₀ * N)) * ∑ n : Fin N, g_ratio n * phiSqDerivReal ω_freq (Δτ₀ n) * v n

private def fullAvgSq (N : ℕ) (ε : ℝ) (v : Fin N → ℝ) : ℝ :=
  ((1 / (N : ℝ)) * ∑ n : Fin N, v n ^ 2) / ε

private lemma fullLinTerm_abs_le {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {absρ₀ ε c₁ c₂ BΔ K : ℝ} (hρ : 0 < absρ₀) (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hc₁ : 0 < c₁) {g_ratio : Fin N → ℝ} (hg_low : ∀ n, c₁ ≤ g_ratio n)
    (hg_high : ∀ n, g_ratio n ≤ c₂) {ω_freq : Fin M → ℝ}
    (hB : ∀ m k, |ω_freq m - ω_freq k| ≤ BΔ) {Δτ₀ : Fin N → ℝ}
    (hK : 0 ≤ K) (hΔ : ∀ n, |Δτ₀ n| ≤ K * Real.sqrt ε) (v : Fin N → ℝ) :
    |fullLinTerm N M absρ₀ ε g_ratio ω_freq Δτ₀ v| ≤
      (c₂ * BΔ ^ 2 * K / absρ₀) * Real.sqrt (fullAvgSq N ε v) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc₂ : 0 ≤ c₂ := le_trans hc₁.le ((hg_low ⟨0, hN⟩).trans (hg_high ⟨0, hN⟩))
  have hBΔ : 0 ≤ BΔ := le_trans (abs_nonneg _) (hB ⟨0, hM⟩ ⟨0, hM⟩)
  have hε_inv_nn : 0 ≤ ε⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hε_pos).mpr hε_le)
  have hderiv : ∀ n : Fin N, |phiSqDerivReal ω_freq (Δτ₀ n)| ≤ BΔ ^ 2 * K * Real.sqrt ε :=
    fun n ↦ (abs_phiSqDerivReal_le hM ω_freq hB (Δτ₀ n)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hΔ n) (sq_nonneg BΔ))
  have hCS_abs : (∑ n : Fin N, |v n|) ^ 2 ≤ (N : ℝ) * ∑ n : Fin N, v n ^ 2 := by
    simpa [sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin N ↦ (1 : ℝ)) (fun n ↦ |v n|)
  have havg_bd : ((1 / (N : ℝ)) * ∑ n : Fin N, |v n|) / Real.sqrt ε ≤
      Real.sqrt (fullAvgSq N ε v) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, mul_pow, Real.sq_sqrt hε_pos.le]
    calc (1 / (N : ℝ)) ^ 2 * (∑ n : Fin N, |v n|) ^ 2 / ε
        ≤ (1 / (N : ℝ)) ^ 2 * ((N : ℝ) * ∑ n : Fin N, v n ^ 2) / ε := by gcongr
      _ = fullAvgSq N ε v := by dsimp [fullAvgSq]; field_simp [hN_pos.ne', hε_pos.ne']
  have hsum_L : |∑ n : Fin N, g_ratio n * phiSqDerivReal ω_freq (Δτ₀ n) * v n| ≤
      c₂ * (BΔ ^ 2 * K * Real.sqrt ε) * ∑ n : Fin N, |v n| := by
    calc |∑ n : Fin N, _| ≤ ∑ n : Fin N, |g_ratio n * phiSqDerivReal ω_freq (Δτ₀ n) * v n| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n : Fin N, c₂ * (BΔ ^ 2 * K * Real.sqrt ε) * |v n| := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (le_trans hc₁.le (hg_low n))]
          gcongr; exacts [hg_high n, hderiv n]
      _ = c₂ * (BΔ ^ 2 * K * Real.sqrt ε) * ∑ n : Fin N, |v n| := by rw [← Finset.mul_sum]
  rw [show |fullLinTerm N M absρ₀ ε g_ratio ω_freq Δτ₀ v| = ((ε⁻¹ - 1) / (absρ₀ * N)) *
      |∑ n : Fin N, g_ratio n * phiSqDerivReal ω_freq (Δτ₀ n) * v n| from by
    simp only [fullLinTerm, abs_mul, abs_neg, abs_div, abs_of_nonneg hε_inv_nn,
      abs_of_pos (mul_pos hρ hN_pos)]]
  calc ((ε⁻¹ - 1) / (absρ₀ * N)) * |∑ n : Fin N, _|
      ≤ (ε⁻¹ / (absρ₀ * N)) * (c₂ * (BΔ ^ 2 * K * Real.sqrt ε) * ∑ n : Fin N, |v n|) := by
        gcongr; linarith
    _ = (c₂ * BΔ ^ 2 * K / absρ₀) * (((1 / (N : ℝ)) * ∑ n : Fin N, |v n|) / Real.sqrt ε) := by
        have hsq := Real.sq_sqrt hε_pos.le
        field_simp [hρ.ne', hN_pos.ne', (Real.sqrt_pos.mpr hε_pos).ne', hε_pos.ne']
        rw [hsq]; ring
    _ ≤ (c₂ * BΔ ^ 2 * K / absρ₀) * Real.sqrt (fullAvgSq N ε v) :=
        mul_le_mul_of_nonneg_left havg_bd (by positivity)

private lemma fullRemTerm_abs_le {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {absρ₀ ε c₁ c₂ BΔ : ℝ} (hρ : 0 < absρ₀) (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hc₁ : 0 < c₁) {g_ratio : Fin N → ℝ} (hg_low : ∀ n, c₁ ≤ g_ratio n)
    (hg_high : ∀ n, g_ratio n ≤ c₂) {ω_freq : Fin M → ℝ}
    (hB : ∀ m k, |ω_freq m - ω_freq k| ≤ BΔ) (Δτ₀ v : Fin N → ℝ) :
    |fullFunctionalF N M absρ₀ ε g_ratio ω_freq (fun n ↦ Δτ₀ n + v n) -
        fullFunctionalF N M absρ₀ ε g_ratio ω_freq Δτ₀ -
        fullLinTerm N M absρ₀ ε g_ratio ω_freq Δτ₀ v| ≤
      (c₂ * BΔ ^ 2 / absρ₀) * fullAvgSq N ε v := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc₂ : 0 ≤ c₂ := le_trans hc₁.le ((hg_low ⟨0, hN⟩).trans (hg_high ⟨0, hN⟩))
  have hε_inv_nn : 0 ≤ ε⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hε_pos).mpr hε_le)
  have hR_eq : fullFunctionalF N M absρ₀ ε g_ratio ω_freq (fun n ↦ Δτ₀ n + v n) -
      fullFunctionalF N M absρ₀ ε g_ratio ω_freq Δτ₀ -
      fullLinTerm N M absρ₀ ε g_ratio ω_freq Δτ₀ v =
      -((ε⁻¹ - 1) / (absρ₀ * N)) * ∑ n : Fin N, g_ratio n *
        (phiSqReal ω_freq (Δτ₀ n + v n) - phiSqReal ω_freq (Δτ₀ n) -
          phiSqDerivReal ω_freq (Δτ₀ n) * v n) := by
    simp only [fullFunctionalF_def, fullLinTerm]
    simp_rw [phiSqExact_eq_phiSqReal hM ω_freq]
    set S1 := ∑ n : Fin N, (ε⁻¹ - (ε⁻¹ - 1) * phiSqReal ω_freq (Δτ₀ n + v n)) * g_ratio n
    set S2 := ∑ n : Fin N, (ε⁻¹ - (ε⁻¹ - 1) * phiSqReal ω_freq (Δτ₀ n)) * g_ratio n
    set S3 := ∑ n : Fin N, g_ratio n * phiSqDerivReal ω_freq (Δτ₀ n) * v n
    rw [show (1 / absρ₀) * ((1 / (N : ℝ)) * S1) - (1 / absρ₀) * ((1 / (N : ℝ)) * S2) -
        -((ε⁻¹ - 1) / (absρ₀ * N)) * S3 =
        (1 / (absρ₀ * N)) * ((S1 - S2) + (ε⁻¹ - 1) * S3) by ring]
    have h12 : S1 - S2 =
        -(ε⁻¹ - 1) * ∑ n : Fin N, g_ratio n *
          (phiSqReal ω_freq (Δτ₀ n + v n) - phiSqReal ω_freq (Δτ₀ n)) := by
      simp only [S1, S2, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [h12]
    rw [show (1 / (absρ₀ * N)) * (-(ε⁻¹ - 1) * ∑ n : Fin N, g_ratio n *
          (phiSqReal ω_freq (Δτ₀ n + v n) - phiSqReal ω_freq (Δτ₀ n)) +
          (ε⁻¹ - 1) * S3) =
        -((ε⁻¹ - 1) / (absρ₀ * N)) * (∑ n : Fin N, g_ratio n *
          (phiSqReal ω_freq (Δτ₀ n + v n) - phiSqReal ω_freq (Δτ₀ n)) - S3) by ring]
    congr 1; simp only [S3, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hR_eq, abs_mul, abs_neg, abs_div, abs_of_nonneg hε_inv_nn, abs_of_pos (mul_pos hρ hN_pos)]
  have hsum_R : |∑ n : Fin N, g_ratio n * (phiSqReal ω_freq (Δτ₀ n + v n) -
      phiSqReal ω_freq (Δτ₀ n) - phiSqDerivReal ω_freq (Δτ₀ n) * v n)| ≤
      c₂ * BΔ ^ 2 * ∑ n : Fin N, v n ^ 2 := by
    calc |∑ n : Fin N, _| ≤ ∑ n : Fin N, |g_ratio n * (phiSqReal ω_freq (Δτ₀ n + v n) -
            phiSqReal ω_freq (Δτ₀ n) - phiSqDerivReal ω_freq (Δτ₀ n) * v n)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n : Fin N, c₂ * BΔ ^ 2 * v n ^ 2 := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (le_trans hc₁.le (hg_low n)), mul_assoc]
          exact mul_le_mul (hg_high n) (abs_phiSqReal_taylor_le hM ω_freq hB (Δτ₀ n) (v n))
            (abs_nonneg _) hc₂
      _ = c₂ * BΔ ^ 2 * ∑ n : Fin N, v n ^ 2 := by rw [← Finset.mul_sum]
  calc ((ε⁻¹ - 1) / (absρ₀ * N)) * |∑ n : Fin N, _|
      ≤ (ε⁻¹ / (absρ₀ * N)) * (c₂ * BΔ ^ 2 * ∑ n : Fin N, v n ^ 2) := by gcongr; linarith
    _ = (c₂ * BΔ ^ 2 / absρ₀) * fullAvgSq N ε v := by
        dsimp [fullAvgSq]; field_simp [hρ.ne', hN_pos.ne', hε_pos.ne']

private lemma fullAvgSq_integrable_and_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {ε σ : ℝ} (hε_pos : 0 < ε) {P : Measure Ω} {ν : Fin N → Ω → ℝ}
    (hν_sq_int : ∀ n, Integrable (fun ω ↦ ν n ω ^ 2) P)
    (hν_var : ∀ n, ∫ ω, ν n ω ^ 2 ∂P ≤ σ ^ 2) :
    Integrable (fun ω ↦ fullAvgSq N ε (fun n ↦ ν n ω)) P ∧
      ∫ ω, fullAvgSq N ε (fun n ↦ ν n ω) ∂P ≤ σ ^ 2 / ε := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨((integrable_finsetSum Finset.univ fun n _ ↦ hν_sq_int n).const_mul _).div_const ε, ?_⟩
  have hsum : ∫ ω, fullAvgSq N ε (fun n ↦ ν n ω) ∂P =
      ((1 / (N : ℝ)) * ∑ n : Fin N, ∫ ω, ν n ω ^ 2 ∂P) / ε := by
    simp only [fullAvgSq, integral_div, integral_const_mul]
    rw [integral_finsetSum Finset.univ (fun n _ ↦ hν_sq_int n)]
  rw [hsum]
  calc ((1 / (N : ℝ)) * ∑ n : Fin N, ∫ ω, ν n ω ^ 2 ∂P) / ε
      ≤ ((1 / (N : ℝ)) * ∑ _n : Fin N, σ ^ 2) / ε := by gcongr with n _; exact hν_var n
    _ = σ ^ 2 / ε := by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp

private lemma fullImage_inv_diff_le {Fmin F₀ F₁ absρ₀ c₁ : ℝ} (hρ : 0 < absρ₀) (hc₁ : 0 < c₁)
    (hFmin : Fmin = c₁ / absρ₀) (h0 : Fmin ≤ F₀) (h1 : Fmin ≤ F₁) :
    |F₁⁻¹ - F₀⁻¹| ≤ absρ₀ / c₁ := by
  have hFmin_pos : 0 < Fmin := by rw [hFmin]; exact div_pos hc₁ hρ
  have hF₀_pos : 0 < F₀ := lt_of_lt_of_le hFmin_pos h0
  have hF₁_pos : 0 < F₁ := lt_of_lt_of_le hFmin_pos h1
  have hb1 : F₁⁻¹ ≤ absρ₀ / c₁ := (inv_anti₀ hFmin_pos h1).trans_eq (by rw [hFmin, inv_div])
  have hb0 : F₀⁻¹ ≤ absρ₀ / c₁ := (inv_anti₀ hFmin_pos h0).trans_eq (by rw [hFmin, inv_div])
  exact abs_sub_le_iff.mpr ⟨by linarith [inv_pos.mpr hF₀_pos], by linarith [inv_pos.mpr hF₁_pos]⟩

private lemma fullImage_pointwise_bounds {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {absρ₀ ε c₁ c₂ BΔ K : ℝ} (hρ : 0 < absρ₀) (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hc₁ : 0 < c₁) {g_ratio : Fin N → ℝ} (hg_low : ∀ n, c₁ ≤ g_ratio n)
    (hg_high : ∀ n, g_ratio n ≤ c₂) {ω_freq : Fin M → ℝ}
    (hB : ∀ m k, |ω_freq m - ω_freq k| ≤ BΔ) {Δτ₀ : Fin N → ℝ}
    (hK : 0 ≤ K) (hΔ : ∀ n, |Δτ₀ n| ≤ K * Real.sqrt ε) (v : Fin N → ℝ) :
    let F₀ := fullFunctionalF N M absρ₀ ε g_ratio ω_freq Δτ₀
    let F₁ := fullFunctionalF N M absρ₀ ε g_ratio ω_freq (fun n ↦ Δτ₀ n + v n)
    let L := fullLinTerm N M absρ₀ ε g_ratio ω_freq Δτ₀ v
    let S := fullAvgSq N ε v
    |F₁⁻¹ - F₀⁻¹ + L / F₀ ^ 2| ≤ fullImageExpConst absρ₀ c₁ c₂ BΔ K * S ∧
      (F₁⁻¹ - F₀⁻¹) ^ 2 ≤ fullImageVarConst absρ₀ c₁ c₂ BΔ K * S := by
  intro F₀ F₁ L S
  have hc₂ : 0 ≤ c₂ := le_trans hc₁.le ((hg_low ⟨0, hN⟩).trans (hg_high ⟨0, hN⟩))
  have hBΔ : 0 ≤ BΔ := le_trans (abs_nonneg _) (hB ⟨0, hM⟩ ⟨0, hM⟩)
  set Fmin : ℝ := c₁ / absρ₀
  set Fmax : ℝ := (c₂ / absρ₀) * (1 + BΔ ^ 2 * K ^ 2 / 2)
  set CL : ℝ := c₂ * BΔ ^ 2 * K / absρ₀
  set CR : ℝ := c₂ * BΔ ^ 2 / absρ₀
  have hFmin_pos : 0 < Fmin := div_pos hc₁ hρ
  have hF₀_low : Fmin ≤ F₀ := fullFunctionalF_lower_bound hN hM hρ hε_pos hε_le hc₁.le hg_low _ _
  have hF₀_high : F₀ ≤ Fmax :=
    fullFunctionalF_upper_bound_near_target hN hM hρ hε_pos hε_le hc₂ hg_high hB hΔ
  have hF₁_low : Fmin ≤ F₁ := fullFunctionalF_lower_bound hN hM hρ hε_pos hε_le hc₁.le hg_low _ _
  have hF₀_pos : 0 < F₀ := lt_of_lt_of_le hFmin_pos hF₀_low
  have hF₁_pos : 0 < F₁ := lt_of_lt_of_le hFmin_pos hF₁_low
  set R₂ : ℝ := F₁ - F₀ - L
  have hS_nn : 0 ≤ S :=
    div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hε_pos.le
  have hL_bd : |L| ≤ CL * Real.sqrt S :=
    fullLinTerm_abs_le hN hM hρ hε_pos hε_le hc₁ hg_low hg_high hB hK hΔ v
  have hR_bd : |R₂| ≤ CR * S :=
    fullRemTerm_abs_le hN hM hρ hε_pos hε_le hc₁ hg_low hg_high hB Δτ₀ v
  rcases le_or_gt S 1 with hS1 | hS1
  · have hsqrt_le : Real.sqrt S ≤ 1 := (Real.sqrt_le_sqrt hS1).trans_eq Real.sqrt_one
    have hS_le_sqrt : S ≤ Real.sqrt S := (Real.le_sqrt hS_nn hS_nn).mpr (by nlinarith)
    constructor
    · have hid : F₁⁻¹ - F₀⁻¹ + L / F₀ ^ 2 = (L * (L + R₂) - F₀ * R₂) / (F₀ ^ 2 * F₁) := by
        have hF₁_eq : F₁ = F₀ + L + R₂ := by simp [R₂]
        field_simp [hF₀_pos.ne', hF₁_pos.ne']; rw [hF₁_eq]; ring
      have hL_sq : |L| ^ 2 ≤ CL ^ 2 * S := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) hL_bd 2
        simpa [mul_pow, Real.sq_sqrt hS_nn] using h1
      have hLR : |L| * |R₂| ≤ CL * CR * S := by
        calc |L| * |R₂| ≤ (CL * Real.sqrt S) * (CR * S) :=
              mul_le_mul hL_bd hR_bd (abs_nonneg _) (by positivity)
          _ = CL * CR * Real.sqrt S * S := by ring
          _ ≤ CL * CR * 1 * S := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) hS_nn
          _ = CL * CR * S := by ring
      have hFR : F₀ * |R₂| ≤ Fmax * CR * S :=
        (mul_le_mul hF₀_high hR_bd (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hnum : |L * (L + R₂) - F₀ * R₂| ≤ (CL ^ 2 + CL * CR + Fmax * CR) * S := by
        calc |L * (L + R₂) - F₀ * R₂| ≤ |L * (L + R₂)| + |F₀ * R₂| := abs_sub _ _
          _ = |L| * |L + R₂| + F₀ * |R₂| := by rw [abs_mul, abs_mul, abs_of_pos hF₀_pos]
          _ ≤ |L| * (|L| + |R₂|) + F₀ * |R₂| := by gcongr; exact abs_add_le _ _
          _ = |L| ^ 2 + |L| * |R₂| + F₀ * |R₂| := by ring
          _ ≤ (CL ^ 2 + CL * CR + Fmax * CR) * S := by linarith
      have hden_ge : Fmin ^ 3 ≤ F₀ ^ 2 * F₁ :=
        (show Fmin ^ 3 = Fmin ^ 2 * Fmin by ring).symm ▸
          mul_le_mul (pow_le_pow_left₀ hFmin_pos.le hF₀_low 2) hF₁_low hFmin_pos.le (sq_nonneg F₀)
      rw [hid, abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hF₀_pos) hF₁_pos)]
      calc |L * (L + R₂) - F₀ * R₂| / (F₀ ^ 2 * F₁)
          ≤ ((CL ^ 2 + CL * CR + Fmax * CR) * S) / Fmin ^ 3 :=
            div_le_div₀ (by positivity) hnum (pow_pos hFmin_pos 3) hden_ge
        _ = ((CL ^ 2 + CL * CR + Fmax * CR) / Fmin ^ 3) * S := by ring
        _ ≤ fullImageExpConst absρ₀ c₁ c₂ BΔ K * S := by
            rw [fullImageExpConst_def]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hS_nn
    · have hF_diff : |F₁ - F₀| ≤ (CL + CR) * Real.sqrt S := by
        rw [show F₁ - F₀ = L + R₂ by simp [R₂]]
        calc |L + R₂| ≤ |L| + |R₂| := abs_add_le _ _
          _ ≤ CL * Real.sqrt S + CR * S := add_le_add hL_bd hR_bd
          _ ≤ CL * Real.sqrt S + CR * Real.sqrt S := by gcongr
          _ = (CL + CR) * Real.sqrt S := by ring
      have hI_diff : |F₁⁻¹ - F₀⁻¹| ≤ ((CL + CR) / Fmin ^ 2) * Real.sqrt S := by
        rw [show F₁⁻¹ - F₀⁻¹ = (F₀ - F₁) / (F₀ * F₁) from by field_simp [hF₁_pos.ne', hF₀_pos.ne'],
          abs_div, abs_sub_comm, abs_of_pos (mul_pos hF₀_pos hF₁_pos)]
        have hden : Fmin ^ 2 ≤ F₀ * F₁ :=
          (sq Fmin).symm ▸ mul_le_mul hF₀_low hF₁_low hFmin_pos.le hF₀_pos.le
        exact (div_le_div₀ (by positivity) hF_diff (sq_pos_of_pos hFmin_pos) hden).trans_eq
          (by ring)
      have hsq : (F₁⁻¹ - F₀⁻¹) ^ 2 ≤ (((CL + CR) / Fmin ^ 2) * Real.sqrt S) ^ 2 := by
        rw [← sq_abs (F₁⁻¹ - F₀⁻¹)]; exact pow_le_pow_left₀ (abs_nonneg _) hI_diff 2
      rw [mul_pow, Real.sq_sqrt hS_nn] at hsq
      rw [fullImageVarConst_def]
      exact hsq.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hS_nn)
  · have hinv_bd := fullImage_inv_diff_le hρ hc₁ rfl hF₀_low hF₁_low
    have hsqrt_le : Real.sqrt S ≤ S := Real.sqrt_le_iff.mpr ⟨hS_nn, by nlinarith⟩
    constructor
    · have hL_div : |L / F₀ ^ 2| ≤ (CL / Fmin ^ 2) * S := by
        rw [abs_div, abs_of_pos (sq_pos_of_pos hF₀_pos)]
        calc |L| / F₀ ^ 2 ≤ (CL * Real.sqrt S) / Fmin ^ 2 :=
              div_le_div₀ (by positivity) hL_bd (sq_pos_of_pos hFmin_pos)
                (pow_le_pow_left₀ hFmin_pos.le hF₀_low 2)
          _ ≤ (CL * S) / Fmin ^ 2 := by gcongr
          _ = (CL / Fmin ^ 2) * S := by ring
      calc |F₁⁻¹ - F₀⁻¹ + L / F₀ ^ 2| ≤ |F₁⁻¹ - F₀⁻¹| + |L / F₀ ^ 2| := abs_add_le _ _
        _ ≤ (absρ₀ / c₁) * S + (CL / Fmin ^ 2) * S := by
            linarith [le_mul_of_one_le_right (div_nonneg hρ.le hc₁.le) hS1.le]
        _ = (absρ₀ / c₁ + CL / Fmin ^ 2) * S := by ring
        _ ≤ fullImageExpConst absρ₀ c₁ c₂ BΔ K * S := by
            rw [fullImageExpConst_def]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hS_nn
    · have hsq : (F₁⁻¹ - F₀⁻¹) ^ 2 ≤ (absρ₀ / c₁) ^ 2 := by
        rw [← sq_abs (F₁⁻¹ - F₀⁻¹)]; exact pow_le_pow_left₀ (abs_nonneg _) hinv_bd 2
      rw [fullImageVarConst_def]
      exact (hsq.trans (le_mul_of_one_le_right (sq_nonneg _) hS1.le)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hS_nn)

/-- Non-asymptotic expectation error bound for the exact trigonometric imaging functional
`1 / F_ε(y; Δτ⁰ + ν)` in a `√ε` neighborhood of the target. -/
theorem fullImage_expectation_sub_le {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ} (hN : 0 < N)
    (hM : 0 < M) {absρ₀ ε c₁ c₂ BΔ K σ : ℝ} (hρ : 0 < absρ₀) (hε_pos : 0 < ε)
    (hε_le : ε ≤ 1) (hc₁ : 0 < c₁) {g_ratio : Fin N → ℝ}
    (hg_low : ∀ n, c₁ ≤ g_ratio n) (hg_high : ∀ n, g_ratio n ≤ c₂)
    {ω_freq : Fin M → ℝ} (hB : ∀ m k, |ω_freq m - ω_freq k| ≤ BΔ)
    {Δτ₀ : Fin N → ℝ} (hK : 0 ≤ K) (hΔ : ∀ n, |Δτ₀ n| ≤ K * Real.sqrt ε)
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Fin N → Ω → ℝ}
    (hν_meas : ∀ n, AEStronglyMeasurable (ν n) P)
    (hν_mean : ∀ n, ∫ ω, ν n ω ∂P = 0)
    (hν_sq_int : ∀ n, Integrable (fun ω ↦ ν n ω ^ 2) P)
    (hν_var : ∀ n, ∫ ω, ν n ω ^ 2 ∂P ≤ σ ^ 2) :
    |∫ ω, fullPerturbedImage N M absρ₀ ε g_ratio ω_freq Δτ₀ ν ω ∂P -
        fullHomogImage N M absρ₀ ε g_ratio ω_freq Δτ₀| ≤
      fullImageExpConst absρ₀ c₁ c₂ BΔ K * (σ ^ 2 / ε) := by
  have hc₂ : 0 ≤ c₂ := le_trans hc₁.le ((hg_low ⟨0, hN⟩).trans (hg_high ⟨0, hN⟩))
  set F₀ := fullFunctionalF N M absρ₀ ε g_ratio ω_freq Δτ₀
  let L : Ω → ℝ := fun ω ↦ fullLinTerm N M absρ₀ ε g_ratio ω_freq Δτ₀ (fun n ↦ ν n ω)
  have hν_int : ∀ n, Integrable (ν n) P := fun n ↦
    ((memLp_two_iff_integrable_sq (hν_meas n)).mpr (hν_sq_int n)).integrable one_le_two
  have hlin_int : Integrable (fun ω ↦ L ω / F₀ ^ 2) P :=
    ((integrable_finsetSum Finset.univ fun n _ ↦ (hν_int n).const_mul _).const_mul _).div_const _
  have hlin_mean : ∫ ω, L ω / F₀ ^ 2 ∂P = 0 := by
    have hs : ∫ ω, ∑ n : Fin N, g_ratio n * phiSqDerivReal ω_freq (Δτ₀ n) * ν n ω ∂P = 0 := by
      rw [integral_finsetSum Finset.univ (fun n _ ↦ (hν_int n).const_mul _)]
      exact Finset.sum_eq_zero fun n _ ↦ by rw [integral_const_mul, hν_mean n, mul_zero]
    simp only [L, fullLinTerm, integral_div, integral_const_mul, hs, mul_zero, zero_div]
  have himg_int := integrable_fullPerturbedImage hN hM hρ hε_pos hε_le hc₁ hg_low ω_freq Δτ₀ hν_meas
  have hsub_int : Integrable (fun ω ↦
      fullPerturbedImage N M absρ₀ ε g_ratio ω_freq Δτ₀ ν ω -
        fullHomogImage N M absρ₀ ε g_ratio ω_freq Δτ₀) P :=
    himg_int.sub (integrable_const _)
  let rem : Ω → ℝ := fun ω ↦
    fullPerturbedImage N M absρ₀ ε g_ratio ω_freq Δτ₀ ν ω -
      fullHomogImage N M absρ₀ ε g_ratio ω_freq Δτ₀ + L ω / F₀ ^ 2
  have hrem_eq : ∫ ω, rem ω ∂P =
      ∫ ω, fullPerturbedImage N M absρ₀ ε g_ratio ω_freq Δτ₀ ν ω ∂P -
        fullHomogImage N M absρ₀ ε g_ratio ω_freq Δτ₀ := by
    rw [integral_add (f := fun ω ↦ fullPerturbedImage N M absρ₀ ε g_ratio ω_freq Δτ₀ ν ω -
        fullHomogImage N M absρ₀ ε g_ratio ω_freq Δτ₀) (g := fun ω ↦ L ω / F₀ ^ 2)
        hsub_int hlin_int, hlin_mean, add_zero, integral_sub himg_int (integrable_const _),
      integral_const]
    simp
  obtain ⟨hS_int, hS_int_le⟩ := fullAvgSq_integrable_and_le hN hε_pos hν_sq_int hν_var
  rw [← hrem_eq]
  calc |∫ ω, rem ω ∂P| ≤ ∫ ω, |rem ω| ∂P := norm_integral_le_integral_norm rem
    _ ≤ ∫ ω, fullImageExpConst absρ₀ c₁ c₂ BΔ K * fullAvgSq N ε (fun n ↦ ν n ω) ∂P :=
        integral_mono (hsub_int.add hlin_int).abs (hS_int.const_mul _) fun ω ↦
          (fullImage_pointwise_bounds hN hM hρ hε_pos hε_le hc₁ hg_low hg_high hB hK hΔ _).1
    _ = fullImageExpConst absρ₀ c₁ c₂ BΔ K * ∫ ω, fullAvgSq N ε (fun n ↦ ν n ω) ∂P :=
        integral_const_mul _ _
    _ ≤ fullImageExpConst absρ₀ c₁ c₂ BΔ K * (σ ^ 2 / ε) :=
        mul_le_mul_of_nonneg_left hS_int_le (fullImageExpConst_nonneg hρ hc₁ hc₂ hK)

/-- Non-asymptotic variance bound for the exact trigonometric imaging functional
`1 / F_ε(y; Δτ⁰ + ν)` in a `√ε` neighborhood of the target. -/
theorem fullImage_variance_le {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ} (hN : 0 < N)
    (hM : 0 < M) {absρ₀ ε c₁ c₂ BΔ K σ : ℝ} (hρ : 0 < absρ₀) (hε_pos : 0 < ε)
    (hε_le : ε ≤ 1) (hc₁ : 0 < c₁) {g_ratio : Fin N → ℝ}
    (hg_low : ∀ n, c₁ ≤ g_ratio n) (hg_high : ∀ n, g_ratio n ≤ c₂)
    {ω_freq : Fin M → ℝ} (hB : ∀ m k, |ω_freq m - ω_freq k| ≤ BΔ)
    {Δτ₀ : Fin N → ℝ} (hK : 0 ≤ K) (hΔ : ∀ n, |Δτ₀ n| ≤ K * Real.sqrt ε)
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Fin N → Ω → ℝ}
    (hν_meas : ∀ n, AEStronglyMeasurable (ν n) P)
    (hν_sq_int : ∀ n, Integrable (fun ω ↦ ν n ω ^ 2) P)
    (hν_var : ∀ n, ∫ ω, ν n ω ^ 2 ∂P ≤ σ ^ 2) :
    Var[fun ω ↦ fullPerturbedImage N M absρ₀ ε g_ratio ω_freq Δτ₀ ν ω; P] ≤
      fullImageVarConst absρ₀ c₁ c₂ BΔ K * (σ ^ 2 / ε) := by
  have hm := aestronglyMeasurable_fullPerturbedImage hN hM hρ hε_pos hε_le hc₁ hg_low ω_freq Δτ₀
    hν_meas
  have hdiff_int : Integrable (fun ω ↦
      (fullPerturbedImage N M absρ₀ ε g_ratio ω_freq Δτ₀ ν ω -
        fullHomogImage N M absρ₀ ε g_ratio ω_freq Δτ₀) ^ 2) P :=
    ((memLp_fullPerturbedImage hN hM hρ hε_pos hε_le hc₁ hg_low ω_freq Δτ₀ hν_meas).sub
      (memLp_const _)).integrable_sq
  obtain ⟨hS_int, hS_int_le⟩ := fullAvgSq_integrable_and_le hN hε_pos hν_sq_int hν_var
  calc Var[fun ω ↦ fullPerturbedImage N M absρ₀ ε g_ratio ω_freq Δτ₀ ν ω; P]
      = Var[fun ω ↦ fullPerturbedImage N M absρ₀ ε g_ratio ω_freq Δτ₀ ν ω -
          fullHomogImage N M absρ₀ ε g_ratio ω_freq Δτ₀; P] := (variance_sub_const hm _).symm
    _ ≤ ∫ ω, (fullPerturbedImage N M absρ₀ ε g_ratio ω_freq Δτ₀ ν ω -
          fullHomogImage N M absρ₀ ε g_ratio ω_freq Δτ₀) ^ 2 ∂P :=
        variance_le_expectation_sq (hm.sub aestronglyMeasurable_const)
    _ ≤ ∫ ω, fullImageVarConst absρ₀ c₁ c₂ BΔ K * fullAvgSq N ε (fun n ↦ ν n ω) ∂P :=
        integral_mono hdiff_int (hS_int.const_mul _) fun ω ↦
          (fullImage_pointwise_bounds hN hM hρ hε_pos hε_le hc₁ hg_low hg_high hB hK hΔ _).2
    _ = fullImageVarConst absρ₀ c₁ c₂ BΔ K * ∫ ω, fullAvgSq N ε (fun n ↦ ν n ω) ∂P :=
        integral_const_mul _ _
    _ ≤ fullImageVarConst absρ₀ c₁ c₂ BΔ K * (σ ^ 2 / ε) :=
        mul_le_mul_of_nonneg_left hS_int_le (fullImageVarConst_nonneg absρ₀ c₁ c₂ BΔ K)

/-- Asymptotic `O(σ² / ε)` expectation bias bound for the exact trigonometric imaging functional
uniformly inside a `√ε` neighborhood of the target. -/
theorem fullImage_expectation_isBigO {ι : Type*} {l : Filter ι} {N M : ℕ} (hN : 0 < N)
    (hM : 0 < M) {absρ₀ c₁ c₂ BΔ K : ℝ} (hρ : 0 < absρ₀) (hc₁ : 0 < c₁) (hK : 0 ≤ K)
    {ε σ : ι → ℝ} {g_ratio : ι → Fin N → ℝ} {ω_freq : ι → Fin M → ℝ}
    {Δτ₀ : ι → Fin N → ℝ}
    {Ω_ι : ι → Type*} {mΩ_ι : ∀ i, MeasurableSpace (Ω_ι i)}
    {P_ι : ∀ i, Measure (Ω_ι i)} {ν_ι : ∀ i, Fin N → Ω_ι i → ℝ}
    (hprob : ∀ᶠ i in l, IsProbabilityMeasure (P_ι i))
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε_le : ∀ᶠ i in l, ε i ≤ 1)
    (hg_low : ∀ᶠ i in l, ∀ n, c₁ ≤ g_ratio i n)
    (hg_high : ∀ᶠ i in l, ∀ n, g_ratio i n ≤ c₂)
    (hB : ∀ᶠ i in l, ∀ m k, |ω_freq i m - ω_freq i k| ≤ BΔ)
    (hΔ : ∀ᶠ i in l, ∀ n, |Δτ₀ i n| ≤ K * Real.sqrt (ε i))
    (hν_meas : ∀ᶠ i in l, ∀ n, AEStronglyMeasurable (ν_ι i n) (P_ι i))
    (hν_mean : ∀ᶠ i in l, ∀ n, ∫ ω, ν_ι i n ω ∂(P_ι i) = 0)
    (hν_sq_int : ∀ᶠ i in l, ∀ n, Integrable (fun ω ↦ ν_ι i n ω ^ 2) (P_ι i))
    (hν_var : ∀ᶠ i in l, ∀ n, ∫ ω, ν_ι i n ω ^ 2 ∂(P_ι i) ≤ σ i ^ 2) :
    (fun i ↦ ∫ ω, fullPerturbedImage N M absρ₀ (ε i) (g_ratio i) (ω_freq i) (Δτ₀ i)
        (ν_ι i) ω ∂(P_ι i) -
      fullHomogImage N M absρ₀ (ε i) (g_ratio i) (ω_freq i) (Δτ₀ i)) =O[l]
      (fun i ↦ σ i ^ 2 / ε i) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨fullImageExpConst absρ₀ c₁ c₂ BΔ K, ?_⟩
  filter_upwards [hprob, hε_pos, hε_le, hg_low, hg_high, hB, hΔ, hν_meas, hν_mean, hν_sq_int,
    hν_var] with i _ hεp hεl hgl hgh hBi hΔi hm hmean hsq hvar
  have hb := fullImage_expectation_sub_le hN hM hρ hεp hεl hc₁ hgl hgh hBi hK hΔi hm hmean hsq hvar
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hεp.le)]

/-- Asymptotic `O(σ² / ε)` variance bound for the exact trigonometric imaging functional
uniformly inside a `√ε` neighborhood of the target. -/
theorem fullImage_variance_isBigO {ι : Type*} {l : Filter ι} {N M : ℕ} (hN : 0 < N)
    (hM : 0 < M) {absρ₀ c₁ c₂ BΔ K : ℝ} (hρ : 0 < absρ₀) (hc₁ : 0 < c₁) (hK : 0 ≤ K)
    {ε σ : ι → ℝ} {g_ratio : ι → Fin N → ℝ} {ω_freq : ι → Fin M → ℝ}
    {Δτ₀ : ι → Fin N → ℝ}
    {Ω_ι : ι → Type*} {mΩ_ι : ∀ i, MeasurableSpace (Ω_ι i)}
    {P_ι : ∀ i, Measure (Ω_ι i)} {ν_ι : ∀ i, Fin N → Ω_ι i → ℝ}
    (hprob : ∀ᶠ i in l, IsProbabilityMeasure (P_ι i))
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε_le : ∀ᶠ i in l, ε i ≤ 1)
    (hg_low : ∀ᶠ i in l, ∀ n, c₁ ≤ g_ratio i n)
    (hg_high : ∀ᶠ i in l, ∀ n, g_ratio i n ≤ c₂)
    (hB : ∀ᶠ i in l, ∀ m k, |ω_freq i m - ω_freq i k| ≤ BΔ)
    (hΔ : ∀ᶠ i in l, ∀ n, |Δτ₀ i n| ≤ K * Real.sqrt (ε i))
    (hν_meas : ∀ᶠ i in l, ∀ n, AEStronglyMeasurable (ν_ι i n) (P_ι i))
    (hν_sq_int : ∀ᶠ i in l, ∀ n, Integrable (fun ω ↦ ν_ι i n ω ^ 2) (P_ι i))
    (hν_var : ∀ᶠ i in l, ∀ n, ∫ ω, ν_ι i n ω ^ 2 ∂(P_ι i) ≤ σ i ^ 2) :
    (fun i ↦ Var[fun ω ↦ fullPerturbedImage N M absρ₀ (ε i) (g_ratio i) (ω_freq i) (Δτ₀ i)
        (ν_ι i) ω; P_ι i]) =O[l] (fun i ↦ σ i ^ 2 / ε i) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨fullImageVarConst absρ₀ c₁ c₂ BΔ K, ?_⟩
  filter_upwards [hprob, hε_pos, hε_le, hg_low, hg_high, hB, hΔ, hν_meas, hν_sq_int, hν_var] with
    i _ hεp hεl hgl hgh hBi hΔi hm hsq hvar
  have hb := fullImage_variance_le hN hM hρ hεp hεl hc₁ hgl hgh hBi hK hΔi hm hsq hvar
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (variance_nonneg _ _),
    abs_of_nonneg (div_nonneg (sq_nonneg _) hεp.le)]

/-- Regularization selection `σ² ≪ ε` for the exact trigonometric imaging functional `1 / F_ε`. -/
theorem fullImage_tune_epsilon {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ} (hN : 0 < N)
    (hM : 0 < M) {absρ₀ ε c₁ c₂ BΔ K σ δ : ℝ} (hρ : 0 < absρ₀) (hε_pos : 0 < ε)
    (hε_le : ε ≤ 1) (hc₁ : 0 < c₁) (hδ : 0 < δ)
    (htune1 : fullImageExpConst absρ₀ c₁ c₂ BΔ K * σ ^ 2 / δ ≤ ε)
    (htune2 : fullImageVarConst absρ₀ c₁ c₂ BΔ K * σ ^ 2 / δ ≤ ε)
    {g_ratio : Fin N → ℝ} (hg_low : ∀ n, c₁ ≤ g_ratio n) (hg_high : ∀ n, g_ratio n ≤ c₂)
    {ω_freq : Fin M → ℝ} (hB : ∀ m k, |ω_freq m - ω_freq k| ≤ BΔ)
    {Δτ₀ : Fin N → ℝ} (hK : 0 ≤ K) (hΔ : ∀ n, |Δτ₀ n| ≤ K * Real.sqrt ε)
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Fin N → Ω → ℝ}
    (hν_meas : ∀ n, AEStronglyMeasurable (ν n) P)
    (hν_mean : ∀ n, ∫ ω, ν n ω ∂P = 0)
    (hν_sq_int : ∀ n, Integrable (fun ω ↦ ν n ω ^ 2) P)
    (hν_var : ∀ n, ∫ ω, ν n ω ^ 2 ∂P ≤ σ ^ 2) :
    |∫ ω, fullPerturbedImage N M absρ₀ ε g_ratio ω_freq Δτ₀ ν ω ∂P -
        fullHomogImage N M absρ₀ ε g_ratio ω_freq Δτ₀| ≤ δ ∧
      Var[fun ω ↦ fullPerturbedImage N M absρ₀ ε g_ratio ω_freq Δτ₀ ν ω; P] ≤ δ := by
  have hbias := fullImage_expectation_sub_le hN hM hρ hε_pos hε_le hc₁ hg_low hg_high hB hK hΔ
    hν_meas hν_mean hν_sq_int hν_var
  have hvar := fullImage_variance_le hN hM hρ hε_pos hε_le hc₁ hg_low hg_high hB hK hΔ hν_meas
    hν_sq_int hν_var
  have hC1 : fullImageExpConst absρ₀ c₁ c₂ BΔ K * σ ^ 2 ≤ δ * ε :=
    ((div_le_iff₀ hδ).mp htune1).trans_eq (mul_comm _ _)
  have hC2 : fullImageVarConst absρ₀ c₁ c₂ BΔ K * σ ^ 2 ≤ δ * ε :=
    ((div_le_iff₀ hδ).mp htune2).trans_eq (mul_comm _ _)
  constructor
  · calc |∫ ω, fullPerturbedImage N M absρ₀ ε g_ratio ω_freq Δτ₀ ν ω ∂P -
          fullHomogImage N M absρ₀ ε g_ratio ω_freq Δτ₀|
        ≤ fullImageExpConst absρ₀ c₁ c₂ BΔ K * (σ ^ 2 / ε) := hbias
      _ = (fullImageExpConst absρ₀ c₁ c₂ BΔ K * σ ^ 2) / ε := by ring
      _ ≤ (δ * ε) / ε := div_le_div_of_nonneg_right hC1 hε_pos.le
      _ = δ := mul_div_cancel_right₀ δ hε_pos.ne'
  · calc Var[fun ω ↦ fullPerturbedImage N M absρ₀ ε g_ratio ω_freq Δτ₀ ν ω; P]
        ≤ fullImageVarConst absρ₀ c₁ c₂ BΔ K * (σ ^ 2 / ε) := hvar
      _ = (fullImageVarConst absρ₀ c₁ c₂ BΔ K * σ ^ 2) / ε := by ring
      _ ≤ (δ * ε) / ε := div_le_div_of_nonneg_right hC2 hε_pos.le
      _ = δ := mul_div_cancel_right₀ δ hε_pos.ne'

/-- Explicit selection of `ε ∈ (0, 1)` given `σ² < r` (`0 < r`) for the exact trigonometric
functional in stretched travel-time coordinates `Δτ₀ = √ε ΔT` with `|ΔTₙ| ≤ K`. -/
theorem fullImage_sigma_epsilon_exists {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ} (hN : 0 < N)
    (hM : 0 < M) {absρ₀ c₁ c₂ BΔ K σ : ℝ} (r : ℝ) (hρ : 0 < absρ₀) (hc₁ : 0 < c₁) (hσ : 0 ≤ σ)
    (hr : 0 < r) (hσr : σ ^ 2 < r) {g_ratio : Fin N → ℝ} (hg_low : ∀ n, c₁ ≤ g_ratio n)
    (hg_high : ∀ n, g_ratio n ≤ c₂) {ω_freq : Fin M → ℝ}
    (hB : ∀ m k, |ω_freq m - ω_freq k| ≤ BΔ) {ΔT : Fin N → ℝ} (hK : 0 ≤ K)
    (hΔT : ∀ n, |ΔT n| ≤ K) {P : Measure Ω} [IsProbabilityMeasure P] {ν : Fin N → Ω → ℝ}
    (hν_meas : ∀ n, AEStronglyMeasurable (ν n) P)
    (hν_mean : ∀ n, ∫ ω, ν n ω ∂P = 0)
    (hν_sq_int : ∀ n, Integrable (fun ω ↦ ν n ω ^ 2) P)
    (hν_var : ∀ n, ∫ ω, ν n ω ^ 2 ∂P ≤ σ ^ 2) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ σ ^ 2 / ε ≤ r ∧ σ / Real.sqrt r ≤ Real.sqrt ε ∧
      |∫ ω, fullPerturbedImage N M absρ₀ ε g_ratio ω_freq (fun n ↦ Real.sqrt ε * ΔT n) ν ω ∂P -
          fullHomogImage N M absρ₀ ε g_ratio ω_freq (fun n ↦ Real.sqrt ε * ΔT n)| ≤
        fullImageExpConst absρ₀ c₁ c₂ BΔ K * r ∧
      Var[fun ω ↦ fullPerturbedImage N M absρ₀ ε g_ratio ω_freq
          (fun n ↦ Real.sqrt ε * ΔT n) ν ω; P] ≤
        fullImageVarConst absρ₀ c₁ c₂ BΔ K * r := by
  have hc₂ : 0 ≤ c₂ := le_trans hc₁.le ((hg_low ⟨0, hN⟩).trans (hg_high ⟨0, hN⟩))
  have hΔ_scaled : ∀ {ε : ℝ}, 0 < ε → ∀ n, |Real.sqrt ε * ΔT n| ≤ K * Real.sqrt ε := by
    intro ε _ n
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg ε), mul_comm]
    exact mul_le_mul_of_nonneg_right (hΔT n) (Real.sqrt_nonneg ε)
  by_cases hσ0 : σ = 0
  · have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
    have hhalf_lt : (1 / 2 : ℝ) < 1 := by norm_num
    refine ⟨1 / 2, hhalf_pos, hhalf_lt, by simp [hσ0, hr.le], by simp [hσ0], ?_, ?_⟩
    · refine (fullImage_expectation_sub_le hN hM hρ hhalf_pos hhalf_lt.le hc₁ hg_low hg_high hB hK
        (hΔ_scaled hhalf_pos) hν_meas hν_mean hν_sq_int hν_var).trans ?_
      simp only [hσ0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero]
      exact mul_nonneg (fullImageExpConst_nonneg hρ hc₁ hc₂ hK) hr.le
    · refine (fullImage_variance_le hN hM hρ hhalf_pos hhalf_lt.le hc₁ hg_low hg_high hB hK
        (hΔ_scaled hhalf_pos) hν_meas hν_sq_int hν_var).trans ?_
      simp only [hσ0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero]
      exact mul_nonneg (fullImageVarConst_nonneg absρ₀ c₁ c₂ BΔ K) hr.le
  · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
    have hε_pos : 0 < σ ^ 2 / r := div_pos (sq_pos_of_pos hσ_pos) hr
    have hε_lt : σ ^ 2 / r < 1 := (div_lt_one hr).mpr hσr
    have hr_eq : σ ^ 2 / (σ ^ 2 / r) = r := by field_simp [hσ_pos.ne', hr.ne']
    have hb := fullImage_expectation_sub_le hN hM hρ hε_pos hε_lt.le hc₁ hg_low hg_high hB hK
      (hΔ_scaled hε_pos) hν_meas hν_mean hν_sq_int hν_var
    have hv := fullImage_variance_le hN hM hρ hε_pos hε_lt.le hc₁ hg_low hg_high hB hK
      (hΔ_scaled hε_pos) hν_meas hν_sq_int hν_var
    rw [hr_eq] at hb hv
    exact ⟨σ ^ 2 / r, hε_pos, hε_lt, hr_eq.le,
      by rw [Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ], hb, hv⟩

end ExactStability

/-! ### Section 3: Random media ray-integral model and GOTCHA benchmarks (§7) -/

section RandomMediaAndBenchmarks

/-- Dimensionless fluctuation scale `σ₀ = λ / √(ℓ L)` in the random travel-time regime. -/
def randomMediaSigma0 (lam ell L : ℝ) : ℝ := lam / Real.sqrt (ell * L)

/-- Definitional unfolding of `randomMediaSigma0`. -/
lemma randomMediaSigma0_def (lam ell L : ℝ) :
    randomMediaSigma0 lam ell L = lam / Real.sqrt (ell * L) := rfl

/-- Rescaled fluctuation strength `σ̃ = σ / σ₀`. -/
def randomMediaSigmaTilde (σ_med lam ell L : ℝ) : ℝ := σ_med / randomMediaSigma0 lam ell L

/-- Definitional unfolding of `randomMediaSigmaTilde`. -/
lemma randomMediaSigmaTilde_def (σ_med lam ell L : ℝ) :
    randomMediaSigmaTilde σ_med lam ell L = σ_med / randomMediaSigma0 lam ell L := rfl

/-- Exact scaling relation `(σ_med / c₀)² * (ℓ * L) = (σ̃ / f₀)²` connecting the ray-integral
variance factor to the rescaled fluctuation strength `σ̃`. -/
lemma sigma_tilde_variance_scaling {σ_med σ_tilde c₀ f₀ lam ell L : ℝ}
    (hlam : lam = c₀ / f₀) (hell : 0 < ell) (hL : 0 < L) (hc₀ : c₀ ≠ 0) (hf₀ : f₀ ≠ 0)
    (hrel : σ_tilde = randomMediaSigmaTilde σ_med lam ell L) :
    (σ_med / c₀) ^ 2 * (ell * L) = (σ_tilde / f₀) ^ 2 := by
  have hsqrt_pos : 0 < Real.sqrt (ell * L) := Real.sqrt_pos.mpr (mul_pos hell hL)
  have hlam_ne : lam ≠ 0 := hlam ▸ div_ne_zero hc₀ hf₀
  have hσ_eq : σ_med = σ_tilde * (lam / Real.sqrt (ell * L)) := by
    rw [hrel, randomMediaSigmaTilde_def, randomMediaSigma0_def]
    field_simp [hsqrt_pos.ne', hlam_ne]
  rw [hσ_eq, hlam]
  field_simp [hc₀, hf₀, hell.ne', hL.ne', hsqrt_pos.ne']
  rw [Real.sq_sqrt (mul_pos hell hL).le]; ring

/-- Random travel-time perturbation `ν(x, y)` integrated along the ray from `y` to `x`
through a stationary random medium `μ` with correlation length `ℓ` and fluctuation amplitude
`σ_med`. -/
def rayTravelTimePerturbation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Type*} (σ_med c₀ ell : ℝ) (x y : E) (μ : E → Ω → ℝ) (ω : Ω) : ℝ :=
  (σ_med * ‖x - y‖ / (2 * c₀)) *
    ∫ s in (0 : ℝ)..1, μ (ell⁻¹ • y + (s / ell) • (x - y)) ω

/-- Definitional unfolding of `rayTravelTimePerturbation`. -/
lemma rayTravelTimePerturbation_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Type*} (σ_med c₀ ell : ℝ) (x y : E) (μ : E → Ω → ℝ) (ω : Ω) :
    rayTravelTimePerturbation σ_med c₀ ell x y μ ω =
      (σ_med * ‖x - y‖ / (2 * c₀)) *
        ∫ s in (0 : ℝ)..1, μ (ell⁻¹ • y + (s / ell) • (x - y)) ω := rfl

/-- Zero mean property of `rayTravelTimePerturbation` for a mean-zero jointly integrable field. -/
theorem rayTravelTimePerturbation_mean_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    (σ_med c₀ ell : ℝ) (x y : E) (μ : E → Ω → ℝ)
    (hmeas : Integrable (fun p : ℝ × Ω ↦ μ (ell⁻¹ • y + (p.1 / ell) • (x - y)) p.2)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod P))
    (hmean : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∫ ω, μ (ell⁻¹ • y + (s / ell) • (x - y)) ω ∂P = 0) :
    ∫ ω, rayTravelTimePerturbation σ_med c₀ ell x y μ ω ∂P = 0 := by
  let g : ℝ → Ω → ℝ := fun s ω ↦ μ (ell⁻¹ • y + (s / ell) • (x - y)) ω
  have hint : ∀ ω, rayTravelTimePerturbation σ_med c₀ ell x y μ ω =
      (σ_med * ‖x - y‖ / (2 * c₀)) * ∫ s in (0 : ℝ)..1, g s ω := fun _ ↦ rfl
  simp_rw [hint, integral_const_mul]
  have hswap : ∫ ω, (∫ s in (0 : ℝ)..1, g s ω) ∂P = ∫ s in (0 : ℝ)..1, ∫ ω, g s ω ∂P := by
    have hmeas' : Integrable (Function.uncurry g) ((volume.restrict (Set.uIoc 0 1)).prod P) := by
      have hun : Function.uncurry g = fun p : ℝ × Ω ↦ μ (ell⁻¹ • y + (p.1 / ell) • (x - y)) p.2 :=
        funext fun _ ↦ rfl
      rw [Set.uIoc_of_le zero_le_one, hun]; exact hmeas
    exact (intervalIntegral_integral_swap hmeas').symm
  rw [hswap, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ hmean s hs, mul_zero]

/-- Second-moment upper bound `(σ_med ‖x - y‖ / (2 c₀))²` for `rayTravelTimePerturbation` via
Jensen's inequality and Fubini–Tonelli interchange for unit-variance fluctuations `𝔼[μ²] ≤ 1`. -/
theorem rayTravelTimePerturbation_second_moment_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    (σ_med c₀ ell : ℝ) (x y : E) (μ : E → Ω → ℝ)
    (hmeas : Integrable (fun p : ℝ × Ω ↦ μ (ell⁻¹ • y + (p.1 / ell) • (x - y)) p.2)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod P))
    (hsq : Integrable (fun p : ℝ × Ω ↦ μ (ell⁻¹ • y + (p.1 / ell) • (x - y)) p.2 ^ 2)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod P))
    (hvar : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ∫ ω, μ (ell⁻¹ • y + (s / ell) • (x - y)) ω ^ 2 ∂P ≤ 1) :
    ∫ ω, rayTravelTimePerturbation σ_med c₀ ell x y μ ω ^ 2 ∂P ≤
      (σ_med * ‖x - y‖ / (2 * c₀)) ^ 2 := by
  let ρ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hρ_prob : IsProbabilityMeasure ρ := ⟨by simp [ρ, Real.volume_Ioc]⟩
  let g : ℝ → Ω → ℝ := fun s ω ↦ μ (ell⁻¹ • y + (s / ell) • (x - y)) ω
  have hpt_eq : ∀ ω, rayTravelTimePerturbation σ_med c₀ ell x y μ ω ^ 2 =
      (σ_med * ‖x - y‖ / (2 * c₀)) ^ 2 * (∫ s, g s ω ∂ρ) ^ 2 := fun ω ↦ by
    rw [rayTravelTimePerturbation_def, intervalIntegral.integral_of_le zero_le_one, mul_pow]
  simp_rw [hpt_eq, integral_const_mul]
  have hmeas_swap : Integrable (fun p : Ω × ℝ ↦ g p.2 p.1) (P.prod ρ) := hmeas.swap
  have hsq_swap : Integrable (fun p : Ω × ℝ ↦ g p.2 p.1 ^ 2) (P.prod ρ) := hsq.swap
  have hJensen_ae : ∀ᵐ ω ∂P, (∫ s, g s ω ∂ρ) ^ 2 ≤ ∫ s, g s ω ^ 2 ∂ρ := by
    filter_upwards [hmeas_swap.prod_right_ae, hsq_swap.prod_right_ae] with ω h1 h2
    have hvar_eq :=
      variance_eq_sub (μ := ρ) ((memLp_two_iff_integrable_sq h1.aestronglyMeasurable).mpr h2)
    dsimp only [Pi.pow_apply] at hvar_eq
    linarith [variance_nonneg (fun s ↦ g s ω) ρ]
  have hI_sq_int : Integrable (fun ω ↦ (∫ s, g s ω ∂ρ) ^ 2) P := by
    refine hsq_swap.integral_prod_left.mono'
      ((continuous_pow 2).comp_aestronglyMeasurable
        hmeas_swap.integral_prod_left.aestronglyMeasurable)
      ?_
    filter_upwards [hJensen_ae] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hω
  have hswap_sq : ∫ ω, (∫ s, g s ω ∂ρ) ^ 2 ∂P ≤ ∫ s, (∫ ω, g s ω ^ 2 ∂P) ∂ρ :=
    (integral_mono_ae hI_sq_int hsq_swap.integral_prod_left hJensen_ae).trans_eq
      (integral_integral_swap (f := fun s ω ↦ g s ω ^ 2) hsq).symm
  have hinner_le : ∫ s, (∫ ω, g s ω ^ 2 ∂P) ∂ρ ≤ 1 := by
    calc ∫ s, (∫ ω, g s ω ^ 2 ∂P) ∂ρ
        ≤ ∫ _s, (1 : ℝ) ∂ρ := by
          refine integral_mono_ae hsq.integral_prod_left (integrable_const 1) ?_
          dsimp only [ρ]; rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
          exact Eventually.of_forall fun s hs ↦ hvar s hs
      _ = 1 := by simp [ρ]
  exact mul_le_of_le_one_right (sq_nonneg _) (hswap_sq.trans hinner_le)

/-- End-to-end bridge combining `\label{eq:random_green_func}`, and
`\label{thm:random}`: when Born scattered data is formed with the random-medium Green's function
phase `exp (i ω rayTravelTimePerturbation)`, the Prony-SVD image expectation bias and variance
satisfy the `O(σ_rt² / ε)` stability bounds with round-trip bound `σ_rt = |σ_med| Rmax / c₀`. -/
theorem bornPerturbed_rayMedia_stability {Ω : Type*} [MeasurableSpace Ω] {M N : ℕ}
    (hM : 0 < M) (hN : 0 < N) {ω₁ Δω c₀ ε σ_med ell Rmax c₁ c₂ BΔ K : ℝ}
    {ρ₀ : ℂ} (hρ₀ : ρ₀ ≠ 0) (hc₀ : 0 < c₀) (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hc₁ : 0 < c₁) (hK : 0 ≤ K)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (y₀ y : EuclideanSpace ℝ (Fin 3))
    (hx : ∀ n, x n ≠ y₀)
    (hx_rad : ∀ n, ‖x n - y₀‖ ≤ Rmax)
    (hg_low : ∀ n, c₁ ≤ ‖x n - y₀‖ ^ 2 / ‖x n - y‖ ^ 2)
    (hg_high : ∀ n, ‖x n - y₀‖ ^ 2 / ‖x n - y‖ ^ 2 ≤ c₂)
    (hB : ∀ m k : Fin M, |uniformFreq ω₁ Δω m.val - uniformFreq ω₁ Δω k.val| ≤ BΔ)
    (hΔ : ∀ n, |2 * (‖x n - y‖ - ‖x n - y₀‖) / c₀| ≤ K * Real.sqrt ε)
    {P : Measure Ω} [IsProbabilityMeasure P] (μ : EuclideanSpace ℝ (Fin 3) → Ω → ℝ)
    (hmeas : ∀ n, Integrable
      (fun p : ℝ × Ω ↦ μ (ell⁻¹ • y₀ + (p.1 / ell) • (x n - y₀)) p.2)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod P))
    (hsq : ∀ n, Integrable
      (fun p : ℝ × Ω ↦ μ (ell⁻¹ • y₀ + (p.1 / ell) • (x n - y₀)) p.2 ^ 2)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod P))
    (hmean : ∀ n, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ∫ ω, μ (ell⁻¹ • y₀ + (s / ell) • (x n - y₀)) ω ∂P = 0)
    (hvar : ∀ n, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ∫ ω, μ (ell⁻¹ • y₀ + (s / ell) • (x n - y₀)) ω ^ 2 ∂P ≤ 1) :
    let ν_ray : Fin N → Ω → ℝ := fun n ω ↦ rayTravelTimePerturbation σ_med c₀ ell (x n) y₀ μ ω
    let I : Ω → ℝ := fun ω ↦
      ((imagingFunctionalFOfData
        (fun n ↦ pronyBlock M (bornPerturbedSingleTargetData (uniformFreq ω₁ Δω) c₀ ρ₀ (x n) y₀
          (ν_ray n ω)))
        ε 1 (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c₀ x y).re)⁻¹
    let I₀ : ℝ :=
      ((imagingFunctionalFOfData
        (fun n ↦ pronyBlock M (bornSingleTargetData (uniformFreq ω₁ Δω) c₀ ρ₀ (x n) y₀))
        ε 1 (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c₀ x y).re)⁻¹
    let σ_rt : ℝ := |σ_med| * Rmax / c₀
    |∫ ω, I ω ∂P - I₀| ≤ fullImageExpConst ‖ρ₀‖ c₁ c₂ BΔ K * (σ_rt ^ 2 / ε) ∧
      Var[I; P] ≤ fullImageVarConst ‖ρ₀‖ c₁ c₂ BΔ K * (σ_rt ^ 2 / ε) := by
  intro ν_ray I I₀ σ_rt
  let ν₂ : Fin N → Ω → ℝ := fun n ω ↦ -2 * ν_ray n ω
  have hI_eq : I = fullPerturbedImage N M ‖ρ₀‖ ε (fun n ↦ ‖x n - y₀‖ ^ 2 / ‖x n - y‖ ^ 2)
      (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val)
      (fun n ↦ 2 * (‖x n - y‖ - ‖x n - y₀‖) / c₀) ν₂ := funext fun ω ↦
    inv_re_imagingFunctionalFOfData_bornPerturbed_eq_fullPerturbedImage hM ω₁ Δω c₀ ε hρ₀ x y₀ y
      hx ν_ray ω
  have hI₀_eq : I₀ = fullHomogImage N M ‖ρ₀‖ ε (fun n ↦ ‖x n - y₀‖ ^ 2 / ‖x n - y‖ ^ 2)
      (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val)
      (fun n ↦ 2 * (‖x n - y‖ - ‖x n - y₀‖) / c₀) := by
    have h0 := fullFunctionalF_eq_imagingFunctionalFOfData hM ω₁ Δω c₀ ε hρ₀ x y₀ y hx
    dsimp only [I₀]
    rw [← h0, Complex.ofReal_re, fullHomogImage_def]
  have hray_int : ∀ n, Integrable (ν_ray n) P := fun n ↦
    ((hmeas n).swap.integral_prod_left).const_mul (σ_med * ‖x n - y₀‖ / (2 * c₀)) |>.congr
      (Eventually.of_forall fun ω ↦ by
        simp [ν_ray, rayTravelTimePerturbation_def, intervalIntegral.integral_of_le zero_le_one])
  have hν_meas : ∀ n, AEStronglyMeasurable (ν₂ n) P := fun n ↦
    ((hray_int n).aestronglyMeasurable).const_mul (-2)
  have hν_mean : ∀ n, ∫ ω, ν₂ n ω ∂P = 0 := fun n ↦ by
    dsimp only [ν₂]
    rw [integral_const_mul,
      rayTravelTimePerturbation_mean_zero σ_med c₀ ell (x n) y₀ μ (hmeas n) (hmean n), mul_zero]
  have hray_sq_int : ∀ n, Integrable (fun ω ↦ ν_ray n ω ^ 2) P := fun n ↦ by
    let ρm : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    have hρm_prob : IsProbabilityMeasure ρm := ⟨by simp [ρm, Real.volume_Ioc]⟩
    let g : ℝ → Ω → ℝ := fun s ω ↦ μ (ell⁻¹ • y₀ + (s / ell) • (x n - y₀)) ω
    have hJensen : ∀ᵐ ω ∂P, (∫ s, g s ω ∂ρm) ^ 2 ≤ ∫ s, g s ω ^ 2 ∂ρm := by
      filter_upwards [(hmeas n).swap.prod_right_ae, (hsq n).swap.prod_right_ae] with ω h1 h2
      have hv :=
        variance_eq_sub (μ := ρm) ((memLp_two_iff_integrable_sq h1.aestronglyMeasurable).mpr h2)
      change Var[fun s ↦ g s ω; ρm] =
        ∫ s, g s ω ^ 2 ∂ρm - (∫ s, g s ω ∂ρm) ^ 2 at hv
      linarith [variance_nonneg (fun s ↦ g s ω) ρm]
    have hsq_g : Integrable (fun ω ↦ (∫ s, g s ω ∂ρm) ^ 2) P := by
      refine (hsq n).swap.integral_prod_left.mono' ((continuous_pow 2).comp_aestronglyMeasurable
        (hmeas n).swap.integral_prod_left.aestronglyMeasurable) ?_
      filter_upwards [hJensen] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hω
    simpa [ν_ray, rayTravelTimePerturbation_def, intervalIntegral.integral_of_le zero_le_one,
      mul_pow] using hsq_g.const_mul ((σ_med * ‖x n - y₀‖ / (2 * c₀)) ^ 2)
  have hν_sq_int : ∀ n, Integrable (fun ω ↦ ν₂ n ω ^ 2) P := fun n ↦ by
    have hsq_eq : (fun ω ↦ ν₂ n ω ^ 2) = fun ω ↦ 4 * (ν_ray n ω ^ 2) := funext fun ω ↦ by
      dsimp [ν₂]; ring
    rw [hsq_eq]
    exact (hray_sq_int n).const_mul 4
  have hν_var : ∀ n, ∫ ω, ν₂ n ω ^ 2 ∂P ≤ σ_rt ^ 2 := fun n ↦ by
    have hsm := rayTravelTimePerturbation_second_moment_le σ_med c₀ ell (x n) y₀ μ (hmeas n)
      (hsq n) (hvar n)
    have hsq_eq : (fun ω ↦ ν₂ n ω ^ 2) = fun ω ↦ 4 * (ν_ray n ω ^ 2) := funext fun ω ↦ by
      dsimp [ν₂]; ring
    rw [hsq_eq, integral_const_mul]
    calc 4 * ∫ ω, ν_ray n ω ^ 2 ∂P
        ≤ 4 * (σ_med * ‖x n - y₀‖ / (2 * c₀)) ^ 2 := by gcongr
      _ = (|σ_med| * ‖x n - y₀‖ / c₀) ^ 2 := by
          rw [div_pow, mul_pow, div_pow, mul_pow, mul_pow, sq_abs]; ring
      _ ≤ σ_rt ^ 2 := by
          dsimp only [σ_rt]; gcongr; exact hx_rad n
  rw [hI_eq, hI₀_eq]
  exact ⟨fullImage_expectation_sub_le hN hM (norm_pos_iff.mpr hρ₀) hε_pos hε_le hc₁ hg_low hg_high
      hB hK hΔ hν_meas hν_mean hν_sq_int hν_var,
    fullImage_variance_le hN hM (norm_pos_iff.mpr hρ₀) hε_pos hε_le hc₁ hg_low hg_high hB hK hΔ
      hν_meas hν_sq_int hν_var⟩

end RandomMediaAndBenchmarks

end Papers.arxiv_2112_12270
