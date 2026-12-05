module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Khalfallah, Bojana Purtić, and Miodrag
   Mateljević, "Schwarz-Pick Lemma for Harmonic and Hyperbolic Harmonic Functions",
   arXiv:2111.02618 (v1), https://arxiv.org/abs/2111.02618. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HyperbolicHarmonic.GeneralizedPoisson
public import PaperLib.Analysis.HyperbolicHarmonic.Laplacian
public import PaperLib.Analysis.HyperbolicHarmonic.PoissonRepresentation
public import Papers.arxiv_2111_02618.CapAngleInequalities

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.InnerProductSpace.Harmonic.Ball

/-!
# Generalized Poisson Origin Gradient Bound and Disproof of Liu's Conjecture

Formalization of the generalized `(α, β)`-Poisson origin gradient theorem, its Euclidean harmonic
and hyperbolic harmonic corollaries, the small-cap origin ratio `C_n(γ)`, the counterexample
disproving Liu's conjectured harmonic Schwarz–Pick inequality in all dimensions `n ≥ 4`, and the
counterexample resolving Question 1 negatively in all dimensions `n ≥ 3`:

1. **Generalized `(α, β)`-Poisson origin gradient bound**: for `2 ≤ n`, `0 ≤ β`, and measurable
   `hStar : sphere 0 1 → [-1, 1]`, `‖gradient (genPoissonIntegral α β hStar) 0‖ ≤
   genPoissonOriginGradBound n (sphericalCapAngle n (h 0)) β`, with supremum attainment by
   `genPoissonCapExtremal α β e (sphericalCapAngle n a)`.
2. **Harmonic and hyperbolic harmonic origin corollaries**: sharp origin gradient bounds
   `2 * unitBallVolumeRatio n * sin (sphericalCapAngle n (h 0)) ^ (n - 1)` for bounded harmonic
   functions and `4 * unitSphereAreaRatio n * sin (sphericalCapAngle n (h 0)) ^ (n - 1)` for
   bounded hyperbolic harmonic functions on `ball (0 : EuclideanSpace ℝ (Fin n)) 1`.
3. **Small-cap origin ratio `C_n(γ)`**: the factorization
   `genPoissonOriginGradBound n γ β = β * sphericalCapOriginRatio n γ * (1 - a ^ 2)` for
   `a = 2 * normalizedSphericalCapArea n γ - 1` and the right-hand limit
   `sphericalCapOriginRatio n γ → 1` as `γ → 0⁺`.
4. **Disproof of Liu's conjecture (`n ≥ 4`)**: `LiuConjecture`, explicit violation at `x = 0` by
   the spherical-cap extremal `genPoissonCapExtremal 1 (n / 2) e γ` for any `γ ∈ (0, π) \ {π / 2}`,
   the asymptotic contradiction `4 * unitBallVolumeRatio n < n` via `γ → 0⁺`, and
   `not_liuConjecture_of_four_le`.
5. **Negative answer to Question 1 (`n ≥ 3`)**: `QuestionOne` and `not_questionOne_of_three_le`
   via a normalized dilated Poisson kernel `TauCeti.ballPoissonKernel n (ρ • x) e` at `ρ = 99 / 100`
   and `x = (4 / 5) • e`.

## Main declarations

* `norm_gradient_genPoissonIntegral_zero_le_bound`, `genPoissonCapExtremal_attainment`,
  `isGreatest_norm_gradient_genPoissonIntegral_zero_bound`.
* `norm_gradient_zero_le_of_harmonicOnNhd`, `norm_gradient_zero_le_of_isHyperbolicHarmonic`,
  `genPoissonCapExtremal_harmonic_sharp`, `genPoissonCapExtremal_hyperbolic_sharp`.
* `genPoissonOriginGradBound_eq_mul_sphericalCapOriginRatio`,
  `tendsto_sphericalCapOriginRatio_nhdsGT_zero`.
* `LiuConjecture`, `liuConjecture_def`, `genPoissonCapExtremal_violates_liuConjecture`,
  `four_mul_unitBallVolumeRatio_lt_nat`, `unitBallVolumeRatio_five_lt_one`,
  `exists_small_cap_angle_four_mul_unitBallVolumeRatio_lt_mul_capOriginRatio`,
  `not_liuConjecture_of_four_le`.
* `QuestionOne`, `questionOne_def`, `not_questionOne_of_three_le`.

## Source correspondence

* `main.tex` (`arXiv:2111.02618v1`):
  - Section 1, Theorem `\label{KMM1}` (lines 373–394):
    `norm_gradient_genPoissonIntegral_zero_le_bound`, `genPoissonCapExtremal_attainment`,
    `isGreatest_norm_gradient_genPoissonIntegral_zero_bound`.
  - Section 1, Corollary `\label{cor1}` (lines 398–414):
    `norm_gradient_zero_le_of_harmonicOnNhd`, `norm_gradient_zero_le_of_isHyperbolicHarmonic`,
    `genPoissonCapExtremal_harmonic_sharp`, `genPoissonCapExtremal_hyperbolic_sharp`.
  - Section 1, Conjecture `\label{ConL}` (lines 338–343), Section 2, Theorem `\label{thm12}`
    (lines 419–421), and Section 3, Lemma `\label{Cn}` & Proof of Theorem `\label{thm12}`
    (lines 609–666): `genPoissonOriginGradBound_eq_mul_sphericalCapOriginRatio`,
    `tendsto_sphericalCapOriginRatio_nhdsGT_zero`, `LiuConjecture`, `liuConjecture_def`,
    `genPoissonCapExtremal_violates_liuConjecture`, `four_mul_unitBallVolumeRatio_lt_nat`,
    `unitBallVolumeRatio_five_lt_one`,
    `exists_small_cap_angle_four_mul_unitBallVolumeRatio_lt_mul_capOriginRatio`,
    `not_liuConjecture_of_four_le`.
  - Section 2, Question 1 (lines 595–600): `QuestionOne`, `questionOne_def`,
    `not_questionOne_of_three_le`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2111_02618

open Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped Gradient RealInnerProductSpace Topology

/-! ### Section 1: Generalized `(α, β)`-Poisson Origin Gradient Bound -/

/-- Sharp origin gradient bound for generalized `(α, β)`-Poisson integrals on
`EuclideanSpace ℝ (Fin n)` in dimension `n ≥ 2`: for `0 ≤ β` and measurable boundary data
`hStar : sphere 0 1 → [-1, 1]`,
`‖gradient (genPoissonIntegral α β hStar) 0‖ ≤ genPoissonOriginGradBound n γ β`
where `γ = sphericalCapAngle n (genPoissonIntegral α β hStar 0)`. -/
theorem norm_gradient_genPoissonIntegral_zero_le_bound {n : ℕ} (hn : 2 ≤ n) (α : ℝ)
    {β : ℝ} (hβ : 0 ≤ β) {hStar : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hhStar_meas : Measurable hStar) (hhStar_bdd : ∀ y, hStar y ∈ Icc (-1 : ℝ) 1) :
    ‖gradient (genPoissonIntegral α β hStar) 0‖ ≤
      genPoissonOriginGradBound n
        (sphericalCapAngle n (genPoissonIntegral α β hStar 0)) β :=
  norm_gradient_genPoissonIntegral_zero_euclideanSpace_le hn α hβ
    hhStar_meas.aestronglyMeasurable hhStar_bdd

/-- Attainment of the sharp origin gradient bound by the spherical-cap extremal
`genPoissonCapExtremal α β e (sphericalCapAngle n a)` in dimension `n ≥ 2` for `0 ≤ β`,
`a ∈ [-1, 1]`, and unit vector `e : EuclideanSpace ℝ (Fin n)` (`‖e‖ = 1`). -/
theorem genPoissonCapExtremal_attainment {n : ℕ} (hn : 2 ≤ n) (α : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    genPoissonCapExtremal α β e (sphericalCapAngle n a) 0 = a ∧
      gradient (genPoissonCapExtremal α β e (sphericalCapAngle n a)) 0 =
        genPoissonOriginGradBound n (sphericalCapAngle n a) β • e ∧
      ‖gradient (genPoissonCapExtremal α β e (sphericalCapAngle n a)) 0‖ =
        genPoissonOriginGradBound n (sphericalCapAngle n a) β := by
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simpa using hn
  have hγ : sphericalCapAngle n a ∈ Icc 0 Real.pi := sphericalCapAngle_mem_Icc hn ha
  refine ⟨?_, ?_, ?_⟩
  · rw [genPoissonCapExtremal_zero hd α β he hγ, finrank_euclideanSpace_fin,
      normalizedSphericalCapArea_sphericalCapAngle hn ha]
    ring
  · simpa only [finrank_euclideanSpace_fin] using
      gradient_genPoissonCapExtremal_zero hd α β he hγ
  · simpa only [finrank_euclideanSpace_fin] using
      norm_gradient_genPoissonCapExtremal_zero hd α β he hγ hβ

/-- Supremum attainment (`IsGreatest`) for the origin gradient norm of generalized `(α, β)`-Poisson
integrals over measurable `[-1, 1]`-valued boundary data with prescribed origin value `a ∈ [-1, 1]`
in dimension `n ≥ 2`. -/
theorem isGreatest_norm_gradient_genPoissonIntegral_zero_bound {n : ℕ} (hn : 2 ≤ n) (α : ℝ)
    {β : ℝ} (hβ : 0 ≤ β) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    IsGreatest
      ((fun f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ ↦
          ‖gradient (genPoissonIntegral α β f) 0‖) ''
        {f | Measurable f ∧ (∀ y, f y ∈ Icc (-1 : ℝ) 1) ∧ genPoissonIntegral α β f 0 = a})
      (genPoissonOriginGradBound n (sphericalCapAngle n a) β) := by
  simpa only [finrank_euclideanSpace_fin] using
    isGreatest_norm_gradient_genPoissonIntegral_zero
      (E := EuclideanSpace ℝ (Fin n)) (by simpa using hn) α hβ ha

/-! ### Section 2: Harmonic and Hyperbolic Harmonic Origin Gradient Corollaries -/

/-- Sharp origin gradient bound for Euclidean harmonic functions `h : 𝔹ⁿ → (-1, 1)` in dimension
`n ≥ 2`: `‖gradient h 0‖ ≤ 2 * unitBallVolumeRatio n * sin (sphericalCapAngle n (h 0)) ^ (n - 1)`.
-/
theorem norm_gradient_zero_le_of_harmonicOnNhd {n : ℕ} (hn : 2 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hu : HarmonicOnNhd h (ball 0 1))
    (hbdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h x ∈ Ioo (-1 : ℝ) 1) :
    ‖gradient h 0‖ ≤
      2 * unitBallVolumeRatio n * Real.sin (sphericalCapAngle n (h 0)) ^ (n - 1) := by
  have hd : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨f, hf_meas, hf_bdd, hrep⟩ :=
    exists_mem_Icc_genPoissonIntegral_one_half_dim_eq_of_harmonicOnNhd hd
      (by norm_num : (-1 : ℝ) ≤ 1) hu (fun x hx ↦ Ioo_subset_Icc_self (hbdd x hx))
  rw [finrank_euclideanSpace_fin] at hrep
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ ball 0 1 := mem_ball_self one_pos
  have hev : h =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))] genPoissonIntegral 1 ((n : ℝ) / 2) f :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds h0_mem) hrep
  have hgrad_eq : gradient h 0 = gradient (genPoissonIntegral 1 ((n : ℝ) / 2) f) 0 := by
    simp only [gradient, hev.fderiv_eq]
  have hval_eq : h 0 = genPoissonIntegral 1 ((n : ℝ) / 2) f 0 := hrep 0 h0_mem
  have hle := norm_gradient_genPoissonIntegral_zero_euclideanSpace_le hn 1
    (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2) hf_meas.aestronglyMeasurable hf_bdd
  rw [← hgrad_eq, ← hval_eq, genPoissonOriginGradBound_def] at hle
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcoeff : 4 * ((n : ℝ) / 2) / (n : ℝ) = 2 := by field_simp [hn0]; ring
  rwa [hcoeff] at hle

/-- Sharp origin gradient bound for hyperbolic harmonic functions `h : 𝔹ⁿ → (-1, 1)` in dimension
`n ≥ 2`: `‖gradient h 0‖ ≤ 4 * unitSphereAreaRatio n * sin (sphericalCapAngle n (h 0)) ^ (n - 1)`.
-/
theorem norm_gradient_zero_le_of_isHyperbolicHarmonic {n : ℕ} (hn : 2 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsHyperbolicHarmonic h)
    (hbdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h x ∈ Ioo (-1 : ℝ) 1) :
    ‖gradient h 0‖ ≤
      4 * unitSphereAreaRatio n * Real.sin (sphericalCapAngle n (h 0)) ^ (n - 1) := by
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simpa using hn
  obtain ⟨f, hf_meas, hf_bdd, hrep⟩ :=
    exists_mem_Icc_hyperbolicPoissonIntegral_eq_of_isHyperbolicHarmonic hd
      (by norm_num : (-1 : ℝ) ≤ 1) hu (fun x hx ↦ Ioo_subset_Icc_self (hbdd x hx))
  simp_rw [hyperbolicPoissonIntegral_euclideanSpace_eq] at hrep
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ ball 0 1 := mem_ball_self one_pos
  have hev : h =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))]
      genPoissonIntegral ((n : ℝ) - 1) ((n : ℝ) - 1) f :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds h0_mem) hrep
  have hgrad_eq : gradient h 0 =
      gradient (genPoissonIntegral ((n : ℝ) - 1) ((n : ℝ) - 1) f) 0 := by
    simp only [gradient, hev.fderiv_eq]
  have hval_eq : h 0 = genPoissonIntegral ((n : ℝ) - 1) ((n : ℝ) - 1) f 0 := hrep 0 h0_mem
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hle := norm_gradient_genPoissonIntegral_zero_euclideanSpace_le hn ((n : ℝ) - 1)
    (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1) hf_meas.aestronglyMeasurable hf_bdd
  rw [← hgrad_eq, ← hval_eq, genPoissonOriginGradBound_eq_unitSphereAreaRatio hn] at hle
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hcoeff : 4 * ((n : ℝ) - 1) / ((n : ℝ) - 1) = 4 := by field_simp [hn1]
  rwa [hcoeff] at hle

/-- Sharpness of the harmonic origin gradient bound in dimension `n ≥ 2`: for `a ∈ (-1, 1)` and
`‖e‖ = 1`, `h₀ := genPoissonCapExtremal 1 (n / 2) e (sphericalCapAngle n a)` is harmonic on
`ball 0 1`, maps `ball 0 1` into `(-1, 1)`, satisfies `h₀ 0 = a`, and achieves equality
`‖gradient h₀ 0‖ = 2 * unitBallVolumeRatio n * sin (sphericalCapAngle n a) ^ (n - 1)`. -/
theorem genPoissonCapExtremal_harmonic_sharp {n : ℕ} (hn : 2 ≤ n)
    {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    let γ := sphericalCapAngle n a
    let h₀ := genPoissonCapExtremal 1 ((n : ℝ) / 2) e γ
    HarmonicOnNhd h₀ (ball 0 1) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h₀ x ∈ Ioo (-1 : ℝ) 1) ∧
      h₀ 0 = a ∧
      ‖gradient h₀ 0‖ = 2 * unitBallVolumeRatio n * Real.sin γ ^ (n - 1) := by
  intro γ h₀
  have hd : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; omega
  have hγ : γ ∈ Ioo 0 Real.pi := sphericalCapAngle_mem_Ioo hn ha
  have hatt := genPoissonCapExtremal_attainment hn 1
    (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2) (Ioo_subset_Icc_self ha) he
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbound : genPoissonOriginGradBound n γ ((n : ℝ) / 2) =
      2 * unitBallVolumeRatio n * Real.sin γ ^ (n - 1) := by
    rw [genPoissonOriginGradBound_def]
    have hcoeff : 4 * ((n : ℝ) / 2) / (n : ℝ) = 2 := by field_simp [hn0]; ring
    rw [hcoeff]
  refine ⟨?_, ?_, hatt.1, hatt.2.2.trans hbound⟩
  · simpa only [h₀, genPoissonCapExtremal_def, finrank_euclideanSpace_fin] using
      harmonicOnNhd_genPoissonIntegral_one_half_dim
        (E := EuclideanSpace ℝ (Fin n)) (sphericalCapExtremalData e γ)
  · intro x hx
    refine genPoissonCapExtremal_mem_Ioo_of_integral_eq_one 1 ((n : ℝ) / 2) he hγ hx ?_
    simpa only [finrank_euclideanSpace_fin] using integral_genPoissonKernel_one_half_dim hd hx

/-- Sharpness of the hyperbolic harmonic origin gradient bound in dimension `n ≥ 2`: for
`a ∈ (-1, 1)` and `‖e‖ = 1`,
`h₀ := genPoissonCapExtremal (n - 1) (n - 1) e (sphericalCapAngle n a)` is hyperbolic harmonic on
`ball 0 1`, maps `ball 0 1` into `(-1, 1)`, satisfies `h₀ 0 = a`, and achieves equality
`‖gradient h₀ 0‖ = 4 * unitSphereAreaRatio n * sin (sphericalCapAngle n a) ^ (n - 1)`. -/
theorem genPoissonCapExtremal_hyperbolic_sharp {n : ℕ} (hn : 2 ≤ n)
    {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    let γ := sphericalCapAngle n a
    let h₀ := genPoissonCapExtremal ((n : ℝ) - 1) ((n : ℝ) - 1) e γ
    IsHyperbolicHarmonic h₀ ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h₀ x ∈ Ioo (-1 : ℝ) 1) ∧
      h₀ 0 = a ∧
      ‖gradient h₀ 0‖ = 4 * unitSphereAreaRatio n * Real.sin γ ^ (n - 1) := by
  intro γ h₀
  have hd : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; omega
  have hγ : γ ∈ Ioo 0 Real.pi := sphericalCapAngle_mem_Ioo hn ha
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hatt := genPoissonCapExtremal_attainment hn ((n : ℝ) - 1)
    (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1) (Ioo_subset_Icc_self ha) he
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hbound : genPoissonOriginGradBound n γ ((n : ℝ) - 1) =
      4 * unitSphereAreaRatio n * Real.sin γ ^ (n - 1) := by
    rw [genPoissonOriginGradBound_eq_unitSphereAreaRatio hn]
    have hcoeff : 4 * ((n : ℝ) - 1) / ((n : ℝ) - 1) = 4 := by field_simp [hn1]
    rw [hcoeff]
  refine ⟨?_, ?_, hatt.1, hatt.2.2.trans hbound⟩
  · have hh₀_eq : h₀ = hyperbolicPoissonIntegral (sphericalCapExtremalData e γ) := by
      ext x
      dsimp only [h₀]
      rw [genPoissonCapExtremal_def, hyperbolicPoissonIntegral_euclideanSpace_eq]
    rw [hh₀_eq]
    exact isHyperbolicHarmonic_hyperbolicPoissonIntegral hd
      (integrable_sphericalCapExtremalData e γ)
  · intro x hx
    refine genPoissonCapExtremal_mem_Ioo_of_integral_eq_one ((n : ℝ) - 1) ((n : ℝ) - 1) he hγ hx ?_
    simpa only [finrank_euclideanSpace_fin] using integral_genPoissonKernel_hyperbolic hd hx

/-! ### Section 3: Small-Cap Origin Ratio `C_n(γ)` -/

/-- Factorization of `genPoissonOriginGradBound n γ β` in terms of `sphericalCapOriginRatio n γ`:
for `n ≥ 2`, `γ ∈ (0, π)`, and `a = 2 * normalizedSphericalCapArea n γ - 1`,
`genPoissonOriginGradBound n γ β = β * sphericalCapOriginRatio n γ * (1 - a ^ 2)`. -/
theorem genPoissonOriginGradBound_eq_mul_sphericalCapOriginRatio {n : ℕ} (hn : 2 ≤ n)
    {γ : ℝ} (hγ : γ ∈ Ioo 0 Real.pi) (β : ℝ) {a : ℝ}
    (ha : a = 2 * normalizedSphericalCapArea n γ - 1) :
    genPoissonOriginGradBound n γ β = β * sphericalCapOriginRatio n γ * (1 - a ^ 2) :=
  InnerProductSpace.genPoissonOriginGradBound_eq_mul_sphericalCapOriginRatio hn hγ β ha

/-- Right-hand limit `sphericalCapOriginRatio n γ → 1` as `γ → 0⁺` for every integer `n ≥ 2`. -/
theorem tendsto_sphericalCapOriginRatio_nhdsGT_zero {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (sphericalCapOriginRatio n) (𝓝[>] 0) (𝓝 1) :=
  InnerProductSpace.tendsto_sphericalCapOriginRatio_nhdsGT_zero hn

/-! ### Section 4: Liu's Conjecture (`n ≥ 4`) and Counterexample -/

/-- Liu's conjectured Schwarz–Pick inequality in dimension `n`: every harmonic function
`u : 𝔹ⁿ → (-1, 1)` on `ball (0 : EuclideanSpace ℝ (Fin n)) 1` satisfies
`‖gradient u x‖ ≤ 2 * unitBallVolumeRatio n * (1 - u x ^ 2) / (1 - ‖x‖ ^ 2)` for all
`x ∈ ball 0 1`. -/
def LiuConjecture (n : ℕ) : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
    HarmonicOnNhd u (ball 0 1) →
    (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, u x ∈ Ioo (-1 : ℝ) 1) →
    ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖gradient u x‖ ≤ 2 * unitBallVolumeRatio n * (1 - u x ^ 2) / (1 - ‖x‖ ^ 2)

/-- Definitional equivalence for `LiuConjecture`. -/
@[simp, grind =]
theorem liuConjecture_def (n : ℕ) :
    LiuConjecture n ↔
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
        HarmonicOnNhd u (ball 0 1) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, u x ∈ Ioo (-1 : ℝ) 1) →
        ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖gradient u x‖ ≤ 2 * unitBallVolumeRatio n * (1 - u x ^ 2) / (1 - ‖x‖ ^ 2) :=
  Iff.rfl

/-- Direct counterexample to Liu's conjecture in dimension `n ≥ 4`: for any unit vector `e` and
colatitude angle `γ ∈ (0, π) \ {π / 2}`, the spherical-cap extremal
`h₀ := genPoissonCapExtremal 1 (n / 2) e γ` is harmonic on `ball 0 1`, takes values in `(-1, 1)`,
and strictly violates Liu's inequality at `x = 0`. -/
theorem genPoissonCapExtremal_violates_liuConjecture {n : ℕ} (hn : 4 ≤ n)
    {γ : ℝ} (hγ : γ ∈ Ioo 0 Real.pi) (hγ_ne : γ ≠ Real.pi / 2)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    let h₀ := genPoissonCapExtremal 1 ((n : ℝ) / 2) e γ
    HarmonicOnNhd h₀ (ball 0 1) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h₀ x ∈ Ioo (-1 : ℝ) 1) ∧
      2 * unitBallVolumeRatio n * (1 - (h₀ 0) ^ 2) /
          (1 - ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2) <
        ‖gradient h₀ 0‖ := by
  intro h₀
  have hn2 : 2 ≤ n := by omega
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simpa using hn2
  have hγ_icc : γ ∈ Icc 0 Real.pi := Ioo_subset_Icc_self hγ
  set a : ℝ := 2 * normalizedSphericalCapArea n γ - 1
  have ha_mem : a ∈ Ioo (-1 : ℝ) 1 := by
    have h0_lt : 0 < normalizedSphericalCapArea n γ := by
      rw [← normalizedSphericalCapArea_zero n]
      exact strictMonoOn_normalizedSphericalCapArea hn2 ⟨le_rfl, Real.pi_pos.le⟩ hγ_icc hγ.1
    have hlt_1 : normalizedSphericalCapArea n γ < 1 := by
      rw [← normalizedSphericalCapArea_pi hn2]
      exact strictMonoOn_normalizedSphericalCapArea hn2 hγ_icc ⟨Real.pi_pos.le, le_rfl⟩ hγ.2
    dsimp only [a]; exact ⟨by linarith, by linarith⟩
  have ha_ne : a ≠ 0 := by
    intro ha0
    have harea_half : normalizedSphericalCapArea n γ = 1 / 2 := by dsimp only [a] at ha0; linarith
    have hpi2_icc : Real.pi / 2 ∈ Icc 0 Real.pi :=
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hEq := (strictMonoOn_normalizedSphericalCapArea hn2).injOn hγ_icc hpi2_icc
      (harea_half.trans (normalizedSphericalCapArea_pi_div_two hn2).symm)
    exact hγ_ne hEq
  have hγ_eq : sphericalCapAngle n a = γ :=
    sphericalCapAngle_normalizedSphericalCapArea hn2 hγ_icc
  have hsharp := genPoissonCapExtremal_harmonic_sharp hn2 ha_mem he
  dsimp only at hsharp
  rw [hγ_eq] at hsharp
  obtain ⟨hh₀_harm, hh₀_bdd, hh₀_zero, hh₀_grad⟩ := hsharp
  refine ⟨hh₀_harm, hh₀_bdd, ?_⟩
  have hsin_gt : 1 - a ^ 2 < Real.sin γ ^ (n - 1) := by
    have h := one_sub_sq_lt_sin_sphericalCapAngle_pow hn ha_mem ha_ne
    rwa [hγ_eq] at h
  have hω_pos : 0 < 2 * unitBallVolumeRatio n := mul_pos two_pos (unitBallVolumeRatio_pos n)
  have hmul : 2 * unitBallVolumeRatio n * (1 - a ^ 2) <
      2 * unitBallVolumeRatio n * Real.sin γ ^ (n - 1) :=
    mul_lt_mul_of_pos_left hsin_gt hω_pos
  change 2 * unitBallVolumeRatio n * (1 - (genPoissonCapExtremal 1 ((n : ℝ) / 2) e γ 0) ^ 2) /
      (1 - ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2) <
    ‖gradient (genPoissonCapExtremal 1 ((n : ℝ) / 2) e γ) 0‖
  rw [hh₀_zero, hh₀_grad, norm_zero, zero_pow two_ne_zero, sub_zero, div_one]
  exact hmul

/-- Volume-ratio bound `4 * unitBallVolumeRatio n < n` for all integers `n ≥ 4`. -/
theorem four_mul_unitBallVolumeRatio_lt_nat {n : ℕ} (hn : 4 ≤ n) :
    4 * unitBallVolumeRatio n < (n : ℝ) := by
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi2_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hborg := (borgwardt_unitBallVolumeRatio_bounds (by omega : 2 ≤ n)).2
  have hsq : unitBallVolumeRatio n ^ 2 ≤ ((n : ℝ) + 1) / (2 * Real.pi) := by
    have hpow := pow_le_pow_left₀ (unitBallVolumeRatio_pos n).le hborg 2
    rwa [Real.sq_sqrt (by positivity)] at hpow
  have hmul : 16 * unitBallVolumeRatio n ^ 2 < (n : ℝ) ^ 2 := by
    have h1 : 16 * unitBallVolumeRatio n ^ 2 ≤ 16 * (((n : ℝ) + 1) / (2 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hsq (by norm_num)
    have h2 : 16 * (((n : ℝ) + 1) / (2 * Real.pi)) < (n : ℝ) ^ 2 := by
      rw [mul_div_assoc', div_lt_iff₀ hpi2_pos]
      nlinarith
    exact lt_of_le_of_lt h1 h2
  nlinarith [unitBallVolumeRatio_pos n]

/-- In dimension `5`, the consecutive unit-ball volume ratio satisfies `unitBallVolumeRatio 5 < 1`.
-/
theorem unitBallVolumeRatio_five_lt_one : unitBallVolumeRatio 5 < 1 := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi2_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hborg := (borgwardt_unitBallVolumeRatio_bounds (by decide : 2 ≤ 5)).2
  have hsq : unitBallVolumeRatio 5 ^ 2 ≤ ((5 : ℕ) + 1 : ℝ) / (2 * Real.pi) := by
    have hpow := pow_le_pow_left₀ (unitBallVolumeRatio_pos 5).le hborg 2
    rwa [Real.sq_sqrt (by positivity)] at hpow
  have hlt1 : ((5 : ℕ) + 1 : ℝ) / (2 * Real.pi) < 1 := by
    rw [div_lt_one hpi2_pos]
    push_cast
    linarith
  nlinarith [unitBallVolumeRatio_pos 5]

/-- Small-cap asymptotic contradiction in dimension `n ≥ 4`: there exists a colatitude angle
`γ ∈ (0, π)` such that `4 * unitBallVolumeRatio n < n * sphericalCapOriginRatio n γ`. -/
theorem exists_small_cap_angle_four_mul_unitBallVolumeRatio_lt_mul_capOriginRatio
    {n : ℕ} (hn : 4 ≤ n) :
    ∃ γ ∈ Ioo (0 : ℝ) Real.pi,
      4 * unitBallVolumeRatio n < (n : ℝ) * sphericalCapOriginRatio n γ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt1 : (4 * unitBallVolumeRatio n) / (n : ℝ) < 1 :=
    (div_lt_one hn_pos).mpr (four_mul_unitBallVolumeRatio_lt_nat hn)
  have hev : ∀ᶠ γ : ℝ in 𝓝[>] 0,
      (4 * unitBallVolumeRatio n) / (n : ℝ) < sphericalCapOriginRatio n γ :=
    (tendsto_sphericalCapOriginRatio_nhdsGT_zero (by omega : 2 ≤ n)).eventually
      (Ioi_mem_nhds hlt1)
  obtain ⟨γ, hγ_ioo, hγ_gt⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT Real.pi_pos) hev).exists
  exact ⟨γ, hγ_ioo, ((div_lt_iff₀ hn_pos).mp hγ_gt).trans_eq (mul_comm _ _)⟩

/-- Disproof of Liu's conjecture in all dimensions `n ≥ 4`. -/
theorem not_liuConjecture_of_four_le {n : ℕ} (hn : 4 ≤ n) : ¬ LiuConjecture n := by
  intro hconj
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hγ : Real.pi / 4 ∈ Ioo (0 : ℝ) Real.pi :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hγ_ne : Real.pi / 4 ≠ Real.pi / 2 := by linarith [Real.pi_pos]
  obtain ⟨hh₀_harm, hh₀_bdd, hviol⟩ :=
    genPoissonCapExtremal_violates_liuConjecture hn hγ hγ_ne he
  have hle := hconj _ hh₀_harm hh₀_bdd 0 (mem_ball_self one_pos)
  linarith

/-! ### Section 5: Question 1 (`n ≥ 3`) and Counterexample -/

/-- Question 1 of Khalfallah, Purtić, and Mateljević in dimension `n`: does every harmonic
function `u : 𝔹ⁿ → (-1, 1)` on `ball (0 : EuclideanSpace ℝ (Fin n)) 1` satisfy
`‖gradient u x‖ ≤ (n / 2) * (1 - u x ^ 2) / (1 - ‖x‖ ^ 2)` for all `x ∈ ball 0 1`? -/
def QuestionOne (n : ℕ) : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
    HarmonicOnNhd u (ball 0 1) →
    (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, u x ∈ Ioo (-1 : ℝ) 1) →
    ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖gradient u x‖ ≤ ((n : ℝ) / 2) * (1 - u x ^ 2) / (1 - ‖x‖ ^ 2)

/-- Definitional equivalence for `QuestionOne`. -/
@[simp, grind =]
theorem questionOne_def (n : ℕ) :
    QuestionOne n ↔
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
        HarmonicOnNhd u (ball 0 1) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, u x ∈ Ioo (-1 : ℝ) 1) →
        ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖gradient u x‖ ≤ ((n : ℝ) / 2) * (1 - u x ^ 2) / (1 - ‖x‖ ^ 2) :=
  Iff.rfl

/-- Negative resolution of Question 1 in every dimension `n ≥ 3`, constructed from the dilated
Euclidean Poisson kernel `TauCeti.ballPoissonKernel n (ρ • x) e` at `ρ = 99 / 100` evaluated at
`x = (4 / 5) • e`. -/
theorem not_questionOne_of_three_le {n : ℕ} (hn : 3 ≤ n) : ¬ QuestionOne n := by
  intro hq
  let E := EuclideanSpace ℝ (Fin n)
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  set ρ : ℝ := 99 / 100
  set r : ℝ := 4 / 5
  have hρ_pos : 0 < ρ := by dsimp [ρ]; norm_num
  have h1ρ_pos : 0 < 1 - ρ := by dsimp [ρ]; norm_num
  have h1pρ_pos : 0 < 1 + ρ := by dsimp [ρ]; norm_num
  set cn : ℝ := (n : ℝ) * volume.real (ball (0 : E) 1)
  have hcn_pos : 0 < cn :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (TauCeti.volume_real_unitBall_pos n)
  set M : ℝ := (1 + ρ) / (cn * (1 - ρ) ^ (n - 1))
  have hM_pos : 0 < M := div_pos h1pρ_pos (mul_pos hcn_pos (pow_pos h1ρ_pos _))
  let v : E → ℝ := fun x ↦ TauCeti.ballPoissonKernel n (ρ • x) e
  let u : E → ℝ := fun x ↦ 2 * M⁻¹ * v x - 1
  have hv_harm : HarmonicOnNhd v (ball 0 1) := by
    have hK := TauCeti.harmonicOnNhd_ballPoissonKernel_left (n := n) he
    have hcomp := (TauCeti.harmonicOnNhd_comp_smul_right_iff ρ hρ_pos.ne').mpr hK
    refine hcomp.mono fun x hx ↦ ?_
    rw [mem_preimage, mem_compl_iff, mem_singleton_iff]
    intro hEq
    have hnorm : ‖ρ • x‖ = 1 := by rw [hEq, he]
    rw [norm_smul, Real.norm_of_nonneg hρ_pos.le] at hnorm
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    dsimp [ρ] at hnorm
    linarith [norm_nonneg x]
  have hu_harm : HarmonicOnNhd u (ball 0 1) :=
    (hv_harm.const_smul (c := 2 * M⁻¹)).sub (fun x _ ↦ harmonicAt_const 1)
  have hu_bdd : ∀ x ∈ ball (0 : E) 1, u x ∈ Ioo (-1 : ℝ) 1 := by
    intro x hx
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    set z : E := ρ • x
    have hz_lt_ρ : ‖z‖ < ρ := by
      dsimp only [z]
      rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]
      nlinarith [norm_nonneg x]
    have h1z_gt : 1 - ρ < 1 - ‖z‖ := by linarith
    have h1z_pos : 0 < 1 - ‖z‖ := h1ρ_pos.trans h1z_gt
    have hze_ge : 1 - ‖z‖ ≤ ‖z - e‖ := by
      have hle := norm_sub_norm_le e z
      rw [he, norm_sub_rev] at hle
      exact hle
    have hze_pos : 0 < ‖z - e‖ := h1z_pos.trans_le hze_ge
    have hv_pos : 0 < v x := by
      change 0 < TauCeti.ballPoissonKernel n z e
      rw [TauCeti.ballPoissonKernel_def]
      have hnum : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      exact div_pos hnum (mul_pos hcn_pos (pow_pos hze_pos n))
    have hv_lt_M : v x < M := by
      change TauCeti.ballPoissonKernel n z e < M
      rw [TauCeti.ballPoissonKernel_def]
      have hpow_ge : (1 - ‖z‖) ^ n ≤ ‖z - e‖ ^ n := pow_le_pow_left₀ h1z_pos.le hze_ge n
      have hden_ge : cn * (1 - ‖z‖) ^ n ≤ cn * ‖z - e‖ ^ n :=
        mul_le_mul_of_nonneg_left hpow_ge hcn_pos.le
      have hnum_eq : 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) := by ring
      have hpow_split : (1 - ‖z‖) ^ n = (1 - ‖z‖) * (1 - ‖z‖) ^ (n - 1) := by
        rw [← pow_succ', show (n - 1) + 1 = n by omega]
      have hstep1 : (1 - ‖z‖ ^ 2) / (cn * ‖z - e‖ ^ n) ≤
          (1 + ‖z‖) / (cn * (1 - ‖z‖) ^ (n - 1)) := by
        refine (div_le_div_of_nonneg_left (by nlinarith [norm_nonneg z])
          (mul_pos hcn_pos (pow_pos h1z_pos n)) hden_ge).trans_eq ?_
        rw [hnum_eq, hpow_split]
        field_simp [h1z_pos.ne', hcn_pos.ne']
      have hpow_sub : (1 - ρ) ^ (n - 1) ≤ (1 - ‖z‖) ^ (n - 1) :=
        pow_le_pow_left₀ h1ρ_pos.le h1z_gt.le (n - 1)
      have hstep2a : (1 + ‖z‖) / (cn * (1 - ‖z‖) ^ (n - 1)) ≤
          (1 + ‖z‖) / (cn * (1 - ρ) ^ (n - 1)) :=
        div_le_div_of_nonneg_left (by linarith [norm_nonneg z])
          (mul_pos hcn_pos (pow_pos h1ρ_pos _))
          (mul_le_mul_of_nonneg_left hpow_sub hcn_pos.le)
      have hstep2b : (1 + ‖z‖) / (cn * (1 - ρ) ^ (n - 1)) < M := by
        dsimp only [M]
        exact div_lt_div_of_pos_right (by linarith)
          (mul_pos hcn_pos (pow_pos h1ρ_pos _))
      exact lt_of_le_of_lt (hstep1.trans hstep2a) hstep2b
    have hMv_pos : 0 < M⁻¹ * v x := mul_pos (inv_pos.mpr hM_pos) hv_pos
    have hMv_lt1 : M⁻¹ * v x < 1 := by
      rw [inv_mul_lt_iff₀ hM_pos]; linarith
    dsimp only [u]
    exact ⟨by linarith, by linarith⟩
  set x₀ : E := r • e
  have hx₀_norm : ‖x₀‖ = r := by
    dsimp only [x₀]
    rw [norm_smul, Real.norm_of_nonneg (by dsimp [r]; norm_num), he, mul_one]
  have hx₀ : x₀ ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff, hx₀_norm]; dsimp [r]; norm_num
  set K₀ : ℝ := 2 * (1 - ρ) ^ (n - 1) / (1 + ρ)
  have hK₀_pos : 0 < K₀ := div_pos (mul_pos two_pos (pow_pos h1ρ_pos _)) h1pρ_pos
  have hu_ray : ∀ t ∈ Ioo (0 : ℝ) 1,
      u (t • e) = K₀ * ((1 + ρ * t) / (1 - ρ * t) ^ (n - 1)) - 1 := by
    intro t ht
    have hρt_lt : ρ * t < 1 := by dsimp [ρ]; nlinarith [ht.2]
    have h1ρt_pos : 0 < 1 - ρ * t := by linarith
    have hv_ray : v (t • e) = (1 + ρ * t) / (cn * (1 - ρ * t) ^ (n - 1)) := by
      dsimp only [v]
      rw [TauCeti.ballPoissonKernel_def, smul_smul, norm_smul,
        Real.norm_of_nonneg (mul_nonneg hρ_pos.le ht.1.le), he, mul_one]
      have hsub_eq : (ρ * t) • e - e = (ρ * t - 1) • e := by rw [sub_smul, one_smul]
      have hnorm_sub : ‖(ρ * t) • e - e‖ = 1 - ρ * t := by
        rw [hsub_eq, norm_smul, Real.norm_of_nonpos (by linarith), he, mul_one, neg_sub]
      rw [hnorm_sub]
      have hnum : 1 - (ρ * t) ^ 2 = (1 - ρ * t) * (1 + ρ * t) := by ring
      have hpow : (1 - ρ * t) ^ n = (1 - ρ * t) * (1 - ρ * t) ^ (n - 1) := by
        rw [← pow_succ', show (n - 1) + 1 = n by omega]
      rw [hnum, hpow]
      dsimp only [cn]
      field_simp [h1ρt_pos.ne', (Nat.cast_pos.mpr (by omega : 0 < n)).ne',
        (TauCeti.volume_real_unitBall_pos n).ne']
    dsimp only [u, K₀, M]
    rw [hv_ray]
    field_simp [h1pρ_pos.ne', hcn_pos.ne', h1ρt_pos.ne']
  have hr_ioo : r ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [r]; norm_num, by dsimp [r]; norm_num⟩
  set s : ℝ := ρ * r
  have h1s_pos : 0 < 1 - s := by dsimp [s, ρ, r]; norm_num
  have h1ps_pos : 0 < 1 + s := by dsimp [s, ρ, r]; norm_num
  have hderiv_ray : deriv (fun t : ℝ ↦ u (t • e)) r =
      K₀ * (ρ * ((n : ℝ) - 2 * s + (n : ℝ) * s) / (1 - s) ^ n) := by
    have hev : (fun t : ℝ ↦ u (t • e)) =ᶠ[𝓝 r]
        fun t : ℝ ↦ K₀ * ((1 + ρ * t) / (1 - ρ * t) ^ (n - 1)) - 1 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr_ioo) hu_ray
    rw [hev.deriv_eq]
    have hd_num : HasDerivAt (fun t : ℝ ↦ 1 + ρ * t) ρ r := by
      have hid := ((hasDerivAt_id' r).const_mul ρ).const_add (1 : ℝ)
      rwa [mul_one] at hid
    have hd_lin : HasDerivAt (fun t : ℝ ↦ 1 - ρ * t) (-ρ) r := by
      have hid := ((hasDerivAt_id' r).const_mul ρ).const_sub (1 : ℝ)
      simpa using hid
    have hd_den : HasDerivAt (fun t : ℝ ↦ (1 - ρ * t) ^ (n - 1))
        (((n : ℝ) - 1) * (1 - s) ^ (n - 2) * (-ρ)) r := by
      have hp := hd_lin.pow (n - 1)
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rwa [show n - 1 - 1 = n - 2 by omega, hcast] at hp
    have hd_quot := hd_num.div hd_den (pow_ne_zero (n - 1) h1s_pos.ne')
    have hd_full : HasDerivAt (fun t : ℝ ↦ K₀ * ((1 + ρ * t) / (1 - ρ * t) ^ (n - 1)) - 1)
        (K₀ * ((ρ * (1 - ρ * r) ^ (n - 1) -
          (1 + ρ * r) * (((n : ℝ) - 1) * (1 - s) ^ (n - 2) * (-ρ))) /
          ((1 - ρ * r) ^ (n - 1)) ^ 2)) r :=
      (hd_quot.const_mul K₀).sub_const (1 : ℝ)
    rw [hd_full.deriv]
    congr 1
    have hpow1 : (1 - s) ^ (n - 1) = (1 - s) ^ (n - 2) * (1 - s) := by
      rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
    have hpow2 : ((1 - s) ^ (n - 1)) ^ 2 = (1 - s) ^ (n - 2) * (1 - s) ^ n := by
      rw [← pow_mul, ← pow_add, show n - 2 + n = (n - 1) * 2 by omega]
    have hden_ne : (1 - s) ^ (n - 2) ≠ 0 := pow_ne_zero _ h1s_pos.ne'
    dsimp only [s] at hpow1 hpow2 hden_ne ⊢
    rw [hpow2, hpow1]
    field_simp [hden_ne, h1s_pos.ne']
    ring
  have hgrad_ge : deriv (fun t : ℝ ↦ u (t • e)) r ≤ ‖gradient u x₀‖ := by
    have hdiff_x₀ : DifferentiableAt ℝ u x₀ := (hu_harm x₀ hx₀).1.differentiableAt (by decide)
    have hray : HasDerivAt (fun t : ℝ ↦ t • e) e r := by
      simpa only [one_smul] using (hasDerivAt_id' r).smul_const e
    have hcomp : HasDerivAt (u ∘ fun t : ℝ ↦ t • e) ⟪gradient u x₀, e⟫ r := by
      have hd := hdiff_x₀.hasGradientAt.hasFDerivAt.comp_hasDerivAt r hray
      convert hd using 1
      exact toDual_apply_apply.symm
    change deriv (u ∘ fun t : ℝ ↦ t • e) r ≤ ‖gradient u x₀‖
    rw [hcomp.deriv]
    refine (le_abs_self _).trans ?_
    simpa only [he, mul_one] using abs_real_inner_le_norm (gradient u x₀) e
  set αn : ℝ := ((1 - ρ) / (1 - s)) ^ (n - 1)
  have hαn_pos : 0 < αn := pow_pos (div_pos h1ρ_pos h1s_pos) _
  have hu_x₀_eq : u x₀ = (2 * (1 + s) / (1 + ρ)) * αn - 1 := by
    dsimp only [x₀, αn, K₀]
    rw [hu_ray r hr_ioo, div_pow]
    dsimp only [s]
    field_simp [h1pρ_pos.ne', h1s_pos.ne']
    ring
  have h1u2_lt : 1 - u x₀ ^ 2 < (4 * (1 + s) / (1 + ρ)) * αn := by
    have hu_mem := hu_bdd x₀ hx₀
    have h1_sub_lt : 1 - u x₀ < 2 := by linarith [hu_mem.1]
    have h1_add_eq : 1 + u x₀ = (2 * (1 + s) / (1 + ρ)) * αn := by linarith [hu_x₀_eq]
    have h1_add_pos : 0 < 1 + u x₀ := by linarith [hu_mem.1]
    have hprod : (1 - u x₀) * (1 + u x₀) < 2 * (1 + u x₀) :=
      mul_lt_mul_of_pos_right h1_sub_lt h1_add_pos
    nlinarith [h1_add_eq]
  have hderiv_eq_αn : deriv (fun t : ℝ ↦ u (t • e)) r =
      (2 * ρ * ((n : ℝ) - 2 * s + (n : ℝ) * s) / ((1 + ρ) * (1 - s))) * αn := by
    rw [hderiv_ray]
    dsimp only [K₀, αn]
    rw [div_pow]
    have hpow_s : (1 - s) ^ n = (1 - s) ^ (n - 1) * (1 - s) := by
      rw [← pow_succ, show n - 1 + 1 = n by omega]
    rw [hpow_s]
    field_simp [h1pρ_pos.ne', h1s_pos.ne']
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrat_lt :
      ((n : ℝ) / 2) * (4 * (1 + s) / (1 + ρ)) / (1 - r ^ 2) <
        2 * ρ * ((n : ℝ) - 2 * s + (n : ℝ) * s) / ((1 + ρ) * (1 - s)) := by
    dsimp only [s, ρ, r]
    ring_nf
    linarith
  have hviol :
      ((n : ℝ) / 2) * (1 - u x₀ ^ 2) / (1 - ‖x₀‖ ^ 2) < ‖gradient u x₀‖ := by
    have h1r2_pos : 0 < 1 - r ^ 2 := by dsimp [r]; norm_num
    have hn_pos : (0 : ℝ) < (n : ℝ) / 2 := by linarith
    have hstep1 :
        ((n : ℝ) / 2) * (1 - u x₀ ^ 2) / (1 - ‖x₀‖ ^ 2) <
          (((n : ℝ) / 2) * (4 * (1 + s) / (1 + ρ)) / (1 - r ^ 2)) * αn := by
      rw [hx₀_norm]
      have hmul := mul_lt_mul_of_pos_left h1u2_lt hn_pos
      have hdiv := div_lt_div_of_pos_right hmul h1r2_pos
      exact hdiv.trans_eq (by ring)
    have hstep2 :
        (((n : ℝ) / 2) * (4 * (1 + s) / (1 + ρ)) / (1 - r ^ 2)) * αn <
          (2 * ρ * ((n : ℝ) - 2 * s + (n : ℝ) * s) / ((1 + ρ) * (1 - s))) * αn :=
      mul_lt_mul_of_pos_right hrat_lt hαn_pos
    rw [← hderiv_eq_αn] at hstep2
    exact (hstep1.trans hstep2).trans_le hgrad_ge
  have hle := hq u hu_harm hu_bdd x₀ hx₀
  linarith

end Papers.arxiv_2111_02618
