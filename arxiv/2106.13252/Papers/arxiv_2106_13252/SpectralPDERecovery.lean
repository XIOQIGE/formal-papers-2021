module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert F. Penna, "Einstein–Rosen waves and
   the Geroch group", arXiv:2106.13252 (arXiv:2106.13252v1), https://arxiv.org/abs/2106.13252,
   DOI: https://doi.org/10.1063/5.0061929. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13252.SpectralLaurent

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Topology.MetricSpace.EBall

/-!
# Breitenlohner–Maison Loop-Cocycle Residue and Universal Cylindrical PDE Recovery

Formalizes the universal algebraic recovery of diagonal Weyl metric potentials `(ψ, γ)` from an
arbitrary entire monodromy function `m : ℂ → ℂ` via unit-circle Laurent zero-mode extraction and
the Breitenlohner–Maison loop-cocycle Cauchy residue formula in Section 3 of Robert F. Penna,
*Einstein–Rosen waves and the Geroch group* (`arXiv:2106.13252v1`):

1. **Zero-mode potential (`spectralRecoveredPsi`) and loop-cocycle residue
   (`spectralRecoveredGamma`)**: defines `ψ(t, ρ) = spectralLaurentCoeff m t ρ 0` and
   `γ(t, ρ) = 2 * annularResidue (m_- · ∂_ζ m_+) 0 1`, evaluates `γ(t, ρ)` as the quadratic Laurent
   series `2 * ∑' n : ℕ, (n + 1) * a(t, ρ, n + 1) ^ 2` for entire `m`, and establishes symmetry-axis
   boundary values `ψ(t, 0) = m (-t)` and `γ(t, 0) = 0` together with the `[0, 2π]` integral
   representation for `ψ(t, ρ)`.
2. **Cylindrical wave and gradient PDEs and `C^∞` smoothness**: proves the cleared-denominator
   cylindrical wave identity `ρ * (∂_t² ψ - ∂_ρ² ψ) = ∂_ρ ψ` on `ℝ × ℝ` (hence the cylindrical wave
   equation for `ρ ≠ 0`), termwise Fréchet differentiability of the quadratic Laurent series for
   `γ`, the telescoping quadrature PDEs `∂_t γ = 2 ρ (∂_t ψ) (∂_ρ ψ)` and
   `∂_ρ γ = ρ ((∂_t ψ)² + (∂_ρ ψ)²)`, and global `C^∞` smoothness of both `ψ` and `γ` on `ℝ × ℝ`.
3. **Real-axis specialization and non-vacuity witness**: proves reality of `ψ` and `γ` whenever `m`
   takes real values on `ℝ`, combines all smooth real-valued boundary and PDE properties in
   `spectralRecovery_real_pde`, and evaluates `(ψ, γ)` in closed polynomial form for `m(τ) = τ²`
   (`spectralRecovery_sq_witness`).

All results hold under standard Lean axioms.

## Main declarations

In `namespace Papers.arxiv_2106_13252`:

* `spectralRecoveredPsi`, `spectralRecoveredPsi_def`, `spectralRecoveredGamma`,
  `spectralRecoveredGamma_def`, `spectralRecoveredGamma_eq_tsum`,
  `spectralRecoveredPsi_zero_right`, `spectralRecoveredGamma_zero_right`,
  `spectralRecoveredPsi_eq_integral`: recovered Weyl potentials `(ψ, γ)`, quadratic Laurent series
  representation, axis boundary values, and `[0, 2π]` integral representation.
* `contDiff_spectralRecoveredPsi`, `rho_mul_wave_spectralRecoveredPsi`,
  `wave_spectralRecoveredPsi`, `deriv_spectralRecoveredGamma_t`,
  `deriv_spectralRecoveredGamma_rho`, `contDiff_spectralRecoveredGamma`: cylindrical wave equation,
  Weyl quadrature gradient PDEs, and global `C^∞` smoothness on `ℝ × ℝ`.
* `spectralRecoveredPsi_im_eq_zero`, `spectralRecoveredGamma_im_eq_zero`,
  `spectralRecovery_real_pde`, `spectralRecovery_sq_witness`: reality under real-on-`ℝ` monodromy,
  complete real PDE recovery theorem, and closed-form quadratic witness `m(τ) = τ²`.

## Source correspondence

In `einsteinrosen.tex` (`arXiv:2106.13252v1`):

* Section 3 (lines 142–145, 186–190): universal zero-mode recovery rule `ψ(t, ρ) = m_0` for all
  diagonal Weyl metrics and symmetry-axis boundary relation at `ρ = 0`, formalized by
  `spectralRecoveredPsi`, `spectralRecoveredPsi_def`, `spectralRecoveredPsi_zero_right`,
  `spectralRecoveredPsi_eq_integral`, `contDiff_spectralRecoveredPsi`,
  `rho_mul_wave_spectralRecoveredPsi`, and `wave_spectralRecoveredPsi`.
* Section 3 (`\eqref{eq:res}`, lines 201–206, and `\eqref{eq:gseries}`, lines 220–226):
  Breitenlohner–Maison loop-cocycle residue formula `γ(t, ρ) = 2 Res_{ζ = 0}(m_- d m_+ / dζ)`, its
  diagonal reduction to a single infinite quadratic series, and satisfaction of the vacuum Weyl
  field equations, formalized by `spectralRecoveredGamma`, `spectralRecoveredGamma_def`,
  `spectralRecoveredGamma_eq_tsum`, `spectralRecoveredGamma_zero_right`,
  `deriv_spectralRecoveredGamma_t`, `deriv_spectralRecoveredGamma_rho`,
  `contDiff_spectralRecoveredGamma`, `spectralRecoveredPsi_im_eq_zero`,
  `spectralRecoveredGamma_im_eq_zero`, `spectralRecovery_real_pde`, and
  `spectralRecovery_sq_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_13252

open Complex Set Metric Filter Asymptotics MeasureTheory TauCeti
open scoped Real NNReal ENNReal ContDiff Topology Interval

/-! ### Universal diagonal PDE recovery for entire monodromy functions -/

section PDERecovery

private lemma hasDerivAt_prod_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun s ↦ f (s, p.2)) (fderiv ℝ f p (1, 0)) p.1 := by
  rcases p with ⟨t, ρ⟩
  exact hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t ρ))

private lemma hasDerivAt_prod_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun r ↦ f (p.1, r)) (fderiv ℝ f p (0, 1)) p.2 := by
  rcases p with ⟨t, ρ⟩
  exact hf.hasFDerivAt.comp_hasDerivAt ρ ((hasDerivAt_const ρ t).prodMk (hasDerivAt_id' ρ))

private lemma hasDerivAt_ofReal_mul_cos_sub (t θ ρ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ((r * Real.cos θ - t : ℝ) : ℂ)) (Real.cos θ : ℂ) ρ := by
  have hr : HasDerivAt (fun r : ℝ ↦ r * Real.cos θ - t) (Real.cos θ) ρ :=
    (((hasDerivAt_id' ρ).mul_const (Real.cos θ)).sub_const t).congr_deriv (by ring)
  simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ρ hr

private lemma summable_coe_add_one_mul_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * q ^ n) := by
  have h1 : Summable (fun n : ℕ ↦ (n : ℝ) * q ^ n) :=
    (summable_norm_pow_mul_geometric_of_norm_lt_one 1
      (by rwa [Real.norm_of_nonneg hq0])).congr fun n ↦ by simp [Real.norm_of_nonneg hq0]
  exact (h1.add (summable_geometric_of_lt_one hq0 hq1)).congr fun n ↦ by
    simp only [Nat.cast_add, Nat.cast_one]; ring

/-- The diagonal field `ψ(t, ρ)` recovered as `spectralLaurentCoeff m t ρ 0`. -/
noncomputable def spectralRecoveredPsi (m : ℂ → ℂ) (t ρ : ℝ) : ℂ :=
  spectralLaurentCoeff m t ρ 0

/-- Defining formula for `spectralRecoveredPsi`. -/
theorem spectralRecoveredPsi_def (m : ℂ → ℂ) (t ρ : ℝ) :
    spectralRecoveredPsi m t ρ = spectralLaurentCoeff m t ρ 0 := by rfl

/-- The loop-cocycle field `γ(t, ρ)` recovered as `2 * annularResidue (m_- · ∂_ζ m_+) 0 1`. -/
noncomputable def spectralRecoveredGamma (m : ℂ → ℂ) (t ρ : ℝ) : ℂ :=
  2 * annularResidue (fun ζ ↦ laurentNegPart (spectralLaurentCoeff m t ρ) 0 ζ *
    deriv (laurentStrictPosPart (spectralLaurentCoeff m t ρ) 0) ζ) 0 1

/-- Defining formula for `spectralRecoveredGamma`. -/
theorem spectralRecoveredGamma_def (m : ℂ → ℂ) (t ρ : ℝ) :
    spectralRecoveredGamma m t ρ =
      2 * annularResidue (fun ζ ↦ laurentNegPart (spectralLaurentCoeff m t ρ) 0 ζ *
        deriv (laurentStrictPosPart (spectralLaurentCoeff m t ρ) 0) ζ) 0 1 := by rfl

/-- Series evaluation `γ(t, ρ) = 2 * ∑' n : ℕ, (n + 1) * a(t, ρ, n + 1)^2` for entire `m`. -/
theorem spectralRecoveredGamma_eq_tsum {m : ℂ → ℂ} (hm : Differentiable ℂ m) (t ρ : ℝ) :
    spectralRecoveredGamma m t ρ =
      2 * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * spectralLaurentCoeff m t ρ (n + 1) ^ 2 := by
  let hser := hasLaurentSeriesOnAnnulus_comp_spectralParam hm t ρ
  rw [spectralRecoveredGamma_def,
    hser.annularResidue_laurentNegPart_mul_deriv_laurentStrictPosPart_self_eq_tsum one_pos
      ENNReal.ofReal_lt_top]
  exact congrArg (2 * ·) (tsum_congr fun n ↦ by
    rw [spectralLaurentCoeff_neg hm t ρ (n + 1), mul_assoc, ← sq])

/-- Boundary value `ψ(t, 0) = m (-t)`. -/
@[simp] theorem spectralRecoveredPsi_zero_right (m : ℂ → ℂ) (t : ℝ) :
    spectralRecoveredPsi m t 0 = m (-t) := by
  rw [spectralRecoveredPsi_def, spectralLaurentCoeff_zero_right]; simp

/-- Boundary value `γ(t, 0) = 0`. -/
@[simp] theorem spectralRecoveredGamma_zero_right (m : ℂ → ℂ) (t : ℝ) :
    spectralRecoveredGamma m t 0 = 0 := by
  rw [spectralRecoveredGamma_def]
  have hneg : ∀ ζ : ℂ, laurentNegPart (spectralLaurentCoeff m t 0) 0 ζ = 0 := fun ζ ↦
    laurentNegPart_eq_zero_of_neg_eq_zero (fun k ↦ by
      rw [spectralLaurentCoeff_zero_right]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)) 0 ζ
  simp_rw [hneg, zero_mul, annularResidue_zero, mul_zero]

/-- Integral representation `ψ(t, ρ) = (2π)⁻¹ * ∫₀^{2π} m(ρ cos θ - t) dθ`. -/
theorem spectralRecoveredPsi_eq_integral (m : ℂ → ℂ) (t ρ : ℝ) :
    spectralRecoveredPsi m t ρ = (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), m (((ρ * Real.cos θ - t : ℝ) : ℂ)) := by
  rw [spectralRecoveredPsi_def, spectralLaurentCoeff_eq_integral]
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]

/-- `C^∞` smoothness of `ψ(t, ρ)` on `ℝ × ℝ`. -/
theorem contDiff_spectralRecoveredPsi {m : ℂ → ℂ} (hm : Differentiable ℂ m) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ spectralRecoveredPsi m p.1 p.2) :=
  contDiff_spectralLaurentCoeff hm 0

private lemma deriv_spectralRecoveredPsi_rho_eq_integral {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    (t r : ℝ) : deriv (fun q ↦ spectralRecoveredPsi m t q) r = (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Real.cos θ : ℂ) * deriv m (((r * Real.cos θ - t : ℝ) : ℂ)) := by
  have hd := (hasDerivAt_spectralLaurentCoeff_rho hm t r 0).deriv
  change deriv (fun q ↦ spectralLaurentCoeff m t q 0) r = _ at hd
  rw [show (fun q ↦ spectralRecoveredPsi m t q) = fun q ↦ spectralLaurentCoeff m t q 0 from rfl,
    hd, spectralLaurentCoeff_eq_integral, spectralLaurentCoeff_eq_integral]
  have hdm := hm.deriv.continuous
  have hint1 : IntervalIntegrable (fun θ : ℝ ↦ deriv m (((r * Real.cos θ - t : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * (-1 : ℤ) * θ)) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  have hint2 : IntervalIntegrable (fun θ : ℝ ↦ deriv m (((r * Real.cos θ - t : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * (1 : ℤ) * θ)) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  rw [show (0 : ℤ) - 1 = -1 by rfl, show (0 : ℤ) + 1 = 1 by rfl, div_eq_mul_inv,
    mul_comm _ (2 : ℂ)⁻¹, ← mul_add, ← mul_assoc, mul_comm (2 : ℂ)⁻¹, mul_assoc]
  congr 1; rw [← intervalIntegral.integral_add hint1 hint2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [← show (2 : ℂ)⁻¹ * (Complex.exp (-Complex.I * (-1 : ℤ) * θ) +
      Complex.exp (-Complex.I * (1 : ℤ) * θ)) = (Real.cos θ : ℂ) by
    rw [show (-Complex.I * ((-1 : ℤ) : ℂ) * θ : ℂ) = ((θ : ℂ) * Complex.I) by push_cast; ring,
      show (-Complex.I * ((1 : ℤ) : ℂ) * θ : ℂ) = ((-(θ : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
      Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]; ring]; ring

/-- Cleared-denominator cylindrical wave identity `ρ * (∂_t^2 ψ - ∂_ρ^2 ψ) = ∂_ρ ψ` on `ℝ × ℝ`.
-/
theorem rho_mul_wave_spectralRecoveredPsi {m : ℂ → ℂ} (hm : Differentiable ℂ m) (t ρ : ℝ) :
    (ρ : ℂ) * (iteratedDeriv 2 (fun s ↦ spectralRecoveredPsi m s ρ) t -
        iteratedDeriv 2 (fun r ↦ spectralRecoveredPsi m t r) ρ) =
      deriv (fun r ↦ spectralRecoveredPsi m t r) ρ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  have hdtt : deriv (fun s ↦ deriv (fun u ↦ spectralRecoveredPsi m u ρ) s) t =
      spectralRecoveredPsi (deriv (deriv m)) t ρ := by
    have hdt : (fun s ↦ deriv (fun u ↦ spectralRecoveredPsi m u ρ) s) =
        fun s ↦ -spectralLaurentCoeff (deriv m) s ρ 0 := funext fun s ↦ by
      change deriv (fun u ↦ spectralLaurentCoeff m u ρ 0) s = _
      exact (hasDerivAt_spectralLaurentCoeff_t hm s ρ 0).deriv
    have hd_neg := ((hasDerivAt_spectralLaurentCoeff_t hm.deriv t ρ 0).neg).deriv
    change deriv (fun s ↦ -spectralLaurentCoeff (deriv m) s ρ 0) t = _ at hd_neg
    rw [hdt, hd_neg, neg_neg, spectralRecoveredPsi_def]
  let G₂ : ℝ × ℝ → ℂ :=
    fun q ↦ (Real.cos q.2 : ℂ) * deriv m (((q.1 * Real.cos q.2 - t : ℝ) : ℂ))
  have hG₂ : ContDiff ℝ 1 G₂ := ((Complex.ofRealCLM.contDiff.comp
    (Real.contDiff_cos.comp contDiff_snd)).mul (((hm.deriv.contDiff (n := ∞)).restrict_scalars
      ℝ).comp (Complex.ofRealCLM.contDiff.comp ((contDiff_fst.mul
      (Real.contDiff_cos.comp contDiff_snd)).sub contDiff_const)))).of_le (by norm_num)
  have hdrr : deriv (fun r ↦ deriv (fun q ↦ spectralRecoveredPsi m t q) r) ρ =
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Real.cos θ ^ 2 : ℂ) * deriv (deriv m) (((ρ * Real.cos θ - t : ℝ) : ℂ)) := by
    rw [funext (deriv_spectralRecoveredPsi_rho_eq_integral hm t),
      ((hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hG₂.contDiffOn (subset_univ _)
        (x₀ := ρ) (a := 0) (b := 2 * Real.pi)).2.const_mul (2 * Real.pi : ℂ)⁻¹).deriv]
    refine congrArg _ (intervalIntegral.integral_congr fun θ _ ↦ ?_)
    have hmul := (((hm.deriv _).hasDerivAt).scomp ρ
      (hasDerivAt_ofReal_mul_cos_sub t θ ρ)).const_mul (Real.cos θ : ℂ)
    rw [(hasDerivAt_prod_fst (hG₂.differentiable one_ne_zero (ρ, θ))).unique hmul, smul_eq_mul]
    ring
  have hd2m := hm.deriv.deriv.continuous; have hdm := hm.deriv.continuous
  have hibp : ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.sin θ : ℂ) *
        (-((ρ : ℂ) * (Real.sin θ : ℂ)) * deriv (deriv m) (((ρ * Real.cos θ - t : ℝ) : ℂ))) =
      -∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Real.cos θ : ℂ) * deriv m (((ρ * Real.cos θ - t : ℝ) : ℂ)) := by
    simpa [Real.sin_two_pi, Real.sin_zero] using intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun θ : ℝ ↦ (Real.sin θ : ℂ)) (u' := fun θ : ℝ ↦ (Real.cos θ : ℂ))
      (v := fun θ : ℝ ↦ deriv m (((ρ * Real.cos θ - t : ℝ) : ℂ)))
      (v' := fun θ : ℝ ↦ -((ρ : ℂ) * (Real.sin θ : ℂ)) *
        deriv (deriv m) (((ρ * Real.cos θ - t : ℝ) : ℂ)))
      (fun θ _ ↦ by simpa [Function.comp_def] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_sin θ))
      (fun θ _ ↦ by
        have harg : HasDerivAt (fun θ : ℝ ↦ ((ρ * Real.cos θ - t : ℝ) : ℂ))
            (-(ρ * Real.sin θ : ℝ) : ℂ) θ := by
          simpa [Function.comp_def, mul_neg] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ
            (((Real.hasDerivAt_cos θ).const_mul ρ).sub_const t)
        exact (((hm.deriv _).hasDerivAt).scomp θ harg).congr_deriv
          (by rw [smul_eq_mul]; push_cast; ring))
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
  have hwave_int : (ρ : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (1 - Real.cos θ ^ 2 : ℂ) * deriv (deriv m) (((ρ * Real.cos θ - t : ℝ) : ℂ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Real.cos θ : ℂ) * deriv m (((ρ * Real.cos θ - t : ℝ) : ℂ)) := by
    rw [show (ρ : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (1 - Real.cos θ ^ 2 : ℂ) * deriv (deriv m) (((ρ * Real.cos θ - t : ℝ) : ℂ)) =
        -(∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.sin θ : ℂ) * (-((ρ : ℂ) * (Real.sin θ : ℂ)) *
          deriv (deriv m) (((ρ * Real.cos θ - t : ℝ) : ℂ)))) from by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [show (1 - (Real.cos θ : ℂ) ^ 2) = (Real.sin θ : ℂ) ^ 2 from by
        exact_mod_cast (show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by
          linarith [Real.sin_sq_add_cos_sq θ])]; ring, hibp, neg_neg]
  rw [hdtt, hdrr, deriv_spectralRecoveredPsi_rho_eq_integral hm t ρ,
    spectralRecoveredPsi_eq_integral, ← mul_sub, ← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))]
  simp_rw [show ∀ θ : ℝ, deriv (deriv m) (((ρ * Real.cos θ - t : ℝ) : ℂ)) -
      (Real.cos θ ^ 2 : ℂ) * deriv (deriv m) (((ρ * Real.cos θ - t : ℝ) : ℂ)) =
      (1 - Real.cos θ ^ 2 : ℂ) * deriv (deriv m) (((ρ * Real.cos θ - t : ℝ) : ℂ)) from
      fun _ ↦ by ring, mul_left_comm (ρ : ℂ) (2 * Real.pi : ℂ)⁻¹, hwave_int]

/-- Cylindrical wave equation `∂_t^2 ψ - ∂_ρ^2 ψ - ρ⁻¹ ∂_ρ ψ = 0` for `ρ ≠ 0`. -/
theorem wave_spectralRecoveredPsi {m : ℂ → ℂ} (hm : Differentiable ℂ m) {t ρ : ℝ} (hρ : ρ ≠ 0) :
    iteratedDeriv 2 (fun s ↦ spectralRecoveredPsi m s ρ) t -
        iteratedDeriv 2 (fun r ↦ spectralRecoveredPsi m t r) ρ -
      (ρ : ℂ)⁻¹ * deriv (fun r ↦ spectralRecoveredPsi m t r) ρ = 0 := by
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ
  calc iteratedDeriv 2 (fun s ↦ spectralRecoveredPsi m s ρ) t -
        iteratedDeriv 2 (fun r ↦ spectralRecoveredPsi m t r) ρ -
        (ρ : ℂ)⁻¹ * deriv (fun r ↦ spectralRecoveredPsi m t r) ρ
      = (ρ : ℂ)⁻¹ * ((ρ : ℂ) * (iteratedDeriv 2 (fun s ↦ spectralRecoveredPsi m s ρ) t -
          iteratedDeriv 2 (fun r ↦ spectralRecoveredPsi m t r) ρ)) -
        (ρ : ℂ)⁻¹ * deriv (fun r ↦ spectralRecoveredPsi m t r) ρ := by field_simp [hρc]
    _ = 0 := by rw [rho_mul_wave_spectralRecoveredPsi hm t ρ, sub_self]

private lemma norm_fderiv_spectralLaurentCoeff_sq_le {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    {t ρ : ℝ} {C₀ C₁ : ℝ} (hC₀ : ∀ (n : ℤ), ‖spectralLaurentCoeff m t ρ n‖ ≤ C₀ * 2 ^ (-|n|))
    (hC₁ : ∀ (n : ℤ), ‖spectralLaurentCoeff (deriv m) t ρ n‖ ≤ C₁ * 2 ^ (-|n|)) (n : ℕ) :
    ‖fderiv ℝ (fun q : ℝ × ℝ ↦
        2 * ((n + 1 : ℕ) : ℂ) * spectralLaurentCoeff m q.1 q.2 (n + 1) ^ 2) (t, ρ)‖ ≤
      (8 * C₀ * C₁) * (((n + 1 : ℕ) : ℝ) * (2⁻¹ * 2⁻¹ : ℝ) ^ n) := by
  let aFun : ℝ × ℝ → ℂ := fun p ↦ spectralLaurentCoeff m p.1 p.2 (n + 1)
  have ha_diff := (contDiff_spectralLaurentCoeff hm (n + 1)).differentiable (by simp) (t, ρ)
  have hfd_u : fderiv ℝ (fun q : ℝ × ℝ ↦ 2 * ((n + 1 : ℕ) : ℂ) * aFun q ^ 2) (t, ρ) =
      (4 * ((n + 1 : ℕ) : ℂ) * aFun (t, ρ)) • fderiv ℝ aFun (t, ρ) := by
    rw [((ha_diff.hasFDerivAt.pow 2).const_mul (2 * ((n + 1 : ℕ) : ℂ))).fderiv]
    refine ContinuousLinearMap.ext fun v ↦ ?_; simp [smul_apply]; ring
  have hC₀_nn : 0 ≤ C₀ := by simpa using (norm_nonneg _).trans (hC₀ 0)
  have hC₁_nn : 0 ≤ C₁ := by simpa using (norm_nonneg _).trans (hC₁ 0)
  have hpow_le : ∀ k : ℕ, n ≤ k → (2 : ℝ) ^ (-((k : ℤ))) ≤ (2⁻¹ : ℝ) ^ n := fun k hk ↦ by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have hb₀ : ‖aFun (t, ρ)‖ ≤ C₀ * (2⁻¹ : ℝ) ^ n := by
    have h1 := hC₀ ((n + 1 : ℕ) : ℤ); rw [abs_of_nonneg (Int.natCast_nonneg _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hpow_le (n + 1) (Nat.le_succ n)) hC₀_nn)
  have hdt_b : ‖fderiv ℝ aFun (t, ρ) (1, 0)‖ ≤ C₁ * (2⁻¹ : ℝ) ^ n := by
    rw [(hasDerivAt_prod_fst ha_diff).unique (hasDerivAt_spectralLaurentCoeff_t hm t ρ (n + 1)),
      norm_neg]
    have h1 := hC₁ ((n + 1 : ℕ) : ℤ); rw [abs_of_nonneg (Int.natCast_nonneg _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hpow_le (n + 1) (Nat.le_succ n)) hC₁_nn)
  have hdrho_b : ‖fderiv ℝ aFun (t, ρ) (0, 1)‖ ≤ C₁ * (2⁻¹ : ℝ) ^ n := by
    have hr := hasDerivAt_spectralLaurentCoeff_rho hm t ρ (n + 1)
    rw [show (n + 1 : ℤ) - 1 = (n : ℤ) by omega, show (n + 1 : ℤ) + 1 = (n + 2 : ℤ) by omega] at hr
    rw [(hasDerivAt_prod_snd ha_diff).unique hr, norm_div, Complex.norm_ofNat]
    have h1 : ‖spectralLaurentCoeff (deriv m) t ρ n‖ ≤ C₁ * (2⁻¹ : ℝ) ^ n := by
      have h := hC₁ (n : ℤ); rw [abs_of_nonneg (Int.natCast_nonneg n)] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hpow_le n le_rfl) hC₁_nn)
    have h2 : ‖spectralLaurentCoeff (deriv m) t ρ (n + 2)‖ ≤ C₁ * (2⁻¹ : ℝ) ^ n := by
      have h := hC₁ ((n + 2 : ℕ) : ℤ); rw [abs_of_nonneg (Int.natCast_nonneg _)] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hpow_le (n + 2) (by omega)) hC₁_nn)
    calc ‖spectralLaurentCoeff (deriv m) t ρ n + spectralLaurentCoeff (deriv m) t ρ (n + 2)‖ / 2
        ≤ (‖spectralLaurentCoeff (deriv m) t ρ n‖ +
            ‖spectralLaurentCoeff (deriv m) t ρ (n + 2)‖) / 2 := by gcongr; exact norm_add_le _ _
      _ ≤ (C₁ * (2⁻¹ : ℝ) ^ n + C₁ * (2⁻¹ : ℝ) ^ n) / 2 := by gcongr
      _ = C₁ * (2⁻¹ : ℝ) ^ n := by ring
  have hfd_b : ‖fderiv ℝ aFun (t, ρ)‖ ≤ 2 * C₁ * (2⁻¹ : ℝ) ^ n :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      have hv1 : |v.1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_fst_le v
      have hv2 : |v.2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_snd_le v
      calc ‖fderiv ℝ aFun (t, ρ) v‖
          = ‖v.1 • fderiv ℝ aFun (t, ρ) (1, 0) + v.2 • fderiv ℝ aFun (t, ρ) (0, 1)‖ := by
            conv_lhs => rw [show v = v.1 • (1, 0) + v.2 • (0, 1) by ext <;> simp,
              map_add, map_smul, map_smul]
        _ ≤ |v.1| * ‖fderiv ℝ aFun (t, ρ) (1, 0)‖ + |v.2| * ‖fderiv ℝ aFun (t, ρ) (0, 1)‖ :=
          (norm_add_le _ _).trans_eq (by simp only [norm_smul, Real.norm_eq_abs])
        _ ≤ ‖v‖ * (C₁ * (2⁻¹ : ℝ) ^ n) + ‖v‖ * (C₁ * (2⁻¹ : ℝ) ^ n) := by gcongr
        _ = (2 * C₁ * (2⁻¹ : ℝ) ^ n) * ‖v‖ := by ring
  rw [hfd_u, norm_smul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
  calc 4 * ((n + 1 : ℕ) : ℝ) * ‖aFun (t, ρ)‖ * ‖fderiv ℝ aFun (t, ρ)‖
      ≤ 4 * ((n + 1 : ℕ) : ℝ) * (C₀ * (2⁻¹ : ℝ) ^ n) * (2 * C₁ * (2⁻¹ : ℝ) ^ n) := by gcongr
    _ = (8 * C₀ * C₁) * (((n + 1 : ℕ) : ℝ) * (2⁻¹ * 2⁻¹ : ℝ) ^ n) := by rw [mul_pow]; ring

private lemma summable_fderiv_spectralLaurentCoeff_sq {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    (t₀ ρ₀ : ℝ) : Summable (fun n : ℕ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦
      2 * ((n + 1 : ℕ) : ℂ) * spectralLaurentCoeff m q.1 q.2 (n + 1) ^ 2) (t₀, ρ₀)) := by
  obtain ⟨C₀, _, hC₀⟩ := exists_bound_norm_spectralLaurentCoeff_mul_pow hm t₀ ρ₀ (R := 2) two_pos
  obtain ⟨C₁, _, hC₁⟩ :=
    exists_bound_norm_spectralLaurentCoeff_mul_pow hm.deriv t₀ ρ₀ (R := 2) two_pos
  exact .of_norm_bounded ((summable_coe_add_one_mul_geom (q := 2⁻¹ * 2⁻¹) (by norm_num)
    (by norm_num)).mul_left (8 * C₀ * C₁)) fun n ↦ norm_fderiv_spectralLaurentCoeff_sq_le hm
      (hC₀ t₀ ρ₀ (mem_closedBall_self zero_le_one))
      (hC₁ t₀ ρ₀ (mem_closedBall_self zero_le_one)) n

private lemma exists_hasFDerivAt_spectralRecoveredGamma {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    (t₀ ρ₀ : ℝ) : HasFDerivAt (fun p : ℝ × ℝ ↦ spectralRecoveredGamma m p.1 p.2)
      (∑' n : ℕ, fderiv ℝ (fun q : ℝ × ℝ ↦
        2 * ((n + 1 : ℕ) : ℂ) * spectralLaurentCoeff m q.1 q.2 (n + 1) ^ 2) (t₀, ρ₀))
      (t₀, ρ₀) := by
  let u : ℕ → ℝ × ℝ → ℂ := fun n q ↦
    2 * ((n + 1 : ℕ) : ℂ) * spectralLaurentCoeff m q.1 q.2 (n + 1) ^ 2
  obtain ⟨C₀, _, hC₀⟩ := exists_bound_norm_spectralLaurentCoeff_mul_pow hm t₀ ρ₀ (R := 2) two_pos
  obtain ⟨C₁, _, hC₁⟩ :=
    exists_bound_norm_spectralLaurentCoeff_mul_pow hm.deriv t₀ ρ₀ (R := 2) two_pos
  have hs0 : Summable (fun n : ℕ ↦ u n (t₀, ρ₀)) := by
    have hser := hasLaurentSeriesOnAnnulus_comp_spectralParam hm t₀ ρ₀
    refine ((hser.hasSum_annularResidue_laurentNegPart_mul_deriv_laurentStrictPosPart_self
      one_pos ENNReal.ofReal_lt_top).summable.mul_left 2).congr fun n ↦ ?_
    dsimp [u]; rw [spectralLaurentCoeff_neg hm t₀ ρ₀ (n + 1)]; ring
  have htsum := hasFDerivAt_tsum_of_isPreconnected ((summable_coe_add_one_mul_geom
    (q := 2⁻¹ * 2⁻¹) (by norm_num) (by norm_num)).mul_left (8 * C₀ * C₁)) isOpen_ball
    (convex_ball (t₀, ρ₀) 1).isPreconnected
    (fun n q _ ↦ ((((contDiff_spectralLaurentCoeff hm (n + 1)).differentiable
      (by simp)).pow 2 |>.const_mul _) q).hasFDerivAt)
    (fun n q hq ↦ norm_fderiv_spectralLaurentCoeff_sq_le hm
      (hC₀ q.1 q.2 (ball_subset_closedBall hq)) (hC₁ q.1 q.2 (ball_subset_closedBall hq)) n)
    (mem_ball_self zero_lt_one) hs0 (mem_ball_self zero_lt_one)
  refine htsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
  dsimp only; rw [spectralRecoveredGamma_eq_tsum hm q.1 q.2, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by dsimp [u]; ring

private lemma deriv_spectralRecoveredPsi_rho_eq_neg_dt {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    (t ρ : ℝ) : deriv (fun r ↦ spectralRecoveredPsi m t r) ρ =
      -deriv (fun s ↦ spectralLaurentCoeff m s ρ 1) t := by
  have hr0 := two_mul_deriv_spectralLaurentCoeff_rho hm t ρ 0
  have hneg1 : (fun s ↦ spectralLaurentCoeff m s ρ (-1)) =
      fun s ↦ spectralLaurentCoeff m s ρ 1 := funext fun s ↦ spectralLaurentCoeff_neg hm s ρ 1
  rw [show (0 : ℤ) - 1 = -1 by rfl, show (0 : ℤ) + 1 = 1 by rfl, hneg1] at hr0
  change deriv (fun r ↦ spectralLaurentCoeff m t r 0) ρ = _
  exact mul_left_cancel₀ two_ne_zero (by rw [hr0]; ring)

private lemma summable_deriv_t_spectralLaurentCoeff_sq {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    (t ρ : ℝ) : Summable (fun k : ℕ ↦
      deriv (fun s ↦ spectralLaurentCoeff m s ρ (k : ℤ)) t *
        deriv (fun s ↦ spectralLaurentCoeff m s ρ ((k : ℤ) + 1)) t) ∧
      Summable (fun k : ℕ ↦ deriv (fun s ↦ spectralLaurentCoeff m s ρ (k : ℤ)) t ^ 2) := by
  obtain ⟨C₁, _, hC₁⟩ :=
    exists_bound_norm_spectralLaurentCoeff_mul_pow hm.deriv t ρ (R := 2) two_pos
  have hC₁_nn : 0 ≤ C₁ := by
    simpa using (norm_nonneg _).trans (hC₁ t ρ (mem_closedBall_self zero_le_one) 0)
  have hs_geom : Summable (fun k : ℕ ↦ C₁ ^ 2 * (2⁻¹ * 2⁻¹ : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hb : ∀ k : ℕ, ‖deriv (fun s ↦ spectralLaurentCoeff m s ρ (k : ℤ)) t‖ ≤ C₁ * (2⁻¹ : ℝ) ^ k :=
    fun k ↦ by
      rw [(hasDerivAt_spectralLaurentCoeff_t hm t ρ k).deriv, norm_neg]
      have h1 := hC₁ t ρ (mem_closedBall_self zero_le_one) (k : ℤ)
      rwa [abs_of_nonneg (Int.natCast_nonneg k), zpow_neg, zpow_natCast, ← inv_pow] at h1
  refine ⟨.of_norm_bounded hs_geom fun k ↦ ?_, .of_norm_bounded hs_geom fun k ↦ ?_⟩
  · rw [norm_mul, show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by omega]
    exact (mul_le_mul (hb k) (hb (k + 1)) (norm_nonneg _) (mul_nonneg hC₁_nn
      (pow_nonneg (by norm_num) _))).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)) hC₁_nn)
      (mul_nonneg hC₁_nn (pow_nonneg (by norm_num) _))).trans_eq (by rw [mul_pow]; ring))
  · rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) (hb k) 2).trans_eq
      (by rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, sq (2⁻¹ : ℝ)])

private lemma deriv_spectralRecoveredGamma_slice {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    (t ρ : ℝ) (v : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ ↦ spectralRecoveredGamma m p.1 p.2) (t, ρ) v =
      ∑' n : ℕ, 4 * ((n + 1 : ℕ) : ℂ) * spectralLaurentCoeff m t ρ (n + 1) *
        fderiv ℝ (fun q : ℝ × ℝ ↦ spectralLaurentCoeff m q.1 q.2 (n + 1)) (t, ρ) v := by
  rw [(exists_hasFDerivAt_spectralRecoveredGamma hm t ρ).fderiv,
    ← ContinuousLinearMap.apply_apply (𝕜 := ℝ) v, (ContinuousLinearMap.apply ℝ ℂ v).map_tsum
      (summable_fderiv_spectralLaurentCoeff_sq hm t ρ)]
  refine tsum_congr fun n ↦ ?_
  have ha :=
    ((contDiff_spectralLaurentCoeff hm (n + 1)).differentiable (by simp) (t, ρ)).hasFDerivAt
  rw [((ha.pow 2).const_mul (2 * ((n + 1 : ℕ) : ℂ))).fderiv]
  simp only [ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul]; ring

private lemma deriv_spectralRecoveredGamma_t_eq_sum {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    (t ρ : ℝ) : deriv (fun s ↦ spectralRecoveredGamma m s ρ) t =
      ∑' n : ℕ, 4 * ((n + 1 : ℕ) : ℂ) * spectralLaurentCoeff m t ρ (n + 1) *
        deriv (fun s ↦ spectralLaurentCoeff m s ρ (n + 1)) t := by
  rw [(hasDerivAt_prod_fst
    (exists_hasFDerivAt_spectralRecoveredGamma hm t ρ).differentiableAt).deriv,
    deriv_spectralRecoveredGamma_slice hm t ρ (1, 0)]
  exact tsum_congr fun n ↦ by
    have ha := (contDiff_spectralLaurentCoeff hm (n + 1)).differentiable (by simp) (t, ρ)
    rw [(hasDerivAt_prod_fst ha).deriv]

private lemma deriv_spectralRecoveredGamma_rho_eq_sum {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    (t ρ : ℝ) : deriv (fun r ↦ spectralRecoveredGamma m t r) ρ =
      ∑' n : ℕ, 4 * ((n + 1 : ℕ) : ℂ) * spectralLaurentCoeff m t ρ (n + 1) *
        deriv (fun r ↦ spectralLaurentCoeff m t r (n + 1)) ρ := by
  rw [(hasDerivAt_prod_snd
    (exists_hasFDerivAt_spectralRecoveredGamma hm t ρ).differentiableAt).deriv,
    deriv_spectralRecoveredGamma_slice hm t ρ (0, 1)]
  exact tsum_congr fun n ↦ by
    have ha := (contDiff_spectralLaurentCoeff hm (n + 1)).differentiable (by simp) (t, ρ)
    rw [(hasDerivAt_prod_snd ha).deriv]

/-- `t`-derivative PDE `∂_t γ = 2 * ρ * (∂_t ψ) * (∂_ρ ψ)` for any entire `m`. -/
theorem deriv_spectralRecoveredGamma_t {m : ℂ → ℂ} (hm : Differentiable ℂ m) (t ρ : ℝ) :
    deriv (fun s ↦ spectralRecoveredGamma m s ρ) t =
      2 * (ρ : ℂ) * deriv (fun s ↦ spectralRecoveredPsi m s ρ) t *
        deriv (fun r ↦ spectralRecoveredPsi m t r) ρ := by
  rw [deriv_spectralRecoveredGamma_t_eq_sum hm t ρ]
  let b : ℕ → ℂ := fun k ↦ deriv (fun s ↦ spectralLaurentCoeff m s ρ (k : ℤ)) t *
    deriv (fun s ↦ spectralLaurentCoeff m s ρ ((k : ℤ) + 1)) t
  have hb_sum := (summable_deriv_t_spectralLaurentCoeff_sq hm t ρ).1
  simp_rw [show ∀ n : ℕ, 4 * ((n + 1 : ℕ) : ℂ) * spectralLaurentCoeff m t ρ (n + 1) *
      deriv (fun s ↦ spectralLaurentCoeff m s ρ (n + 1)) t = 2 * (ρ : ℂ) * (b (n + 1) - b n) from
    fun n ↦ by
      have hrec := two_mul_int_mul_spectralLaurentCoeff hm t ρ ((n : ℤ) + 1)
      rw [show ((n : ℤ) + 1) - 1 = (n : ℤ) by omega] at hrec
      rw [show 4 * ((n + 1 : ℕ) : ℂ) * spectralLaurentCoeff m t ρ (n + 1) *
          deriv (fun s ↦ spectralLaurentCoeff m s ρ (n + 1)) t =
          2 * (2 * (((n : ℤ) + 1 : ℤ) : ℂ) * spectralLaurentCoeff m t ρ ((n : ℤ) + 1)) *
            deriv (fun s ↦ spectralLaurentCoeff m s ρ ((n : ℤ) + 1)) t from by push_cast; ring,
        hrec]; dsimp [b]; ring, tsum_mul_left]
  rw [((summable_nat_add_iff 1).2 hb_sum).tsum_sub hb_sum,
    show (∑' n : ℕ, b (n + 1)) - ∑' n : ℕ, b n = -b 0 by rw [hb_sum.tsum_eq_zero_add]; ring]
  dsimp [b]; rw [deriv_spectralRecoveredPsi_rho_eq_neg_dt hm t ρ]
  simp_rw [spectralRecoveredPsi_def]; norm_num; ring

/-- `ρ`-derivative PDE `∂_ρ γ = ρ * ((∂_t ψ)^2 + (∂_ρ ψ)^2)` for any entire `m`. -/
theorem deriv_spectralRecoveredGamma_rho {m : ℂ → ℂ} (hm : Differentiable ℂ m) (t ρ : ℝ) :
    deriv (fun r ↦ spectralRecoveredGamma m t r) ρ =
      (ρ : ℂ) * (deriv (fun s ↦ spectralRecoveredPsi m s ρ) t ^ 2 +
        deriv (fun r ↦ spectralRecoveredPsi m t r) ρ ^ 2) := by
  rw [deriv_spectralRecoveredGamma_rho_eq_sum hm t ρ]
  let c : ℕ → ℂ := fun k ↦ deriv (fun s ↦ spectralLaurentCoeff m s ρ (k : ℤ)) t ^ 2
  have hc_sum := (summable_deriv_t_spectralLaurentCoeff_sq hm t ρ).2
  simp_rw [show ∀ n : ℕ, 4 * ((n + 1 : ℕ) : ℂ) * spectralLaurentCoeff m t ρ (n + 1) *
      deriv (fun r ↦ spectralLaurentCoeff m t r (n + 1)) ρ = (ρ : ℂ) * (c n - c (n + 2)) from
    fun n ↦ by
      have hrec1 := two_mul_deriv_spectralLaurentCoeff_rho hm t ρ ((n : ℤ) + 1)
      have hrec2 := two_mul_int_mul_spectralLaurentCoeff hm t ρ ((n : ℤ) + 1)
      rw [show ((n : ℤ) + 1) - 1 = (n : ℤ) by omega,
        show ((n : ℤ) + 1) + 1 = ((n + 2 : ℕ) : ℤ) by omega] at hrec1 hrec2
      rw [show 4 * ((n + 1 : ℕ) : ℂ) * spectralLaurentCoeff m t ρ (n + 1) *
          deriv (fun r ↦ spectralLaurentCoeff m t r (n + 1)) ρ =
          (2 * (((n : ℤ) + 1 : ℤ) : ℂ) * spectralLaurentCoeff m t ρ ((n : ℤ) + 1)) *
            (2 * deriv (fun r ↦ spectralLaurentCoeff m t r ((n : ℤ) + 1)) ρ) from by
          push_cast; ring, hrec2, hrec1]; dsimp [c]; ring, tsum_mul_left]
  rw [hc_sum.tsum_sub ((summable_nat_add_iff 2).2 hc_sum),
    show (∑' n : ℕ, c n) - ∑' n : ℕ, c (n + 2) = c 0 + c 1 by
      rw [hc_sum.tsum_eq_zero_add, ((summable_nat_add_iff 1).2 hc_sum).tsum_eq_zero_add]; ring]
  dsimp [c]; rw [deriv_spectralRecoveredPsi_rho_eq_neg_dt hm t ρ]
  simp_rw [spectralRecoveredPsi_def]; norm_num

/-- `C^∞` smoothness of `γ(t, ρ)` on `ℝ × ℝ`, bootstrapped from its `C^∞` partial derivatives. -/
theorem contDiff_spectralRecoveredGamma {m : ℂ → ℂ} (hm : Differentiable ℂ m) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ spectralRecoveredGamma m p.1 p.2) := by
  have hdiff : Differentiable ℝ (fun p : ℝ × ℝ ↦ spectralRecoveredGamma m p.1 p.2) := fun p ↦
    (exists_hasFDerivAt_spectralRecoveredGamma hm p.1 p.2).differentiableAt
  have hpsi := contDiff_spectralRecoveredPsi hm
  have hpsi_t : ContDiff ℝ ∞
      (fun p : ℝ × ℝ ↦ deriv (fun s ↦ spectralRecoveredPsi m s p.2) p.1) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ spectralRecoveredPsi m s p.2) p.1) =
        fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ spectralRecoveredPsi m q.1 q.2) p (1, 0) from
      funext fun p ↦ (hasDerivAt_prod_fst (hpsi.differentiable (by simp) p)).deriv]
    exact (contDiff_infty_iff_fderiv.1 hpsi).2.clm_apply contDiff_const
  have hpsi_rho : ContDiff ℝ ∞
      (fun p : ℝ × ℝ ↦ deriv (fun r ↦ spectralRecoveredPsi m p.1 r) p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun r ↦ spectralRecoveredPsi m p.1 r) p.2) =
        fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ spectralRecoveredPsi m q.1 q.2) p (0, 1) from
      funext fun p ↦ (hasDerivAt_prod_snd (hpsi.differentiable (by simp) p)).deriv]
    exact (contDiff_infty_iff_fderiv.1 hpsi).2.clm_apply contDiff_const
  have hfderiv_eq : fderiv ℝ (fun p : ℝ × ℝ ↦ spectralRecoveredGamma m p.1 p.2) =
      fun p : ℝ × ℝ ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (2 * (p.2 : ℂ) *
          deriv (fun s ↦ spectralRecoveredPsi m s p.2) p.1 *
          deriv (fun r ↦ spectralRecoveredPsi m p.1 r) p.2) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((p.2 : ℂ) *
          (deriv (fun s ↦ spectralRecoveredPsi m s p.2) p.1 ^ 2 +
            deriv (fun r ↦ spectralRecoveredPsi m p.1 r) p.2 ^ 2)) := by
    funext ⟨t, ρ⟩; refine ContinuousLinearMap.ext fun v ↦ ?_
    conv_lhs => rw [show v = v.1 • (1, 0) + v.2 • (0, 1) by ext <;> simp, map_add, map_smul,
      map_smul, ← (hasDerivAt_prod_fst (hdiff (t, ρ))).deriv,
      ← (hasDerivAt_prod_snd (hdiff (t, ρ))).deriv, deriv_spectralRecoveredGamma_t hm t ρ,
      deriv_spectralRecoveredGamma_rho hm t ρ]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  rw [contDiff_infty_iff_fderiv]; refine ⟨hdiff, ?_⟩; rw [hfderiv_eq]
  have hrho_c : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact (contDiff_const.smulRight
    ((((contDiff_const (c := (2 : ℂ))).mul hrho_c).mul hpsi_t).mul hpsi_rho)).add
    (contDiff_const.smulRight (hrho_c.mul ((hpsi_t.pow 2).add (hpsi_rho.pow 2))))

/-- Reality of `ψ`: when `m` is real-valued on `ℝ`, `(spectralRecoveredPsi m t ρ).im = 0`. -/
theorem spectralRecoveredPsi_im_eq_zero {m : ℂ → ℂ} (hm : Continuous fun x : ℝ ↦ m x)
    (hm_real : ∀ x : ℝ, (m x).im = 0) (t ρ : ℝ) : (spectralRecoveredPsi m t ρ).im = 0 :=
  spectralLaurentCoeff_im_eq_zero hm hm_real t ρ 0

/-- Reality of `γ`: when `m` is real-valued on `ℝ`, `(spectralRecoveredGamma m t ρ).im = 0`. -/
theorem spectralRecoveredGamma_im_eq_zero {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    (hm_real : ∀ x : ℝ, (m x).im = 0) (t ρ : ℝ) : (spectralRecoveredGamma m t ρ).im = 0 := by
  rw [spectralRecoveredGamma_eq_tsum hm]
  have hs : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * spectralLaurentCoeff m t ρ (n + 1) ^ 2) :=
    ((hasLaurentSeriesOnAnnulus_comp_spectralParam hm t
      ρ).hasSum_annularResidue_laurentNegPart_mul_deriv_laurentStrictPosPart_self one_pos
      ENNReal.ofReal_lt_top).summable.congr fun n ↦ by
        rw [spectralLaurentCoeff_neg hm t ρ (n + 1), mul_assoc, ← sq]
  have him := Complex.imCLM.map_tsum hs; simp only [Complex.imCLM_apply] at him
  have hterm : ∀ n : ℕ, (((n + 1 : ℕ) : ℂ) * spectralLaurentCoeff m t ρ (n + 1) ^ 2).im = 0 :=
    fun n ↦ by
      have him_a := spectralLaurentCoeff_im_eq_zero (hm.continuous.comp Complex.continuous_ofReal)
        hm_real t ρ (n + 1)
      simp [sq, Complex.mul_im, him_a]
  rw [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, him]
  simp_rw [hterm, tsum_zero, mul_zero]

private lemma deriv_re_eq_re_deriv {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    deriv (fun y ↦ (f y).re) x = (deriv f x).re :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).deriv

private lemma deriv_im_eq_zero {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (him : ∀ y, (f y).im = 0) : (deriv f x).im = 0 := by
  simpa [Function.comp_def, show (fun y ↦ (f y).im) = 0 from funext him] using
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).deriv.symm

private lemma iteratedDeriv_two_re_eq {f : ℝ → ℂ} {x : ℝ} (hf : ContDiff ℝ 2 f) :
    iteratedDeriv 2 (fun y ↦ (f y).re) x = (iteratedDeriv 2 f x).re := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun z ↦ (f z).re) = fun y ↦ (deriv f y).re from
      funext fun y ↦ deriv_re_eq_re_deriv (hf.differentiable (by simp) y)]
  exact deriv_re_eq_re_deriv
    ((((contDiff_succ_iff_fderiv (n := (1 : ℕ))).1 hf).2.2.clm_apply
      contDiff_const).differentiable (by simp) x)

/-- **Universal real PDE recovery theorem**: for any entire function `m : ℂ → ℂ` mapping `ℝ` into
`ℝ`, the recovered real fields `ψ_ℝ(t, ρ) = (spectralRecoveredPsi m t ρ).re` and
`γ_ℝ(t, ρ) = (spectralRecoveredGamma m t ρ).re` are `C^∞` on `ℝ × ℝ`, satisfy vanishing imaginary
part identically, attain boundary values `ψ_ℝ(t, 0) = (m (-t)).re` and `γ_ℝ(t, 0) = 0`, and solve
the cylindrical wave and gradient PDEs. -/
theorem spectralRecovery_real_pde {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    (hm_real : ∀ x : ℝ, (m x).im = 0) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (spectralRecoveredPsi m p.1 p.2).re) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (spectralRecoveredGamma m p.1 p.2).re) ∧
      (∀ t ρ : ℝ, (spectralRecoveredPsi m t ρ).im = 0 ∧ (spectralRecoveredGamma m t ρ).im = 0) ∧
      (∀ t : ℝ, (spectralRecoveredPsi m t 0).re = (m (-t)).re ∧
        (spectralRecoveredGamma m t 0).re = 0) ∧
      (∀ t ρ : ℝ, ρ ≠ 0 →
        iteratedDeriv 2 (fun s ↦ (spectralRecoveredPsi m s ρ).re) t -
          iteratedDeriv 2 (fun r ↦ (spectralRecoveredPsi m t r).re) ρ -
          ρ⁻¹ * deriv (fun r ↦ (spectralRecoveredPsi m t r).re) ρ = 0) ∧
      (∀ t ρ : ℝ,
        deriv (fun s ↦ (spectralRecoveredGamma m s ρ).re) t =
          2 * ρ * deriv (fun s ↦ (spectralRecoveredPsi m s ρ).re) t *
            deriv (fun r ↦ (spectralRecoveredPsi m t r).re) ρ ∧
        deriv (fun r ↦ (spectralRecoveredGamma m t r).re) ρ =
          ρ * (deriv (fun s ↦ (spectralRecoveredPsi m s ρ).re) t ^ 2 +
            deriv (fun r ↦ (spectralRecoveredPsi m t r).re) ρ ^ 2)) := by
  have hm_cont : Continuous fun x : ℝ ↦ m x := hm.continuous.comp Complex.continuous_ofReal
  have hpsi_c := contDiff_spectralRecoveredPsi hm; have hgam_c := contDiff_spectralRecoveredGamma hm
  refine ⟨Complex.reCLM.contDiff.comp hpsi_c, Complex.reCLM.contDiff.comp hgam_c,
    fun t ρ ↦ ⟨spectralRecoveredPsi_im_eq_zero hm_cont hm_real t ρ,
      spectralRecoveredGamma_im_eq_zero hm hm_real t ρ⟩,
    fun t ↦ ⟨by simp, by simp⟩, fun t ρ hρ ↦ ?_, fun t ρ ↦ ?_⟩
  · have hpsi_t2 : ContDiff ℝ 2 (fun s ↦ spectralRecoveredPsi m s ρ) :=
      (hpsi_c.comp (contDiff_id.prodMk (contDiff_const (c := ρ)))).of_le (by norm_num)
    have hpsi_r2 : ContDiff ℝ 2 (fun r ↦ spectralRecoveredPsi m t r) :=
      (hpsi_c.comp ((contDiff_const (c := t)).prodMk contDiff_id)).of_le (by norm_num)
    rw [iteratedDeriv_two_re_eq hpsi_t2, iteratedDeriv_two_re_eq hpsi_r2,
      deriv_re_eq_re_deriv (hpsi_r2.differentiable (by simp) ρ)]
    simpa [Complex.sub_re, Complex.mul_re] using
      congrArg Complex.re (wave_spectralRecoveredPsi hm hρ (t := t))
  · have hd_fst : ∀ {f : ℝ × ℝ → ℂ}, ContDiff ℝ ∞ f → DifferentiableAt ℝ (fun s ↦ f (s, ρ)) t :=
      fun hf ↦ by simpa [Function.comp_def] using
        ((hf.comp (contDiff_id.prodMk (contDiff_const (c := ρ)))).differentiable (by simp) t)
    have hd_snd : ∀ {f : ℝ × ℝ → ℂ}, ContDiff ℝ ∞ f → DifferentiableAt ℝ (fun r ↦ f (t, r)) ρ :=
      fun hf ↦ by simpa [Function.comp_def] using
        ((hf.comp ((contDiff_const (c := t)).prodMk contDiff_id)).differentiable (by simp) ρ)
    have him_t := deriv_im_eq_zero (hd_fst hpsi_c)
      (fun s ↦ spectralRecoveredPsi_im_eq_zero hm_cont hm_real s ρ)
    have him_r := deriv_im_eq_zero (hd_snd hpsi_c)
      (fun r ↦ spectralRecoveredPsi_im_eq_zero hm_cont hm_real t r)
    rw [deriv_re_eq_re_deriv (hd_fst hgam_c), deriv_re_eq_re_deriv (hd_snd hgam_c),
      deriv_re_eq_re_deriv (hd_fst hpsi_c), deriv_re_eq_re_deriv (hd_snd hpsi_c)]
    exact ⟨by simpa [Complex.mul_re, him_t, him_r] using
        congrArg Complex.re (deriv_spectralRecoveredGamma_t hm t ρ),
      by simpa [Complex.mul_re, sq, him_t, him_r] using
        congrArg Complex.re (deriv_spectralRecoveredGamma_rho hm t ρ)⟩

/-- Non-vacuity quadratic witness: for `m(τ) = τ ^ 2`, the recovered fields equal
`ψ(t, ρ) = t ^ 2 + ρ ^ 2 / 2` and `γ(t, ρ) = 2 * ρ ^ 2 * t ^ 2 + ρ ^ 4 / 4`. -/
theorem spectralRecovery_sq_witness (t ρ : ℝ) :
    spectralRecoveredPsi (fun τ : ℂ ↦ τ ^ 2) t ρ = ((t ^ 2 + ρ ^ 2 / 2 : ℝ) : ℂ) ∧
      spectralRecoveredGamma (fun τ : ℂ ↦ τ ^ 2) t ρ =
        ((2 * ρ ^ 2 * t ^ 2 + ρ ^ 4 / 4 : ℝ) : ℂ) := by
  let a : ℤ → ℂ := fun n ↦ if n = 2 then ((ρ ^ 2 / 4 : ℝ) : ℂ) else if n = 1 then
    ((-ρ * t : ℝ) : ℂ) else if n = 0 then ((t ^ 2 + ρ ^ 2 / 2 : ℝ) : ℂ) else if n = -1 then
    ((-ρ * t : ℝ) : ℂ) else if n = -2 then ((ρ ^ 2 / 4 : ℝ) : ℂ) else 0
  have ha_eq : ∀ ζ : ℂ, ζ ≠ 0 →
      (spectralParam t ρ ζ) ^ 2 = ∑ n ∈ ({-2, -1, 0, 1, 2} : Finset ℤ), ζ ^ n * a n := fun ζ hζ ↦ by
    rw [spectralParam_def, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp [a]; norm_num; field_simp [hζ]; ring
  have hser : HasLaurentSeriesOnAnnulus (fun ζ ↦ (spectralParam t ρ ζ) ^ 2) a 0 0 ⊤ :=
    ⟨le_rfl, by simp, fun {ζ} hζ ↦ by
      have hζ0 : ζ ≠ 0 := by simpa using hζ.2
      have hsum5 : HasSum (fun n : ℤ ↦ (if n = -2 then ζ ^ (-2 : ℤ) * a (-2) else 0) +
          (if n = -1 then ζ ^ (-1 : ℤ) * a (-1) else 0) + (if n = 0 then ζ ^ (0 : ℤ) * a 0 else 0) +
          (if n = 1 then ζ ^ (1 : ℤ) * a 1 else 0) + (if n = 2 then ζ ^ (2 : ℤ) * a 2 else 0))
          ((spectralParam t ρ ζ) ^ 2) := by
        rw [ha_eq ζ hζ0, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        simpa only [add_assoc] using (((((hasSum_ite_eq (-2 : ℤ) (ζ ^ (-2 : ℤ) * a (-2))).add
          (hasSum_ite_eq (-1 : ℤ) (ζ ^ (-1 : ℤ) * a (-1)))).add (hasSum_ite_eq (0 : ℤ)
          (ζ ^ (0 : ℤ) * a 0))).add (hasSum_ite_eq (1 : ℤ) (ζ ^ (1 : ℤ) * a 1))).add
          (hasSum_ite_eq (2 : ℤ) (ζ ^ (2 : ℤ) * a 2)))
      refine hsum5.congr_fun fun n ↦ ?_
      by_cases h1 : n = -2 <;> by_cases h2 : n = -1 <;> by_cases h3 : n = 0 <;>
        by_cases h4 : n = 1 <;> by_cases h5 : n = 2 <;> simp [a, h1, h2, h3, h4, h5]⟩
  have hm_diff : Differentiable ℂ (fun τ : ℂ ↦ τ ^ 2) := differentiable_id.pow 2
  have hcoeff := (hasLaurentSeriesOnAnnulus_comp_spectralParam hm_diff t ρ).coeff_unique hser
  refine ⟨by rw [spectralRecoveredPsi_def, hcoeff]; simp [a], ?_⟩
  rw [spectralRecoveredGamma_eq_tsum hm_diff, hcoeff, tsum_eq_sum (s := Finset.range 2)]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, a]; norm_num; ring
  · intro n hn
    have hge : 2 ≤ n := by simp only [Finset.mem_range, not_lt] at hn; omega
    rw [show a ((n : ℤ) + 1) = 0 by dsimp [a]; simp [show (n : ℤ) + 1 ≠ 2 by omega,
      show (n : ℤ) + 1 ≠ 1 by omega, show (n : ℤ) + 1 ≠ 0 by omega,
      show (n : ℤ) + 1 ≠ -1 by omega, show (n : ℤ) + 1 ≠ -2 by omega],
      zero_pow two_ne_zero, mul_zero]

end PDERecovery

end Papers.arxiv_2106_13252
