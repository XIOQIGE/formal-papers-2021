module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Gatto, "Information theoretic
   results for stationary time series and the Gaussian-generalized von Mises time series",
   arXiv:2101.08529, https://arxiv.org/abs/2101.08529. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Ratio
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2101_08529.Defs
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Papers.arxiv_2101_08529.Gvm2Series

/-!
# Estimation of the `GvM_k` Spectral Distribution

Formalization of Section 3.2 of Riccardo Gatto, *Information theoretic results for stationary time
series and the Gaussian-generalized von Mises time series* (`arXiv:2101.08529`,
`arxiv.tex:1175-1297`), using standard Lean axioms:

- Periodogram `Λ_n(j)`: representation as `n⁻¹ ‖∑ (X_t - M_n) e^{-i 2π j t / n}‖²`, hence real
  and nonnegative.
- Burg's entropy `B(f_σ)` and its exact identity `(e85)` relating `B(f_σ)` to the reversed
  Kullback-Leibler divergence `I(u_σ | f_σ)` and `I(u_1 | f_1)` via `InformationTheory.klDiv`.
- Exact rotation-matrix formula for the `GvM_k` autocovariance vector and trigonometric
  method-of-moments estimating equations `(e163)`.
- Example `vM` spectrum (`k = 1`, eq. `e185`) with Amos monotonicity, positive derivative, limits,
  and unique invertibility of `A_1^{(1)}` via `Real.besselIRatio`.
- Example `GvM_2` spectrum (`k = 2`): axial symmetry characterization (`δ_1 = 0 ∨ δ_1 = π / 2`),
  vanishing of `B_r^{(2)}`, and simplified symmetric estimating equations.
-/

public section

namespace Papers.arxiv_2101_08529

open MeasureTheory Real Set Filter Topology
open scoped BigOperators ComplexConjugate ENNReal NNReal Matrix

/-- The periodogram `Λ_n(j)` (`arxiv.tex:1184-1189`). -/
noncomputable def periodogram {n : ℕ} (X : Fin n → ℂ) (j : ℤ) : ℂ :=
  ∑ r ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ),
    sampleACVF X r * Complex.exp (-(2 * π * (j : ℂ) * (r : ℂ) / (n : ℂ)) * Complex.I)

/-- Unfolding lemma for `periodogram`. -/
theorem periodogram_def {n : ℕ} (X : Fin n → ℂ) (j : ℤ) :
    periodogram X j =
      ∑ r ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ),
        sampleACVF X r * Complex.exp (-(2 * π * (j : ℂ) * (r : ℂ) / (n : ℂ)) * Complex.I) := by
  rfl

/-- The periodogram equals `n⁻¹ ‖∑_{t} (X_t - M_n) e^{-i 2π j t / n}‖²` (hence is real and
nonnegative). -/
theorem periodogram_eq_norm_sq {n : ℕ} (X : Fin n → ℂ) (j : ℤ) :
    periodogram X j =
      (((n : ℝ)⁻¹ *
        ‖∑ t : Fin n, (X t - sampleMean X) *
          Complex.exp (-(2 * π * (j : ℂ) * (t : ℂ) / (n : ℂ)) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
  rw [periodogram_def]
  set y : ℤ → ℂ := fun t =>
    if h : 0 ≤ t ∧ t < n then X ⟨t.toNat, by omega⟩ - sampleMean X else 0
  set ω : ℤ → ℂ := fun k =>
    Complex.exp (-(2 * π * (j : ℂ) * (k : ℂ) / (n : ℂ)) * Complex.I)
  have hω_nat : ∀ t : Fin n,
      Complex.exp (-(2 * π * (j : ℂ) * (t : ℂ) / (n : ℂ)) * Complex.I) = ω (t : ℤ) := fun t => by
    simp [ω]
  have hω_sub : ∀ a b : ℤ, ω (a - b) = ω a * conj (ω b) := by
    intro a b
    dsimp only [ω]
    rw [← Complex.exp_conj]
    have hconj : conj (-(2 * (π : ℂ) * (j : ℂ) * (b : ℂ) / (n : ℂ)) * Complex.I) =
        (2 * (π : ℂ) * (j : ℂ) * (b : ℂ) / (n : ℂ)) * Complex.I := by
      simp [map_mul, map_div₀, map_neg, map_ofNat]
    rw [hconj, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hrhs :
      (((n : ℝ)⁻¹ * ‖∑ t : Fin n, (X t - sampleMean X) * ω (t : ℤ)‖ ^ 2 : ℝ) : ℂ) =
        ((n : ℝ)⁻¹ : ℂ) *
          ∑ t : Fin n, ∑ s : Fin n,
            (X t - sampleMean X) * conj (X s - sampleMean X) * ω ((t : ℤ) - (s : ℤ)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_inv]
    congr 1
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, hω_sub]
    ring
  simp_rw [hω_nat]
  rw [hrhs]
  have hlhs :
      (∑ r ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ), sampleACVF X r * ω r) =
        ((n : ℝ)⁻¹ : ℂ) *
          ∑ r ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ),
            ∑ s : Fin n, y ((s : ℤ) + r) * conj (y (s : ℤ)) * ω r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sampleACVF_def, mul_assoc, Finset.sum_mul]
  change (∑ r ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ), sampleACVF X r * ω r) = _
  rw [hlhs]
  congr 1
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs_mem : 0 ≤ (s : ℤ) ∧ (s : ℤ) < n := ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 s.isLt⟩
  have hys : y (s : ℤ) = X s - sampleMean X := by
    simp only [y, hs_mem, and_self, ↓reduceDIte]
    congr 1
  rw [← Finset.sum_subset (s₁ := Finset.Icc (-(s : ℤ)) ((n : ℤ) - 1 - (s : ℤ)))]
  · refine Finset.sum_nbij (fun t : Fin n => (t : ℤ) - (s : ℤ)) ?_ ?_ ?_ ?_
    · intro t _
      rw [Finset.mem_Icc]
      have ht := t.isLt
      have hs := s.isLt
      omega
    · intro a _ b _ h
      dsimp only at h
      exact Fin.ext (by omega)
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_Icc] at hr
      refine ⟨⟨((s : ℤ) + r).toNat, by omega⟩, Finset.mem_coe.2 (Finset.mem_univ _), ?_⟩
      dsimp only
      omega
    · intro t _
      have ht_mem : 0 ≤ (s : ℤ) + ((t : ℤ) - (s : ℤ)) ∧
          (s : ℤ) + ((t : ℤ) - (s : ℤ)) < n := by
        have ht := t.isLt
        omega
      rw [hys]
      simp only [y, ht_mem, and_self, ↓reduceDIte]
      have hidx : (⟨((s : ℤ) + ((t : ℤ) - (s : ℤ))).toNat, by omega⟩ : Fin n) = t := by
        ext; dsimp; omega
      rw [hidx]
  · intro r hr
    rw [Finset.mem_Icc] at hr ⊢
    have hs := s.isLt
    omega
  · intro r _ hr
    rw [Finset.mem_Icc] at hr
    have hnot : ¬ (0 ≤ (s : ℤ) + r ∧ (s : ℤ) + r < n) := by omega
    simp [y, hnot]

/-- The periodogram is real-valued. -/
theorem periodogram_im_eq_zero {n : ℕ} (X : Fin n → ℂ) (j : ℤ) :
    (periodogram X j).im = 0 := by
  rw [periodogram_eq_norm_sq, Complex.ofReal_im]

/-- The periodogram is nonnegative. -/
theorem periodogram_re_nonneg {n : ℕ} (X : Fin n → ℂ) (j : ℤ) :
    0 ≤ (periodogram X j).re := by
  rw [periodogram_eq_norm_sq, Complex.ofReal_re]
  positivity

/-- Burg's spectral entropy `B(f) = ∫_{-π}^π log(f(θ)) dθ` (`arxiv.tex:1197`). -/
noncomputable def burgEntropy (f : ℝ → ℝ) : ℝ :=
  ∫ θ in -π..π, Real.log (f θ)

/-- Unfolding lemma for `burgEntropy`. -/
theorem burgEntropy_def (f : ℝ → ℝ) :
    burgEntropy f = ∫ θ in -π..π, Real.log (f θ) := by
  rfl

/-- Burg's entropy identity `(e85)` (`arxiv.tex:1201-1206`): relating `B(f_σ)` to the reversed
Kullback-Leibler divergence `I(u_σ | f_σ)` and its normalized form `I(u_1 | f_1)`. -/
theorem burgEntropy_eq_kl {σ : ℝ} {f : ℝ → ℝ} (hf : IsSpectralDensity σ f)
    (hf_pos : ∀ θ, 0 < f θ)
    (hf_log : IntegrableOn (fun θ => Real.log (f θ)) (Ioc (-π) π) volume) :
    spectralKL (uniformSpectralDensity σ) f ≠ ⊤ ∧
      burgEntropy f =
        2 * π * (Real.log (σ ^ 2 / (2 * π)) -
          (σ ^ 2)⁻¹ * (spectralKL (uniformSpectralDensity σ) f).toReal) ∧
      burgEntropy f =
        2 * π * (Real.log (σ ^ 2 / (2 * π)) -
          (spectralKL (uniformSpectralDensity 1) (fun θ => (σ ^ 2)⁻¹ * f θ)).toReal) := by
  have hσ : 0 < σ := hf.sigma_pos
  have hu : IsSpectralDensity σ (uniformSpectralDensity σ) := isSpectralDensity_uniform hσ
  have : IsFiniteMeasure (spectralMeasure (uniformSpectralDensity σ)) :=
    isFiniteMeasure_spectralMeasure hu
  have : IsFiniteMeasure (spectralMeasure f) := isFiniteMeasure_spectralMeasure hf
  have : IsFiniteMeasure (spectralMeasure (uniformSpectralDensity 1)) :=
    isFiniteMeasure_spectralMeasure (isSpectralDensity_uniform zero_lt_one)
  have : IsFiniteMeasure (spectralMeasure (fun θ => (σ ^ 2)⁻¹ * f θ)) :=
    isFiniteMeasure_spectralMeasure hf.normalize
  set μLeb : Measure ℝ := volume.restrict (Ioc (-π) π)
  have : IsFiniteMeasure μLeb := ⟨by
    simp only [μLeb, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  set c : ℝ := σ ^ 2 / (2 * π)
  have hc_pos : 0 < c := by positivity
  have hμ_eq : spectralMeasure (uniformSpectralDensity σ) = ENNReal.ofReal c • μLeb := by
    ext s hs
    rw [spectralMeasure_def, smul_apply, smul_eq_mul, withDensity_apply _ hs]
    simp only [uniformSpectralDensity_apply, lintegral_const, Measure.restrict_apply_univ]
    rw [mul_comm]
  have hν_eq : spectralMeasure f = μLeb.withDensity (fun θ => ENNReal.ofReal (f θ)) :=
    spectralMeasure_def f
  have hμ_ac_m : spectralMeasure (uniformSpectralDensity σ) ≪ μLeb := by
    rw [spectralMeasure_def]
    exact withDensity_absolutelyContinuous _ _
  have hm_ac_ν : μLeb ≪ spectralMeasure f := by
    rw [hν_eq]
    exact withDensity_absolutelyContinuous'
      (ENNReal.measurable_ofReal.comp hf.measurable).aemeasurable
      (Filter.Eventually.of_forall fun θ => ne_of_gt (ENNReal.ofReal_pos.2 (hf_pos θ)))
  have hμ_ac_ν : spectralMeasure (uniformSpectralDensity σ) ≪ spectralMeasure f :=
    hμ_ac_m.trans hm_ac_ν
  have hrn : (spectralMeasure (uniformSpectralDensity σ)).rnDeriv (spectralMeasure f) =ᵐ[μLeb]
      fun θ => ENNReal.ofReal (c / f θ) := by
    have h1 : (μLeb.withDensity (fun _ => ENNReal.ofReal c)).rnDeriv (spectralMeasure f) =ᵐ[μLeb]
        fun θ => ENNReal.ofReal c * μLeb.rnDeriv (spectralMeasure f) θ := by
      have h := Measure.rnDeriv_withDensity_left (μ := μLeb) (ν := spectralMeasure f)
        (f := fun _ => ENNReal.ofReal c) measurable_const.aemeasurable
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)
      exact hm_ac_ν.ae_eq h
    have h2 : μLeb.rnDeriv (μLeb.withDensity (fun θ => ENNReal.ofReal (f θ))) =ᵐ[μLeb]
        fun θ => (ENNReal.ofReal (f θ))⁻¹ * μLeb.rnDeriv μLeb θ :=
      Measure.rnDeriv_withDensity_right μLeb μLeb
        (ENNReal.measurable_ofReal.comp hf.measurable).aemeasurable
        (Filter.Eventually.of_forall fun θ => ne_of_gt (ENNReal.ofReal_pos.2 (hf_pos θ)))
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)
    have h3 : μLeb.rnDeriv μLeb =ᵐ[μLeb] 1 := Measure.rnDeriv_self μLeb
    rw [spectralMeasure_def]
    simp only [uniformSpectralDensity_apply]
    change (μLeb.withDensity (fun _ => ENNReal.ofReal c)).rnDeriv (spectralMeasure f) =ᵐ[μLeb] _
    filter_upwards [h1, h2, h3] with θ h1θ h2θ h3θ
    rw [h1θ, hν_eq, h2θ, h3θ, Pi.one_apply, mul_one, ← div_eq_mul_inv,
      ENNReal.ofReal_div_of_pos (hf_pos θ)]
  have hllr : llr (spectralMeasure (uniformSpectralDensity σ)) (spectralMeasure f) =ᵐ[μLeb]
      fun θ => Real.log c - Real.log (f θ) := by
    filter_upwards [hrn] with θ hθ
    rw [llr_def]
    dsimp only
    rw [hθ, ENNReal.toReal_ofReal (div_nonneg (le_of_lt hc_pos) (le_of_lt (hf_pos θ))),
      Real.log_div (ne_of_gt hc_pos) (ne_of_gt (hf_pos θ))]
  have hllr_int_m : Integrable
      (llr (spectralMeasure (uniformSpectralDensity σ)) (spectralMeasure f)) μLeb :=
    ((integrable_const (Real.log c)).sub hf_log).congr hllr.symm
  have hllr_int_μ : Integrable
      (llr (spectralMeasure (uniformSpectralDensity σ)) (spectralMeasure f))
      (spectralMeasure (uniformSpectralDensity σ)) := by
    nth_rw 2 [hμ_eq]
    exact hllr_int_m.smul_measure ENNReal.ofReal_ne_top
  have hne_top : spectralKL (uniformSpectralDensity σ) f ≠ ⊤ := by
    rw [spectralKL_def]
    exact InformationTheory.klDiv_ne_top hμ_ac_ν hllr_int_μ
  have htoReal : (spectralKL (uniformSpectralDensity σ) f).toReal =
      c * (2 * π * Real.log c - burgEntropy f) := by
    rw [spectralKL_def, InformationTheory.toReal_klDiv_of_measure_eq hμ_ac_ν
      (by rw [spectralMeasure_univ hu, spectralMeasure_univ hf])]
    nth_rw 1 [hμ_eq]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (le_of_lt hc_pos), smul_eq_mul]
    congr 1
    rw [integral_congr_ae hllr, integral_sub (integrable_const _) hf_log, setIntegral_const,
      Measure.real_def, Real.volume_Ioc, sub_neg_eq_add, ← two_mul,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * π), smul_eq_mul, burgEntropy_def,
      intervalIntegral.integral_of_le (by linarith [pi_pos])]
  have heq1 : burgEntropy f =
      2 * π * (Real.log (σ ^ 2 / (2 * π)) -
        (σ ^ 2)⁻¹ * (spectralKL (uniformSpectralDensity σ) f).toReal) := by
    rw [htoReal]
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hσ)
    have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
    dsimp only [c]
    field_simp [hσ2, h2pi]
    ring
  have hkl_scale : (σ ^ 2)⁻¹ * (spectralKL (uniformSpectralDensity σ) f).toReal =
      (spectralKL (uniformSpectralDensity 1) (fun θ => (σ ^ 2)⁻¹ * f θ)).toReal := by
    have hu_sc : spectralMeasure (uniformSpectralDensity σ) =
        ENNReal.ofReal (σ ^ 2) • spectralMeasure (uniformSpectralDensity 1) := by
      have heq : uniformSpectralDensity σ = fun θ => σ ^ 2 * uniformSpectralDensity 1 θ :=
        funext fun θ => uniformSpectralDensity_scale σ θ
      rw [heq, spectralMeasure_smul (sq_nonneg σ)]
    have hf_sc : spectralMeasure f =
        ENNReal.ofReal (σ ^ 2) • spectralMeasure (fun θ => (σ ^ 2)⁻¹ * f θ) := by
      have heq : f = fun θ => σ ^ 2 * ((σ ^ 2)⁻¹ * f θ) := funext fun θ => by
        rw [mul_inv_cancel_left₀ (pow_ne_zero 2 (ne_of_gt hσ))]
      conv_lhs => rw [heq]
      exact spectralMeasure_smul (sq_nonneg σ) _
    let q : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    have hq_coe : (q : ℝ≥0∞) = ENNReal.ofReal (σ ^ 2) := (ENNReal.ofReal_eq_coe_nnreal _).symm
    have hq_val : (q : ℝ) = σ ^ 2 := rfl
    have hkl : spectralKL (uniformSpectralDensity σ) f =
        (q : ℝ≥0∞) * spectralKL (uniformSpectralDensity 1) (fun θ => (σ ^ 2)⁻¹ * f θ) := by
      rw [spectralKL_def, spectralKL_def, hu_sc, hf_sc, ← hq_coe]
      exact InformationTheory.klDiv_smul_same q
    rw [hkl, ENNReal.toReal_mul, ENNReal.coe_toReal, hq_val,
      inv_mul_cancel_left₀ (pow_ne_zero 2 (ne_of_gt hσ))]
  exact ⟨hne_top, heq1, by rw [← hkl_scale]; exact heq1⟩

/-- Exact formula expressing the `r`-th a.c.v.f. of a `GvM_k` spectral density via the rotation
matrix `R(r μ_1)` and `(A_r^{(k)}, B_r^{(k)})` (`arxiv.tex:664-671, 1227-1235`). -/
theorem acvfOfSpectral_gvmSpectralDensity_vec (σ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (μ κ : Fin k → ℝ) (r : ℕ) :
    ![(acvfOfSpectral (gvmSpectralDensity σ μ κ) r).re,
      (acvfOfSpectral (gvmSpectralDensity σ μ κ) r).im] =
      σ ^ 2 • (rotMatrix ((r : ℝ) * μ ⟨0, by omega⟩)).mulVec
        ![gvmAUnif r (gvmDelta μ) κ, gvmBUnif r (gvmDelta μ) κ] := by
  set μ₀ : ℝ := μ ⟨0, by omega⟩
  set δ : Fin (k - 1) → ℝ := gvmDelta μ
  have hG0 : 0 < gvmGUnif 0 δ κ := gvmGUnif_zero_pos δ κ
  have hcirc : IsCircularDensity (gvmCircularDensity μ κ) :=
    isCircularDensity_gvmCircularDensity hk μ κ
  have hscale : acvfOfSpectral (gvmSpectralDensity σ μ κ) r =
      ((σ ^ 2 : ℝ) : ℂ) * acvfOfSpectral (gvmCircularDensity μ κ) r := by
    have heq : gvmSpectralDensity σ μ κ = fun θ => σ ^ 2 * gvmCircularDensity μ κ θ :=
      funext fun θ => gvmSpectralDensity_def σ μ κ θ
    rw [heq, acvfOfSpectral_scale]
  have hG_shift : ∀ (trig : ℝ → ℝ), Function.Periodic trig (2 * π) →
      ∫ θ in -π..π, trig θ * gvmCircularDensity μ κ θ =
        (gvmGUnif 0 δ κ)⁻¹ *
          ∫ u in (0 : ℝ)..2 * π,
            trig (u + μ₀) * Real.exp (gvmExponent δ κ u) * uniformSpectralDensity 1 u := by
    intro trig htrig
    have hrew : (∫ θ in -π..π, trig θ * gvmCircularDensity μ κ θ) =
        (gvmGUnif 0 δ κ)⁻¹ *
          ∫ θ in -π..π, trig θ * Real.exp (gvmExponent δ κ (θ - μ₀)) * (2 * π)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [gvmCircularDensity_def, ← gvmExponent_gvmDelta_sub hk μ κ]
      ring
    rw [hrew]
    congr 1
    have hsub := intervalIntegral.integral_comp_sub_right
      (f := fun u => trig (u + μ₀) * Real.exp (gvmExponent δ κ u) * (2 * π)⁻¹)
      (a := -π) (b := π) (d := μ₀)
    simp only [sub_add_cancel] at hsub
    rw [hsub]
    have hper : Function.Periodic
        (fun u => trig (u + μ₀) * Real.exp (gvmExponent δ κ u) * (2 * π)⁻¹) (2 * π) := by
      intro u
      dsimp only
      have h1 : trig (u + 2 * π + μ₀) = trig (u + μ₀) := by
        simpa [add_assoc, add_comm (2 * π)] using htrig (u + μ₀)
      rw [h1, periodic_gvmExponent]
    have hshift := hper.intervalIntegral_add_eq (-π - μ₀) 0
    have h1 : -π - μ₀ + 2 * π = π - μ₀ := by ring
    have h2 : (0 : ℝ) + 2 * π = 2 * π := zero_add _
    rw [h1, h2] at hshift
    rw [hshift]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp [uniformSpectralDensity_apply]
  have hre_circ : (acvfOfSpectral (gvmCircularDensity μ κ) r).re =
      Real.cos ((r : ℝ) * μ₀) * gvmAUnif r δ κ - Real.sin ((r : ℝ) * μ₀) * gvmBUnif r δ κ := by
    rw [acvfOfSpectral_re hcirc]
    simp only [Int.cast_natCast]
    have hper_cos : Function.Periodic (fun θ => Real.cos ((r : ℝ) * θ)) (2 * π) := fun θ => by
      dsimp only
      have h1 : (r : ℝ) * (θ + 2 * π) = (r : ℝ) * θ + (r : ℕ) * (2 * π) := by ring
      rw [h1, Real.cos_add_nat_mul_two_pi]
    rw [hG_shift (fun θ => Real.cos ((r : ℝ) * θ)) hper_cos]
    have hexp : ∀ u : ℝ,
        Real.cos ((r : ℝ) * (u + μ₀)) * Real.exp (gvmExponent δ κ u) *
            uniformSpectralDensity 1 u =
          Real.cos ((r : ℝ) * μ₀) *
            (Real.cos ((r : ℝ) * u) * Real.exp (gvmExponent δ κ u) *
              uniformSpectralDensity 1 u) -
          Real.sin ((r : ℝ) * μ₀) *
            (Real.sin ((r : ℝ) * u) * Real.exp (gvmExponent δ κ u) *
              uniformSpectralDensity 1 u) := fun u => by
      rw [mul_add, Real.cos_add]
      ring
    simp_rw [hexp]
    have hc1 : Continuous (fun u : ℝ =>
        Real.cos ((r : ℝ) * μ₀) *
          (Real.cos ((r : ℝ) * u) * Real.exp (gvmExponent δ κ u) *
            uniformSpectralDensity 1 u)) := by
      have := continuous_gvmExponent δ κ
      simp only [uniformSpectralDensity_apply]
      fun_prop
    have hc2 : Continuous (fun u : ℝ =>
        Real.sin ((r : ℝ) * μ₀) *
          (Real.sin ((r : ℝ) * u) * Real.exp (gvmExponent δ κ u) *
            uniformSpectralDensity 1 u)) := by
      have := continuous_gvmExponent δ κ
      simp only [uniformSpectralDensity_apply]
      fun_prop
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← gvmG_def, ← gvmH_def, ← gvmGUnif_def, ← gvmHUnif_def,
      gvmAUnif_def, gvmA_def, gvmBUnif_def, gvmB_def, ← gvmGUnif_def, ← gvmGUnif_def,
      ← gvmHUnif_def]
    ring
  have him_circ : (acvfOfSpectral (gvmCircularDensity μ κ) r).im =
      Real.sin ((r : ℝ) * μ₀) * gvmAUnif r δ κ + Real.cos ((r : ℝ) * μ₀) * gvmBUnif r δ κ := by
    rw [acvfOfSpectral_im hcirc]
    simp only [Int.cast_natCast]
    have hper_sin : Function.Periodic (fun θ => Real.sin ((r : ℝ) * θ)) (2 * π) := fun θ => by
      dsimp only
      have h1 : (r : ℝ) * (θ + 2 * π) = (r : ℝ) * θ + (r : ℕ) * (2 * π) := by ring
      rw [h1, Real.sin_add_nat_mul_two_pi]
    rw [hG_shift (fun θ => Real.sin ((r : ℝ) * θ)) hper_sin]
    have hexp : ∀ u : ℝ,
        Real.sin ((r : ℝ) * (u + μ₀)) * Real.exp (gvmExponent δ κ u) *
            uniformSpectralDensity 1 u =
          Real.sin ((r : ℝ) * μ₀) *
            (Real.cos ((r : ℝ) * u) * Real.exp (gvmExponent δ κ u) *
              uniformSpectralDensity 1 u) +
          Real.cos ((r : ℝ) * μ₀) *
            (Real.sin ((r : ℝ) * u) * Real.exp (gvmExponent δ κ u) *
              uniformSpectralDensity 1 u) := fun u => by
      rw [mul_add, Real.sin_add]
      ring
    simp_rw [hexp]
    have hc1 : Continuous (fun u : ℝ =>
        Real.sin ((r : ℝ) * μ₀) *
          (Real.cos ((r : ℝ) * u) * Real.exp (gvmExponent δ κ u) *
            uniformSpectralDensity 1 u)) := by
      have := continuous_gvmExponent δ κ
      simp only [uniformSpectralDensity_apply]
      fun_prop
    have hc2 : Continuous (fun u : ℝ =>
        Real.cos ((r : ℝ) * μ₀) *
          (Real.sin ((r : ℝ) * u) * Real.exp (gvmExponent δ κ u) *
            uniformSpectralDensity 1 u)) := by
      have := continuous_gvmExponent δ κ
      simp only [uniformSpectralDensity_apply]
      fun_prop
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← gvmG_def, ← gvmH_def, ← gvmGUnif_def, ← gvmHUnif_def,
      gvmAUnif_def, gvmA_def, gvmBUnif_def, gvmB_def, ← gvmGUnif_def, ← gvmGUnif_def,
      ← gvmHUnif_def]
    ring
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
      rotMatrix_mulVec_0, hscale, Complex.re_ofReal_mul, hre_circ]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply,
      smul_eq_mul, rotMatrix_mulVec_1, hscale, Complex.im_ofReal_mul, him_circ]

/-- Method-of-moments estimating equation `(e163)` (`arxiv.tex:1228-1240`): matching the `r`-th
theoretical and sample a.c.v.f. is equivalent to the rotated `(A_r^{(k)}, B_r^{(k)})` system. -/
theorem estimatingEq_iff (σ : ℝ) {k n : ℕ} (hk : 1 ≤ k) (μ κ : Fin k → ℝ)
    (X : Fin n → ℂ) (r : ℕ) :
    acvfOfSpectral (gvmSpectralDensity σ μ κ) r = sampleACVF X r ↔
      ![(sampleACVF X r).re, (sampleACVF X r).im] =
        σ ^ 2 • (rotMatrix ((r : ℝ) * μ ⟨0, by omega⟩)).mulVec
          ![gvmAUnif r (gvmDelta μ) κ, gvmBUnif r (gvmDelta μ) κ] := by
  rw [← acvfOfSpectral_gvmSpectralDensity_vec σ hk μ κ r, Complex.ext_iff]
  constructor
  · intro ⟨hre, him⟩
    ext i
    fin_cases i <;> simp [hre, him]
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact ⟨h0.symm, h1.symm⟩

/-- Example 1 (`vM` spectrum, `arxiv.tex:1242-1257`): for `k = 1`, `B_1^{(1)} = 0` so the
estimating equation reduces to
`(Re ψ̂_n(1), Im ψ̂_n(1)) = σ² (I_1(κ_1) / I_0(κ_1)) (cos μ_1, sin μ_1)`. -/
theorem example_vm_estimatingEq (σ : ℝ) {n : ℕ} (μ κ : Fin 1 → ℝ) (X : Fin n → ℂ) :
    acvfOfSpectral (gvmSpectralDensity σ μ κ) 1 = sampleACVF X 1 ↔
      ![(sampleACVF X 1).re, (sampleACVF X 1).im] =
        (σ ^ 2 * (Real.besselI 1 (κ 0) / Real.besselI 0 (κ 0))) •
          ![Real.cos (μ 0), Real.sin (μ 0)] := by
  have heq := estimatingEq_iff σ (le_refl 1) μ κ X 1
  simp only [Nat.cast_one] at heq
  rw [heq]
  have hA : gvmAUnif 1 (gvmDelta μ) κ = Real.besselI 1 (κ 0) / Real.besselI 0 (κ 0) := by
    simpa only [Nat.cast_one] using gvmAUnif_one_eq_div 1 (gvmDelta μ) κ
  have hB : gvmBUnif 1 (gvmDelta μ) κ = 0 := gvmBUnif_one_eq_zero 1 (gvmDelta μ) κ
  rw [hA, hB]
  constructor <;> intro h <;> ext i <;> fin_cases i
  · have h0 := congrFun h 0
    simpa [mul_assoc, mul_comm, mul_left_comm] using h0
  · have h1 := congrFun h 1
    simpa [mul_assoc, mul_comm, mul_left_comm] using h1
  · have h0 := congrFun h 0
    simpa [mul_assoc, mul_comm, mul_left_comm] using h0
  · have h1 := congrFun h 1
    simpa [mul_assoc, mul_comm, mul_left_comm] using h1

/-- Example 1 symmetric case (`arxiv.tex:1260-1266`, eq. `e185`): when `μ_1 = 0` and
`Im ψ̂_n(1) = 0`, the `vM` estimating equation reduces to `Re ψ̂_n(1) / σ² = A_1^{(1)}(κ_1)`. -/
theorem example_vm_estimatingEq_symm {σ : ℝ} (hσ : σ ≠ 0) {n : ℕ} (μ κ : Fin 1 → ℝ)
    (X : Fin n → ℂ) (hμ : μ 0 = 0) (him : (sampleACVF X 1).im = 0) :
    acvfOfSpectral (gvmSpectralDensity σ μ κ) 1 = sampleACVF X 1 ↔
      (sampleACVF X 1).re / σ ^ 2 = gvmAUnif 1 ![] κ := by
  rw [example_vm_estimatingEq σ μ κ X, gvmAUnif_one_eq_div]
  simp only [hμ, Real.cos_zero, Real.sin_zero, Nat.cast_one]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  constructor
  · intro h
    have h0 := congrFun h 0
    simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, mul_one] at h0
    rw [h0, mul_div_cancel_left₀ _ hσ2]
  · intro h
    ext i
    fin_cases i
    · change (sampleACVF X 1).re = σ ^ 2 * (Real.besselI 1 (κ 0) / Real.besselI 0 (κ 0)) * 1
      rw [mul_one, ← h, mul_div_cancel₀ _ hσ2]
    · simp [him]

/-- Exact identification of `A_1^{(1)}(κ)` with `Real.besselIRatio 0 κ` for all `κ : ℝ`
(`arxiv.tex:1267-1270`). -/
theorem gvmAUnif_one_eq_besselIRatio (κ : ℝ) :
    gvmAUnif 1 ![] ![κ] = Real.besselIRatio 0 κ := by
  rw [gvmAUnif_one_eq_div]
  simp only [Matrix.cons_val_zero, Nat.cast_one]
  rcases lt_trichotomy κ 0 with hneg | rfl | hpos
  · have hpos' : 0 < -κ := neg_pos.2 hneg
    have h1 := Real.besselIRatio_eq_div 0 hpos'
    have h2 := Real.besselIRatio_neg 0 (-κ)
    rw [neg_neg] at h2
    have hI1 : Real.besselI 1 κ = -Real.besselI 1 (-κ) := by
      have := besselI_nat_neg_right 1 (-κ)
      simpa using this
    have hI0 : Real.besselI 0 κ = Real.besselI 0 (-κ) := by
      have := besselI_nat_neg_right 0 (-κ)
      simpa using this
    rw [h2, h1, zero_add, hI1, hI0]
    ring
  · simp [Real.besselI_zero, Real.besselIRatio_zero]
  · rw [Real.besselIRatio_eq_div 0 hpos]
    norm_num

/-- Amos (1974) positivity of the derivative of `A_1^{(1)}` (`arxiv.tex:1267-1270`). -/
theorem deriv_gvmAUnif_one_pos (κ : ℝ) :
    0 < deriv (fun x => gvmAUnif 1 ![] ![x]) κ := by
  have heq : (fun x => gvmAUnif 1 ![] ![x]) = Real.besselIRatio 0 :=
    funext gvmAUnif_one_eq_besselIRatio
  rw [heq]
  exact Real.deriv_besselIRatio_pos (by norm_num) κ

/-- Strict monotonicity of `A_1^{(1)}` on `[0, ∞)` (`arxiv.tex:1268-1270`). -/
theorem strictMonoOn_gvmAUnif_one :
    StrictMonoOn (fun x => gvmAUnif 1 ![] ![x]) (Ici 0) := by
  have heq : (fun x => gvmAUnif 1 ![] ![x]) = Real.besselIRatio 0 :=
    funext gvmAUnif_one_eq_besselIRatio
  rw [heq]
  exact (Real.strictMono_besselIRatio (by norm_num)).strictMonoOn _

/-- Value of `A_1^{(1)}` at `0` (`arxiv.tex:1269`). -/
theorem gvmAUnif_one_zero : gvmAUnif 1 ![] ![0] = 0 := by
  rw [gvmAUnif_one_eq_besselIRatio, Real.besselIRatio_zero]

/-- Limit `A_1^{(1)}(κ) → 1` as `κ → ∞` (`arxiv.tex:1269`). -/
theorem tendsto_gvmAUnif_one_atTop :
    Tendsto (fun x => gvmAUnif 1 ![] ![x]) atTop (𝓝 1) := by
  have heq : (fun x => gvmAUnif 1 ![] ![x]) = Real.besselIRatio 0 :=
    funext gvmAUnif_one_eq_besselIRatio
  rw [heq]
  exact Real.tendsto_besselIRatio_atTop 0

/-- Unique invertibility of `A_1^{(1)}` on `[0, ∞)` with explicit inverse `Real.besselIRatioInv 0`
(`arxiv.tex:1268-1270`). -/
theorem existsUnique_gvmAUnif_one_eq {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    ∃! κ : ℝ, 0 ≤ κ ∧ gvmAUnif 1 ![] ![κ] = y := by
  refine ⟨Real.besselIRatioInv 0 y, ⟨Real.besselIRatioInv_nonneg (by norm_num) hy, ?_⟩, ?_⟩
  · rw [gvmAUnif_one_eq_besselIRatio]
    exact Real.besselIRatio_besselIRatioInv (by norm_num) ⟨by linarith [hy.1], hy.2⟩
  · rintro κ ⟨_, hκ⟩
    rw [gvmAUnif_one_eq_besselIRatio] at hκ
    rw [← hκ, Real.besselIRatioInv_besselIRatio (by norm_num)]

private theorem gvmExponent_two_eq' (δ : Fin 1 → ℝ) (κ : Fin 2 → ℝ) (θ : ℝ) :
    gvmExponent δ κ θ = κ 0 * Real.cos θ + κ 1 * Real.cos (2 * (θ + δ 0)) := by
  rw [gvmExponent_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_add, one_mul,
    add_zero, ↓reduceDIte, one_ne_zero, Nat.sub_self, Fin.mk_zero]
  norm_num

private theorem sin_two_eq_zero_iff_of_mem_Ico {x : ℝ} (hx : x ∈ Ico (0 : ℝ) π) :
    Real.sin (2 * x) = 0 ↔ x = 0 ∨ x = π / 2 := by
  constructor
  · intro hsin
    rw [Real.sin_eq_zero_iff] at hsin
    obtain ⟨m, hm⟩ := hsin
    have h0 : 0 ≤ (m : ℝ) := by nlinarith [hx.1, pi_pos]
    have h2 : (m : ℝ) < 2 := by nlinarith [hx.2, pi_pos]
    have hm0 : 0 ≤ m := by exact_mod_cast h0
    have hm2 : m < 2 := by exact_mod_cast h2
    have hcases : m = 0 ∨ m = 1 := by omega
    rcases hcases with rfl | rfl
    · left; simp at hm; linarith
    · right; push_cast at hm; linarith
  · rintro (rfl | rfl)
    · simp
    · rw [show (2 : ℝ) * (π / 2) = π by ring, Real.sin_pi]

/-- Axial symmetry around `μ_1` for `GvM_2` (`arxiv.tex:1276-1279`): for `κ_2 > 0`, the `GvM_2`
density is symmetric around `μ_1` iff `δ_1 = 0` or `δ_1 = π / 2`. -/
theorem gvm2_axialSymmetry_iff (μ κ : Fin 2 → ℝ) (hκ1 : 0 < κ 1) :
    (∀ θ, gvmCircularDensity μ κ (μ 0 + θ) = gvmCircularDensity μ κ (μ 0 - θ)) ↔
      gvmDelta μ 0 = 0 ∨ gvmDelta μ 0 = π / 2 := by
  have hG : 0 < gvmGUnif 0 (gvmDelta μ) κ := gvmGUnif_zero_pos _ _
  have hC : (2 * π * gvmGUnif 0 (gvmDelta μ) κ)⁻¹ ≠ 0 := by positivity
  have hδ_mem : gvmDelta μ 0 ∈ Ico (0 : ℝ) π := by
    have h := gvmDelta_mem_Ico μ (0 : Fin 1)
    simpa [show (2 * π / ((0 : ℝ) + 2)) = π by ring] using h
  have hrew : ∀ θ,
      gvmCircularDensity μ κ (μ 0 + θ) = gvmCircularDensity μ κ (μ 0 - θ) ↔
        Real.sin (2 * θ) * Real.sin (2 * gvmDelta μ 0) = 0 := by
    intro θ
    rw [gvmCircularDensity_def, gvmCircularDensity_def, mul_right_inj' hC, Real.exp_eq_exp]
    have h1 := gvmExponent_gvmDelta_sub (by omega : 1 ≤ 2) μ κ (μ 0 + θ)
    have h2 := gvmExponent_gvmDelta_sub (by omega : 1 ≤ 2) μ κ (μ 0 - θ)
    simp only [Fin.mk_zero, add_sub_cancel_left, sub_sub_cancel_left] at h1 h2
    rw [← h1, ← h2, gvmExponent_two_eq', gvmExponent_two_eq', Real.cos_neg]
    have htrig :
        Real.cos (2 * (θ + gvmDelta μ 0)) - Real.cos (2 * (-θ + gvmDelta μ 0)) =
          -2 * Real.sin (2 * θ) * Real.sin (2 * gvmDelta μ 0) := by
      have ha : 2 * (θ + gvmDelta μ 0) = 2 * gvmDelta μ 0 + 2 * θ := by ring
      have hb : 2 * (-θ + gvmDelta μ 0) = 2 * gvmDelta μ 0 - 2 * θ := by ring
      rw [ha, hb, Real.cos_add, Real.cos_sub]
      ring
    constructor
    · intro heq
      have hdiff : κ 1 * (Real.cos (2 * (θ + gvmDelta μ 0)) -
          Real.cos (2 * (-θ + gvmDelta μ 0))) = 0 := by linarith
      rw [htrig] at hdiff
      have hne : κ 1 ≠ 0 := ne_of_gt hκ1
      nlinarith
    · intro h0
      have hdiff : Real.cos (2 * (θ + gvmDelta μ 0)) = Real.cos (2 * (-θ + gvmDelta μ 0)) := by
        linarith [htrig]
      rw [hdiff]
  simp_rw [hrew]
  rw [← sin_two_eq_zero_iff_of_mem_Ico hδ_mem]
  constructor
  · intro h
    have h4 := h (π / 4)
    rw [show (2 : ℝ) * (π / 4) = π / 2 by ring, Real.sin_pi_div_two, one_mul] at h4
    exact h4
  · intro hsin θ
    rw [hsin, mul_zero]

private theorem gvm2_axialSymmetry_diff (μ κ : Fin 2 → ℝ) {α : ℝ}
    (hα : ∀ θ, gvmCircularDensity μ κ (α + θ) = gvmCircularDensity μ κ (α - θ)) (θ : ℝ) :
    κ 0 * Real.sin (α - μ 0) * Real.sin θ +
      κ 1 * Real.sin (2 * (α - μ 1)) * Real.sin (2 * θ) = 0 := by
  have hG : 0 < gvmGUnif 0 (gvmDelta μ) κ := gvmGUnif_zero_pos _ _
  have hC : (2 * π * gvmGUnif 0 (gvmDelta μ) κ)⁻¹ ≠ 0 := by positivity
  have h := hα θ
  rw [gvmCircularDensity_def, gvmCircularDensity_def, mul_right_inj' hC, Real.exp_eq_exp,
    Fin.sum_univ_two, Fin.sum_univ_two] at h
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, one_mul, Fin.val_one, Nat.cast_one] at h
  have h1 : α + θ - μ 0 = (α - μ 0) + θ := by ring
  have h2 : α - θ - μ 0 = (α - μ 0) - θ := by ring
  have h3 : (1 + 1 : ℝ) * (α + θ - μ 1) = 2 * (α - μ 1) + 2 * θ := by ring
  have h4 : (1 + 1 : ℝ) * (α - θ - μ 1) = 2 * (α - μ 1) - 2 * θ := by ring
  rw [h1, h2, h3, h4,
    Real.cos_add (α - μ 0) θ, Real.cos_sub (α - μ 0) θ,
    Real.cos_add (2 * (α - μ 1)) (2 * θ), Real.cos_sub (2 * (α - μ 1)) (2 * θ)] at h
  linarith

/-- For `GvM_2` with `κ_1 > 0`, any axis of symmetry `α` has angle `μ_1` modulo `π`,
i.e., `Real.sin (α - μ 0) = 0` (`arxiv.tex:324-328`). -/
theorem gvm2_axialSymmetry_axis (μ κ : Fin 2 → ℝ) (hκ0 : 0 < κ 0)
    {α : ℝ} (hα : ∀ θ, gvmCircularDensity μ κ (α + θ) = gvmCircularDensity μ κ (α - θ)) :
    Real.sin (α - μ 0) = 0 := by
  have h := gvm2_axialSymmetry_diff μ κ hα (π / 2)
  rw [Real.sin_pi_div_two, show (2 : ℝ) * (π / 2) = π by ring, Real.sin_pi] at h
  nlinarith

/-- Full axial symmetry characterization for `GvM_2` (`arxiv.tex:324-328`): with `κ_1, κ_2 > 0`,
the `GvM_2` circular density is axially symmetric around some axis `α` iff `δ_1 = 0` or
`δ_1 = π / 2` (and in both cases `sin(α - μ_1) = 0`, so the axis has angle `μ_1` mod `π`). -/
theorem gvm2_axialSymmetry_exists_iff (μ κ : Fin 2 → ℝ) (hκ0 : 0 < κ 0) (hκ1 : 0 < κ 1) :
    (∃ α : ℝ, ∀ θ, gvmCircularDensity μ κ (α + θ) = gvmCircularDensity μ κ (α - θ)) ↔
      gvmDelta μ 0 = 0 ∨ gvmDelta μ 0 = π / 2 := by
  have hδ_mem : gvmDelta μ 0 ∈ Ico (0 : ℝ) π := by
    have h := gvmDelta_mem_Ico μ (0 : Fin 1)
    simpa [show (2 * π / ((0 : ℝ) + 2)) = π by ring] using h
  constructor
  · rintro ⟨α, hα⟩
    have hsin0 : Real.sin (α - μ 0) = 0 := gvm2_axialSymmetry_axis μ κ hκ0 hα
    have hsin1 : Real.sin (2 * (α - μ 1)) = 0 := by
      have h := gvm2_axialSymmetry_diff μ κ hα (π / 4)
      rw [hsin0, mul_zero, zero_mul, zero_add, show (2 : ℝ) * (π / 4) = π / 2 by ring,
        Real.sin_pi_div_two, mul_one] at h
      nlinarith
    have hsin_delta : Real.sin (2 * gvmDelta μ 0) = 0 := by
      have h2_eq : Real.sin (2 * gvmDelta μ 0) = Real.sin (2 * (μ 0 - μ 1)) := by
        simpa [show ((0 : Fin 1).1 : ℝ) + 2 = 2 by norm_num] using sin_mul_gvmDelta μ (0 : Fin 1)
      rw [h2_eq]
      rw [Real.sin_eq_zero_iff] at hsin0
      obtain ⟨m, hm⟩ := hsin0
      have harg : 2 * (μ 0 - μ 1) = 2 * (α - μ 1) + ((-m : ℤ) : ℝ) * (2 * π) := by
        push_cast; linarith
      rw [harg, Real.sin_add_int_mul_two_pi, hsin1]
    exact (sin_two_eq_zero_iff_of_mem_Ico hδ_mem).1 hsin_delta
  · intro hδ
    exact ⟨μ 0, (gvm2_axialSymmetry_iff μ κ hκ1).2 hδ⟩

/-- For `GvM_2`, whenever `δ_1 = 0` or `δ_1 = π / 2`, `B_r^{(2)}(δ_1, κ_1, κ_2) = 0` for all `r`
(`arxiv.tex:1283-1285`). -/
theorem gvmBUnif_two_eq_zero_of_symm (r : ℕ) (δ : Fin 1 → ℝ) (κ : Fin 2 → ℝ)
    (hδ : δ 0 = 0 ∨ δ 0 = π / 2) :
    gvmBUnif r δ κ = 0 := by
  have hH : gvmHUnif r δ κ = 0 := by
    rw [gvmHUnif_two_eq_tsum]
    have hzero : (fun j : ℕ =>
        Real.sin (2 * ((j + 1 : ℕ) : ℝ) * δ 0) * Real.besselI (j + 1) (κ 1) *
          (Real.besselI (2 * (j + 1) + r) (κ 0) -
            Real.besselI (Int.natAbs ((2 * (j + 1) : ℤ) - r)) (κ 0))) = fun _ => 0 := by
      funext j
      have hsin : Real.sin (2 * ((j + 1 : ℕ) : ℝ) * δ 0) = 0 := by
        rcases hδ with h0 | hpi
        · simp [h0]
        · rw [hpi, show (2 : ℝ) * ((j + 1 : ℕ) : ℝ) * (π / 2) = ((j + 1 : ℕ) : ℝ) * π by ring,
            Real.sin_nat_mul_pi]
      rw [hsin, zero_mul, zero_mul]
    rw [hzero, tsum_zero]
  rw [gvmBUnif_def, gvmB_def, ← gvmHUnif_def, hH, zero_div]

/-- Example 2 symmetric case (`arxiv.tex:1286-1291`): when `μ_1 = 0`, `δ_1 ∈ {0, π / 2}`, and
`Im ψ̂_n(r) = 0`, the `GvM_2` estimating equations simplify to `Re ψ̂_n(r) / σ² = A_r^{(2)}`. -/
theorem example_gvm2_estimatingEq_symm {σ : ℝ} (hσ : σ ≠ 0) {n : ℕ} (μ κ : Fin 2 → ℝ)
    (X : Fin n → ℂ) (r : ℕ) (hμ : μ 0 = 0)
    (hδ : gvmDelta μ 0 = 0 ∨ gvmDelta μ 0 = π / 2) (him : (sampleACVF X r).im = 0) :
    acvfOfSpectral (gvmSpectralDensity σ μ κ) r = sampleACVF X r ↔
      (sampleACVF X r).re / σ ^ 2 = gvmAUnif r (gvmDelta μ) κ := by
  rw [estimatingEq_iff σ (by omega : 1 ≤ 2) μ κ X r, gvmBUnif_two_eq_zero_of_symm r _ _ hδ]
  have hμ0 : μ ⟨0, by omega⟩ = 0 := hμ
  rw [hμ0, mul_zero, rotMatrix_zero, Matrix.one_mulVec]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  constructor
  · intro h
    have h0 := congrFun h 0
    simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at h0
    rw [h0, mul_div_cancel_left₀ _ hσ2]
  · intro h
    ext i
    fin_cases i
    · change (sampleACVF X r).re = σ ^ 2 * gvmAUnif r (gvmDelta μ) κ
      rw [← h, mul_div_cancel₀ _ hσ2]
    · simp [him]

end Papers.arxiv_2101_08529
