module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Lampel, Alex Alvarado, Frans M. J.
   Willems, "Orthogonal Time Frequency Space Modulation: A Discrete Zak Transform Approach",
   arXiv:2106.12828 (v1), https://arxiv.org/abs/2106.12828, DOI:
   https://doi.org/10.3390/e24121704. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12828.ZakProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# OTFS Modulation, Time-Frequency Dispersive Channels, and DD Input-Output Relation

Formalization of Section 4 (`OTFS.tex`) of `arXiv:2106.12828v1`: the PAM OTFS transmitter with
cyclic prefix (`eq:transmittSignal`, Remark 2), time-frequency dispersive and discrete-scatterer
channels (`eq:r_tf_dispersive`, `eq:channel`, `eq:rx`), matched filtering with a rigorous
narrow-Doppler ambiguity approximation bound (`eq:mf`, `eq:ambiguity_function`), sampled linear
convolution (`eq:Doppler_res`, `eq:linConv`), windowed pulse and raised-cosine Nyquist pulse
(`eq:pulse_per`, `ex:pulse_periodic`), CP linear-to-circular convolution equivalence (`eq:circConv`,
`eq:y_p`, repaired for `OTFS.tex:114` to require integer Doppler in the wrap-around region),
delay-Doppler input-output convolution (`eq:DD_rx`, `eq:dzt_conv`), and DZT unitarity preserving
i.i.d. proper complex Gaussian noise (`properComplexGaussianMeasure`).

## Main declarations

* `otfsTransmitSignal`, `otfsTransmitSignal_singleCarrier`, `otfsTransmitSignal_ofdm`:
  PAM transmitter with cyclic prefix and Remark 2 single-carrier / OFDM specializations.
* `tfDispersiveChannel`, `scatterChannel`, `scatterChannel_eq_sum_dirac`:
  continuous TF-dispersive channel, discrete scatterers, and Dirac-measure equivalence.
* `matchedFilter`, `nyquistPulse`, `ambiguityIntegral`, `norm_ambiguity_sub_approx_le`,
  `tendsto_ambiguity_sub_approx`: matched-filter expansion, ambiguity shift identity, and
  narrow-Doppler error bound and limit.
* `windowedPulseSample`, `raisedCosine`, `raisedCosine_int_mul`, `continuous_raisedCosine`:
  time-windowed sampled pulse and raised-cosine Nyquist zero-ISI and continuity properties.
* `ddModSeq`, `pathLinearConv`, `pathCircularConv`, `sampledLinearConv`, `sampledCircularConv`:
  linear and circular path convolutions, integer-DD CP equivalence, and wrap-around analysis.
* `dzt_ddRxSignal`, `dzt_pathCircularConv`, `dztMatrix`, `dztMatrix_mul_conjTranspose`,
  `noise_dzt_properComplexGaussian`: DD input-output relation and proper complex Gaussian
  invariance.

## Source correspondence

* `OTFS.tex`: `eq:transmittSignal`, Remark 2, `eq:r_tf_dispersive`, `eq:channel`, `eq:rx`,
  `eq:mf`, `eq:ambiguity_function`, `eq:linConv`, `eq:Doppler_res`, `eq:pulse_per`,
  `ex:pulse_periodic`, `eq:circConv`, `eq:y_p`, `eq:DD_rx`, `eq:dzt_conv`, noise statistics.

## Formalization Notes

* `OTFS.tex:65` writes the upper summation limit `N + L_CP` instead of `N + L_CP - 1` (matching
  `OTFS.tex:12`, `OTFS.tex:48`, and `OTFS.tex:70`).
* `OTFS.tex:114` states that integer delays `τ_p = n_p T` make `eq:y_p` exact; exact equivalence
  on `0 ≤ m < K * L` also requires integer Doppler `k_p ∈ ℤ` for indices `0 ≤ m < n_p` (fractional
  Doppler introduces a phase factor `exp(2π i k_p)` on wrap-around terms, while indices
  `n_p ≤ m < K * L` are exact for arbitrary real `k_p`).
-/

public section

open scoped BigOperators ComplexConjugate Real ComplexOrder Matrix

namespace Papers.arxiv_2106_12828

section Transmitter

/-- PAM-based OTFS transmitted continuous-time signal (`OTFS.tex:12`, `eq:transmittSignal`):
`s(t) = ∑_{n=0}^{N+Lcp-1} x[n - Lcp] p(t - n T)`. -/
def otfsTransmitSignal (N Lcp : ℕ) (T : ℝ) (p : ℝ → ℂ) (x : ℤ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (N + Lcp), x ((n : ℤ) - (Lcp : ℤ)) * p (t - (n : ℝ) * T)

theorem otfsTransmitSignal_def (N Lcp : ℕ) (T : ℝ) (p : ℝ → ℂ) (x : ℤ → ℂ) :
    otfsTransmitSignal N Lcp T p x = fun t ↦
      ∑ n ∈ Finset.range (N + Lcp), x ((n : ℤ) - (Lcp : ℤ)) * p (t - (n : ℝ) * T) := by rfl

@[simp]
theorem otfsTransmitSignal_apply (N Lcp : ℕ) (T : ℝ) (p : ℝ → ℂ) (x : ℤ → ℂ) (t : ℝ) :
    otfsTransmitSignal N Lcp T p x t =
      ∑ n ∈ Finset.range (N + Lcp), x ((n : ℤ) - (Lcp : ℤ)) * p (t - (n : ℝ) * T) := by rfl

/-- For an `N`-periodic sequence `x`, the cyclic prefix copies the last `Lcp` samples of the
frame (`OTFS.tex:10`). -/
theorem otfsTransmitSignal_cp_sample {N : ℕ} {x : ℤ → ℂ} (hx : Function.Periodic x (N : ℤ))
    (Lcp n : ℕ) :
    x ((n : ℤ) - (Lcp : ℤ)) = x ((n : ℤ) - (Lcp : ℤ) + (N : ℤ)) :=
  (hx ((n : ℤ) - (Lcp : ℤ))).symm

/-- Splitting the transmitted PAM signal into its cyclic prefix and frame body (`OTFS.tex:10`). -/
theorem otfsTransmitSignal_eq_cp_add_frame (N Lcp : ℕ) (T : ℝ) (p : ℝ → ℂ) {x : ℤ → ℂ}
    (hx : Function.Periodic x (N : ℤ)) (t : ℝ) :
    otfsTransmitSignal N Lcp T p x t =
      (∑ n ∈ Finset.range Lcp, x ((n : ℤ) - (Lcp : ℤ) + (N : ℤ)) * p (t - (n : ℝ) * T)) +
        ∑ n ∈ Finset.range N, x (n : ℤ) * p (t - ((n + Lcp : ℕ) : ℝ) * T) := by
  rw [otfsTransmitSignal_apply, add_comm N Lcp, Finset.sum_range_add]
  congr 1
  · exact Finset.sum_congr rfl fun n _ ↦ by rw [otfsTransmitSignal_cp_sample hx Lcp n]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    push_cast; rw [add_sub_cancel_left, add_comm (Lcp : ℝ)]

/-- Remark 2 (`OTFS.tex:17-19`, case `K = 1`): single-carrier specialization where the DZT agrees
directly with the time-domain sequence `x`. -/
theorem otfsTransmitSignal_singleCarrier (L Lcp : ℕ) (T : ℝ) (p : ℝ → ℂ) (x : ℤ → ℂ) (t : ℝ) :
    otfsTransmitSignal L Lcp T p (fun n ↦ dzt L 1 x n 0) t =
      otfsTransmitSignal L Lcp T p x t := by
  simp only [otfsTransmitSignal_apply, dzt_one_right]

/-- Remark 2 (`OTFS.tex:17-19`, case `L = 1`): OFDM specialization where the time-domain sequence
is the IDFT of `dft K x`, equivalently the IDFT of `k ↦ dzt 1 K x 0 k`. -/
theorem otfsTransmitSignal_ofdm {K : ℕ} [NeZero K] (Lcp : ℕ) (T : ℝ) (p : ℝ → ℂ)
    {x : ℤ → ℂ} (hx : Function.Periodic x (K : ℤ)) (t : ℝ) :
    otfsTransmitSignal K Lcp T p x t =
      otfsTransmitSignal K Lcp T p (idft K (fun k ↦ dzt 1 K x 0 k)) t := by
  simp only [otfsTransmitSignal_apply]
  have hdft : (fun k ↦ dzt 1 K x 0 k) = dft K x := funext fun k ↦ dzt_one_left_zero K x k
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hdft, ← idft_from_dzt hx]

end Transmitter

section DispersiveChannel

/-- Continuous time-frequency dispersive channel input-output operator (`OTFS.tex:24`,
`eq:r_tf_dispersive`, noiseless signal part). -/
noncomputable def tfDispersiveChannel (h : ℝ → ℝ → ℂ) (s : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ τ : ℝ, ∫ ν : ℝ, h τ ν * s (t - τ) * Complex.exp (2 * Real.pi * Complex.I * ν * t)

theorem tfDispersiveChannel_def (h : ℝ → ℝ → ℂ) (s : ℝ → ℂ) :
    tfDispersiveChannel h s = fun t ↦ ∫ τ : ℝ, ∫ ν : ℝ,
      h τ ν * s (t - τ) * Complex.exp (2 * Real.pi * Complex.I * ν * t) := by rfl

@[simp]
theorem tfDispersiveChannel_apply (h : ℝ → ℝ → ℂ) (s : ℝ → ℂ) (t : ℝ) :
    tfDispersiveChannel h s t = ∫ τ : ℝ, ∫ ν : ℝ,
      h τ ν * s (t - τ) * Complex.exp (2 * Real.pi * Complex.I * ν * t) := by rfl

/-- Discrete `P`-path scattering channel (`OTFS.tex:35`, `eq:rx`, noiseless signal part). -/
noncomputable def scatterChannel (P : ℕ) (α : Fin P → ℂ) (τ ν : Fin P → ℝ) (s : ℝ → ℂ)
    (t : ℝ) : ℂ :=
  ∑ p : Fin P, α p * s (t - τ p) * Complex.exp (2 * Real.pi * Complex.I * ν p * t)

theorem scatterChannel_def (P : ℕ) (α : Fin P → ℂ) (τ ν : Fin P → ℝ) (s : ℝ → ℂ) :
    scatterChannel P α τ ν s = fun t ↦
      ∑ p : Fin P, α p * s (t - τ p) * Complex.exp (2 * Real.pi * Complex.I * ν p * t) := by rfl

@[simp]
theorem scatterChannel_apply (P : ℕ) (α : Fin P → ℂ) (τ ν : Fin P → ℝ) (s : ℝ → ℂ) (t : ℝ) :
    scatterChannel P α τ ν s t =
      ∑ p : Fin P, α p * s (t - τ p) * Complex.exp (2 * Real.pi * Complex.I * ν p * t) := by rfl

/-- Equivalence between `scatterChannel` and integration of the TF-kernel against the weighted
discrete 2D Dirac measure `∑ p, α_p δ_{(τ_p, ν_p)}` (`OTFS.tex:30-35`, `eq:channel`, `eq:rx`). -/
theorem scatterChannel_eq_sum_dirac (P : ℕ) (α : Fin P → ℂ) (τ ν : Fin P → ℝ) (s : ℝ → ℂ)
    (t : ℝ) :
    scatterChannel P α τ ν s t =
      ∑ p : Fin P, α p *
        ∫ x : ℝ × ℝ, s (t - x.1) * Complex.exp (2 * Real.pi * Complex.I * x.2 * t)
          ∂MeasureTheory.Measure.dirac (τ p, ν p) := by
  simp only [scatterChannel_apply, MeasureTheory.integral_dirac, mul_assoc]

/-- Iterated 1D Dirac-measure form matching `eq:r_tf_dispersive` and `eq:channel`
(`OTFS.tex:24,30`). -/
theorem scatterChannel_eq_sum_dirac_iterated (P : ℕ) (α : Fin P → ℂ) (τ ν : Fin P → ℝ)
    (s : ℝ → ℂ) (t : ℝ) :
    scatterChannel P α τ ν s t =
      ∑ p : Fin P, α p *
        ∫ τ' : ℝ, ∫ ν' : ℝ, s (t - τ') * Complex.exp (2 * Real.pi * Complex.I * ν' * t)
          ∂MeasureTheory.Measure.dirac (ν p) ∂MeasureTheory.Measure.dirac (τ p) := by
  simp only [scatterChannel_apply, MeasureTheory.integral_dirac, mul_assoc]

/-- Expanding the scatterer channel output on the PAM OTFS transmit signal (`OTFS.tex:41-43`). -/
theorem scatterChannel_otfsTransmitSignal (N Lcp P : ℕ) (T : ℝ) (α : Fin P → ℂ) (τ ν : Fin P → ℝ)
    (p : ℝ → ℂ) (x : ℤ → ℂ) (t : ℝ) :
    scatterChannel P α τ ν (otfsTransmitSignal N Lcp T p x) t =
      ∑ q : Fin P, α q *
        ∑ n ∈ Finset.range (N + Lcp),
          x ((n : ℤ) - (Lcp : ℤ)) * p (t - (n : ℝ) * T - τ q) *
            Complex.exp (2 * Real.pi * Complex.I * ν q * t) := by
  simp only [scatterChannel_apply, otfsTransmitSignal_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [sub_right_comm]; ring

end DispersiveChannel

section MatchedFilterAndAmbiguity

/-- Matched filter with impulse response `p*(−t)` (`OTFS.tex:46-50`). -/
noncomputable def matchedFilter (p r : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ u : ℝ, r u * star (p (u - t))

theorem matchedFilter_def (p r : ℝ → ℂ) :
    matchedFilter p r = fun t ↦ ∫ u : ℝ, r u * star (p (u - t)) := by rfl

@[simp]
theorem matchedFilter_apply (p r : ℝ → ℂ) (t : ℝ) :
    matchedFilter p r t = ∫ u : ℝ, r u * star (p (u - t)) := by rfl

/-- Corresponding Nyquist pulse `h(t) = ∫ p(τ) p*(τ - t) dτ` (`OTFS.tex:60`). -/
noncomputable def nyquistPulse (p : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ τ : ℝ, p τ * star (p (τ - t))

theorem nyquistPulse_def (p : ℝ → ℂ) :
    nyquistPulse p = fun t ↦ ∫ τ : ℝ, p τ * star (p (τ - t)) := by rfl

@[simp]
theorem nyquistPulse_apply (p : ℝ → ℂ) (t : ℝ) :
    nyquistPulse p t = ∫ τ : ℝ, p τ * star (p (τ - t)) := by rfl

/-- Cross-ambiguity integral appearing in the matched-filter output (`OTFS.tex:49,54`, `eq:mf`,
`eq:ambiguity_function`). -/
noncomputable def ambiguityIntegral (p : ℝ → ℂ) (nT τ_p ν_p t : ℝ) : ℂ :=
  ∫ τ : ℝ, p (τ - nT - τ_p) * Complex.exp (2 * Real.pi * Complex.I * ν_p * τ) *
    star (p (τ - t))

theorem ambiguityIntegral_def (p : ℝ → ℂ) (nT τ_p ν_p : ℝ) :
    ambiguityIntegral p nT τ_p ν_p = fun t ↦ ∫ τ : ℝ,
      p (τ - nT - τ_p) * Complex.exp (2 * Real.pi * Complex.I * ν_p * τ) *
        star (p (τ - t)) := by rfl

@[simp]
theorem ambiguityIntegral_apply (p : ℝ → ℂ) (nT τ_p ν_p t : ℝ) :
    ambiguityIntegral p nT τ_p ν_p t = ∫ τ : ℝ,
      p (τ - nT - τ_p) * Complex.exp (2 * Real.pi * Complex.I * ν_p * τ) *
        star (p (τ - t)) := by rfl

/-- Matched-filter output for the scatterer channel with additive noise (`OTFS.tex:48-50`,
`eq:mf`). -/
theorem matchedFilter_scatterChannel (N Lcp P : ℕ) (T : ℝ) (α : Fin P → ℂ) (τ ν : Fin P → ℝ)
    (p w_tilde : ℝ → ℂ) (x : ℤ → ℂ) (t : ℝ)
    (hp : ∀ q : Fin P, ∀ n ∈ Finset.range (N + Lcp),
      MeasureTheory.Integrable
        (fun u ↦ p (u - (n : ℝ) * T - τ q) * Complex.exp (2 * Real.pi * Complex.I * ν q * u) *
          star (p (u - t))))
    (hw : MeasureTheory.Integrable (fun u ↦ w_tilde u * star (p (u - t)))) :
    matchedFilter p (fun u ↦ scatterChannel P α τ ν (otfsTransmitSignal N Lcp T p x) u + w_tilde u)
        t =
      (∑ q : Fin P, α q * ∑ n ∈ Finset.range (N + Lcp),
        x ((n : ℤ) - (Lcp : ℤ)) * ambiguityIntegral p ((n : ℝ) * T) (τ q) (ν q) t) +
        matchedFilter p w_tilde t := by
  have hint_n : ∀ q : Fin P, ∀ n ∈ Finset.range (N + Lcp), MeasureTheory.Integrable
      (fun u ↦ α q * (x ((n : ℤ) - (Lcp : ℤ)) * (p (u - (n : ℝ) * T - τ q) *
        Complex.exp (2 * Real.pi * Complex.I * ν q * u) * star (p (u - t))))) :=
    fun q n hn ↦ ((hp q n hn).const_mul _).const_mul _
  have hint_q : ∀ q ∈ (Finset.univ : Finset (Fin P)), MeasureTheory.Integrable
      (fun u ↦ ∑ n ∈ Finset.range (N + Lcp), α q * (x ((n : ℤ) - (Lcp : ℤ)) *
        (p (u - (n : ℝ) * T - τ q) * Complex.exp (2 * Real.pi * Complex.I * ν q * u) *
          star (p (u - t))))) :=
    fun q _ ↦ MeasureTheory.integrable_finsetSum _ (hint_n q)
  have hexpand :
      (fun u ↦ scatterChannel P α τ ν (otfsTransmitSignal N Lcp T p x) u * star (p (u - t))) =
      fun u ↦ ∑ q : Fin P, ∑ n ∈ Finset.range (N + Lcp),
        α q * (x ((n : ℤ) - (Lcp : ℤ)) * (p (u - (n : ℝ) * T - τ q) *
          Complex.exp (2 * Real.pi * Complex.I * ν q * u) * star (p (u - t)))) := by
    ext u
    rw [scatterChannel_otfsTransmitSignal, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hint_sig : MeasureTheory.Integrable
      (fun u ↦ scatterChannel P α τ ν (otfsTransmitSignal N Lcp T p x) u * star (p (u - t))) := by
    rw [hexpand]; exact MeasureTheory.integrable_finsetSum _ hint_q
  rw [matchedFilter_apply,
    show (fun u ↦ (scatterChannel P α τ ν (otfsTransmitSignal N Lcp T p x) u + w_tilde u) *
        star (p (u - t))) =
      fun u ↦ scatterChannel P α τ ν (otfsTransmitSignal N Lcp T p x) u * star (p (u - t)) +
        w_tilde u * star (p (u - t)) by ext u; ring,
    MeasureTheory.integral_add hint_sig hw]
  congr 1
  rw [hexpand, MeasureTheory.integral_finsetSum Finset.univ hint_q]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum (Finset.range (N + Lcp)) (hint_n q), Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by
    simp only [MeasureTheory.integral_const_mul, ambiguityIntegral_apply]

/-- Exact change-of-variables `u = τ - (nT + τ_p)` factoring out the path phase
`exp(2π i ν_p (nT + τ_p))` (`OTFS.tex:54-56`). -/
theorem ambiguity_eq_phase_mul_integral (p : ℝ → ℂ) (nT τ_p ν_p t : ℝ) :
    ambiguityIntegral p nT τ_p ν_p t =
      Complex.exp (2 * Real.pi * Complex.I * ν_p * (nT + τ_p)) *
        ∫ u : ℝ, p u * Complex.exp (2 * Real.pi * Complex.I * ν_p * u) *
          star (p (u - (t - nT - τ_p))) := by
  rw [ambiguityIntegral_apply,
    ← MeasureTheory.integral_add_right_eq_self
      (fun u ↦ p (u - nT - τ_p) * Complex.exp (2 * Real.pi * Complex.I * ν_p * u) *
        star (p (u - t))) (nT + τ_p),
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (ν_p : ℂ) * ((u + (nT + τ_p) : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (ν_p : ℂ) * ((nT + τ_p : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (ν_p : ℂ) * (u : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [show u + (nT + τ_p) - nT - τ_p = u by ring,
    show u + (nT + τ_p) - t = u - (t - nT - τ_p) by ring, hexp]
  push_cast; ring

/-- Rigorous narrow-Doppler approximation bound (`OTFS.tex:52-57`, `eq:ambiguity_function`):
the error in replacing the ambiguity integral by `exp(2π i ν_p (nT + τ_p)) h(t - nT - τ_p)` is
bounded by `2π |ν_p| ∫ |u| ‖p(u) p*(u - (t - nT - τ_p))‖ du`. -/
theorem norm_ambiguity_sub_approx_le (p : ℝ → ℂ) (nT τ_p ν_p t : ℝ)
    (hf : MeasureTheory.Integrable (fun u ↦ p u * star (p (u - (t - nT - τ_p)))))
    (hmom : MeasureTheory.Integrable (fun u ↦ |u| * ‖p u * star (p (u - (t - nT - τ_p)))‖)) :
    ‖ambiguityIntegral p nT τ_p ν_p t -
        Complex.exp (2 * Real.pi * Complex.I * ν_p * (nT + τ_p)) *
          nyquistPulse p (t - nT - τ_p)‖ ≤
      2 * Real.pi * |ν_p| * ∫ u : ℝ, |u| * ‖p u * star (p (u - (t - nT - τ_p)))‖ := by
  have hexp_one : ∀ r : ℝ,
      ‖Complex.exp (2 * Real.pi * Complex.I * (ν_p : ℂ) * (r : ℂ))‖ = 1 := fun r ↦ by
    rw [show (2 : ℂ) * Real.pi * Complex.I * (ν_p : ℂ) * (r : ℂ) =
        ((2 * Real.pi * ν_p * r : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hg_int : MeasureTheory.Integrable
      (fun u : ℝ ↦ p u * Complex.exp (2 * Real.pi * Complex.I * ν_p * u) *
        star (p (u - (t - nT - τ_p)))) := by
    refine hf.mono ?_ (Filter.Eventually.of_forall fun u ↦ ?_)
    · rw [show (fun u : ℝ ↦ p u * Complex.exp (2 * Real.pi * Complex.I * ν_p * u) *
            star (p (u - (t - nT - τ_p)))) =
          fun u : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ν_p * u) *
            (p u * star (p (u - (t - nT - τ_p)))) by ext u; ring]
      exact (by fun_prop : Continuous fun u : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * ν_p * u)).aestronglyMeasurable.mul
        hf.aestronglyMeasurable
    · rw [show p u * Complex.exp (2 * Real.pi * Complex.I * ν_p * u) *
            star (p (u - (t - nT - τ_p))) =
          Complex.exp (2 * Real.pi * Complex.I * ν_p * u) *
            (p u * star (p (u - (t - nT - τ_p)))) by ring, norm_mul, hexp_one u, one_mul]
  have hdiff_int : MeasureTheory.Integrable
      (fun u : ℝ ↦ (Complex.exp (2 * Real.pi * Complex.I * ν_p * u) - 1) *
        (p u * star (p (u - (t - nT - τ_p))))) := by
    rw [show (fun u : ℝ ↦ (Complex.exp (2 * Real.pi * Complex.I * ν_p * u) - 1) *
          (p u * star (p (u - (t - nT - τ_p))))) =
        fun u : ℝ ↦ p u * Complex.exp (2 * Real.pi * Complex.I * ν_p * u) *
          star (p (u - (t - nT - τ_p))) - p u * star (p (u - (t - nT - τ_p))) by ext u; ring]
    exact hg_int.sub hf
  have hrewrite :
      ambiguityIntegral p nT τ_p ν_p t -
        Complex.exp (2 * Real.pi * Complex.I * ν_p * (nT + τ_p)) *
          nyquistPulse p (t - nT - τ_p) =
      Complex.exp (2 * Real.pi * Complex.I * ν_p * (nT + τ_p)) *
        ∫ u : ℝ, (Complex.exp (2 * Real.pi * Complex.I * ν_p * u) - 1) *
          (p u * star (p (u - (t - nT - τ_p)))) := by
    rw [ambiguity_eq_phase_mul_integral, nyquistPulse_apply, ← mul_sub,
      ← MeasureTheory.integral_sub hg_int hf]
    congr 1; exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by ring)
  have hexp_nt :
      ‖Complex.exp (2 * Real.pi * Complex.I * (ν_p : ℂ) * ((nT : ℂ) + (τ_p : ℂ)))‖ = 1 := by
    simpa [Complex.ofReal_add] using hexp_one (nT + τ_p)
  rw [hrewrite, norm_mul, hexp_nt, one_mul]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  have hpoint : ∀ u : ℝ,
      ‖(Complex.exp (2 * Real.pi * Complex.I * (ν_p : ℂ) * (u : ℂ)) - 1) *
          (p u * star (p (u - (t - nT - τ_p))))‖ ≤
        (2 * Real.pi * |ν_p|) * (|u| * ‖p u * star (p (u - (t - nT - τ_p)))‖) := fun u ↦ by
    have hphase : ‖Complex.exp (2 * Real.pi * Complex.I * (ν_p : ℂ) * (u : ℂ)) - 1‖ ≤
        2 * Real.pi * |ν_p| * |u| := by
      rw [show Complex.exp (2 * Real.pi * Complex.I * (ν_p : ℂ) * (u : ℂ)) =
          Complex.exp (Complex.I * ((2 * Real.pi * ν_p * u : ℝ) : ℂ)) by
        congr 1; push_cast; ring]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    rw [norm_mul]
    calc ‖Complex.exp (2 * Real.pi * Complex.I * (ν_p : ℂ) * (u : ℂ)) - 1‖ *
          ‖p u * star (p (u - (t - nT - τ_p)))‖
        ≤ (2 * Real.pi * |ν_p| * |u|) * ‖p u * star (p (u - (t - nT - τ_p)))‖ :=
          mul_le_mul_of_nonneg_right hphase (norm_nonneg _)
      _ = (2 * Real.pi * |ν_p|) * (|u| * ‖p u * star (p (u - (t - nT - τ_p)))‖) := by ring
  calc ∫ u : ℝ, ‖(Complex.exp (2 * Real.pi * Complex.I * ν_p * u) - 1) *
          (p u * star (p (u - (t - nT - τ_p))))‖
      ≤ ∫ u : ℝ, (2 * Real.pi * |ν_p|) * (|u| * ‖p u * star (p (u - (t - nT - τ_p)))‖) :=
        MeasureTheory.integral_mono hdiff_int.norm (hmom.const_mul _) hpoint
    _ = 2 * Real.pi * |ν_p| * ∫ u : ℝ, |u| * ‖p u * star (p (u - (t - nT - τ_p)))‖ :=
        MeasureTheory.integral_const_mul _ _

/-- Narrow-Doppler limit (`OTFS.tex:52-57`, `eq:ambiguity_function`): as `ν_p → 0`, the ambiguity
approximation residual vanishes. -/
theorem tendsto_ambiguity_sub_approx (p : ℝ → ℂ) (nT τ_p t : ℝ)
    (hf : MeasureTheory.Integrable (fun u ↦ p u * star (p (u - (t - nT - τ_p)))))
    (hmom : MeasureTheory.Integrable (fun u ↦ |u| * ‖p u * star (p (u - (t - nT - τ_p)))‖)) :
    Filter.Tendsto
      (fun ν_p : ℝ ↦ ambiguityIntegral p nT τ_p ν_p t -
        Complex.exp (2 * Real.pi * Complex.I * ν_p * (nT + τ_p)) *
          nyquistPulse p (t - nT - τ_p))
      (nhds 0) (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun ν_p ↦ norm_ambiguity_sub_approx_le p nT τ_p ν_p t hf hmom) ?_
  have hcont : Continuous
      (fun ν_p : ℝ ↦ 2 * Real.pi * |ν_p| *
        ∫ u : ℝ, |u| * ‖p u * star (p (u - (t - nT - τ_p)))‖) := by
    fun_prop
  simpa using hcont.tendsto 0

/-- Zero-Doppler specialization of `ambiguityIntegral`. -/
theorem ambiguityIntegral_zero_doppler (p : ℝ → ℂ) (nT τ_p t : ℝ) :
    ambiguityIntegral p nT τ_p 0 t = nyquistPulse p (t - nT - τ_p) := by
  rw [ambiguity_eq_phase_mul_integral]; simp [nyquistPulse_apply]

/-- Doppler resolution `Δν = 1 / (K L T)` (`OTFS.tex:75`, `eq:Doppler_res`). -/
noncomputable def dopplerResolution (K L : ℕ) (T : ℝ) : ℝ :=
  (K * L : ℝ)⁻¹ * T⁻¹

theorem dopplerResolution_def (K L : ℕ) (T : ℝ) :
    dopplerResolution K L T = (K * L : ℝ)⁻¹ * T⁻¹ := by rfl

@[simp]
theorem dopplerResolution_apply (K L : ℕ) (T : ℝ) :
    dopplerResolution K L T = (K * L : ℝ)⁻¹ * T⁻¹ := by rfl

/-- Delay-Doppler modulation sequence `u_p[n] = exp(2π i (k_p / (KL)) n)` (`OTFS.tex:70,129`). -/
noncomputable def ddModSeq (K L : ℕ) (k_p : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k_p : ℂ) * (n : ℂ) / ((K * L : ℕ) : ℂ))

theorem ddModSeq_def (K L : ℕ) (k_p : ℝ) :
    ddModSeq K L k_p = fun n : ℤ ↦
      Complex.exp (2 * Real.pi * Complex.I * (k_p : ℂ) * (n : ℂ) / ((K * L : ℕ) : ℂ)) := by rfl

@[simp]
theorem ddModSeq_apply (K L : ℕ) (k_p : ℝ) (n : ℤ) :
    ddModSeq K L k_p n =
      Complex.exp (2 * Real.pi * Complex.I * (k_p : ℂ) * (n : ℂ) / ((K * L : ℕ) : ℂ)) := by rfl

/-- Single-path linear convolution over `[-Lcp, K*L - 1]` (`OTFS.tex:70`, `eq:linConv`). -/
noncomputable def pathLinearConv (K L Lcp : ℕ) (k_p : ℝ) (h_p x : ℤ → ℂ) (m : ℤ) : ℂ :=
  ∑ n ∈ Finset.Ico (-(Lcp : ℤ)) ((K * L : ℕ) : ℤ), x n * ddModSeq K L k_p n * h_p (m - n)

theorem pathLinearConv_def (K L Lcp : ℕ) (k_p : ℝ) (h_p x : ℤ → ℂ) :
    pathLinearConv K L Lcp k_p h_p x = fun m ↦
      ∑ n ∈ Finset.Ico (-(Lcp : ℤ)) ((K * L : ℕ) : ℤ), x n * ddModSeq K L k_p n * h_p (m - n) := by
  rfl

@[simp]
theorem pathLinearConv_apply (K L Lcp : ℕ) (k_p : ℝ) (h_p x : ℤ → ℂ) (m : ℤ) :
    pathLinearConv K L Lcp k_p h_p x m =
      ∑ n ∈ Finset.Ico (-(Lcp : ℤ)) ((K * L : ℕ) : ℤ), x n * ddModSeq K L k_p n * h_p (m - n) := by
  rfl

/-- Multi-path sampled linear convolution output (`OTFS.tex:70`, `eq:linConv`, noiseless part). -/
noncomputable def sampledLinearConv (K L Lcp P : ℕ) (α : Fin P → ℂ) (k_p : Fin P → ℝ)
    (h_p : Fin P → ℤ → ℂ) (x : ℤ → ℂ) (m : ℤ) : ℂ :=
  ∑ p : Fin P, α p * pathLinearConv K L Lcp (k_p p) (h_p p) x m

theorem sampledLinearConv_def (K L Lcp P : ℕ) (α : Fin P → ℂ) (k_p : Fin P → ℝ)
    (h_p : Fin P → ℤ → ℂ) (x : ℤ → ℂ) :
    sampledLinearConv K L Lcp P α k_p h_p x = fun m ↦
      ∑ p : Fin P, α p * pathLinearConv K L Lcp (k_p p) (h_p p) x m := by rfl

@[simp]
theorem sampledLinearConv_apply (K L Lcp P : ℕ) (α : Fin P → ℂ) (k_p : Fin P → ℝ)
    (h_p : Fin P → ℤ → ℂ) (x : ℤ → ℂ) (m : ℤ) :
    sampledLinearConv K L Lcp P α k_p h_p x m =
      ∑ p : Fin P, α p * pathLinearConv K L Lcp (k_p p) (h_p p) x m := by rfl

/-- Sampling the narrow-Doppler matched-filter approximation at `(m + Lcp) T` yields
`sampledLinearConv` with constant phase absorbed into `α'` (`OTFS.tex:64-78`, `eq:linConv`). -/
theorem sampledApproxMF_eq_sampledLinearConv {K L : ℕ} [NeZero K] [NeZero L] (Lcp P : ℕ)
    {T : ℝ} (hT : T ≠ 0) (α α' : Fin P → ℂ) (τ ν k_p : Fin P → ℝ) (h : ℝ → ℂ)
    (h_p : Fin P → ℤ → ℂ) (x : ℤ → ℂ) (m : ℤ)
    (hν : ∀ p, ν p = k_p p * dopplerResolution K L T)
    (hα' : ∀ p, α' p = α p * Complex.exp (2 * Real.pi * Complex.I * ν p * ((Lcp : ℝ) * T + τ p)))
    (hh : ∀ p r, h_p p r = h ((r : ℝ) * T - τ p)) :
    ∑ p : Fin P, α p * ∑ n ∈ Finset.range (K * L + Lcp),
        x ((n : ℤ) - (Lcp : ℤ)) *
          Complex.exp (2 * Real.pi * Complex.I * ν p * ((n : ℝ) * T + τ p)) *
          h (((m + (Lcp : ℤ) : ℤ) : ℝ) * T - (n : ℝ) * T - τ p) =
      sampledLinearConv K L Lcp P α' k_p h_p x m := by
  rw [sampledLinearConv_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hα' p, mul_assoc, pathLinearConv_apply]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_bij (fun (n : ℕ) _ ↦ (n : ℤ) - (Lcp : ℤ))
    (fun n hn ↦ by rw [Finset.mem_range] at hn; rw [Finset.mem_Ico]; omega)
    (fun _ _ _ _ heq ↦ by omega)
    (fun r hr ↦ by
      rw [Finset.mem_Ico] at hr
      exact ⟨(r + Lcp).toNat, Finset.mem_range.mpr (by omega), by omega⟩)
    fun n _ ↦ ?_
  have hK : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  have hphase :
      Complex.exp (2 * Real.pi * Complex.I * (ν p : ℂ) * ((Lcp : ℂ) * T + τ p)) *
        ddModSeq K L (k_p p) ((n : ℤ) - (Lcp : ℤ)) =
      Complex.exp (2 * Real.pi * Complex.I * (ν p : ℂ) * ((n : ℂ) * T + τ p)) := by
    rw [ddModSeq_apply, ← Complex.exp_add]
    congr 1; rw [hν p, dopplerResolution_apply]; push_cast; field_simp [hK, hL, hTc]; ring
  have hh_eq :
      h (((m + (Lcp : ℤ) : ℤ) : ℝ) * T - (n : ℝ) * T - τ p) =
        h_p p (m - ((n : ℤ) - (Lcp : ℤ))) := by rw [hh p]; congr 1; push_cast; ring
  have hnorm : ∀ z w : ℂ,
      Complex.exp (2 * Real.pi * (Complex.I * z) * w) =
        Complex.exp (2 * Real.pi * Complex.I * z * w) := fun _ _ ↦ by ring_nf
  rw [hh_eq]; push_cast; simp only [hnorm]; rw [← hphase]; ring

end MatchedFilterAndAmbiguity

section WindowedPulseAndRaisedCosine

/-- Windowed sampled pulse `h_p[n]` restricted to `[-L T / 2, L T / 2)` (`OTFS.tex:82-87`,
`eq:pulse_per`). -/
noncomputable def windowedPulseSample (L : ℕ) (T τ_p : ℝ) (h : ℝ → ℂ) (n : ℤ) : ℂ :=
  if -(L : ℝ) * T / 2 ≤ (n : ℝ) * T - τ_p ∧ (n : ℝ) * T - τ_p < (L : ℝ) * T / 2 then
    h ((n : ℝ) * T - τ_p)
  else 0

theorem windowedPulseSample_def (L : ℕ) (T τ_p : ℝ) (h : ℝ → ℂ) :
    windowedPulseSample L T τ_p h = fun n : ℤ ↦
      if -(L : ℝ) * T / 2 ≤ (n : ℝ) * T - τ_p ∧ (n : ℝ) * T - τ_p < (L : ℝ) * T / 2 then
        h ((n : ℝ) * T - τ_p)
      else 0 := by rfl

@[simp]
theorem windowedPulseSample_apply (L : ℕ) (T τ_p : ℝ) (h : ℝ → ℂ) (n : ℤ) :
    windowedPulseSample L T τ_p h n =
      if -(L : ℝ) * T / 2 ≤ (n : ℝ) * T - τ_p ∧ (n : ℝ) * T - τ_p < (L : ℝ) * T / 2 then
        h ((n : ℝ) * T - τ_p)
      else 0 := by rfl

/-- Any two nonzero samples of `windowedPulseSample L T τ_p h` lie strictly less than `L` indices
apart when `0 < T`. -/
theorem windowedPulseSample_support_span {L : ℕ} {T : ℝ} (hT : 0 < T) (τ_p : ℝ) (h : ℝ → ℂ)
    {n₁ n₂ : ℤ} (h₁ : windowedPulseSample L T τ_p h n₁ ≠ 0)
    (h₂ : windowedPulseSample L T τ_p h n₂ ≠ 0) :
    n₁ - n₂ < (L : ℤ) := by
  simp only [windowedPulseSample_apply, ne_eq, ite_eq_right_iff, not_forall] at h₁ h₂
  rcases h₁ with ⟨⟨_, h1_hi⟩, _⟩
  rcases h₂ with ⟨⟨h2_lo, _⟩, _⟩
  have hreal : ((n₁ - n₂ : ℤ) : ℝ) * T < (L : ℝ) * T := by push_cast; linarith
  exact_mod_cast (by nlinarith : ((n₁ - n₂ : ℤ) : ℝ) < (L : ℝ))

/-- Raised cosine Nyquist pulse (`OTFS.tex:93`, `ex:pulse_periodic`) with removable-singularity
extension at `(2 β t / T)^2 = 1` where the limit equals `sinc(π t / T) * (π / 4)`. -/
noncomputable def raisedCosine (T β t : ℝ) : ℝ :=
  if (2 * β * t / T) ^ 2 = 1 then
    Real.sinc (Real.pi * (t / T)) * (Real.pi / 4)
  else
    Real.sinc (Real.pi * (t / T)) *
      (Real.cos (β * Real.pi * t / T) / (1 - (2 * β * t / T) ^ 2))

theorem raisedCosine_def (T β : ℝ) :
    raisedCosine T β = fun t ↦
      if (2 * β * t / T) ^ 2 = 1 then
        Real.sinc (Real.pi * (t / T)) * (Real.pi / 4)
      else
        Real.sinc (Real.pi * (t / T)) *
          (Real.cos (β * Real.pi * t / T) / (1 - (2 * β * t / T) ^ 2)) := by rfl

@[simp]
theorem raisedCosine_apply (T β t : ℝ) :
    raisedCosine T β t =
      if (2 * β * t / T) ^ 2 = 1 then
        Real.sinc (Real.pi * (t / T)) * (Real.pi / 4)
      else
        Real.sinc (Real.pi * (t / T)) *
          (Real.cos (β * Real.pi * t / T) / (1 - (2 * β * t / T) ^ 2)) := by rfl

theorem raisedCosine_zero (T β : ℝ) : raisedCosine T β 0 = 1 := by
  simp [raisedCosine_apply]

theorem raisedCosine_neg (T β t : ℝ) : raisedCosine T β (-t) = raisedCosine T β t := by
  simp only [raisedCosine_apply]
  rw [show (2 * β * (-t) / T) ^ 2 = (2 * β * t / T) ^ 2 by ring,
    show Real.sinc (Real.pi * (-t / T)) = Real.sinc (Real.pi * (t / T)) by
      rw [neg_div, mul_neg, Real.sinc_neg],
    show Real.cos (β * Real.pi * (-t) / T) = Real.cos (β * Real.pi * t / T) by
      rw [show β * Real.pi * (-t) / T = -(β * Real.pi * t / T) by ring, Real.cos_neg]]

/-- Exact value at the removable singularity `t = T / 2` for roll-off factor `β = 1`. -/
theorem raisedCosine_half_of_rolloff_one {T : ℝ} (hT : T ≠ 0) :
    raisedCosine T 1 (T / 2) = 1 / 2 := by
  rw [raisedCosine_apply]
  have hu : (2 * (1 : ℝ) * (T / 2) / T) ^ 2 = 1 := by field_simp [hT]
  have ht : (T / 2) / T = 1 / 2 := by field_simp [hT]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu h), ht,
    Real.sinc_of_ne_zero (by positivity : Real.pi * (1 / 2) ≠ 0),
    show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  field_simp [Real.pi_ne_zero]; norm_num

/-- Nyquist zero-ISI property of the raised cosine pulse (`OTFS.tex:90-94`, `ex:pulse_periodic`):
for `0 < T` and every `β : ℝ`, `raisedCosine T β (n * T) = δ[n]`. -/
theorem raisedCosine_int_mul {T : ℝ} (hT : 0 < T) (β : ℝ) (n : ℤ) :
    raisedCosine T β ((n : ℝ) * T) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, ↓reduceIte, raisedCosine_apply]
    have hdiv : (n : ℝ) * T / T = (n : ℝ) := mul_div_cancel_right₀ _ hT.ne'
    have harg : Real.pi * ((n : ℝ) * T / T) ≠ 0 := by
      rw [hdiv]; exact mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hn)
    have hsinc : Real.sinc (Real.pi * ((n : ℝ) * T / T)) = 0 := by
      rw [Real.sinc_of_ne_zero harg, hdiv, mul_comm, Real.sin_int_mul_pi, zero_div]
    simp [hsinc]

private noncomputable def raisedCosineFactor (v : ℝ) : ℝ :=
  if v ^ 2 = 1 then Real.pi / 4 else Real.cos (Real.pi / 2 * v) / (1 - v ^ 2)

private lemma continuous_raisedCosineFactor : Continuous raisedCosineFactor := by
  rw [continuous_iff_continuousAt]
  intro v
  rcases lt_trichotomy v 0 with hv_neg | rfl | hv_pos
  · have heq : Set.EqOn raisedCosineFactor
        (fun u ↦ Real.sinc (Real.pi / 2 * (1 + u)) * (Real.pi / 2 / (1 - u)))
        {u : ℝ | u < 0} := fun u (hu : u < 0) ↦ by
      have hu1 : 1 - u ≠ 0 := by linarith
      rw [raisedCosineFactor]
      by_cases husq : u ^ 2 = 1
      · have hum1 : u = -1 := by nlinarith
        subst hum1; simp; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h husq)]
        have hup1 : 1 + u ≠ 0 := fun h ↦ husq (by nlinarith)
        have harg : Real.pi / 2 * (1 + u) ≠ 0 := mul_ne_zero (by positivity) hup1
        rw [show Real.cos (Real.pi / 2 * u) = Real.sin (Real.pi / 2 * (1 + u)) by
          rw [← Real.cos_neg, show -(Real.pi / 2 * u) = Real.pi / 2 - Real.pi / 2 * (1 + u) by
            ring, Real.cos_pi_div_two_sub]]
        dsimp only; rw [Real.sinc_of_ne_zero harg]; field_simp [hu1, hup1]; ring
    have hcont : ContinuousOn
        (fun u : ℝ ↦ Real.sinc (Real.pi / 2 * (1 + u)) * (Real.pi / 2 / (1 - u)))
        {u : ℝ | u < 0} :=
      (Real.continuous_sinc.comp (by fun_prop)).continuousOn.mul
        (ContinuousOn.div continuousOn_const (by fun_prop) fun u (hu : u < 0) ↦ by linarith)
    exact (hcont.congr heq).continuousAt (isOpen_Iio.mem_nhds hv_neg)
  · have heq : Set.EqOn raisedCosineFactor (fun u ↦ Real.cos (Real.pi / 2 * u) / (1 - u ^ 2))
        {u : ℝ | u ^ 2 ≠ 1} := fun u (hu : u ^ 2 ≠ 1) ↦ by simp [raisedCosineFactor, hu]
    have hcont : ContinuousOn (fun u : ℝ ↦ Real.cos (Real.pi / 2 * u) / (1 - u ^ 2))
        {u : ℝ | u ^ 2 ≠ 1} :=
      ContinuousOn.div (Real.continuous_cos.comp (by fun_prop)).continuousOn (by fun_prop)
        fun u (hu : u ^ 2 ≠ 1) ↦ sub_ne_zero.mpr (Ne.symm hu)
    exact (hcont.congr heq).continuousAt
      ((isOpen_ne.preimage (by fun_prop)).mem_nhds (by norm_num : (0 : ℝ) ^ 2 ≠ 1))
  · have heq : Set.EqOn raisedCosineFactor
        (fun u ↦ Real.sinc (Real.pi / 2 * (1 - u)) * (Real.pi / 2 / (1 + u)))
        {u : ℝ | 0 < u} := fun u (hu : 0 < u) ↦ by
      have hup1 : 1 + u ≠ 0 := by linarith
      rw [raisedCosineFactor]
      by_cases husq : u ^ 2 = 1
      · have hu1 : u = 1 := by nlinarith
        subst hu1; simp; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h husq)]
        have hum1 : 1 - u ≠ 0 := fun h ↦ husq (by nlinarith)
        have harg : Real.pi / 2 * (1 - u) ≠ 0 := mul_ne_zero (by positivity) hum1
        rw [show Real.cos (Real.pi / 2 * u) = Real.sin (Real.pi / 2 * (1 - u)) by
          rw [show Real.pi / 2 * u = Real.pi / 2 - Real.pi / 2 * (1 - u) by ring,
            Real.cos_pi_div_two_sub]]
        dsimp only; rw [Real.sinc_of_ne_zero harg]; field_simp [hup1, hum1]; ring
    have hcont : ContinuousOn
        (fun u : ℝ ↦ Real.sinc (Real.pi / 2 * (1 - u)) * (Real.pi / 2 / (1 + u)))
        {u : ℝ | 0 < u} :=
      (Real.continuous_sinc.comp (by fun_prop)).continuousOn.mul
        (ContinuousOn.div continuousOn_const (by fun_prop) fun u (hu : 0 < u) ↦ by linarith)
    exact (hcont.congr heq).continuousAt (isOpen_Ioi.mem_nhds hv_pos)

/-- Continuity of `raisedCosine T β` everywhere, including across `2 β t / T = ±1`. -/
theorem continuous_raisedCosine (T β : ℝ) : Continuous (raisedCosine T β) := by
  have heq : raisedCosine T β =
      fun t ↦ Real.sinc (Real.pi * (t / T)) * raisedCosineFactor (2 * β * t / T) := by
    ext t; simp only [raisedCosine_apply, raisedCosineFactor]
    split_ifs <;> simp [show Real.pi / 2 * (2 * β * t / T) = β * Real.pi * t / T by ring]
  rw [heq]
  exact (Real.continuous_sinc.comp (by fun_prop)).mul
    (continuous_raisedCosineFactor.comp (by fun_prop))

end WindowedPulseAndRaisedCosine

section CircularEquivalence

/-- Single-path circular convolution over `[0, K*L - 1]` (`OTFS.tex:111`, `eq:y_p`). -/
noncomputable def pathCircularConv (K L : ℕ) (k_p : ℝ) (h_p x : ℤ → ℂ) (m : ℤ) : ℂ :=
  circConv (K * L) (fun n ↦ x n * ddModSeq K L k_p n) h_p m

theorem pathCircularConv_def (K L : ℕ) (k_p : ℝ) (h_p x : ℤ → ℂ) :
    pathCircularConv K L k_p h_p x =
      circConv (K * L) (fun n ↦ x n * ddModSeq K L k_p n) h_p := by rfl

@[simp]
theorem pathCircularConv_apply (K L : ℕ) (k_p : ℝ) (h_p x : ℤ → ℂ) (m : ℤ) :
    pathCircularConv K L k_p h_p x m =
      circConv (K * L) (fun n ↦ x n * ddModSeq K L k_p n) h_p m := by rfl

/-- Multi-path circular convolution approximation (`OTFS.tex:106,111`, `eq:circConv`, `eq:y_p`). -/
noncomputable def sampledCircularConv (K L P : ℕ) (α : Fin P → ℂ) (k_p : Fin P → ℝ)
    (h_p : Fin P → ℤ → ℂ) (x : ℤ → ℂ) (m : ℤ) : ℂ :=
  ∑ p : Fin P, α p * pathCircularConv K L (k_p p) (h_p p) x m

theorem sampledCircularConv_def (K L P : ℕ) (α : Fin P → ℂ) (k_p : Fin P → ℝ)
    (h_p : Fin P → ℤ → ℂ) (x : ℤ → ℂ) :
    sampledCircularConv K L P α k_p h_p x = fun m ↦
      ∑ p : Fin P, α p * pathCircularConv K L (k_p p) (h_p p) x m := by rfl

@[simp]
theorem sampledCircularConv_apply (K L P : ℕ) (α : Fin P → ℂ) (k_p : Fin P → ℝ)
    (h_p : Fin P → ℤ → ℂ) (x : ℤ → ℂ) (m : ℤ) :
    sampledCircularConv K L P α k_p h_p x m =
      ∑ p : Fin P, α p * pathCircularConv K L (k_p p) (h_p p) x m := by rfl

/-- When the Doppler index `k_p` is an integer, `ddModSeq K L (k_p : ℝ)` is `KL`-periodic. -/
theorem ddModSeq_periodic_of_int {K L : ℕ} [NeZero K] [NeZero L] (k_p : ℤ) :
    Function.Periodic (ddModSeq K L (k_p : ℝ)) (K * L : ℤ) := fun n ↦ by
  have hK : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  simp only [ddModSeq_apply]
  have harg :
      2 * Real.pi * Complex.I * ((k_p : ℝ) : ℂ) * ((n + (K * L : ℤ) : ℤ) : ℂ) /
          ((K * L : ℕ) : ℂ) =
        2 * Real.pi * Complex.I * ((k_p : ℝ) : ℂ) * (n : ℂ) / ((K * L : ℕ) : ℂ) +
          (k_p : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hK, hL]
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exact CP linear-to-circular equivalence for causal channel responses `h_lin` supported on
`[0, Lcp]` with `KL`-periodization `h_per`, assuming integer Doppler `k_p : ℤ` (`OTFS.tex:114`
repaired). -/
theorem pathLinearConv_eq_pathCircularConv_of_int {K L Lcp : ℕ} [NeZero K] [NeZero L]
    (hLcp : Lcp < K * L) {x h_lin h_per : ℤ → ℂ}
    (hx : Function.Periodic x (K * L : ℤ))
    (hsupp : ∀ r : ℤ, r < 0 ∨ (Lcp : ℤ) < r → h_lin r = 0)
    (hh_per : Function.Periodic h_per (K * L : ℤ))
    (hagree : ∀ r : ℤ, 0 ≤ r → r < (K * L : ℕ) → h_per r = h_lin r)
    (k_p : ℤ) {m : ℤ} (hm0 : 0 ≤ m) (hmKL : m < (K * L : ℕ)) :
    pathLinearConv K L Lcp (k_p : ℝ) h_lin x m =
      pathCircularConv K L (k_p : ℝ) h_per x m := by
  rw [pathLinearConv_apply, pathCircularConv_apply, circConv_apply]
  have hLcp_Z : (Lcp : ℤ) < ((K * L : ℕ) : ℤ) := by exact_mod_cast hLcp
  have hsub_Z : ((K * L - Lcp : ℕ) : ℤ) = ((K * L : ℕ) : ℤ) - (Lcp : ℤ) := by omega
  have hh_KL : Function.Periodic h_per ((K * L : ℕ) : ℤ) := by simpa [Nat.cast_mul] using hh_per
  have hx_KL : Function.Periodic x ((K * L : ℕ) : ℤ) := by simpa [Nat.cast_mul] using hx
  have hm_KL : Function.Periodic (ddModSeq K L (k_p : ℝ)) ((K * L : ℕ) : ℤ) := by
    simpa [Nat.cast_mul] using ddModSeq_periodic_of_int k_p
  rw [← (Finset.Ico_union_Ico_eq_Ico (show -(Lcp : ℤ) ≤ 0 by omega) (Int.natCast_nonneg _)),
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _), ← Nat.Ico_zero_eq_range,
    ← (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.sub_le (K * L) Lcp)),
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),
    (Finset.Ico_union_Ico_eq_Ico (Int.natCast_nonneg _)
      (by omega : ((K * L - Lcp : ℕ) : ℤ) ≤ ((K * L : ℕ) : ℤ))).symm,
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
  have hcp_reindex :
      ∑ n ∈ Finset.Ico (-(Lcp : ℤ)) 0, x n * ddModSeq K L (k_p : ℝ) n * h_lin (m - n) =
        ∑ q ∈ Finset.Ico (K * L - Lcp) (K * L),
          x (q : ℤ) * ddModSeq K L (k_p : ℝ) (q : ℤ) * h_lin (m - ((q : ℤ) - (K * L : ℕ))) := by
    refine Finset.sum_bij (fun n _ ↦ (n + (K * L : ℕ)).toNat)
      (fun n hn ↦ by rw [Finset.mem_Ico] at hn ⊢; omega)
      (fun n₁ hn₁ n₂ hn₂ _ ↦ by rw [Finset.mem_Ico] at hn₁ hn₂; omega)
      (fun q hq ↦ by
        rw [Finset.mem_Ico] at hq
        exact ⟨(q : ℤ) - (K * L : ℕ), Finset.mem_Ico.mpr (by omega), by omega⟩)
      fun n hn ↦ ?_
    rw [Finset.mem_Ico] at hn
    rw [show (((n + (K * L : ℕ)).toNat : ℕ) : ℤ) = n + (K * L : ℕ) by omega,
      hx_KL n, hm_KL n, show m - (n + (K * L : ℕ) - (K * L : ℕ)) = m - n by ring]
  have htail_reindex :
      ∑ n ∈ Finset.Ico ((K * L - Lcp : ℕ) : ℤ) ((K * L : ℕ) : ℤ),
          x n * ddModSeq K L (k_p : ℝ) n * h_lin (m - n) =
        ∑ q ∈ Finset.Ico (K * L - Lcp) (K * L),
          x (q : ℤ) * ddModSeq K L (k_p : ℝ) (q : ℤ) * h_lin (m - (q : ℤ)) :=
    Finset.sum_bij (fun n _ ↦ n.toNat)
      (fun n hn ↦ by rw [Finset.mem_Ico] at hn ⊢; omega)
      (fun n₁ hn₁ n₂ hn₂ _ ↦ by rw [Finset.mem_Ico] at hn₁ hn₂; omega)
      (fun q hq ↦ by
        rw [Finset.mem_Ico] at hq; exact ⟨(q : ℤ), Finset.mem_Ico.mpr (by omega), by omega⟩)
      fun n hn ↦ by rw [Finset.mem_Ico] at hn; rw [show ((n.toNat : ℕ) : ℤ) = n by omega]
  have hbody_reindex :
      ∑ n ∈ Finset.Ico 0 ((K * L - Lcp : ℕ) : ℤ),
          x n * ddModSeq K L (k_p : ℝ) n * h_lin (m - n) =
        ∑ q ∈ Finset.Ico 0 (K * L - Lcp),
          x (q : ℤ) * ddModSeq K L (k_p : ℝ) (q : ℤ) * h_per (m - (q : ℤ)) := by
    refine Finset.sum_bij (fun n _ ↦ n.toNat)
      (fun n hn ↦ by rw [Finset.mem_Ico] at hn ⊢; omega)
      (fun n₁ hn₁ n₂ hn₂ _ ↦ by rw [Finset.mem_Ico] at hn₁ hn₂; omega)
      (fun q hq ↦ by
        rw [Finset.mem_Ico] at hq; exact ⟨(q : ℤ), Finset.mem_Ico.mpr (by omega), by omega⟩)
      fun n hn ↦ ?_
    rw [Finset.mem_Ico] at hn; rw [show ((n.toNat : ℕ) : ℤ) = n by omega]
    by_cases hmn : 0 ≤ m - n
    · rw [hagree (m - n) hmn (by omega)]
    · rw [(hh_KL (m - n)).symm, hagree (m - n + (K * L : ℕ)) (by omega) (by omega),
        hsupp (m - n + (K * L : ℕ)) (Or.inr (by omega)), hsupp (m - n) (Or.inl (by omega))]
  have hwrap_sum :
      ∑ q ∈ Finset.Ico (K * L - Lcp) (K * L),
          x (q : ℤ) * ddModSeq K L (k_p : ℝ) (q : ℤ) * h_lin (m - ((q : ℤ) - (K * L : ℕ))) +
        ∑ q ∈ Finset.Ico (K * L - Lcp) (K * L),
          x (q : ℤ) * ddModSeq K L (k_p : ℝ) (q : ℤ) * h_lin (m - (q : ℤ)) =
        ∑ q ∈ Finset.Ico (K * L - Lcp) (K * L),
          x (q : ℤ) * ddModSeq K L (k_p : ℝ) (q : ℤ) * h_per (m - (q : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_Ico] at hq; rw [← mul_add]; congr 1
    by_cases hmq : 0 ≤ m - (q : ℤ)
    · rw [hagree (m - (q : ℤ)) hmq (by omega),
        hsupp (m - ((q : ℤ) - (K * L : ℕ))) (Or.inr (by omega)), zero_add]
    · rw [show h_per (m - (q : ℤ)) = h_per (m - ((q : ℤ) - (K * L : ℕ))) by
          rw [show m - ((q : ℤ) - (K * L : ℕ)) = (m - (q : ℤ)) + (K * L : ℕ) by ring, hh_KL],
        hagree (m - ((q : ℤ) - (K * L : ℕ))) (by omega) (by omega),
        hsupp (m - (q : ℤ)) (Or.inl (by omega)), add_zero]
  rw [hcp_reindex, htail_reindex, hbody_reindex, add_left_comm, hwrap_sum]

/-- Integer-delay, integer-Doppler exact CP equivalence (`OTFS.tex:114` repaired):
when `n_p ≤ Lcp < K * L` and `k_p : ℤ`, linear convolution with `δ[· - n_p]` equals circular
convolution with `periodicDelta (K * L) (· - n_p)` for all `0 ≤ m < K * L`. -/
theorem pathLinearConv_kroneckerDelta_eq_pathCircularConv {K L Lcp n_p : ℕ}
    [NeZero K] [NeZero L] (hn_p : n_p ≤ Lcp) (hLcp : Lcp < K * L) {x : ℤ → ℂ}
    (hx : Function.Periodic x (K * L : ℤ)) (k_p : ℤ) {m : ℤ} (hm0 : 0 ≤ m)
    (hmKL : m < (K * L : ℕ)) :
    pathLinearConv K L Lcp (k_p : ℝ) (fun r ↦ kroneckerDelta (r - (n_p : ℤ))) x m =
      pathCircularConv K L (k_p : ℝ) (fun r ↦ periodicDelta (K * L) (r - (n_p : ℤ))) x m := by
  refine pathLinearConv_eq_pathCircularConv_of_int hLcp hx ?_ ?_ ?_ k_p hm0 hmKL
  · intro r hr
    simp [kroneckerDelta_apply, show r - (n_p : ℤ) ≠ 0 by rcases hr with h | h <;> omega]
  · intro r
    simp only [periodicDelta_apply]
    have hd : ((K * L : ℕ) : ℤ) ∣ (r + (K * L : ℤ) - (n_p : ℤ)) ↔
        ((K * L : ℕ) : ℤ) ∣ (r - (n_p : ℤ)) := by
      rw [show r + (K * L : ℤ) - (n_p : ℤ) = (r - (n_p : ℤ)) + ((K * L : ℕ) : ℤ) by
        push_cast; ring]
      exact dvd_add_left (dvd_refl _)
    rw [if_congr hd rfl rfl]
  · intro r hr0 hrKL
    simp only [periodicDelta_apply, kroneckerDelta_apply]
    have hdvd_iff : ((K * L : ℕ) : ℤ) ∣ (r - (n_p : ℤ)) ↔ r - (n_p : ℤ) = 0 := by
      refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h0 ↦ by rw [h0]; exact dvd_zero _⟩
      have hnp_lt : (n_p : ℤ) < (K * L : ℕ) := by omega
      by_contra hne
      have hq0 : q ≠ 0 := fun h0 ↦ by subst h0; simp only [mul_zero] at hq; exact hne hq
      rcases Int.lt_or_lt_of_ne hq0 with hneg | hpos
      · have : q ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ q := by omega
        nlinarith
    rw [if_congr hdvd_iff rfl rfl]

/-- Exact wrap-around phase discrepancy when `0 ≤ m < n_p` and `k_p : ℝ` is arbitrary:
`pathCircularConv = exp(2π i k_p) * pathLinearConv`, showing why integer Doppler `k_p ∈ ℤ` is
required for `OTFS.tex:114` to hold on `[0, n_p)`. -/
theorem pathCircularConv_kroneckerDelta_eq_exp_mul_pathLinearConv {K L Lcp n_p : ℕ}
    [NeZero K] [NeZero L] (hn_p : n_p ≤ Lcp) (hLcp : Lcp < K * L) {x : ℤ → ℂ}
    (hx : Function.Periodic x (K * L : ℤ)) (k_p : ℝ) {m : ℤ} (hm0 : 0 ≤ m)
    (hmn : m < (n_p : ℤ)) :
    pathCircularConv K L k_p (fun r ↦ periodicDelta (K * L) (r - (n_p : ℤ))) x m =
      Complex.exp (2 * Real.pi * Complex.I * (k_p : ℂ)) *
        pathLinearConv K L Lcp k_p (fun r ↦ kroneckerDelta (r - (n_p : ℤ))) x m := by
  have hK : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hnp_KL : (n_p : ℤ) < (K * L : ℕ) := by exact_mod_cast lt_of_le_of_lt hn_p hLcp
  have hlin_val :
      pathLinearConv K L Lcp k_p (fun r ↦ kroneckerDelta (r - (n_p : ℤ))) x m =
        x (m - (n_p : ℤ)) * ddModSeq K L k_p (m - (n_p : ℤ)) := by
    rw [pathLinearConv_apply, Finset.sum_eq_single (m - (n_p : ℤ))]
    · simp [kroneckerDelta_apply]
    · intro n _ hne; simp [kroneckerDelta_apply, show m - n - (n_p : ℤ) ≠ 0 by omega]
    · intro hmem; exact False.elim (hmem (Finset.mem_Ico.mpr (by omega)))
  have hcirc_val :
      pathCircularConv K L k_p (fun r ↦ periodicDelta (K * L) (r - (n_p : ℤ))) x m =
        x (m - (n_p : ℤ) + (K * L : ℕ)) *
          ddModSeq K L k_p (m - (n_p : ℤ) + (K * L : ℕ)) := by
    set q₀ : ℕ := (m - (n_p : ℤ) + (K * L : ℕ)).toNat
    have hq₀_Z : (q₀ : ℤ) = m - (n_p : ℤ) + (K * L : ℕ) := by omega
    rw [pathCircularConv_apply, circConv_apply, Finset.sum_eq_single q₀]
    · have hd : ((K * L : ℕ) : ℤ) ∣ (m - (q₀ : ℤ) - (n_p : ℤ)) := ⟨-1, by rw [hq₀_Z]; ring⟩
      rw [periodicDelta_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hd h), mul_one, hq₀_Z]
    · intro q hq hne
      have hqKL : (q : ℤ) < (K * L : ℕ) := Int.ofNat_lt.mpr (Finset.mem_range.mp hq)
      have hnd : ¬ ((K * L : ℕ) : ℤ) ∣ (m - (q : ℤ) - (n_p : ℤ)) := by
        rintro ⟨c, hc⟩
        apply hne
        have hc_eq : c = -1 := by
          by_contra hnc
          rcases Int.lt_or_lt_of_ne hnc with hlt | hgt
          · have : c ≤ -2 := by omega
            nlinarith
          · have : 0 ≤ c := by omega
            nlinarith
        subst hc_eq; omega
      rw [periodicDelta_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hnd), mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
  have hx_per : x (m - (n_p : ℤ) + (K * L : ℕ)) = x (m - (n_p : ℤ)) := by
    simpa [Nat.cast_mul] using hx (m - (n_p : ℤ))
  have hmod_phase : ddModSeq K L k_p (m - (n_p : ℤ) + (K * L : ℕ)) =
      Complex.exp (2 * Real.pi * Complex.I * (k_p : ℂ)) *
        ddModSeq K L k_p (m - (n_p : ℤ)) := by
    simp only [ddModSeq_apply, ← Complex.exp_add]; congr 1; push_cast; field_simp [hK, hL]; ring
  rw [hcirc_val, hlin_val, hx_per, hmod_phase]; ring

/-- Explicit counterexample to `OTFS.tex:114` for fractional Doppler `k_p = 1 / 2`: with
`L = 2, K = 2, Lcp = 1, n_p = 1`, `x ≡ 1`, and `m = 0`, linear and circular convolutions differ
by a sign. -/
theorem pathLinearConv_ne_pathCircularConv_of_half_doppler :
    pathLinearConv 2 2 1 (1 / 2) (fun r ↦ kroneckerDelta (r - 1)) (fun _ ↦ 1) 0 ≠
      pathCircularConv 2 2 (1 / 2) (fun r ↦ periodicDelta 4 (r - 1)) (fun _ ↦ 1) 0 := by
  have heq := pathCircularConv_kroneckerDelta_eq_exp_mul_pathLinearConv (K := 2) (L := 2)
    (Lcp := 1) (n_p := 1) (x := fun _ ↦ (1 : ℂ)) (le_refl 1) (by omega) (fun _ ↦ rfl)
    (1 / 2) (le_refl 0) (by omega)
  have hexp : Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
    rw [show (2 : ℂ) * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]
  rw [show (2 * 2 : ℕ) = 4 by norm_num, show ((1 : ℕ) : ℤ) = 1 by rfl, hexp, neg_one_mul] at heq
  have hlin :
      pathLinearConv 2 2 1 (1 / 2) (fun r ↦ kroneckerDelta (r - 1)) (fun _ ↦ 1) 0 =
        ddModSeq 2 2 (1 / 2) (-1) := by
    rw [pathLinearConv_apply, Finset.sum_eq_single (-1)]
    · simp [kroneckerDelta_apply]
    · intro b _ hb
      rw [one_mul, kroneckerDelta_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : b = -1) hb), mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_Ico.mpr (by omega)))
  intro hcontra
  have hzero : ddModSeq 2 2 (1 / 2) (-1) = 0 := by
    have h2 : (2 : ℂ) * ddModSeq 2 2 (1 / 2) (-1) = 0 := by
      rw [← hlin]; linear_combination hcontra + heq
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [ddModSeq_apply] at hzero
  exact Complex.exp_ne_zero _ hzero

/-- Without wrap-around (`Lcp ≤ m < K * L`), linear and circular convolution agree for arbitrary
real Doppler `k_p : ℝ` and arbitrary `x : ℤ → ℂ`. -/
theorem pathLinearConv_eq_of_support_le_Lcp {K L Lcp : ℕ} {h_lin h_per : ℤ → ℂ}
    (hsupp : ∀ r : ℤ, r < 0 ∨ (Lcp : ℤ) < r → h_lin r = 0)
    (hh_per : Function.Periodic h_per (K * L : ℤ))
    (hagree : ∀ r : ℤ, 0 ≤ r → r < (K * L : ℕ) → h_per r = h_lin r)
    (k_p : ℝ) (x : ℤ → ℂ) {m : ℤ} (hmLcp : (Lcp : ℤ) ≤ m) (hmKL : m < (K * L : ℕ)) :
    pathLinearConv K L Lcp k_p h_lin x m = pathCircularConv K L k_p h_per x m := by
  rw [pathLinearConv_apply, pathCircularConv_apply, circConv_apply]
  have hh_KL : Function.Periodic h_per ((K * L : ℕ) : ℤ) := by simpa [Nat.cast_mul] using hh_per
  rw [← (Finset.Ico_union_Ico_eq_Ico (show -(Lcp : ℤ) ≤ 0 by omega) (Int.natCast_nonneg _)),
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
  have hcp_zero :
      ∑ n ∈ Finset.Ico (-(Lcp : ℤ)) 0, x n * ddModSeq K L k_p n * h_lin (m - n) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      rw [Finset.mem_Ico] at hn; rw [hsupp (m - n) (Or.inr (by omega)), mul_zero]
  rw [hcp_zero, zero_add]
  refine Finset.sum_bij (fun n _ ↦ n.toNat)
    (fun n hn ↦ by rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega)
    (fun n₁ hn₁ n₂ hn₂ _ ↦ by rw [Finset.mem_Ico] at hn₁ hn₂; omega)
    (fun q hq ↦ by
      rw [Finset.mem_range] at hq; exact ⟨(q : ℤ), Finset.mem_Ico.mpr (by omega), by omega⟩)
    fun n hn ↦ ?_
  rw [Finset.mem_Ico] at hn; rw [show ((n.toNat : ℕ) : ℤ) = n by omega]
  by_cases hmn : 0 ≤ m - n
  · rw [hagree (m - n) hmn (by omega)]
  · rw [(hh_KL (m - n)).symm, hagree (m - n + (K * L : ℕ)) (by omega) (by omega),
      hsupp (m - n + (K * L : ℕ)) (Or.inr (by omega)), hsupp (m - n) (Or.inl (by omega))]

/-- Non-wrap-around integer-delay CP equivalence (`OTFS.tex:114`): when `n_p ≤ m < K * L`, linear
convolution with `δ[· - n_p]` equals circular convolution with `periodicDelta (K * L) (· - n_p)`
for arbitrary `Lcp : ℕ`, arbitrary real Doppler `k_p : ℝ`, and arbitrary `x`. -/
theorem pathLinearConv_kroneckerDelta_eq_pathCircularConv_of_ge {K L Lcp n_p : ℕ}
    (k_p : ℝ) (x : ℤ → ℂ) {m : ℤ} (hm : (n_p : ℤ) ≤ m) (hmKL : m < (K * L : ℕ)) :
    pathLinearConv K L Lcp k_p (fun r ↦ kroneckerDelta (r - (n_p : ℤ))) x m =
      pathCircularConv K L k_p (fun r ↦ periodicDelta (K * L) (r - (n_p : ℤ))) x m := by
  have hlin :
      pathLinearConv K L Lcp k_p (fun r ↦ kroneckerDelta (r - (n_p : ℤ))) x m =
        x (m - (n_p : ℤ)) * ddModSeq K L k_p (m - (n_p : ℤ)) := by
    rw [pathLinearConv_apply, Finset.sum_eq_single (m - (n_p : ℤ))]
    · simp [kroneckerDelta_apply]
    · intro n _ hne; simp [kroneckerDelta_apply, show m - n - (n_p : ℤ) ≠ 0 by omega]
    · intro hmem; exact False.elim (hmem (Finset.mem_Ico.mpr (by omega)))
  have hcirc :
      pathCircularConv K L k_p (fun r ↦ periodicDelta (K * L) (r - (n_p : ℤ))) x m =
        x (m - (n_p : ℤ)) * ddModSeq K L k_p (m - (n_p : ℤ)) := by
    set q₀ : ℕ := (m - (n_p : ℤ)).toNat
    have hq₀_Z : (q₀ : ℤ) = m - (n_p : ℤ) := by omega
    rw [pathCircularConv_apply, circConv_apply, Finset.sum_eq_single q₀]
    · simp [periodicDelta_apply, hq₀_Z]
    · intro q hq hne
      have hqKL : (q : ℤ) < (K * L : ℕ) := Int.ofNat_lt.mpr (Finset.mem_range.mp hq)
      have hnd : ¬ ((K * L : ℕ) : ℤ) ∣ (m - (q : ℤ) - (n_p : ℤ)) := by
        rintro ⟨c, hc⟩
        apply hne
        have hc0 : c = 0 := by
          by_contra hnc
          rcases Int.lt_or_lt_of_ne hnc with hlt | hgt
          · have : c ≤ -1 := by omega
            nlinarith
          · have : 1 ≤ c := by omega
            nlinarith
        subst hc0; omega
      rw [periodicDelta_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hnd), mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
  rw [hlin, hcirc]

end CircularEquivalence

section DelayDopplerIO

/-- Linearity of the DZT over the scatterer paths and additive noise (`OTFS.tex:120`,
`eq:DD_rx`). -/
theorem dzt_ddRxSignal (L K P : ℕ) (α : Fin P → ℂ) (y_p : Fin P → ℤ → ℂ) (w : ℤ → ℂ)
    (n k : ℤ) :
    dzt L K (fun m ↦ (∑ p : Fin P, α p * y_p p m) + w m) n k =
      (∑ p : Fin P, α p * dzt L K (y_p p) n k) + dzt L K w n k := by
  simp only [dzt_apply, Finset.sum_add_distrib, mul_add, add_mul, Finset.mul_sum]
  congr 1
  trans ∑ i ∈ Finset.range K, ∑ p : Fin P,
      α p * ((Real.sqrt K : ℂ)⁻¹ *
        (y_p p (n + (i : ℤ) * (L : ℤ)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / (K : ℂ)))))
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  · exact Finset.sum_comm

/-- Delay-Doppler input-output relation for a single scattering path (`OTFS.tex:131-134`,
`eq:dzt_conv`): modulation convolution in Doppler `k` followed by circular convolution in delay `n`.
-/
theorem dzt_pathCircularConv {L K : ℕ} [NeZero L] [NeZero K] (k_p : ℝ)
    {h_p : ℤ → ℂ} (hh_p : Function.Periodic h_p (K * L : ℤ)) (x : ℤ → ℂ) (n k : ℤ) :
    dzt L K (pathCircularConv K L k_p h_p x) n k =
      ∑ m ∈ Finset.range L,
        (∑ l ∈ Finset.range K, dzt L K x m l * dzt L K (ddModSeq K L k_p) m (k - l)) *
          dzt L K h_p (n - m) k := by
  have hsqrtK : (Real.sqrt K : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos K))).ne'
  rw [pathCircularConv_def, dzt_circConv _ hh_p n k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [dzt_mul L K x (ddModSeq K L k_p) m k]
  calc (Real.sqrt K : ℂ) *
        (((Real.sqrt K : ℂ)⁻¹ *
          ∑ l ∈ Finset.range K, dzt L K x m l * dzt L K (ddModSeq K L k_p) m (k - l)) *
            dzt L K h_p (n - m) k)
      = ((Real.sqrt K : ℂ) * (Real.sqrt K : ℂ)⁻¹) *
          ((∑ l ∈ Finset.range K, dzt L K x m l * dzt L K (ddModSeq K L k_p) m (k - l)) *
            dzt L K h_p (n - m) k) := by ring
    _ = (∑ l ∈ Finset.range K, dzt L K x m l * dzt L K (ddModSeq K L k_p) m (k - l)) *
          dzt L K h_p (n - m) k := by rw [mul_inv_cancel₀ hsqrtK, one_mul]

/-- Full multi-path DD input-output relation (`OTFS.tex:120,131-134`,
`eq:DD_rx` + `eq:dzt_conv`). -/
theorem dzt_sampledCircularConv_add_noise {L K : ℕ} [NeZero L] [NeZero K] (P : ℕ)
    (α : Fin P → ℂ) (k_p : Fin P → ℝ) {h_p : Fin P → ℤ → ℂ}
    (hh_p : ∀ p : Fin P, Function.Periodic (h_p p) (K * L : ℤ))
    (x w : ℤ → ℂ) (n k : ℤ) :
    dzt L K (fun m ↦ sampledCircularConv K L P α k_p h_p x m + w m) n k =
      (∑ p : Fin P, α p * ∑ m ∈ Finset.range L,
        (∑ l ∈ Finset.range K, dzt L K x m l * dzt L K (ddModSeq K L (k_p p)) m (k - l)) *
          dzt L K (h_p p) (n - m) k) +
        dzt L K w n k := by
  have heq :
      (fun m ↦ sampledCircularConv K L P α k_p h_p x m + w m) =
        fun m ↦ (∑ p : Fin P, α p * pathCircularConv K L (k_p p) (h_p p) x m) + w m := rfl
  rw [heq, dzt_ddRxSignal]
  congr 1
  exact Finset.sum_congr rfl fun p _ ↦ by rw [dzt_pathCircularConv (k_p p) (hh_p p)]

end DelayDopplerIO

section GaussianNoiseUnitarity

/-- Unitary Discrete Zak Transform linear operator on `Fin L × Fin K → ℂ`, sending
`(n, l) ↦ x[n+lL]` to `(n, k) ↦ Z_x^{(L,K)}[n,k]` (`OTFS.tex:140`). -/
noncomputable def dztMatrix (L K : ℕ) : Matrix (Fin L × Fin K) (Fin L × Fin K) ℂ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then
      (Real.sqrt K : ℂ)⁻¹ *
        Complex.exp (-(2 * Real.pi * Complex.I * (p.2 : ℂ) * (q.2 : ℂ) / (K : ℂ)))
    else 0

theorem dztMatrix_def (L K : ℕ) :
    dztMatrix L K = Matrix.of fun p q ↦
      if p.1 = q.1 then
        (Real.sqrt K : ℂ)⁻¹ *
          Complex.exp (-(2 * Real.pi * Complex.I * (p.2 : ℂ) * (q.2 : ℂ) / (K : ℂ)))
      else 0 := by rfl

@[simp]
theorem dztMatrix_apply (L K : ℕ) (p q : Fin L × Fin K) :
    dztMatrix L K p q =
      if p.1 = q.1 then
        (Real.sqrt K : ℂ)⁻¹ *
          Complex.exp (-(2 * Real.pi * Complex.I * (p.2 : ℂ) * (q.2 : ℂ) / (K : ℂ)))
      else 0 := by rfl

/-- Applying `dztMatrix L K` to the reshaped vector `(n, l) ↦ w[n + l L]` computes `dzt L K w`. -/
theorem dztMatrix_mulVec_eq_dzt (L K : ℕ) (w : ℤ → ℂ) (p : Fin L × Fin K) :
    (dztMatrix L K *ᵥ fun q : Fin L × Fin K ↦ w ((q.1 : ℤ) + (q.2 : ℤ) * (L : ℤ))) p =
      dzt L K w p.1 p.2 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hinner : ∀ x : Fin L,
      (∑ y : Fin K, dztMatrix L K p (x, y) * w ((x : ℤ) + (y : ℤ) * (L : ℤ))) =
        if x = p.1 then
          ∑ y : Fin K, (Real.sqrt K : ℂ)⁻¹ *
            Complex.exp (-(2 * Real.pi * Complex.I * (p.2 : ℂ) * (y : ℂ) / (K : ℂ))) *
            w ((p.1 : ℤ) + (y : ℤ) * (L : ℤ))
        else 0 := fun x ↦ by
    by_cases hx : x = p.1
    · subst hx; simp [dztMatrix_apply]
    · simp [dztMatrix_apply, Ne.symm hx, hx]
  simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [dzt_apply, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun y _ ↦ by push_cast; ring

/-- Row-orthonormality / unitarity of `dztMatrix L K` (`dztMatrix L K * (dztMatrix L K)ᴴ = 1`). -/
theorem dztMatrix_mul_conjTranspose (L K : ℕ) [NeZero K] :
    dztMatrix L K * (dztMatrix L K)ᴴ = 1 := by
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hK : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hsq : (Real.sqrt K : ℂ)⁻¹ * (starRingEnd ℂ) (Real.sqrt K : ℂ)⁻¹ = (K : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg K), Complex.ofReal_natCast]
  by_cases hpq1 : p.1 = q.1
  · have hrow : ∀ x : Fin L,
        (∑ y : Fin K, dztMatrix L K p (x, y) * ((dztMatrix L K)ᴴ) (x, y) q) =
          if x = p.1 then
            ∑ y : Fin K, (K : ℂ)⁻¹ *
              Complex.exp (-(2 * Real.pi * Complex.I * (((p.2 : ℤ) - (q.2 : ℤ) : ℤ) : ℂ) *
                (y : ℂ) / (K : ℂ)))
          else 0 := fun x ↦ by
      by_cases hx : x = p.1
      · subst hx
        simp only [↓reduceIte, Matrix.conjTranspose_apply, dztMatrix_apply, hpq1,
          Complex.star_def, map_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← Complex.exp_conj,
          show ((Real.sqrt K : ℂ)⁻¹ *
                Complex.exp (-(2 * Real.pi * Complex.I * (p.2 : ℂ) * (y : ℂ) / (K : ℂ)))) *
              ((starRingEnd ℂ) (Real.sqrt K : ℂ)⁻¹ *
                Complex.exp ((starRingEnd ℂ)
                  (-(2 * Real.pi * Complex.I * (q.2 : ℂ) * (y : ℂ) / (K : ℂ))))) =
            ((Real.sqrt K : ℂ)⁻¹ * (starRingEnd ℂ) (Real.sqrt K : ℂ)⁻¹) *
              (Complex.exp (-(2 * Real.pi * Complex.I * (p.2 : ℂ) * (y : ℂ) / (K : ℂ))) *
                Complex.exp ((starRingEnd ℂ)
                  (-(2 * Real.pi * Complex.I * (q.2 : ℂ) * (y : ℂ) / (K : ℂ))))) by ring,
          hsq, ← Complex.exp_add]
        congr 2
        simp only [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          map_natCast]
        push_cast; ring
      · simp [dztMatrix_apply, Ne.symm hx, hx]
    simp only [hrow, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    have hsum := sum_exp_neg_two_pi_I_mul_div K ((p.2 : ℤ) - (q.2 : ℤ))
    rw [← Fin.sum_univ_eq_sum_range] at hsum
    rw [hsum, periodicDelta_apply]
    have hdvd_iff : (K : ℤ) ∣ ((p.2 : ℤ) - (q.2 : ℤ)) ↔ p.2 = q.2 := by
      refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h2 ↦ by rw [h2, sub_self]; exact dvd_zero _⟩
      by_contra hne
      have hc0 : c ≠ 0 := fun h0 ↦ by
        subst h0; simp only [mul_zero] at hc; exact hne (Fin.ext (by omega))
      have hp2 : (p.2 : ℤ) < K := Int.ofNat_lt.mpr p.2.isLt
      have hq2 : (q.2 : ℤ) < K := Int.ofNat_lt.mpr q.2.isLt
      rcases Int.lt_or_lt_of_ne hc0 with hneg | hpos
      · have : c ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ c := by omega
        nlinarith
    by_cases hpq2 : p.2 = q.2
    · have hpq : p = q := Prod.ext hpq1 hpq2
      subst hpq; simp [inv_mul_cancel₀ hK]
    · have hpq : p ≠ q := fun h ↦ hpq2 (congrArg Prod.snd h)
      have hnd : ¬ (K : ℤ) ∣ ((p.2 : ℤ) - (q.2 : ℤ)) := mt hdvd_iff.mp hpq2
      simp only [hnd, ↓reduceIte, mul_zero, Matrix.one_apply_ne hpq]
  · have hzero :
        (∑ x : Fin L, ∑ y : Fin K, dztMatrix L K p (x, y) * ((dztMatrix L K)ᴴ) (x, y) q) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by
        by_cases hx : p.1 = x
        · have hqx : q.1 ≠ x := fun h ↦ hpq1 (hx.trans h.symm)
          simp [Matrix.conjTranspose_apply, dztMatrix_apply, hqx]
        · simp [dztMatrix_apply, hx]
    rw [hzero, Matrix.one_apply_ne (fun h ↦ hpq1 (congrArg Prod.fst h))]

/-- Two-sided unitarity `(dztMatrix L K)ᴴ * dztMatrix L K = 1`. -/
theorem conjTranspose_mul_dztMatrix (L K : ℕ) [NeZero K] :
    (dztMatrix L K)ᴴ * dztMatrix L K = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin L × Fin K))).mp
    (dztMatrix_mul_conjTranspose L K)

/-- Complex Gaussian noise invariance under the DZT (`OTFS.tex:140`): if the time-domain noise
vector is distributed as `CN(0, N₀ I)`, then its DZT `dztMatrix L K *ᵥ z` is also distributed as
`CN(0, N₀ I)`. -/
theorem noise_dzt_properComplexGaussian (L K : ℕ) [NeZero K] {N₀ : ℝ} (hN0 : 0 ≤ N₀) :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin L × Fin K → ℂ)
        ((N₀ : ℂ) • (1 : Matrix (Fin L × Fin K) (Fin L × Fin K) ℂ))).map
        (fun z ↦ dztMatrix L K *ᵥ z) =
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin L × Fin K → ℂ)
        ((N₀ : ℂ) • (1 : Matrix (Fin L × Fin K) (Fin L × Fin K) ℂ)) := by
  have hC : ((N₀ : ℂ) • (1 : Matrix (Fin L × Fin K) (Fin L × Fin K) ℂ)).PosSemidef := by
    have hsmul : (N₀ : ℂ) • (1 : Matrix (Fin L × Fin K) (Fin L × Fin K) ℂ) =
        N₀ • (1 : Matrix (Fin L × Fin K) (Fin L × Fin K) ℂ) := by
      ext p q; simp [Complex.real_smul]
    rw [hsmul]; exact Matrix.PosSemidef.one.smul hN0
  have hmap : (fun z : Fin L × Fin K → ℂ ↦ dztMatrix L K *ᵥ z) =
      fun z ↦ dztMatrix L K *ᵥ z + 0 := funext fun _ ↦ by simp
  rw [hmap, TauCeti.Probability.map_affine_properComplexGaussianMeasure 0 hC (dztMatrix L K) 0,
    Matrix.mulVec_zero, add_zero, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    dztMatrix_mul_conjTranspose L K]

/-- Joint non-vacuity witness on `L = 2, K = 2, Lcp = 1, T = 1` instantiating the raised-cosine
Nyquist pulse, CP linear-to-circular equivalence, nonzero DD output, and i.i.d. `CN(0, 1)` noise
invariance simultaneously. -/
theorem otfsChannel_joint_nonvacuity :
    let α : Fin 1 → ℂ := ![1]
    let k_p : Fin 1 → ℝ := ![0]
    let h_lin : Fin 1 → ℤ → ℂ := fun _ r ↦ kroneckerDelta (r - 1)
    let h_per : Fin 1 → ℤ → ℂ := fun _ r ↦ periodicDelta 4 (r - 1)
    let x : ℤ → ℂ := fun n ↦ if (4 : ℤ) ∣ n then 1 else 0
    (raisedCosine 1 (1 / 2) 0 = 1) ∧
      (∀ n : ℤ, n ≠ 0 → raisedCosine 1 (1 / 2) (n : ℝ) = 0) ∧
      (∀ m : ℤ, 0 ≤ m → m < 4 →
        sampledLinearConv 2 2 1 1 α k_p h_lin x m =
          sampledCircularConv 2 2 1 α k_p h_per x m) ∧
      (sampledCircularConv 2 2 1 α k_p h_per x 1 = 1) ∧
      (dzt 2 2 (sampledCircularConv 2 2 1 α k_p h_per x) 1 0 = (Real.sqrt 2 : ℂ)⁻¹) ∧
      ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 2 × Fin 2 → ℂ)
          ((1 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))).map
          (fun z ↦ dztMatrix 2 2 *ᵥ z) =
        TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 2 × Fin 2 → ℂ)
          ((1 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))) := by
  intro α k_p h_lin h_per x
  have hx_per : Function.Periodic x ((2 * 2 : ℕ) : ℤ) := fun n ↦ by
    simp only [x]
    have hd : (4 : ℤ) ∣ n + ((2 * 2 : ℕ) : ℤ) ↔ (4 : ℤ) ∣ n := by
      have h4 : ((2 * 2 : ℕ) : ℤ) = 4 := by norm_num
      rw [h4]; exact dvd_add_left (dvd_refl (4 : ℤ))
    rw [if_congr hd rfl rfl]
  have hcirc_eval : ∀ m : ℤ, 0 ≤ m → m < 4 →
      sampledCircularConv 2 2 1 α k_p h_per x m = if m = 1 then 1 else 0 := by
    intro m hm0 hm4
    simp only [sampledCircularConv_apply, Fin.sum_univ_one, Matrix.cons_val_zero, one_mul,
      pathCircularConv_apply, circConv_apply, ddModSeq_apply, h_per, periodicDelta_apply, x,
      k_p, α]
    norm_num
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;> norm_num
  refine ⟨raisedCosine_zero 1 (1 / 2), ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn; simpa [hn] using raisedCosine_int_mul one_pos (1 / 2) n
  · intro m hm0 hm4
    simp only [sampledLinearConv_apply, sampledCircularConv_apply, Fin.sum_univ_one]
    congr 1
    simpa [k_p, h_lin, h_per] using
      pathLinearConv_kroneckerDelta_eq_pathCircularConv (K := 2) (L := 2) (Lcp := 1) (n_p := 1)
        (le_refl 1) (by omega) hx_per 0 hm0 hm4
  · simpa using hcirc_eval 1 (by omega) (by omega)
  · rw [dzt_apply, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul, mul_zero, zero_div,
      neg_zero, Complex.exp_zero]
    rw [show (1 : ℤ) + ((2 : ℕ) : ℤ) = 3 by norm_num, hcirc_eval 1 (by omega) (by omega),
      hcirc_eval 3 (by omega) (by omega)]
    norm_num
  · exact noise_dzt_properComplexGaussian 2 2 zero_le_one

end GaussianNoiseUnitarity

end Papers.arxiv_2106_12828
