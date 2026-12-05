module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Renaud-Alexandre Pitaval, "A note on simplified SINR expressions for OFDM with insufficient CP",
arXiv:2101.09601 (v1), https://arxiv.org/abs/2101.09601. Original paper copyright (c) 2021
Renaud-Alexandre Pitaval, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# OFDM Transmission, Channel Convolution, and FFT Demodulation

This module formalizes Section I ("Transmission equations") of Renaud-Alexandre Pitaval,
*A note on simplified SINR expressions for OFDM with insufficient CP* (`arXiv:2101.09601v1`).

We define the discrete-time OFDM transmission model with cyclic prefix (CP) length `Ncp`,
IFFT/FFT size `Nfft`, and `Nsc` consecutively allocated subcarriers:
- Timing parameters: symbol duration `symbolDuration` ($T_{\mathrm{s}} = 1 / \Delta_f$) and
  sampling period `samplingPeriod` ($T_{\mathrm{sp}} = T_{\mathrm{s}} / N_{\mathrm{fft}}$).
- Discrete Fourier exponential kernel `fourierExp` ($e^{j 2\pi \theta / N_{\mathrm{fft}}}$)
  together with its algebraic, norm, conjugation, and periodicity properties.
- OFDM rectangular block window `rect` ($\mathrm{rect}(n) = 1$ for
  $-N_{\mathrm{cp}} \le n \le N_{\mathrm{fft}} - 1$ and $0$ otherwise), and the unique active
  block index `activeBlock` for shifted windows.
- Individual OFDM block signal `blockSignal` ($s_b[k]$), finite-horizon transmitted signal
  `transmittedSignalOn`, and all-integer-block transmitted signal `transmittedSignal` ($s[k]$).
- Non-causal discrete-time channel impulse response convolution, average tap energy
  `channelTapEnergy` ($E_p = \mathrm{E}[|h[p]|^2]$), received signal `receivedSignalOn` /
  `receivedSignal` ($r[k]$), and its subcarrier-expanded representation.
- FFT demodulation `demodulatedSymbol` ($y[i]$), post-processed AWGN `demodulatedNoise` ($n[i]$)
  with variance `demodulatedNoiseVariance`
  ($\sigma_n^2 = (N_{\mathrm{sc}} / N_{\mathrm{fft}}) \sigma_z^2$), composite channel coefficients
  `channelCoeff` ($\mathcal{H}_{b,l,i}$), and the decomposition of $y[i]$ into desired signal,
  inter-carrier interference (ICI), inter-symbol interference (ISI), and noise.

## Main declarations

- `Papers.arxiv_2101_09601.symbolDuration`: OFDM symbol duration $T_{\mathrm{s}} = 1 / \Delta_f$.
- `Papers.arxiv_2101_09601.samplingPeriod`: OFDM sampling period
  $T_{\mathrm{sp}} = T_{\mathrm{s}} / N_{\mathrm{fft}}$.
- `Papers.arxiv_2101_09601.fourierExp`: discrete Fourier kernel
  $e^{j 2\pi \theta / N_{\mathrm{fft}}}$.
- `Papers.arxiv_2101_09601.rect`: OFDM rectangular block window on
  $[-N_{\mathrm{cp}}, N_{\mathrm{fft}} - 1]$.
- `Papers.arxiv_2101_09601.activeBlock`: unique block index $b$ whose shifted window covers
  sample $k$.
- `Papers.arxiv_2101_09601.blockSignal`: modulated $b$-th OFDM block signal $s_b[k]$.
- `Papers.arxiv_2101_09601.transmittedSignalOn`: OFDM signal summed over a finite block set $B$.
- `transmittedSignal`: OFDM signal summed over all blocks $b \in \mathbb{Z}$.
- `Papers.arxiv_2101_09601.channelTapEnergy`: expected squared magnitude
  $E_p = \mathrm{E}[|h[p]|^2]$.
- `Papers.arxiv_2101_09601.receivedSignalOn`: received signal $r[k]$ for a finite block set $B$.
- `Papers.arxiv_2101_09601.receivedSignal`: received signal $r[k]$ over all blocks
  $b \in \mathbb{Z}$.
- `Papers.arxiv_2101_09601.receivedSignalNoiselessOn`: noiseless received signal over $B$.
- `Papers.arxiv_2101_09601.receivedSignalNoiseless`: noiseless received signal over $\mathbb{Z}$.
- `Papers.arxiv_2101_09601.receivedSignalOn_eq_expanded`: expanded subcarrier form of $r[k]$
  over $B$.
- `Papers.arxiv_2101_09601.receivedSignal_eq_expanded`: expanded subcarrier form of $r[k]$ over
  $\mathbb{Z}$.
- `Papers.arxiv_2101_09601.demodulatedSymbol`: FFT-demodulated symbol $y[i]$ on subcarrier $i$.
- `Papers.arxiv_2101_09601.channelCoeff`: composite channel coefficient $\mathcal{H}_{b,l,i}$.
- `Papers.arxiv_2101_09601.demodulatedNoise`: post-FFT noise sample $n[i]$ on subcarrier $i$.
- `Papers.arxiv_2101_09601.demodulatedNoiseVariance`: post-FFT noise variance $\sigma_n^2$.
- `Papers.arxiv_2101_09601.demodulatedSymbol_receivedSignalOn_eq`: decomposition of $y[i]$ into
  desired signal, ICI, ISI, and noise for finite block sets $B$.
- `Papers.arxiv_2101_09601.demodulatedSymbol_receivedSignal_eq`: decomposition of $y[i]$ into
  desired signal, ICI, ISI, and noise over all integer blocks $b \in \mathbb{Z}$.

## Source correspondence

- Section I intro (line 164): `symbolDuration`, `samplingPeriod`, `samplingPeriod_eq`.
- Section I.A, Eq. (1) (line 171): `transmittedSignalOn`, `transmittedSignal`,
  `transmittedSignal_eq_blockSignal_activeBlock`.
- Section I.A, Eq. (2) (line 175): `blockSignal`.
- Section I.A (lines 177–180): `rect`.
- Section I.B (line 187): `channelTapEnergy`.
- Section I.C, Eq. (3) (line 199): `receivedSignalOn`, `receivedSignal`.
- Section I.C, Eq. (4) (line 203): `receivedSignalNoiselessOn`, `receivedSignalNoiseless`,
  `receivedSignalNoiselessOn_eq_sum_blockSignal`, `receivedSignalNoiseless_eq_tsum_blockSignal`.
- Section I.C, Eq. (5) (lines 207–209): `receivedSignalOn_eq_expanded`,
  `receivedSignal_eq_expanded`.
- Section I.C (lines 215–218): `demodulatedSymbol`, `demodulatedSymbol_receivedSignalOn_eq_sum`,
  `demodulatedSymbol_receivedSignalOn_eq`, `demodulatedSymbol_receivedSignal_eq_tsum`,
  `demodulatedSymbol_receivedSignal_eq`.
- Section I.C, Eq. (6) (line 222): `channelCoeff`,
  `channelCoeff_eq_sum_Icc`, `channelCoeff_zero_eq_sum_Icc`, `channelCoeff_self_eq_sum_Icc`,
  `channelCoeff_zero_self_eq_sum_Icc`.
- Section I.C (line 224): `demodulatedNoise`, `demodulatedNoiseVariance`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_09601

open Complex MeasureTheory
open scoped BigOperators

/-! ### 1. OFDM timing parameters -/

/-- The OFDM symbol duration (without cyclic prefix) $T_{\mathrm{s}} = 1 / \Delta_f$ associated
with subcarrier spacing $\Delta_f$. -/
noncomputable def symbolDuration (Δf : ℝ) : ℝ := 1 / Δf

/-- Definitional unfolding of `symbolDuration`. -/
theorem symbolDuration_def (Δf : ℝ) : symbolDuration Δf = 1 / Δf := by rfl

/-- The OFDM sampling period $T_{\mathrm{sp}} = T_{\mathrm{s}} / N_{\mathrm{fft}}$ for subcarrier
spacing $\Delta_f$ and FFT size $N_{\mathrm{fft}}$. -/
noncomputable def samplingPeriod (Δf : ℝ) (Nfft : ℕ) : ℝ := symbolDuration Δf / (Nfft : ℝ)

/-- Definitional unfolding of `samplingPeriod`. -/
theorem samplingPeriod_def (Δf : ℝ) (Nfft : ℕ) :
    samplingPeriod Δf Nfft = symbolDuration Δf / (Nfft : ℝ) := by rfl

/-- The sampling period equals $1 / (\Delta_f N_{\mathrm{fft}})$. -/
theorem samplingPeriod_eq (Δf : ℝ) (Nfft : ℕ) :
    samplingPeriod Δf Nfft = 1 / (Δf * (Nfft : ℝ)) := by
  rw [samplingPeriod_def, symbolDuration_def, div_div]

/-! ### 2. Discrete Fourier exponential kernel -/

/-- The discrete Fourier exponential kernel
$\mathrm{fourierExp}(N_{\mathrm{fft}}, \theta) = e^{j 2\pi \theta / N_{\mathrm{fft}}}$. -/
noncomputable def fourierExp (Nfft : ℕ) (θ : ℤ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((θ : ℂ) / (Nfft : ℂ)))

/-- Definitional unfolding of `fourierExp`. -/
theorem fourierExp_def (Nfft : ℕ) (θ : ℤ) :
    fourierExp Nfft θ = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((θ : ℂ) / (Nfft : ℂ))) := by
  rfl

@[simp]
theorem fourierExp_zero (Nfft : ℕ) : fourierExp Nfft 0 = 1 := by simp [fourierExp]

@[simp]
theorem fourierExp_ne_zero (Nfft : ℕ) (θ : ℤ) : fourierExp Nfft θ ≠ 0 := Complex.exp_ne_zero _

/-- The Fourier exponential converts integer addition in the phase numerator to multiplication. -/
theorem fourierExp_add (Nfft : ℕ) (θ₁ θ₂ : ℤ) :
    fourierExp Nfft (θ₁ + θ₂) = fourierExp Nfft θ₁ * fourierExp Nfft θ₂ := by
  simp only [fourierExp, Int.cast_add, ← Complex.exp_add]
  congr 1; ring

/-- The Fourier exponential converts integer subtraction in the phase numerator to division. -/
theorem fourierExp_sub (Nfft : ℕ) (θ₁ θ₂ : ℤ) :
    fourierExp Nfft (θ₁ - θ₂) = fourierExp Nfft θ₁ / fourierExp Nfft θ₂ := by
  simp only [fourierExp, Int.cast_sub, ← Complex.exp_sub]
  congr 1; ring

/-- Negating the phase argument inverts the Fourier exponential. -/
theorem fourierExp_neg (Nfft : ℕ) (θ : ℤ) :
    fourierExp Nfft (-θ) = (fourierExp Nfft θ)⁻¹ := by
  simp only [fourierExp, Int.cast_neg, ← Complex.exp_neg]
  congr 1; ring

/-- Multiplying `fourierExp Nfft θ` by `fourierExp Nfft (-θ)` yields `1`. -/
theorem fourierExp_mul_neg (Nfft : ℕ) (θ : ℤ) :
    fourierExp Nfft θ * fourierExp Nfft (-θ) = 1 := by
  rw [← fourierExp_add, add_neg_cancel, fourierExp_zero]

/-- Multiplying `fourierExp Nfft (-θ)` by `fourierExp Nfft θ` yields `1`. -/
theorem fourierExp_neg_mul (Nfft : ℕ) (θ : ℤ) :
    fourierExp Nfft (-θ) * fourierExp Nfft θ = 1 := by
  rw [← fourierExp_add, neg_add_cancel, fourierExp_zero]

@[simp]
theorem norm_fourierExp (Nfft : ℕ) (θ : ℤ) : ‖fourierExp Nfft θ‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((θ : ℂ) / (Nfft : ℂ)) =
      ((2 * Real.pi * ((θ : ℝ) / (Nfft : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [fourierExp, h]
  exact Complex.norm_exp_ofReal_mul_I _

@[simp]
theorem star_fourierExp (Nfft : ℕ) (θ : ℤ) :
    star (fourierExp Nfft θ) = fourierExp Nfft (-θ) := by
  change starRingEnd ℂ (fourierExp Nfft θ) = fourierExp Nfft (-θ)
  simp only [fourierExp, ← Complex.exp_conj, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, map_intCast, map_natCast, Int.cast_neg]
  congr 1; ring

@[simp]
theorem starRingEnd_fourierExp (Nfft : ℕ) (θ : ℤ) :
    starRingEnd ℂ (fourierExp Nfft θ) = fourierExp Nfft (-θ) :=
  star_fourierExp Nfft θ

/-- Natural-number scalar multiplication in the phase argument corresponds to exponentiation. -/
theorem fourierExp_nat_mul (Nfft : ℕ) (θ : ℤ) (n : ℕ) :
    fourierExp Nfft ((n : ℤ) * θ) = (fourierExp Nfft θ) ^ n := by
  simp only [fourierExp, Int.cast_mul, Int.cast_natCast, ← Complex.exp_nat_mul]
  congr 1; ring

/-- Right natural-number scalar multiplication in the phase argument corresponds to
exponentiation. -/
theorem fourierExp_mul_nat (Nfft : ℕ) (θ : ℤ) (n : ℕ) :
    fourierExp Nfft (θ * (n : ℤ)) = (fourierExp Nfft θ) ^ n := by
  rw [mul_comm, fourierExp_nat_mul]

/-- Integer scalar multiplication in the phase argument corresponds to integer exponentiation. -/
theorem fourierExp_int_mul (Nfft : ℕ) (θ : ℤ) (n : ℤ) :
    fourierExp Nfft (n * θ) = (fourierExp Nfft θ) ^ n := by
  simp only [fourierExp, Int.cast_mul, ← Complex.exp_int_mul]
  congr 1; ring

/-- Right integer scalar multiplication in the phase argument corresponds to integer
exponentiation. -/
theorem fourierExp_mul_int (Nfft : ℕ) (θ : ℤ) (n : ℤ) :
    fourierExp Nfft (θ * n) = (fourierExp Nfft θ) ^ n := by
  rw [mul_comm, fourierExp_int_mul]

/-- For `0 < Nfft`, the Fourier exponential at any integer multiple `m * Nfft` equals `1`. -/
theorem fourierExp_mul_nfft {Nfft : ℕ} (hN : 0 < Nfft) (m : ℤ) :
    fourierExp Nfft (m * (Nfft : ℤ)) = 1 := by
  have hNc : (Nfft : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [fourierExp, Int.cast_mul, Int.cast_natCast, mul_div_cancel_right₀ _ hNc]
  have h : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I m

/-- For `0 < Nfft`, the Fourier exponential at any integer multiple `Nfft * m` equals `1`. -/
theorem fourierExp_nfft_mul {Nfft : ℕ} (hN : 0 < Nfft) (m : ℤ) :
    fourierExp Nfft ((Nfft : ℤ) * m) = 1 := by
  rw [mul_comm, fourierExp_mul_nfft hN]

/-- Periodicity of `fourierExp`: adding an integer multiple of `Nfft` leaves the value unchanged. -/
theorem fourierExp_add_mul_nfft {Nfft : ℕ} (hN : 0 < Nfft) (θ m : ℤ) :
    fourierExp Nfft (θ + m * (Nfft : ℤ)) = fourierExp Nfft θ := by
  rw [fourierExp_add, fourierExp_mul_nfft hN, mul_one]

/-- Periodicity of `fourierExp`: subtracting an integer multiple of `Nfft` leaves the value
unchanged. -/
theorem fourierExp_sub_mul_nfft {Nfft : ℕ} (hN : 0 < Nfft) (θ m : ℤ) :
    fourierExp Nfft (θ - m * (Nfft : ℤ)) = fourierExp Nfft θ := by
  rw [fourierExp_sub, fourierExp_mul_nfft hN, div_one]

/-- For `0 < Nfft`, `fourierExp Nfft d = 1` if and only if `Nfft` divides `d`. -/
theorem fourierExp_eq_one_iff_dvd {Nfft : ℕ} (hN : 0 < Nfft) (d : ℤ) :
    fourierExp Nfft d = 1 ↔ (Nfft : ℤ) ∣ d := by
  have hNc : (Nfft : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [fourierExp, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hn' : (d : ℂ) / (Nfft : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ h2piI
      calc
        2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) / (Nfft : ℂ)) =
            (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
        _ = 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) := by ring
    have hd : (d : ℂ) = ((Nfft : ℤ) * n : ℤ) := by
      push_cast; rw [← hn', mul_div_cancel₀ _ hNc]
    exact ⟨n, Int.cast_injective hd⟩
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast; rw [mul_div_cancel_left₀ _ hNc]; ring

/-- For distinct subcarrier indices `l, i < Nfft`, `fourierExp Nfft (l - i) ≠ 1`. -/
theorem fourierExp_ne_one_of_sub_ne_zero {Nfft l i : ℕ} (hl : l < Nfft) (hi : i < Nfft)
    (hli : l ≠ i) : fourierExp Nfft ((l : ℤ) - (i : ℤ)) ≠ 1 := by
  have hN : 0 < Nfft := Nat.zero_lt_of_lt hl
  rw [Ne, fourierExp_eq_one_iff_dvd hN]
  rintro ⟨k, hk⟩
  have hk0 : k ≠ 0 := by rintro rfl; omega
  have h1 : (Nfft : ℤ) ≤ (Nfft : ℤ) * |k| := by
    have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
    nlinarith
  have h2 : |(l : ℤ) - (i : ℤ)| = (Nfft : ℤ) * |k| := by
    rw [hk, abs_mul, abs_of_pos (by positivity)]
  have h3 : |(l : ℤ) - (i : ℤ)| < (Nfft : ℤ) := by rw [abs_sub_lt_iff]; omega
  omega

/-- Periodicity identity for the subcarrier phase of a shifted OFDM block:
$e^{j 2\pi l (k - m - b(N_{\mathrm{fft}} + N_{\mathrm{cp}})) / N_{\mathrm{fft}}}
= e^{-j 2\pi l m / N_{\mathrm{fft}}} e^{j 2\pi l (k - b N_{\mathrm{cp}}) / N_{\mathrm{fft}}}$. -/
theorem fourierExp_block_shift {Nfft : ℕ} (hN : 0 < Nfft) (Ncp l : ℕ) (b k m : ℤ) :
    fourierExp Nfft ((l : ℤ) * (k - m - b * ((Nfft : ℤ) + (Ncp : ℤ)))) =
      fourierExp Nfft (-((l : ℤ) * m)) *
        fourierExp Nfft ((l : ℤ) * (k - b * (Ncp : ℤ))) := by
  have h : (l : ℤ) * (k - m - b * ((Nfft : ℤ) + (Ncp : ℤ))) =
      (-((l : ℤ) * m) + (l : ℤ) * (k - b * (Ncp : ℤ))) - (b * (l : ℤ)) * (Nfft : ℤ) := by ring
  rw [h, fourierExp_sub_mul_nfft hN, fourierExp_add]

/-! ### 3. OFDM rectangular block window -/

/-- The OFDM rectangular block window $\mathrm{rect}(n)$, equal to $1$ for
$-N_{\mathrm{cp}} \le n \le N_{\mathrm{fft}} - 1$ and $0$ otherwise. -/
def rect (Ncp Nfft : ℕ) (n : ℤ) : ℝ :=
  if -(Ncp : ℤ) ≤ n ∧ n ≤ (Nfft : ℤ) - 1 then 1 else 0

/-- Definitional unfolding of `rect`. -/
theorem rect_def (Ncp Nfft : ℕ) (n : ℤ) :
    rect Ncp Nfft n = if -(Ncp : ℤ) ≤ n ∧ n ≤ (Nfft : ℤ) - 1 then 1 else 0 := by rfl

/-- Inside the interval $[-N_{\mathrm{cp}}, N_{\mathrm{fft}} - 1]$, `rect` evaluates to `1`. -/
theorem rect_of_mem {Ncp Nfft : ℕ} {n : ℤ} (h₁ : -(Ncp : ℤ) ≤ n) (h₂ : n ≤ (Nfft : ℤ) - 1) :
    rect Ncp Nfft n = 1 := by
  unfold rect; split_ifs with h <;> first | rfl | omega

/-- Below $-N_{\mathrm{cp}}$, `rect` evaluates to `0`. -/
theorem rect_of_lt_neg_ncp {Ncp Nfft : ℕ} {n : ℤ} (h : n < -(Ncp : ℤ)) :
    rect Ncp Nfft n = 0 := by
  unfold rect; split_ifs with h' <;> first | rfl | omega

/-- Above $N_{\mathrm{fft}} - 1$, `rect` evaluates to `0`. -/
theorem rect_of_nfft_sub_one_lt {Ncp Nfft : ℕ} {n : ℤ} (h : (Nfft : ℤ) - 1 < n) :
    rect Ncp Nfft n = 0 := by
  unfold rect; split_ifs with h' <;> first | rfl | omega

/-- `rect Ncp Nfft n = 1` if and only if `-Ncp ≤ n ≤ Nfft - 1`. -/
theorem rect_eq_one_iff {Ncp Nfft : ℕ} {n : ℤ} :
    rect Ncp Nfft n = 1 ↔ -(Ncp : ℤ) ≤ n ∧ n ≤ (Nfft : ℤ) - 1 := by
  rw [rect, ite_eq_left_iff]; simp

/-- `rect Ncp Nfft n = 0` if and only if `n < -Ncp` or `Nfft - 1 < n`. -/
theorem rect_eq_zero_iff {Ncp Nfft : ℕ} {n : ℤ} :
    rect Ncp Nfft n = 0 ↔ n < -(Ncp : ℤ) ∨ (Nfft : ℤ) - 1 < n := by
  rw [rect, ite_eq_right_iff]; simp only [one_ne_zero, imp_false]; omega

/-- `rect Ncp Nfft n ≠ 0` if and only if `-Ncp ≤ n ≤ Nfft - 1`. -/
theorem rect_ne_zero_iff {Ncp Nfft : ℕ} {n : ℤ} :
    rect Ncp Nfft n ≠ 0 ↔ -(Ncp : ℤ) ≤ n ∧ n ≤ (Nfft : ℤ) - 1 := by
  rw [Ne, rect_eq_zero_iff]; omega

@[simp]
theorem rect_sq (Ncp Nfft : ℕ) (n : ℤ) : rect Ncp Nfft n ^ 2 = rect Ncp Nfft n := by
  unfold rect; split_ifs <;> norm_num

@[simp]
theorem rect_mul_self (Ncp Nfft : ℕ) (n : ℤ) :
    rect Ncp Nfft n * rect Ncp Nfft n = rect Ncp Nfft n := by
  rw [← sq, rect_sq]

/-- The rectangular window `rect` is nonnegative everywhere. -/
theorem rect_nonneg (Ncp Nfft : ℕ) (n : ℤ) : 0 ≤ rect Ncp Nfft n := by
  unfold rect; split_ifs <;> norm_num

/-- The rectangular window `rect` is at most `1` everywhere. -/
theorem rect_le_one (Ncp Nfft : ℕ) (n : ℤ) : rect Ncp Nfft n ≤ 1 := by
  unfold rect; split_ifs <;> norm_num

/-! ### 4. OFDM block signal and transmitted signal -/

/-- The unique active OFDM block index
$b = \lfloor (k + N_{\mathrm{cp}}) / (N_{\mathrm{cp}} + N_{\mathrm{fft}}) \rfloor$ whose
shifted window $[-N_{\mathrm{cp}}, N_{\mathrm{fft}} - 1]$ covers sample index $k$. -/
def activeBlock (Ncp Nfft : ℕ) (k : ℤ) : ℤ :=
  (k + (Ncp : ℤ)) / ((Ncp : ℤ) + (Nfft : ℤ))

/-- Definitional unfolding of `activeBlock`. -/
theorem activeBlock_def (Ncp Nfft : ℕ) (k : ℤ) :
    activeBlock Ncp Nfft k = (k + (Ncp : ℤ)) / ((Ncp : ℤ) + (Nfft : ℤ)) := by rfl

/-- For `0 < Nfft`, the sample index shifted by `activeBlock Ncp Nfft k` lies at or above
`-Ncp`. -/
theorem neg_ncp_le_sub_activeBlock_mul (Ncp : ℕ) {Nfft : ℕ} (hN : 0 < Nfft) (k : ℤ) :
    -(Ncp : ℤ) ≤ k - activeBlock Ncp Nfft k * ((Ncp : ℤ) + (Nfft : ℤ)) := by
  have hL : (0 : ℤ) < (Ncp : ℤ) + (Nfft : ℤ) := by omega
  have hdiv := Int.ediv_mul_add_emod (k + (Ncp : ℤ)) ((Ncp : ℤ) + (Nfft : ℤ))
  have hmod := Int.emod_nonneg (k + (Ncp : ℤ)) hL.ne'
  rw [activeBlock]; linarith

/-- For `0 < Nfft`, the sample index shifted by `activeBlock Ncp Nfft k` lies at or below
`Nfft - 1`. -/
theorem sub_activeBlock_mul_le_nfft_sub_one (Ncp : ℕ) {Nfft : ℕ} (hN : 0 < Nfft) (k : ℤ) :
    k - activeBlock Ncp Nfft k * ((Ncp : ℤ) + (Nfft : ℤ)) ≤ (Nfft : ℤ) - 1 := by
  have hL : (0 : ℤ) < (Ncp : ℤ) + (Nfft : ℤ) := by omega
  have hdiv := Int.ediv_mul_add_emod (k + (Ncp : ℤ)) ((Ncp : ℤ) + (Nfft : ℤ))
  have hmod := Int.emod_lt_of_pos (k + (Ncp : ℤ)) hL
  rw [activeBlock]; linarith

/-- For `0 < Nfft`, the shifted rectangular window evaluates to `1` at `activeBlock Ncp Nfft k`. -/
theorem rect_sub_activeBlock_mul (Ncp : ℕ) {Nfft : ℕ} (hN : 0 < Nfft) (k : ℤ) :
    rect Ncp Nfft (k - activeBlock Ncp Nfft k * ((Ncp : ℤ) + (Nfft : ℤ))) = 1 :=
  rect_of_mem (neg_ncp_le_sub_activeBlock_mul Ncp hN k)
    (sub_activeBlock_mul_le_nfft_sub_one Ncp hN k)

/-- For `0 < Nfft`, `activeBlock Ncp Nfft k` is the unique block index `b` for which
`k - b * (Ncp + Nfft)` lies in `[-Ncp, Nfft - 1]`. -/
theorem eq_activeBlock_of_mem_window {Ncp Nfft : ℕ} (hN : 0 < Nfft) {k b : ℤ}
    (h₁ : -(Ncp : ℤ) ≤ k - b * ((Ncp : ℤ) + (Nfft : ℤ)))
    (h₂ : k - b * ((Ncp : ℤ) + (Nfft : ℤ)) ≤ (Nfft : ℤ) - 1) :
    b = activeBlock Ncp Nfft k := by
  have ha₁ := neg_ncp_le_sub_activeBlock_mul Ncp hN k
  have ha₂ := sub_activeBlock_mul_le_nfft_sub_one Ncp hN k
  have hL : (0 : ℤ) < (Ncp : ℤ) + (Nfft : ℤ) := by omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : b + 1 ≤ activeBlock Ncp Nfft k := hlt; nlinarith
  · have hle : activeBlock Ncp Nfft k + 1 ≤ b := hgt; nlinarith

/-- For `0 < Nfft`, the shifted window `rect Ncp Nfft (k - b * (Ncp + Nfft))` equals `1` if and
only if `b = activeBlock Ncp Nfft k`. -/
theorem rect_sub_mul_eq_one_iff (Ncp : ℕ) {Nfft : ℕ} (hN : 0 < Nfft) (k b : ℤ) :
    rect Ncp Nfft (k - b * ((Ncp : ℤ) + (Nfft : ℤ))) = 1 ↔ b = activeBlock Ncp Nfft k := by
  rw [rect_eq_one_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ eq_activeBlock_of_mem_window hN h₁ h₂,
    fun hb ↦ hb ▸ ⟨neg_ncp_le_sub_activeBlock_mul Ncp hN k,
      sub_activeBlock_mul_le_nfft_sub_one Ncp hN k⟩⟩

/-- For `0 < Nfft` and `b ≠ activeBlock Ncp Nfft k`, the shifted rectangular window vanishes. -/
theorem rect_sub_mul_eq_zero_of_ne {Ncp Nfft : ℕ} (hN : 0 < Nfft) {k b : ℤ}
    (hb : b ≠ activeBlock Ncp Nfft k) :
    rect Ncp Nfft (k - b * ((Ncp : ℤ) + (Nfft : ℤ))) = 0 := by
  by_contra h
  rw [← Ne, rect_ne_zero_iff] at h
  exact hb (eq_activeBlock_of_mem_window hN h.1 h.2)

/-- For `0 < Nfft` and `b ≠ activeBlock Ncp Nfft k`, the shifted rectangular window with
`Nfft + Ncp` ordering vanishes. -/
theorem rect_sub_mul_add_comm_eq_zero_of_ne {Ncp Nfft : ℕ} (hN : 0 < Nfft) {k b : ℤ}
    (hb : b ≠ activeBlock Ncp Nfft k) :
    rect Ncp Nfft (k - b * ((Nfft : ℤ) + (Ncp : ℤ))) = 0 := by
  rw [add_comm (Nfft : ℤ) (Ncp : ℤ)]
  exact rect_sub_mul_eq_zero_of_ne hN hb

/-- The modulated $b$-th OFDM block signal
$s_b[k] = \frac{1}{\sqrt{N_{\mathrm{sc}}}} \sum_{l=0}^{N_{\mathrm{sc}}-1} x_{b,l}
e^{j 2\pi l k / N_{\mathrm{fft}}} \mathrm{rect}(k)$. -/
noncomputable def blockSignal (Ncp Nfft Nsc : ℕ) (x : ℤ → ℕ → ℂ) (b : ℤ) (k : ℤ) : ℂ :=
  (1 / (Real.sqrt (Nsc : ℝ) : ℂ)) *
    (∑ l ∈ Finset.range Nsc, x b l * fourierExp Nfft ((l : ℤ) * k)) *
    (rect Ncp Nfft k : ℂ)

/-- Definitional unfolding of `blockSignal`. -/
theorem blockSignal_def (Ncp Nfft Nsc : ℕ) (x : ℤ → ℕ → ℂ) (b : ℤ) (k : ℤ) :
    blockSignal Ncp Nfft Nsc x b k =
      (1 / (Real.sqrt (Nsc : ℝ) : ℂ)) *
        (∑ l ∈ Finset.range Nsc, x b l * fourierExp Nfft ((l : ℤ) * k)) *
        (rect Ncp Nfft k : ℂ) := by rfl

/-- Outside the block window, `blockSignal` vanishes. -/
theorem blockSignal_of_rect_eq_zero {Ncp Nfft Nsc : ℕ} {x : ℤ → ℕ → ℂ} {b k : ℤ}
    (h : rect Ncp Nfft k = 0) : blockSignal Ncp Nfft Nsc x b k = 0 := by
  simp [blockSignal, h]

/-- For `0 < Nfft` and `b ≠ activeBlock Ncp Nfft k`, the shifted block signal vanishes. -/
theorem blockSignal_sub_mul_eq_zero_of_ne {Ncp Nfft : ℕ} (hN : 0 < Nfft) (Nsc : ℕ)
    (x : ℤ → ℕ → ℂ) {k b : ℤ} (hb : b ≠ activeBlock Ncp Nfft k) :
    blockSignal Ncp Nfft Nsc x b (k - b * ((Ncp : ℤ) + (Nfft : ℤ))) = 0 :=
  blockSignal_of_rect_eq_zero (rect_sub_mul_eq_zero_of_ne hN hb)

/-- The transmitted OFDM signal summed over a finite set of block indices `B : Finset ℤ`,
$s_B[k] = \sum_{b \in B} s_b[k - b(N_{\mathrm{cp}} + N_{\mathrm{fft}})]$. -/
noncomputable def transmittedSignalOn (Ncp Nfft Nsc : ℕ) (B : Finset ℤ) (x : ℤ → ℕ → ℂ)
    (k : ℤ) : ℂ :=
  ∑ b ∈ B, blockSignal Ncp Nfft Nsc x b (k - b * ((Ncp : ℤ) + (Nfft : ℤ)))

/-- Definitional unfolding of `transmittedSignalOn`. -/
theorem transmittedSignalOn_def (Ncp Nfft Nsc : ℕ) (B : Finset ℤ) (x : ℤ → ℕ → ℂ) (k : ℤ) :
    transmittedSignalOn Ncp Nfft Nsc B x k =
      ∑ b ∈ B, blockSignal Ncp Nfft Nsc x b (k - b * ((Ncp : ℤ) + (Nfft : ℤ))) := by rfl

/-- The transmitted OFDM signal summed over all integer blocks $b \in \mathbb{Z}$,
$s[k] = \sum_{b \in \mathbb{Z}} s_b[k - b(N_{\mathrm{cp}} + N_{\mathrm{fft}})]$. -/
noncomputable def transmittedSignal (Ncp Nfft Nsc : ℕ) (x : ℤ → ℕ → ℂ) (k : ℤ) : ℂ :=
  ∑' b : ℤ, blockSignal Ncp Nfft Nsc x b (k - b * ((Ncp : ℤ) + (Nfft : ℤ)))

/-- Definitional unfolding of `transmittedSignal`. -/
theorem transmittedSignal_def (Ncp Nfft Nsc : ℕ) (x : ℤ → ℕ → ℂ) (k : ℤ) :
    transmittedSignal Ncp Nfft Nsc x k =
      ∑' b : ℤ, blockSignal Ncp Nfft Nsc x b (k - b * ((Ncp : ℤ) + (Nfft : ℤ))) := by rfl

/-- For `0 < Nfft`, the family `b ↦ s_b[k - b(Ncp + Nfft)]` has finite support and is summable. -/
theorem summable_blockSignal_shifted {Ncp Nfft : ℕ} (hN : 0 < Nfft) (Nsc : ℕ)
    (x : ℤ → ℕ → ℂ) (k : ℤ) :
    Summable (fun b : ℤ ↦ blockSignal Ncp Nfft Nsc x b (k - b * ((Ncp : ℤ) + (Nfft : ℤ)))) :=
  summable_of_ne_finset_zero (s := {activeBlock Ncp Nfft k}) fun _ hb ↦
    blockSignal_sub_mul_eq_zero_of_ne hN Nsc x (by simpa using hb)

/-- For `0 < Nfft`, `transmittedSignal` reduces to the single active block
`activeBlock Ncp Nfft k`. -/
theorem transmittedSignal_eq_blockSignal_activeBlock {Ncp Nfft : ℕ} (hN : 0 < Nfft) (Nsc : ℕ)
    (x : ℤ → ℕ → ℂ) (k : ℤ) :
    transmittedSignal Ncp Nfft Nsc x k =
      blockSignal Ncp Nfft Nsc x (activeBlock Ncp Nfft k)
        (k - activeBlock Ncp Nfft k * ((Ncp : ℤ) + (Nfft : ℤ))) := by
  rw [transmittedSignal_def]
  exact tsum_eq_single (activeBlock Ncp Nfft k) fun b hb ↦
    blockSignal_sub_mul_eq_zero_of_ne hN Nsc x hb

/-- For `0 < Nfft`, if `activeBlock Ncp Nfft k ∈ B`, then `transmittedSignalOn` reduces to the
single active block `activeBlock Ncp Nfft k`. -/
theorem transmittedSignalOn_eq_blockSignal_activeBlock {Ncp Nfft : ℕ} (hN : 0 < Nfft) (Nsc : ℕ)
    {B : Finset ℤ} (x : ℤ → ℕ → ℂ) {k : ℤ} (hB : activeBlock Ncp Nfft k ∈ B) :
    transmittedSignalOn Ncp Nfft Nsc B x k =
      blockSignal Ncp Nfft Nsc x (activeBlock Ncp Nfft k)
        (k - activeBlock Ncp Nfft k * ((Ncp : ℤ) + (Nfft : ℤ))) := by
  rw [transmittedSignalOn_def]
  exact Finset.sum_eq_single_of_mem (activeBlock Ncp Nfft k) hB fun b _ hb ↦
    blockSignal_sub_mul_eq_zero_of_ne hN Nsc x hb

/-- For `0 < Nfft`, `transmittedSignalOn` agrees with `transmittedSignal` whenever
`activeBlock Ncp Nfft k ∈ B`. -/
theorem transmittedSignalOn_eq_transmittedSignal {Ncp Nfft : ℕ} (hN : 0 < Nfft) (Nsc : ℕ)
    {B : Finset ℤ} (x : ℤ → ℕ → ℂ) {k : ℤ} (hB : activeBlock Ncp Nfft k ∈ B) :
    transmittedSignalOn Ncp Nfft Nsc B x k = transmittedSignal Ncp Nfft Nsc x k := by
  rw [transmittedSignalOn_eq_blockSignal_activeBlock hN Nsc x hB,
    transmittedSignal_eq_blockSignal_activeBlock hN Nsc x k]

/-! ### 5. Channel impulse response, tap energy, and received signal -/

/-- The average energy $E_p = \mathrm{E}[|h[p]|^2]$ of the $p$-th channel tap under measure
$\mu$. -/
noncomputable def channelTapEnergy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (h : Ω → ℤ → ℂ) (p : ℤ) : ℝ :=
  ∫ ω, ‖h ω p‖ ^ 2 ∂μ

/-- Definitional unfolding of `channelTapEnergy`. -/
theorem channelTapEnergy_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (h : Ω → ℤ → ℂ) (p : ℤ) :
    channelTapEnergy μ h p = ∫ ω, ‖h ω p‖ ^ 2 ∂μ := by rfl

/-- The channel tap energy $E_p$ is nonnegative for every tap index $p$. -/
theorem channelTapEnergy_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (h : Ω → ℤ → ℂ) (p : ℤ) :
    0 ≤ channelTapEnergy μ h p :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- The noiseless received signal summed over a finite block set `B`,
$r_{\mathrm{noiseless}, B}[k] = \sum_{m=-L_d}^{L_u} h[m] s_B[k - m]$. -/
noncomputable def receivedSignalNoiselessOn (Ncp Nfft Nsc : ℕ) (Ld Lu : ℕ) (B : Finset ℤ)
    (h : ℤ → ℂ) (x : ℤ → ℕ → ℂ) (k : ℤ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ), h m * transmittedSignalOn Ncp Nfft Nsc B x (k - m)

/-- Definitional unfolding of `receivedSignalNoiselessOn`. -/
theorem receivedSignalNoiselessOn_def (Ncp Nfft Nsc : ℕ) (Ld Lu : ℕ) (B : Finset ℤ)
    (h : ℤ → ℂ) (x : ℤ → ℕ → ℂ) (k : ℤ) :
    receivedSignalNoiselessOn Ncp Nfft Nsc Ld Lu B h x k =
      ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
        h m * transmittedSignalOn Ncp Nfft Nsc B x (k - m) := by rfl

/-- The noiseless received signal summed over all integer blocks $b \in \mathbb{Z}$,
$r_{\mathrm{noiseless}}[k] = \sum_{m=-L_d}^{L_u} h[m] s[k - m]$. -/
noncomputable def receivedSignalNoiseless (Ncp Nfft Nsc : ℕ) (Ld Lu : ℕ)
    (h : ℤ → ℂ) (x : ℤ → ℕ → ℂ) (k : ℤ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ), h m * transmittedSignal Ncp Nfft Nsc x (k - m)

/-- Definitional unfolding of `receivedSignalNoiseless`. -/
theorem receivedSignalNoiseless_def (Ncp Nfft Nsc : ℕ) (Ld Lu : ℕ)
    (h : ℤ → ℂ) (x : ℤ → ℕ → ℂ) (k : ℤ) :
    receivedSignalNoiseless Ncp Nfft Nsc Ld Lu h x k =
      ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
        h m * transmittedSignal Ncp Nfft Nsc x (k - m) := by rfl

/-- The received signal summed over a finite block set `B`,
$r_B[k] = \sum_{m=-L_d}^{L_u} h[m] s_B[k - m] + z[k]$. -/
noncomputable def receivedSignalOn (Ncp Nfft Nsc : ℕ) (Ld Lu : ℕ) (B : Finset ℤ)
    (h : ℤ → ℂ) (x : ℤ → ℕ → ℂ) (z : ℤ → ℂ) (k : ℤ) : ℂ :=
  (∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ), h m * transmittedSignalOn Ncp Nfft Nsc B x (k - m)) +
    z k

/-- Definitional unfolding of `receivedSignalOn`. -/
theorem receivedSignalOn_def (Ncp Nfft Nsc : ℕ) (Ld Lu : ℕ) (B : Finset ℤ)
    (h : ℤ → ℂ) (x : ℤ → ℕ → ℂ) (z : ℤ → ℂ) (k : ℤ) :
    receivedSignalOn Ncp Nfft Nsc Ld Lu B h x z k =
      (∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
        h m * transmittedSignalOn Ncp Nfft Nsc B x (k - m)) + z k := by rfl

/-- `receivedSignalOn` is the sum of `receivedSignalNoiselessOn` and additive noise `z k`. -/
theorem receivedSignalOn_eq_noiseless_add_noise (Ncp Nfft Nsc : ℕ) (Ld Lu : ℕ) (B : Finset ℤ)
    (h : ℤ → ℂ) (x : ℤ → ℕ → ℂ) (z : ℤ → ℂ) (k : ℤ) :
    receivedSignalOn Ncp Nfft Nsc Ld Lu B h x z k =
      receivedSignalNoiselessOn Ncp Nfft Nsc Ld Lu B h x k + z k := by rfl

/-- The received signal over all integer blocks $b \in \mathbb{Z}$,
$r[k] = \sum_{m=-L_d}^{L_u} h[m] s[k - m] + z[k]$. -/
noncomputable def receivedSignal (Ncp Nfft Nsc : ℕ) (Ld Lu : ℕ)
    (h : ℤ → ℂ) (x : ℤ → ℕ → ℂ) (z : ℤ → ℂ) (k : ℤ) : ℂ :=
  (∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ), h m * transmittedSignal Ncp Nfft Nsc x (k - m)) + z k

/-- Definitional unfolding of `receivedSignal`. -/
theorem receivedSignal_def (Ncp Nfft Nsc : ℕ) (Ld Lu : ℕ)
    (h : ℤ → ℂ) (x : ℤ → ℕ → ℂ) (z : ℤ → ℂ) (k : ℤ) :
    receivedSignal Ncp Nfft Nsc Ld Lu h x z k =
      (∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
        h m * transmittedSignal Ncp Nfft Nsc x (k - m)) + z k := by rfl

/-- `receivedSignal` is the sum of `receivedSignalNoiseless` and additive noise `z k`. -/
theorem receivedSignal_eq_noiseless_add_noise (Ncp Nfft Nsc : ℕ) (Ld Lu : ℕ)
    (h : ℤ → ℂ) (x : ℤ → ℕ → ℂ) (z : ℤ → ℂ) (k : ℤ) :
    receivedSignal Ncp Nfft Nsc Ld Lu h x z k =
      receivedSignalNoiseless Ncp Nfft Nsc Ld Lu h x k + z k := by rfl

/-- Block-summed representation of the noiseless received signal over a finite block set `B`:
$r_{\mathrm{noiseless}, B}[k] = \sum_{b \in B} \sum_{m=-L_d}^{L_u} h[m]
s_b[k - m - b(N_{\mathrm{fft}} + N_{\mathrm{cp}})]$. -/
theorem receivedSignalNoiselessOn_eq_sum_blockSignal (Ncp Nfft Nsc : ℕ) (Ld Lu : ℕ)
    (B : Finset ℤ) (h : ℤ → ℂ) (x : ℤ → ℕ → ℂ) (k : ℤ) :
    receivedSignalNoiselessOn Ncp Nfft Nsc Ld Lu B h x k =
      ∑ b ∈ B, ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
        h m * blockSignal Ncp Nfft Nsc x b (k - m - b * ((Nfft : ℤ) + (Ncp : ℤ))) := by
  simp only [receivedSignalNoiselessOn_def, transmittedSignalOn_def, Finset.mul_sum,
    add_comm (Ncp : ℤ) (Nfft : ℤ)]
  exact Finset.sum_comm

/-- If `B` contains all active block indices `activeBlock Ncp Nfft (k - m)` for
`m ∈ [-Ld, Lu]`, then `receivedSignalNoiselessOn` equals `receivedSignalNoiseless`. -/
theorem receivedSignalNoiselessOn_eq_receivedSignalNoiseless {Ncp Nfft : ℕ} (hN : 0 < Nfft)
    (Nsc Ld Lu : ℕ) {B : Finset ℤ} (h : ℤ → ℂ) (x : ℤ → ℕ → ℂ) {k : ℤ}
    (hB : ∀ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ), activeBlock Ncp Nfft (k - m) ∈ B) :
    receivedSignalNoiselessOn Ncp Nfft Nsc Ld Lu B h x k =
      receivedSignalNoiseless Ncp Nfft Nsc Ld Lu h x k := by
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [transmittedSignalOn_eq_transmittedSignal hN Nsc x (hB m hm)]

/-- If `B` contains all active block indices `activeBlock Ncp Nfft (k - m)` for
`m ∈ [-Ld, Lu]`, then `receivedSignalOn` equals `receivedSignal`. -/
theorem receivedSignalOn_eq_receivedSignal {Ncp Nfft : ℕ} (hN : 0 < Nfft)
    (Nsc Ld Lu : ℕ) {B : Finset ℤ} (h : ℤ → ℂ) (x : ℤ → ℕ → ℂ) (z : ℤ → ℂ) {k : ℤ}
    (hB : ∀ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ), activeBlock Ncp Nfft (k - m) ∈ B) :
    receivedSignalOn Ncp Nfft Nsc Ld Lu B h x z k =
      receivedSignal Ncp Nfft Nsc Ld Lu h x z k := by
  rw [receivedSignalOn_eq_noiseless_add_noise, receivedSignal_eq_noiseless_add_noise,
    receivedSignalNoiselessOn_eq_receivedSignalNoiseless hN Nsc Ld Lu h x hB]

/-- Block-summed representation of the noiseless received signal over all blocks $b \in \mathbb{Z}$:
$r_{\mathrm{noiseless}}[k] = \sum_{b \in \mathbb{Z}} \sum_{m=-L_d}^{L_u} h[m]
s_b[k - m - b(N_{\mathrm{fft}} + N_{\mathrm{cp}})]$. -/
theorem receivedSignalNoiseless_eq_tsum_blockSignal {Ncp Nfft : ℕ} (hN : 0 < Nfft)
    (Nsc Ld Lu : ℕ) (h : ℤ → ℂ) (x : ℤ → ℕ → ℂ) (k : ℤ) :
    receivedSignalNoiseless Ncp Nfft Nsc Ld Lu h x k =
      ∑' b : ℤ, ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
        h m * blockSignal Ncp Nfft Nsc x b (k - m - b * ((Nfft : ℤ) + (Ncp : ℤ))) := by
  let B : Finset ℤ :=
    (Finset.Icc (-(Ld : ℤ)) (Lu : ℤ)).image (fun m ↦ activeBlock Ncp Nfft (k - m))
  have hB : ∀ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ), activeBlock Ncp Nfft (k - m) ∈ B :=
    fun m hm ↦ Finset.mem_image_of_mem _ hm
  rw [← receivedSignalNoiselessOn_eq_receivedSignalNoiseless hN Nsc Ld Lu h x hB,
    receivedSignalNoiselessOn_eq_sum_blockSignal]
  symm
  refine tsum_eq_sum fun b hb ↦ Finset.sum_eq_zero fun m hm ↦ ?_
  have hne : b ≠ activeBlock Ncp Nfft (k - m) := fun h_eq ↦ hb (h_eq ▸ hB m hm)
  rw [add_comm (Nfft : ℤ) (Ncp : ℤ), blockSignal_sub_mul_eq_zero_of_ne hN Nsc x hne, mul_zero]

/-- Subcarrier-expanded form of the received signal over a finite block set `B`:
$$r_B[k] = \frac{1}{\sqrt{N_{\mathrm{sc}}}} \sum_{b \in B} \sum_{l=0}^{N_{\mathrm{sc}}-1} x_{b,l}
\left(\sum_{m=-L_d}^{L_u} h[m] e^{-j 2\pi l m / N_{\mathrm{fft}}}
\mathrm{rect}[k - m - b(N_{\mathrm{fft}} + N_{\mathrm{cp}})]\right)
e^{j 2\pi l (k - b N_{\mathrm{cp}}) / N_{\mathrm{fft}}} + z[k].$$ -/
theorem receivedSignalOn_eq_expanded {Ncp Nfft : ℕ} (hN : 0 < Nfft) (Nsc Ld Lu : ℕ)
    (B : Finset ℤ) (h : ℤ → ℂ) (x : ℤ → ℕ → ℂ) (z : ℤ → ℂ) (k : ℤ) :
    receivedSignalOn Ncp Nfft Nsc Ld Lu B h x z k =
      (1 / (Real.sqrt (Nsc : ℝ) : ℂ)) *
        (∑ b ∈ B, ∑ l ∈ Finset.range Nsc,
          x b l *
            (∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
              h m * fourierExp Nfft (-((l : ℤ) * m)) *
                (rect Ncp Nfft (k - m - b * ((Nfft : ℤ) + (Ncp : ℤ))) : ℂ)) *
            fourierExp Nfft ((l : ℤ) * (k - b * (Ncp : ℤ)))) + z k := by
  rw [receivedSignalOn_eq_noiseless_add_noise, receivedSignalNoiselessOn_eq_sum_blockSignal]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [blockSignal_def, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [fourierExp_block_shift hN]; ring

/-- Subcarrier-expanded form of the received signal over all blocks $b \in \mathbb{Z}$:
$$r[k] = \frac{1}{\sqrt{N_{\mathrm{sc}}}} \sum_{b \in \mathbb{Z}} \sum_{l=0}^{N_{\mathrm{sc}}-1}
x_{b,l} \left(\sum_{m=-L_d}^{L_u} h[m] e^{-j 2\pi l m / N_{\mathrm{fft}}}
\mathrm{rect}[k - m - b(N_{\mathrm{fft}} + N_{\mathrm{cp}})]\right)
e^{j 2\pi l (k - b N_{\mathrm{cp}}) / N_{\mathrm{fft}}} + z[k].$$ -/
theorem receivedSignal_eq_expanded {Ncp Nfft : ℕ} (hN : 0 < Nfft) (Nsc Ld Lu : ℕ)
    (h : ℤ → ℂ) (x : ℤ → ℕ → ℂ) (z : ℤ → ℂ) (k : ℤ) :
    receivedSignal Ncp Nfft Nsc Ld Lu h x z k =
      (1 / (Real.sqrt (Nsc : ℝ) : ℂ)) *
        (∑' b : ℤ, ∑ l ∈ Finset.range Nsc,
          x b l *
            (∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
              h m * fourierExp Nfft (-((l : ℤ) * m)) *
                (rect Ncp Nfft (k - m - b * ((Nfft : ℤ) + (Ncp : ℤ))) : ℂ)) *
            fourierExp Nfft ((l : ℤ) * (k - b * (Ncp : ℤ)))) + z k := by
  let B : Finset ℤ :=
    (Finset.Icc (-(Ld : ℤ)) (Lu : ℤ)).image (fun m ↦ activeBlock Ncp Nfft (k - m))
  have hB : ∀ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ), activeBlock Ncp Nfft (k - m) ∈ B :=
    fun m hm ↦ Finset.mem_image_of_mem _ hm
  rw [← receivedSignalOn_eq_receivedSignal hN Nsc Ld Lu h x z hB,
    receivedSignalOn_eq_expanded hN]
  congr 2
  symm
  refine tsum_eq_sum fun b hb ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  have hm0 : ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
      h m * fourierExp Nfft (-((l : ℤ) * m)) *
        (rect Ncp Nfft (k - m - b * ((Nfft : ℤ) + (Ncp : ℤ))) : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hne : b ≠ activeBlock Ncp Nfft (k - m) := fun h_eq ↦ hb (h_eq ▸ hB m hm)
    rw [rect_sub_mul_add_comm_eq_zero_of_ne hN hne, Complex.ofReal_zero, mul_zero]
  rw [hm0, mul_zero, zero_mul]

/-! ### 6. FFT demodulation, channel coefficients, and interference decomposition -/

/-- The FFT-demodulated symbol on the $i$-th subcarrier:
$y[i] = \frac{\sqrt{N_{\mathrm{sc}}}}{N_{\mathrm{fft}}}
\sum_{k=0}^{N_{\mathrm{fft}}-1} r[k] e^{-j 2\pi i k / N_{\mathrm{fft}}}$. -/
noncomputable def demodulatedSymbol (Nfft Nsc : ℕ) (r : ℤ → ℂ) (i : ℕ) : ℂ :=
  ((Real.sqrt (Nsc : ℝ) : ℂ) / (Nfft : ℂ)) *
    ∑ k ∈ Finset.range Nfft, r (k : ℤ) * fourierExp Nfft (-((i : ℤ) * (k : ℤ)))

/-- Definitional unfolding of `demodulatedSymbol`. -/
theorem demodulatedSymbol_def (Nfft Nsc : ℕ) (r : ℤ → ℂ) (i : ℕ) :
    demodulatedSymbol Nfft Nsc r i =
      ((Real.sqrt (Nsc : ℝ) : ℂ) / (Nfft : ℂ)) *
        ∑ k ∈ Finset.range Nfft, r (k : ℤ) * fourierExp Nfft (-((i : ℤ) * (k : ℤ))) := by rfl

/-- The post-processed AWGN sample on the $i$-th subcarrier after FFT demodulation:
$n[i] = \frac{\sqrt{N_{\mathrm{sc}}}}{N_{\mathrm{fft}}}
\sum_{k=0}^{N_{\mathrm{fft}}-1} z[k] e^{-j 2\pi i k / N_{\mathrm{fft}}}$. -/
noncomputable def demodulatedNoise (Nfft Nsc : ℕ) (z : ℤ → ℂ) (i : ℕ) : ℂ :=
  ((Real.sqrt (Nsc : ℝ) : ℂ) / (Nfft : ℂ)) *
    ∑ k ∈ Finset.range Nfft, z (k : ℤ) * fourierExp Nfft (-((i : ℤ) * (k : ℤ)))

/-- Definitional unfolding of `demodulatedNoise`. -/
theorem demodulatedNoise_def (Nfft Nsc : ℕ) (z : ℤ → ℂ) (i : ℕ) :
    demodulatedNoise Nfft Nsc z i =
      ((Real.sqrt (Nsc : ℝ) : ℂ) / (Nfft : ℂ)) *
        ∑ k ∈ Finset.range Nfft, z (k : ℤ) * fourierExp Nfft (-((i : ℤ) * (k : ℤ))) := by rfl

/-- `demodulatedNoise` is `demodulatedSymbol` applied to the noise process `z`. -/
theorem demodulatedNoise_eq_demodulatedSymbol (Nfft Nsc : ℕ) (z : ℤ → ℂ) (i : ℕ) :
    demodulatedNoise Nfft Nsc z i = demodulatedSymbol Nfft Nsc z i := by rfl

/-- The post-processed AWGN variance on each subcarrier after FFT demodulation,
$\sigma_n^2 = (N_{\mathrm{sc}} / N_{\mathrm{fft}}) \sigma_z^2$. -/
noncomputable def demodulatedNoiseVariance (Nfft Nsc : ℕ) (σz_sq : ℝ) : ℝ :=
  ((Nsc : ℝ) / (Nfft : ℝ)) * σz_sq

/-- Definitional unfolding of `demodulatedNoiseVariance`. -/
theorem demodulatedNoiseVariance_def (Nfft Nsc : ℕ) (σz_sq : ℝ) :
    demodulatedNoiseVariance Nfft Nsc σz_sq = ((Nsc : ℝ) / (Nfft : ℝ)) * σz_sq := by rfl

/-- Nonnegativity of `demodulatedNoiseVariance` for nonnegative input noise variance `σz_sq`. -/
theorem demodulatedNoiseVariance_nonneg (Nfft Nsc : ℕ) {σz_sq : ℝ} (hσ : 0 ≤ σz_sq) :
    0 ≤ demodulatedNoiseVariance Nfft Nsc σz_sq := by
  rw [demodulatedNoiseVariance_def]; positivity

/-- The composite OFDM channel coefficient $\mathcal{H}_{b,l,i}$ coupling data symbol $x_{b,l}$
from subcarrier $l$ of block $b$ into the demodulated symbol $y[i]$ on subcarrier $i$:
$$\mathcal{H}_{b,l,i} = \frac{1}{N_{\mathrm{fft}}} \sum_{k=0}^{N_{\mathrm{fft}}-1}
\sum_{m=-L_d}^{L_u} h[m] e^{-j 2\pi \frac{l m - k(l - i) + b l N_{\mathrm{cp}}}{N_{\mathrm{fft}}}}
\mathrm{rect}[k - m - b(N_{\mathrm{fft}} + N_{\mathrm{cp}})].$$ -/
noncomputable def channelCoeff (Ncp Nfft : ℕ) (Ld Lu : ℕ) (h : ℤ → ℂ)
    (b : ℤ) (l i : ℕ) : ℂ :=
  (1 / (Nfft : ℂ)) *
    ∑ k ∈ Finset.range Nfft, ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
      h m *
        fourierExp Nfft (-((l : ℤ) * m - (k : ℤ) * ((l : ℤ) - (i : ℤ)) +
          b * (l : ℤ) * (Ncp : ℤ))) *
        (rect Ncp Nfft ((k : ℤ) - m - b * ((Nfft : ℤ) + (Ncp : ℤ))) : ℂ)

/-- Definitional unfolding of `channelCoeff`. -/
theorem channelCoeff_def (Ncp Nfft : ℕ) (Ld Lu : ℕ) (h : ℤ → ℂ) (b : ℤ) (l i : ℕ) :
    channelCoeff Ncp Nfft Ld Lu h b l i =
      (1 / (Nfft : ℂ)) *
        ∑ k ∈ Finset.range Nfft, ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
          h m *
            fourierExp Nfft (-((l : ℤ) * m - (k : ℤ) * ((l : ℤ) - (i : ℤ)) +
              b * (l : ℤ) * (Ncp : ℤ))) *
            (rect Ncp Nfft ((k : ℤ) - m - b * ((Nfft : ℤ) + (Ncp : ℤ))) : ℂ) := by rfl

/-- Representation of `channelCoeff` with the channel tap sum on the outside and the time-window
Fourier sum on the inside. -/
theorem channelCoeff_eq_sum_Icc (Ncp Nfft Ld Lu : ℕ) (h : ℤ → ℂ) (b : ℤ) (l i : ℕ) :
    channelCoeff Ncp Nfft Ld Lu h b l i =
      ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
        h m * fourierExp Nfft (-((l : ℤ) * m)) *
          ((fourierExp Nfft (-(b * (l : ℤ) * (Ncp : ℤ))) / (Nfft : ℂ)) *
            ∑ k ∈ Finset.range Nfft,
              fourierExp Nfft ((k : ℤ) * ((l : ℤ) - (i : ℤ))) *
                (rect Ncp Nfft ((k : ℤ) - m - b * ((Nfft : ℤ) + (Ncp : ℤ))) : ℂ)) := by
  rw [channelCoeff_def, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hphase : -((l : ℤ) * m - (k : ℤ) * ((l : ℤ) - (i : ℤ)) + b * (l : ℤ) * (Ncp : ℤ)) =
      (-((l : ℤ) * m)) + (-(b * (l : ℤ) * (Ncp : ℤ))) + (k : ℤ) * ((l : ℤ) - (i : ℤ)) := by ring
  rw [hphase, fourierExp_add, fourierExp_add]; ring

/-- Specialization of `channelCoeff_eq_sum_Icc` to the current block `b = 0`. -/
theorem channelCoeff_zero_eq_sum_Icc (Ncp Nfft Ld Lu : ℕ) (h : ℤ → ℂ) (l i : ℕ) :
    channelCoeff Ncp Nfft Ld Lu h 0 l i =
      ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
        h m * fourierExp Nfft (-((l : ℤ) * m)) *
          ((1 / (Nfft : ℂ)) *
            ∑ k ∈ Finset.range Nfft,
              fourierExp Nfft ((k : ℤ) * ((l : ℤ) - (i : ℤ))) *
                (rect Ncp Nfft ((k : ℤ) - m) : ℂ)) := by
  rw [channelCoeff_eq_sum_Icc]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp

/-- Specialization of `channelCoeff_eq_sum_Icc` to the same subcarrier `l = i`. -/
theorem channelCoeff_self_eq_sum_Icc (Ncp Nfft Ld Lu : ℕ) (h : ℤ → ℂ) (b : ℤ) (i : ℕ) :
    channelCoeff Ncp Nfft Ld Lu h b i i =
      ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
        h m * fourierExp Nfft (-((i : ℤ) * m)) *
          ((fourierExp Nfft (-(b * (i : ℤ) * (Ncp : ℤ))) / (Nfft : ℂ)) *
            ∑ k ∈ Finset.range Nfft,
              (rect Ncp Nfft ((k : ℤ) - m - b * ((Nfft : ℤ) + (Ncp : ℤ))) : ℂ)) := by
  rw [channelCoeff_eq_sum_Icc]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp

/-- Specialization of `channelCoeff_eq_sum_Icc` to the desired signal coefficient (`b = 0`,
`l = i`). -/
theorem channelCoeff_zero_self_eq_sum_Icc (Ncp Nfft Ld Lu : ℕ) (h : ℤ → ℂ) (i : ℕ) :
    channelCoeff Ncp Nfft Ld Lu h 0 i i =
      ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
        h m * fourierExp Nfft (-((i : ℤ) * m)) *
          ((1 / (Nfft : ℂ)) *
            ∑ k ∈ Finset.range Nfft, (rect Ncp Nfft ((k : ℤ) - m) : ℂ)) := by
  rw [channelCoeff_zero_eq_sum_Icc]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp

/-- For `0 < Nfft`, `channelCoeff` vanishes if `b` is not among the active blocks of the
demodulation window `k ∈ [0, Nfft - 1]` shifted by `m ∈ [-Ld, Lu]`. -/
theorem channelCoeff_eq_zero_of_forall_ne_activeBlock {Ncp Nfft : ℕ} (hN : 0 < Nfft)
    (Ld Lu : ℕ) (h : ℤ → ℂ) {b : ℤ} (l i : ℕ)
    (hb : ∀ k ∈ Finset.range Nfft, ∀ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
      b ≠ activeBlock Ncp Nfft ((k : ℤ) - m)) :
    channelCoeff Ncp Nfft Ld Lu h b l i = 0 := by
  rw [channelCoeff_def]
  suffices hsum : ∑ k ∈ Finset.range Nfft, ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
      h m *
        fourierExp Nfft (-((l : ℤ) * m - (k : ℤ) * ((l : ℤ) - (i : ℤ)) +
          b * (l : ℤ) * (Ncp : ℤ))) *
        (rect Ncp Nfft ((k : ℤ) - m - b * ((Nfft : ℤ) + (Ncp : ℤ))) : ℂ) = 0 by
    rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun m hm ↦ ?_
  rw [rect_sub_mul_add_comm_eq_zero_of_ne hN (hb k hk m hm), Complex.ofReal_zero, mul_zero]

/-- FFT demodulation of the noiseless received signal over a finite block set `B` produces
$\sum_{b \in B} \sum_{l=0}^{N_{\mathrm{sc}}-1} \mathcal{H}_{b,l,i} x_{b,l}$. -/
theorem demodulatedSymbol_receivedSignalNoiselessOn_eq_sum {Ncp Nfft Nsc : ℕ} (hN : 0 < Nfft)
    (hNsc : 0 < Nsc) (Ld Lu : ℕ) (B : Finset ℤ) (h : ℤ → ℂ) (x : ℤ → ℕ → ℂ) (i : ℕ) :
    demodulatedSymbol Nfft Nsc (receivedSignalNoiselessOn Ncp Nfft Nsc Ld Lu B h x) i =
      ∑ b ∈ B, ∑ l ∈ Finset.range Nsc, channelCoeff Ncp Nfft Ld Lu h b l i * x b l := by
  have hsqrt : (Real.sqrt (Nsc : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNsc)).ne'
  rw [demodulatedSymbol_def]
  have h_lhs :
      ((Real.sqrt (Nsc : ℝ) : ℂ) / (Nfft : ℂ)) *
        (∑ k ∈ Finset.range Nfft,
          receivedSignalNoiselessOn Ncp Nfft Nsc Ld Lu B h x (k : ℤ) *
            fourierExp Nfft (-((i : ℤ) * (k : ℤ)))) =
      ∑ k ∈ Finset.range Nfft, ∑ b ∈ B, ∑ l ∈ Finset.range Nsc,
        ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
          (1 / (Nfft : ℂ)) *
            (h m *
              fourierExp Nfft (-((l : ℤ) * m - (k : ℤ) * ((l : ℤ) - (i : ℤ)) +
                b * (l : ℤ) * (Ncp : ℤ))) *
              (rect Ncp Nfft ((k : ℤ) - m - b * ((Nfft : ℤ) + (Ncp : ℤ))) : ℂ)) *
            x b l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [receivedSignalNoiselessOn_eq_sum_blockSignal, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [blockSignal_def, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    have hphase :
        fourierExp Nfft ((l : ℤ) * ((k : ℤ) - m - b * ((Nfft : ℤ) + (Ncp : ℤ)))) *
          fourierExp Nfft (-((i : ℤ) * (k : ℤ))) =
        fourierExp Nfft (-((l : ℤ) * m - (k : ℤ) * ((l : ℤ) - (i : ℤ)) +
          b * (l : ℤ) * (Ncp : ℤ))) := by
      rw [← fourierExp_add, ← fourierExp_sub_mul_nfft hN
        (-((l : ℤ) * m - (k : ℤ) * ((l : ℤ) - (i : ℤ)) + b * (l : ℤ) * (Ncp : ℤ)))
        (b * (l : ℤ))]
      congr 1; ring
    have hscalar : ((Real.sqrt (Nsc : ℝ) : ℂ) / (Nfft : ℂ)) *
        (1 / (Real.sqrt (Nsc : ℝ) : ℂ)) = 1 / (Nfft : ℂ) := by
      rw [mul_one_div, div_div, mul_comm (Nfft : ℂ), ← div_div, div_self hsqrt]
    calc
      ((Real.sqrt (Nsc : ℝ) : ℂ) / (Nfft : ℂ)) *
          (h m * ((1 / (Real.sqrt (Nsc : ℝ) : ℂ)) *
            (x b l * fourierExp Nfft ((l : ℤ) * ((k : ℤ) - m - b * ((Nfft : ℤ) + (Ncp : ℤ))))) *
            (rect Ncp Nfft ((k : ℤ) - m - b * ((Nfft : ℤ) + (Ncp : ℤ))) : ℂ)) *
          fourierExp Nfft (-((i : ℤ) * (k : ℤ)))) =
        (((Real.sqrt (Nsc : ℝ) : ℂ) / (Nfft : ℂ)) * (1 / (Real.sqrt (Nsc : ℝ) : ℂ))) *
          (h m *
            (fourierExp Nfft ((l : ℤ) * ((k : ℤ) - m - b * ((Nfft : ℤ) + (Ncp : ℤ)))) *
              fourierExp Nfft (-((i : ℤ) * (k : ℤ)))) *
            (rect Ncp Nfft ((k : ℤ) - m - b * ((Nfft : ℤ) + (Ncp : ℤ))) : ℂ)) *
          x b l := by ring
      _ = (1 / (Nfft : ℂ)) *
          (h m *
            fourierExp Nfft (-((l : ℤ) * m - (k : ℤ) * ((l : ℤ) - (i : ℤ)) +
              b * (l : ℤ) * (Ncp : ℤ))) *
            (rect Ncp Nfft ((k : ℤ) - m - b * ((Nfft : ℤ) + (Ncp : ℤ))) : ℂ)) *
          x b l := by rw [hscalar, hphase]
  rw [h_lhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [channelCoeff_def, Finset.mul_sum, Finset.sum_mul]

/-- FFT demodulation of the received signal over a finite block set `B` equals the double sum of
channel-weighted data symbols plus the demodulated noise `n[i]`:
$y[i] = \sum_{b \in B} \sum_{l=0}^{N_{\mathrm{sc}}-1} \mathcal{H}_{b,l,i} x_{b,l} + n[i]$. -/
theorem demodulatedSymbol_receivedSignalOn_eq_sum {Ncp Nfft Nsc : ℕ} (hN : 0 < Nfft)
    (hNsc : 0 < Nsc) (Ld Lu : ℕ) (B : Finset ℤ) (h : ℤ → ℂ) (x : ℤ → ℕ → ℂ)
    (z : ℤ → ℂ) (i : ℕ) :
    demodulatedSymbol Nfft Nsc (receivedSignalOn Ncp Nfft Nsc Ld Lu B h x z) i =
      (∑ b ∈ B, ∑ l ∈ Finset.range Nsc, channelCoeff Ncp Nfft Ld Lu h b l i * x b l) +
        demodulatedNoise Nfft Nsc z i := by
  have hadd : demodulatedSymbol Nfft Nsc (receivedSignalOn Ncp Nfft Nsc Ld Lu B h x z) i =
      demodulatedSymbol Nfft Nsc (receivedSignalNoiselessOn Ncp Nfft Nsc Ld Lu B h x) i +
        demodulatedNoise Nfft Nsc z i := by
    simp only [demodulatedSymbol_def, demodulatedNoise_def,
      receivedSignalOn_eq_noiseless_add_noise, add_mul, Finset.sum_add_distrib, mul_add]
  rw [hadd, demodulatedSymbol_receivedSignalNoiselessOn_eq_sum hN hNsc]

/-- Decomposition of the FFT-demodulated symbol $y[i]$ over a finite block set `B` containing `0`
into desired signal ($b = 0, l = i$), inter-carrier interference (ICI, $b = 0, l \ne i$),
inter-symbol interference (ISI, $b \ne 0$), and post-processed AWGN $n[i]$:
$$y[i] = \mathcal{H}_{0,i,i} x_{0,i}
+ \sum_{\substack{l=0 \\ l \ne i}}^{N_{\mathrm{sc}}-1} \mathcal{H}_{0,l,i} x_{0,l}
+ \sum_{l=0}^{N_{\mathrm{sc}}-1} \sum_{b \in B \setminus \{0\}} \mathcal{H}_{b,l,i} x_{b,l}
+ n[i].$$ -/
theorem demodulatedSymbol_receivedSignalOn_eq {Ncp Nfft Nsc : ℕ} (hN : 0 < Nfft)
    {i : ℕ} (hi : i < Nsc) (Ld Lu : ℕ) {B : Finset ℤ} (h0 : (0 : ℤ) ∈ B)
    (h : ℤ → ℂ) (x : ℤ → ℕ → ℂ) (z : ℤ → ℂ) :
    demodulatedSymbol Nfft Nsc (receivedSignalOn Ncp Nfft Nsc Ld Lu B h x z) i =
      channelCoeff Ncp Nfft Ld Lu h 0 i i * x 0 i +
        (∑ l ∈ (Finset.range Nsc).erase i, channelCoeff Ncp Nfft Ld Lu h 0 l i * x 0 l) +
        (∑ l ∈ Finset.range Nsc, ∑ b ∈ B.erase 0, channelCoeff Ncp Nfft Ld Lu h b l i * x b l) +
        demodulatedNoise Nfft Nsc z i := by
  have hNsc : 0 < Nsc := Nat.zero_lt_of_lt hi
  rw [demodulatedSymbol_receivedSignalOn_eq_sum hN hNsc]
  congr 1
  rw [← Finset.add_sum_erase B _ h0,
    ← Finset.add_sum_erase (Finset.range Nsc) _ (Finset.mem_range.mpr hi),
    Finset.sum_comm (s := B.erase 0)]

/-- FFT demodulation of the received signal over all blocks $b \in \mathbb{Z}$ equals the sum of
channel-weighted data symbols over $b \in \mathbb{Z}$ and $l \in [0, N_{\mathrm{sc}} - 1]$ plus
the demodulated noise $n[i]$:
$y[i] = \sum_{b \in \mathbb{Z}} \sum_{l=0}^{N_{\mathrm{sc}}-1} \mathcal{H}_{b,l,i} x_{b,l}
+ n[i]$. -/
theorem demodulatedSymbol_receivedSignal_eq_tsum {Ncp Nfft Nsc : ℕ} (hN : 0 < Nfft)
    (hNsc : 0 < Nsc) (Ld Lu : ℕ) (h : ℤ → ℂ) (x : ℤ → ℕ → ℂ) (z : ℤ → ℂ) (i : ℕ) :
    demodulatedSymbol Nfft Nsc (receivedSignal Ncp Nfft Nsc Ld Lu h x z) i =
      (∑' b : ℤ, ∑ l ∈ Finset.range Nsc, channelCoeff Ncp Nfft Ld Lu h b l i * x b l) +
        demodulatedNoise Nfft Nsc z i := by
  let B : Finset ℤ :=
    (Finset.range Nfft).biUnion fun k : ℕ ↦
      (Finset.Icc (-(Ld : ℤ)) (Lu : ℤ)).image fun m ↦ activeBlock Ncp Nfft ((k : ℤ) - m)
  have hB : ∀ k ∈ Finset.range Nfft, ∀ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
      activeBlock Ncp Nfft ((k : ℤ) - m) ∈ B := fun k hk m hm ↦
    Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_image_of_mem _ hm⟩
  have hdemod :
      demodulatedSymbol Nfft Nsc (receivedSignal Ncp Nfft Nsc Ld Lu h x z) i =
        demodulatedSymbol Nfft Nsc (receivedSignalOn Ncp Nfft Nsc Ld Lu B h x z) i := by
    rw [demodulatedSymbol_def, demodulatedSymbol_def]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [receivedSignalOn_eq_receivedSignal hN Nsc Ld Lu h x z (hB k hk)]
  rw [hdemod, demodulatedSymbol_receivedSignalOn_eq_sum hN hNsc]
  congr 1; symm
  refine tsum_eq_sum fun b hb ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  have hcoeff : channelCoeff Ncp Nfft Ld Lu h b l i = 0 :=
    channelCoeff_eq_zero_of_forall_ne_activeBlock hN Ld Lu h l i
      fun k hk m hm h_eq ↦ hb (h_eq ▸ hB k hk m hm)
  rw [hcoeff, zero_mul]

/-- Decomposition of the FFT-demodulated symbol $y[i]$ over all integer blocks $b \in \mathbb{Z}$
into desired signal ($b = 0, l = i$), inter-carrier interference (ICI, $b = 0, l \ne i$),
inter-symbol interference (ISI, $b \ne 0$), and post-processed AWGN $n[i]$:
$$y[i] = \mathcal{H}_{0,i,i} x_{0,i}
+ \sum_{\substack{l=0 \\ l \ne i}}^{N_{\mathrm{sc}}-1} \mathcal{H}_{0,l,i} x_{0,l}
+ \sum_{l=0}^{N_{\mathrm{sc}}-1} \sum_{b \in \mathbb{Z},\, b \ne 0} \mathcal{H}_{b,l,i} x_{b,l}
+ n[i].$$ -/
theorem demodulatedSymbol_receivedSignal_eq {Ncp Nfft Nsc : ℕ} (hN : 0 < Nfft)
    {i : ℕ} (hi : i < Nsc) (Ld Lu : ℕ) (h : ℤ → ℂ) (x : ℤ → ℕ → ℂ) (z : ℤ → ℂ) :
    demodulatedSymbol Nfft Nsc (receivedSignal Ncp Nfft Nsc Ld Lu h x z) i =
      channelCoeff Ncp Nfft Ld Lu h 0 i i * x 0 i +
        (∑ l ∈ (Finset.range Nsc).erase i, channelCoeff Ncp Nfft Ld Lu h 0 l i * x 0 l) +
        (∑ l ∈ Finset.range Nsc,
          ∑' b : ℤ, if b = 0 then 0 else channelCoeff Ncp Nfft Ld Lu h b l i * x b l) +
        demodulatedNoise Nfft Nsc z i := by
  let B : Finset ℤ :=
    insert 0 ((Finset.range Nfft).biUnion fun k : ℕ ↦
      (Finset.Icc (-(Ld : ℤ)) (Lu : ℤ)).image fun m ↦ activeBlock Ncp Nfft ((k : ℤ) - m))
  have h0 : (0 : ℤ) ∈ B := Finset.mem_insert_self 0 _
  have hB : ∀ k ∈ Finset.range Nfft, ∀ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
      activeBlock Ncp Nfft ((k : ℤ) - m) ∈ B := fun k hk m hm ↦
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_image_of_mem _ hm⟩)
  have hdemod :
      demodulatedSymbol Nfft Nsc (receivedSignal Ncp Nfft Nsc Ld Lu h x z) i =
        demodulatedSymbol Nfft Nsc (receivedSignalOn Ncp Nfft Nsc Ld Lu B h x z) i := by
    rw [demodulatedSymbol_def, demodulatedSymbol_def]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [receivedSignalOn_eq_receivedSignal hN Nsc Ld Lu h x z (hB k hk)]
  rw [hdemod, demodulatedSymbol_receivedSignalOn_eq hN hi Ld Lu h0]
  congr 2
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  symm
  rw [tsum_eq_sum (s := B.erase 0)]
  · refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
    simp [hb0]
  · intro b hb
    by_cases hb0 : b = 0
    · simp [hb0]
    · have hbB : b ∉ B := fun hmem ↦ hb (Finset.mem_erase.mpr ⟨hb0, hmem⟩)
      have hcoeff : channelCoeff Ncp Nfft Ld Lu h b l i = 0 :=
        channelCoeff_eq_zero_of_forall_ne_activeBlock hN Ld Lu h l i
          fun k hk m hm h_eq ↦ hbB (h_eq ▸ hB k hk m hm)
      simp [hb0, hcoeff]

end Papers.arxiv_2101_09601
end
