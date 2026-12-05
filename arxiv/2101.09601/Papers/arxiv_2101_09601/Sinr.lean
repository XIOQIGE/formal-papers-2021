module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Renaud-Alexandre Pitaval, "A note on simplified SINR expressions for OFDM with insufficient CP",
arXiv:2101.09601 (v1), https://arxiv.org/abs/2101.09601. Original paper copyright (c) 2021
Renaud-Alexandre Pitaval, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2101_09601.ChannelCoefficients

/-!
# Simplified SINR and Causal Channel Expressions for OFDM with Insufficient CP

This module formalizes Section II ("SINR", lines 232–243), Section II.B
("Further simplification with $L_d, L_u \le N_{\mathrm{fft}} - 1$", lines 289–314), Section II.C
("Further simplification with $L_d = 0$ and $L_u \le N_{\mathrm{fft}} - 1$", lines 315–341),
Section IV.C ("Special cases $L_u, L_d \le N_{\mathrm{fft}} - 1$", lines 477–517), and the
Abstract simplified SINR and causal SINR expressions (lines 108–145) of Renaud-Alexandre Pitaval,
*A note on simplified SINR expressions for OFDM with insufficient CP* (`arXiv:2101.09601v1`).

When the non-causal and causal channel delay spreads satisfy $L_d, L_u \le N_{\mathrm{fft}} - 1$,
inter-symbol interference (ISI) is confined to the immediately preceding block ($b = -1$) and
the immediately following block ($b = 1$):
- The block-$(\pm 1)$ ISI weight functions $a_{-1,l,i}[m]$ and $a_{1,l,i}[m]$ reduce on
  $[-N_{\mathrm{fft}}, N_{\mathrm{fft}}]$ to phase-rotated multiples of $1 - c[m]$ for $l = i$ and
  $-\tilde{c}_{l,i}[m]$ for $l \ne i$, and vanish on the complementary half-intervals.
- All composite channel coefficients $\mathcal{H}_{b,l,i}$ with $|b| > 1$ vanish identically, so
  the general SINR expression over all blocks $b \in \mathbb{Z} \setminus \{0\}$ collapses to the
  three-block simplified SINR in terms of $\mathcal{H}_{0,l,i}$ and the phase-stripped ISI channel
  coefficients $\tilde{\mathcal{H}}_{-1,l,i}$ (`prevIsiCoeff`) and $\tilde{\mathcal{H}}_{1,l,i}$
  (`nextIsiCoeff`).
- When the channel is causal ($L_d = 0$) and $L_u \le N_{\mathrm{fft}} - 1$, the next-block ISI
  coefficient $\mathcal{H}_{1,l,i}$ also vanishes, $\mathcal{H}_{-1,i,i}$ reduces to
  $e^{j 2\pi i N_{\mathrm{cp}} / N_{\mathrm{fft}}} (\mathcal{H}_i - \mathcal{H}_{0,i,i})$ where
  $\mathcal{H}_i$ (`channelFourierTransform`) is the unwindowed channel DFT at subcarrier $i$,
  $\mathcal{H}_{-1,l,i} = -e^{j 2\pi l N_{\mathrm{cp}} / N_{\mathrm{fft}}} \mathcal{H}_{0,l,i}$
  for $l \ne i$, and the SINR depends only on $\mathcal{H}_i$ and the current-block coefficients
  $\mathcal{H}_{0,l,i}$.

## Main declarations

- `Papers.arxiv_2101_09601.snr`: signal-to-noise ratio $\mathrm{SNR} = P / \sigma_n^2$.
- `Papers.arxiv_2101_09601.sinrOn`: signal-to-interference-plus-noise ratio $\mathrm{SINR}_i$ over
  a finite block set $B$.
- `Papers.arxiv_2101_09601.sinr`: signal-to-interference-plus-noise ratio $\mathrm{SINR}_i$ over
  all integer blocks $b \in \mathbb{Z}$ (Eq. 7).
- `Papers.arxiv_2101_09601.isiWeight_neg_one_self_eq_sub_desiredWeight`: identity
  $a_{-1,i,i}[m] = e^{j 2\pi i N_{\mathrm{cp}} / N_{\mathrm{fft}}} (1 - c[m])$ for
  $0 \le m \le N_{\mathrm{fft}} + 2 N_{\mathrm{cp}}$ (Eq. 45).
- `Papers.arxiv_2101_09601.isiWeight_one_self_eq_sub_desiredWeight`: identity
  $a_{1,i,i}[m] = e^{-j 2\pi i N_{\mathrm{cp}} / N_{\mathrm{fft}}} (1 - c[m])$ for
  $-N_{\mathrm{fft}} \le m \le 0$ (repaired Eq. 46).
- `Papers.arxiv_2101_09601.isiWeight_neg_one_eq_neg_iciWeight`: identity
  $a_{-1,l,i}[m] = -e^{j 2\pi l N_{\mathrm{cp}} / N_{\mathrm{fft}}} \tilde{c}_{l,i}[m]$ for
  $l \ne i$ and $0 \le m \le N_{\mathrm{fft}} + 2 N_{\mathrm{cp}}$ (Eq. 47).
- `Papers.arxiv_2101_09601.isiWeight_one_eq_neg_iciWeight`: identity
  $a_{1,l,i}[m] = -e^{-j 2\pi l N_{\mathrm{cp}} / N_{\mathrm{fft}}} \tilde{c}_{l,i}[m]$ for
  $l \ne i$ and $-N_{\mathrm{fft}} \le m \le 0$ (Eq. 48).
- `Papers.arxiv_2101_09601.prevIsiCoeff`: phase-stripped previous-block ISI channel coefficient
  $\tilde{\mathcal{H}}_{-1,l,i}$.
- `Papers.arxiv_2101_09601.nextIsiCoeff`: phase-stripped next-block ISI channel coefficient
  $\tilde{\mathcal{H}}_{1,l,i}$.
- `Papers.arxiv_2101_09601.channelCoeff_neg_one_eq_ite`: simplified expression for the
  previous-block ISI coefficient $\mathcal{H}_{-1,l,i}$ when $L_u \le N_{\mathrm{fft}} - 1$
  (Eq. 14).
- `Papers.arxiv_2101_09601.channelCoeff_one_eq_ite`: simplified expression for the consecutive-block
  ISI coefficient $\mathcal{H}_{1,l,i}$ when $L_d \le N_{\mathrm{fft}} - 1$ (repaired Eq. 15).
- `Papers.arxiv_2101_09601.exists_channelCoeff_one_ne_literal_pos_phase`: counterexample showing
  that the literal positive phase factor $e^{+j 2\pi l N_{\mathrm{cp}} / N_{\mathrm{fft}}}$ printed
  in Eq. (15) and Eq. (46) is false on a 4-subcarrier OFDM system.
- `Papers.arxiv_2101_09601.channelCoeff_eq_zero_of_one_lt_abs`: vanishing of $\mathcal{H}_{b,l,i}$
  for $|b| > 1$ when $L_d, L_u \le N_{\mathrm{fft}} - 1$ (Eq. 16).
- `Papers.arxiv_2101_09601.sinr_eq_simplified`: Abstract simplified SINR expression for
  $L_d, L_u \le N_{\mathrm{fft}} - 1$.
- `Papers.arxiv_2101_09601.channelFourierTransform`: channel discrete Fourier transform
  $\mathcal{H}_i = \sum_{m=0}^{L_u} h[m] e^{-j 2\pi i m / N_{\mathrm{fft}}}$ (Eq. 19).
- `Papers.arxiv_2101_09601.channelCoeff_causal_eq_zero`: vanishing of $\mathcal{H}_{b,l,i}$ for
  $b \notin \{-1, 0\}$ when $L_d = 0$ and $L_u \le N_{\mathrm{fft}} - 1$ (Eq. 17).
- `Papers.arxiv_2101_09601.channelCoeff_causal_neg_one_eq_ite`: causal previous-block ISI reduction
  expressing $\mathcal{H}_{-1,l,i}$ in terms of $\mathcal{H}_i$ and $\mathcal{H}_{0,l,i}$ (Eq. 18).
- `Papers.arxiv_2101_09601.sinr_causal_eq`: causal SINR formula depending only on $\mathcal{H}_i$
  and current-block coefficients $\mathcal{H}_{0,l,i}$ (Eq. 20).

## Source correspondence

- Section II intro, Eq. (7) (lines 234–241): `snr`, `snr_def`,
  `snr_eq_of_demodulatedNoiseVariance`, `sinrOn`, `sinrOn_def`, `sinr`, `sinr_def`.
- Section IV.C, Eqs. (45)–(52) (lines 477–516): `isiWeight_neg_one_self_eq_sub_desiredWeight`,
  `isiWeight_one_self_eq_sub_desiredWeight`, `isiWeight_neg_one_eq_neg_iciWeight`,
  `isiWeight_one_eq_neg_iciWeight`, `isiWeight_neg_one_of_le_ncp`,
  `isiWeight_neg_one_self_of_le_ncp`, `isiWeight_one_of_nonneg`, `isiWeight_one_self_of_nonneg`,
  `isiWeight_neg_one_self_eq_ite`, `isiWeight_neg_one_eq_ite`, `isiWeight_one_self_eq_ite`,
  `isiWeight_one_eq_ite`.
- Abstract (lines 108–122) and Section II.B, Eqs. (14)–(16) (lines 289–314): `prevIsiCoeff`,
  `nextIsiCoeff`, `channelCoeff_neg_one_self_eq`, `channelCoeff_neg_one_self_eq_prevIsiCoeff`,
  `channelCoeff_neg_one_ne_eq`, `channelCoeff_neg_one_ne_eq_prevIsiCoeff`,
  `channelCoeff_neg_one_eq_ite`, `norm_channelCoeff_neg_one_eq`, `channelCoeff_one_self_eq`,
  `channelCoeff_one_self_eq_nextIsiCoeff`, `channelCoeff_one_ne_eq`,
  `channelCoeff_one_ne_eq_nextIsiCoeff`, `channelCoeff_one_eq_ite`, `norm_channelCoeff_one_eq`,
  `channelCoeff_eq_zero_of_lt_neg_one_or_one_lt`, `channelCoeff_eq_zero_of_one_lt_abs`,
  `sinr_eq_simplified`.
- Abstract (lines 136–144) and Section II.C, Eqs. (17)–(20) (lines 315–341):
  `channelFourierTransform`, `channelCoeff_causal_one_eq_zero`, `channelCoeff_causal_eq_zero`,
  `channelCoeff_causal_neg_one_self_eq`, `channelCoeff_causal_neg_one_ne_eq`,
  `channelCoeff_causal_neg_one_eq_ite`, `sinr_causal_eq`.

## Formalization notes

- In Section II.B, Eq. (15) (lines 304–305) and Section IV.C, Eq. (46) (line 484), the display for
  the consecutive block ($b = 1$) prints $\mathcal{H}_{-1,l,i}$ on the left-hand side of Eq. (15)
  (copy-pasted from Eq. 14) and writes the phase prefactor with a positive exponent
  $e^{+j 2\pi l N_{\mathrm{cp}} / N_{\mathrm{fft}}}$ (respectively
  $e^{+j 2\pi i N_{\mathrm{cp}} / N_{\mathrm{fft}}}$ in Eq. 46). By the general block-$b$ formula
  $a_{b,l,i}[m] = e^{-j 2\pi b l N_{\mathrm{cp}} / N_{\mathrm{fft}}} \dots$ in Eqs. (13), (38),
  (40), and (43) at $b = 1$, and as correctly printed in Eqs. (48), (51), and (52) (lines 490,
  507, 511), the consecutive-block coefficient is $\mathcal{H}_{1,l,i}$ and its phase prefactor is
  $e^{-j 2\pi l N_{\mathrm{cp}} / N_{\mathrm{fft}}}$ (`channelCoeff_one_eq_ite`,
  `isiWeight_one_self_eq_sub_desiredWeight`). The counterexample theorems
  `isiWeight_one_self_ne_literal_pos_phase` and `exists_channelCoeff_one_ne_literal_pos_phase`
  demonstrate that the literal positive exponent fails on a 4-subcarrier OFDM system
  ($N_{\mathrm{fft}} = 4, N_{\mathrm{cp}} = 1, L_d = L_u = 1, l = i = 1$).
- In Section IV.C, Eq. (51) (line 507), the first branch condition is printed as
  $N_{\mathrm{fft}} \le m \le 0$; as shown in Eqs. (46) and (52) (lines 484, 511), the intended
  lower bound is $-N_{\mathrm{fft}} \le m \le 0$ (`isiWeight_one_self_eq_ite`).
- In the Abstract (line 108), the numerator of the displayed $\mathrm{SINR}_i$ formula is printed
  as $|\mathcal{H}_{0,l,i}|^2$ with unbound index $l$; as defined immediately below in line 112 and
  in Eq. (7) (line 237) and Eq. (20) (line 337; also displayed in the Abstract at line 138), the
  desired signal power in the numerator is $|\mathcal{H}_{0,i,i}|^2$ (`sinr_eq_simplified`).
-/

public section

namespace Papers.arxiv_2101_09601

open Complex
open scoped BigOperators

/-! ### 1. Signal-to-noise ratio (SNR) and general SINR definitions -/

/-- The signal-to-noise ratio $\mathrm{SNR} = P / \sigma_n^2$, where $P$ is the average data symbol
power and $\sigma_n^2$ is the post-FFT AWGN variance on each subcarrier (Section II, line 240). -/
noncomputable def snr (P σn_sq : ℝ) : ℝ := P / σn_sq

/-- Definitional unfolding of `snr`. -/
theorem snr_def (P σn_sq : ℝ) : snr P σn_sq = P / σn_sq := by rfl

/-- Expression for `snr` in terms of the pre-FFT time-domain noise variance $\sigma_z^2$ via
`demodulatedNoiseVariance` ($\sigma_n^2 = (N_{\mathrm{sc}} / N_{\mathrm{fft}}) \sigma_z^2$). -/
theorem snr_eq_of_demodulatedNoiseVariance (P : ℝ) (Nfft Nsc : ℕ) (σz_sq : ℝ) :
    snr P (demodulatedNoiseVariance Nfft Nsc σz_sq) =
      P / (((Nsc : ℝ) / (Nfft : ℝ)) * σz_sq) := by
  rw [snr_def, demodulatedNoiseVariance_def]

/-- The signal-to-interference-plus-noise ratio $\mathrm{SINR}_i$ on the $i$-th subcarrier when
transmission is restricted to a finite set of OFDM blocks `B : Finset ℤ`:
$$\mathrm{SINR}_{B,i} = \frac{|\mathcal{H}_{0,i,i}|^2}
{\sum_{\substack{l=0 \\ l \ne i}}^{N_{\mathrm{sc}}-1} |\mathcal{H}_{0,l,i}|^2
+ \sum_{l=0}^{N_{\mathrm{sc}}-1} \sum_{b \in B \setminus \{0\}} |\mathcal{H}_{b,l,i}|^2
+ 1 / \mathrm{SNR}}.$$ -/
noncomputable def sinrOn (Ncp Nfft Nsc Ld Lu : ℕ) (B : Finset ℤ) (h : ℤ → ℂ) (snrVal : ℝ)
    (i : ℕ) : ℝ :=
  ‖channelCoeff Ncp Nfft Ld Lu h 0 i i‖ ^ 2 /
    ((∑ l ∈ (Finset.range Nsc).erase i, ‖channelCoeff Ncp Nfft Ld Lu h 0 l i‖ ^ 2) +
      (∑ l ∈ Finset.range Nsc, ∑ b ∈ B.erase 0, ‖channelCoeff Ncp Nfft Ld Lu h b l i‖ ^ 2) +
      1 / snrVal)

/-- Definitional unfolding of `sinrOn`. -/
theorem sinrOn_def (Ncp Nfft Nsc Ld Lu : ℕ) (B : Finset ℤ) (h : ℤ → ℂ) (snrVal : ℝ) (i : ℕ) :
    sinrOn Ncp Nfft Nsc Ld Lu B h snrVal i =
      ‖channelCoeff Ncp Nfft Ld Lu h 0 i i‖ ^ 2 /
        ((∑ l ∈ (Finset.range Nsc).erase i, ‖channelCoeff Ncp Nfft Ld Lu h 0 l i‖ ^ 2) +
          (∑ l ∈ Finset.range Nsc, ∑ b ∈ B.erase 0, ‖channelCoeff Ncp Nfft Ld Lu h b l i‖ ^ 2) +
          1 / snrVal) := by rfl

/-- The signal-to-interference-plus-noise ratio $\mathrm{SINR}_i$ on the $i$-th subcarrier over all
integer blocks $b \in \mathbb{Z}$ (Section II, Eq. 7, lines 235–239):
$$\mathrm{SINR}_i = \frac{|\mathcal{H}_{0,i,i}|^2}
{\sum_{\substack{l=0 \\ l \ne i}}^{N_{\mathrm{sc}}-1} |\mathcal{H}_{0,l,i}|^2
+ \sum_{l=0}^{N_{\mathrm{sc}}-1} \sum_{b \ne 0} |\mathcal{H}_{b,l,i}|^2
+ 1 / \mathrm{SNR}}.$$ -/
noncomputable def sinr (Ncp Nfft Nsc Ld Lu : ℕ) (h : ℤ → ℂ) (snrVal : ℝ) (i : ℕ) : ℝ :=
  ‖channelCoeff Ncp Nfft Ld Lu h 0 i i‖ ^ 2 /
    ((∑ l ∈ (Finset.range Nsc).erase i, ‖channelCoeff Ncp Nfft Ld Lu h 0 l i‖ ^ 2) +
      (∑ l ∈ Finset.range Nsc,
        ∑' b : ℤ, if b = 0 then 0 else ‖channelCoeff Ncp Nfft Ld Lu h b l i‖ ^ 2) +
      1 / snrVal)

/-- Definitional unfolding of `sinr`. -/
theorem sinr_def (Ncp Nfft Nsc Ld Lu : ℕ) (h : ℤ → ℂ) (snrVal : ℝ) (i : ℕ) :
    sinr Ncp Nfft Nsc Ld Lu h snrVal i =
      ‖channelCoeff Ncp Nfft Ld Lu h 0 i i‖ ^ 2 /
        ((∑ l ∈ (Finset.range Nsc).erase i, ‖channelCoeff Ncp Nfft Ld Lu h 0 l i‖ ^ 2) +
          (∑ l ∈ Finset.range Nsc,
            ∑' b : ℤ, if b = 0 then 0 else ‖channelCoeff Ncp Nfft Ld Lu h b l i‖ ^ 2) +
          1 / snrVal) := by rfl

/-! ### 2. Section IV.C: Special-case ISI weight identities ($L_u, L_d \le N_{\mathrm{fft}} - 1$) -/

/-- For $m \le -N_{\mathrm{fft}}$, the ICI weight vanishes ($\tilde{c}_{l,i}[m] = 0$), including
at the boundary $m = -N_{\mathrm{fft}}$. -/
theorem iciWeight_of_le_neg_nfft {Ncp Nfft : ℕ} (l i : ℕ) {m : ℤ} (hm : m ≤ -(Nfft : ℤ)) :
    iciWeight Ncp Nfft l i m = 0 := by
  rcases lt_or_eq_of_le hm with hlt | rfl
  · exact iciWeight_of_lt_neg_nfft l i hlt
  · rw [iciWeight_eq_sum_Icc_of_neg_nfft_le_nonpos l i le_rfl (by omega)]
    have hempty : Finset.Icc (0 : ℤ) ((Nfft : ℤ) - 1 + -(Nfft : ℤ)) = ∅ :=
      Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty, mul_zero]

/-- For $N_{\mathrm{fft}} + N_{\mathrm{cp}} \le m$, the ICI weight vanishes
($\tilde{c}_{l,i}[m] = 0$), including at the boundary $m = N_{\mathrm{fft}} + N_{\mathrm{cp}}$. -/
theorem iciWeight_of_add_nfft_le {Ncp Nfft : ℕ} (l i : ℕ) {m : ℤ}
    (hm : (Nfft : ℤ) + (Ncp : ℤ) ≤ m) :
    iciWeight Ncp Nfft l i m = 0 := by
  rcases lt_or_eq_of_le hm with hgt | h_eq
  · exact iciWeight_of_add_nfft_lt l i hgt
  · subst h_eq
    rw [iciWeight_eq_sum_Icc_of_ncp_le_add_nfft l i (by omega) le_rfl]
    have hempty : Finset.Icc (-((Ncp : ℤ) - ((Nfft : ℤ) + (Ncp : ℤ)))) ((Nfft : ℤ) - 1) = ∅ :=
      Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty, mul_zero]

/-- Same-subcarrier previous-block ISI weight identity (Section IV.C, Eq. 45, line 481):
for $0 < N_{\mathrm{fft}}$ and $0 \le m \le N_{\mathrm{fft}} + 2 N_{\mathrm{cp}}$,
$$a_{-1,i,i}[m] = e^{j 2\pi i N_{\mathrm{cp}} / N_{\mathrm{fft}}} (1 - c[m]).$$ -/
theorem isiWeight_neg_one_self_eq_sub_desiredWeight {Ncp Nfft : ℕ} (hN : 0 < Nfft) (i : ℕ)
    {m : ℤ} (h₁ : 0 ≤ m) (h₂ : m ≤ (Nfft : ℤ) + 2 * (Ncp : ℤ)) :
    isiWeight Ncp Nfft (-1) i i m =
      fourierExp Nfft ((i : ℤ) * (Ncp : ℤ)) * (1 - (desiredWeight Ncp Nfft m : ℂ)) := by
  have hNr : (Nfft : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [isiWeight_self_eq_desiredWeight]
  have hphase : -((-1 : ℤ) * (i : ℤ) * (Ncp : ℤ)) = (i : ℤ) * (Ncp : ℤ) := by ring
  rw [hphase]
  congr 1
  rcases le_or_gt m (Ncp : ℤ) with hm1 | hm1
  · have h_cm : desiredWeight Ncp Nfft m = 1 := desiredWeight_of_nonneg_le_ncp hN h₁ hm1
    have h_shift : desiredWeight Ncp Nfft (m + (-1 : ℤ) * ((Nfft : ℤ) + (Ncp : ℤ))) = 0 := by
      rcases lt_or_eq_of_le hm1 with hlt | rfl
      · exact desiredWeight_of_lt_neg_nfft (by omega)
      · rw [desiredWeight_of_neg_nfft_le_nonpos (by omega) (by omega)]
        push_cast; ring
    rw [h_cm, h_shift]
    simp
  · rcases le_or_gt m ((Ncp : ℤ) + (Nfft : ℤ)) with hm2 | hm2
    · have h_cm : desiredWeight Ncp Nfft m =
          ((Nfft : ℝ) - ((m : ℝ) - (Ncp : ℝ))) / (Nfft : ℝ) :=
        desiredWeight_of_ncp_le_add_nfft (by omega) hm2
      have h_shift : desiredWeight Ncp Nfft (m + (-1 : ℤ) * ((Nfft : ℤ) + (Ncp : ℤ))) =
          ((Nfft : ℝ) + ((m + (-1 : ℤ) * ((Nfft : ℤ) + (Ncp : ℤ)) : ℤ) : ℝ)) / (Nfft : ℝ) :=
        desiredWeight_of_neg_nfft_le_nonpos (by omega) (by omega)
      have h_eq : ((Nfft : ℝ) + ((m + (-1 : ℤ) * ((Nfft : ℤ) + (Ncp : ℤ)) : ℤ) : ℝ)) /
            (Nfft : ℝ) =
          1 - ((Nfft : ℝ) - ((m : ℝ) - (Ncp : ℝ))) / (Nfft : ℝ) := by
        push_cast
        rw [one_sub_div hNr]
        congr 1; ring
      rw [h_shift, h_cm, h_eq, Complex.ofReal_sub, Complex.ofReal_one]
    · have h_cm : desiredWeight Ncp Nfft m = 0 := desiredWeight_of_add_nfft_lt hm2
      have h_shift : desiredWeight Ncp Nfft (m + (-1 : ℤ) * ((Nfft : ℤ) + (Ncp : ℤ))) = 1 :=
        desiredWeight_of_nonneg_le_ncp hN (by omega) (by omega)
      rw [h_cm, h_shift]
      simp

/-- Same-subcarrier consecutive-block ISI weight identity (Section IV.C, repaired Eq. 46,
line 484): for $0 < N_{\mathrm{fft}}$ and $-N_{\mathrm{fft}} \le m \le 0$,
$$a_{1,i,i}[m] = e^{-j 2\pi i N_{\mathrm{cp}} / N_{\mathrm{fft}}} (1 - c[m]).$$ -/
theorem isiWeight_one_self_eq_sub_desiredWeight {Ncp Nfft : ℕ} (hN : 0 < Nfft) (i : ℕ)
    {m : ℤ} (h₁ : -(Nfft : ℤ) ≤ m) (h₂ : m ≤ 0) :
    isiWeight Ncp Nfft 1 i i m =
      fourierExp Nfft (-((i : ℤ) * (Ncp : ℤ))) * (1 - (desiredWeight Ncp Nfft m : ℂ)) := by
  have hNr : (Nfft : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [isiWeight_self_eq_desiredWeight]
  have hphase : -((1 : ℤ) * (i : ℤ) * (Ncp : ℤ)) = -((i : ℤ) * (Ncp : ℤ)) := by ring
  rw [hphase]
  congr 1
  have h_cm : desiredWeight Ncp Nfft m = ((Nfft : ℝ) + (m : ℝ)) / (Nfft : ℝ) :=
    desiredWeight_of_neg_nfft_le_nonpos h₁ h₂
  have h_shift : desiredWeight Ncp Nfft (m + (1 : ℤ) * ((Nfft : ℤ) + (Ncp : ℤ))) =
      ((Nfft : ℝ) - (((m + (1 : ℤ) * ((Nfft : ℤ) + (Ncp : ℤ)) : ℤ) : ℝ) - (Ncp : ℝ))) /
        (Nfft : ℝ) :=
    desiredWeight_of_ncp_le_add_nfft (by omega) (by omega)
  have h_eq :
      ((Nfft : ℝ) - (((m + (1 : ℤ) * ((Nfft : ℤ) + (Ncp : ℤ)) : ℤ) : ℝ) - (Ncp : ℝ))) /
          (Nfft : ℝ) =
        1 - ((Nfft : ℝ) + (m : ℝ)) / (Nfft : ℝ) := by
    push_cast
    rw [one_sub_div hNr]
    congr 1; ring
  rw [h_shift, h_cm, h_eq, Complex.ofReal_sub, Complex.ofReal_one]

/-- Counterexample to the literal positive phase exponent in Eq. (46) (line 484): for
$N_{\mathrm{fft}} = 4$, $N_{\mathrm{cp}} = 1$, $i = 1$, and $m = -1 \in [-4, 0]$,
$a_{1,1,1}[-1] \ne e^{+j 2\pi \cdot 1 \cdot 1 / 4} (1 - c[-1])$. -/
theorem isiWeight_one_self_ne_literal_pos_phase :
    isiWeight 1 4 1 1 1 (-1) ≠
      fourierExp 4 ((1 : ℤ) * (1 : ℤ)) * (1 - (desiredWeight 1 4 (-1) : ℂ)) := by
  rw [isiWeight_one_self_eq_sub_desiredWeight (by decide) 1 (by omega) (by omega)]
  intro h
  have hc : (1 : ℂ) - (desiredWeight 1 4 (-1) : ℂ) ≠ 0 := by
    rw [desiredWeight_of_neg_nfft_le_nonpos (by omega) (by omega)]
    norm_num
  have hfe := mul_right_cancel₀ hc h
  have hdiv : fourierExp 4 ((1 : ℤ) - (-1 : ℤ)) = 1 := by
    rw [fourierExp_sub, div_eq_one_iff_eq (fourierExp_ne_zero 4 (-1))]
    exact hfe.symm
  rw [fourierExp_eq_one_iff_dvd (by decide)] at hdiv
  omega

/-- Cross-subcarrier previous-block ISI weight identity (Section IV.C, Eq. 47, line 487):
for $l, i < N_{\mathrm{fft}}$ with $l \ne i$ and
$0 \le m \le N_{\mathrm{fft}} + 2 N_{\mathrm{cp}}$,
$$a_{-1,l,i}[m] = -e^{j 2\pi l N_{\mathrm{cp}} / N_{\mathrm{fft}}} \tilde{c}_{l,i}[m].$$ -/
theorem isiWeight_neg_one_eq_neg_iciWeight {Ncp Nfft l i : ℕ} (hl : l < Nfft) (hi : i < Nfft)
    (hli : l ≠ i) {m : ℤ} (h₁ : 0 ≤ m) (h₂ : m ≤ (Nfft : ℤ) + 2 * (Ncp : ℤ)) :
    isiWeight Ncp Nfft (-1) l i m =
      -fourierExp Nfft ((l : ℤ) * (Ncp : ℤ)) * iciWeight Ncp Nfft l i m := by
  have hN : 0 < Nfft := Nat.zero_lt_of_lt hl
  rw [isiWeight_eq_iciWeight]
  have hphase : -((-1 : ℤ) * (l : ℤ) * (Ncp : ℤ)) = (l : ℤ) * (Ncp : ℤ) := by ring
  rw [hphase]
  suffices h_ici :
      iciWeight Ncp Nfft l i (m + (-1 : ℤ) * ((Nfft : ℤ) + (Ncp : ℤ))) =
        -iciWeight Ncp Nfft l i m by
    rw [h_ici]; ring
  rcases le_or_gt m (Ncp : ℤ) with hm1 | hm1
  · have h_rhs : iciWeight Ncp Nfft l i m = 0 := iciWeight_of_nonneg_le_ncp hl hi hli h₁ hm1
    have h_lhs : iciWeight Ncp Nfft l i (m + (-1 : ℤ) * ((Nfft : ℤ) + (Ncp : ℤ))) = 0 :=
      iciWeight_of_le_neg_nfft l i (by omega)
    rw [h_lhs, h_rhs, neg_zero]
  · rcases le_or_gt m ((Nfft : ℤ) + (Ncp : ℤ)) with hm2 | hm2
    · rw [iciWeight_of_neg_nfft_le_nonpos hl hi hli (by omega) (by omega),
        iciWeight_of_ncp_le_add_nfft hl hi hli (by omega) hm2]
      have hper :
          fourierExp Nfft ((m + (-1 : ℤ) * ((Nfft : ℤ) + (Ncp : ℤ))) * ((l : ℤ) - (i : ℤ))) =
            fourierExp Nfft ((m - (Ncp : ℤ)) * ((l : ℤ) - (i : ℤ))) := by
        have harg : (m + (-1 : ℤ) * ((Nfft : ℤ) + (Ncp : ℤ))) * ((l : ℤ) - (i : ℤ)) =
            (m - (Ncp : ℤ)) * ((l : ℤ) - (i : ℤ)) - ((l : ℤ) - (i : ℤ)) * (Nfft : ℤ) := by ring
        rw [harg, fourierExp_sub_mul_nfft hN]
      rw [hper]; ring
    · have h_rhs : iciWeight Ncp Nfft l i m = 0 := iciWeight_of_add_nfft_lt l i hm2
      have h_lhs : iciWeight Ncp Nfft l i (m + (-1 : ℤ) * ((Nfft : ℤ) + (Ncp : ℤ))) = 0 :=
        iciWeight_of_nonneg_le_ncp hl hi hli (by omega) (by omega)
      rw [h_lhs, h_rhs, neg_zero]

/-- Cross-subcarrier consecutive-block ISI weight identity (Section IV.C, Eq. 48, line 490):
for $l, i < N_{\mathrm{fft}}$ with $l \ne i$ and $-N_{\mathrm{fft}} \le m \le 0$,
$$a_{1,l,i}[m] = -e^{-j 2\pi l N_{\mathrm{cp}} / N_{\mathrm{fft}}} \tilde{c}_{l,i}[m].$$ -/
theorem isiWeight_one_eq_neg_iciWeight {Ncp Nfft l i : ℕ} (hl : l < Nfft) (hi : i < Nfft)
    (hli : l ≠ i) {m : ℤ} (h₁ : -(Nfft : ℤ) ≤ m) (h₂ : m ≤ 0) :
    isiWeight Ncp Nfft 1 l i m =
      -fourierExp Nfft (-((l : ℤ) * (Ncp : ℤ))) * iciWeight Ncp Nfft l i m := by
  have hN : 0 < Nfft := Nat.zero_lt_of_lt hl
  rw [isiWeight_eq_iciWeight]
  have hphase : -((1 : ℤ) * (l : ℤ) * (Ncp : ℤ)) = -((l : ℤ) * (Ncp : ℤ)) := by ring
  rw [hphase]
  suffices h_ici :
      iciWeight Ncp Nfft l i (m + (1 : ℤ) * ((Nfft : ℤ) + (Ncp : ℤ))) =
        -iciWeight Ncp Nfft l i m by
    rw [h_ici]; ring
  rw [iciWeight_of_ncp_le_add_nfft hl hi hli (by omega) (by omega),
    iciWeight_of_neg_nfft_le_nonpos hl hi hli h₁ h₂]
  have hper :
      fourierExp Nfft
          ((m + (1 : ℤ) * ((Nfft : ℤ) + (Ncp : ℤ)) - (Ncp : ℤ)) * ((l : ℤ) - (i : ℤ))) =
        fourierExp Nfft (m * ((l : ℤ) - (i : ℤ))) := by
    have harg : (m + (1 : ℤ) * ((Nfft : ℤ) + (Ncp : ℤ)) - (Ncp : ℤ)) * ((l : ℤ) - (i : ℤ)) =
        m * ((l : ℤ) - (i : ℤ)) + ((l : ℤ) - (i : ℤ)) * (Nfft : ℤ) := by ring
    rw [harg, fourierExp_add_mul_nfft hN]
  rw [hper]; ring

/-- For $m \le N_{\mathrm{cp}}$, the previous-block ISI weight $a_{-1,l,i}[m]$ vanishes for all
subcarriers $l, i$ (Section IV.C, Eqs. 49–50, first branch, lines 495, 501). -/
theorem isiWeight_neg_one_of_le_ncp {Ncp Nfft : ℕ} (l i : ℕ) {m : ℤ} (hm : m ≤ (Ncp : ℤ)) :
    isiWeight Ncp Nfft (-1) l i m = 0 := by
  rw [isiWeight_eq_iciWeight, iciWeight_of_le_neg_nfft l i (by omega), mul_zero]

/-- For $m \le N_{\mathrm{cp}}$ (in particular for $-N_{\mathrm{fft}} \le m \le 0$), the
same-subcarrier previous-block ISI weight $a_{-1,i,i}[m]$ vanishes (Section IV.C, Eq. 49, first
branch, line 495). -/
theorem isiWeight_neg_one_self_of_le_ncp {Ncp Nfft : ℕ} (i : ℕ) {m : ℤ} (hm : m ≤ (Ncp : ℤ)) :
    isiWeight Ncp Nfft (-1) i i m = 0 :=
  isiWeight_neg_one_of_le_ncp i i hm

/-- For $0 \le m$, the consecutive-block ISI weight $a_{1,l,i}[m]$ vanishes for all subcarriers
$l, i$ (Section IV.C, Eqs. 51–52, second branch, lines 508, 512). -/
theorem isiWeight_one_of_nonneg {Ncp Nfft : ℕ} (l i : ℕ) {m : ℤ} (hm : 0 ≤ m) :
    isiWeight Ncp Nfft 1 l i m = 0 := by
  rw [isiWeight_eq_iciWeight, iciWeight_of_add_nfft_le l i (by omega), mul_zero]

/-- For $0 \le m$, the same-subcarrier consecutive-block ISI weight $a_{1,i,i}[m]$ vanishes
(Section IV.C, Eq. 51, second branch, line 508). -/
theorem isiWeight_one_self_of_nonneg {Ncp Nfft : ℕ} (i : ℕ) {m : ℤ} (hm : 0 ≤ m) :
    isiWeight Ncp Nfft 1 i i m = 0 :=
  isiWeight_one_of_nonneg i i hm

/-- Two-branch piecewise formula for $a_{-1,i,i}[m]$ for $m \le N_{\mathrm{fft}}$
(in particular on $-N_{\mathrm{fft}} \le m \le N_{\mathrm{fft}}$, Section IV.C, Eq. 49,
lines 494–497):
$$a_{-1,i,i}[m] = \begin{cases}
0 & -N_{\mathrm{fft}} \le m \le 0, \\
e^{j 2\pi i N_{\mathrm{cp}} / N_{\mathrm{fft}}} (1 - c[m]) & 0 \le m \le N_{\mathrm{fft}}.
\end{cases}$$ -/
theorem isiWeight_neg_one_self_eq_ite {Ncp Nfft : ℕ} (hN : 0 < Nfft) (i : ℕ) {m : ℤ}
    (hm : m ≤ (Nfft : ℤ)) :
    isiWeight Ncp Nfft (-1) i i m =
      if m ≤ 0 then 0
      else fourierExp Nfft ((i : ℤ) * (Ncp : ℤ)) * (1 - (desiredWeight Ncp Nfft m : ℂ)) := by
  split_ifs with hle
  · exact isiWeight_neg_one_self_of_le_ncp i (by omega)
  · exact isiWeight_neg_one_self_eq_sub_desiredWeight hN i (by omega) (by omega)

/-- Two-branch piecewise formula for $a_{-1,l,i}[m]$ ($l \ne i$) for $m \le N_{\mathrm{fft}}$
(in particular on $-N_{\mathrm{fft}} \le m \le N_{\mathrm{fft}}$, Section IV.C, Eq. 50,
lines 500–503):
$$a_{-1,l,i}[m] = \begin{cases}
0 & -N_{\mathrm{fft}} \le m \le N_{\mathrm{cp}}, \\
-e^{j 2\pi l N_{\mathrm{cp}} / N_{\mathrm{fft}}} \tilde{c}_{l,i}[m] &
  N_{\mathrm{cp}} \le m \le N_{\mathrm{fft}}.
\end{cases}$$ -/
theorem isiWeight_neg_one_eq_ite {Ncp Nfft l i : ℕ} (hl : l < Nfft) (hi : i < Nfft)
    (hli : l ≠ i) {m : ℤ} (hm : m ≤ (Nfft : ℤ)) :
    isiWeight Ncp Nfft (-1) l i m =
      if m ≤ (Ncp : ℤ) then 0
      else -fourierExp Nfft ((l : ℤ) * (Ncp : ℤ)) * iciWeight Ncp Nfft l i m := by
  split_ifs with hle
  · exact isiWeight_neg_one_of_le_ncp l i hle
  · exact isiWeight_neg_one_eq_neg_iciWeight hl hi hli (by omega) (by omega)

/-- Two-branch piecewise formula for $a_{1,i,i}[m]$ for $-N_{\mathrm{fft}} \le m$
(in particular on $-N_{\mathrm{fft}} \le m \le N_{\mathrm{fft}}$, Section IV.C, Eq. 51,
lines 506–508):
$$a_{1,i,i}[m] = \begin{cases}
e^{-j 2\pi i N_{\mathrm{cp}} / N_{\mathrm{fft}}} (1 - c[m]) & -N_{\mathrm{fft}} \le m \le 0, \\
0 & 0 \le m \le N_{\mathrm{fft}}.
\end{cases}$$ -/
theorem isiWeight_one_self_eq_ite {Ncp Nfft : ℕ} (hN : 0 < Nfft) (i : ℕ) {m : ℤ}
    (hm : -(Nfft : ℤ) ≤ m) :
    isiWeight Ncp Nfft 1 i i m =
      if m ≤ 0 then
        fourierExp Nfft (-((i : ℤ) * (Ncp : ℤ))) * (1 - (desiredWeight Ncp Nfft m : ℂ))
      else 0 := by
  split_ifs with hle
  · exact isiWeight_one_self_eq_sub_desiredWeight hN i hm hle
  · exact isiWeight_one_self_of_nonneg i (by omega)

/-- Two-branch piecewise formula for $a_{1,l,i}[m]$ ($l \ne i$) for $-N_{\mathrm{fft}} \le m$
(in particular on $-N_{\mathrm{fft}} \le m \le N_{\mathrm{fft}}$, Section IV.C, Eq. 52,
lines 510–513):
$$a_{1,l,i}[m] = \begin{cases}
-e^{-j 2\pi l N_{\mathrm{cp}} / N_{\mathrm{fft}}} \tilde{c}_{l,i}[m] &
  -N_{\mathrm{fft}} \le m \le 0, \\
0 & 0 \le m \le N_{\mathrm{fft}}.
\end{cases}$$ -/
theorem isiWeight_one_eq_ite {Ncp Nfft l i : ℕ} (hl : l < Nfft) (hi : i < Nfft)
    (hli : l ≠ i) {m : ℤ} (hm : -(Nfft : ℤ) ≤ m) :
    isiWeight Ncp Nfft 1 l i m =
      if m ≤ 0 then
        -fourierExp Nfft (-((l : ℤ) * (Ncp : ℤ))) * iciWeight Ncp Nfft l i m
      else 0 := by
  split_ifs with hle
  · exact isiWeight_one_eq_neg_iciWeight hl hi hli hm hle
  · exact isiWeight_one_of_nonneg l i (by omega)

/-! ### 3. Section II.B & Abstract: Simplified ISI ($L_d, L_u \le N_{\mathrm{fft}} - 1$) -/

/-- The phase-stripped previous-block ISI channel coefficient $\tilde{\mathcal{H}}_{-1,l,i}$
defined in the Abstract (lines 116–118):
$$\tilde{\mathcal{H}}_{-1,i,i} = \sum_{m=N_{\mathrm{cp}}}^{L_u} (1 - c[m]) h[m]
e^{-j 2\pi i m / N_{\mathrm{fft}}}, \qquad
\tilde{\mathcal{H}}_{-1,l,i} = \sum_{m=N_{\mathrm{cp}}}^{L_u} \tilde{c}_{l,i}[m] h[m]
e^{-j 2\pi l m / N_{\mathrm{fft}}} \quad (l \ne i).$$ -/
noncomputable def prevIsiCoeff (Ncp Nfft Lu : ℕ) (h : ℤ → ℂ) (l i : ℕ) : ℂ :=
  if l = i then
    ∑ m ∈ Finset.Icc (Ncp : ℤ) (Lu : ℤ),
      (1 - (desiredWeight Ncp Nfft m : ℂ)) * h m * fourierExp Nfft (-((i : ℤ) * m))
  else
    ∑ m ∈ Finset.Icc (Ncp : ℤ) (Lu : ℤ),
      iciWeight Ncp Nfft l i m * h m * fourierExp Nfft (-((l : ℤ) * m))

/-- Definitional unfolding of `prevIsiCoeff`. -/
theorem prevIsiCoeff_def (Ncp Nfft Lu : ℕ) (h : ℤ → ℂ) (l i : ℕ) :
    prevIsiCoeff Ncp Nfft Lu h l i =
      if l = i then
        ∑ m ∈ Finset.Icc (Ncp : ℤ) (Lu : ℤ),
          (1 - (desiredWeight Ncp Nfft m : ℂ)) * h m * fourierExp Nfft (-((i : ℤ) * m))
      else
        ∑ m ∈ Finset.Icc (Ncp : ℤ) (Lu : ℤ),
          iciWeight Ncp Nfft l i m * h m * fourierExp Nfft (-((l : ℤ) * m)) := by rfl

@[simp]
theorem prevIsiCoeff_self (Ncp Nfft Lu : ℕ) (h : ℤ → ℂ) (i : ℕ) :
    prevIsiCoeff Ncp Nfft Lu h i i =
      ∑ m ∈ Finset.Icc (Ncp : ℤ) (Lu : ℤ),
        (1 - (desiredWeight Ncp Nfft m : ℂ)) * h m * fourierExp Nfft (-((i : ℤ) * m)) := by
  simp [prevIsiCoeff_def]

theorem prevIsiCoeff_of_ne (Ncp Nfft Lu : ℕ) (h : ℤ → ℂ) {l i : ℕ} (hli : l ≠ i) :
    prevIsiCoeff Ncp Nfft Lu h l i =
      ∑ m ∈ Finset.Icc (Ncp : ℤ) (Lu : ℤ),
        iciWeight Ncp Nfft l i m * h m * fourierExp Nfft (-((l : ℤ) * m)) := by
  simp [prevIsiCoeff_def, hli]

/-- The phase-stripped consecutive-block ISI channel coefficient $\tilde{\mathcal{H}}_{1,l,i}$
defined in the Abstract (lines 120–122):
$$\tilde{\mathcal{H}}_{1,i,i} = \sum_{m=-L_d}^0 (1 - c[m]) h[m]
e^{-j 2\pi i m / N_{\mathrm{fft}}}, \qquad
\tilde{\mathcal{H}}_{1,l,i} = \sum_{m=-L_d}^0 \tilde{c}_{l,i}[m] h[m]
e^{-j 2\pi l m / N_{\mathrm{fft}}} \quad (l \ne i).$$ -/
noncomputable def nextIsiCoeff (Ncp Nfft Ld : ℕ) (h : ℤ → ℂ) (l i : ℕ) : ℂ :=
  if l = i then
    ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (0 : ℤ),
      (1 - (desiredWeight Ncp Nfft m : ℂ)) * h m * fourierExp Nfft (-((i : ℤ) * m))
  else
    ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (0 : ℤ),
      iciWeight Ncp Nfft l i m * h m * fourierExp Nfft (-((l : ℤ) * m))

/-- Definitional unfolding of `nextIsiCoeff`. -/
theorem nextIsiCoeff_def (Ncp Nfft Ld : ℕ) (h : ℤ → ℂ) (l i : ℕ) :
    nextIsiCoeff Ncp Nfft Ld h l i =
      if l = i then
        ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (0 : ℤ),
          (1 - (desiredWeight Ncp Nfft m : ℂ)) * h m * fourierExp Nfft (-((i : ℤ) * m))
      else
        ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (0 : ℤ),
          iciWeight Ncp Nfft l i m * h m * fourierExp Nfft (-((l : ℤ) * m)) := by rfl

@[simp]
theorem nextIsiCoeff_self (Ncp Nfft Ld : ℕ) (h : ℤ → ℂ) (i : ℕ) :
    nextIsiCoeff Ncp Nfft Ld h i i =
      ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (0 : ℤ),
        (1 - (desiredWeight Ncp Nfft m : ℂ)) * h m * fourierExp Nfft (-((i : ℤ) * m)) := by
  simp [nextIsiCoeff_def]

theorem nextIsiCoeff_of_ne (Ncp Nfft Ld : ℕ) (h : ℤ → ℂ) {l i : ℕ} (hli : l ≠ i) :
    nextIsiCoeff Ncp Nfft Ld h l i =
      ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (0 : ℤ),
        iciWeight Ncp Nfft l i m * h m * fourierExp Nfft (-((l : ℤ) * m)) := by
  simp [nextIsiCoeff_def, hli]

/-- Reduction of the tap-index domain of $\mathcal{H}_{-1,l,i}$ from $[-L_d, L_u]$ to
$[N_{\mathrm{cp}}, L_u]$, since $a_{-1,l,i}[m] = 0$ for all $m \le N_{\mathrm{cp}}$. -/
theorem channelCoeff_neg_one_eq_sum_Icc_ncp (Ncp Nfft Ld Lu : ℕ) (h : ℤ → ℂ) (l i : ℕ) :
    channelCoeff Ncp Nfft Ld Lu h (-1) l i =
      ∑ m ∈ Finset.Icc (Ncp : ℤ) (Lu : ℤ),
        isiWeight Ncp Nfft (-1) l i m * h m * fourierExp Nfft (-((l : ℤ) * m)) := by
  rw [channelCoeff_eq_sum_isiWeight]
  symm
  refine Finset.sum_subset (fun m hm ↦ ?_) (fun m hm hnot ↦ ?_)
  · rw [Finset.mem_Icc] at hm ⊢; omega
  · rw [Finset.mem_Icc] at hm hnot
    rw [isiWeight_neg_one_of_le_ncp l i (by omega), zero_mul, zero_mul]

/-- Reduction of the tap-index domain of $\mathcal{H}_{1,l,i}$ from $[-L_d, L_u]$ to
$[-L_d, 0]$, since $a_{1,l,i}[m] = 0$ for all $0 \le m$. -/
theorem channelCoeff_one_eq_sum_Icc_nonpos (Ncp Nfft Ld Lu : ℕ) (h : ℤ → ℂ) (l i : ℕ) :
    channelCoeff Ncp Nfft Ld Lu h 1 l i =
      ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (0 : ℤ),
        isiWeight Ncp Nfft 1 l i m * h m * fourierExp Nfft (-((l : ℤ) * m)) := by
  rw [channelCoeff_eq_sum_isiWeight]
  symm
  refine Finset.sum_subset (fun m hm ↦ ?_) (fun m hm hnot ↦ ?_)
  · rw [Finset.mem_Icc] at hm ⊢; omega
  · rw [Finset.mem_Icc] at hm hnot
    rw [isiWeight_one_of_nonneg l i (by omega), zero_mul, zero_mul]

/-- Simplified same-subcarrier previous-block ISI coefficient $\mathcal{H}_{-1,i,i}$ for
$0 < N_{\mathrm{fft}}$ and $L_u \le N_{\mathrm{fft}} - 1$ (Section II.B, Eq. 14, first branch,
line 298):
$$\mathcal{H}_{-1,i,i} = e^{j 2\pi i N_{\mathrm{cp}} / N_{\mathrm{fft}}}
\sum_{m=N_{\mathrm{cp}}}^{L_u} h[m] e^{-j 2\pi i m / N_{\mathrm{fft}}} (1 - c[m]).$$ -/
theorem channelCoeff_neg_one_self_eq {Ncp Nfft Ld Lu : ℕ} (hN : 0 < Nfft) (hLu : Lu ≤ Nfft - 1)
    (h : ℤ → ℂ) (i : ℕ) :
    channelCoeff Ncp Nfft Ld Lu h (-1) i i =
      fourierExp Nfft ((i : ℤ) * (Ncp : ℤ)) *
        ∑ m ∈ Finset.Icc (Ncp : ℤ) (Lu : ℤ),
          h m * fourierExp Nfft (-((i : ℤ) * m)) * (1 - (desiredWeight Ncp Nfft m : ℂ)) := by
  rw [channelCoeff_neg_one_eq_sum_Icc_ncp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [isiWeight_neg_one_self_eq_sub_desiredWeight hN i (by omega) (by omega)]
  ring

/-- For $0 < N_{\mathrm{fft}}$ and $L_u \le N_{\mathrm{fft}} - 1$,
$\mathcal{H}_{-1,i,i} = e^{j 2\pi i N_{\mathrm{cp}} / N_{\mathrm{fft}}}
\tilde{\mathcal{H}}_{-1,i,i}$. -/
theorem channelCoeff_neg_one_self_eq_prevIsiCoeff {Ncp Nfft Ld Lu : ℕ} (hN : 0 < Nfft)
    (hLu : Lu ≤ Nfft - 1) (h : ℤ → ℂ) (i : ℕ) :
    channelCoeff Ncp Nfft Ld Lu h (-1) i i =
      fourierExp Nfft ((i : ℤ) * (Ncp : ℤ)) * prevIsiCoeff Ncp Nfft Lu h i i := by
  rw [channelCoeff_neg_one_self_eq hN hLu, prevIsiCoeff_self]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- Simplified cross-subcarrier previous-block ISI coefficient $\mathcal{H}_{-1,l,i}$ ($l \ne i$)
for $l, i < N_{\mathrm{fft}}$ and $L_u \le N_{\mathrm{fft}} - 1$ (Section II.B, Eq. 14, second
branch, line 299):
$$\mathcal{H}_{-1,l,i} = -e^{j 2\pi l N_{\mathrm{cp}} / N_{\mathrm{fft}}}
\sum_{m=N_{\mathrm{cp}}}^{L_u} h[m] e^{-j 2\pi l m / N_{\mathrm{fft}}} \tilde{c}_{l,i}[m].$$ -/
theorem channelCoeff_neg_one_ne_eq {Ncp Nfft Ld Lu l i : ℕ} (hl : l < Nfft) (hi : i < Nfft)
    (hli : l ≠ i) (hLu : Lu ≤ Nfft - 1) (h : ℤ → ℂ) :
    channelCoeff Ncp Nfft Ld Lu h (-1) l i =
      -fourierExp Nfft ((l : ℤ) * (Ncp : ℤ)) *
        ∑ m ∈ Finset.Icc (Ncp : ℤ) (Lu : ℤ),
          h m * fourierExp Nfft (-((l : ℤ) * m)) * iciWeight Ncp Nfft l i m := by
  rw [channelCoeff_neg_one_eq_sum_Icc_ncp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [isiWeight_neg_one_eq_neg_iciWeight hl hi hli (by omega) (by omega)]
  ring

/-- For $l, i < N_{\mathrm{fft}}$ with $l \ne i$ and $L_u \le N_{\mathrm{fft}} - 1$,
$\mathcal{H}_{-1,l,i} = -e^{j 2\pi l N_{\mathrm{cp}} / N_{\mathrm{fft}}}
\tilde{\mathcal{H}}_{-1,l,i}$. -/
theorem channelCoeff_neg_one_ne_eq_prevIsiCoeff {Ncp Nfft Ld Lu l i : ℕ} (hl : l < Nfft)
    (hi : i < Nfft) (hli : l ≠ i) (hLu : Lu ≤ Nfft - 1) (h : ℤ → ℂ) :
    channelCoeff Ncp Nfft Ld Lu h (-1) l i =
      -fourierExp Nfft ((l : ℤ) * (Ncp : ℤ)) * prevIsiCoeff Ncp Nfft Lu h l i := by
  rw [channelCoeff_neg_one_ne_eq hl hi hli hLu, prevIsiCoeff_of_ne Ncp Nfft Lu h hli]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- Two-case simplified representation of the previous-block ISI channel coefficient
$\mathcal{H}_{-1,l,i}$ for $l, i < N_{\mathrm{fft}}$ and $L_u \le N_{\mathrm{fft}} - 1$
(Section II.B, Eq. 14, lines 295–300):
$$\mathcal{H}_{-1,l,i} = e^{j 2\pi l N_{\mathrm{cp}} / N_{\mathrm{fft}}} \times \begin{cases}
\sum_{m=N_{\mathrm{cp}}}^{L_u} h[m] e^{-j 2\pi i m / N_{\mathrm{fft}}} (1 - c[m]) & l = i, \\
-\sum_{m=N_{\mathrm{cp}}}^{L_u} h[m] e^{-j 2\pi l m / N_{\mathrm{fft}}} \tilde{c}_{l,i}[m] &
  l \ne i.
\end{cases}$$ -/
theorem channelCoeff_neg_one_eq_ite {Ncp Nfft Ld Lu l i : ℕ} (hl : l < Nfft) (hi : i < Nfft)
    (hLu : Lu ≤ Nfft - 1) (h : ℤ → ℂ) :
    channelCoeff Ncp Nfft Ld Lu h (-1) l i =
      fourierExp Nfft ((l : ℤ) * (Ncp : ℤ)) *
        if l = i then
          ∑ m ∈ Finset.Icc (Ncp : ℤ) (Lu : ℤ),
            h m * fourierExp Nfft (-((i : ℤ) * m)) * (1 - (desiredWeight Ncp Nfft m : ℂ))
        else
          -∑ m ∈ Finset.Icc (Ncp : ℤ) (Lu : ℤ),
            h m * fourierExp Nfft (-((l : ℤ) * m)) * iciWeight Ncp Nfft l i m := by
  split_ifs with hli
  · subst hli
    exact channelCoeff_neg_one_self_eq (Nat.zero_lt_of_lt hl) hLu h l
  · rw [channelCoeff_neg_one_ne_eq hl hi hli hLu]
    ring

/-- The magnitude of $\mathcal{H}_{-1,l,i}$ equals the magnitude of the phase-stripped coefficient
$\tilde{\mathcal{H}}_{-1,l,i}$ (`prevIsiCoeff`) whenever $l, i < N_{\mathrm{fft}}$ and
$L_u \le N_{\mathrm{fft}} - 1$. -/
theorem norm_channelCoeff_neg_one_eq {Ncp Nfft Ld Lu l i : ℕ} (hl : l < Nfft) (hi : i < Nfft)
    (hLu : Lu ≤ Nfft - 1) (h : ℤ → ℂ) :
    ‖channelCoeff Ncp Nfft Ld Lu h (-1) l i‖ = ‖prevIsiCoeff Ncp Nfft Lu h l i‖ := by
  by_cases hli : l = i
  · subst hli
    rw [channelCoeff_neg_one_self_eq_prevIsiCoeff (Nat.zero_lt_of_lt hl) hLu, norm_mul,
      norm_fourierExp, one_mul]
  · rw [channelCoeff_neg_one_ne_eq_prevIsiCoeff hl hi hli hLu, norm_mul, norm_neg,
      norm_fourierExp, one_mul]

/-- Simplified same-subcarrier consecutive-block ISI coefficient $\mathcal{H}_{1,i,i}$ for
$0 < N_{\mathrm{fft}}$ and $L_d \le N_{\mathrm{fft}} - 1$ (Section II.B, repaired Eq. 15, first
branch, line 307):
$$\mathcal{H}_{1,i,i} = e^{-j 2\pi i N_{\mathrm{cp}} / N_{\mathrm{fft}}}
\sum_{m=-L_d}^0 h[m] e^{-j 2\pi i m / N_{\mathrm{fft}}} (1 - c[m]).$$ -/
theorem channelCoeff_one_self_eq {Ncp Nfft Ld Lu : ℕ} (hN : 0 < Nfft) (hLd : Ld ≤ Nfft - 1)
    (h : ℤ → ℂ) (i : ℕ) :
    channelCoeff Ncp Nfft Ld Lu h 1 i i =
      fourierExp Nfft (-((i : ℤ) * (Ncp : ℤ))) *
        ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (0 : ℤ),
          h m * fourierExp Nfft (-((i : ℤ) * m)) * (1 - (desiredWeight Ncp Nfft m : ℂ)) := by
  rw [channelCoeff_one_eq_sum_Icc_nonpos, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [isiWeight_one_self_eq_sub_desiredWeight hN i (by omega) hm.2]
  ring

/-- For $0 < N_{\mathrm{fft}}$ and $L_d \le N_{\mathrm{fft}} - 1$,
$\mathcal{H}_{1,i,i} = e^{-j 2\pi i N_{\mathrm{cp}} / N_{\mathrm{fft}}}
\tilde{\mathcal{H}}_{1,i,i}$. -/
theorem channelCoeff_one_self_eq_nextIsiCoeff {Ncp Nfft Ld Lu : ℕ} (hN : 0 < Nfft)
    (hLd : Ld ≤ Nfft - 1) (h : ℤ → ℂ) (i : ℕ) :
    channelCoeff Ncp Nfft Ld Lu h 1 i i =
      fourierExp Nfft (-((i : ℤ) * (Ncp : ℤ))) * nextIsiCoeff Ncp Nfft Ld h i i := by
  rw [channelCoeff_one_self_eq hN hLd, nextIsiCoeff_self]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- Simplified cross-subcarrier consecutive-block ISI coefficient $\mathcal{H}_{1,l,i}$ ($l \ne i$)
for $l, i < N_{\mathrm{fft}}$ and $L_d \le N_{\mathrm{fft}} - 1$ (Section II.B, repaired Eq. 15,
second branch, line 308):
$$\mathcal{H}_{1,l,i} = -e^{-j 2\pi l N_{\mathrm{cp}} / N_{\mathrm{fft}}}
\sum_{m=-L_d}^0 h[m] e^{-j 2\pi l m / N_{\mathrm{fft}}} \tilde{c}_{l,i}[m].$$ -/
theorem channelCoeff_one_ne_eq {Ncp Nfft Ld Lu l i : ℕ} (hl : l < Nfft) (hi : i < Nfft)
    (hli : l ≠ i) (hLd : Ld ≤ Nfft - 1) (h : ℤ → ℂ) :
    channelCoeff Ncp Nfft Ld Lu h 1 l i =
      -fourierExp Nfft (-((l : ℤ) * (Ncp : ℤ))) *
        ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (0 : ℤ),
          h m * fourierExp Nfft (-((l : ℤ) * m)) * iciWeight Ncp Nfft l i m := by
  rw [channelCoeff_one_eq_sum_Icc_nonpos, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [isiWeight_one_eq_neg_iciWeight hl hi hli (by omega) hm.2]
  ring

/-- For $l, i < N_{\mathrm{fft}}$ with $l \ne i$ and $L_d \le N_{\mathrm{fft}} - 1$,
$\mathcal{H}_{1,l,i} = -e^{-j 2\pi l N_{\mathrm{cp}} / N_{\mathrm{fft}}}
\tilde{\mathcal{H}}_{1,l,i}$. -/
theorem channelCoeff_one_ne_eq_nextIsiCoeff {Ncp Nfft Ld Lu l i : ℕ} (hl : l < Nfft)
    (hi : i < Nfft) (hli : l ≠ i) (hLd : Ld ≤ Nfft - 1) (h : ℤ → ℂ) :
    channelCoeff Ncp Nfft Ld Lu h 1 l i =
      -fourierExp Nfft (-((l : ℤ) * (Ncp : ℤ))) * nextIsiCoeff Ncp Nfft Ld h l i := by
  rw [channelCoeff_one_ne_eq hl hi hli hLd, nextIsiCoeff_of_ne Ncp Nfft Ld h hli]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- Two-case simplified representation of the consecutive-block ISI channel coefficient
$\mathcal{H}_{1,l,i}$ for $l, i < N_{\mathrm{fft}}$ and $L_d \le N_{\mathrm{fft}} - 1$
(Section II.B, repaired Eq. 15, lines 304–310):
$$\mathcal{H}_{1,l,i} = e^{-j 2\pi l N_{\mathrm{cp}} / N_{\mathrm{fft}}} \times \begin{cases}
\sum_{m=-L_d}^0 h[m] e^{-j 2\pi i m / N_{\mathrm{fft}}} (1 - c[m]) & l = i, \\
-\sum_{m=-L_d}^0 h[m] e^{-j 2\pi l m / N_{\mathrm{fft}}} \tilde{c}_{l,i}[m] & l \ne i.
\end{cases}$$ -/
theorem channelCoeff_one_eq_ite {Ncp Nfft Ld Lu l i : ℕ} (hl : l < Nfft) (hi : i < Nfft)
    (hLd : Ld ≤ Nfft - 1) (h : ℤ → ℂ) :
    channelCoeff Ncp Nfft Ld Lu h 1 l i =
      fourierExp Nfft (-((l : ℤ) * (Ncp : ℤ))) *
        if l = i then
          ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (0 : ℤ),
            h m * fourierExp Nfft (-((i : ℤ) * m)) * (1 - (desiredWeight Ncp Nfft m : ℂ))
        else
          -∑ m ∈ Finset.Icc (-(Ld : ℤ)) (0 : ℤ),
            h m * fourierExp Nfft (-((l : ℤ) * m)) * iciWeight Ncp Nfft l i m := by
  split_ifs with hli
  · subst hli
    exact channelCoeff_one_self_eq (Nat.zero_lt_of_lt hl) hLd h l
  · rw [channelCoeff_one_ne_eq hl hi hli hLd]
    ring

/-- The magnitude of $\mathcal{H}_{1,l,i}$ equals the magnitude of the phase-stripped coefficient
$\tilde{\mathcal{H}}_{1,l,i}$ (`nextIsiCoeff`) whenever $l, i < N_{\mathrm{fft}}$ and
$L_d \le N_{\mathrm{fft}} - 1$. -/
theorem norm_channelCoeff_one_eq {Ncp Nfft Ld Lu l i : ℕ} (hl : l < Nfft) (hi : i < Nfft)
    (hLd : Ld ≤ Nfft - 1) (h : ℤ → ℂ) :
    ‖channelCoeff Ncp Nfft Ld Lu h 1 l i‖ = ‖nextIsiCoeff Ncp Nfft Ld h l i‖ := by
  by_cases hli : l = i
  · subst hli
    rw [channelCoeff_one_self_eq_nextIsiCoeff (Nat.zero_lt_of_lt hl) hLd, norm_mul,
      norm_fourierExp, one_mul]
  · rw [channelCoeff_one_ne_eq_nextIsiCoeff hl hi hli hLd, norm_mul, norm_neg,
      norm_fourierExp, one_mul]

/-- Counterexample demonstrating the sign typo in the phase prefactor of Eq. (15) (line 305):
on a 4-subcarrier OFDM system with $N_{\mathrm{fft}} = 4$, $N_{\mathrm{cp}} = 1$,
$L_d = L_u = 1 \le N_{\mathrm{fft}} - 1$, and subcarrier $l = i = 1$, there exists a channel
impulse response $h : \mathbb{Z} \to \mathbb{C}$ for which $\mathcal{H}_{1,1,1}$ differs from
the expression with literal positive phase exponent
$e^{+j 2\pi l N_{\mathrm{cp}} / N_{\mathrm{fft}}}$. -/
theorem exists_channelCoeff_one_ne_literal_pos_phase :
    ∃ h : ℤ → ℂ,
      channelCoeff 1 4 1 1 h 1 1 1 ≠
        fourierExp 4 ((1 : ℤ) * (1 : ℤ)) *
          ∑ m ∈ Finset.Icc (-(1 : ℤ)) (0 : ℤ),
            h m * fourierExp 4 (-((1 : ℤ) * m)) * (1 - (desiredWeight 1 4 m : ℂ)) := by
  refine ⟨fun m ↦ if m = -1 then fourierExp 4 (-1) else 0, ?_⟩
  rw [channelCoeff_one_self_eq (by decide) (by decide)]
  intro h_eq
  have hsum_eq :
      (∑ m ∈ Finset.Icc (-(1 : ℤ)) (0 : ℤ),
        (if m = -1 then fourierExp 4 (-1) else 0) * fourierExp 4 (-((1 : ℤ) * m)) *
          (1 - (desiredWeight 1 4 m : ℂ))) =
        1 - (desiredWeight 1 4 (-1) : ℂ) := by
    have hIcc : Finset.Icc (-(1 : ℤ)) (0 : ℤ) = {-1, 0} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    simp [fourierExp_neg_mul]
  have hsum_ne :
      (∑ m ∈ Finset.Icc (-(1 : ℤ)) (0 : ℤ),
        (if m = -1 then fourierExp 4 (-1) else 0) * fourierExp 4 (-((1 : ℤ) * m)) *
          (1 - (desiredWeight 1 4 m : ℂ))) ≠ 0 := by
    rw [hsum_eq, desiredWeight_of_neg_nfft_le_nonpos (by omega) (by omega)]
    norm_num
  have hfe := mul_right_cancel₀ hsum_ne h_eq
  have hdiv : fourierExp 4 ((1 : ℤ) - (-1 : ℤ)) = 1 := by
    rw [fourierExp_sub, div_eq_one_iff_eq (fourierExp_ne_zero 4 (-1))]
    exact hfe.symm
  rw [fourierExp_eq_one_iff_dvd (by decide)] at hdiv
  omega

/-- For $L_d, L_u \le N_{\mathrm{fft}} - 1$ and $b < -1 \vee 1 < b$, the composite channel
coefficient $\mathcal{H}_{b,l,i}$ vanishes identically (Section II.B, Eq. 16, line 312). -/
theorem channelCoeff_eq_zero_of_lt_neg_one_or_one_lt {Ncp Nfft Ld Lu : ℕ}
    (hLd : Ld ≤ Nfft - 1) (hLu : Lu ≤ Nfft - 1) (h : ℤ → ℂ) {b : ℤ} (l i : ℕ)
    (hb : b < -1 ∨ 1 < b) :
    channelCoeff Ncp Nfft Ld Lu h b l i = 0 := by
  rcases Nat.eq_zero_or_pos Nfft with rfl | hN
  · rw [channelCoeff_eq_sum_Icc]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    simp
  · rw [channelCoeff_eq_sum_isiWeight]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [isiWeight_eq_iciWeight]
    rcases hb with hlt | hgt
    · have hle : b ≤ -2 := by omega
      have harg : m + b * ((Nfft : ℤ) + (Ncp : ℤ)) < -(Nfft : ℤ) := by
        have h1 : b * ((Nfft : ℤ) + (Ncp : ℤ)) ≤ (-2 : ℤ) * ((Nfft : ℤ) + (Ncp : ℤ)) :=
          mul_le_mul_of_nonneg_right hle (by omega)
        omega
      rw [iciWeight_of_lt_neg_nfft l i harg, mul_zero, zero_mul, zero_mul]
    · have hge : 2 ≤ b := by omega
      have harg : (Nfft : ℤ) + (Ncp : ℤ) < m + b * ((Nfft : ℤ) + (Ncp : ℤ)) := by
        have h1 : (2 : ℤ) * ((Nfft : ℤ) + (Ncp : ℤ)) ≤ b * ((Nfft : ℤ) + (Ncp : ℤ)) :=
          mul_le_mul_of_nonneg_right hge (by omega)
        omega
      rw [iciWeight_of_add_nfft_lt l i harg, mul_zero, zero_mul, zero_mul]

/-- For $L_d, L_u \le N_{\mathrm{fft}} - 1$ and $|b| > 1$, the composite channel coefficient
$\mathcal{H}_{b,l,i}$ vanishes identically (Section II.B, Eq. 16, line 312). -/
theorem channelCoeff_eq_zero_of_one_lt_abs {Ncp Nfft Ld Lu : ℕ}
    (hLd : Ld ≤ Nfft - 1) (hLu : Lu ≤ Nfft - 1) (h : ℤ → ℂ) {b : ℤ} (l i : ℕ)
    (hb : (1 : ℤ) < |b|) :
    channelCoeff Ncp Nfft Ld Lu h b l i = 0 := by
  rw [lt_abs] at hb
  exact channelCoeff_eq_zero_of_lt_neg_one_or_one_lt hLd hLu h l i (by omega)

/-- Simplified SINR expression when $L_d, L_u \le N_{\mathrm{fft}} - 1$ (Abstract, lines 108–110):
for $N_{\mathrm{sc}} \le N_{\mathrm{fft}}$ and $i < N_{\mathrm{sc}}$,
$$\mathrm{SINR}_i = \frac{|\mathcal{H}_{0,i,i}|^2}
{\sum_{\substack{l=0 \\ l \ne i}}^{N_{\mathrm{sc}}-1} |\mathcal{H}_{0,l,i}|^2
+ \sum_{l=0}^{N_{\mathrm{sc}}-1}
  \left(|\tilde{\mathcal{H}}_{-1,l,i}|^2 + |\tilde{\mathcal{H}}_{1,l,i}|^2\right)
+ 1 / \mathrm{SNR}}.$$ -/
theorem sinr_eq_simplified {Ncp Nfft Nsc Ld Lu i : ℕ} (hNsc : Nsc ≤ Nfft) (hi : i < Nsc)
    (hLd : Ld ≤ Nfft - 1) (hLu : Lu ≤ Nfft - 1) (h : ℤ → ℂ) (snrVal : ℝ) :
    sinr Ncp Nfft Nsc Ld Lu h snrVal i =
      ‖channelCoeff Ncp Nfft Ld Lu h 0 i i‖ ^ 2 /
        ((∑ l ∈ (Finset.range Nsc).erase i, ‖channelCoeff Ncp Nfft Ld Lu h 0 l i‖ ^ 2) +
          (∑ l ∈ Finset.range Nsc,
            (‖prevIsiCoeff Ncp Nfft Lu h l i‖ ^ 2 + ‖nextIsiCoeff Ncp Nfft Ld h l i‖ ^ 2)) +
          1 / snrVal) := by
  have hi_fft : i < Nfft := lt_of_lt_of_le hi hNsc
  rw [sinr_def]
  congr 3
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl_fft : l < Nfft := lt_of_lt_of_le (Finset.mem_range.mp hl) hNsc
  rw [tsum_eq_sum (s := ({-1, 1} : Finset ℤ))]
  · rw [Finset.sum_pair (by decide)]
    simp only [ (by decide : (-1 : ℤ) ≠ 0), (by decide : (1 : ℤ) ≠ 0), ↓reduceIte,
      norm_channelCoeff_neg_one_eq hl_fft hi_fft hLu,
      norm_channelCoeff_one_eq hl_fft hi_fft hLd]
  · intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    by_cases hb0 : b = 0
    · simp [hb0]
    · have hcoeff : channelCoeff Ncp Nfft Ld Lu h b l i = 0 :=
        channelCoeff_eq_zero_of_lt_neg_one_or_one_lt hLd hLu h l i (by omega)
      simp [hb0, hcoeff]

/-! ### 4. Section II.C & Abstract: Causal channel ($L_d = 0, L_u \le N_{\mathrm{fft}} - 1$) -/

/-- The discrete Fourier transform of a causal channel impulse response at the $i$-th subcarrier
(Abstract line 143 and Section II.C, Eq. 19, line 331):
$$\mathcal{H}_i = \sum_{m=0}^{L_u} h[m] e^{-j 2\pi i m / N_{\mathrm{fft}}}.$$ -/
noncomputable def channelFourierTransform (Nfft Lu : ℕ) (h : ℤ → ℂ) (i : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc (0 : ℤ) (Lu : ℤ), h m * fourierExp Nfft (-((i : ℤ) * m))

/-- Definitional unfolding of `channelFourierTransform`. -/
theorem channelFourierTransform_def (Nfft Lu : ℕ) (h : ℤ → ℂ) (i : ℕ) :
    channelFourierTransform Nfft Lu h i =
      ∑ m ∈ Finset.Icc (0 : ℤ) (Lu : ℤ), h m * fourierExp Nfft (-((i : ℤ) * m)) := by rfl

/-- For a causal channel ($L_d = 0$), the consecutive-block ISI coefficient $\mathcal{H}_{1,l,i}$
vanishes identically. -/
theorem channelCoeff_causal_one_eq_zero (Ncp Nfft Lu : ℕ) (h : ℤ → ℂ) (l i : ℕ) :
    channelCoeff Ncp Nfft 0 Lu h 1 l i = 0 := by
  rw [channelCoeff_eq_sum_isiWeight]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [isiWeight_one_of_nonneg l i (by omega), zero_mul, zero_mul]

/-- For a causal channel ($L_d = 0$) with $L_u \le N_{\mathrm{fft}} - 1$, all composite channel
coefficients $\mathcal{H}_{b,l,i}$ with $b \notin \{-1, 0\}$ vanish identically
(Section II.C, Eq. 17, line 318). -/
theorem channelCoeff_causal_eq_zero {Ncp Nfft Lu : ℕ} (hLu : Lu ≤ Nfft - 1) (h : ℤ → ℂ)
    {b : ℤ} (l i : ℕ) (hb : b ≠ -1 ∧ b ≠ 0) :
    channelCoeff Ncp Nfft 0 Lu h b l i = 0 := by
  by_cases hb1 : b = 1
  · subst hb1
    exact channelCoeff_causal_one_eq_zero Ncp Nfft Lu h l i
  · exact channelCoeff_eq_zero_of_lt_neg_one_or_one_lt (Nat.zero_le _) hLu h l i (by omega)

/-- For a causal channel ($L_d = 0$) with $0 < N_{\mathrm{fft}}$ and $L_u \le N_{\mathrm{fft}} - 1$,
the same-subcarrier previous-block ISI coefficient satisfies
$$\mathcal{H}_{-1,i,i} = e^{j 2\pi i N_{\mathrm{cp}} / N_{\mathrm{fft}}}
(\mathcal{H}_i - \mathcal{H}_{0,i,i})$$
(Section II.C, Eq. 18, first branch, line 325). -/
theorem channelCoeff_causal_neg_one_self_eq {Ncp Nfft Lu : ℕ} (hN : 0 < Nfft)
    (hLu : Lu ≤ Nfft - 1) (h : ℤ → ℂ) (i : ℕ) :
    channelCoeff Ncp Nfft 0 Lu h (-1) i i =
      fourierExp Nfft ((i : ℤ) * (Ncp : ℤ)) *
        (channelFourierTransform Nfft Lu h i - channelCoeff Ncp Nfft 0 Lu h 0 i i) := by
  rw [channelCoeff_eq_sum_isiWeight, channelFourierTransform_def,
    channelCoeff_zero_self_eq_sum_desiredWeight]
  simp only [Nat.cast_zero, neg_zero]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [isiWeight_neg_one_self_eq_sub_desiredWeight hN i hm.1 (by omega)]
  ring

/-- For a causal channel ($L_d = 0$) with $l, i < N_{\mathrm{fft}}$, $l \ne i$, and
$L_u \le N_{\mathrm{fft}} - 1$, the cross-subcarrier previous-block ISI coefficient satisfies
$$\mathcal{H}_{-1,l,i} = -e^{j 2\pi l N_{\mathrm{cp}} / N_{\mathrm{fft}}} \mathcal{H}_{0,l,i}$$
(Section II.C, Eq. 18, second branch, line 326). -/
theorem channelCoeff_causal_neg_one_ne_eq {Ncp Nfft Lu l i : ℕ} (hl : l < Nfft) (hi : i < Nfft)
    (hli : l ≠ i) (hLu : Lu ≤ Nfft - 1) (h : ℤ → ℂ) :
    channelCoeff Ncp Nfft 0 Lu h (-1) l i =
      -fourierExp Nfft ((l : ℤ) * (Ncp : ℤ)) * channelCoeff Ncp Nfft 0 Lu h 0 l i := by
  rw [channelCoeff_eq_sum_isiWeight, channelCoeff_zero_eq_sum_iciWeight]
  simp only [Nat.cast_zero, neg_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [isiWeight_neg_one_eq_neg_iciWeight hl hi hli hm.1 (by omega)]
  ring

/-- Two-case representation of the previous-block ISI coefficient $\mathcal{H}_{-1,l,i}$ for a
causal channel ($L_d = 0$) with $l, i < N_{\mathrm{fft}}$ and $L_u \le N_{\mathrm{fft}} - 1$
(Section II.C, Eq. 18, lines 322–327):
$$\mathcal{H}_{-1,l,i} = e^{j 2\pi l N_{\mathrm{cp}} / N_{\mathrm{fft}}} \times \begin{cases}
\mathcal{H}_i - \mathcal{H}_{0,i,i} & l = i, \\
-\mathcal{H}_{0,l,i} & l \ne i.
\end{cases}$$ -/
theorem channelCoeff_causal_neg_one_eq_ite {Ncp Nfft Lu l i : ℕ} (hl : l < Nfft) (hi : i < Nfft)
    (hLu : Lu ≤ Nfft - 1) (h : ℤ → ℂ) :
    channelCoeff Ncp Nfft 0 Lu h (-1) l i =
      fourierExp Nfft ((l : ℤ) * (Ncp : ℤ)) *
        if l = i then
          channelFourierTransform Nfft Lu h i - channelCoeff Ncp Nfft 0 Lu h 0 i i
        else
          -channelCoeff Ncp Nfft 0 Lu h 0 l i := by
  split_ifs with hli
  · subst hli
    exact channelCoeff_causal_neg_one_self_eq (Nat.zero_lt_of_lt hl) hLu h l
  · rw [channelCoeff_causal_neg_one_ne_eq hl hi hli hLu]
    ring

/-- Simplified SINR formula for a causal channel ($L_d = 0$) with $L_u \le N_{\mathrm{fft}} - 1$,
$N_{\mathrm{sc}} \le N_{\mathrm{fft}}$, and $i < N_{\mathrm{sc}}$ (Abstract lines 138–140 and
Section II.C, Eq. 20, lines 337–340):
$$\mathrm{SINR}_i = \frac{|\mathcal{H}_{0,i,i}|^2}
{|\mathcal{H}_i - \mathcal{H}_{0,i,i}|^2
+ \sum_{\substack{l=0 \\ l \ne i}}^{N_{\mathrm{sc}}-1} 2 |\mathcal{H}_{0,l,i}|^2
+ 1 / \mathrm{SNR}}.$$ -/
theorem sinr_causal_eq {Ncp Nfft Nsc Lu i : ℕ} (hNsc : Nsc ≤ Nfft) (hi : i < Nsc)
    (hLu : Lu ≤ Nfft - 1) (h : ℤ → ℂ) (snrVal : ℝ) :
    sinr Ncp Nfft Nsc 0 Lu h snrVal i =
      ‖channelCoeff Ncp Nfft 0 Lu h 0 i i‖ ^ 2 /
        (‖channelFourierTransform Nfft Lu h i - channelCoeff Ncp Nfft 0 Lu h 0 i i‖ ^ 2 +
          (∑ l ∈ (Finset.range Nsc).erase i, 2 * ‖channelCoeff Ncp Nfft 0 Lu h 0 l i‖ ^ 2) +
          1 / snrVal) := by
  have hi_fft : i < Nfft := lt_of_lt_of_le hi hNsc
  have hN : 0 < Nfft := Nat.zero_lt_of_lt hi_fft
  rw [sinr_def]
  congr 1
  congr 1
  have h_isi :
      (∑ l ∈ Finset.range Nsc,
        ∑' b : ℤ, if b = 0 then 0 else ‖channelCoeff Ncp Nfft 0 Lu h b l i‖ ^ 2) =
      ‖channelFourierTransform Nfft Lu h i - channelCoeff Ncp Nfft 0 Lu h 0 i i‖ ^ 2 +
        ∑ l ∈ (Finset.range Nsc).erase i, ‖channelCoeff Ncp Nfft 0 Lu h 0 l i‖ ^ 2 := by
    have htsum :
        (∑ l ∈ Finset.range Nsc,
          ∑' b : ℤ, if b = 0 then 0 else ‖channelCoeff Ncp Nfft 0 Lu h b l i‖ ^ 2) =
        ∑ l ∈ Finset.range Nsc, ‖channelCoeff Ncp Nfft 0 Lu h (-1) l i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [tsum_eq_single (-1)]
      · simp
      · intro b hb
        by_cases hb0 : b = 0
        · simp [hb0]
        · simp [hb0, channelCoeff_causal_eq_zero hLu h l i ⟨hb, hb0⟩]
    rw [htsum, ← Finset.add_sum_erase (Finset.range Nsc) _ (Finset.mem_range.mpr hi)]
    congr 1
    · rw [channelCoeff_causal_neg_one_self_eq hN hLu, norm_mul, norm_fourierExp, one_mul]
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hli : l ≠ i := (Finset.mem_erase.mp hl).1
      have hl_fft : l < Nfft := lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_erase.mp hl).2) hNsc
      rw [channelCoeff_causal_neg_one_ne_eq hl_fft hi_fft hli hLu, norm_mul, norm_neg,
        norm_fourierExp, one_mul]
  rw [h_isi, ← add_assoc, add_comm
    (∑ l ∈ (Finset.range Nsc).erase i, ‖channelCoeff Ncp Nfft 0 Lu h 0 l i‖ ^ 2)
    (‖channelFourierTransform Nfft Lu h i - channelCoeff Ncp Nfft 0 Lu h 0 i i‖ ^ 2),
    add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ by ring

end Papers.arxiv_2101_09601
end
