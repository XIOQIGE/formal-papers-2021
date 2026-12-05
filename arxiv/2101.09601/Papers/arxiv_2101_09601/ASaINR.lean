module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Renaud-Alexandre Pitaval, "A note on simplified SINR expressions for OFDM with insufficient CP",
arXiv:2101.09601 (v1), https://arxiv.org/abs/2101.09601. Original paper copyright (c) 2021
Renaud-Alexandre Pitaval, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2101_09601.Sinr
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Average-Signal to Average-Interference-Plus-Noise Ratio (aSaINR) for OFDM

This module formalizes Section III ("Average-signal to average-interference plus noise ratio
(aSaINR)", lines 347–367) and Section IV.D ("aSaINR derivations" and Lemma 1, lines 526–603) of
Renaud-Alexandre Pitaval, *A note on simplified SINR expressions for OFDM with insufficient CP*
(`arXiv:2101.09601v1`).

We formalize:
- The double-sum squared-magnitude expansion of the ICI weight function `iciWeight`
  ($|\tilde{c}_{l,i}[m]|^2$, Eqs. 62–64, lines 571–573), the root-of-unity sum identity Eq. (67)
  (line 587), the shifted subcarrier sum over $l \ne i$ (lines 578–582), and **Lemma 1**
  (lines 562–566, Eq. 61 and proof displays Eqs. 62–73):
  $$\sum_{\substack{l=0 \\ l \ne i}}^{N_{\mathrm{fft}}-1} |\tilde{c}_{l,i}[m]|^2 = c[m] - c[m]^2,
  \qquad
  \sum_{l=0}^{N_{\mathrm{fft}}-1} |\tilde{c}_{l,i}[m]|^2 = c[m].$$
- Combined adjacent-block ($b = -1$ and $b = 1$) squared-magnitude identities for `isiWeight`
  under $L_u, L_d \le N_{\mathrm{fft}} - 1$.
- The measure-theoretic uncorrelated channel tap condition `IsUncorrelatedChannelTaps` and the
  weighted second-moment identity `integral_norm_sum_mul_sq_eq`:
  $$\int_\Omega \left\|\sum_{m \in s} w_m h(\omega, m)\right\|^2 d\mu(\omega)
  = \sum_{m \in s} \|w_m\|^2 E_m.$$
- The six average channel power identities of Section IV.D (Eqs. 53–56, lines 528–546):
  `integral_norm_channelCoeff_zero_self_sq_eq`, `integral_norm_channelCoeff_zero_sq_eq`,
  `integral_norm_channelCoeff_neg_one_self_sq_eq`, `integral_norm_channelCoeff_neg_one_ne_sq_eq`,
  `integral_norm_channelCoeff_one_self_sq_eq`, and `integral_norm_channelCoeff_one_ne_sq_eq`.
- The total average interference power `avgInterferencePower` ($\mathrm{E}[I]$, Eq. 57, line 550),
  its equivalence with the phase-stripped ISI coefficients $\tilde{\mathcal{H}}_{\pm 1,l,i}$
  (`avgInterferencePower_eq_prevIsiCoeff_nextIsiCoeff`), and its simplified expressions for general
  $N_{\mathrm{sc}} \le N_{\mathrm{fft}}$ (Eq. 59, `avgInterferencePower_eq_sum`) and full
  subcarrier allocation $N_{\mathrm{sc}} = N_{\mathrm{fft}}$ (Eq. 60,
  `avgInterferencePower_full_subcarriers_eq`).
- The average-signal to average-interference-plus-noise ratio `asainr` ($\Gamma_i$, Eq. 21,
  line 353), its equivalence with $\tilde{\mathcal{H}}_{\pm 1,l,i}$
  (`asainr_eq_prevIsiCoeff_nextIsiCoeff`), and its simplified expressions for general
  $N_{\mathrm{sc}} \le N_{\mathrm{fft}}$ (Eq. 22, `asainr_eq_simplified`) and full subcarrier
  allocation $N_{\mathrm{sc}} = N_{\mathrm{fft}}$ (Eq. 23, `asainr_full_subcarriers_eq`).
- A concrete non-causal insufficient-CP 4-subcarrier OFDM channel witness
  ($N_{\mathrm{fft}} = 4, N_{\mathrm{cp}} = 1, N_{\mathrm{sc}} = 4, L_d = 1, L_u = 2$) satisfying
  all standing assumptions and demonstrating the source discrepancy in the lower summation limit
  $m = -L_d$ vs. $m = L_d$.

## Main declarations

- `Papers.arxiv_2101_09601.norm_iciWeight_sq_eq_double_sum`: double-sum expansion of
  $|\tilde{c}_{l,i}[m]|^2$ (Eqs. 62–64).
- `Papers.arxiv_2101_09601.sum_Icc_fourierExp_sub_eq`: root-of-unity sum identity Eq. (67).
- `Papers.arxiv_2101_09601.sum_erase_fourierExp_sub_eq`: shifted subcarrier Fourier sum over
  $l \in \{0, \dots, N_{\mathrm{fft}} - 1\} \setminus \{i\}$.
- `Papers.arxiv_2101_09601.sum_erase_norm_iciWeight_sq_eq`: Lemma 1 (Eq. 61),
  $\sum_{l \ne i} |\tilde{c}_{l,i}[m]|^2 = c[m] - c[m]^2$.
- `Papers.arxiv_2101_09601.sum_range_norm_iciWeight_sq_eq`: full-subcarrier Parseval sum,
  $\sum_{l=0}^{N_{\mathrm{fft}}-1} |\tilde{c}_{l,i}[m]|^2 = c[m]$.
- `Papers.arxiv_2101_09601.IsUncorrelatedChannelTaps`: pairwise uncorrelated integrable channel
  taps on a finite tap set $s$.
- `Papers.arxiv_2101_09601.integral_norm_sum_mul_sq_eq`: second moment of a weighted sum of
  uncorrelated channel taps.
- `Papers.arxiv_2101_09601.integral_norm_channelCoeff_zero_self_sq_eq`: average desired signal
  power $\mathrm{E}[|\mathcal{H}_{0,i,i}|^2]$ (Eq. 53).
- `Papers.arxiv_2101_09601.integral_norm_channelCoeff_zero_sq_eq`: average current-block ICI power
  $\mathrm{E}[|\mathcal{H}_{0,l,i}|^2]$ (Eq. 54).
- `Papers.arxiv_2101_09601.integral_norm_channelCoeff_neg_one_self_sq_eq`: average previous-block
  same-subcarrier ISI power $\mathrm{E}[|\mathcal{H}_{-1,i,i}|^2]$ (Eq. 55).
- `Papers.arxiv_2101_09601.integral_norm_channelCoeff_neg_one_ne_sq_eq`: average previous-block
  cross-subcarrier ISI power $\mathrm{E}[|\mathcal{H}_{-1,l,i}|^2]$ (Eq. 55).
- `Papers.arxiv_2101_09601.integral_norm_channelCoeff_one_self_sq_eq`: average next-block
  same-subcarrier ISI power $\mathrm{E}[|\mathcal{H}_{1,i,i}|^2]$ (Eq. 56).
- `Papers.arxiv_2101_09601.integral_norm_channelCoeff_one_ne_sq_eq`: average next-block
  cross-subcarrier ISI power $\mathrm{E}[|\mathcal{H}_{1,l,i}|^2]$ (Eq. 56).
- `Papers.arxiv_2101_09601.avgInterferencePower`: total average interference power $\mathrm{E}[I]$.
- `Papers.arxiv_2101_09601.avgInterferencePower_eq_prevIsiCoeff_nextIsiCoeff`: representation of
  $\mathrm{E}[I]$ using $\tilde{\mathcal{H}}_{-1,l,i}$ and $\tilde{\mathcal{H}}_{1,l,i}$ (Eq. 57).
- `Papers.arxiv_2101_09601.avgInterferencePower_eq_sum`: simplified formula for $\mathrm{E}[I]$
  (Eq. 59).
- `Papers.arxiv_2101_09601.avgInterferencePower_full_subcarriers_eq`: simplified formula for
  $\mathrm{E}[I]$ when $N_{\mathrm{sc}} = N_{\mathrm{fft}}$ (Eq. 60).
- `Papers.arxiv_2101_09601.asainr`: average-signal to average-interference-plus-noise ratio
  $\Gamma_i$ (Eq. 21).
- `Papers.arxiv_2101_09601.asainr_eq_prevIsiCoeff_nextIsiCoeff`: representation of $\Gamma_i$ using
  $\tilde{\mathcal{H}}_{-1,l,i}$ and $\tilde{\mathcal{H}}_{1,l,i}$ (Eq. 21).
- `Papers.arxiv_2101_09601.asainr_eq_simplified`: simplified formula for $\Gamma_i$ (Eq. 22).
- `Papers.arxiv_2101_09601.asainr_full_subcarriers_eq`: simplified formula for $\Gamma_i$ when
  $N_{\mathrm{sc}} = N_{\mathrm{fft}}$ (Eq. 23).
- `Papers.arxiv_2101_09601.exists_integral_channelCoeff_one_ne_literal_pos_ld_bound` and
  `Papers.arxiv_2101_09601.exists_asainr_ne_literal_pos_ld_bound`: counterexamples to the literal
  printed positive lower bound $m = L_d$ for non-causal channels ($L_d > 0$).

## Source correspondence

- Section III, Eq. (21) (lines 351–355): `asainr`, `asainr_def`, `asainr_eq_expanded`,
  `asainr_eq_prevIsiCoeff_nextIsiCoeff`.
- Section III, Eq. (22) (lines 357–361): `asainr_eq_simplified`.
- Section III, Eq. (23) (lines 362–366): `asainr_full_subcarriers_eq`.
- Section IV.D, Eqs. (53)–(56) (lines 527–546): `IsUncorrelatedChannelTaps`,
  `integral_norm_sum_mul_sq_eq`, `integral_norm_channelCoeff_sq_eq`,
  `integral_norm_channelCoeff_zero_self_sq_eq`, `integral_norm_channelCoeff_zero_sq_eq`,
  `integral_norm_channelCoeff_neg_one_self_sq_eq`,
  `integral_norm_channelCoeff_neg_one_self_sq_eq_Icc_zero`,
  `integral_norm_channelCoeff_neg_one_ne_sq_eq`,
  `integral_norm_channelCoeff_neg_one_ne_sq_eq_Icc_zero`,
  `integral_norm_channelCoeff_one_self_sq_eq`, `integral_norm_channelCoeff_one_ne_sq_eq`.
- Section IV.D, Eqs. (57)–(60) (lines 548–559): `avgInterferencePower`,
  `avgInterferencePower_eq_prevIsiCoeff_nextIsiCoeff`, `avgInterferencePower_eq_sum`,
  `avgInterferencePower_full_subcarriers_eq`.
- Section IV.D, Lemma 1 and Proof, Eqs. (61)–(73) (lines 562–602):
  `norm_iciWeight_sq_eq_double_sum`, `sum_Icc_fourierExp_sub_eq`,
  `sum_erase_fourierExp_sub_eq`, `sum_erase_fourierExp_sub_eq_sum_Icc`,
  `sum_erase_norm_iciWeight_sq_eq`, `sum_range_norm_iciWeight_sq_eq`.

## Formalization notes

- In Section III, Eqs. (22)–(23) (lines 359–365) and Section IV.D, Eqs. (53), (54), (56), and
  (58)–(60) (lines 528, 533, 543–557), the lower summation limit over the channel taps is printed
  as $m = L_d$ without a minus sign ($\sum_{m=L_d}^{L_u}$ and $\sum_{m=L_d}^0$), whereas the
  channel model in Section I.B (line 186), Section II.A, Eqs. (8)–(10) (lines 251–259), and
  Section IV.A–B (lines 377–435) indexes the non-causal channel over $-L_d \le m \le L_u$. When
  $L_d > 0$, starting at $m = +L_d$ makes the $b = 1$ ISI sum $\sum_{m=L_d}^0$ empty and omits all
  precursor taps $m \in [-L_d, L_d - 1]$. We formalize the mathematically sound lower limit
  $m = -L_d$ and prove concrete counterexamples to the literal printed bound $m = +L_d$ in
  `exists_integral_channelCoeff_one_ne_literal_pos_ld_bound` and
  `exists_asainr_ne_literal_pos_ld_bound`.
-/

public section

namespace Papers.arxiv_2101_09601

open Complex MeasureTheory
open scoped BigOperators

/-! ### 1. Lemma 1: Root-of-unity sum and Parseval identity for ICI weights -/

/-- Squared magnitude of the ICI tap weight $\tilde{c}_{l,i}[m]$ expanded as a double sum over
time samples $k, h \in \{0, \dots, N_{\mathrm{fft}} - 1\}$ (Section IV.D, Proof of Lemma 1,
Eqs. 62–64, lines 571–573):
$$|\tilde{c}_{l,i}[m]|^2 = \frac{1}{N_{\mathrm{fft}}^2}
\sum_{k=0}^{N_{\mathrm{fft}}-1} \sum_{h=0}^{N_{\mathrm{fft}}-1}
e^{j 2\pi (k - h)(l - i) / N_{\mathrm{fft}}} \mathrm{rect}[k - m] \mathrm{rect}[h - m].$$ -/
theorem norm_iciWeight_sq_eq_double_sum (Ncp Nfft l i : ℕ) (m : ℤ) :
    ((‖iciWeight Ncp Nfft l i m‖ ^ 2 : ℝ) : ℂ) =
      (1 / (Nfft : ℂ) ^ 2) *
        ∑ k ∈ Finset.range Nfft, ∑ h ∈ Finset.range Nfft,
          fourierExp Nfft (((k : ℤ) - (h : ℤ)) * ((l : ℤ) - (i : ℤ))) *
            (rect Ncp Nfft ((k : ℤ) - m) : ℂ) *
            (rect Ncp Nfft ((h : ℤ) - m) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, iciWeight_def]
  simp only [map_mul, map_div₀, map_one, map_natCast, map_sum, starRingEnd_fourierExp,
    Complex.conj_ofReal]
  have hmul :
      ((1 / (Nfft : ℂ)) *
          ∑ k ∈ Finset.range Nfft,
            fourierExp Nfft ((k : ℤ) * ((l : ℤ) - (i : ℤ))) *
              (rect Ncp Nfft ((k : ℤ) - m) : ℂ)) *
        ((1 / (Nfft : ℂ)) *
          ∑ h ∈ Finset.range Nfft,
            fourierExp Nfft (-((h : ℤ) * ((l : ℤ) - (i : ℤ)))) *
              (rect Ncp Nfft ((h : ℤ) - m) : ℂ)) =
      (1 / (Nfft : ℂ) ^ 2) *
        ((∑ k ∈ Finset.range Nfft,
            fourierExp Nfft ((k : ℤ) * ((l : ℤ) - (i : ℤ))) *
              (rect Ncp Nfft ((k : ℤ) - m) : ℂ)) *
          (∑ h ∈ Finset.range Nfft,
            fourierExp Nfft (-((h : ℤ) * ((l : ℤ) - (i : ℤ)))) *
              (rect Ncp Nfft ((h : ℤ) - m) : ℂ))) := by
    ring
  rw [hmul]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hexp :
      fourierExp Nfft ((k : ℤ) * ((l : ℤ) - (i : ℤ))) *
          fourierExp Nfft (-((h : ℤ) * ((l : ℤ) - (i : ℤ)))) =
        fourierExp Nfft (((k : ℤ) - (h : ℤ)) * ((l : ℤ) - (i : ℤ))) := by
    rw [← fourierExp_add]
    congr 1
    ring
  calc
    (fourierExp Nfft ((k : ℤ) * ((l : ℤ) - (i : ℤ))) *
        (rect Ncp Nfft ((k : ℤ) - m) : ℂ)) *
      (fourierExp Nfft (-((h : ℤ) * ((l : ℤ) - (i : ℤ)))) *
        (rect Ncp Nfft ((h : ℤ) - m) : ℂ)) =
      (fourierExp Nfft ((k : ℤ) * ((l : ℤ) - (i : ℤ))) *
        fourierExp Nfft (-((h : ℤ) * ((l : ℤ) - (i : ℤ))))) *
        (rect Ncp Nfft ((k : ℤ) - m) : ℂ) *
        (rect Ncp Nfft ((h : ℤ) - m) : ℂ) := by ring
    _ = fourierExp Nfft (((k : ℤ) - (h : ℤ)) * ((l : ℤ) - (i : ℤ))) *
        (rect Ncp Nfft ((k : ℤ) - m) : ℂ) *
        (rect Ncp Nfft ((h : ℤ) - m) : ℂ) := by rw [hexp]

/-- Root-of-unity sum identity over $\eta \in \{1, \dots, N_{\mathrm{fft}} - 1\}$
(Section IV.D, Proof of Lemma 1, Eq. 67, line 587):
$$\sum_{\eta=1}^{N_{\mathrm{fft}}-1} e^{j 2\pi (k - h)\eta / N_{\mathrm{fft}}}
= \begin{cases}
N_{\mathrm{fft}} - 1 & k = h, \\
-1 & k \ne h.
\end{cases}$$ -/
theorem sum_Icc_fourierExp_sub_eq {Nfft k h : ℕ} (hk : k < Nfft) (hh : h < Nfft) :
    ∑ η ∈ Finset.Icc (1 : ℤ) ((Nfft : ℤ) - 1),
        fourierExp Nfft (((k : ℤ) - (h : ℤ)) * η) =
      if k = h then (Nfft : ℂ) - 1 else -1 := by
  have hN : 0 < Nfft := Nat.zero_lt_of_lt hk
  split_ifs with hkh
  · subst hkh
    have hones :
        ∑ η ∈ Finset.Icc (1 : ℤ) ((Nfft : ℤ) - 1),
            fourierExp Nfft (((k : ℤ) - (k : ℤ)) * η) =
          ∑ _η ∈ Finset.Icc (1 : ℤ) ((Nfft : ℤ) - 1), (1 : ℂ) := by
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [sub_self, zero_mul, fourierExp_zero]
    rw [hones, Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
    have hnn : 0 ≤ (Nfft : ℤ) - 1 + 1 - 1 := by omega
    rw [← Int.cast_natCast (R := ℂ), Int.toNat_of_nonneg hnn]
    push_cast
    ring
  · have hzpow :
        ∑ η ∈ Finset.Icc (1 : ℤ) ((Nfft : ℤ) - 1),
            fourierExp Nfft (((k : ℤ) - (h : ℤ)) * η) =
          ∑ η ∈ Finset.Icc (1 : ℤ) ((Nfft : ℤ) - 1),
            (fourierExp Nfft ((k : ℤ) - (h : ℤ))) ^ η :=
      Finset.sum_congr rfl fun η _ ↦ fourierExp_mul_int Nfft ((k : ℤ) - (h : ℤ)) η
    have hr1 : fourierExp Nfft ((k : ℤ) - (h : ℤ)) ≠ 1 :=
      fourierExp_ne_one_of_sub_ne_zero hk hh hkh
    rw [hzpow, sum_Icc_zpow_eq (by omega) (fourierExp_ne_zero Nfft _) hr1]
    rw [zpow_one, sub_add_cancel, ← fourierExp_mul_int, fourierExp_mul_nfft hN]
    have h1r : 1 - fourierExp Nfft ((k : ℤ) - (h : ℤ)) ≠ 0 := sub_ne_zero.mpr hr1.symm
    rw [div_eq_iff h1r]
    ring

/-- Full-range root-of-unity sum over $\eta \in \{0, \dots, N_{\mathrm{fft}} - 1\}$:
$$\sum_{\eta=0}^{N_{\mathrm{fft}}-1} e^{j 2\pi (k - h)\eta / N_{\mathrm{fft}}}
= \begin{cases}
N_{\mathrm{fft}} & k = h, \\
0 & k \ne h.
\end{cases}$$ -/
theorem sum_range_fourierExp_sub_eq {Nfft k h : ℕ} (hk : k < Nfft) (hh : h < Nfft) :
    ∑ l ∈ Finset.range Nfft,
        fourierExp Nfft (((k : ℤ) - (h : ℤ)) * (l : ℤ)) =
      if k = h then (Nfft : ℂ) else 0 := by
  rw [sum_range_eq_sum_Icc Nfft (fun η ↦ fourierExp Nfft (((k : ℤ) - (h : ℤ)) * η))]
  have hmem : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) ((Nfft : ℤ) - 1) := by
    rw [Finset.mem_Icc]; omega
  have herase :
      (Finset.Icc (0 : ℤ) ((Nfft : ℤ) - 1)).erase 0 =
        Finset.Icc (1 : ℤ) ((Nfft : ℤ) - 1) := by
    ext η; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  rw [← Finset.add_sum_erase _ _ hmem, herase, mul_zero, fourierExp_zero,
    sum_Icc_fourierExp_sub_eq hk hh]
  split_ifs <;> ring

/-- Shifted subcarrier sum over $l \in \{0, \dots, N_{\mathrm{fft}} - 1\} \setminus \{i\}$
(Section IV.D, Proof of Lemma 1, lines 578–588):
$$\sum_{\substack{l=0 \\ l \ne i}}^{N_{\mathrm{fft}}-1}
e^{j 2\pi (k - h)(l - i) / N_{\mathrm{fft}}}
= \begin{cases}
N_{\mathrm{fft}} - 1 & k = h, \\
-1 & k \ne h.
\end{cases}$$ -/
theorem sum_erase_fourierExp_sub_eq {Nfft k h i : ℕ} (hk : k < Nfft) (hh : h < Nfft)
    (hi : i < Nfft) :
    ∑ l ∈ (Finset.range Nfft).erase i,
        fourierExp Nfft (((k : ℤ) - (h : ℤ)) * ((l : ℤ) - (i : ℤ))) =
      if k = h then (Nfft : ℂ) - 1 else -1 := by
  have hmem : i ∈ Finset.range Nfft := Finset.mem_range.mpr hi
  have hfull :
      ∑ l ∈ Finset.range Nfft,
          fourierExp Nfft (((k : ℤ) - (h : ℤ)) * ((l : ℤ) - (i : ℤ))) =
        if k = h then (Nfft : ℂ) else 0 := by
    have hfactor :
        ∑ l ∈ Finset.range Nfft,
            fourierExp Nfft (((k : ℤ) - (h : ℤ)) * ((l : ℤ) - (i : ℤ))) =
          fourierExp Nfft (-(((k : ℤ) - (h : ℤ)) * (i : ℤ))) *
            ∑ l ∈ Finset.range Nfft,
              fourierExp Nfft (((k : ℤ) - (h : ℤ)) * (l : ℤ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← fourierExp_add]
      congr 1
      ring
    rw [hfactor, sum_range_fourierExp_sub_eq hk hh]
    split_ifs with hkh
    · subst hkh
      simp
    · rw [mul_zero]
  have hsplit := Finset.add_sum_erase (Finset.range Nfft)
    (fun l ↦ fourierExp Nfft (((k : ℤ) - (h : ℤ)) * ((l : ℤ) - (i : ℤ)))) hmem
  rw [sub_self, mul_zero, fourierExp_zero] at hsplit
  rw [← hsplit] at hfull
  split_ifs at hfull ⊢ <;> linear_combination hfull

/-- Change-of-variable identity $\eta = l - i \pmod{N_{\mathrm{fft}}}$ relating the sum over
$l \in \{0, \dots, N_{\mathrm{fft}} - 1\} \setminus \{i\}$ to the sum over
$\eta \in \{1, \dots, N_{\mathrm{fft}} - 1\}$ (lines 578–582). -/
theorem sum_erase_fourierExp_sub_eq_sum_Icc {Nfft k h i : ℕ} (hk : k < Nfft) (hh : h < Nfft)
    (hi : i < Nfft) :
    ∑ l ∈ (Finset.range Nfft).erase i,
        fourierExp Nfft (((k : ℤ) - (h : ℤ)) * ((l : ℤ) - (i : ℤ))) =
      ∑ η ∈ Finset.Icc (1 : ℤ) ((Nfft : ℤ) - 1),
        fourierExp Nfft (((k : ℤ) - (h : ℤ)) * η) := by
  rw [sum_erase_fourierExp_sub_eq hk hh hi, sum_Icc_fourierExp_sub_eq hk hh]

/-- **Lemma 1** (Section IV.D, lines 562–566 and 592–602, Eq. 61):
For any subcarrier $i < N_{\mathrm{fft}}$ and tap delay $m \in \mathbb{Z}$, the sum of the squared
ICI tap weights over all interfering subcarriers $l \ne i$ satisfies
$$\sum_{\substack{l=0 \\ l \ne i}}^{N_{\mathrm{fft}}-1} |\tilde{c}_{l,i}[m]|^2
= c[m] - c[m]^2.$$ -/
theorem sum_erase_norm_iciWeight_sq_eq {Ncp Nfft i : ℕ} (hi : i < Nfft) (m : ℤ) :
    ∑ l ∈ (Finset.range Nfft).erase i, ‖iciWeight Ncp Nfft l i m‖ ^ 2 =
      desiredWeight Ncp Nfft m - desiredWeight Ncp Nfft m ^ 2 := by
  have hN : 0 < Nfft := Nat.zero_lt_of_lt hi
  have hNc : (Nfft : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_sum]
  have hstep1 :
      ∑ l ∈ (Finset.range Nfft).erase i, ((‖iciWeight Ncp Nfft l i m‖ ^ 2 : ℝ) : ℂ) =
        (1 / (Nfft : ℂ) ^ 2) *
          ∑ k ∈ Finset.range Nfft, ∑ h ∈ Finset.range Nfft,
            (∑ l ∈ (Finset.range Nfft).erase i,
              fourierExp Nfft (((k : ℤ) - (h : ℤ)) * ((l : ℤ) - (i : ℤ)))) *
              (rect Ncp Nfft ((k : ℤ) - m) : ℂ) *
              (rect Ncp Nfft ((h : ℤ) - m) : ℂ) := by
    simp_rw [norm_iciWeight_sq_eq_double_sum]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    simp only [Finset.sum_mul]
  rw [hstep1]
  have hstep2 :
      ∑ k ∈ Finset.range Nfft, ∑ h ∈ Finset.range Nfft,
          (∑ l ∈ (Finset.range Nfft).erase i,
            fourierExp Nfft (((k : ℤ) - (h : ℤ)) * ((l : ℤ) - (i : ℤ)))) *
            (rect Ncp Nfft ((k : ℤ) - m) : ℂ) *
            (rect Ncp Nfft ((h : ℤ) - m) : ℂ) =
        ∑ k ∈ Finset.range Nfft,
          ((Nfft : ℂ) * (rect Ncp Nfft ((k : ℤ) - m) : ℂ) -
            (rect Ncp Nfft ((k : ℤ) - m) : ℂ) *
              ∑ h ∈ Finset.range Nfft, (rect Ncp Nfft ((h : ℤ) - m) : ℂ)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < Nfft := Finset.mem_range.mp hk
    have hinner :
        ∑ h ∈ Finset.range Nfft,
            (∑ l ∈ (Finset.range Nfft).erase i,
              fourierExp Nfft (((k : ℤ) - (h : ℤ)) * ((l : ℤ) - (i : ℤ)))) *
              (rect Ncp Nfft ((k : ℤ) - m) : ℂ) *
              (rect Ncp Nfft ((h : ℤ) - m) : ℂ) =
          ∑ h ∈ Finset.range Nfft,
            ((if k = h then (Nfft : ℂ) * (rect Ncp Nfft ((k : ℤ) - m) : ℂ) *
                (rect Ncp Nfft ((h : ℤ) - m) : ℂ) else 0) -
              (rect Ncp Nfft ((k : ℤ) - m) : ℂ) *
                (rect Ncp Nfft ((h : ℤ) - m) : ℂ)) := by
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      have hh' : h < Nfft := Finset.mem_range.mp hh
      rw [sum_erase_fourierExp_sub_eq hk' hh' hi]
      split_ifs <;> ring
    rw [hinner, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_ite_eq (Finset.range Nfft) k
      (fun h ↦ (Nfft : ℂ) * (rect Ncp Nfft ((k : ℤ) - m) : ℂ) *
        (rect Ncp Nfft ((h : ℤ) - m) : ℂ))]
    simp only [hk, ↓reduceIte, mul_assoc]
    norm_cast
    rw [rect_mul_self]
  rw [hstep2, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, desiredWeight_def]
  push_cast
  field_simp [hNc]

/-- Full-subcarrier Parseval identity for `iciWeight`: summing $|\tilde{c}_{l,i}[m]|^2$ over all
subcarriers $l \in \{0, \dots, N_{\mathrm{fft}} - 1\}$ yields the desired-signal tap weight
$c[m]$:
$$\sum_{l=0}^{N_{\mathrm{fft}}-1} |\tilde{c}_{l,i}[m]|^2 = c[m].$$ -/
theorem sum_range_norm_iciWeight_sq_eq {Ncp Nfft i : ℕ} (hi : i < Nfft) (m : ℤ) :
    ∑ l ∈ Finset.range Nfft, ‖iciWeight Ncp Nfft l i m‖ ^ 2 =
      desiredWeight Ncp Nfft m := by
  rw [← Finset.add_sum_erase (Finset.range Nfft) _ (Finset.mem_range.mpr hi),
    sum_erase_norm_iciWeight_sq_eq hi m, iciWeight_self, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  ring

/-! ### 2. Combined adjacent-block ($b = \pm 1$) squared-magnitude identities for ISI weights -/

/-- Combined adjacent-block ($b = -1$ and $b = 1$) squared magnitude identity for the
same-subcarrier ISI weights on $-N_{\mathrm{fft}} \le m \le N_{\mathrm{fft}} + N_{\mathrm{cp}}$:
$$|a_{-1,i,i}[m]|^2 + |a_{1,i,i}[m]|^2 = (1 - c[m])^2.$$ -/
theorem norm_isiWeight_neg_one_self_sq_add_one_self_sq {Ncp Nfft : ℕ} (hN : 0 < Nfft) (i : ℕ)
    {m : ℤ} (h₁ : -(Nfft : ℤ) ≤ m) (h₂ : m ≤ (Nfft : ℤ) + (Ncp : ℤ)) :
    ‖isiWeight Ncp Nfft (-1) i i m‖ ^ 2 + ‖isiWeight Ncp Nfft 1 i i m‖ ^ 2 =
      (1 - desiredWeight Ncp Nfft m) ^ 2 := by
  by_cases hm : m ≤ 0
  · rw [isiWeight_neg_one_self_of_le_ncp i (by omega),
      isiWeight_one_self_eq_sub_desiredWeight hN i h₁ hm, norm_zero, norm_mul, norm_fourierExp,
      one_mul]
    have hcast :
        (1 : ℂ) - (desiredWeight Ncp Nfft m : ℂ) = ((1 - desiredWeight Ncp Nfft m : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  · rw [isiWeight_neg_one_self_eq_sub_desiredWeight hN i (by omega) (by omega),
      isiWeight_one_self_of_nonneg i (by omega), norm_zero, norm_mul, norm_fourierExp,
      one_mul]
    have hcast :
        (1 : ℂ) - (desiredWeight Ncp Nfft m : ℂ) = ((1 - desiredWeight Ncp Nfft m : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring

/-- Combined adjacent-block ($b = -1$ and $b = 1$) squared magnitude identity for the
cross-subcarrier ISI weights ($l \ne i$) on
$-N_{\mathrm{fft}} \le m \le N_{\mathrm{fft}} + N_{\mathrm{cp}}$:
$$|a_{-1,l,i}[m]|^2 + |a_{1,l,i}[m]|^2 = |\tilde{c}_{l,i}[m]|^2.$$ -/
theorem norm_isiWeight_neg_one_ne_sq_add_one_ne_sq {Ncp Nfft l i : ℕ} (hl : l < Nfft)
    (hi : i < Nfft) (hli : l ≠ i) {m : ℤ}
    (h₁ : -(Nfft : ℤ) ≤ m) (h₂ : m ≤ (Nfft : ℤ) + (Ncp : ℤ)) :
    ‖isiWeight Ncp Nfft (-1) l i m‖ ^ 2 + ‖isiWeight Ncp Nfft 1 l i m‖ ^ 2 =
      ‖iciWeight Ncp Nfft l i m‖ ^ 2 := by
  by_cases hm : m ≤ 0
  · rw [isiWeight_neg_one_of_le_ncp l i (by omega),
      isiWeight_one_eq_neg_iciWeight hl hi hli h₁ hm, norm_zero, norm_mul, norm_neg,
      norm_fourierExp, one_mul]
    ring
  · rw [isiWeight_neg_one_eq_neg_iciWeight hl hi hli (by omega) (by omega),
      isiWeight_one_of_nonneg l i (by omega), norm_zero, norm_mul, norm_neg,
      norm_fourierExp, one_mul]
    ring

/-! ### 3. Measure-theoretic channel tap expectations (Section IV.D) -/

/-- Pairwise uncorrelated and cross-integrable random channel taps $h(\omega, m)$ on a finite tap
set $s \subset \mathbb{Z}$ under measure $\mu$ (Section I.B, line 187, and Section IV.D,
lines 527–546):
- Every pairwise product $\omega \mapsto h(\omega, m) \overline{h(\omega, m')}$ is Bochner
  integrable for $m, m' \in s$.
- Distinct taps $m \ne m'$ in $s$ are uncorrelated:
  $\int_\Omega h(\omega, m) \overline{h(\omega, m')} \, d\mu(\omega) = 0$. -/
def IsUncorrelatedChannelTaps {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ℤ) (h : Ω → ℤ → ℂ) : Prop :=
  (∀ m ∈ s, ∀ m' ∈ s, Integrable (fun ω ↦ h ω m * starRingEnd ℂ (h ω m')) μ) ∧
    (∀ m ∈ s, ∀ m' ∈ s, m ≠ m' → ∫ ω, h ω m * starRingEnd ℂ (h ω m') ∂μ = 0)

/-- Definitional unfolding of `IsUncorrelatedChannelTaps`. -/
theorem isUncorrelatedChannelTaps_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ℤ) (h : Ω → ℤ → ℂ) :
    IsUncorrelatedChannelTaps μ s h =
      ((∀ m ∈ s, ∀ m' ∈ s, Integrable (fun ω ↦ h ω m * starRingEnd ℂ (h ω m')) μ) ∧
        (∀ m ∈ s, ∀ m' ∈ s, m ≠ m' → ∫ ω, h ω m * starRingEnd ℂ (h ω m') ∂μ = 0)) := by rfl

@[simp, grind =]
theorem isUncorrelatedChannelTaps_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ℤ) (h : Ω → ℤ → ℂ) :
    IsUncorrelatedChannelTaps μ s h ↔
      (∀ m ∈ s, ∀ m' ∈ s, Integrable (fun ω ↦ h ω m * starRingEnd ℂ (h ω m')) μ) ∧
        (∀ m ∈ s, ∀ m' ∈ s, m ≠ m' → ∫ ω, h ω m * starRingEnd ℂ (h ω m') ∂μ = 0) :=
  Iff.rfl

/-- Under `IsUncorrelatedChannelTaps μ s h`, the expected squared norm of any deterministic linear
combination $\sum_{m \in s} w_m h(\omega, m)$ decomposes into the sum of squared weights times
the channel tap energies $E_m = \int_\Omega \|h(\omega, m)\|^2 d\mu(\omega)$:
$$\int_\Omega \left\|\sum_{m \in s} w_m h(\omega, m)\right\|^2 d\mu(\omega)
= \sum_{m \in s} \|w_m\|^2 E_m.$$ -/
theorem integral_norm_sum_mul_sq_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ℤ} {h : Ω → ℤ → ℂ} (h_uncorr : IsUncorrelatedChannelTaps μ s h)
    (w : ℤ → ℂ) :
    ∫ ω, ‖∑ m ∈ s, w m * h ω m‖ ^ 2 ∂μ =
      ∑ m ∈ s, ‖w m‖ ^ 2 * channelTapEnergy μ h m := by
  have h_pt :
      ∀ ω : Ω,
        ‖∑ m ∈ s, w m * h ω m‖ ^ 2 =
          ∑ m ∈ s, ∑ m' ∈ s,
            ((w m * starRingEnd ℂ (w m')) * (h ω m * starRingEnd ℂ (h ω m'))).re := by
    intro ω
    have hnorm :
        ‖∑ m ∈ s, w m * h ω m‖ ^ 2 =
          ((∑ m ∈ s, w m * h ω m) * starRingEnd ℂ (∑ m' ∈ s, w m' * h ω m')).re := by
      rw [Complex.mul_conj, ← Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hnorm, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, map_mul]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    ring_nf
  simp_rw [h_pt]
  have hint :
      ∀ m ∈ s, ∀ m' ∈ s,
        Integrable
          (fun ω ↦ ((w m * starRingEnd ℂ (w m')) * (h ω m * starRingEnd ℂ (h ω m'))).re) μ := by
    intro m hm m' hm'
    exact ((h_uncorr.1 m hm m' hm').const_mul (w m * starRingEnd ℂ (w m'))).re
  rw [integral_finsetSum s fun m hm ↦
    integrable_finsetSum s fun m' hm' ↦ hint m hm m' hm']
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [integral_finsetSum s fun m' hm' ↦ hint m hm m' hm']
  rw [← Finset.add_sum_erase s _ hm]
  have hoff :
      ∑ m' ∈ s.erase m,
          ∫ ω, ((w m * starRingEnd ℂ (w m')) * (h ω m * starRingEnd ℂ (h ω m'))).re ∂μ = 0 := by
    refine Finset.sum_eq_zero fun m' hm' ↦ ?_
    have hne : m ≠ m' := (Finset.mem_erase.mp hm').1.symm
    have hm'_mem : m' ∈ s := Finset.mem_of_mem_erase hm'
    have hre :
        (∫ ω, ((w m * starRingEnd ℂ (w m')) * (h ω m * starRingEnd ℂ (h ω m'))).re ∂μ) =
          (∫ ω, (w m * starRingEnd ℂ (w m')) * (h ω m * starRingEnd ℂ (h ω m')) ∂μ).re :=
      integral_re ((h_uncorr.1 m hm m' hm'_mem).const_mul (w m * starRingEnd ℂ (w m')))
    rw [hre, integral_const_mul, h_uncorr.2 m hm m' hm'_mem hne, mul_zero, Complex.zero_re]
  rw [hoff, add_zero]
  have hdiag :
      ∀ ω : Ω,
        ((w m * starRingEnd ℂ (w m)) * (h ω m * starRingEnd ℂ (h ω m))).re =
          ‖w m‖ ^ 2 * ‖h ω m‖ ^ 2 := by
    intro ω
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp_rw [hdiag]
  rw [integral_const_mul, ← channelTapEnergy_def]

/-- General expected squared magnitude of the composite OFDM channel coefficient
$\mathcal{H}_{b,l,i}$ under uncorrelated channel taps on $[-L_d, L_u]$:
$$\mathrm{E}[|\mathcal{H}_{b,l,i}|^2]
= \sum_{m=-L_d}^{L_u} |a_{b,l,i}[m]|^2 E_m.$$ -/
theorem integral_norm_channelCoeff_sq_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Ncp Nfft Ld Lu : ℕ) {h : Ω → ℤ → ℂ}
    (h_uncorr : IsUncorrelatedChannelTaps μ (Finset.Icc (-(Ld : ℤ)) (Lu : ℤ)) h)
    (b : ℤ) (l i : ℕ) :
    ∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) b l i‖ ^ 2 ∂μ =
      ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
        ‖isiWeight Ncp Nfft b l i m‖ ^ 2 * channelTapEnergy μ h m := by
  have hcoeff :
      ∀ ω : Ω,
        channelCoeff Ncp Nfft Ld Lu (h ω) b l i =
          ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
            (isiWeight Ncp Nfft b l i m * fourierExp Nfft (-((l : ℤ) * m))) * h ω m := by
    intro ω
    rw [channelCoeff_eq_sum_isiWeight]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  simp_rw [hcoeff,
    integral_norm_sum_mul_sq_eq h_uncorr
      (fun m ↦ isiWeight Ncp Nfft b l i m * fourierExp Nfft (-((l : ℤ) * m)))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [norm_mul, norm_fourierExp, mul_one]

/-- Average desired signal power $\mathrm{E}[|\mathcal{H}_{0,i,i}|^2]$ (Section IV.D, Eq. 53,
line 528, with lower summation limit $-L_d$):
$$\mathrm{E}[|\mathcal{H}_{0,i,i}|^2] = \sum_{m=-L_d}^{L_u} c[m]^2 E_m.$$ -/
theorem integral_norm_channelCoeff_zero_self_sq_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Ncp Nfft Ld Lu : ℕ) {h : Ω → ℤ → ℂ}
    (h_uncorr : IsUncorrelatedChannelTaps μ (Finset.Icc (-(Ld : ℤ)) (Lu : ℤ)) h) (i : ℕ) :
    ∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) 0 i i‖ ^ 2 ∂μ =
      ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
        desiredWeight Ncp Nfft m ^ 2 * channelTapEnergy μ h m := by
  rw [integral_norm_channelCoeff_sq_eq Ncp Nfft Ld Lu h_uncorr 0 i i]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [isiWeight_zero_self, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Average current-block ICI power $\mathrm{E}[|\mathcal{H}_{0,l,i}|^2]$ (Section IV.D, Eq. 54,
line 533, with lower summation limit $-L_d$):
$$\mathrm{E}[|\mathcal{H}_{0,l,i}|^2] = \sum_{m=-L_d}^{L_u} |\tilde{c}_{l,i}[m]|^2 E_m.$$ -/
theorem integral_norm_channelCoeff_zero_sq_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Ncp Nfft Ld Lu : ℕ) {h : Ω → ℤ → ℂ}
    (h_uncorr : IsUncorrelatedChannelTaps μ (Finset.Icc (-(Ld : ℤ)) (Lu : ℤ)) h) (l i : ℕ) :
    ∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) 0 l i‖ ^ 2 ∂μ =
      ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
        ‖iciWeight Ncp Nfft l i m‖ ^ 2 * channelTapEnergy μ h m := by
  rw [integral_norm_channelCoeff_sq_eq Ncp Nfft Ld Lu h_uncorr 0 l i]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [isiWeight_zero]

/-- Average previous-block same-subcarrier ISI power $\mathrm{E}[|\mathcal{H}_{-1,i,i}|^2]$
summed over $m \in [0, L_u]$ for $0 < N_{\mathrm{fft}}$ and $L_u \le N_{\mathrm{fft}} - 1$
(Section IV.D, Eq. 55, line 537). -/
theorem integral_norm_channelCoeff_neg_one_self_sq_eq_Icc_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Ncp Nfft Ld Lu : ℕ} (hN : 0 < Nfft) (hLu : Lu ≤ Nfft - 1)
    {h : Ω → ℤ → ℂ}
    (h_uncorr : IsUncorrelatedChannelTaps μ (Finset.Icc (-(Ld : ℤ)) (Lu : ℤ)) h) (i : ℕ) :
    ∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) (-1) i i‖ ^ 2 ∂μ =
      ∑ m ∈ Finset.Icc (0 : ℤ) (Lu : ℤ),
        (1 - desiredWeight Ncp Nfft m) ^ 2 * channelTapEnergy μ h m := by
  rw [integral_norm_channelCoeff_sq_eq Ncp Nfft Ld Lu h_uncorr (-1) i i]
  have hsub :
      ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
          ‖isiWeight Ncp Nfft (-1) i i m‖ ^ 2 * channelTapEnergy μ h m =
        ∑ m ∈ Finset.Icc (0 : ℤ) (Lu : ℤ),
          ‖isiWeight Ncp Nfft (-1) i i m‖ ^ 2 * channelTapEnergy μ h m := by
    symm
    refine Finset.sum_subset (fun m hm ↦ ?_) (fun m hm hnot ↦ ?_)
    · rw [Finset.mem_Icc] at hm ⊢; omega
    · rw [Finset.mem_Icc] at hm hnot
      rw [isiWeight_neg_one_self_of_le_ncp i (by omega), norm_zero, sq, zero_mul,
        zero_mul]
  rw [hsub]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [isiWeight_neg_one_self_eq_sub_desiredWeight hN i hm.1 (by omega), norm_mul, norm_fourierExp,
    one_mul]
  have hcast :
      (1 : ℂ) - (desiredWeight Ncp Nfft m : ℂ) = ((1 - desiredWeight Ncp Nfft m : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Average previous-block same-subcarrier ISI power $\mathrm{E}[|\mathcal{H}_{-1,i,i}|^2]$
for $0 < N_{\mathrm{fft}}$ and $L_u \le N_{\mathrm{fft}} - 1$ (Section IV.D, Eq. 55, line 537):
$$\mathrm{E}[|\mathcal{H}_{-1,i,i}|^2] = \sum_{m=N_{\mathrm{cp}}}^{L_u} (1 - c[m])^2 E_m.$$ -/
theorem integral_norm_channelCoeff_neg_one_self_sq_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Ncp Nfft Ld Lu : ℕ} (hN : 0 < Nfft) (hLu : Lu ≤ Nfft - 1)
    {h : Ω → ℤ → ℂ}
    (h_uncorr : IsUncorrelatedChannelTaps μ (Finset.Icc (-(Ld : ℤ)) (Lu : ℤ)) h) (i : ℕ) :
    ∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) (-1) i i‖ ^ 2 ∂μ =
      ∑ m ∈ Finset.Icc (Ncp : ℤ) (Lu : ℤ),
        (1 - desiredWeight Ncp Nfft m) ^ 2 * channelTapEnergy μ h m := by
  rw [integral_norm_channelCoeff_neg_one_self_sq_eq_Icc_zero hN hLu h_uncorr i]
  symm
  refine Finset.sum_subset (fun m hm ↦ ?_) (fun m hm hnot ↦ ?_)
  · rw [Finset.mem_Icc] at hm ⊢; omega
  · rw [Finset.mem_Icc] at hm hnot
    rw [desiredWeight_of_nonneg_le_ncp hN hm.1 (by omega), sub_self, sq, zero_mul, zero_mul]

/-- Average previous-block cross-subcarrier ISI power $\mathrm{E}[|\mathcal{H}_{-1,l,i}|^2]$
($l \ne i$) summed over $m \in [0, L_u]$ for $L_u \le N_{\mathrm{fft}} - 1$
(Section IV.D, Eq. 55, line 539). -/
theorem integral_norm_channelCoeff_neg_one_ne_sq_eq_Icc_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Ncp Nfft Ld Lu l i : ℕ} (hl : l < Nfft) (hi : i < Nfft) (hli : l ≠ i)
    (hLu : Lu ≤ Nfft - 1) {h : Ω → ℤ → ℂ}
    (h_uncorr : IsUncorrelatedChannelTaps μ (Finset.Icc (-(Ld : ℤ)) (Lu : ℤ)) h) :
    ∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) (-1) l i‖ ^ 2 ∂μ =
      ∑ m ∈ Finset.Icc (0 : ℤ) (Lu : ℤ),
        ‖iciWeight Ncp Nfft l i m‖ ^ 2 * channelTapEnergy μ h m := by
  rw [integral_norm_channelCoeff_sq_eq Ncp Nfft Ld Lu h_uncorr (-1) l i]
  have hsub :
      ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
          ‖isiWeight Ncp Nfft (-1) l i m‖ ^ 2 * channelTapEnergy μ h m =
        ∑ m ∈ Finset.Icc (0 : ℤ) (Lu : ℤ),
          ‖isiWeight Ncp Nfft (-1) l i m‖ ^ 2 * channelTapEnergy μ h m := by
    symm
    refine Finset.sum_subset (fun m hm ↦ ?_) (fun m hm hnot ↦ ?_)
    · rw [Finset.mem_Icc] at hm ⊢; omega
    · rw [Finset.mem_Icc] at hm hnot
      rw [isiWeight_neg_one_of_le_ncp l i (by omega), norm_zero, sq, zero_mul, zero_mul]
  rw [hsub]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [isiWeight_neg_one_eq_neg_iciWeight hl hi hli hm.1 (by omega), norm_mul, norm_neg,
    norm_fourierExp, one_mul]

/-- Average previous-block cross-subcarrier ISI power $\mathrm{E}[|\mathcal{H}_{-1,l,i}|^2]$
for $l \ne i$ and $L_u \le N_{\mathrm{fft}} - 1$ (Section IV.D, Eq. 55, line 539):
$$\mathrm{E}[|\mathcal{H}_{-1,l,i}|^2]
= \sum_{m=N_{\mathrm{cp}}}^{L_u} |\tilde{c}_{l,i}[m]|^2 E_m.$$ -/
theorem integral_norm_channelCoeff_neg_one_ne_sq_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Ncp Nfft Ld Lu l i : ℕ} (hl : l < Nfft) (hi : i < Nfft) (hli : l ≠ i)
    (hLu : Lu ≤ Nfft - 1) {h : Ω → ℤ → ℂ}
    (h_uncorr : IsUncorrelatedChannelTaps μ (Finset.Icc (-(Ld : ℤ)) (Lu : ℤ)) h) :
    ∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) (-1) l i‖ ^ 2 ∂μ =
      ∑ m ∈ Finset.Icc (Ncp : ℤ) (Lu : ℤ),
        ‖iciWeight Ncp Nfft l i m‖ ^ 2 * channelTapEnergy μ h m := by
  rw [integral_norm_channelCoeff_neg_one_ne_sq_eq_Icc_zero hl hi hli hLu h_uncorr]
  symm
  refine Finset.sum_subset (fun m hm ↦ ?_) (fun m hm hnot ↦ ?_)
  · rw [Finset.mem_Icc] at hm ⊢; omega
  · rw [Finset.mem_Icc] at hm hnot
    rw [iciWeight_of_nonneg_le_ncp hl hi hli hm.1 (by omega), norm_zero, sq, zero_mul, zero_mul]

/-- Average next-block same-subcarrier ISI power $\mathrm{E}[|\mathcal{H}_{1,i,i}|^2]$ for
$0 < N_{\mathrm{fft}}$ and $L_d \le N_{\mathrm{fft}} - 1$ (Section IV.D, Eq. 56, line 543, with
lower summation limit $-L_d$):
$$\mathrm{E}[|\mathcal{H}_{1,i,i}|^2] = \sum_{m=-L_d}^0 (1 - c[m])^2 E_m.$$ -/
theorem integral_norm_channelCoeff_one_self_sq_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Ncp Nfft Ld Lu : ℕ} (hN : 0 < Nfft) (hLd : Ld ≤ Nfft - 1)
    {h : Ω → ℤ → ℂ}
    (h_uncorr : IsUncorrelatedChannelTaps μ (Finset.Icc (-(Ld : ℤ)) (Lu : ℤ)) h) (i : ℕ) :
    ∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) 1 i i‖ ^ 2 ∂μ =
      ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (0 : ℤ),
        (1 - desiredWeight Ncp Nfft m) ^ 2 * channelTapEnergy μ h m := by
  rw [integral_norm_channelCoeff_sq_eq Ncp Nfft Ld Lu h_uncorr 1 i i]
  have hsub :
      ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
          ‖isiWeight Ncp Nfft 1 i i m‖ ^ 2 * channelTapEnergy μ h m =
        ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (0 : ℤ),
          ‖isiWeight Ncp Nfft 1 i i m‖ ^ 2 * channelTapEnergy μ h m := by
    symm
    refine Finset.sum_subset (fun m hm ↦ ?_) (fun m hm hnot ↦ ?_)
    · rw [Finset.mem_Icc] at hm ⊢; omega
    · rw [Finset.mem_Icc] at hm hnot
      rw [isiWeight_one_self_of_nonneg i (by omega), norm_zero, sq, zero_mul, zero_mul]
  rw [hsub]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [isiWeight_one_self_eq_sub_desiredWeight hN i (by omega) hm.2, norm_mul, norm_fourierExp,
    one_mul]
  have hcast :
      (1 : ℂ) - (desiredWeight Ncp Nfft m : ℂ) = ((1 - desiredWeight Ncp Nfft m : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Average next-block cross-subcarrier ISI power $\mathrm{E}[|\mathcal{H}_{1,l,i}|^2]$ for
$l \ne i$ and $L_d \le N_{\mathrm{fft}} - 1$ (Section IV.D, Eq. 56, line 545, with lower
summation limit $-L_d$):
$$\mathrm{E}[|\mathcal{H}_{1,l,i}|^2] = \sum_{m=-L_d}^0 |\tilde{c}_{l,i}[m]|^2 E_m.$$ -/
theorem integral_norm_channelCoeff_one_ne_sq_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Ncp Nfft Ld Lu l i : ℕ} (hl : l < Nfft) (hi : i < Nfft) (hli : l ≠ i)
    (hLd : Ld ≤ Nfft - 1) {h : Ω → ℤ → ℂ}
    (h_uncorr : IsUncorrelatedChannelTaps μ (Finset.Icc (-(Ld : ℤ)) (Lu : ℤ)) h) :
    ∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) 1 l i‖ ^ 2 ∂μ =
      ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (0 : ℤ),
        ‖iciWeight Ncp Nfft l i m‖ ^ 2 * channelTapEnergy μ h m := by
  rw [integral_norm_channelCoeff_sq_eq Ncp Nfft Ld Lu h_uncorr 1 l i]
  have hsub :
      ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
          ‖isiWeight Ncp Nfft 1 l i m‖ ^ 2 * channelTapEnergy μ h m =
        ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (0 : ℤ),
          ‖isiWeight Ncp Nfft 1 l i m‖ ^ 2 * channelTapEnergy μ h m := by
    symm
    refine Finset.sum_subset (fun m hm ↦ ?_) (fun m hm hnot ↦ ?_)
    · rw [Finset.mem_Icc] at hm ⊢; omega
    · rw [Finset.mem_Icc] at hm hnot
      rw [isiWeight_one_of_nonneg l i (by omega), norm_zero, sq, zero_mul, zero_mul]
  rw [hsub]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [isiWeight_one_eq_neg_iciWeight hl hi hli (by omega) hm.2, norm_mul, norm_neg,
    norm_fourierExp, one_mul]

/-! ### 4. Total average interference power $\mathrm{E}[I]$ (Section IV.D, Eqs. 57–60) -/

/-- Total average interference power $\mathrm{E}[I]$ on subcarrier $i$ (Section IV.D, Eq. 57,
line 550):
$$\mathrm{E}[I] = \sum_{\substack{l=0 \\ l \ne i}}^{N_{\mathrm{sc}}-1}
\mathrm{E}[|\mathcal{H}_{0,l,i}|^2]
+ \sum_{l=0}^{N_{\mathrm{sc}}-1}
\left(\mathrm{E}[|\mathcal{H}_{-1,l,i}|^2] + \mathrm{E}[|\mathcal{H}_{1,l,i}|^2]\right).$$ -/
noncomputable def avgInterferencePower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Ncp Nfft Nsc Ld Lu : ℕ) (h : Ω → ℤ → ℂ) (i : ℕ) : ℝ :=
  (∑ l ∈ (Finset.range Nsc).erase i, ∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) 0 l i‖ ^ 2 ∂μ) +
    (∑ l ∈ Finset.range Nsc,
      ((∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) (-1) l i‖ ^ 2 ∂μ) +
        (∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) 1 l i‖ ^ 2 ∂μ)))

/-- Definitional unfolding of `avgInterferencePower`. -/
theorem avgInterferencePower_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Ncp Nfft Nsc Ld Lu : ℕ) (h : Ω → ℤ → ℂ) (i : ℕ) :
    avgInterferencePower μ Ncp Nfft Nsc Ld Lu h i =
      (∑ l ∈ (Finset.range Nsc).erase i, ∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) 0 l i‖ ^ 2 ∂μ) +
        (∑ l ∈ Finset.range Nsc,
          ((∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) (-1) l i‖ ^ 2 ∂μ) +
            (∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) 1 l i‖ ^ 2 ∂μ))) := by rfl

/-- Total average interference power $\mathrm{E}[I]$ expressed in terms of the phase-stripped ISI
channel coefficients $\tilde{\mathcal{H}}_{-1,l,i}$ (`prevIsiCoeff`) and
$\tilde{\mathcal{H}}_{1,l,i}$ (`nextIsiCoeff`) when $N_{\mathrm{sc}} \le N_{\mathrm{fft}}$,
$i < N_{\mathrm{fft}}$, and $L_d, L_u \le N_{\mathrm{fft}} - 1$ (Section IV.D, Eq. 57,
line 550):
$$\mathrm{E}[I] = \sum_{\substack{l=0 \\ l \ne i}}^{N_{\mathrm{sc}}-1}
\mathrm{E}[|\mathcal{H}_{0,l,i}|^2]
+ \sum_{l=0}^{N_{\mathrm{sc}}-1}
\left(\mathrm{E}[|\tilde{\mathcal{H}}_{-1,l,i}|^2]
+ \mathrm{E}[|\tilde{\mathcal{H}}_{1,l,i}|^2]\right).$$ -/
theorem avgInterferencePower_eq_prevIsiCoeff_nextIsiCoeff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {Ncp Nfft Nsc Ld Lu i : ℕ} (hNsc : Nsc ≤ Nfft) (hi : i < Nfft)
    (hLd : Ld ≤ Nfft - 1) (hLu : Lu ≤ Nfft - 1) (h : Ω → ℤ → ℂ) :
    avgInterferencePower μ Ncp Nfft Nsc Ld Lu h i =
      (∑ l ∈ (Finset.range Nsc).erase i, ∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) 0 l i‖ ^ 2 ∂μ) +
        (∑ l ∈ Finset.range Nsc,
          ((∫ ω, ‖prevIsiCoeff Ncp Nfft Lu (h ω) l i‖ ^ 2 ∂μ) +
            (∫ ω, ‖nextIsiCoeff Ncp Nfft Ld (h ω) l i‖ ^ 2 ∂μ))) := by
  rw [avgInterferencePower_def]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl_fft : l < Nfft := lt_of_lt_of_le (Finset.mem_range.mp hl) hNsc
  simp_rw [norm_channelCoeff_neg_one_eq hl_fft hi hLu, norm_channelCoeff_one_eq hl_fft hi hLd]

/-- Total average interference power $\mathrm{E}[I]$ is nonnegative. -/
theorem avgInterferencePower_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Ncp Nfft Nsc Ld Lu : ℕ) (h : Ω → ℤ → ℂ) (i : ℕ) :
    0 ≤ avgInterferencePower μ Ncp Nfft Nsc Ld Lu h i := by
  rw [avgInterferencePower_def]
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _))

/-- Simplified expression for the total average interference power $\mathrm{E}[I]$ under
$N_{\mathrm{sc}} \le N_{\mathrm{fft}}$, $i < N_{\mathrm{sc}}$, and
$L_d, L_u \le N_{\mathrm{fft}} - 1$ (Section IV.D, Eq. 59, lines 551–553, with lower summation
limit $-L_d$):
$$\mathrm{E}[I] = \sum_{m=-L_d}^{L_u} \left((1 - c[m])^2
+ \sum_{\substack{l=0 \\ l \ne i}}^{N_{\mathrm{sc}}-1} 2 |\tilde{c}_{l,i}[m]|^2\right) E_m.$$ -/
theorem avgInterferencePower_eq_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Ncp Nfft Nsc Ld Lu i : ℕ} (hNsc : Nsc ≤ Nfft) (hi : i < Nsc)
    (hLd : Ld ≤ Nfft - 1) (hLu : Lu ≤ Nfft - 1) {h : Ω → ℤ → ℂ}
    (h_uncorr : IsUncorrelatedChannelTaps μ (Finset.Icc (-(Ld : ℤ)) (Lu : ℤ)) h) :
    avgInterferencePower μ Ncp Nfft Nsc Ld Lu h i =
      ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
        ((1 - desiredWeight Ncp Nfft m) ^ 2 +
          ∑ l ∈ (Finset.range Nsc).erase i, 2 * ‖iciWeight Ncp Nfft l i m‖ ^ 2) *
          channelTapEnergy μ h m := by
  have hi_fft : i < Nfft := lt_of_lt_of_le hi hNsc
  have hN : 0 < Nfft := Nat.zero_lt_of_lt hi_fft
  rw [avgInterferencePower_def,
    ← Finset.add_sum_erase (Finset.range Nsc) _ (Finset.mem_range.mpr hi)]
  have h_isi_self :
      (∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) (-1) i i‖ ^ 2 ∂μ) +
        (∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) 1 i i‖ ^ 2 ∂μ) =
      ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
        (1 - desiredWeight Ncp Nfft m) ^ 2 * channelTapEnergy μ h m := by
    rw [integral_norm_channelCoeff_sq_eq Ncp Nfft Ld Lu h_uncorr (-1) i i,
      integral_norm_channelCoeff_sq_eq Ncp Nfft Ld Lu h_uncorr 1 i i, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [← add_mul, norm_isiWeight_neg_one_self_sq_add_one_self_sq hN i (by omega) (by omega)]
  have h_isi_ne :
      ∑ l ∈ (Finset.range Nsc).erase i,
          ((∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) (-1) l i‖ ^ 2 ∂μ) +
            (∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) 1 l i‖ ^ 2 ∂μ)) =
        ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
          (∑ l ∈ (Finset.range Nsc).erase i, ‖iciWeight Ncp Nfft l i m‖ ^ 2) *
            channelTapEnergy μ h m := by
    have hterm :
        ∀ l ∈ (Finset.range Nsc).erase i,
          (∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) (-1) l i‖ ^ 2 ∂μ) +
            (∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) 1 l i‖ ^ 2 ∂μ) =
          ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
            ‖iciWeight Ncp Nfft l i m‖ ^ 2 * channelTapEnergy μ h m := by
      intro l hl
      have hne : l ≠ i := (Finset.mem_erase.mp hl).1
      have hl_sc : l < Nsc := Finset.mem_range.mp (Finset.mem_of_mem_erase hl)
      have hl_fft : l < Nfft := lt_of_lt_of_le hl_sc hNsc
      rw [integral_norm_channelCoeff_sq_eq Ncp Nfft Ld Lu h_uncorr (-1) l i,
        integral_norm_channelCoeff_sq_eq Ncp Nfft Ld Lu h_uncorr 1 l i, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      rw [← add_mul,
        norm_isiWeight_neg_one_ne_sq_add_one_ne_sq hl_fft hi_fft hne (by omega) (by omega)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ by rw [Finset.sum_mul]
  have h_ici :
      ∑ l ∈ (Finset.range Nsc).erase i,
          ∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) 0 l i‖ ^ 2 ∂μ =
        ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
          (∑ l ∈ (Finset.range Nsc).erase i, ‖iciWeight Ncp Nfft l i m‖ ^ 2) *
            channelTapEnergy μ h m := by
    simp_rw [integral_norm_channelCoeff_zero_sq_eq Ncp Nfft Ld Lu h_uncorr]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ by rw [Finset.sum_mul]
  rw [h_isi_self, h_isi_ne, h_ici, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.mul_sum]
  ring

/-- Simplified expression for the total average interference power $\mathrm{E}[I]$ under full
subcarrier allocation $N_{\mathrm{sc}} = N_{\mathrm{fft}}$ (Section IV.D, Eq. 60, line 557, with
lower summation limit $-L_d$):
$$\mathrm{E}[I] = \sum_{m=-L_d}^{L_u} (1 - c[m]^2) E_m.$$ -/
theorem avgInterferencePower_full_subcarriers_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Ncp Nfft Ld Lu i : ℕ} (hi : i < Nfft)
    (hLd : Ld ≤ Nfft - 1) (hLu : Lu ≤ Nfft - 1) {h : Ω → ℤ → ℂ}
    (h_uncorr : IsUncorrelatedChannelTaps μ (Finset.Icc (-(Ld : ℤ)) (Lu : ℤ)) h) :
    avgInterferencePower μ Ncp Nfft Nfft Ld Lu h i =
      ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
        (1 - desiredWeight Ncp Nfft m ^ 2) * channelTapEnergy μ h m := by
  rw [avgInterferencePower_eq_sum (le_refl Nfft) hi hLd hLu h_uncorr]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.mul_sum, sum_erase_norm_iciWeight_sq_eq hi m]
  ring

/-! ### 5. Section III: Average-signal to average-interference-plus-noise ratio ($\Gamma_i$) -/

/-- The average-signal to average-interference-plus-noise ratio (aSaINR) $\Gamma_i$ on subcarrier
$i$ (Section III, Eq. 21, line 353):
$$\Gamma_i = \frac{\mathrm{E}[|\mathcal{H}_{0,i,i}|^2]}
{\sum_{\substack{l=0 \\ l \ne i}}^{N_{\mathrm{sc}}-1} \mathrm{E}[|\mathcal{H}_{0,l,i}|^2]
+ \sum_{l=0}^{N_{\mathrm{sc}}-1}
  \left(\mathrm{E}[|\mathcal{H}_{-1,l,i}|^2] + \mathrm{E}[|\mathcal{H}_{1,l,i}|^2]\right)
+ 1 / \mathrm{SNR}}.$$ -/
noncomputable def asainr {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Ncp Nfft Nsc Ld Lu : ℕ) (h : Ω → ℤ → ℂ) (snrVal : ℝ) (i : ℕ) : ℝ :=
  (∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) 0 i i‖ ^ 2 ∂μ) /
    (avgInterferencePower μ Ncp Nfft Nsc Ld Lu h i + 1 / snrVal)

/-- Definitional unfolding of `asainr`. -/
theorem asainr_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Ncp Nfft Nsc Ld Lu : ℕ) (h : Ω → ℤ → ℂ) (snrVal : ℝ) (i : ℕ) :
    asainr μ Ncp Nfft Nsc Ld Lu h snrVal i =
      (∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) 0 i i‖ ^ 2 ∂μ) /
        (avgInterferencePower μ Ncp Nfft Nsc Ld Lu h i + 1 / snrVal) := by rfl

/-- Expanded form of `asainr` directly matching Eq. (21) (lines 353–354). -/
theorem asainr_eq_expanded {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Ncp Nfft Nsc Ld Lu : ℕ) (h : Ω → ℤ → ℂ) (snrVal : ℝ) (i : ℕ) :
    asainr μ Ncp Nfft Nsc Ld Lu h snrVal i =
      (∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) 0 i i‖ ^ 2 ∂μ) /
        ((∑ l ∈ (Finset.range Nsc).erase i,
            ∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) 0 l i‖ ^ 2 ∂μ) +
          (∑ l ∈ Finset.range Nsc,
            ((∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) (-1) l i‖ ^ 2 ∂μ) +
              (∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) 1 l i‖ ^ 2 ∂μ))) +
          1 / snrVal) := by rfl

/-- Representation of `asainr` ($\Gamma_i$, Section III, Eq. 21, lines 353–354) in terms of the
phase-stripped ISI channel coefficients $\tilde{\mathcal{H}}_{-1,l,i}$ (`prevIsiCoeff`) and
$\tilde{\mathcal{H}}_{1,l,i}$ (`nextIsiCoeff`) when $N_{\mathrm{sc}} \le N_{\mathrm{fft}}$,
$i < N_{\mathrm{fft}}$, and $L_d, L_u \le N_{\mathrm{fft}} - 1$. -/
theorem asainr_eq_prevIsiCoeff_nextIsiCoeff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {Ncp Nfft Nsc Ld Lu i : ℕ} (hNsc : Nsc ≤ Nfft) (hi : i < Nfft)
    (hLd : Ld ≤ Nfft - 1) (hLu : Lu ≤ Nfft - 1) (h : Ω → ℤ → ℂ) (snrVal : ℝ) :
    asainr μ Ncp Nfft Nsc Ld Lu h snrVal i =
      (∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) 0 i i‖ ^ 2 ∂μ) /
        ((∑ l ∈ (Finset.range Nsc).erase i,
            ∫ ω, ‖channelCoeff Ncp Nfft Ld Lu (h ω) 0 l i‖ ^ 2 ∂μ) +
          (∑ l ∈ Finset.range Nsc,
            ((∫ ω, ‖prevIsiCoeff Ncp Nfft Lu (h ω) l i‖ ^ 2 ∂μ) +
              (∫ ω, ‖nextIsiCoeff Ncp Nfft Ld (h ω) l i‖ ^ 2 ∂μ))) +
          1 / snrVal) := by
  rw [asainr_def, avgInterferencePower_eq_prevIsiCoeff_nextIsiCoeff μ hNsc hi hLd hLu h]

/-- Nonnegativity of `asainr` for positive SNR (`0 < snrVal`). -/
theorem asainr_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Ncp Nfft Nsc Ld Lu : ℕ) (h : Ω → ℤ → ℂ) {snrVal : ℝ} (hsnr : 0 < snrVal) (i : ℕ) :
    0 ≤ asainr μ Ncp Nfft Nsc Ld Lu h snrVal i := by
  rw [asainr_def]
  refine div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (add_nonneg (avgInterferencePower_nonneg μ Ncp Nfft Nsc Ld Lu h i) (by positivity))

/-- Simplified expression for the aSaINR $\Gamma_i$ when $N_{\mathrm{sc}} \le N_{\mathrm{fft}}$,
$i < N_{\mathrm{sc}}$, and $L_d, L_u \le N_{\mathrm{fft}} - 1$ (Section III, Eq. 22,
lines 359–360, with lower summation limit $-L_d$):
$$\Gamma_i = \frac{\sum_{m=-L_d}^{L_u} c[m]^2 E_m}
{\sum_{m=-L_d}^{L_u} \left((1 - c[m])^2
+ \sum_{\substack{l=0 \\ l \ne i}}^{N_{\mathrm{sc}}-1} 2 |\tilde{c}_{l,i}[m]|^2\right) E_m
+ 1 / \mathrm{SNR}}.$$ -/
theorem asainr_eq_simplified {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Ncp Nfft Nsc Ld Lu i : ℕ} (hNsc : Nsc ≤ Nfft) (hi : i < Nsc)
    (hLd : Ld ≤ Nfft - 1) (hLu : Lu ≤ Nfft - 1) {h : Ω → ℤ → ℂ}
    (h_uncorr : IsUncorrelatedChannelTaps μ (Finset.Icc (-(Ld : ℤ)) (Lu : ℤ)) h) (snrVal : ℝ) :
    asainr μ Ncp Nfft Nsc Ld Lu h snrVal i =
      (∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
          desiredWeight Ncp Nfft m ^ 2 * channelTapEnergy μ h m) /
        ((∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
            ((1 - desiredWeight Ncp Nfft m) ^ 2 +
              ∑ l ∈ (Finset.range Nsc).erase i, 2 * ‖iciWeight Ncp Nfft l i m‖ ^ 2) *
              channelTapEnergy μ h m) +
          1 / snrVal) := by
  rw [asainr_def, integral_norm_channelCoeff_zero_self_sq_eq Ncp Nfft Ld Lu h_uncorr i,
    avgInterferencePower_eq_sum hNsc hi hLd hLu h_uncorr]

/-- Simplified expression for the aSaINR $\Gamma_i$ under full subcarrier allocation
$N_{\mathrm{sc}} = N_{\mathrm{fft}}$ with $i < N_{\mathrm{fft}}$ and
$L_d, L_u \le N_{\mathrm{fft}} - 1$ (Section III, Eq. 23, lines 364–365, with lower summation
limit $-L_d$):
$$\Gamma_i = \frac{\sum_{m=-L_d}^{L_u} c[m]^2 E_m}
{\sum_{m=-L_d}^{L_u} (1 - c[m]^2) E_m + 1 / \mathrm{SNR}}.$$ -/
theorem asainr_full_subcarriers_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Ncp Nfft Ld Lu i : ℕ} (hi : i < Nfft)
    (hLd : Ld ≤ Nfft - 1) (hLu : Lu ≤ Nfft - 1) {h : Ω → ℤ → ℂ}
    (h_uncorr : IsUncorrelatedChannelTaps μ (Finset.Icc (-(Ld : ℤ)) (Lu : ℤ)) h) (snrVal : ℝ) :
    asainr μ Ncp Nfft Nfft Ld Lu h snrVal i =
      (∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
          desiredWeight Ncp Nfft m ^ 2 * channelTapEnergy μ h m) /
        ((∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
            (1 - desiredWeight Ncp Nfft m ^ 2) * channelTapEnergy μ h m) +
          1 / snrVal) := by
  rw [asainr_def, integral_norm_channelCoeff_zero_self_sq_eq Ncp Nfft Ld Lu h_uncorr i,
    avgInterferencePower_full_subcarriers_eq hi hLd hLu h_uncorr]

/-! ### 6. Concrete non-causal OFDM channel witness and errata verification -/

/-- Concrete two-point measure $\mu = \delta_{\mathrm{true}} + \delta_{\mathrm{false}}$ on `Bool`
used to witness uncorrelated non-causal OFDM channel taps. -/
noncomputable def twoPointChannelMeasure : Measure Bool :=
  Measure.dirac true + Measure.dirac false

/-- Concrete non-causal channel impulse response $h : \mathrm{Bool} \to \mathbb{Z} \to \mathbb{C}$
supported on precursor tap $m = -1$ and postcursor tap $m = 2$, with orthogonal signs across the
two sample points:
$$h(\omega, -1) = 1, \qquad
h(\mathrm{true}, 2) = 1, \quad h(\mathrm{false}, 2) = -1, \qquad
h(\omega, m) = 0 \text{ for } m \notin \{-1, 2\}.$$ -/
def nonCausalSampleChannel (ω : Bool) (m : ℤ) : ℂ :=
  if m = -1 then 1
  else if m = 2 then (if ω then 1 else -1)
  else 0

/-- Every function on `Bool` is Bochner integrable with respect to `twoPointChannelMeasure`. -/
theorem integrable_twoPointChannelMeasure {E : Type*} [NormedAddCommGroup E] (f : Bool → E) :
    Integrable f twoPointChannelMeasure :=
  (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))

/-- Integration against `twoPointChannelMeasure` evaluates to the sum over `true` and `false`. -/
theorem integral_twoPointChannelMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ ω, f ω ∂twoPointChannelMeasure = f true + f false := by
  rw [twoPointChannelMeasure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]

/-- The concrete non-causal channel `nonCausalSampleChannel` satisfies
`IsUncorrelatedChannelTaps` on any finite tap set $s \subset \mathbb{Z}$. -/
theorem isUncorrelatedChannelTaps_nonCausalSampleChannel (s : Finset ℤ) :
    IsUncorrelatedChannelTaps twoPointChannelMeasure s nonCausalSampleChannel := by
  refine ⟨fun m _ m' _ ↦ integrable_twoPointChannelMeasure _, fun m _ m' _ hne ↦ ?_⟩
  rw [integral_twoPointChannelMeasure]
  unfold nonCausalSampleChannel
  split_ifs <;> simp_all

/-- Tap energy of `nonCausalSampleChannel` under `twoPointChannelMeasure`:
$E_{-1} = 2$, $E_2 = 2$, and $E_m = 0$ for $m \notin \{-1, 2\}$. -/
theorem channelTapEnergy_nonCausalSampleChannel (m : ℤ) :
    channelTapEnergy twoPointChannelMeasure nonCausalSampleChannel m =
      if m = -1 then 2 else if m = 2 then 2 else 0 := by
  rw [channelTapEnergy_def, integral_twoPointChannelMeasure]
  unfold nonCausalSampleChannel
  split_ifs <;> norm_num

/-- **Counterexample for Section IV.D, Eq. (56) (line 543)**:
On a genuine non-causal insufficient-CP 4-subcarrier OFDM channel
($N_{\mathrm{cp}} = 1, N_{\mathrm{fft}} = 4, L_d = 1, L_u = 2, i = 1$) satisfying
$L_d, L_u \le N_{\mathrm{fft}} - 1$ and `IsUncorrelatedChannelTaps`, the literal printed formula
$\sum_{m=L_d}^0 (1 - c[m])^2 E_m$ (with positive lower limit $m = L_d = 1$) evaluates to $0$
because the interval $[1, 0]$ is empty, whereas the true expected next-block ISI power
$\mathrm{E}[|\mathcal{H}_{1,1,1}|^2]$ is $1/8 \ne 0$. -/
theorem exists_integral_channelCoeff_one_ne_literal_pos_ld_bound :
    IsUncorrelatedChannelTaps twoPointChannelMeasure (Finset.Icc (-((1 : ℕ) : ℤ)) ((2 : ℕ) : ℤ))
        nonCausalSampleChannel ∧
      ∫ ω, ‖channelCoeff 1 4 1 2 (nonCausalSampleChannel ω) 1 1 1‖ ^ 2
          ∂twoPointChannelMeasure ≠
        ∑ m ∈ Finset.Icc ((1 : ℕ) : ℤ) (0 : ℤ),
          (1 - desiredWeight 1 4 m) ^ 2 *
            channelTapEnergy twoPointChannelMeasure nonCausalSampleChannel m := by
  have huncorr :=
    isUncorrelatedChannelTaps_nonCausalSampleChannel (Finset.Icc (-((1 : ℕ) : ℤ)) ((2 : ℕ) : ℤ))
  refine ⟨huncorr, ?_⟩
  rw [integral_norm_channelCoeff_one_self_sq_eq (by decide) (by decide) huncorr 1]
  have hIcc_neg : Finset.Icc (-((1 : ℕ) : ℤ)) (0 : ℤ) = {-1, 0} := by decide
  have hIcc_pos : Finset.Icc ((1 : ℕ) : ℤ) (0 : ℤ) = ∅ := by decide
  rw [hIcc_neg, hIcc_pos, Finset.sum_empty,
    Finset.sum_pair (by decide : (-1 : ℤ) ≠ 0),
    channelTapEnergy_nonCausalSampleChannel (-1),
    channelTapEnergy_nonCausalSampleChannel 0,
    desiredWeight_of_neg_nfft_le_nonpos (by decide : -(4 : ℤ) ≤ -1) (by decide : (-1 : ℤ) ≤ 0)]
  norm_num

/-- **Counterexample for Section III, Eqs. (22)–(23) (lines 359–365)**:
On the same non-causal insufficient-CP 4-subcarrier OFDM channel
($N_{\mathrm{cp}} = 1, N_{\mathrm{fft}} = N_{\mathrm{sc}} = 4, L_d = 1, L_u = 2, i = 1,
\mathrm{SNR} = 1$), the true aSaINR $\Gamma_1 = 9/11$ disagrees with the literal printed formula
using lower summation limit $m = L_d = 1$ (which evaluates to $3/5$). -/
theorem exists_asainr_ne_literal_pos_ld_bound :
    IsUncorrelatedChannelTaps twoPointChannelMeasure (Finset.Icc (-((1 : ℕ) : ℤ)) ((2 : ℕ) : ℤ))
        nonCausalSampleChannel ∧
      asainr twoPointChannelMeasure 1 4 4 1 2 nonCausalSampleChannel 1 1 ≠
        (∑ m ∈ Finset.Icc ((1 : ℕ) : ℤ) ((2 : ℕ) : ℤ),
            desiredWeight 1 4 m ^ 2 *
              channelTapEnergy twoPointChannelMeasure nonCausalSampleChannel m) /
          ((∑ m ∈ Finset.Icc ((1 : ℕ) : ℤ) ((2 : ℕ) : ℤ),
              (1 - desiredWeight 1 4 m ^ 2) *
                channelTapEnergy twoPointChannelMeasure nonCausalSampleChannel m) +
            1 / (1 : ℝ)) := by
  have huncorr :=
    isUncorrelatedChannelTaps_nonCausalSampleChannel (Finset.Icc (-((1 : ℕ) : ℤ)) ((2 : ℕ) : ℤ))
  refine ⟨huncorr, ?_⟩
  rw [asainr_full_subcarriers_eq (by decide) (by decide) (by decide) huncorr 1]
  have hIcc_full : Finset.Icc (-((1 : ℕ) : ℤ)) ((2 : ℕ) : ℤ) = {-1, 0, 1, 2} := by decide
  have hIcc_pos : Finset.Icc ((1 : ℕ) : ℤ) ((2 : ℕ) : ℤ) = {1, 2} := by decide
  rw [hIcc_full, hIcc_pos]
  simp only [Finset.mem_insert, Finset.mem_singleton,
    show (-1 : ℤ) ≠ 0 ∧ (-1 : ℤ) ≠ 1 ∧ (-1 : ℤ) ≠ 2 by decide,
    show (0 : ℤ) ≠ 1 ∧ (0 : ℤ) ≠ 2 by decide,
    show (1 : ℤ) ≠ 2 by decide,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  rw [channelTapEnergy_nonCausalSampleChannel (-1),
    channelTapEnergy_nonCausalSampleChannel 0,
    channelTapEnergy_nonCausalSampleChannel 1,
    channelTapEnergy_nonCausalSampleChannel 2,
    desiredWeight_of_neg_nfft_le_nonpos (by decide : -(4 : ℤ) ≤ -1) (by decide : (-1 : ℤ) ≤ 0),
    desiredWeight_of_ncp_le_add_nfft (by decide : (1 : ℤ) ≤ 2)
      (by decide : (2 : ℤ) ≤ (1 : ℤ) + (4 : ℤ))]
  norm_num

end Papers.arxiv_2101_09601
end
