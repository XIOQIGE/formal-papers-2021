module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Renaud-Alexandre Pitaval, "A note on simplified SINR expressions for OFDM with insufficient CP",
arXiv:2101.09601 (v1), https://arxiv.org/abs/2101.09601. Original paper copyright (c) 2021
Renaud-Alexandre Pitaval, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2101_09601.Transmission

/-!
# Simplified OFDM Channel Coefficients and Weight Functions

This module formalizes Section II.A ("Simplified channel coefficients", lines 245–283) and
Section IV.A–B ("Simplification of $\mathcal{H}_{0,l,i}$" and
"Simplification of $\mathcal{H}_{b,l,i}$, $b \ne 0$", lines 372–474) of Renaud-Alexandre Pitaval,
*A note on simplified SINR expressions for OFDM with insufficient CP* (`arXiv:2101.09601v1`).

Each composite OFDM channel component $\mathcal{H}_{b,l,i}$ after FFT demodulation is expressed as
a single weighted discrete Fourier transform sum over the channel impulse response taps
$m \in [-L_d, L_u]$:
- Desired-signal weight function `desiredWeight` ($c[m]$) and its 4-branch piecewise linear closed
  form `desiredWeightClosedForm`, giving
  $\mathcal{H}_{0,i,i} = \sum_{m=-L_d}^{L_u} c[m] h[m] e^{-j 2\pi i m / N_{\mathrm{fft}}}$.
- Inter-carrier interference (ICI) weight function `iciWeight` ($\tilde{c}_{l,i}[m]$), the
  integer-interval geometric series formula `sum_Icc_zpow_eq`, restricted sub-interval sum
  representations, and the 4-branch geometric closed form `iciWeightClosedForm` for distinct
  subcarriers $l \ne i$, giving
  $\mathcal{H}_{0,l,i} = \sum_{m=-L_d}^{L_u} \tilde{c}_{l,i}[m] h[m]
  e^{-j 2\pi l m / N_{\mathrm{fft}}}$.
- Inter-symbol interference (ISI) weight function `isiWeight` ($a_{b,l,i}[m]$), its shift
  reductions to $c[m + b(N_{\mathrm{fft}} + N_{\mathrm{cp}})]$ for $l = i$ and
  $\tilde{c}_{l,i}[m + b(N_{\mathrm{fft}} + N_{\mathrm{cp}})]$ for $l \ne i$, the explicit
  4-branch shifted piecewise closed forms `isiWeightSelfClosedForm` and `isiWeightIciClosedForm`,
  and the single-sum representation
  $\mathcal{H}_{b,l,i} = \sum_{m=-L_d}^{L_u} a_{b,l,i}[m] h[m]
  e^{-j 2\pi l m / N_{\mathrm{fft}}}$.

## Main declarations

- `Papers.arxiv_2101_09601.desiredWeight`: desired-signal tap weight
  $c[m] = \frac{1}{N_{\mathrm{fft}}} \sum_{k=0}^{N_{\mathrm{fft}}-1} \mathrm{rect}(k - m)$.
- `Papers.arxiv_2101_09601.desiredWeightClosedForm`: 4-branch piecewise closed form for $c[m]$.
- `Papers.arxiv_2101_09601.desiredWeight_eq_closedForm`: equivalence between `desiredWeight` and
  `desiredWeightClosedForm` for $0 < N_{\mathrm{fft}}$.
- `Papers.arxiv_2101_09601.channelCoeff_zero_self_eq_sum_desiredWeight`: single-sum formula for the
  desired channel coefficient $\mathcal{H}_{0,i,i}$.
- `Papers.arxiv_2101_09601.iciWeight`: ICI tap weight
  $\tilde{c}_{l,i}[m] = \frac{1}{N_{\mathrm{fft}}} \sum_{k=0}^{N_{\mathrm{fft}}-1}
  e^{j 2\pi k(l - i) / N_{\mathrm{fft}}} \mathrm{rect}(k - m)$.
- `Papers.arxiv_2101_09601.sum_Icc_zpow_eq`: finite geometric series formula on integer intervals
  $\sum_{k=b}^a r^k = (r^b - r^{a+1}) / (1 - r)$.
- `Papers.arxiv_2101_09601.iciWeightClosedForm`: 4-branch piecewise closed form for
  $\tilde{c}_{l,i}[m]$.
- `Papers.arxiv_2101_09601.iciWeight_eq_closedForm`: equivalence between `iciWeight` and
  `iciWeightClosedForm` for distinct subcarriers $l \ne i$ with $l, i < N_{\mathrm{fft}}$.
- `Papers.arxiv_2101_09601.channelCoeff_zero_eq_sum_iciWeight`: single-sum formula for the ICI
  channel coefficient $\mathcal{H}_{0,l,i}$.
- `Papers.arxiv_2101_09601.isiWeight`: ISI tap weight $a_{b,l,i}[m]$.
- `Papers.arxiv_2101_09601.channelCoeff_eq_sum_isiWeight`: single-sum formula for the general
  channel coefficient $\mathcal{H}_{b,l,i}$.
- `Papers.arxiv_2101_09601.isiWeight_self_eq_desiredWeight`: shift reduction of $a_{b,i,i}[m]$ to
  $e^{-j 2\pi b i N_{\mathrm{cp}} / N_{\mathrm{fft}}} c[m + b(N_{\mathrm{fft}} + N_{\mathrm{cp}})]$.
- `Papers.arxiv_2101_09601.isiWeight_eq_iciWeight`: shift reduction of $a_{b,l,i}[m]$ to
  $e^{-j 2\pi b l N_{\mathrm{cp}} / N_{\mathrm{fft}}}
  \tilde{c}_{l,i}[m + b(N_{\mathrm{fft}} + N_{\mathrm{cp}})]$.
- `Papers.arxiv_2101_09601.isiWeightSelfClosedForm`: explicit 4-branch shifted closed form for
  $a_{b,i,i}[m]$.
- `Papers.arxiv_2101_09601.isiWeight_self_eq_closedForm`: equivalence between `isiWeight` at $l = i$
  and `isiWeightSelfClosedForm`.
- `Papers.arxiv_2101_09601.isiWeightIciClosedForm`: explicit 4-branch shifted closed form for
  $a_{b,l,i}[m]$ ($l \ne i$).
- `Papers.arxiv_2101_09601.isiWeight_eq_iciClosedForm`: equivalence between `isiWeight` and
  `isiWeightIciClosedForm` for distinct subcarriers $l \ne i$.

## Source correspondence

- Abstract (lines 112, 114, 124–133), Section II.A, Eqs. (8), (11) (lines 251, 263–267), and
  Section IV.A.1, Eqs. (24)–(28) (lines 377–392): `desiredWeight`, `desiredWeightClosedForm`,
  `desiredWeight_of_neg_nfft_le_nonpos`, `desiredWeight_of_nonneg_le_ncp`,
  `desiredWeight_of_ncp_le_add_nfft`, `desiredWeight_of_lt_neg_nfft`,
  `desiredWeight_of_add_nfft_lt`, `desiredWeight_eq_closedForm`,
  `channelCoeff_zero_self_eq_sum_desiredWeight`.
- Section II.A, Eqs. (9), (12) (lines 255, 271–275) and Section IV.A.2, Eqs. (29)–(35)
  (lines 400–425): `iciWeight`, `iciWeight_self`, `sum_Icc_zpow_eq`,
  `iciWeight_eq_sum_Icc_of_neg_nfft_le_nonpos`, `iciWeight_eq_sum_range_of_nonneg_le_ncp`,
  `iciWeight_eq_sum_Icc_of_ncp_le_add_nfft`, `iciWeightClosedForm`,
  `iciWeight_of_neg_nfft_le_nonpos`, `iciWeight_of_nonneg_le_ncp`,
  `iciWeight_of_ncp_le_add_nfft`, `iciWeight_of_lt_neg_nfft`, `iciWeight_of_add_nfft_lt`,
  `iciWeight_eq_closedForm`, `channelCoeff_zero_eq_sum_iciWeight`.
- Section II.A, Eqs. (10), (13) (lines 259, 279–282) and Section IV.B, Eqs. (36)–(44)
  (lines 432–473): `isiWeight`, `isiWeight_zero_self`, `isiWeight_zero`,
  `channelCoeff_eq_sum_isiWeight`, `isiWeight_self_eq_desiredWeight`, `isiWeight_eq_iciWeight`,
  `isiWeight_eq_ite`, `isiWeightSelfClosedForm`, `isiWeight_self_eq_closedForm`,
  `isiWeightIciClosedForm`, `isiWeight_eq_iciClosedForm`.

## Formalization notes

- In Section II.A, Eq. (13) (line 279), the left-hand side is written $a_{b,i,i}[m]$ for a two-case
  branch over $l = i$ and $l \ne i$; as shown in Eq. (10) (line 259) and Section IV.B, Eqs. (38),
  (40), and (43) (lines 438, 444–445, 463–464), the general notation on the left-hand side of
  Eq. (13) is $a_{b,l,i}[m]$ (`isiWeight_eq_ite`).
- In Section IV.B, Eq. (36) (line 433), the prefactor in the intermediate display is printed as
  $e^{j 2\pi l N_{\mathrm{cp}} / N_{\mathrm{fft}}} / N_{\mathrm{fft}}$ (the $b = -1$ special case),
  whereas the general block-$b$ prefactor defined immediately below in Eq. (38) (line 438) and
  derived from Eq. (6) (line 222) is
  $e^{-j 2\pi b l N_{\mathrm{cp}} / N_{\mathrm{fft}}} / N_{\mathrm{fft}}$
  (`channelCoeff_eq_sum_isiWeight`, `isiWeight`).
-/

public section

namespace Papers.arxiv_2101_09601

open Complex
open scoped BigOperators

/-! ### 1. Finite interval reindexing helper -/

/-- Reindexing a finite sum over `k ∈ Finset.range Nfft` to the integer interval
`k ∈ Finset.Icc 0 (Nfft - 1)`. -/
theorem sum_range_eq_sum_Icc {α : Type*} [AddCommMonoid α] (Nfft : ℕ) (f : ℤ → α) :
    ∑ k ∈ Finset.range Nfft, f (k : ℤ) =
      ∑ k ∈ Finset.Icc (0 : ℤ) ((Nfft : ℤ) - 1), f k := by
  refine Finset.sum_bij (fun (k : ℕ) _ ↦ (k : ℤ)) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro k₁ _ k₂ _ h
    exact Int.ofNat.inj h
  · intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨k.toNat, ?_, Int.toNat_of_nonneg hk.1⟩
    rw [Finset.mem_range]
    omega
  · intros; rfl

/-! ### 2. Desired-signal weight function $c[m]$ -/

/-- The desired-signal channel tap weight function
$c[m] = \frac{1}{N_{\mathrm{fft}}} \sum_{k=0}^{N_{\mathrm{fft}}-1} \mathrm{rect}(k - m)$. -/
noncomputable def desiredWeight (Ncp Nfft : ℕ) (m : ℤ) : ℝ :=
  (1 / (Nfft : ℝ)) * ∑ k ∈ Finset.range Nfft, rect Ncp Nfft ((k : ℤ) - m)

/-- Definitional unfolding of `desiredWeight`. -/
theorem desiredWeight_def (Ncp Nfft : ℕ) (m : ℤ) :
    desiredWeight Ncp Nfft m =
      (1 / (Nfft : ℝ)) * ∑ k ∈ Finset.range Nfft, rect Ncp Nfft ((k : ℤ) - m) := by rfl

/-- The 4-branch piecewise linear closed-form expression for the desired-signal weight function
$c[m]$ (Eqs. 11 and 28):
$$c[m] = \begin{cases}
\frac{N_{\mathrm{fft}} + m}{N_{\mathrm{fft}}} & -N_{\mathrm{fft}} \le m \le 0, \\
1 & 0 \le m \le N_{\mathrm{cp}}, \\
\frac{N_{\mathrm{fft}} - (m - N_{\mathrm{cp}})}{N_{\mathrm{fft}}} &
  N_{\mathrm{cp}} \le m \le N_{\mathrm{cp}} + N_{\mathrm{fft}}, \\
0 & \text{otherwise}.
\end{cases}$$ -/
noncomputable def desiredWeightClosedForm (Ncp Nfft : ℕ) (m : ℤ) : ℝ :=
  if -(Nfft : ℤ) ≤ m ∧ m ≤ 0 then
    ((Nfft : ℝ) + (m : ℝ)) / (Nfft : ℝ)
  else if 0 ≤ m ∧ m ≤ (Ncp : ℤ) then
    1
  else if (Ncp : ℤ) ≤ m ∧ m ≤ (Ncp : ℤ) + (Nfft : ℤ) then
    ((Nfft : ℝ) - ((m : ℝ) - (Ncp : ℝ))) / (Nfft : ℝ)
  else
    0

/-- Definitional unfolding of `desiredWeightClosedForm`. -/
theorem desiredWeightClosedForm_def (Ncp Nfft : ℕ) (m : ℤ) :
    desiredWeightClosedForm Ncp Nfft m =
      if -(Nfft : ℤ) ≤ m ∧ m ≤ 0 then
        ((Nfft : ℝ) + (m : ℝ)) / (Nfft : ℝ)
      else if 0 ≤ m ∧ m ≤ (Ncp : ℤ) then
        1
      else if (Ncp : ℤ) ≤ m ∧ m ≤ (Ncp : ℤ) + (Nfft : ℤ) then
        ((Nfft : ℝ) - ((m : ℝ) - (Ncp : ℝ))) / (Nfft : ℝ)
      else
        0 := by rfl

/-- For $-N_{\mathrm{fft}} \le m \le 0$, the desired-signal weight evaluates to
$c[m] = (N_{\mathrm{fft}} + m) / N_{\mathrm{fft}}$. -/
theorem desiredWeight_of_neg_nfft_le_nonpos {Ncp Nfft : ℕ} {m : ℤ}
    (h₁ : -(Nfft : ℤ) ≤ m) (h₂ : m ≤ 0) :
    desiredWeight Ncp Nfft m = ((Nfft : ℝ) + (m : ℝ)) / (Nfft : ℝ) := by
  rw [desiredWeight_def, sum_range_eq_sum_Icc Nfft (fun k ↦ rect Ncp Nfft (k - m))]
  have hsub :
      ∑ k ∈ Finset.Icc (0 : ℤ) ((Nfft : ℤ) - 1), rect Ncp Nfft (k - m) =
        ∑ k ∈ Finset.Icc (0 : ℤ) ((Nfft : ℤ) - 1 + m), rect Ncp Nfft (k - m) := by
    symm
    refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)
    · rw [Finset.mem_Icc] at hk ⊢; omega
    · rw [Finset.mem_Icc] at hk hnot
      exact rect_of_nfft_sub_one_lt (by omega)
  have hones :
      ∑ k ∈ Finset.Icc (0 : ℤ) ((Nfft : ℤ) - 1 + m), rect Ncp Nfft (k - m) =
        ∑ _k ∈ Finset.Icc (0 : ℤ) ((Nfft : ℤ) - 1 + m), (1 : ℝ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    exact rect_of_mem (by omega) (by omega)
  rw [hsub, hones, Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
  have hcard : (((Nfft : ℤ) - 1 + m + 1 - 0).toNat : ℝ) = (Nfft : ℝ) + (m : ℝ) := by
    have hnn : 0 ≤ (Nfft : ℤ) - 1 + m + 1 - 0 := by omega
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
    push_cast; ring
  rw [hcard, one_div_mul_eq_div]

/-- For $0 < N_{\mathrm{fft}}$ and $0 \le m \le N_{\mathrm{cp}}$, the desired-signal weight
evaluates to $c[m] = 1$. -/
theorem desiredWeight_of_nonneg_le_ncp {Ncp Nfft : ℕ} (hN : 0 < Nfft) {m : ℤ}
    (h₁ : 0 ≤ m) (h₂ : m ≤ (Ncp : ℤ)) :
    desiredWeight Ncp Nfft m = 1 := by
  rw [desiredWeight_def]
  have hones :
      ∑ k ∈ Finset.range Nfft, rect Ncp Nfft ((k : ℤ) - m) =
        ∑ _k ∈ Finset.range Nfft, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    exact rect_of_mem (by omega) (by omega)
  rw [hones, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr hN.ne')]

/-- For $N_{\mathrm{cp}} \le m \le N_{\mathrm{cp}} + N_{\mathrm{fft}}$, the desired-signal weight
evaluates to $c[m] = (N_{\mathrm{fft}} - (m - N_{\mathrm{cp}})) / N_{\mathrm{fft}}$. -/
theorem desiredWeight_of_ncp_le_add_nfft {Ncp Nfft : ℕ} {m : ℤ}
    (h₁ : (Ncp : ℤ) ≤ m) (h₂ : m ≤ (Ncp : ℤ) + (Nfft : ℤ)) :
    desiredWeight Ncp Nfft m = ((Nfft : ℝ) - ((m : ℝ) - (Ncp : ℝ))) / (Nfft : ℝ) := by
  rw [desiredWeight_def, sum_range_eq_sum_Icc Nfft (fun k ↦ rect Ncp Nfft (k - m))]
  have hsub :
      ∑ k ∈ Finset.Icc (0 : ℤ) ((Nfft : ℤ) - 1), rect Ncp Nfft (k - m) =
        ∑ k ∈ Finset.Icc (-((Ncp : ℤ) - m)) ((Nfft : ℤ) - 1), rect Ncp Nfft (k - m) := by
    symm
    refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)
    · rw [Finset.mem_Icc] at hk ⊢; omega
    · rw [Finset.mem_Icc] at hk hnot
      exact rect_of_lt_neg_ncp (by omega)
  have hones :
      ∑ k ∈ Finset.Icc (-((Ncp : ℤ) - m)) ((Nfft : ℤ) - 1), rect Ncp Nfft (k - m) =
        ∑ _k ∈ Finset.Icc (-((Ncp : ℤ) - m)) ((Nfft : ℤ) - 1), (1 : ℝ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    exact rect_of_mem (by omega) (by omega)
  rw [hsub, hones, Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
  have hcard : (((Nfft : ℤ) - 1 + 1 - -((Ncp : ℤ) - m)).toNat : ℝ) =
      (Nfft : ℝ) - ((m : ℝ) - (Ncp : ℝ)) := by
    have hnn : 0 ≤ (Nfft : ℤ) - 1 + 1 - -((Ncp : ℤ) - m) := by omega
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
    push_cast; ring
  rw [hcard, one_div_mul_eq_div]

/-- For $m < -N_{\mathrm{fft}}$, the desired-signal weight vanishes ($c[m] = 0$). -/
theorem desiredWeight_of_lt_neg_nfft {Ncp Nfft : ℕ} {m : ℤ} (h : m < -(Nfft : ℤ)) :
    desiredWeight Ncp Nfft m = 0 := by
  rw [desiredWeight_def]
  suffices hsum : ∑ k ∈ Finset.range Nfft, rect Ncp Nfft ((k : ℤ) - m) = 0 by
    rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  exact rect_of_nfft_sub_one_lt (by omega)

/-- For $N_{\mathrm{cp}} + N_{\mathrm{fft}} < m$, the desired-signal weight vanishes
($c[m] = 0$). -/
theorem desiredWeight_of_add_nfft_lt {Ncp Nfft : ℕ} {m : ℤ}
    (h : (Ncp : ℤ) + (Nfft : ℤ) < m) :
    desiredWeight Ncp Nfft m = 0 := by
  rw [desiredWeight_def]
  suffices hsum : ∑ k ∈ Finset.range Nfft, rect Ncp Nfft ((k : ℤ) - m) = 0 by
    rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  exact rect_of_lt_neg_ncp (by omega)

/-- For $0 < N_{\mathrm{fft}}$, `desiredWeight` agrees everywhere with its 4-branch closed form
`desiredWeightClosedForm`. -/
theorem desiredWeight_eq_closedForm {Ncp Nfft : ℕ} (hN : 0 < Nfft) (m : ℤ) :
    desiredWeight Ncp Nfft m = desiredWeightClosedForm Ncp Nfft m := by
  rw [desiredWeightClosedForm_def]
  split_ifs with h1 h2 h3
  · exact desiredWeight_of_neg_nfft_le_nonpos h1.1 h1.2
  · exact desiredWeight_of_nonneg_le_ncp hN h2.1 h2.2
  · exact desiredWeight_of_ncp_le_add_nfft h3.1 h3.2
  · rcases (by omega : m < -(Nfft : ℤ) ∨ (Ncp : ℤ) + (Nfft : ℤ) < m) with hlt | hgt
    · exact desiredWeight_of_lt_neg_nfft hlt
    · exact desiredWeight_of_add_nfft_lt hgt

/-- The desired-signal weight $c[m]$ is nonnegative for all $m \in \mathbb{Z}$. -/
theorem desiredWeight_nonneg (Ncp Nfft : ℕ) (m : ℤ) :
    0 ≤ desiredWeight Ncp Nfft m := by
  rw [desiredWeight_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ rect_nonneg Ncp Nfft _)

/-- The desired-signal weight $c[m]$ is at most $1$ for all $m \in \mathbb{Z}$. -/
theorem desiredWeight_le_one (Ncp Nfft : ℕ) (m : ℤ) :
    desiredWeight Ncp Nfft m ≤ 1 := by
  rcases Nat.eq_zero_or_pos Nfft with rfl | hN
  · simp [desiredWeight_def]
  · rw [desiredWeight_def]
    have hsum : ∑ k ∈ Finset.range Nfft, rect Ncp Nfft ((k : ℤ) - m) ≤ (Nfft : ℝ) := by
      calc
        ∑ k ∈ Finset.range Nfft, rect Ncp Nfft ((k : ℤ) - m) ≤
            ∑ _k ∈ Finset.range Nfft, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ rect_le_one Ncp Nfft _
        _ = (Nfft : ℝ) := by simp
    calc
      (1 / (Nfft : ℝ)) * ∑ k ∈ Finset.range Nfft, rect Ncp Nfft ((k : ℤ) - m) ≤
          (1 / (Nfft : ℝ)) * (Nfft : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := one_div_mul_cancel (Nat.cast_ne_zero.mpr hN.ne')

/-- Single-sum representation of the desired signal channel coefficient $\mathcal{H}_{0,i,i}$
(Eqs. 8 and 26):
$$\mathcal{H}_{0,i,i} = \sum_{m=-L_d}^{L_u} c[m] h[m] e^{-j 2\pi i m / N_{\mathrm{fft}}}.$$ -/
theorem channelCoeff_zero_self_eq_sum_desiredWeight (Ncp Nfft Ld Lu : ℕ) (h : ℤ → ℂ) (i : ℕ) :
    channelCoeff Ncp Nfft Ld Lu h 0 i i =
      ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
        (desiredWeight Ncp Nfft m : ℂ) * h m * fourierExp Nfft (-((i : ℤ) * m)) := by
  rw [channelCoeff_zero_self_eq_sum_Icc]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [desiredWeight_def]
  push_cast
  ring

/-! ### 3. ICI weight function $\tilde{c}_{l,i}[m]$ and geometric series -/

/-- The inter-carrier interference (ICI) channel tap weight function
$\tilde{c}_{l,i}[m] = \frac{1}{N_{\mathrm{fft}}} \sum_{k=0}^{N_{\mathrm{fft}}-1}
e^{j 2\pi k(l - i) / N_{\mathrm{fft}}} \mathrm{rect}[k - m]$. -/
noncomputable def iciWeight (Ncp Nfft : ℕ) (l i : ℕ) (m : ℤ) : ℂ :=
  (1 / (Nfft : ℂ)) *
    ∑ k ∈ Finset.range Nfft,
      fourierExp Nfft ((k : ℤ) * ((l : ℤ) - (i : ℤ))) * (rect Ncp Nfft ((k : ℤ) - m) : ℂ)

/-- Definitional unfolding of `iciWeight`. -/
theorem iciWeight_def (Ncp Nfft : ℕ) (l i : ℕ) (m : ℤ) :
    iciWeight Ncp Nfft l i m =
      (1 / (Nfft : ℂ)) *
        ∑ k ∈ Finset.range Nfft,
          fourierExp Nfft ((k : ℤ) * ((l : ℤ) - (i : ℤ))) *
            (rect Ncp Nfft ((k : ℤ) - m) : ℂ) := by rfl

/-- When $l = i$, the ICI weight function $\tilde{c}_{i,i}[m]$ coincides with the desired-signal
weight function $c[m]$. -/
theorem iciWeight_self (Ncp Nfft : ℕ) (i : ℕ) (m : ℤ) :
    iciWeight Ncp Nfft i i m = (desiredWeight Ncp Nfft m : ℂ) := by
  rw [iciWeight_def, desiredWeight_def]
  push_cast
  simp

/-- Finite geometric series formula over an integer interval $[b, a]$ (Eq. 34):
$$\sum_{k=b}^a r^k = \frac{r^b - r^{a+1}}{1 - r}$$
for $b \le a + 1$, $r \ne 0$, and $r \ne 1$. -/
theorem sum_Icc_zpow_eq {a b : ℤ} (hba : b ≤ a + 1) {r : ℂ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    ∑ k ∈ Finset.Icc b a, r ^ k = (r ^ b - r ^ (a + 1)) / (1 - r) := by
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.symm
  rw [eq_div_iff h1r]
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hba)
  have ha : a = b + (n : ℤ) - 1 := by omega
  subst ha
  induction n with
  | zero =>
    have hempty : Finset.Icc b (b + ((0 : ℕ) : ℤ) - 1) = ∅ :=
      Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty, zero_mul]
    simp
  | succ n ih =>
    have hmem : b + (n : ℤ) ∈ Finset.Icc b (b + ((n + 1 : ℕ) : ℤ) - 1) := by
      rw [Finset.mem_Icc]; omega
    have herase :
        (Finset.Icc b (b + ((n + 1 : ℕ) : ℤ) - 1)).erase (b + (n : ℤ)) =
          Finset.Icc b (b + (n : ℤ) - 1) := by
      ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [← Finset.add_sum_erase _ _ hmem, herase, add_mul, ih (by omega) (by omega)]
    have htop : b + ((n + 1 : ℕ) : ℤ) - 1 + 1 = b + (n : ℤ) + 1 := by omega
    have hmid : b + (n : ℤ) - 1 + 1 = b + (n : ℤ) := by ring
    rw [htop, hmid]
    have hzpow : r ^ (b + (n : ℤ)) * r = r ^ (b + (n : ℤ) + 1) := by
      rw [← zpow_add_one₀ hr0]
    linear_combination -hzpow

/-- Sub-interval restricted sum representation of $\tilde{c}_{l,i}[m]$ for
$-N_{\mathrm{fft}} \le m \le 0$ (Eq. 33, first branch):
$$\tilde{c}_{l,i}[m] = \frac{1}{N_{\mathrm{fft}}} \sum_{k=0}^{N_{\mathrm{fft}}-1+m}
e^{j 2\pi k(l - i) / N_{\mathrm{fft}}}.$$ -/
theorem iciWeight_eq_sum_Icc_of_neg_nfft_le_nonpos {Ncp Nfft : ℕ} (l i : ℕ) {m : ℤ}
    (h₁ : -(Nfft : ℤ) ≤ m) (h₂ : m ≤ 0) :
    iciWeight Ncp Nfft l i m =
      (1 / (Nfft : ℂ)) *
        ∑ k ∈ Finset.Icc (0 : ℤ) ((Nfft : ℤ) - 1 + m),
          fourierExp Nfft (k * ((l : ℤ) - (i : ℤ))) := by
  rw [iciWeight_def,
    sum_range_eq_sum_Icc Nfft
      (fun k ↦ fourierExp Nfft (k * ((l : ℤ) - (i : ℤ))) * (rect Ncp Nfft (k - m) : ℂ))]
  congr 1
  have hpart :
      Finset.Icc (0 : ℤ) ((Nfft : ℤ) - 1) =
        Finset.Icc (0 : ℤ) ((Nfft : ℤ) - 1 + m) ∪
          Finset.Icc ((Nfft : ℤ) + m) ((Nfft : ℤ) - 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj :
      Disjoint (Finset.Icc (0 : ℤ) ((Nfft : ℤ) - 1 + m))
        (Finset.Icc ((Nfft : ℤ) + m) ((Nfft : ℤ) - 1)) := by
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    rw [Finset.mem_Icc] at hk₁ hk₂; omega
  rw [hpart, Finset.sum_union hdisj]
  have hzero :
      ∑ k ∈ Finset.Icc ((Nfft : ℤ) + m) ((Nfft : ℤ) - 1),
        fourierExp Nfft (k * ((l : ℤ) - (i : ℤ))) * (rect Ncp Nfft (k - m) : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [rect_of_nfft_sub_one_lt (by omega), Complex.ofReal_zero, mul_zero]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [rect_of_mem (by omega) (by omega), Complex.ofReal_one, mul_one]

/-- Sub-interval restricted sum representation of $\tilde{c}_{l,i}[m]$ for
$0 \le m \le N_{\mathrm{cp}}$ (Eq. 33, second branch):
$$\tilde{c}_{l,i}[m] = \frac{1}{N_{\mathrm{fft}}} \sum_{k=0}^{N_{\mathrm{fft}}-1}
e^{j 2\pi k(l - i) / N_{\mathrm{fft}}}.$$ -/
theorem iciWeight_eq_sum_range_of_nonneg_le_ncp {Ncp Nfft : ℕ} (l i : ℕ) {m : ℤ}
    (h₁ : 0 ≤ m) (h₂ : m ≤ (Ncp : ℤ)) :
    iciWeight Ncp Nfft l i m =
      (1 / (Nfft : ℂ)) *
        ∑ k ∈ Finset.range Nfft, fourierExp Nfft ((k : ℤ) * ((l : ℤ) - (i : ℤ))) := by
  rw [iciWeight_def]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [rect_of_mem (by omega) (by omega), Complex.ofReal_one, mul_one]

/-- Sub-interval restricted sum representation of $\tilde{c}_{l,i}[m]$ for
$N_{\mathrm{cp}} \le m \le N_{\mathrm{fft}} + N_{\mathrm{cp}}$ (Eq. 33, third branch):
$$\tilde{c}_{l,i}[m] = \frac{1}{N_{\mathrm{fft}}} \sum_{k=-(N_{\mathrm{cp}}-m)}^{N_{\mathrm{fft}}-1}
e^{j 2\pi k(l - i) / N_{\mathrm{fft}}}.$$ -/
theorem iciWeight_eq_sum_Icc_of_ncp_le_add_nfft {Ncp Nfft : ℕ} (l i : ℕ) {m : ℤ}
    (h₁ : (Ncp : ℤ) ≤ m) (h₂ : m ≤ (Nfft : ℤ) + (Ncp : ℤ)) :
    iciWeight Ncp Nfft l i m =
      (1 / (Nfft : ℂ)) *
        ∑ k ∈ Finset.Icc (-((Ncp : ℤ) - m)) ((Nfft : ℤ) - 1),
          fourierExp Nfft (k * ((l : ℤ) - (i : ℤ))) := by
  rw [iciWeight_def,
    sum_range_eq_sum_Icc Nfft
      (fun k ↦ fourierExp Nfft (k * ((l : ℤ) - (i : ℤ))) * (rect Ncp Nfft (k - m) : ℂ))]
  congr 1
  have hpart :
      Finset.Icc (0 : ℤ) ((Nfft : ℤ) - 1) =
        Finset.Icc (0 : ℤ) (m - (Ncp : ℤ) - 1) ∪
          Finset.Icc (-((Ncp : ℤ) - m)) ((Nfft : ℤ) - 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj :
      Disjoint (Finset.Icc (0 : ℤ) (m - (Ncp : ℤ) - 1))
        (Finset.Icc (-((Ncp : ℤ) - m)) ((Nfft : ℤ) - 1)) := by
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    rw [Finset.mem_Icc] at hk₁ hk₂; omega
  rw [hpart, Finset.sum_union hdisj]
  have hzero :
      ∑ k ∈ Finset.Icc (0 : ℤ) (m - (Ncp : ℤ) - 1),
        fourierExp Nfft (k * ((l : ℤ) - (i : ℤ))) * (rect Ncp Nfft (k - m) : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [rect_of_lt_neg_ncp (by omega), Complex.ofReal_zero, mul_zero]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [rect_of_mem (by omega) (by omega), Complex.ofReal_one, mul_one]

/-- The 4-branch piecewise closed-form expression for the ICI weight function
$\tilde{c}_{l,i}[m]$ (Eqs. 12 and 35):
$$\tilde{c}_{l,i}[m] = \begin{cases}
\frac{1 - e^{j 2\pi m(l - i) / N_{\mathrm{fft}}}}
  {N_{\mathrm{fft}} (1 - e^{j 2\pi (l - i) / N_{\mathrm{fft}}})} &
  -N_{\mathrm{fft}} \le m \le 0, \\
0 & 0 \le m \le N_{\mathrm{cp}}, \\
\frac{e^{j 2\pi (m - N_{\mathrm{cp}})(l - i) / N_{\mathrm{fft}}} - 1}
  {N_{\mathrm{fft}} (1 - e^{j 2\pi (l - i) / N_{\mathrm{fft}}})} &
  N_{\mathrm{cp}} \le m \le N_{\mathrm{fft}} + N_{\mathrm{cp}}, \\
0 & \text{otherwise}.
\end{cases}$$ -/
noncomputable def iciWeightClosedForm (Ncp Nfft : ℕ) (l i : ℕ) (m : ℤ) : ℂ :=
  if -(Nfft : ℤ) ≤ m ∧ m ≤ 0 then
    (1 - fourierExp Nfft (m * ((l : ℤ) - (i : ℤ)))) /
      ((Nfft : ℂ) * (1 - fourierExp Nfft ((l : ℤ) - (i : ℤ))))
  else if 0 ≤ m ∧ m ≤ (Ncp : ℤ) then
    0
  else if (Ncp : ℤ) ≤ m ∧ m ≤ (Nfft : ℤ) + (Ncp : ℤ) then
    (fourierExp Nfft ((m - (Ncp : ℤ)) * ((l : ℤ) - (i : ℤ))) - 1) /
      ((Nfft : ℂ) * (1 - fourierExp Nfft ((l : ℤ) - (i : ℤ))))
  else
    0

/-- Definitional unfolding of `iciWeightClosedForm`. -/
theorem iciWeightClosedForm_def (Ncp Nfft : ℕ) (l i : ℕ) (m : ℤ) :
    iciWeightClosedForm Ncp Nfft l i m =
      if -(Nfft : ℤ) ≤ m ∧ m ≤ 0 then
        (1 - fourierExp Nfft (m * ((l : ℤ) - (i : ℤ)))) /
          ((Nfft : ℂ) * (1 - fourierExp Nfft ((l : ℤ) - (i : ℤ))))
      else if 0 ≤ m ∧ m ≤ (Ncp : ℤ) then
        0
      else if (Ncp : ℤ) ≤ m ∧ m ≤ (Nfft : ℤ) + (Ncp : ℤ) then
        (fourierExp Nfft ((m - (Ncp : ℤ)) * ((l : ℤ) - (i : ℤ))) - 1) /
          ((Nfft : ℂ) * (1 - fourierExp Nfft ((l : ℤ) - (i : ℤ))))
      else
        0 := by rfl

/-- For distinct subcarriers $l \ne i$ with $l, i < N_{\mathrm{fft}}$ and
$-N_{\mathrm{fft}} \le m \le 0$, the ICI weight evaluates to the first branch of Eq. (35). -/
theorem iciWeight_of_neg_nfft_le_nonpos {Ncp Nfft l i : ℕ} (hl : l < Nfft) (hi : i < Nfft)
    (hli : l ≠ i) {m : ℤ} (h₁ : -(Nfft : ℤ) ≤ m) (h₂ : m ≤ 0) :
    iciWeight Ncp Nfft l i m =
      (1 - fourierExp Nfft (m * ((l : ℤ) - (i : ℤ)))) /
        ((Nfft : ℂ) * (1 - fourierExp Nfft ((l : ℤ) - (i : ℤ)))) := by
  have hN : 0 < Nfft := Nat.zero_lt_of_lt hl
  rw [iciWeight_eq_sum_Icc_of_neg_nfft_le_nonpos l i h₁ h₂]
  have hzpow :
      ∑ k ∈ Finset.Icc (0 : ℤ) ((Nfft : ℤ) - 1 + m),
          fourierExp Nfft (k * ((l : ℤ) - (i : ℤ))) =
        ∑ k ∈ Finset.Icc (0 : ℤ) ((Nfft : ℤ) - 1 + m),
          (fourierExp Nfft ((l : ℤ) - (i : ℤ))) ^ k :=
    Finset.sum_congr rfl fun k _ ↦ fourierExp_int_mul Nfft ((l : ℤ) - (i : ℤ)) k
  rw [hzpow, sum_Icc_zpow_eq (by omega) (fourierExp_ne_zero Nfft _)
    (fourierExp_ne_one_of_sub_ne_zero hl hi hli)]
  rw [zpow_zero, ← fourierExp_int_mul]
  have hper :
      fourierExp Nfft (((Nfft : ℤ) - 1 + m + 1) * ((l : ℤ) - (i : ℤ))) =
        fourierExp Nfft (m * ((l : ℤ) - (i : ℤ))) := by
    have harg : ((Nfft : ℤ) - 1 + m + 1) * ((l : ℤ) - (i : ℤ)) =
        m * ((l : ℤ) - (i : ℤ)) + ((l : ℤ) - (i : ℤ)) * (Nfft : ℤ) := by ring
    rw [harg, fourierExp_add_mul_nfft hN]
  rw [hper, one_div_mul_eq_div, div_div, mul_comm (Nfft : ℂ)]

/-- For distinct subcarriers $l \ne i$ with $l, i < N_{\mathrm{fft}}$ and
$0 \le m \le N_{\mathrm{cp}}$, the ICI weight vanishes ($\tilde{c}_{l,i}[m] = 0$). -/
theorem iciWeight_of_nonneg_le_ncp {Ncp Nfft l i : ℕ} (hl : l < Nfft) (hi : i < Nfft)
    (hli : l ≠ i) {m : ℤ} (h₁ : 0 ≤ m) (h₂ : m ≤ (Ncp : ℤ)) :
    iciWeight Ncp Nfft l i m = 0 := by
  have hN : 0 < Nfft := Nat.zero_lt_of_lt hl
  rw [iciWeight_eq_sum_range_of_nonneg_le_ncp l i h₁ h₂,
    sum_range_eq_sum_Icc Nfft (fun k ↦ fourierExp Nfft (k * ((l : ℤ) - (i : ℤ))))]
  have hzpow :
      ∑ k ∈ Finset.Icc (0 : ℤ) ((Nfft : ℤ) - 1),
          fourierExp Nfft (k * ((l : ℤ) - (i : ℤ))) =
        ∑ k ∈ Finset.Icc (0 : ℤ) ((Nfft : ℤ) - 1),
          (fourierExp Nfft ((l : ℤ) - (i : ℤ))) ^ k :=
    Finset.sum_congr rfl fun k _ ↦ fourierExp_int_mul Nfft ((l : ℤ) - (i : ℤ)) k
  rw [hzpow, sum_Icc_zpow_eq (by omega) (fourierExp_ne_zero Nfft _)
    (fourierExp_ne_one_of_sub_ne_zero hl hi hli)]
  rw [zpow_zero, sub_add_cancel, ← fourierExp_int_mul, fourierExp_nfft_mul hN, sub_self, zero_div,
    mul_zero]

/-- For distinct subcarriers $l \ne i$ with $l, i < N_{\mathrm{fft}}$ and
$N_{\mathrm{cp}} \le m \le N_{\mathrm{fft}} + N_{\mathrm{cp}}$, the ICI weight evaluates to the
third branch of Eq. (35). -/
theorem iciWeight_of_ncp_le_add_nfft {Ncp Nfft l i : ℕ} (hl : l < Nfft) (hi : i < Nfft)
    (hli : l ≠ i) {m : ℤ} (h₁ : (Ncp : ℤ) ≤ m) (h₂ : m ≤ (Nfft : ℤ) + (Ncp : ℤ)) :
    iciWeight Ncp Nfft l i m =
      (fourierExp Nfft ((m - (Ncp : ℤ)) * ((l : ℤ) - (i : ℤ))) - 1) /
        ((Nfft : ℂ) * (1 - fourierExp Nfft ((l : ℤ) - (i : ℤ)))) := by
  have hN : 0 < Nfft := Nat.zero_lt_of_lt hl
  rw [iciWeight_eq_sum_Icc_of_ncp_le_add_nfft l i h₁ h₂]
  have hzpow :
      ∑ k ∈ Finset.Icc (-((Ncp : ℤ) - m)) ((Nfft : ℤ) - 1),
          fourierExp Nfft (k * ((l : ℤ) - (i : ℤ))) =
        ∑ k ∈ Finset.Icc (-((Ncp : ℤ) - m)) ((Nfft : ℤ) - 1),
          (fourierExp Nfft ((l : ℤ) - (i : ℤ))) ^ k :=
    Finset.sum_congr rfl fun k _ ↦ fourierExp_int_mul Nfft ((l : ℤ) - (i : ℤ)) k
  rw [hzpow, sum_Icc_zpow_eq (by omega) (fourierExp_ne_zero Nfft _)
    (fourierExp_ne_one_of_sub_ne_zero hl hi hli)]
  rw [← fourierExp_int_mul, ← fourierExp_int_mul, neg_sub, sub_add_cancel,
    fourierExp_nfft_mul hN, one_div_mul_eq_div, div_div, mul_comm (Nfft : ℂ)]

/-- For $m < -N_{\mathrm{fft}}$, the ICI weight vanishes ($\tilde{c}_{l,i}[m] = 0$). -/
theorem iciWeight_of_lt_neg_nfft {Ncp Nfft : ℕ} (l i : ℕ) {m : ℤ} (h : m < -(Nfft : ℤ)) :
    iciWeight Ncp Nfft l i m = 0 := by
  rw [iciWeight_def]
  suffices hsum :
      ∑ k ∈ Finset.range Nfft,
        fourierExp Nfft ((k : ℤ) * ((l : ℤ) - (i : ℤ))) *
          (rect Ncp Nfft ((k : ℤ) - m) : ℂ) = 0 by
    rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [rect_of_nfft_sub_one_lt (by omega), Complex.ofReal_zero, mul_zero]

/-- For $N_{\mathrm{fft}} + N_{\mathrm{cp}} < m$, the ICI weight vanishes
($\tilde{c}_{l,i}[m] = 0$). -/
theorem iciWeight_of_add_nfft_lt {Ncp Nfft : ℕ} (l i : ℕ) {m : ℤ}
    (h : (Nfft : ℤ) + (Ncp : ℤ) < m) :
    iciWeight Ncp Nfft l i m = 0 := by
  rw [iciWeight_def]
  suffices hsum :
      ∑ k ∈ Finset.range Nfft,
        fourierExp Nfft ((k : ℤ) * ((l : ℤ) - (i : ℤ))) *
          (rect Ncp Nfft ((k : ℤ) - m) : ℂ) = 0 by
    rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [rect_of_lt_neg_ncp (by omega), Complex.ofReal_zero, mul_zero]

/-- For distinct subcarriers $l \ne i$ with $l, i < N_{\mathrm{fft}}$, `iciWeight` agrees
everywhere with its 4-branch closed form `iciWeightClosedForm`. -/
theorem iciWeight_eq_closedForm {Ncp Nfft l i : ℕ} (hl : l < Nfft) (hi : i < Nfft)
    (hli : l ≠ i) (m : ℤ) :
    iciWeight Ncp Nfft l i m = iciWeightClosedForm Ncp Nfft l i m := by
  rw [iciWeightClosedForm_def]
  split_ifs with h1 h2 h3
  · exact iciWeight_of_neg_nfft_le_nonpos hl hi hli h1.1 h1.2
  · exact iciWeight_of_nonneg_le_ncp hl hi hli h2.1 h2.2
  · exact iciWeight_of_ncp_le_add_nfft hl hi hli h3.1 h3.2
  · rcases (by omega : m < -(Nfft : ℤ) ∨ (Nfft : ℤ) + (Ncp : ℤ) < m) with hlt | hgt
    · exact iciWeight_of_lt_neg_nfft l i hlt
    · exact iciWeight_of_add_nfft_lt l i hgt

/-- Single-sum representation of the current-block channel coefficient $\mathcal{H}_{0,l,i}$
in terms of the ICI weight function $\tilde{c}_{l,i}[m]$ (Eqs. 9 and 31):
$$\mathcal{H}_{0,l,i} = \sum_{m=-L_d}^{L_u} \tilde{c}_{l,i}[m] h[m]
e^{-j 2\pi l m / N_{\mathrm{fft}}}.$$ -/
theorem channelCoeff_zero_eq_sum_iciWeight (Ncp Nfft Ld Lu : ℕ) (h : ℤ → ℂ) (l i : ℕ) :
    channelCoeff Ncp Nfft Ld Lu h 0 l i =
      ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
        iciWeight Ncp Nfft l i m * h m * fourierExp Nfft (-((l : ℤ) * m)) := by
  rw [channelCoeff_zero_eq_sum_Icc]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [iciWeight_def]
  ring

/-! ### 4. ISI weight function $a_{b,l,i}[m]$ -/

/-- The inter-symbol interference (ISI) channel tap weight function (Eq. 38):
$$a_{b,l,i}[m] = \frac{e^{-j 2\pi b l N_{\mathrm{cp}} / N_{\mathrm{fft}}}}{N_{\mathrm{fft}}}
\sum_{k=0}^{N_{\mathrm{fft}}-1} e^{j 2\pi k(l - i) / N_{\mathrm{fft}}}
\mathrm{rect}[k - m - b(N_{\mathrm{fft}} + N_{\mathrm{cp}})].$$ -/
noncomputable def isiWeight (Ncp Nfft : ℕ) (b : ℤ) (l i : ℕ) (m : ℤ) : ℂ :=
  (fourierExp Nfft (-(b * (l : ℤ) * (Ncp : ℤ))) / (Nfft : ℂ)) *
    ∑ k ∈ Finset.range Nfft,
      fourierExp Nfft ((k : ℤ) * ((l : ℤ) - (i : ℤ))) *
        (rect Ncp Nfft ((k : ℤ) - m - b * ((Nfft : ℤ) + (Ncp : ℤ))) : ℂ)

/-- Definitional unfolding of `isiWeight`. -/
theorem isiWeight_def (Ncp Nfft : ℕ) (b : ℤ) (l i : ℕ) (m : ℤ) :
    isiWeight Ncp Nfft b l i m =
      (fourierExp Nfft (-(b * (l : ℤ) * (Ncp : ℤ))) / (Nfft : ℂ)) *
        ∑ k ∈ Finset.range Nfft,
          fourierExp Nfft ((k : ℤ) * ((l : ℤ) - (i : ℤ))) *
            (rect Ncp Nfft ((k : ℤ) - m - b * ((Nfft : ℤ) + (Ncp : ℤ))) : ℂ) := by rfl

/-- At block $b = 0$, the ISI weight function $a_{0,l,i}[m]$ reduces to the ICI weight function
$\tilde{c}_{l,i}[m]$. -/
theorem isiWeight_zero (Ncp Nfft : ℕ) (l i : ℕ) (m : ℤ) :
    isiWeight Ncp Nfft 0 l i m = iciWeight Ncp Nfft l i m := by
  rw [isiWeight_def, iciWeight_def]
  simp

/-- At block $b = 0$ and same subcarrier $l = i$, the ISI weight function $a_{0,i,i}[m]$ reduces
to the desired-signal weight function $c[m]$. -/
theorem isiWeight_zero_self (Ncp Nfft : ℕ) (i : ℕ) (m : ℤ) :
    isiWeight Ncp Nfft 0 i i m = (desiredWeight Ncp Nfft m : ℂ) := by
  rw [isiWeight_zero, iciWeight_self]

/-- Single-sum representation of the composite channel coefficient $\mathcal{H}_{b,l,i}$ in terms
of the ISI weight function $a_{b,l,i}[m]$ (Eqs. 10 and 37):
$$\mathcal{H}_{b,l,i} = \sum_{m=-L_d}^{L_u} a_{b,l,i}[m] h[m]
e^{-j 2\pi l m / N_{\mathrm{fft}}}.$$ -/
theorem channelCoeff_eq_sum_isiWeight (Ncp Nfft Ld Lu : ℕ) (h : ℤ → ℂ) (b : ℤ) (l i : ℕ) :
    channelCoeff Ncp Nfft Ld Lu h b l i =
      ∑ m ∈ Finset.Icc (-(Ld : ℤ)) (Lu : ℤ),
        isiWeight Ncp Nfft b l i m * h m * fourierExp Nfft (-((l : ℤ) * m)) := by
  rw [channelCoeff_eq_sum_Icc]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [isiWeight_def]
  ring

/-- Same-subcarrier shift identity for the ISI weight function (Eqs. 13 and 40):
$$a_{b,i,i}[m] = e^{-j 2\pi b i N_{\mathrm{cp}} / N_{\mathrm{fft}}}
c[m + b(N_{\mathrm{fft}} + N_{\mathrm{cp}})].$$ -/
theorem isiWeight_self_eq_desiredWeight (Ncp Nfft : ℕ) (b : ℤ) (i : ℕ) (m : ℤ) :
    isiWeight Ncp Nfft b i i m =
      fourierExp Nfft (-(b * (i : ℤ) * (Ncp : ℤ))) *
        (desiredWeight Ncp Nfft (m + b * ((Nfft : ℤ) + (Ncp : ℤ))) : ℂ) := by
  rw [isiWeight_def, desiredWeight_def]
  push_cast
  have hsum :
      ∑ k ∈ Finset.range Nfft,
          fourierExp Nfft ((k : ℤ) * ((i : ℤ) - (i : ℤ))) *
            (rect Ncp Nfft ((k : ℤ) - m - b * ((Nfft : ℤ) + (Ncp : ℤ))) : ℂ) =
        ∑ k ∈ Finset.range Nfft,
          (rect Ncp Nfft ((k : ℤ) - (m + b * ((Nfft : ℤ) + (Ncp : ℤ)))) : ℂ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sub_self, mul_zero, fourierExp_zero, one_mul, sub_add_eq_sub_sub]
  rw [hsum]
  ring

/-- General shift identity expressing the ISI weight function $a_{b,l,i}[m]$ in terms of the
shifted ICI weight function $\tilde{c}_{l,i}[m + b(N_{\mathrm{fft}} + N_{\mathrm{cp}})]$
(Eqs. 13 and 43):
$$a_{b,l,i}[m] = e^{-j 2\pi b l N_{\mathrm{cp}} / N_{\mathrm{fft}}}
\tilde{c}_{l,i}[m + b(N_{\mathrm{fft}} + N_{\mathrm{cp}})].$$ -/
theorem isiWeight_eq_iciWeight (Ncp Nfft : ℕ) (b : ℤ) (l i : ℕ) (m : ℤ) :
    isiWeight Ncp Nfft b l i m =
      fourierExp Nfft (-(b * (l : ℤ) * (Ncp : ℤ))) *
        iciWeight Ncp Nfft l i (m + b * ((Nfft : ℤ) + (Ncp : ℤ))) := by
  rw [isiWeight_def, iciWeight_def]
  have hsum :
      ∑ k ∈ Finset.range Nfft,
          fourierExp Nfft ((k : ℤ) * ((l : ℤ) - (i : ℤ))) *
            (rect Ncp Nfft ((k : ℤ) - m - b * ((Nfft : ℤ) + (Ncp : ℤ))) : ℂ) =
        ∑ k ∈ Finset.range Nfft,
          fourierExp Nfft ((k : ℤ) * ((l : ℤ) - (i : ℤ))) *
            (rect Ncp Nfft ((k : ℤ) - (m + b * ((Nfft : ℤ) + (Ncp : ℤ)))) : ℂ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sub_add_eq_sub_sub]
  rw [hsum]
  ring

/-- Two-case representation of $a_{b,l,i}[m]$ distinguishing $l = i$ and $l \ne i$ (Eq. 13):
$$a_{b,l,i}[m] = \begin{cases}
e^{-j 2\pi b i N_{\mathrm{cp}} / N_{\mathrm{fft}}}
  c[m + b(N_{\mathrm{fft}} + N_{\mathrm{cp}})] & l = i, \\
e^{-j 2\pi b l N_{\mathrm{cp}} / N_{\mathrm{fft}}}
  \tilde{c}_{l,i}[m + b(N_{\mathrm{fft}} + N_{\mathrm{cp}})] & l \ne i.
\end{cases}$$ -/
theorem isiWeight_eq_ite (Ncp Nfft : ℕ) (b : ℤ) (l i : ℕ) (m : ℤ) :
    isiWeight Ncp Nfft b l i m =
      if l = i then
        fourierExp Nfft (-(b * (i : ℤ) * (Ncp : ℤ))) *
          (desiredWeight Ncp Nfft (m + b * ((Nfft : ℤ) + (Ncp : ℤ))) : ℂ)
      else
        fourierExp Nfft (-(b * (l : ℤ) * (Ncp : ℤ))) *
          iciWeight Ncp Nfft l i (m + b * ((Nfft : ℤ) + (Ncp : ℤ))) := by
  split_ifs with hli
  · subst hli
    exact isiWeight_self_eq_desiredWeight Ncp Nfft b l m
  · exact isiWeight_eq_iciWeight Ncp Nfft b l i m

/-- Explicit 4-branch shifted piecewise closed form for the same-subcarrier ISI weight function
$a_{b,i,i}[m]$ (Eq. 41, lines 451–455):
$$a_{b,i,i}[m] = e^{-j 2\pi b i N_{\mathrm{cp}} / N_{\mathrm{fft}}} \begin{cases}
\frac{m + (b + 1) N_{\mathrm{fft}} + b N_{\mathrm{cp}}}{N_{\mathrm{fft}}} &
  -(1 + b) N_{\mathrm{fft}} - b N_{\mathrm{cp}} \le m \le -b(N_{\mathrm{fft}} + N_{\mathrm{cp}}), \\
1 &
  -b(N_{\mathrm{fft}} + N_{\mathrm{cp}}) \le m \le -b N_{\mathrm{fft}} + (1 - b) N_{\mathrm{cp}}, \\
\frac{(1 - b)(N_{\mathrm{fft}} + N_{\mathrm{cp}}) - m}{N_{\mathrm{fft}}} &
  -b N_{\mathrm{fft}} + (1 - b) N_{\mathrm{cp}} \le m \le
    (1 - b)(N_{\mathrm{fft}} + N_{\mathrm{cp}}), \\
0 & \text{otherwise}.
\end{cases}$$ -/
noncomputable def isiWeightSelfClosedForm (Ncp Nfft : ℕ) (b : ℤ) (i : ℕ) (m : ℤ) : ℂ :=
  fourierExp Nfft (-(b * (i : ℤ) * (Ncp : ℤ))) *
    if -(1 + b) * (Nfft : ℤ) - b * (Ncp : ℤ) ≤ m ∧
        m ≤ -b * ((Nfft : ℤ) + (Ncp : ℤ)) then
      ((m : ℂ) + ((b : ℂ) + 1) * (Nfft : ℂ) + (b : ℂ) * (Ncp : ℂ)) / (Nfft : ℂ)
    else if -b * ((Nfft : ℤ) + (Ncp : ℤ)) ≤ m ∧
        m ≤ -b * (Nfft : ℤ) + (1 - b) * (Ncp : ℤ) then
      1
    else if -b * (Nfft : ℤ) + (1 - b) * (Ncp : ℤ) ≤ m ∧
        m ≤ (1 - b) * ((Nfft : ℤ) + (Ncp : ℤ)) then
      ((1 - (b : ℂ)) * ((Nfft : ℂ) + (Ncp : ℂ)) - (m : ℂ)) / (Nfft : ℂ)
    else
      0

/-- Definitional unfolding of `isiWeightSelfClosedForm`. -/
theorem isiWeightSelfClosedForm_def (Ncp Nfft : ℕ) (b : ℤ) (i : ℕ) (m : ℤ) :
    isiWeightSelfClosedForm Ncp Nfft b i m =
      fourierExp Nfft (-(b * (i : ℤ) * (Ncp : ℤ))) *
        if -(1 + b) * (Nfft : ℤ) - b * (Ncp : ℤ) ≤ m ∧
            m ≤ -b * ((Nfft : ℤ) + (Ncp : ℤ)) then
          ((m : ℂ) + ((b : ℂ) + 1) * (Nfft : ℂ) + (b : ℂ) * (Ncp : ℂ)) / (Nfft : ℂ)
        else if -b * ((Nfft : ℤ) + (Ncp : ℤ)) ≤ m ∧
            m ≤ -b * (Nfft : ℤ) + (1 - b) * (Ncp : ℤ) then
          1
        else if -b * (Nfft : ℤ) + (1 - b) * (Ncp : ℤ) ≤ m ∧
            m ≤ (1 - b) * ((Nfft : ℤ) + (Ncp : ℤ)) then
          ((1 - (b : ℂ)) * ((Nfft : ℂ) + (Ncp : ℂ)) - (m : ℂ)) / (Nfft : ℂ)
        else
          0 := by rfl

/-- For $0 < N_{\mathrm{fft}}$, the same-subcarrier ISI weight $a_{b,i,i}[m]$ equals its explicit
4-branch shifted closed form `isiWeightSelfClosedForm` (Eq. 41). -/
theorem isiWeight_self_eq_closedForm {Ncp Nfft : ℕ} (hN : 0 < Nfft) (b : ℤ) (i : ℕ) (m : ℤ) :
    isiWeight Ncp Nfft b i i m = isiWeightSelfClosedForm Ncp Nfft b i m := by
  rw [isiWeight_self_eq_desiredWeight, desiredWeight_eq_closedForm hN,
    desiredWeightClosedForm_def, isiWeightSelfClosedForm_def]
  congr 1
  have hc1 :
      (-(Nfft : ℤ) ≤ m + b * ((Nfft : ℤ) + (Ncp : ℤ)) ∧
        m + b * ((Nfft : ℤ) + (Ncp : ℤ)) ≤ 0) ↔
      (-(1 + b) * (Nfft : ℤ) - b * (Ncp : ℤ) ≤ m ∧
        m ≤ -b * ((Nfft : ℤ) + (Ncp : ℤ))) := by
    constructor <;> intro h <;> constructor <;> linarith
  have hc2 :
      (0 ≤ m + b * ((Nfft : ℤ) + (Ncp : ℤ)) ∧
        m + b * ((Nfft : ℤ) + (Ncp : ℤ)) ≤ (Ncp : ℤ)) ↔
      (-b * ((Nfft : ℤ) + (Ncp : ℤ)) ≤ m ∧
        m ≤ -b * (Nfft : ℤ) + (1 - b) * (Ncp : ℤ)) := by
    constructor <;> intro h <;> constructor <;> linarith
  have hc3 :
      ((Ncp : ℤ) ≤ m + b * ((Nfft : ℤ) + (Ncp : ℤ)) ∧
        m + b * ((Nfft : ℤ) + (Ncp : ℤ)) ≤ (Ncp : ℤ) + (Nfft : ℤ)) ↔
      (-b * (Nfft : ℤ) + (1 - b) * (Ncp : ℤ) ≤ m ∧
        m ≤ (1 - b) * ((Nfft : ℤ) + (Ncp : ℤ))) := by
    constructor <;> intro h <;> constructor <;> linarith
  simp only [hc1, hc2, hc3]
  split_ifs
  · push_cast; ring
  · push_cast; rfl
  · push_cast; ring
  · push_cast; rfl

/-- Explicit 4-branch shifted piecewise closed form for the cross-subcarrier ISI weight function
$a_{b,l,i}[m]$ ($l \ne i$, Eq. 44, lines 468–472):
$$a_{b,l,i}[m] = e^{-j 2\pi b l N_{\mathrm{cp}} / N_{\mathrm{fft}}} \begin{cases}
\frac{1 - e^{j 2\pi (m + b N_{\mathrm{cp}})(l - i) / N_{\mathrm{fft}}}}
  {N_{\mathrm{fft}} (1 - e^{j 2\pi (l - i) / N_{\mathrm{fft}}})} &
  -(1 + b) N_{\mathrm{fft}} - b N_{\mathrm{cp}} \le m \le -b(N_{\mathrm{fft}} + N_{\mathrm{cp}}), \\
0 &
  -b(N_{\mathrm{fft}} + N_{\mathrm{cp}}) \le m \le -b N_{\mathrm{fft}} + (1 - b) N_{\mathrm{cp}}, \\
\frac{e^{j 2\pi (m + (b - 1) N_{\mathrm{cp}})(l - i) / N_{\mathrm{fft}}} - 1}
  {N_{\mathrm{fft}} (1 - e^{j 2\pi (l - i) / N_{\mathrm{fft}}})} &
  -b N_{\mathrm{fft}} + (1 - b) N_{\mathrm{cp}} \le m \le
    (1 - b)(N_{\mathrm{fft}} + N_{\mathrm{cp}}), \\
0 & \text{otherwise}.
\end{cases}$$ -/
noncomputable def isiWeightIciClosedForm (Ncp Nfft : ℕ) (b : ℤ) (l i : ℕ) (m : ℤ) : ℂ :=
  fourierExp Nfft (-(b * (l : ℤ) * (Ncp : ℤ))) *
    if -(1 + b) * (Nfft : ℤ) - b * (Ncp : ℤ) ≤ m ∧
        m ≤ -b * ((Nfft : ℤ) + (Ncp : ℤ)) then
      (1 - fourierExp Nfft ((m + b * (Ncp : ℤ)) * ((l : ℤ) - (i : ℤ)))) /
        ((Nfft : ℂ) * (1 - fourierExp Nfft ((l : ℤ) - (i : ℤ))))
    else if -b * ((Nfft : ℤ) + (Ncp : ℤ)) ≤ m ∧
        m ≤ -b * (Nfft : ℤ) + (1 - b) * (Ncp : ℤ) then
      0
    else if -b * (Nfft : ℤ) + (1 - b) * (Ncp : ℤ) ≤ m ∧
        m ≤ (1 - b) * ((Nfft : ℤ) + (Ncp : ℤ)) then
      (fourierExp Nfft ((m + (b - 1) * (Ncp : ℤ)) * ((l : ℤ) - (i : ℤ))) - 1) /
        ((Nfft : ℂ) * (1 - fourierExp Nfft ((l : ℤ) - (i : ℤ))))
    else
      0

/-- Definitional unfolding of `isiWeightIciClosedForm`. -/
theorem isiWeightIciClosedForm_def (Ncp Nfft : ℕ) (b : ℤ) (l i : ℕ) (m : ℤ) :
    isiWeightIciClosedForm Ncp Nfft b l i m =
      fourierExp Nfft (-(b * (l : ℤ) * (Ncp : ℤ))) *
        if -(1 + b) * (Nfft : ℤ) - b * (Ncp : ℤ) ≤ m ∧
            m ≤ -b * ((Nfft : ℤ) + (Ncp : ℤ)) then
          (1 - fourierExp Nfft ((m + b * (Ncp : ℤ)) * ((l : ℤ) - (i : ℤ)))) /
            ((Nfft : ℂ) * (1 - fourierExp Nfft ((l : ℤ) - (i : ℤ))))
        else if -b * ((Nfft : ℤ) + (Ncp : ℤ)) ≤ m ∧
            m ≤ -b * (Nfft : ℤ) + (1 - b) * (Ncp : ℤ) then
          0
        else if -b * (Nfft : ℤ) + (1 - b) * (Ncp : ℤ) ≤ m ∧
            m ≤ (1 - b) * ((Nfft : ℤ) + (Ncp : ℤ)) then
          (fourierExp Nfft ((m + (b - 1) * (Ncp : ℤ)) * ((l : ℤ) - (i : ℤ))) - 1) /
            ((Nfft : ℂ) * (1 - fourierExp Nfft ((l : ℤ) - (i : ℤ))))
        else
          0 := by rfl

/-- For distinct subcarriers $l \ne i$ with $l, i < N_{\mathrm{fft}}$, the cross-subcarrier ISI
weight $a_{b,l,i}[m]$ equals its explicit 4-branch shifted closed form `isiWeightIciClosedForm`
(Eq. 44). -/
theorem isiWeight_eq_iciClosedForm {Ncp Nfft l i : ℕ} (hl : l < Nfft) (hi : i < Nfft)
    (hli : l ≠ i) (b m : ℤ) :
    isiWeight Ncp Nfft b l i m = isiWeightIciClosedForm Ncp Nfft b l i m := by
  have hN : 0 < Nfft := Nat.zero_lt_of_lt hl
  rw [isiWeight_eq_iciWeight, iciWeight_eq_closedForm hl hi hli,
    iciWeightClosedForm_def, isiWeightIciClosedForm_def]
  congr 1
  have hc1 :
      (-(Nfft : ℤ) ≤ m + b * ((Nfft : ℤ) + (Ncp : ℤ)) ∧
        m + b * ((Nfft : ℤ) + (Ncp : ℤ)) ≤ 0) ↔
      (-(1 + b) * (Nfft : ℤ) - b * (Ncp : ℤ) ≤ m ∧
        m ≤ -b * ((Nfft : ℤ) + (Ncp : ℤ))) := by
    constructor <;> intro h <;> constructor <;> linarith
  have hc2 :
      (0 ≤ m + b * ((Nfft : ℤ) + (Ncp : ℤ)) ∧
        m + b * ((Nfft : ℤ) + (Ncp : ℤ)) ≤ (Ncp : ℤ)) ↔
      (-b * ((Nfft : ℤ) + (Ncp : ℤ)) ≤ m ∧
        m ≤ -b * (Nfft : ℤ) + (1 - b) * (Ncp : ℤ)) := by
    constructor <;> intro h <;> constructor <;> linarith
  have hc3 :
      ((Ncp : ℤ) ≤ m + b * ((Nfft : ℤ) + (Ncp : ℤ)) ∧
        m + b * ((Nfft : ℤ) + (Ncp : ℤ)) ≤ (Nfft : ℤ) + (Ncp : ℤ)) ↔
      (-b * (Nfft : ℤ) + (1 - b) * (Ncp : ℤ) ≤ m ∧
        m ≤ (1 - b) * ((Nfft : ℤ) + (Ncp : ℤ))) := by
    constructor <;> intro h <;> constructor <;> linarith
  simp only [hc1, hc2, hc3]
  split_ifs
  · have hper1 :
        fourierExp Nfft ((m + b * ((Nfft : ℤ) + (Ncp : ℤ))) * ((l : ℤ) - (i : ℤ))) =
          fourierExp Nfft ((m + b * (Ncp : ℤ)) * ((l : ℤ) - (i : ℤ))) := by
      have harg : (m + b * ((Nfft : ℤ) + (Ncp : ℤ))) * ((l : ℤ) - (i : ℤ)) =
          (m + b * (Ncp : ℤ)) * ((l : ℤ) - (i : ℤ)) +
            (b * ((l : ℤ) - (i : ℤ))) * (Nfft : ℤ) := by ring
      rw [harg, fourierExp_add_mul_nfft hN]
    rw [hper1]
  · rfl
  · have hper3 :
        fourierExp Nfft
            ((m + b * ((Nfft : ℤ) + (Ncp : ℤ)) - (Ncp : ℤ)) * ((l : ℤ) - (i : ℤ))) =
          fourierExp Nfft ((m + (b - 1) * (Ncp : ℤ)) * ((l : ℤ) - (i : ℤ))) := by
      have harg : (m + b * ((Nfft : ℤ) + (Ncp : ℤ)) - (Ncp : ℤ)) * ((l : ℤ) - (i : ℤ)) =
          (m + (b - 1) * (Ncp : ℤ)) * ((l : ℤ) - (i : ℤ)) +
            (b * ((l : ℤ) - (i : ℤ))) * (Nfft : ℤ) := by ring
      rw [harg, fourierExp_add_mul_nfft hN]
    rw [hper3]
  · rfl

end Papers.arxiv_2101_09601
end
