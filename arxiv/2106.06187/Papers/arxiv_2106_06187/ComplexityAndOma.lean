module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Uday, Abhinav Kumar, L. Natarajan,
   "Non-orthogonal Multiple Access for Multi-cell Indoor VLC", arXiv:2106.06187 (v1),
   https://arxiv.org/abs/2106.06187. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06187.Constellation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Decoding Computational Complexity, Transmit SNR, and OMA Baseline Comparison

This module formalizes the decoding computational complexity counts from Section III.2 and
Table II, the transmit SNR and average SER definitions from Section IV, and the orthogonal
multiple access (OMA) $M$-ary PAM baseline constellation (Section IV, unnumbered OMA $M$-ary PAM
formula) from Uday, Kumar, and Natarajan (`arXiv:2106.06187v1`).

## Main declarations

- `Papers.arxiv_2106_06187.sicComplexityU1`, `sicComplexityU3`, `sicComplexityU2`,
  `jmlComplexityU2`: per-user Euclidean-distance evaluation counts for SIC and JML decoding
  (Section III.2, lines 280–281).
- `Papers.arxiv_2106_06187.nomaSicTotalComplexity`, `nomaJmlTotalComplexity`,
  `omaAvgTotalComplexity`, `omaAvgU2Complexity`, `singleCellRefTotalComplexity`,
  `singleCellRefU2Complexity`, and `table2_complexity_values`: exact verification of all entries
  in Table II for $(\eta_1, \eta_2, \eta_3) = (3, 2, 2)$.
- `Papers.arxiv_2106_06187.transmitSnrDb` and `transmitSnrDb_u2_eq_u1`: transmit SNR in dB
  and invariance when doubling both average transmit power and noise variance for $U_2$
  (Section IV, lines 366–368).
- `Papers.arxiv_2106_06187.averageSer`: three-user average SER (Section IV, line 378).
- `Papers.arxiv_2106_06187.omaPamPoint`, `omaPamPoint_avg_intensity`, `omaPamConstellation`,
  and `omaPamConstellation_isUniformlySpaced`: $M$-ary PAM constellation for OMA (Section IV,
  unnumbered OMA $M$-ary PAM formula, lines 380–383), proof that its mean optical intensity
  equals $I_{\mathrm{avg}}$, and proof of uniform spacing.

## Source correspondence

- `bare_jrnl_comsoc.tex` (Section III.2, lines 280–281; Section IV,
  lines 364–410; Table II `\label{computational_complexity}`).
-/

@[expose] public section

namespace Papers.arxiv_2106_06187

/-! ### Decoding computational complexity (Section III.2 & Table II) -/

/-- Number of minimum-distance evaluations in SIC decoding at $U_1$: $2^{\eta_1} + 2^{\eta_2}$
(Section III.2, line 281). -/
def sicComplexityU1 (η₁ η₂ : ℕ) : ℕ :=
  2 ^ η₁ + 2 ^ η₂

/-- Number of minimum-distance evaluations in SIC decoding at $U_3$: $2^{\eta_2} + 2^{\eta_3}$
(Section III.2, line 281). -/
def sicComplexityU3 (η₂ η₃ : ℕ) : ℕ :=
  2 ^ η₂ + 2 ^ η₃

/-- Number of minimum-distance evaluations in SIC decoding at $U_2$: $2^{\eta_2}$
(Section III.2, line 281). -/
def sicComplexityU2 (η₂ : ℕ) : ℕ :=
  2 ^ η₂

/-- Number of joint maximum-likelihood (JML) evaluations at $U_2$:
$2^{\eta_1 + \eta_2 + \eta_3}$ (Section III.2, line 281). -/
def jmlComplexityU2 (η₁ η₂ η₃ : ℕ) : ℕ :=
  2 ^ (η₁ + η₂ + η₃)

/-- Total decoding evaluations across all three users per channel use under proposed NOMA with
SIC decoding at $U_2$. -/
def nomaSicTotalComplexity (η₁ η₂ η₃ : ℕ) : ℕ :=
  sicComplexityU1 η₁ η₂ + sicComplexityU2 η₂ + sicComplexityU3 η₂ η₃

/-- Simplified form $2^{\eta_1} + 3 \cdot 2^{\eta_2} + 2^{\eta_3}$ for total NOMA-SIC decoding
evaluations per channel use. -/
theorem nomaSicTotalComplexity_eq (η₁ η₂ η₃ : ℕ) :
    nomaSicTotalComplexity η₁ η₂ η₃ = 2 ^ η₁ + 3 * 2 ^ η₂ + 2 ^ η₃ := by
  unfold nomaSicTotalComplexity sicComplexityU1 sicComplexityU2 sicComplexityU3
  ring

/-- Total decoding evaluations across all three users per channel use under proposed NOMA with
JML decoding at $U_2$. -/
def nomaJmlTotalComplexity (η₁ η₂ η₃ : ℕ) : ℕ :=
  sicComplexityU1 η₁ η₂ + jmlComplexityU2 η₁ η₂ η₃ + sicComplexityU3 η₂ η₃

/-- Average total decoding evaluations per channel use over two orthogonal channel uses in OMA
(channel use 1: $U_1$ and $U_3$ at $2\eta_1, 2\eta_3$ bpcu; channel use 2: $U_2$ at $2\eta_2$
bpcu; Section IV, line 379 & Table II). -/
def omaAvgTotalComplexity (η₁ η₂ η₃ : ℕ) : ℚ :=
  ((2 ^ (2 * η₁) + 2 ^ (2 * η₃) + 2 ^ (2 * η₂) : ℕ) : ℚ) / 2

/-- Average decoding evaluations per channel use for cell-edge user $U_2$ in OMA (Table II). -/
def omaAvgU2Complexity (η₂ : ℕ) : ℚ :=
  ((2 ^ (2 * η₂) : ℕ) : ℚ) / 2

/-- Total decoding evaluations per channel use for the single-cell reference scheme of [10]
(NOMA with JML in Cell 1 for $\{U_1, U_2\}$ and OMA in Cell 2 for $U_3$; Section IV, line 385
& Table II). -/
def singleCellRefTotalComplexity (η₁ η₂ η₃ : ℕ) : ℕ :=
  (2 ^ η₁ + 2 ^ η₂) + 2 ^ (η₁ + η₂) + 2 ^ η₃

/-- Decoding evaluations per channel use for cell-edge user $U_2$ in the single-cell reference
scheme of [10] (Table II). -/
def singleCellRefU2Complexity (η₁ η₂ : ℕ) : ℕ :=
  2 ^ (η₁ + η₂)

/-- **Table II**: exact verification of all average total
and cell-edge user ($U_2$) computation counts per channel use for
$(\eta_1, \eta_2, \eta_3) = (3, 2, 2)$. -/
theorem table2_complexity_values :
    nomaSicTotalComplexity 3 2 2 = 24 ∧
    sicComplexityU2 2 = 4 ∧
    nomaJmlTotalComplexity 3 2 2 = 148 ∧
    jmlComplexityU2 3 2 2 = 128 ∧
    omaAvgTotalComplexity 3 2 2 = 48 ∧
    omaAvgU2Complexity 2 = 8 ∧
    singleCellRefTotalComplexity 3 2 2 = 48 ∧
    singleCellRefU2Complexity 3 2 = 32 := by
  unfold nomaSicTotalComplexity nomaJmlTotalComplexity sicComplexityU1 sicComplexityU2
    sicComplexityU3 jmlComplexityU2 omaAvgTotalComplexity omaAvgU2Complexity
    singleCellRefTotalComplexity singleCellRefU2Complexity
  norm_num

/-- Whenever $\eta_1 + \eta_3 \ge 1$, JML decoding at $U_2$ requires strictly more evaluations
than SIC decoding at $U_2$. -/
theorem jmlComplexityU2_gt_sicComplexityU2 {η₁ η₂ η₃ : ℕ} (h : 1 ≤ η₁ + η₃) :
    sicComplexityU2 η₂ < jmlComplexityU2 η₁ η₂ η₃ := by
  unfold sicComplexityU2 jmlComplexityU2
  exact Nat.pow_lt_pow_right (by omega) (by omega)

/-! ### Transmit SNR, average SER, and OMA $M$-ary PAM baseline (Section IV) -/

/-- Transmit SNR in decibels: $10 \log_{10}(P / \sigma^2)$ (Section IV, line 366). -/
noncomputable def transmitSnrDb (P σ : ℝ) : ℝ :=
  10 * Real.logb 10 (P / σ ^ 2)

/-- Doubling both the average transmit power ($2P$) and the AWGN noise variance ($2\sigma^2$,
i.e., noise standard deviation $\sqrt{2}\,\sigma$ from two channels) leaves the transmit SNR
unchanged (Section IV, line 368). -/
theorem transmitSnrDb_u2_eq_u1 (P σ : ℝ) :
    transmitSnrDb (2 * P) (Real.sqrt 2 * σ) = transmitSnrDb P σ := by
  unfold transmitSnrDb
  have hsq : (Real.sqrt 2 * σ) ^ 2 = 2 * σ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rw [hsq, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Average SER across all three users: $(P_{SER_1} + P_{SER_2} + P_{SER_3}) / 3$
(Section IV, line 378). -/
noncomputable def averageSer (ser₁ ser₂ ser₃ : ℝ) : ℝ :=
  (ser₁ + ser₂ + ser₃) / 3

/-- Spectral-efficiency scaling for fair comparison between NOMA (1 channel use at $\eta_w$
bpcu) and OMA (2 channel uses at $2\eta_w$ bpcu per active slot; Section IV, line 379). -/
theorem oma_bits_per_channel_use (η₁ η₂ η₃ : ℕ) :
    ((2 * η₁ : ℚ) / 2 = η₁) ∧
    ((2 * η₂ : ℚ) / 2 = η₂) ∧
    ((2 * η₃ : ℚ) / 2 = η₃) := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The $m$-th intensity level of the $M$-ary PAM constellation used for OMA (Section IV,
unnumbered OMA $M$-ary PAM formula, line 382), indexed 0-based by `m : Fin M` (corresponding to
$m+1 \in \{1, \dots, M\}$):
$$I_{m+1} = \frac{2 I_{\mathrm{avg}} (m + 1)}{M + 1}.$$ -/
noncomputable def omaPamPoint (M : ℕ) (Iavg : ℝ) (m : Fin M) : ℝ :=
  2 * Iavg * ((m.1 + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)

/-- The uniform average optical intensity across all $M \ge 1$ points of the OMA $M$-ary PAM
constellation equals $I_{\mathrm{avg}}$. -/
theorem omaPamPoint_avg_intensity {M : ℕ} (hM : 1 ≤ M) (Iavg : ℝ) :
    (1 / (M : ℝ)) * ∑ m : Fin M, omaPamPoint M Iavg m = Iavg := by
  have hsum_nat : ∑ m : Fin M, (m.1 + 1) = M * (M + 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ k + 1) M]
    induction M with
    | zero => omega
    | succ n ih =>
      rw [Finset.sum_range_succ]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [ih hn]
        have hmul := Nat.div_mul_cancel (Nat.even_mul_succ_self n).two_dvd
        calc n * (n + 1) / 2 + (n + 1)
            = (n * (n + 1) / 2 * 2 + 2 * (n + 1)) / 2 := by omega
          _ = (n + 1) * (n + 1 + 1) / 2 := by rw [hmul]; congr 1; ring
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM1_ne : ((M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_real : (∑ m : Fin M, ((m.1 + 1 : ℕ) : ℝ)) =
      (M : ℝ) * ((M + 1 : ℕ) : ℝ) / 2 := by
    have hcast : ((∑ m : Fin M, (m.1 + 1) : ℕ) : ℝ) = ((M * (M + 1) / 2 : ℕ) : ℝ) :=
      congrArg Nat.cast hsum_nat
    have hdvd : 2 ∣ M * (M + 1) := (Nat.even_mul_succ_self M).two_dvd
    rw [Nat.cast_sum] at hcast
    rw [hcast, Nat.cast_div hdvd (by norm_num), Nat.cast_mul]
    norm_num
  unfold omaPamPoint
  simp_rw [div_eq_mul_inv, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, hsum_real]
  field_simp [hM_ne, hM1_ne]

/-- The $2^\eta$-ary OMA PAM constellation packaged as a `UserConstellation η`. -/
noncomputable def omaPamConstellation (η : ℕ) (Iavg : ℝ) : UserConstellation η where
  power m := omaPamPoint (2 ^ η) Iavg m

/-- For $I_{\mathrm{avg}} > 0$, the $2^\eta$-ary OMA PAM constellation is uniformly spaced with
adjacent step $\frac{2 I_{\mathrm{avg}}}{2^\eta + 1}$. -/
theorem omaPamConstellation_isUniformlySpaced {η : ℕ} {Iavg : ℝ} (hI : 0 < Iavg) :
    (omaPamConstellation η Iavg).IsUniformlySpaced
      (2 * Iavg / (((2 ^ η : ℕ) + 1 : ℕ) : ℝ)) := by
  refine ⟨?_, ?_⟩
  · have hden : (0 : ℝ) < (((2 ^ η : ℕ) + 1 : ℕ) : ℝ) := by positivity
    positivity
  · intro u hu
    dsimp only [omaPamConstellation, omaPamPoint]
    have hcast : (((u + 1 + 1 : ℕ) : ℝ)) = ((u + 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [hcast]
    ring

end Papers.arxiv_2106_06187

end
