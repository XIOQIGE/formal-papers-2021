module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Marzban, Ahmed El Shafie, Naofal
   Al-Dhahir, "Novel Secret-Key-Assisted Schemes for Secure MISOME-OFDM Systems",
   arXiv:2110.08707 (v1), https://arxiv.org/abs/2110.08707. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08707.MarkovQueue
public import Papers.arxiv_2110_08707.SecrecyOutage
public import Papers.arxiv_2110_08707.SystemModel
public import Papers.arxiv_2110_08707.ThroughputOptimization

import Mathlib.Tactic.FinCases

/-!
# Verified Formalization-Note Counterexamples on Canonical Carriers

This module provides self-contained, formally verified counterexamples on canonical carriers for
the source-text discrepancies noted in `## Formalization Notes` of
`Papers/arxiv_2110_08707/README.md` for `main.tex`
(`arXiv:2110.08707v1`, *Novel Secret-Key-Assisted Schemes for Secure MISOME-OFDM Systems* by
M. Marzban, A. El Shafie, and N. Al-Dhahir).

## Main declarations

* `erratum_eq12_outer_factor`, `erratum_eq19_blockLen`, `erratum_eq23_posPart_inside_sum`:
  Section III.B--III.C counterexamples for the extra outer $1/(N + N_{\mathrm{cp}})$ factor in
  Eq. (12) (`main.tex:749`), omitted block-length exponent in Eq. (19) (`main.tex:803`), and
  $[\cdot]^+$ placed inside $\sum_k$ in Eq. (23) (`main.tex:844`).
* `erratum_sec4_keyRatio_mono`, `erratum_eq28_k_vs_K`: Section IV counterexamples refuting the
  prose claim that $1 - P_{\mathrm{BA}}^{\mathrm{SOP}}$ decreases with $K$ (`main.tex:894`) on
  `benchmarkSystem` parameters and refuting $1 - \lambda / k$ in Eq. (28) (`main.tex:904`).
* `erratum_eq30_gapBA`: Section V.A counterexample over `(expMeasure 1).prod (expMeasure 1)`
  refuting Eq. (30)'s denominator missing $\Gamma_{\mathrm{BA}}$ (`main.tex:943`).
* `erratum_eq35_last_line`, `erratum_eq36_shift`, `erratum_eq40_upper_tail`,
  `erratum_eq41_k1`, `erratum_eq41_K_eq_Qmax`, `erratum_eq42_eq43_k2`, `erratum_eq43_k_ge_K`,
  `erratum_eq46_k1`: Appendix B & Appendix C counterexamples backed by full
  `IsStochasticMatrix ∧ IsProbDist ∧ IsStationaryMeasure` witnesses on `queueTransitionMatrix`
  and `approxQueueTransitionMatrix`.
* `erratum_algo1_upper_endpoint`, `erratum_algo1_genuine_throughput_endpoint`: Section V.B
  Algorithm 1 (`euclid`, `main.tex:985, 988`) boundary counterexamples showing that
  `while N_data ≠ N` and `while K ≠ Q_max` miss the unique global maximizer `(N, Q_max)` of a
  genuine `secureThroughput` objective on `offlineFeasibleGrid`.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal

namespace Papers.arxiv_2110_08707

/-! ### Section III.B--III.C: Secrecy rate & Fox-H block-length counterexamples -/

/-- Counterexample for Eq. (12) (``, `main.tex:749`): Eq. (12) multiplies the
positive-part sum of per-subchannel rates (which already include $1/(N + N_{\mathrm{cp}})$) by a
second outer factor $1/(N + N_{\mathrm{cp}})$. With `blockLen = 2`, `N = 1`, `M = 1`,
`rateAB = ![subchannelRate 2 15 1 1]` ($= 2$), and `rateAE = ![fun _ ↦ subchannelRate 2 15 0 1]`
($= 0$), `instantaneousSecrecyRate = 2 ≠ (1/2) * 2 = 1`. -/
theorem erratum_eq12_outer_factor :
    let rateAB : Fin 1 → ℝ := ![subchannelRate 2 15 1 1]
    let rateAE : Fin 1 → Fin 1 → ℝ := ![fun _ ↦ subchannelRate 2 15 0 1]
    instantaneousSecrecyRate Finset.univ rateAB rateAE = 2 ∧
      (1 / (2 : ℝ)) * instantaneousSecrecyRate Finset.univ rateAB rateAE = 1 ∧
      instantaneousSecrecyRate Finset.univ rateAB rateAE ≠
        (1 / (2 : ℝ)) * instantaneousSecrecyRate Finset.univ rateAB rateAE := by
  dsimp only
  have hAB : subchannelRate 2 15 1 1 = 2 := by
    rw [subchannelRate_def]
    have hlog : Real.logb 2 (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    norm_num [hlog]
  have hAE : subchannelRate 2 15 0 1 = 0 := by
    rw [subchannelRate_def]
    norm_num
  have hval : instantaneousSecrecyRate Finset.univ (![subchannelRate 2 15 1 1] : Fin 1 → ℝ)
      (![fun _ ↦ subchannelRate 2 15 0 1] : Fin 1 → Fin 1 → ℝ) = 2 := by
    rw [instantaneousSecrecyRate_def]
    simp [hAB, hAE]
  rw [hval]
  refine ⟨rfl, by norm_num, by norm_num⟩

/-- Counterexample for Eq. (19) (``, `main.tex:803`): Eq. (19) omits the block-length
exponent $N + N_{\mathrm{cp}}$ on $2^{\mathcal{R}_{\mathrm{th}}}$ inside the Fox-$H$ argument. At
`n = 1`, `γ₀ = 1`, `blockLen = 2`, `rTh = 1`, `c = 1`, the true single-subchannel Eve SOP
equals `eveSumRateSopFoxH 1 ![1] 2 1 1 = exp (-3)`, strictly differing from the printed
`blockLen = 1` formula `eveSumRateSopFoxH 1 ![1] 1 1 1 = exp (-1)`. -/
theorem erratum_eq19_blockLen :
    ((ProbabilityTheory.expMeasure 1).real
        {x : ℝ | 1 < subchannelRate 2 1 x 1 ∧ 0 ≤ x} : ℂ) =
      eveSumRateSopFoxH 1 ![1] 2 1 1 ∧
      eveSumRateSopFoxH 1 ![1] 2 1 1 ≠ eveSumRateSopFoxH 1 ![1] 1 1 1 := by
  refine ⟨(eveSumRateSopFoxH_n_one_eq_subchannelRate_sop one_pos (by omega) one_pos
    zero_le_one).symm, ?_⟩
  rw [eveSumRateSopFoxH_n_one_eq 2 one_pos one_pos zero_le_one,
    eveSumRateSopFoxH_n_one_eq 1 one_pos one_pos zero_le_one]
  have h1 : -(((2 : ℝ) ^ (((2 : ℕ) : ℝ) * 1) - 1) / 1) = -3 := by norm_num
  have h2 : -(((2 : ℝ) ^ (((1 : ℕ) : ℝ) * 1) - 1) / 1) = -1 := by norm_num
  rw [h1, h2]
  intro h
  exact absurd (Real.exp_injective (Complex.ofReal_injective h)) (by norm_num)

/-- Counterexample for Eq. (23) (``, `main.tex:844` vs `main.tex:845`):
line 844 places the positive-part operator $[\cdot]^+$ inside the sub-channel sum $\sum_k$ instead
of outside as in line 845 and Eq. (12). At `N = 2`, `M = 1`, `rateBA = ![2, 0]`, and
`rateBE = ![![0, 1]]`, `∑ k, max 0 (rateBA k - rateBE 0 k) = 2 ≠ 1 = instantaneousSecrecyRate`. -/
theorem erratum_eq23_posPart_inside_sum :
    let rateBA : Fin 2 → ℝ := ![2, 0]
    let rateBE : Fin 1 → Fin 2 → ℝ := ![![0, 1]]
    (∑ k : Fin 2, max 0 (rateBA k - rateBE 0 k)) = 2 ∧
      instantaneousSecrecyRate Finset.univ rateBA rateBE = 1 ∧
      (∑ k : Fin 2, max 0 (rateBA k - rateBE 0 k)) ≠
        instantaneousSecrecyRate Finset.univ rateBA rateBE := by
  dsimp only
  have hsum : (∑ k : Fin 2, max 0 ((![2, 0] : Fin 2 → ℝ) k - (![![0, 1]] : Fin 1 → Fin 2 →
    ℝ) 0 k)) =
      2 := by
    simp [Fin.sum_univ_two]
  have hsec : instantaneousSecrecyRate Finset.univ (![2, 0] : Fin 2 → ℝ)
      (![![0, 1]] : Fin 1 → Fin 2 → ℝ) = 1 := by
    rw [instantaneousSecrecyRate_def]
    simp [Fin.sum_univ_two]
    norm_num
  rw [hsum, hsec]
  refine ⟨rfl, rfl, by norm_num⟩

/-! ### Section IV & Section V.A: $K$-monotonicity, Eq. (28) $k$ vs $K$,
  and Eq. (30) $\Gamma_{\mathrm{BA}}$ -/

/-- Counterexample for the Section IV prose claim (`main.tex:894`) stating that
$1 - P_{\mathrm{BA}}^{\mathrm{SOP}}$ is monotonically decreasing with $K$ (contradicting
`main.tex:896`): on `benchmarkSystem` parameters (`rData = 3/2`, `blockLen = 72`, `snrB = 1000`,
`gapBA = 6/5`, `K₁ = 1 < K₂ = 2`),
$1 - P_{\mathrm{BA}}^{\mathrm{SOP}}(\mathcal{R}_{\mathrm{data}}/K)$
strictly increases from $K_1 = 1$ to $K_2 = 2$. -/
theorem erratum_sec4_keyRatio_mono :
    1 - singleSubchannelSisoSop ((3 / 2 : ℝ) / 1) 72 1000 (6 / 5) <
      1 - singleSubchannelSisoSop ((3 / 2 : ℝ) / 2) 72 1000 (6 / 5) := by
  rw [singleSubchannelSisoSop_def, singleSubchannelSisoSop_def]
  simp only [sub_sub_cancel, Nat.cast_ofNat]
  have hexp_eq1 : (3 / 2 : ℝ) / 1 * 72 = 108 := by norm_num
  have hexp_eq2 : (3 / 2 : ℝ) / 2 * 72 = 54 := by norm_num
  rw [hexp_eq1, hexp_eq2]
  have hpow_lt : (2 : ℝ) ^ (54 : ℝ) < (2 : ℝ) ^ (108 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hden_lt :
      1 / (1 + (6 / 5 : ℝ) * (2 : ℝ) ^ (108 : ℝ)) <
        1 / (1 + (6 / 5 : ℝ) * (2 : ℝ) ^ (54 : ℝ)) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hexp_le :
      Real.exp (-(((2 : ℝ) ^ (108 : ℝ) - 1) / (1000 / (6 / 5)))) ≤
        Real.exp (-(((2 : ℝ) ^ (54 : ℝ) - 1) / (1000 / (6 / 5)))) := by
    rw [Real.exp_le_exp]
    have hnum : ((2 : ℝ) ^ (54 : ℝ) - 1) / (1000 / (6 / 5)) ≤
        ((2 : ℝ) ^ (108 : ℝ) - 1) / (1000 / (6 / 5)) :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    linarith
  exact (mul_lt_mul_of_pos_right hden_lt (Real.exp_pos _)).trans_le
    (mul_le_mul_of_nonneg_left hexp_le (by positivity))

/-- Counterexample for Eq. (28) (``, `main.tex:904`): the second term prints
$1 - \lambda / k$ (using sub-channel index $k$) instead of $1 - \lambda / K$ (packet ratio
$K = \mathrm{sys.keyRatio}$). With `K = 3`, `k = 1`, `P_AB^OP = 0`, `P_AB^SOP = 1/2`,
`P_BA^SOP(N_key) = P_BA^SOP(N) = 1/4` (giving `λ = keyArrivalRate = 3/4` by Eq. (27)), and
`rData = 3/2`, the true Eq. (25) + Eq. (26) + Eq. (27) throughput (`secureThroughput`) is
`15/16` while the printed `1 - λ/k` expression evaluates to `9/16`. -/
theorem erratum_eq28_k_vs_K :
    let pOpData : ℝ := 0
    let pOpAll : ℝ := 0
    let pSopData : ℝ := 1 / 2
    let pSopAll : ℝ := 1 / 2
    let pSopBAKey : ℝ := 1 / 4
    let pSopBAAll : ℝ := 1 / 4
    let lam : ℝ := keyArrivalRate pOpData pSopBAKey pSopBAAll
    let K : ℕ := 3
    let k : ℕ := 1
    let rData : ℝ := 3 / 2
    let printedEq28 : ℝ :=
      (lam / (K : ℝ) * ((1 - pOpData) * (1 - pSopBAKey) + (1 - pOpAll) * pSopBAKey) +
        (1 - lam / (k : ℝ)) *
          ((1 - pSopData) * (1 - pSopBAKey) + (1 - pSopAll) * pSopBAKey)) * rData
    lam = 3 / 4 ∧
      secureThroughput K pOpData pOpAll pSopData pSopAll pSopBAKey pSopBAAll rData = 15 / 16 ∧
      printedEq28 = 9 / 16 ∧
      secureThroughput K pOpData pOpAll pSopData pSopAll pSopBAKey pSopBAAll rData ≠
        printedEq28 := by
  dsimp only
  rw [secureThroughput_def, conditionalSecureThroughput_def, keyArrivalRate_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Counterexample for Eq. (30) (``, `main.tex:943`): for a single SISO
sub-channel over `(expMeasure 1).prod (expMeasure 1)` with `Γ_BA = 6/5`, `R_key = 1`,
`N + N_cp = 1`, and `γ_B = 1`, the exact outage integral proved in
`singleSubchannelSisoSop_withGap_eq` equals `singleSubchannelSisoSop 1 1 1 (6/5)` and strictly
differs from `printedSingleSubchannelSisoSop 1 1 1 (6/5)` missing $\Gamma_{\mathrm{BA}}$ in the
prefactor denominator. -/
theorem erratum_eq30_gapBA :
    let μ := ProbabilityTheory.expMeasure 1
    ((μ.prod μ).real {p : ℝ × ℝ |
        subchannelRate 1 1 p.1 (6 / 5) - subchannelRate 1 1 p.2 1 < 1 ∧ 0 ≤ p.1 ∧ 0 ≤ p.2}) =
      singleSubchannelSisoSop 1 1 1 (6 / 5) ∧
      singleSubchannelSisoSop 1 1 1 (6 / 5) ≠ printedSingleSubchannelSisoSop 1 1 1 (6 / 5) := by
  dsimp only
  refine ⟨singleSubchannelSisoSop_withGap_eq one_pos one_pos one_pos (by norm_num), ?_⟩
  rw [singleSubchannelSisoSop_def, printedSingleSubchannelSisoSop_def]
  intro h
  have hpow1 : (2 : ℝ) ^ ((1 : ℝ) * ((1 : ℕ) : ℝ)) = 2 := by norm_num
  rw [hpow1] at h
  have hexp_eq : Real.exp (-((2 - 1) / (1 / (6 / 5)))) = Real.exp (-(6 / 5 : ℝ)) := by norm_num
  have hsub :
      ((1 + (6 / 5 : ℝ) * 2)⁻¹ - (1 + (2 : ℝ))⁻¹) * Real.exp (-(6 / 5 : ℝ)) = 0 := by
    nlinarith [hexp_eq]
  have hmul : (1 + (6 / 5 : ℝ) * 2)⁻¹ = (1 + (2 : ℝ))⁻¹ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (Real.exp_ne_zero _))
  norm_num at hmul

/-! ### Appendix B & Appendix C: Stationary Markov balance witnesses -/

/-- Counterexample for Appendix B Eq. (35) last line (`main.tex:1139`): at `Qmax = 5, K = 2,
lam = 1/2, f = 1/2`, `P = queueTransitionMatrix 5 2 (1/2) (1/2)` admits the stationary probability
distribution `dist = ![4/27, 29/81, 8/27, 10/81, 4/81, 2/81]`, refuting the $+1$-shifted balance
equation $\pi_K (1 - (1-\lambda)\overline{f}) = \pi_{K-1}\lambda + \pi_{2K}\lambda f +
\pi_{2K+1}(1-\lambda)f$ at $K = 2$. -/
theorem erratum_eq35_last_line :
    let P := queueTransitionMatrix 5 2 (1 / 2) (1 / 2)
    let dist : Fin 6 → ℝ := ![4 / 27, 29 / 81, 8 / 27, 10 / 81, 4 / 81, 2 / 81]
    IsStochasticMatrix P ∧ IsProbDist dist ∧ IsStationaryMeasure P dist ∧
      dist ⟨2, by omega⟩ * (1 - (1 - 1 / 2) * (1 - 1 / 2)) ≠
        dist ⟨1, by omega⟩ * (1 / 2) + dist ⟨4, by omega⟩ * ((1 / 2) * (1 / 2)) +
          dist ⟨5, by omega⟩ * ((1 - 1 / 2) * (1 / 2)) := by
  dsimp only
  refine ⟨isStochasticMatrix_queueTransitionMatrix (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num), ⟨fun i ↦ ?_, ?_⟩, ?_, ?_⟩
  · fin_cases i <;> norm_num
  · rw [Fin.sum_univ_six]; norm_num
  · rw [isStationaryMeasure_iff]
    ext j
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_six]
    fin_cases j <;>
    · simp only [queueTransitionMatrix_apply]
      norm_num
  · norm_num

/-- Counterexample for Appendix B Eq. (36) (`main.tex:1146`): at `Qmax = 6, K = 2, lam = 1/2,
f = 1/2`, `P = queueTransitionMatrix 6 2 (1/2) (1/2)` admits the stationary probability
distribution `dist = ![29/197, 70/197, 58/197, 24/197, 10/197, 4/197, 2/197]`, refuting the
$+1$-shifted downward indices at $j = K + 1 = 3$. -/
theorem erratum_eq36_shift :
    let P := queueTransitionMatrix 6 2 (1 / 2) (1 / 2)
    let dist : Fin 7 → ℝ := ![29 / 197, 70 / 197, 58 / 197, 24 / 197, 10 / 197, 4 / 197, 2 / 197]
    IsStochasticMatrix P ∧ IsProbDist dist ∧ IsStationaryMeasure P dist ∧
      dist ⟨3, by omega⟩ * (1 - (1 - 1 / 2) * (1 - 1 / 2)) ≠
        dist ⟨2, by omega⟩ * ((1 / 2) * (1 - 1 / 2)) +
          dist ⟨5, by omega⟩ * ((1 / 2) * (1 / 2)) +
          dist ⟨6, by omega⟩ * ((1 - 1 / 2) * (1 / 2)) := by
  dsimp only
  refine ⟨isStochasticMatrix_queueTransitionMatrix (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num), ⟨fun i ↦ ?_, ?_⟩, ?_, ?_⟩
  · fin_cases i <;> norm_num
  · rw [Fin.sum_univ_seven]; norm_num
  · rw [isStationaryMeasure_iff]
    ext j
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_seven]
    fin_cases j <;>
    · simp only [queueTransitionMatrix_apply]
      norm_num
  · norm_num

/-- Counterexample for Appendix B Eq. (40) (`main.tex:1174`): at `Qmax = 7, K = 4, lam = 1/2,
f = 1/2`, `P = queueTransitionMatrix 7 4 (1/2) (1/2)` admits the stationary probability
distribution `dist = ![18/217, 6/31, 50/217, 53/217, 36/217, 12/217, 4/217, 2/217]`, refuting both
printed identities $\pi_{Q_{\max}-K+3} = \pi_{Q_{\max}-K+2}\lambda$ and
$\pi_{Q_{\max}-K+3} = \pi_{Q_{\max}-K+1}(\lambda\overline{f})^2$ at state $Q_{\max}-K+3 = 6$. -/
theorem erratum_eq40_upper_tail :
    let P := queueTransitionMatrix 7 4 (1 / 2) (1 / 2)
    let dist : Fin 8 → ℝ :=
      ![18 / 217, 6 / 31, 50 / 217, 53 / 217, 36 / 217, 12 / 217, 4 / 217, 2 / 217]
    IsStochasticMatrix P ∧ IsProbDist dist ∧ IsStationaryMeasure P dist ∧
      dist ⟨6, by omega⟩ ≠ dist ⟨5, by omega⟩ * (1 / 2) ∧
      dist ⟨6, by omega⟩ ≠ dist ⟨4, by omega⟩ * ((1 / 2) * (1 - 1 / 2)) ^ 2 := by
  dsimp only
  refine ⟨isStochasticMatrix_queueTransitionMatrix (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num), ⟨fun i ↦ ?_, ?_⟩, ?_, ?_, ?_⟩
  · fin_cases i <;> norm_num
  · rw [Fin.sum_univ_eight]; norm_num
  · rw [isStationaryMeasure_iff]
    ext j
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_eight]
    fin_cases j <;>
    · simp only [queueTransitionMatrix_apply]
      norm_num
  · norm_num
  · norm_num

/-- Counterexample for Appendix B Eq. (41) (`main.tex:1181`) at $K = 1$: when $Q_{\max} = 2$,
$K = 1$, $\lambda = 1/2$, $f = 1/2$, `P = queueTransitionMatrix 2 1 (1/2) (1/2)` admits the
stationary probability distribution `dist = ![1/5, 2/5, 2/5]`, refuting Eq. (41)'s
$\pi_{Q_{\max}-1} = \pi_{Q_{\max}} \frac{f}{\lambda(1-f)}$. -/
theorem erratum_eq41_k1 :
    let P := queueTransitionMatrix 2 1 (1 / 2) (1 / 2)
    let dist : Fin 3 → ℝ := ![1 / 5, 2 / 5, 2 / 5]
    IsStochasticMatrix P ∧ IsProbDist dist ∧ IsStationaryMeasure P dist ∧
      dist ⟨1, by omega⟩ ≠
        dist ⟨2, by omega⟩ * ((1 / 2 : ℝ) / ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)))) := by
  dsimp only
  refine ⟨isStochasticMatrix_queueTransitionMatrix le_rfl (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num), ⟨fun i ↦ ?_, ?_⟩, ?_, ?_⟩
  · fin_cases i <;> norm_num
  · rw [Fin.sum_univ_three]; norm_num
  · rw [isStationaryMeasure_iff]
    ext j
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    fin_cases j <;>
    · simp only [queueTransitionMatrix_apply]
      norm_num
  · norm_num

/-- Counterexample for Appendix B Eq. (41) (`main.tex:1181`) at the boundary $K = Q_{\max} = 2$:
when $Q_{\max} = 2$, $K = 2$, $\lambda = 1/2$, $f = 1/2$, `P = queueTransitionMatrix 2 2 (1/2)
(1/2)` admits the stationary probability distribution `dist = ![1/5, 2/5, 2/5]`, refuting Eq. (41)
when $K = Q_{\max}$. -/
theorem erratum_eq41_K_eq_Qmax :
    let P := queueTransitionMatrix 2 2 (1 / 2) (1 / 2)
    let dist : Fin 3 → ℝ := ![1 / 5, 2 / 5, 2 / 5]
    IsStochasticMatrix P ∧ IsProbDist dist ∧ IsStationaryMeasure P dist ∧
      dist ⟨1, by omega⟩ ≠
        dist ⟨2, by omega⟩ * ((1 / 2 : ℝ) / ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)))) := by
  dsimp only
  refine ⟨isStochasticMatrix_queueTransitionMatrix (by omega) le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num), ⟨fun i ↦ ?_, ?_⟩, ?_, ?_⟩
  · fin_cases i <;> norm_num
  · rw [Fin.sum_univ_three]; norm_num
  · rw [isStationaryMeasure_iff]
    ext j
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    fin_cases j <;>
    · simp only [queueTransitionMatrix_apply]
      norm_num
  · norm_num

/-- Counterexample for Appendix B Eq. (42) (`main.tex:1188`) and Eq. (43) at $k = 2$
(`main.tex:1196`): on `Qmax = 5, K = 2, lam = 1/2, f = 1/2` with stationary distribution
`dist = ![4/27, 29/81, 8/27, 10/81, 4/81, 2/81]`, state $j = Q_{\max} - K + 1 = 4$ receives an
extra downward transition $\lambda f$ from $Q_{\max} = 5$, refuting both Eq. (42) at $j = 4$ and
Eq. (43) at $k = 2$. -/
theorem erratum_eq42_eq43_k2 :
    let P := queueTransitionMatrix 5 2 (1 / 2) (1 / 2)
    let dist : Fin 6 → ℝ := ![4 / 27, 29 / 81, 8 / 27, 10 / 81, 4 / 81, 2 / 81]
    IsStochasticMatrix P ∧ IsProbDist dist ∧ IsStationaryMeasure P dist ∧
      dist ⟨4, by omega⟩ * (1 - (1 - 1 / 2) * (1 - 1 / 2)) ≠
        dist ⟨3, by omega⟩ * ((1 / 2) * (1 - 1 / 2)) ∧
      dist ⟨5, by omega⟩ ≠
        dist ⟨3, by omega⟩ *
          (((1 / 2) * (1 - 1 / 2)) ^ 2 / ((1 / 2) * (1 - (1 - 1 / 2) * (1 - 1 / 2)))) := by
  dsimp only
  refine ⟨isStochasticMatrix_queueTransitionMatrix (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num), ⟨fun i ↦ ?_, ?_⟩, ?_, ?_, ?_⟩
  · fin_cases i <;> norm_num
  · rw [Fin.sum_univ_six]; norm_num
  · rw [isStationaryMeasure_iff]
    ext j
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_six]
    fin_cases j <;>
    · simp only [queueTransitionMatrix_apply]
      norm_num
  · norm_num
  · norm_num

/-- Counterexample for Appendix B Eq. (43) (`main.tex:1196–1198`) with $k \ge K$: at
`Qmax = 4, K = 2, lam = 1/2, f = 1/2`, `P = queueTransitionMatrix 4 2 (1/2) (1/2)` admits the
stationary probability distribution `dist = ![5/33, 4/11, 10/33, 4/33, 2/33]`, refuting Eq. (43) at
$k = K = 2$. -/
theorem erratum_eq43_k_ge_K :
    let P := queueTransitionMatrix 4 2 (1 / 2) (1 / 2)
    let dist : Fin 5 → ℝ := ![5 / 33, 4 / 11, 10 / 33, 4 / 33, 2 / 33]
    IsStochasticMatrix P ∧ IsProbDist dist ∧ IsStationaryMeasure P dist ∧
      dist ⟨4, by omega⟩ ≠
        dist ⟨2, by omega⟩ *
          (((1 / 2) * (1 - 1 / 2)) ^ 2 / ((1 / 2) * (1 - (1 - 1 / 2) * (1 - 1 / 2)))) := by
  dsimp only
  refine ⟨isStochasticMatrix_queueTransitionMatrix (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num), ⟨fun i ↦ ?_, ?_⟩, ?_, ?_⟩
  · fin_cases i <;> norm_num
  · rw [Fin.sum_univ_five]; norm_num
  · rw [isStationaryMeasure_iff]
    ext j
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_five]
    fin_cases j <;>
    · simp only [queueTransitionMatrix_apply]
      norm_num
  · norm_num

/-- Counterexample for Appendix C Eq. (46) (`main.tex:1233`) at $K = 1$: on
`approxQueueTransitionMatrix 1 (1/2)`, `approxQueueStationary 1 (1/2)` is a stationary
probability distribution with $\pi_0 = \pi_1 = 1/2$, contradicting Eq. (46)'s printed
$\pi_1 = \pi_0 + \pi_K$. -/
theorem erratum_eq46_k1 :
    let P := approxQueueTransitionMatrix 1 (1 / 2)
    let dist := approxQueueStationary 1 (1 / 2)
    IsStochasticMatrix P ∧ IsProbDist dist ∧ IsStationaryMeasure P dist ∧
      dist ⟨1, by omega⟩ ≠ dist ⟨0, by omega⟩ + dist ⟨1, by omega⟩ := by
  dsimp only
  refine ⟨isStochasticMatrix_approxQueueTransitionMatrix 1 (by norm_num) (by norm_num),
    isProbDist_approxQueueStationary le_rfl (by norm_num) (by norm_num),
    isStationaryMeasure_approxQueueStationary le_rfl (1 / 2), ?_⟩
  rw [approxQueueStationary_apply, approxQueueStationary_apply]
  norm_num

/-! ### Section V.B: Algorithm 1 (`euclid`) upper-endpoint omission -/

/-- Boundary omission in Algorithm 1 (`main.tex:985, 988`): `while N_data ≠ N` and
`while K ≠ Q_max` exclude `(N, Q_max)` from `offlineFeasibleGrid N Q_max` even when the optimum
is uniquely attained at `(N, Q_max)`. -/
theorem erratum_algo1_upper_endpoint
    {N Qmax : ℕ} (hN : 1 ≤ N) (hQ : 1 ≤ Qmax) (obj : ℕ × ℕ → ℝ)
    (hmax : ∀ p ∈ offlineFeasibleGrid N Qmax, obj p ≤ obj (N, Qmax))
    (hunique : ∀ p ∈ offlineFeasibleGrid N Qmax, obj p = obj (N, Qmax) → p = (N, Qmax)) :
    offlineOptimalParams hN hQ obj = (N, Qmax) ∧
      (N, Qmax) ∉ algo1LoopGrid N Qmax := by
  have hspec := offlineOptimalParams_spec hN hQ obj
  have hmem : (N, Qmax) ∈ offlineFeasibleGrid N Qmax := by
    rw [offlineFeasibleGrid_def, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨hN, le_rfl⟩, ⟨hQ, le_rfl⟩⟩
  have hge : obj (N, Qmax) ≤ obj (offlineOptimalParams hN hQ obj) := hspec.2 _ hmem
  have hle : obj (offlineOptimalParams hN hQ obj) ≤ obj (N, Qmax) := hmax _ hspec.1
  refine ⟨hunique _ hspec.1 (le_antisymm hle hge), ?_⟩
  rw [algo1LoopGrid_def, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
  intro h
  omega

/-- Concrete genuine-throughput instantiation of Algorithm 1's upper-boundary bug on
`offlineFeasibleGrid 2 2` (`N = 2, Qmax = 2`): evaluating `secureThroughput` (Eq. (28)) with
valid component outage probabilities in `[0, 1]` satisfying $P_{\mathrm{AB}}^{\mathrm{OP}} \le
P_{\mathrm{AB}}^{\mathrm{SOP}}$, $P_{\mathrm{AB}}(N) \le P_{\mathrm{AB}}(N_{\mathrm{data}})$,
$P_{\mathrm{BA}}^{\mathrm{SOP}}(N) \le P_{\mathrm{BA}}^{\mathrm{SOP}}(N_{\mathrm{key}})$, and
$K \mapsto P_{\mathrm{BA}}^{\mathrm{SOP}}(N)$ non-increasing, the unique global maximizer on
`offlineFeasibleGrid 2 2` is `(2, 2)` (attaining `17/16`), which is skipped by
`algo1LoopGrid 2 2`. -/
theorem erratum_algo1_genuine_throughput_endpoint :
    let pOpData : ℕ → ℝ := fun n ↦ if n = 2 then 1 / 4 else 1 / 2
    let pOpAll : ℝ := 1 / 4
    let pSopData : ℕ → ℝ := fun n ↦ if n = 2 then 1 / 2 else 1
    let pSopAll : ℝ := 1 / 2
    let pSopBAKey : ℕ → ℕ → ℝ := fun n _ ↦ if n = 0 then 1 else 3 / 4
    let pSopBAAll : ℕ → ℝ := fun K ↦ if K = 2 then 0 else 1
    let rData : ℝ := 2
    let obj : ℕ × ℕ → ℝ := fun p ↦
      secureThroughput p.2 (pOpData p.1) pOpAll (pSopData p.1) pSopAll
        (pSopBAKey (2 - p.1) p.2) (pSopBAAll p.2) rData
    obj (2, 2) = 17 / 16 ∧
      offlineOptimalParams (by omega : 1 ≤ 2) (by omega : 1 ≤ 2) obj = (2, 2) ∧
      (2, 2) ∉ algo1LoopGrid 2 2 := by
  dsimp only
  have hv22 :
      secureThroughput 2 (if (2 : ℕ) = 2 then 1 / 4 else 1 / 2) (1 / 4)
        (if (2 : ℕ) = 2 then 1 / 2 else 1) (1 / 2)
        (if 2 - 2 = 0 then 1 else 3 / 4) (if (2 : ℕ) = 2 then 0 else 1) 2 = 17 / 16 := by
    simp only [secureThroughput_def, keyArrivalRate_def, conditionalSecureThroughput_def]
    norm_num
  have hv21 :
      secureThroughput 1 (if (2 : ℕ) = 2 then 1 / 4 else 1 / 2) (1 / 4)
        (if (2 : ℕ) = 2 then 1 / 2 else 1) (1 / 2)
        (if 2 - 2 = 0 then 1 else 3 / 4) (if (1 : ℕ) = 2 then 0 else 1) 2 = 1 := by
    simp only [secureThroughput_def, keyArrivalRate_def, conditionalSecureThroughput_def]
    norm_num
  have hv11 :
      secureThroughput 1 (if (1 : ℕ) = 2 then 1 / 4 else 1 / 2) (1 / 4)
        (if (1 : ℕ) = 2 then 1 / 2 else 1) (1 / 2)
        (if 2 - 1 = 0 then 1 else 3 / 4) (if (1 : ℕ) = 2 then 0 else 1) 2 = 53 / 64 := by
    simp only [secureThroughput_def, keyArrivalRate_def, conditionalSecureThroughput_def]
    norm_num
  have hv12 :
      secureThroughput 2 (if (1 : ℕ) = 2 then 1 / 4 else 1 / 2) (1 / 4)
        (if (1 : ℕ) = 2 then 1 / 2 else 1) (1 / 2)
        (if 2 - 1 = 0 then 1 else 3 / 4) (if (2 : ℕ) = 2 then 0 else 1) 2 = 121 / 128 := by
    simp only [secureThroughput_def, keyArrivalRate_def, conditionalSecureThroughput_def]
    norm_num
  have hgrid_cases : ∀ p ∈ offlineFeasibleGrid 2 2,
      p = (1, 1) ∨ p = (1, 2) ∨ p = (2, 1) ∨ p = (2, 2) := by
    rintro ⟨a, b⟩ hp
    rw [offlineFeasibleGrid_def, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
    have ha : a = 1 ∨ a = 2 := by omega
    have hb : b = 1 ∨ b = 2 := by omega
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  have hend := erratum_algo1_upper_endpoint (by omega : 1 ≤ 2) (by omega : 1 ≤ 2)
    (fun p : ℕ × ℕ ↦
      secureThroughput p.2 (if p.1 = 2 then 1 / 4 else 1 / 2) (1 / 4)
        (if p.1 = 2 then 1 / 2 else 1) (1 / 2)
        (if 2 - p.1 = 0 then 1 else 3 / 4) (if p.2 = 2 then 0 else 1) 2)
    (fun p hp ↦ by
      rcases hgrid_cases p hp with rfl | rfl | rfl | rfl
      · rw [hv11, hv22]; norm_num
      · rw [hv12, hv22]; norm_num
      · rw [hv21, hv22]; norm_num
      · exact le_rfl)
    (fun p hp heq ↦ by
      rcases hgrid_cases p hp with rfl | rfl | rfl | rfl
      · rw [hv11, hv22] at heq; norm_num at heq
      · rw [hv12, hv22] at heq; norm_num at heq
      · rw [hv21, hv22] at heq; norm_num at heq
      · rfl)
  exact ⟨hv22, hend.1, hend.2⟩

end Papers.arxiv_2110_08707
