module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun-Woo Tak, Sang-Hyo Kim, Yongjune Kim,
   Jong-Seon No, "Weakly Private Information Retrieval Under R\'enyi Divergence",
   arXiv:2105.08114 (v1), https://arxiv.org/abs/2105.08114. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08114.AlternativeScheme
public import Papers.arxiv_2105_08114.SymmetricTradeoff
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.ZMod.Basic

/-!
# Numerical Examples and Maximal-Leakage Crossover for Alternative PIR

Exact maximal-leakage crossover ($D < 5 / 4$) for $(N = 3, K = 2, L = 1)$, concrete finite-field
instantiations of the Section IV examples ($N = 3, K = 2, L = 1$ and $N = 4, K = 2, L \in
\{1, 2\}$) on `ZMod 2`, and a joint interior non-vacuity witness (`arXiv:2105.08114v1`, Section IV
intro and Section IV.C, Tables III–IV and Figure 6), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_08114.alt_maximalLeakage_N3K2L1_eq`,
  `Papers.arxiv_2105_08114.tsc_maximalLeakage_N3K2_eq`: closed-form maximal leakage formulas
  $\log\frac{6 - 2 D}{3}$ and $\log\frac{11 - 6 D}{3}$ for $N = 3, K = 2$.
- `Papers.arxiv_2105_08114.alt_lt_tsc_maximalLeakage_N3K2L1_iff`: exact maximal-leakage
  crossover $D < 5 / 4$ (with equality value $\log(7 / 6)$ at $D = 5 / 4$).
- `Papers.arxiv_2105_08114.alt_example_N3K2L1_zmod2`: concrete $N = 3, K = 2, L = 1$ comparison
  on `ZMod 2` ($M = 6 < 9$, uniform cost $3 / 2 > 4 / 3$, $D = 1$ unnormalized, normalized, and
  maximal leakages).
- `Papers.arxiv_2105_08114.alt_example_N4K2_zmod2`: concrete $N = 4, K = 2$ comparison for
  $L = 1$ ($M = 8$) and $L = 2$ ($M = 12$) vs. symmetric TSC ($L = 3$, $M = 16$) on `ZMod 2`.
- `Papers.arxiv_2105_08114.alt_joint_nonvacuity`: joint witness at $N = 3, K = 2, L = 1$,
  $A = \mathrm{ZMod}\,2$, $D = 7 / 6$, and $\alpha = 2$.

## Source correspondence

In `PIR.tex` (`arXiv:2105.08114v1`):
- Section IV intro and Section IV.C (`\label{table_N3K2_alt}`, `PIR.tex:1065–1095`, `1220–1282`,
  `1323–1388`):
  `alt_maximalLeakage_N3K2L1_eq`, `tsc_maximalLeakage_N3K2_eq`,
  `alt_lt_tsc_maximalLeakage_N3K2L1_iff`, `alt_example_N3K2L1_zmod2`,
  `alt_example_N4K2_zmod2`, `alt_joint_nonvacuity`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2105_08114

private lemma inv_pirCapacity_3_2 : (pirCapacity 3 2)⁻¹ = 4 / 3 := by
  rw [inv_pirCapacity_eq_sum]; simp [Finset.sum_range_succ]; norm_num

private lemma inv_pirCapacity_4_2 : (pirCapacity 4 2)⁻¹ = 5 / 4 := by
  rw [inv_pirCapacity_eq_sum]; simp [Finset.sum_range_succ]; norm_num

private lemma alt_zmod2_unif_cost {K N L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL1 : 1 ≤ L)
    (hLN : L ≤ N - 1) (θ : Fin K) :
    (subsetSumPIRProtocol K N L hN (by omega) (ZMod 2)).expectedDownloadCost θ
        (altUniformRef N K L hN) = altUniformDownloadCost L K := by
  have : Nontrivial (ZMod 2) := ⟨⟨0, 1, by decide⟩⟩
  rw [altUniformRef_def, subsetSumPIRProtocol_expectedDownloadCost_uniform (K := K) (N := N)
    (L := L) hN (by omega) hL1 hLN (ZMod 2) θ]

private lemma alt_zmod2_privacy {K N L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hLN : L ≤ N - 1) :
    (subsetSumPIRProtocol K N L hN (by omega) (ZMod 2)).HasQueryPrivacy
      (altUniformRef N K L hN) := by
  rw [altUniformRef_def]
  exact subsetSumPIRProtocol_hasQueryPrivacy_uniform hN (by omega) hLN (ZMod 2)

private lemma alt_norm_one_div {N K L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL1 : 1 ≤ L) {α : ℝ≥0∞}
    (hα : 0 < α) :
    let hD₂ : (1 : ℝ) ≤ 1 + (L : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    normalizedRenyiLeakage α (altOptimalPMF N K L hN hK hL1 1 le_rfl hD₂)
        (altUniformRef N K L hN) =
      Real.log (((L + 1) ^ (K - 1) : ℕ) : ℝ) / Real.log ((N * (L + 1) ^ (K - 1) : ℕ) : ℝ) := by
  intro hD₂
  have hM : 0 < N * (L + 1) ^ (K - 1) := Nat.mul_pos (by omega) (pow_pos (Nat.succ_pos L) _)
  rw [altUniformRef_def, normalizedRenyiLeakage_uniform_eq hM, ← altUniformRef_def N K L hN,
    alt_renyiLeakage_one hN hK hL1 hα]

/-- Closed-form maximal leakage of the $(N = 3, K = 2, L = 1)$ alternative PIR scheme across
$1 \le D \le 3 / 2$: $\mathcal{L}(\mathbf{p}) = \log\frac{6 - 2D}{3}$. -/
theorem alt_maximalLeakage_N3K2L1_eq (A : Type*) [AddCommGroup A] {D : ℝ} (hD₁ : 1 ≤ D)
    (hDu : D ≤ 3 / 2) (n : Fin 3) :
    (subsetSumPIRProtocol 2 3 1 (by decide) (by decide) A).maximalLeakage
        (altOptimalPMF 3 2 1 (by decide) (by decide) (by decide) D hD₁
          (by norm_num; linarith)) n =
      Real.log ((6 - 2 * D) / 3) := by
  have hunif : altUniformDownloadCost 1 2 = 3 / 2 := by
    rw [altUniformDownloadCost_def]; norm_num
  rw [alt_maximalLeakage_eq (by decide) (by decide) (by decide) (by decide) A hD₁
    (by rw [hunif]; exact hDu) n]
  congr 1; norm_num; ring

/-- Closed-form maximal leakage of the $(N = 3, K = 2)$ symmetric TSC scheme across
$1 \le D \le 4 / 3 = 1 / C$: $\mathcal{L}(\mathbf{p}) = \log\frac{11 - 6D}{3}$. -/
theorem tsc_maximalLeakage_N3K2_eq (A : Type*) [AddCommGroup A] {D : ℝ} (hD₁ : 1 ≤ D)
    (hDC : D ≤ (pirCapacity 3 2)⁻¹) (n : Fin 3) :
    (symmetricTSCProtocol 2 3 (by decide) (by decide) A).maximalLeakage
        (tscOptimalPMF 3 2 (by decide) (by decide) D hD₁
          (by rw [inv_pirCapacity_3_2] at hDC; norm_num; linarith)) n =
      Real.log ((11 - 6 * D) / 3) := by
  rw [tscOptimalPMF_maximalLeakage (by decide) (by decide) A hD₁ hDC n]
  congr 1; norm_num; ring

/-- Exact maximal-leakage crossover for $N = 3, K = 2, L = 1$: across $1 \le D \le 1 / C = 4 / 3$,
the alternative PIR scheme incurs strictly lower maximal leakage than the symmetric TSC scheme if
and only if $D < 5 / 4$, with exact equality at $D = 5 / 4$ equal to $\log(7 / 6)$. -/
theorem alt_lt_tsc_maximalLeakage_N3K2L1_iff (A : Type*) [AddCommGroup A] {D : ℝ} (hD₁ : 1 ≤ D)
    (hDC : D ≤ (pirCapacity 3 2)⁻¹) (n n' : Fin 3) :
    let hD₂_alt : D ≤ 1 + ((1 : ℕ) : ℝ)⁻¹ := by
      rw [inv_pirCapacity_3_2] at hDC; norm_num; linarith
    let hD₂_tsc : D ≤ 1 + ((3 - 1 : ℕ) : ℝ)⁻¹ := by
      rw [inv_pirCapacity_3_2] at hDC; norm_num; linarith
    ((subsetSumPIRProtocol 2 3 1 (by decide) (by decide) A).maximalLeakage
          (altOptimalPMF 3 2 1 (by decide) (by decide) (by decide) D hD₁ hD₂_alt) n <
        (symmetricTSCProtocol 2 3 (by decide) (by decide) A).maximalLeakage
          (tscOptimalPMF 3 2 (by decide) (by decide) D hD₁ hD₂_tsc) n' ↔ D < 5 / 4) ∧
      (D = 5 / 4 →
        (subsetSumPIRProtocol 2 3 1 (by decide) (by decide) A).maximalLeakage
            (altOptimalPMF 3 2 1 (by decide) (by decide) (by decide) D hD₁ hD₂_alt) n =
          Real.log (7 / 6) ∧
        (symmetricTSCProtocol 2 3 (by decide) (by decide) A).maximalLeakage
            (tscOptimalPMF 3 2 (by decide) (by decide) D hD₁ hD₂_tsc) n' =
          Real.log (7 / 6)) := by
  intro hD₂_alt hD₂_tsc
  have hDC' : D ≤ 4 / 3 := by rwa [inv_pirCapacity_3_2] at hDC
  have halt := alt_maximalLeakage_N3K2L1_eq A hD₁ (by linarith) n
  have htsc := tsc_maximalLeakage_N3K2_eq A hD₁ hDC n'
  refine ⟨?_, ?_⟩
  · rw [halt, htsc, Real.log_lt_log_iff (by linarith) (by linarith)]
    constructor <;> intro <;> linarith
  · rintro rfl; rw [halt, htsc]; constructor <;> (congr 1; norm_num)

/-- Concrete instantiation of the $(N = 3, K = 2, L = 1)$ alternative PIR scheme on $A =
\mathrm{ZMod}\,2$: $M = 6 < 9$ query options, exact decodability and entropy correctness, option
costs $1$ and $2$, uniform query privacy with expected download cost $3 / 2 > 4 / 3 = 1 / C$,
minimum-download ($D = 1$) Rényi leakage $\log 2 < \log 3$, normalized leakage
$\log 2 / \log 6 < \log 3 / \log 9 = 1 / 2$, and maximal leakage $\log(4 / 3) < \log(5 / 3)$. -/
theorem alt_example_N3K2L1_zmod2 :
    let S := subsetSumPIRProtocol 2 3 1 (by decide) (by decide) (ZMod 2)
    let U := altUniformRef 3 2 1 (by decide)
    let pMin := altOptimalPMF 3 2 1 (by decide) (by decide) (by decide) 1 le_rfl (by norm_num)
    let pMinTSC := tscOptimalPMF 3 2 (by decide) (by decide) 1 le_rfl (by norm_num)
    let U_tsc := tscUniformRef 3 2 (by decide)
    (3 * (1 + 1) ^ (2 - 1) = 6 ∧ 6 < 3 ^ 2) ∧ S.IsDecodable ∧
      (∀ [MeasurableSpace (SubsetSumQuery 2 1)]
        [MeasurableSingletonClass (SubsetSumQuery 2 1)], S.IsEntropyCorrect) ∧
      (∀ (θ : Fin 2) (m : Fin 6), S.optionDownloadCost θ m = if m.1 < 3 then 1 else 2) ∧
      S.HasQueryPrivacy U ∧
      (∀ θ : Fin 2, S.expectedDownloadCost θ U = 3 / 2 ∧
        (pirCapacity 3 2)⁻¹ < S.expectedDownloadCost θ U) ∧
      (∀ θ : Fin 2, S.expectedDownloadCost θ pMin = 1) ∧
      (∀ α : ℝ≥0∞, 0 < α →
        renyiLeakage α pMin U = Real.log 2 ∧ renyiLeakage α pMin U < renyiLeakage α pMinTSC U_tsc ∧
        normalizedRenyiLeakage α pMin U = Real.log 2 / Real.log 6 ∧
        normalizedRenyiLeakage α pMinTSC U_tsc = 1 / 2 ∧
        normalizedRenyiLeakage α pMin U < normalizedRenyiLeakage α pMinTSC U_tsc) ∧
      (∀ n n' : Fin 3, S.maximalLeakage pMin n = Real.log (4 / 3) ∧
        (symmetricTSCProtocol 2 3 (by decide) (by decide) (ZMod 2)).maximalLeakage pMinTSC n' =
          Real.log (5 / 3) ∧
        S.maximalLeakage pMin n <
          (symmetricTSCProtocol 2 3 (by decide) (by decide) (ZMod 2)).maximalLeakage
            pMinTSC n') := by
  intro S U pMin pMinTSC U_tsc
  have hNT : Nontrivial (ZMod 2) := ⟨⟨0, 1, by decide⟩⟩
  have hU_cost : ∀ θ : Fin 2, S.expectedDownloadCost θ U = 3 / 2 := fun θ ↦ by
    rw [alt_zmod2_unif_cost (by decide) (by decide) (by decide) (by decide) θ,
      altUniformDownloadCost_def]; norm_num
  have hnorm_tsc : Real.log 3 / Real.log ((3 ^ 2 : ℕ) : ℝ) = 1 / 2 := by
    rw [Nat.cast_pow, Real.log_pow]
    have h3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    norm_num; field_simp [h3]
  have hnorm_lt : Real.log 2 / Real.log 6 < 1 / 2 := by
    have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    rw [div_lt_div_iff₀ (Real.log_pos (by norm_num)) (by norm_num), one_mul, h6]
    linarith [Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) < 3)]
  have hminTSC := tsc_minimum_download_endpoint (N := 3) (K := 2) (by decide) (by decide) (ZMod 2)
  refine ⟨⟨by decide, by decide⟩,
    subsetSumPIRProtocol_isDecodable (by decide) (by decide) (by decide) (ZMod 2),
    fun [MeasurableSpace (SubsetSumQuery 2 1)] [MeasurableSingletonClass (SubsetSumQuery 2 1)] ↦
      subsetSumPIRProtocol_isEntropyCorrect (by decide) (by decide) (by decide) (ZMod 2),
    fun θ m ↦ by
      rw [subsetSumPIRProtocol_optionDownloadCost (K := 2) (N := 3) (L := 1) (by decide) (by decide)
        (by decide) (ZMod 2) θ m]; split_ifs <;> norm_num,
    alt_zmod2_privacy (by decide) (by decide) (by decide),
    fun θ ↦ ⟨hU_cost θ, by rw [hU_cost θ, inv_pirCapacity_3_2]; norm_num⟩,
    fun θ ↦ altOptimalPMF_expectedDownloadCost (by decide) (by decide) (by decide) (by decide)
      (ZMod 2) θ 1 le_rfl (by norm_num),
    fun α hα ↦ ?_, fun n n' ↦ ?_⟩
  · have ha : renyiLeakage α pMin U = Real.log 2 := by
      simpa [pMin, U] using alt_renyiLeakage_one (N := 3) (K := 2) (L := 1) (by decide) (by decide)
        (by decide) hα
    have ht : renyiLeakage α pMinTSC U_tsc = Real.log 3 := by
      simpa [pMinTSC, U_tsc] using hminTSC.2.2.2.2 α hα
    have hna : normalizedRenyiLeakage α pMin U = Real.log 2 / Real.log 6 := by
      simpa [pMin, U] using alt_norm_one_div (N := 3) (K := 2) (L := 1) (by decide) (by decide)
        (by decide) hα
    have hnt : normalizedRenyiLeakage α pMinTSC U_tsc = 1 / 2 := by
      dsimp only [U_tsc]
      rw [tscUniformRef_def, normalizedRenyiLeakage_uniform_eq (by decide),
        ← tscUniformRef_def 3 2 (by decide), ht]
      exact hnorm_tsc
    rw [ha, ht, hna, hnt]
    exact ⟨rfl, Real.log_lt_log (by norm_num) (by norm_num), rfl, rfl, hnorm_lt⟩
  · have ha := alt_maximalLeakage_N3K2L1_eq (ZMod 2) (D := 1) le_rfl (by norm_num) n
    have ht := tsc_maximalLeakage_N3K2_eq (ZMod 2) (D := 1) le_rfl
      (by rw [inv_pirCapacity_3_2]; norm_num) n'
    norm_num at ha ht
    exact ⟨ha, ht, by rw [ha, ht]; exact Real.log_lt_log (by norm_num) (by norm_num)⟩

/-- Concrete instantiation of the $(N = 4, K = 2)$ alternative PIR schemes ($L = 1$ with $M = 8$
and $L = 2$ with $M = 12$) vs. symmetric TSC ($L = 3$ with $M = 16$) on $A = \mathrm{ZMod}\,2$:
exact decodability and entropy correctness, Table IV option costs, uniform download costs
$5 / 4 < 4 / 3 < 3 / 2$, and strict $D = 1$ leakage ordering $\log 2 < \log 3 < \log 4$
(normalized: $1 / 3 < \log 3 / \log 12 < 1 / 2$). -/
theorem alt_example_N4K2_zmod2 :
    let S₁ := subsetSumPIRProtocol 2 4 1 (by decide) (by decide) (ZMod 2)
    let S₂ := subsetSumPIRProtocol 2 4 2 (by decide) (by decide) (ZMod 2)
    let U₁ := altUniformRef 4 2 1 (by decide)
    let U₂ := altUniformRef 4 2 2 (by decide)
    let U₃ := tscUniformRef 4 2 (by decide)
    let p₁ := altOptimalPMF 4 2 1 (by decide) (by decide) (by decide) 1 le_rfl (by norm_num)
    let p₂ := altOptimalPMF 4 2 2 (by decide) (by decide) (by decide) 1 le_rfl (by norm_num)
    let p₃ := tscOptimalPMF 4 2 (by decide) (by decide) 1 le_rfl (by norm_num)
    S₁.IsDecodable ∧ S₂.IsDecodable ∧
      (∀ [MeasurableSpace (SubsetSumQuery 2 1)]
        [MeasurableSingletonClass (SubsetSumQuery 2 1)], S₁.IsEntropyCorrect) ∧
      (∀ [MeasurableSpace (SubsetSumQuery 2 2)]
        [MeasurableSingletonClass (SubsetSumQuery 2 2)], S₂.IsEntropyCorrect) ∧
      (∀ (θ : Fin 2) (m : Fin 8), S₁.optionDownloadCost θ m = if m.1 < 4 then 1 else 2) ∧
      (∀ (θ : Fin 2) (m : Fin 12), S₂.optionDownloadCost θ m = if m.1 < 4 then 2 else 3) ∧
      S₁.HasQueryPrivacy U₁ ∧ S₂.HasQueryPrivacy U₂ ∧
      (∀ θ : Fin 2, S₂.expectedDownloadCost θ U₂ = 4 / 3 ∧
        S₁.expectedDownloadCost θ U₁ = 3 / 2 ∧
        (pirCapacity 4 2)⁻¹ < S₂.expectedDownloadCost θ U₂ ∧
        S₂.expectedDownloadCost θ U₂ < S₁.expectedDownloadCost θ U₁) ∧
      (∀ α : ℝ≥0∞, 0 < α →
        renyiLeakage α p₁ U₁ = Real.log 2 ∧ renyiLeakage α p₂ U₂ = Real.log 3 ∧
        renyiLeakage α p₃ U₃ = Real.log 4 ∧ renyiLeakage α p₁ U₁ < renyiLeakage α p₂ U₂ ∧
        renyiLeakage α p₂ U₂ < renyiLeakage α p₃ U₃ ∧ normalizedRenyiLeakage α p₁ U₁ = 1 / 3 ∧
        normalizedRenyiLeakage α p₂ U₂ = Real.log 3 / Real.log 12 ∧
        normalizedRenyiLeakage α p₃ U₃ = 1 / 2 ∧
        normalizedRenyiLeakage α p₁ U₁ < normalizedRenyiLeakage α p₂ U₂ ∧
        normalizedRenyiLeakage α p₂ U₂ < normalizedRenyiLeakage α p₃ U₃) := by
  intro S₁ S₂ U₁ U₂ U₃ p₁ p₂ p₃
  have hNT : Nontrivial (ZMod 2) := ⟨⟨0, 1, by decide⟩⟩
  have hU₁ : ∀ θ : Fin 2, S₁.expectedDownloadCost θ U₁ = 3 / 2 := fun θ ↦ by
    rw [alt_zmod2_unif_cost (by decide) (by decide) (by decide) (by decide) θ,
      altUniformDownloadCost_def]; norm_num
  have hU₂ : ∀ θ : Fin 2, S₂.expectedDownloadCost θ U₂ = 4 / 3 := fun θ ↦ by
    rw [alt_zmod2_unif_cost (by decide) (by decide) (by decide) (by decide) θ,
      altUniformDownloadCost_def]; norm_num
  have hn₁ : Real.log (((1 + 1) ^ (2 - 1) : ℕ) : ℝ) /
      Real.log ((4 * (1 + 1) ^ (2 - 1) : ℕ) : ℝ) = 1 / 3 := by
    rw [show ((1 + 1) ^ (2 - 1) : ℕ) = 2 by decide,
      show (4 * 2 : ℕ) = 2 ^ 3 by decide, Nat.cast_pow, Real.log_pow]
    have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'; norm_num; field_simp [h2]
  have hn₃ : Real.log 4 / Real.log ((4 ^ 2 : ℕ) : ℝ) = 1 / 2 := by
    rw [Nat.cast_pow, Real.log_pow]
    have h4 : Real.log 4 ≠ 0 := (Real.log_pos (by norm_num)).ne'; norm_num; field_simp [h4]
  have h12 : Real.log 12 = Real.log 4 + Real.log 3 := by
    rw [show (12 : ℝ) = 4 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hn₁₂ : (1 / 3 : ℝ) < Real.log 3 / Real.log 12 := by
    rw [div_lt_div_iff₀ (by norm_num) (Real.log_pos (by norm_num)), one_mul, h12]
    have h4lt9 : Real.log 4 < 2 * Real.log 3 := by
      rw [show (2 : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ 2) by rw [Real.log_pow]; ring]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  have hn₂₃ : Real.log 3 / Real.log 12 < 1 / 2 := by
    rw [div_lt_div_iff₀ (Real.log_pos (by norm_num)) (by norm_num), one_mul, h12]
    linarith [Real.log_lt_log (by norm_num) (by norm_num : (3 : ℝ) < 4)]
  have hminTSC := tsc_minimum_download_endpoint (N := 4) (K := 2) (by decide) (by decide) (ZMod 2)
  refine ⟨subsetSumPIRProtocol_isDecodable (by decide) (by decide) (by decide) (ZMod 2),
    subsetSumPIRProtocol_isDecodable (by decide) (by decide) (by decide) (ZMod 2),
    fun [MeasurableSpace (SubsetSumQuery 2 1)] [MeasurableSingletonClass (SubsetSumQuery 2 1)] ↦
      subsetSumPIRProtocol_isEntropyCorrect (by decide) (by decide) (by decide) (ZMod 2),
    fun [MeasurableSpace (SubsetSumQuery 2 2)] [MeasurableSingletonClass (SubsetSumQuery 2 2)] ↦
      subsetSumPIRProtocol_isEntropyCorrect (by decide) (by decide) (by decide) (ZMod 2),
    fun θ m ↦ by
      rw [subsetSumPIRProtocol_optionDownloadCost (K := 2) (N := 4) (L := 1) (by decide) (by decide)
        (by decide) (ZMod 2) θ m]; split_ifs <;> norm_num,
    fun θ m ↦ by
      rw [subsetSumPIRProtocol_optionDownloadCost (K := 2) (N := 4) (L := 2) (by decide) (by decide)
        (by decide) (ZMod 2) θ m]; split_ifs <;> norm_num,
    alt_zmod2_privacy (by decide) (by decide) (by decide),
    alt_zmod2_privacy (by decide) (by decide) (by decide),
    fun θ ↦ ⟨hU₂ θ, hU₁ θ, by rw [hU₂ θ, inv_pirCapacity_4_2]; norm_num,
      by rw [hU₂ θ, hU₁ θ]; norm_num⟩,
    fun α hα ↦ ?_⟩
  have ha₁ : renyiLeakage α p₁ U₁ = Real.log 2 := by
    simpa [p₁, U₁] using alt_renyiLeakage_one (N := 4) (K := 2) (L := 1) (by decide) (by decide)
      (by decide) hα
  have ha₂ : renyiLeakage α p₂ U₂ = Real.log 3 := by
    simpa [p₂, U₂] using alt_renyiLeakage_one (N := 4) (K := 2) (L := 2) (by decide) (by decide)
      (by decide) hα
  have ha₃ : renyiLeakage α p₃ U₃ = Real.log 4 := by
    simpa [p₃, U₃] using hminTSC.2.2.2.2 α hα
  have hna₁ : normalizedRenyiLeakage α p₁ U₁ = 1 / 3 :=
    (alt_norm_one_div (N := 4) (K := 2) (L := 1) (by decide) (by decide) (by decide) hα).trans hn₁
  have hna₂ : normalizedRenyiLeakage α p₂ U₂ = Real.log 3 / Real.log 12 := by
    simpa [p₂, U₂] using alt_norm_one_div (N := 4) (K := 2) (L := 2) (by decide) (by decide)
      (by decide) hα
  have hna₃ : normalizedRenyiLeakage α p₃ U₃ = 1 / 2 := by
    dsimp only [U₃]
    rw [tscUniformRef_def, normalizedRenyiLeakage_uniform_eq (by decide),
      ← tscUniformRef_def 4 2 (by decide), ha₃]
    simpa using hn₃
  rw [ha₁, ha₂, ha₃, hna₁, hna₂, hna₃]
  exact ⟨rfl, rfl, rfl, Real.log_lt_log (by norm_num) (by norm_num),
    Real.log_lt_log (by norm_num) (by norm_num), rfl, rfl, rfl, hn₁₂, hn₂₃⟩

/-- Joint non-vacuity witness for the alternative PIR scheme on $(N = 3, K = 2, L = 1)$,
$A = \mathrm{ZMod}\,2$, $D = 7 / 6 \in (1, 5 / 4) \subset (1, 4 / 3)$, and $\alpha = 2$:
all operational, optimality, strict-uniqueness, $\alpha = \infty$ converse-failure, and strict
maximal-leakage superiority conditions hold jointly. -/
theorem alt_joint_nonvacuity :
    let mQ : MeasurableSpace (SubsetSumQuery 2 1) := ⊤
    let S := subsetSumPIRProtocol 2 3 1 (by decide) (by decide) (ZMod 2)
    let U := altUniformRef 3 2 1 (by decide)
    let pStar := altOptimalPMF 3 2 1 (by decide) (by decide) (by decide) (7 / 6)
      (by norm_num) (by norm_num)
    let pTSC := tscOptimalPMF 3 2 (by decide) (by decide) (7 / 6) (by norm_num) (by norm_num)
    (1 : ℝ) < 7 / 6 ∧ (7 / 6 : ℝ) < (pirCapacity 3 2)⁻¹ ∧ (pirCapacity 3 2)⁻¹ < 3 / 2 ∧
      S.IsDecodable ∧ S.IsEntropyCorrect ∧
      (∀ θ : Fin 2, S.expectedDownloadCost θ pStar = 7 / 6) ∧
      renyiLeakage (ENNReal.ofReal 2) pStar U = Real.log (13 / 9) ∧
      0 < renyiLeakage (ENNReal.ofReal 2) pStar U ∧
      (∀ (θ : Fin 2) (p : PMF (Fin 6)), S.expectedDownloadCost θ p = 7 / 6 →
        renyiLeakage (ENNReal.ofReal 2) pStar U ≤ renyiLeakage (ENNReal.ofReal 2) p U ∧
          (p ≠ pStar →
            renyiLeakage (ENNReal.ofReal 2) pStar U < renyiLeakage (ENNReal.ofReal 2) p U)) ∧
      (∃ pAlt : PMF (Fin 6), S.expectedDownloadCost 0 pAlt = 7 / 6 ∧
        renyiLeakage ∞ pAlt U = renyiLeakage ∞ pStar U ∧ pAlt ≠ pStar ∧
        renyiLeakage (ENNReal.ofReal 2) pStar U < renyiLeakage (ENNReal.ofReal 2) pAlt U) ∧
      (∀ n n' : Fin 3, S.maximalLeakage pStar n = Real.log (11 / 9) ∧
        (symmetricTSCProtocol 2 3 (by decide) (by decide) (ZMod 2)).maximalLeakage pTSC n' =
          Real.log (4 / 3) ∧
        S.maximalLeakage pStar n <
          (symmetricTSCProtocol 2 3 (by decide) (by decide) (ZMod 2)).maximalLeakage pTSC n') := by
  intro mQ S U pStar pTSC
  have hNT : Nontrivial (ZMod 2) := ⟨⟨0, 1, by decide⟩⟩
  have hD₁ : (1 : ℝ) < 7 / 6 := by norm_num
  have hDu : (7 / 6 : ℝ) < (pirCapacity 3 2)⁻¹ := by rw [inv_pirCapacity_3_2]; norm_num
  have hCapAlt : (pirCapacity 3 2)⁻¹ < 3 / 2 := by rw [inv_pirCapacity_3_2]; norm_num
  have hval : renyiLeakage (ENNReal.ofReal 2) pStar U = Real.log (13 / 9) := by
    have htr := alt_tradeoff_ofReal (N := 3) (K := 2) (L := 1) (by decide) (by decide) (by decide)
      (α := 2) (D := 7 / 6) (by norm_num) (by norm_num) hD₁.le
      (by rw [altUniformDownloadCost_def]; norm_num)
    dsimp only [pStar, U]
    rw [htr]; norm_num; rw [← Real.log_mul (by norm_num) (by norm_num)]; congr 1; norm_num
  have hpos : 0 < renyiLeakage (ENNReal.ofReal 2) pStar U := by
    rw [hval]; exact Real.log_pos (by norm_num)
  obtain ⟨pAlt, hpAltCost, hpAltTop, hpAltNe, hpAltLt⟩ :=
    alt_exists_maxDiv_minimizer_ne (K := 2) (N := 3) (L := 1) (by decide) (by decide) (by decide)
      (by decide) (ZMod 2) 0 hD₁ (by rw [altUniformDownloadCost_def]; norm_num)
  refine ⟨hD₁, hDu, hCapAlt,
    subsetSumPIRProtocol_isDecodable (by decide) (by decide) (by decide) (ZMod 2),
    subsetSumPIRProtocol_isEntropyCorrect (by decide) (by decide) (by decide) (ZMod 2),
    fun θ ↦ altOptimalPMF_expectedDownloadCost (by decide) (by decide) (by decide) (by decide)
      (ZMod 2) θ (7 / 6) (by norm_num) (by norm_num),
    hval, hpos, fun θ p hpD ↦ ?_, ⟨pAlt, hpAltCost, hpAltTop, hpAltNe, hpAltLt 2 (by norm_num)⟩,
    fun n n' ↦ ?_⟩
  · have hle := alt_renyiLeakage_min_ofReal (by decide) (by decide) (by decide) (by decide)
      (ZMod 2) θ (D := 7 / 6) (by norm_num) (by norm_num) (α := 2) (by norm_num) hpD
    refine ⟨hle, fun hne ↦ lt_of_le_of_ne hle fun hEq ↦ hne ?_⟩
    exact (alt_renyiLeakage_eq_min_ofReal_iff (by decide) (by decide) (by decide) (by decide)
      (ZMod 2) θ (D := 7 / 6) (by norm_num) (by norm_num) (α := 2) (by norm_num) hpD).1 hEq.symm
  · have ha := alt_maximalLeakage_N3K2L1_eq (ZMod 2) (D := 7 / 6) (by norm_num) (by norm_num) n
    have ht := tsc_maximalLeakage_N3K2_eq (ZMod 2) (D := 7 / 6) (by norm_num) hDu.le n'
    norm_num at ha ht
    exact ⟨ha, ht, by rw [ha, ht]; exact Real.log_lt_log (by norm_num) (by norm_num)⟩

end Papers.arxiv_2105_08114
