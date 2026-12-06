module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingao Yuan, Zuofeng Shang, "Heterogeneous
   Dense Subhypergraph Detection", arXiv:2104.04047 (v1), https://arxiv.org/abs/2104.04047.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04047.RankOne
public import Papers.arxiv_2104_04047.ScanTest

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Adaptive Scan Statistic, Signal-Maximizing Subset Lower Bound, and Plug-In Consistency

This module formalizes the modified (adaptive) scan statistic $\widehat{T}_n$, the lower bound
$|D^*_S| \ge n^{1 / (m + 1)}$ on the signal-maximizing subhypergraph under rank-1 heterogeneity,
the diagonal remainder asymptotic bound, the cross-cut expectation asymptotics, and the uniform
relative consistency of the plug-in estimator $\widehat{p}_{D, m}$ from Section 3 and Section 4 of
Mingao Yuan and Zuofeng Shang, *Heterogeneous Dense Subhypergraph Detection*
(`arXiv:2104.04047v1`).

## Main declarations

- `Papers.arxiv_2104_04047.adaptiveSubsetScanStat`, `Papers.arxiv_2104_04047.adaptiveScanStat`,
  `Papers.arxiv_2104_04047.adaptiveScanTest`: modified scan statistics $\widehat{T}_D$,
  $\widehat{T}_n$ and adaptive scan test.
- `Papers.arxiv_2104_04047.rank1lemma1_card_optimalSignalSubset_ge`: lower bound
  $|D^*_S| \ge n^{1 / (m + 1)}$ on the signal-maximizing subset under rank-1 heterogeneity.
- `Papers.arxiv_2104_04047.rank1_nonInjectiveWeightSum_div_nullExpectedEdges_tendsto_zero`,
  `Papers.arxiv_2104_04047.rank1_weightSum_pow_div_nullExpectedEdges_tendsto_one`,
  `Papers.arxiv_2104_04047.nullExpectedOddCut`, `Papers.arxiv_2104_04047.idealOddCutWeightSum`,
  `Papers.arxiv_2104_04047.adaptiveRootDiff_ideal_eq_weightSum_pow_div_factorial`,
  `Papers.arxiv_2104_04047.rank1_nullExpectedOddCut_div_tendsto_one`: diagonal remainder
  bounds, idealized cut weight sum identity, and cross-cut expectation ratio convergence.

## Source correspondence

- `main.tex`:
  - Section 3 (`main.tex:371–384`, Eq. (15)):
    `adaptiveSubsetScanStat`, `adaptiveScanStat`, `adaptiveScanTest`, `nullExpectedOddCut`,
    `idealOddCutWeightSum`, `adaptiveRootDiff_ideal_eq_weightSum_pow_div_factorial`.
  - Section 4 (Lemma 4.4 and Lemma 4.6, `main.tex:586–675`):
    `rank1lemma1_card_optimalSignalSubset_ge`,
    `rank1_nonInjectiveWeightSum_div_nullExpectedEdges_tendsto_zero`,
    `rank1_weightSum_pow_div_nullExpectedEdges_tendsto_one`,
    `rank1_nullExpectedOddCut_div_tendsto_one`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ProbabilityTheory unitInterval ENNReal NNReal Topology

namespace Papers.arxiv_2104_04047

/-! ### 1. Modified scan statistic $\widehat{T}_D, \widehat{T}_n$ and adaptive scan test -/

section AdaptiveScanStatistic

/-- `adaptiveEdgeEstimator D ω` is bounded above by `regAdaptiveEdgeEstimator D ω`. -/
theorem adaptiveEdgeEstimator_le_regAdaptiveEdgeEstimator {m N : ℕ} (D : Finset (Fin N))
    (ω : HypergraphSample m N) :
    adaptiveEdgeEstimator D ω ≤ regAdaptiveEdgeEstimator D ω := by
  rw [regAdaptiveEdgeEstimator_def]
  exact le_max_left _ _

/-- The regularization floor is bounded above by `regAdaptiveEdgeEstimator D ω`. -/
theorem regFloor_le_regAdaptiveEdgeEstimator {m N : ℕ} (D : Finset (Fin N))
    (ω : HypergraphSample m N) :
    ((D.card : ℝ) ^ m / (N : ℝ) ^ (m - 1)) * (Real.log ((N : ℝ) / (D.card : ℝ))) ^ (2 * m) ≤
      regAdaptiveEdgeEstimator D ω := by
  rw [regAdaptiveEdgeEstimator_def]
  exact le_max_right _ _

/-- For every subset `D : Finset (Fin N)`, `0 ≤ regAdaptiveEdgeEstimator D ω`. -/
theorem regAdaptiveEdgeEstimator_nonneg {m N : ℕ} (D : Finset (Fin N))
    (ω : HypergraphSample m N) : 0 ≤ regAdaptiveEdgeEstimator D ω := by
  refine le_trans ?_ (regFloor_le_regAdaptiveEdgeEstimator D ω)
  have hpow_even : 0 ≤ (Real.log ((N : ℝ) / (D.card : ℝ))) ^ (2 * m) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) m
  exact mul_nonneg
    (div_nonneg (pow_nonneg (Nat.cast_nonneg _) m) (pow_nonneg (Nat.cast_nonneg _) (m - 1)))
    hpow_even

/-- The modified (adaptive) subhypergraph scan statistic $\widehat{T}_D(\omega)$. -/
@[nolint defsWithUnderscore]
noncomputable def adaptiveSubsetScanStat {m N : ℕ} (D : Finset (Fin N))
    (ω : HypergraphSample m N) : ℝ :=
  (regAdaptiveEdgeEstimator D ω *
      klRate (max (subEdgeCount D ω / regAdaptiveEdgeEstimator D ω - 1) 0)) /
    ((D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ)))

/-- Definitional unfolding of `adaptiveSubsetScanStat`. -/
theorem adaptiveSubsetScanStat_def {m N : ℕ} (D : Finset (Fin N)) (ω : HypergraphSample m N) :
    adaptiveSubsetScanStat D ω =
      (regAdaptiveEdgeEstimator D ω *
          klRate (max (subEdgeCount D ω / regAdaptiveEdgeEstimator D ω - 1) 0)) /
        ((D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ))) := by
  rfl

/-- On the empty vertex subset `∅`, `adaptiveSubsetScanStat ∅ ω = 0`. -/
@[simp, grind =]
theorem adaptiveSubsetScanStat_empty {m N : ℕ} (ω : HypergraphSample m N) :
    adaptiveSubsetScanStat (∅ : Finset (Fin N)) ω = 0 := by
  simp [adaptiveSubsetScanStat_def]

/-- When `D.card < m`, `adaptiveSubsetScanStat D ω = 0` because `subEdgeCount D ω = 0`. -/
theorem adaptiveSubsetScanStat_eq_zero_of_card_lt {m N : ℕ} {D : Finset (Fin N)}
    (hD : D.card < m) (ω : HypergraphSample m N) :
    adaptiveSubsetScanStat D ω = 0 := by
  rw [adaptiveSubsetScanStat_def, subEdgeCount_eq_zero_of_card_lt hD ω, zero_div, zero_sub,
    show max (-1 : ℝ) 0 = 0 from max_eq_right (by norm_num), klRate_zero, mul_zero, zero_div]

/-- When `D.card = N`, `adaptiveSubsetScanStat D ω = 0` (since $\log(N / |D|) = 0$). -/
theorem adaptiveSubsetScanStat_eq_zero_of_card_eq {m N : ℕ} {D : Finset (Fin N)}
    (hD : D.card = N) (ω : HypergraphSample m N) :
    adaptiveSubsetScanStat D ω = 0 := by
  rw [adaptiveSubsetScanStat_def, hD]
  by_cases hN : N = 0 <;> simp [hN, div_self]

/-- For every subset `D : Finset (Fin N)` with `D.card ≤ N`, `0 ≤ adaptiveSubsetScanStat D ω`. -/
theorem adaptiveSubsetScanStat_nonneg {m N : ℕ} {D : Finset (Fin N)} (hDN : D.card ≤ N)
    (ω : HypergraphSample m N) : 0 ≤ adaptiveSubsetScanStat D ω := by
  by_cases hD0 : D.card = 0
  · simp [adaptiveSubsetScanStat_def, hD0]
  · have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD0)
    rw [adaptiveSubsetScanStat_def]
    exact div_nonneg
      (mul_nonneg (regAdaptiveEdgeEstimator_nonneg D ω) (klRate_nonneg (le_max_right _ _)))
      (mul_nonneg hD_pos.le (Real.log_nonneg ((one_le_div hD_pos).mpr (by exact_mod_cast hDN))))

/-- **Perspective monotonicity upper bound on $\widehat{T}_D$**: if `D.card ≤ N` and
`0 < a ≤ regAdaptiveEdgeEstimator D ω`, then replacing `regAdaptiveEdgeEstimator D ω` by `a` in
$\widehat{T}_D(\omega)$ does not decrease the statistic. -/
theorem adaptiveSubsetScanStat_le_of_le_regAdaptiveEdgeEstimator {m N : ℕ} {D : Finset (Fin N)}
    (hDN : D.card ≤ N) (ω : HypergraphSample m N) {a : ℝ} (ha : 0 < a)
    (hle : a ≤ regAdaptiveEdgeEstimator D ω) :
    adaptiveSubsetScanStat D ω ≤
      (a * klRate (max (subEdgeCount D ω / a - 1) 0)) /
        ((D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ))) := by
  by_cases hD0 : D.card = 0
  · simp [adaptiveSubsetScanStat_def, hD0]
  · have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD0)
    rw [adaptiveSubsetScanStat_def]
    exact div_le_div_of_nonneg_right
      (antitoneOn_mul_klRate_posPart_div_sub_one (subEdgeCount_nonneg D ω) ha hle)
      (mul_nonneg hD_pos.le (Real.log_nonneg ((one_le_div hD_pos).mpr (by exact_mod_cast hDN))))

/-- **Perspective monotonicity lower bound on $\widehat{T}_D$**: if `D.card ≤ N` and
`0 < regAdaptiveEdgeEstimator D ω ≤ a`, then replacing `regAdaptiveEdgeEstimator D ω` by `a` in
$\widehat{T}_D(\omega)$ does not increase the statistic. -/
theorem le_adaptiveSubsetScanStat_of_regAdaptiveEdgeEstimator_le {m N : ℕ} {D : Finset (Fin N)}
    (hDN : D.card ≤ N) (ω : HypergraphSample m N) {a : ℝ}
    (hreg : 0 < regAdaptiveEdgeEstimator D ω) (hle : regAdaptiveEdgeEstimator D ω ≤ a) :
    (a * klRate (max (subEdgeCount D ω / a - 1) 0)) /
        ((D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ))) ≤
      adaptiveSubsetScanStat D ω := by
  by_cases hD0 : D.card = 0
  · simp [adaptiveSubsetScanStat_def, hD0]
  · have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD0)
    rw [adaptiveSubsetScanStat_def]
    exact div_le_div_of_nonneg_right
      (antitoneOn_mul_klRate_posPart_div_sub_one (subEdgeCount_nonneg D ω) hreg hle)
      (mul_nonneg hD_pos.le (Real.log_nonneg ((one_le_div hD_pos).mpr (by exact_mod_cast hDN))))

/-- When `m ≤ D.card`, `D.card ≤ N`, and `0 < nullExpectedEdges p D ≤ regAdaptiveEdgeEstimator D ω`,
`adaptiveSubsetScanStat D ω ≤ subsetScanStat p D ω`. -/
theorem adaptiveSubsetScanStat_le_subsetScanStat_of_le {m N : ℕ} (p : Hyperedge m N → unitInterval)
    {D : Finset (Fin N)} (hDm : m ≤ D.card) (hDN : D.card ≤ N) (ω : HypergraphSample m N)
    (hexp : 0 < nullExpectedEdges p D)
    (hle : nullExpectedEdges p D ≤ regAdaptiveEdgeEstimator D ω) :
    adaptiveSubsetScanStat D ω ≤ subsetScanStat p D ω := by
  rw [subsetScanStat_eq_nullExpectedEdges_mul_klRate_div p hDm ω]
  exact adaptiveSubsetScanStat_le_of_le_regAdaptiveEdgeEstimator hDN ω hexp hle

/-- The modified (adaptive) hypergraphic scan statistic
$$\widehat{T}_n(\omega) = \max_{D \subseteq [N], \, |D| \le n} \widehat{T}_D(\omega).$$ -/
@[nolint defsWithUnderscore]
noncomputable def adaptiveScanStat {m N : ℕ} (n : ℕ) (ω : HypergraphSample m N) : ℝ :=
  sSup ((fun D ↦ adaptiveSubsetScanStat D ω) '' {D : Finset (Fin N) | D.card ≤ n})

/-- Definitional unfolding of `adaptiveScanStat`. -/
theorem adaptiveScanStat_def {m N : ℕ} (n : ℕ) (ω : HypergraphSample m N) :
    adaptiveScanStat n ω =
      sSup ((fun D ↦ adaptiveSubsetScanStat D ω) '' {D : Finset (Fin N) | D.card ≤ n}) := by
  rfl

/-- For `D.card ≤ n`, `adaptiveSubsetScanStat D ω ≤ adaptiveScanStat n ω`. -/
theorem le_adaptiveScanStat {m N n : ℕ} {D : Finset (Fin N)} (hD : D.card ≤ n)
    (ω : HypergraphSample m N) : adaptiveSubsetScanStat D ω ≤ adaptiveScanStat n ω :=
  le_csSup (Set.toFinite _).bddAbove ⟨D, hD, rfl⟩

/-- Upper bound criterion for `adaptiveScanStat n ω`. -/
theorem adaptiveScanStat_le_of_forall {m N : ℕ} (n : ℕ) (ω : HypergraphSample m N) {B : ℝ}
    (hB : ∀ D : Finset (Fin N), D.card ≤ n → adaptiveSubsetScanStat D ω ≤ B) :
    adaptiveScanStat n ω ≤ B := by
  have hempty : (∅ : Finset (Fin N)) ∈ {D : Finset (Fin N) | D.card ≤ n} := by simp
  rw [adaptiveScanStat_def]
  refine csSup_le ⟨adaptiveSubsetScanStat ∅ ω, ⟨∅, hempty, rfl⟩⟩ ?_
  rintro _ ⟨D, hD, rfl⟩
  exact hB D hD

/-- `adaptiveScanStat n ω` is nonnegative. -/
theorem adaptiveScanStat_nonneg {m N : ℕ} (n : ℕ) (ω : HypergraphSample m N) :
    0 ≤ adaptiveScanStat n ω := by
  simpa using le_adaptiveScanStat (D := (∅ : Finset (Fin N))) (Nat.zero_le n) ω

/-- The supremum in `adaptiveScanStat n ω` is attained by some subset `D` with `D.card ≤ n`. -/
theorem exists_card_le_and_adaptiveSubsetScanStat_eq_adaptiveScanStat {m N : ℕ} (n : ℕ)
    (ω : HypergraphSample m N) :
    ∃ D : Finset (Fin N), D.card ≤ n ∧ adaptiveSubsetScanStat D ω = adaptiveScanStat n ω := by
  let A : Set ℝ := (fun D ↦ adaptiveSubsetScanStat D ω) '' {D : Finset (Fin N) | D.card ≤ n}
  have hempty : (∅ : Finset (Fin N)) ∈ {D : Finset (Fin N) | D.card ≤ n} := by simp
  rcases (Set.toFinite A).isCompact.sSup_mem ⟨adaptiveSubsetScanStat ∅ ω, ⟨∅, hempty, rfl⟩⟩ with
    ⟨D, hD, hEq⟩
  exact ⟨D, hD, hEq⟩

/-- The modified (adaptive) scan test $\mathbb{I}(\widehat{T}_n(\omega) \ge \tau)$. -/
@[nolint defsWithUnderscore]
noncomputable def adaptiveScanTest {m N : ℕ} (n : ℕ) (τ : ℝ) (ω : HypergraphSample m N) : ℕ :=
  if τ ≤ adaptiveScanStat n ω then 1 else 0

/-- Definitional unfolding of `adaptiveScanTest`. -/
theorem adaptiveScanTest_def {m N : ℕ} (n : ℕ) (τ : ℝ) (ω : HypergraphSample m N) :
    adaptiveScanTest n τ ω = if τ ≤ adaptiveScanStat n ω then 1 else 0 := by
  rfl

/-- `adaptiveScanTest n τ ω = 1` if and only if `τ ≤ adaptiveScanStat n ω`. -/
@[simp, grind =]
theorem adaptiveScanTest_eq_one_iff {m N : ℕ} (n : ℕ) (τ : ℝ) (ω : HypergraphSample m N) :
    adaptiveScanTest n τ ω = 1 ↔ τ ≤ adaptiveScanStat n ω := by
  simp [adaptiveScanTest_def]

/-- `adaptiveScanTest n τ ω = 0` if and only if `adaptiveScanStat n ω < τ`. -/
@[simp, grind =]
theorem adaptiveScanTest_eq_zero_iff {m N : ℕ} (n : ℕ) (τ : ℝ) (ω : HypergraphSample m N) :
    adaptiveScanTest n τ ω = 0 ↔ adaptiveScanStat n ω < τ := by
  simp [adaptiveScanTest_def]

end AdaptiveScanStatistic

/-! ### 2. Lower bound $|D^*_S| \ge n^{1 / (m + 1)}$ under rank-1 heterogeneity -/

section OptimalSubsetLowerBound

/-- Under `RankOneHeterogeneityCond`, eventually `0 < wMin (W k)`. -/
theorem RankOneHeterogeneityCond.eventually_wMin_pos {m : ℕ} {N n : ℕ → ℕ}
    {W : ∀ k, Fin (N k) → unitInterval} {δm : ℝ}
    (hRank1 : RankOneHeterogeneityCond (m := m) W n δm) :
    ∀ᶠ k in Filter.atTop, 0 < wMin (W k) := by
  rw [rankOneHeterogeneityCond_def] at hRank1
  exact hRank1.2.1

/-- Under `RankOneHeterogeneityCond`, $(W_{\max} / W_{\min})^m / n_k^{m / (m + 1)} \to 0$. -/
theorem RankOneHeterogeneityCond.tendsto_wMax_div_wMin_pow_div_rpow {m : ℕ} {N n : ℕ → ℕ}
    {W : ∀ k, Fin (N k) → unitInterval} {δm : ℝ}
    (hn : ∀ᶠ k in Filter.atTop, 1 ≤ n k ∧ n k < N k)
    (hRank1 : RankOneHeterogeneityCond (m := m) W n δm) :
    Filter.Tendsto
      (fun k ↦ (wMax (W k) / wMin (W k)) ^ m / (n k : ℝ) ^ ((m : ℝ) / ((m : ℝ) + 1)))
      Filter.atTop (nhds 0) := by
  rw [rankOneHeterogeneityCond_def] at hRank1
  refine squeeze_zero' (Eventually.of_forall fun k ↦
    div_nonneg (pow_nonneg (div_nonneg (wMax_nonneg _) (wMin_nonneg _)) m)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_ hRank1.2.2
  filter_upwards [hn, hRank1.2.1] with k ⟨hn1, hnN⟩ hwMin
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hn1
  have hN_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_le_div_of_nonneg_left (pow_nonneg (div_nonneg (wMax_nonneg _) (wMin_nonneg _)) m)
    (lt_min (Real.rpow_pos_of_pos hn_pos _)
      (mul_pos (pow_pos hwMin m) (Real.rpow_pos_of_pos (div_pos hN_pos hn_pos) _)))
    (min_le_left _ _)

/-- Under `RankOneHeterogeneityCond`,
$(W_{\max} / W_{\min})^m / (W_{\min}^m (N_k / n_k)^{m - 1 - \delta_m}) \to 0$. -/
theorem RankOneHeterogeneityCond.tendsto_wMax_div_wMin_pow_div_wMin_mul_rpow {m : ℕ} {N n : ℕ → ℕ}
    {W : ∀ k, Fin (N k) → unitInterval} {δm : ℝ}
    (hn : ∀ᶠ k in Filter.atTop, 1 ≤ n k ∧ n k < N k)
    (hRank1 : RankOneHeterogeneityCond (m := m) W n δm) :
    Filter.Tendsto
      (fun k ↦ (wMax (W k) / wMin (W k)) ^ m /
        ((wMin (W k)) ^ m * ((N k : ℝ) / (n k : ℝ)) ^ ((m : ℝ) - 1 - δm)))
      Filter.atTop (nhds 0) := by
  rw [rankOneHeterogeneityCond_def] at hRank1
  refine squeeze_zero' (Eventually.of_forall fun k ↦
    div_nonneg (pow_nonneg (div_nonneg (wMax_nonneg _) (wMin_nonneg _)) m)
      (mul_nonneg (pow_nonneg (wMin_nonneg _) m)
        (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)))
    ?_ hRank1.2.2
  filter_upwards [hn, hRank1.2.1] with k ⟨hn1, hnN⟩ hwMin
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hn1
  have hN_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_le_div_of_nonneg_left (pow_nonneg (div_nonneg (wMax_nonneg _) (wMin_nonneg _)) m)
    (lt_min (Real.rpow_pos_of_pos hn_pos _)
      (mul_pos (pow_pos hwMin m) (Real.rpow_pos_of_pos (div_pos hN_pos hn_pos) _)))
    (min_le_right _ _)

/-- Under `RankOneHeterogeneityCond`, $(n_k / N_k) (W_{\max} / W_{\min}) \to 0$. -/
theorem RankOneHeterogeneityCond.tendsto_div_mul_wMax_div_wMin {m : ℕ} (hm : 2 ≤ m)
    {N n : ℕ → ℕ} {W : ∀ k, Fin (N k) → unitInterval} {δm : ℝ}
    (hn : ∀ k, m ≤ n k ∧ n k < N k)
    (hRank1 : RankOneHeterogeneityCond (m := m) W n δm) :
    Filter.Tendsto (fun k ↦ ((n k : ℝ) / (N k : ℝ)) * (wMax (W k) / wMin (W k)))
      Filter.atTop (nhds 0) := by
  have hm1 : 1 ≤ m := by omega
  have hhn1 : ∀ᶠ k in Filter.atTop, 1 ≤ n k ∧ n k < N k :=
    Eventually.of_forall fun k ↦ ⟨hm1.trans (hn k).1, (hn k).2⟩
  have hbranch2 := hRank1.tendsto_wMax_div_wMin_pow_div_wMin_mul_rpow hhn1
  have hRank_unfold := hRank1
  rw [rankOneHeterogeneityCond_def] at hRank_unfold
  have hexp_le : (m : ℝ) - 1 - δm ≤ (m : ℝ) := by
    have h1 := hRank_unfold.1
    split_ifs at h1
    · linarith
    · linarith [h1.1]
  have hpow_tendsto :
      Filter.Tendsto
        (fun k ↦ (((n k : ℝ) / (N k : ℝ)) * (wMax (W k) / wMin (W k))) ^ m)
        Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun k ↦
      pow_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (div_nonneg (wMax_nonneg _) (wMin_nonneg _))) m) ?_ hbranch2
    filter_upwards [hRank1.eventually_wMin_pos] with k hwMin
    have hN_pos_nat : 0 < N k := by have := (hn k).2; omega
    have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hm1.trans (hn k).1)
    have hN_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr hN_pos_nat
    have hNn_ge1 : (1 : ℝ) ≤ (N k : ℝ) / (n k : ℝ) :=
      (one_le_div hn_pos).mpr (by exact_mod_cast (hn k).2.le)
    have hrpow_le :
        ((N k : ℝ) / (n k : ℝ)) ^ ((m : ℝ) - 1 - δm) ≤ ((N k : ℝ) / (n k : ℝ)) ^ m := by
      rw [← Real.rpow_natCast ((N k : ℝ) / (n k : ℝ)) m]
      exact Real.rpow_le_rpow_of_exponent_le hNn_ge1 hexp_le
    have hwMin_pow_le : (wMin (W k)) ^ m ≤ 1 :=
      pow_le_one₀ hwMin.le ((wMin_le (W k) ⟨0, hN_pos_nat⟩).trans (unitInterval.le_one _))
    have hden_le :
        (wMin (W k)) ^ m * ((N k : ℝ) / (n k : ℝ)) ^ ((m : ℝ) - 1 - δm) ≤
          ((N k : ℝ) / (n k : ℝ)) ^ m := by
      simpa using mul_le_mul hwMin_pow_le hrpow_le (Real.rpow_nonneg (by positivity) _) zero_le_one
    have halg :
        (((n k : ℝ) / (N k : ℝ)) * (wMax (W k) / wMin (W k))) ^ m =
          (wMax (W k) / wMin (W k)) ^ m / ((N k : ℝ) / (n k : ℝ)) ^ m := by
      rw [mul_pow, div_pow ((n k : ℝ)), div_pow ((N k : ℝ)), div_div_eq_mul_div,
        mul_comm ((n k : ℝ) ^ m / _), mul_div_assoc]
    rw [halg]
    exact div_le_div_of_nonneg_left (pow_nonneg (div_nonneg (wMax_nonneg _) hwMin.le) m)
      (mul_pos (pow_pos hwMin m) (Real.rpow_pos_of_pos (div_pos hN_pos hn_pos) _)) hden_le
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hrpow := hpow_tendsto.rpow_const (Or.inr (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ)))
  rw [Real.zero_rpow (by positivity)] at hrpow
  refine hrpow.congr fun k ↦ ?_
  have hbase_nonneg : 0 ≤ ((n k : ℝ) / (N k : ℝ)) * (wMax (W k) / wMin (W k)) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (wMax_nonneg _) (wMin_nonneg _))
  rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nonneg, mul_one_div_cancel hm_pos.ne',
    Real.rpow_one]

private lemma choose_div_le_pow_div_factorial {d m : ℕ} (hm : 1 ≤ m) :
    (d.choose m : ℝ) / (d : ℝ) ≤ (d : ℝ) ^ (m - 1) / (m.factorial : ℝ) := by
  by_cases hd0 : d = 0
  · subst hd0
    simp only [Nat.choose_eq_zero_of_lt hm, Nat.cast_zero, zero_div]
    exact div_nonneg (pow_nonneg le_rfl _) (Nat.cast_nonneg _)
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hnat : d.choose m * m.factorial ≤ d ^ m := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow d m
    have hpow : (d : ℝ) ^ m = (d : ℝ) ^ (m - 1) * (d : ℝ) := by
      rw [← pow_succ]
      congr 1
      omega
    rw [div_le_div_iff₀ hd_pos hfact_pos, ← hpow]
    exact_mod_cast hnat

private lemma pow_div_two_mul_factorial_le_choose_div {d m : ℕ} (hm : 1 ≤ m) (hd : 2 * m ≤ d) :
    (d : ℝ) ^ (m - 1) / ((2 : ℝ) ^ m * (m.factorial : ℝ)) ≤ (d.choose m : ℝ) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hdesc : ((d : ℝ) / 2) ^ m ≤ (d.choose m : ℝ) * (m.factorial : ℝ) := by
    have hprod_eq :
        ((d.choose m : ℝ) * (m.factorial : ℝ)) =
          ∏ i ∈ Finset.range m, ((d - i : ℕ) : ℝ) := by
      have hnat : d.choose m * m.factorial = ∏ i ∈ Finset.range m, (d - i) := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
      exact_mod_cast hnat
    rw [hprod_eq, show ((d : ℝ) / 2) ^ m = ∏ _i ∈ Finset.range m, ((d : ℝ) / 2) by
      rw [Finset.prod_const, Finset.card_range]]
    gcongr with i hi
    have hi_lt : i < m := Finset.mem_range.mp hi
    have hle_real : (d : ℝ) ≤ 2 * ((d - i : ℕ) : ℝ) := by
      exact_mod_cast (by omega : d ≤ 2 * (d - i))
    linarith
  have hpow : (d : ℝ) ^ m = (d : ℝ) * (d : ℝ) ^ (m - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [div_pow, div_le_iff₀ h2_pos, hpow] at hdesc
  rw [div_le_div_iff₀ (mul_pos h2_pos hfact_pos) hd_pos]
  linarith

/-- **Lower bound $|D^*_S| \ge n^{1 / (m + 1)}$ under rank-1 heterogeneity**: under
`RankOneHeterogeneityCond`, $n_k \to \infty$, and $n_k / N_k \to 0$, eventually for every subset
$S \subseteq \mathrm{Fin}\ N_k$ with $|S| = n_k$, the signal-maximizing subset $D^*_S$ satisfies
$n_k^{1 / (m + 1)} \le |D^*_S|$. -/
theorem rank1lemma1_card_optimalSignalSubset_ge {m : ℕ} (hm : 2 ≤ m) {N n : ℕ → ℕ}
    (W : ∀ k, Fin (N k) → unitInterval) {δm : ℝ} (hn : ∀ k, m ≤ n k ∧ n k < N k)
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hnoN : Filter.Tendsto (fun k ↦ (n k : ℝ) / (N k : ℝ)) Filter.atTop (nhds 0))
    (hRank1 : RankOneHeterogeneityCond (m := m) W n δm) :
    ∀ᶠ k in Filter.atTop, ∀ S : Finset (Fin (N k)), S.card = n k →
      (n k : ℝ) ^ (1 / ((m : ℝ) + 1)) ≤
        ((optimalSignalSubset (rankOneProb (m := m) (W k)) S).card : ℝ) := by
  have hm1 : 1 ≤ m := by omega
  have hhn1 : ∀ᶠ k in Filter.atTop, 1 ≤ n k ∧ n k < N k :=
    Eventually.of_forall fun k ↦ ⟨hm1.trans (hn k).1, (hn k).2⟩
  have hratio_ev := (hRank1.tendsto_wMax_div_wMin_pow_div_rpow hhn1).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ m))
  filter_upwards [hratio_ev, hn_top.eventually (Filter.eventually_ge_atTop (2 * m)),
    hnoN.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hRank1.eventually_wMin_pos] with k hrat hn2m hnoNk hwMin S hS
  by_contra hlt
  push Not at hlt
  let D := optimalSignalSubset (rankOneProb (m := m) (W k)) S
  have hDn : D.card ≤ n k := hS ▸ optimalSignalSubset_card_le (rankOneProb (m := m) (W k)) S
  have hN_pos_nat : 0 < N k := by have := (hn k).2; omega
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  have hNn_gt_two : 2 < (N k : ℝ) / (n k : ℝ) := by
    have := (div_lt_iff₀ hN_pos).mp hnoNk
    exact (lt_div_iff₀ hn_pos).mpr (by linarith)
  have hlog_Nn_pos : 0 < Real.log ((N k : ℝ) / (n k : ℝ)) := Real.log_pos (by linarith)
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hS_sig_ge :
      ((n k : ℝ) ^ (m - 1) / ((2 : ℝ) ^ m * (m.factorial : ℝ))) *
          ((wMin (W k)) ^ m / Real.log ((N k : ℝ) / (n k : ℝ))) ≤
        subsetSignalRatio (rankOneProb (m := m) (W k)) S := by
    rw [subsetSignalRatio_def, hS]
    exact mul_le_mul (pow_div_two_mul_factorial_le_choose_div hm1 hn2m)
      (div_le_div_of_nonneg_right (edgeRate_rankOneProb_ge_wMin_pow (W k)
        (by rw [hS]; exact (hn k).1)) hlog_Nn_pos.le)
      (div_nonneg (pow_nonneg hwMin.le m) hlog_Nn_pos.le)
      (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
  have hS_sig_pos : 0 < subsetSignalRatio (rankOneProb (m := m) (W k)) S :=
    lt_of_lt_of_le (mul_pos (div_pos (pow_pos hn_pos (m - 1)) (mul_pos h2_pos hfact_pos))
      (div_pos (pow_pos hwMin m) hlog_Nn_pos)) hS_sig_ge
  have hS_le_D :=
    subsetSignalRatio_le_optimalSignalSubset (rankOneProb (m := m) (W k)) (Finset.Subset.refl S)
  by_cases hDm : m ≤ D.card
  · have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr (hm1.trans hDm)
    have hlog_le :
        Real.log ((N k : ℝ) / (n k : ℝ)) ≤ Real.log ((N k : ℝ) / (D.card : ℝ)) :=
      Real.log_le_log (div_pos hN_pos hn_pos)
        (div_le_div_of_nonneg_left hN_pos.le hD_pos (by exact_mod_cast hDn))
    have hD_pow_lt :
        (D.card : ℝ) ^ (m - 1) < ((n k : ℝ) ^ (1 / ((m : ℝ) + 1))) ^ (m - 1) :=
      pow_lt_pow_left₀ hlt hD_pos.le (by omega)
    have hD_sig_le :
        subsetSignalRatio (rankOneProb (m := m) (W k)) D ≤
          ((D.card : ℝ) ^ (m - 1) / (m.factorial : ℝ)) *
            ((wMax (W k)) ^ m / Real.log ((N k : ℝ) / (n k : ℝ))) := by
      rw [subsetSignalRatio_def]
      exact mul_le_mul (choose_div_le_pow_div_factorial hm1)
        (div_le_div₀ (pow_nonneg (wMax_nonneg _) m) (edgeRate_rankOneProb_le_wMax_pow (W k) D)
          hlog_Nn_pos hlog_le)
        (div_nonneg (edgeRate_nonneg _ _) (hlog_Nn_pos.le.trans hlog_le))
        (div_nonneg (pow_nonneg hD_pos.le _) hfact_pos.le)
    have hrpow_ratio_le :
        ((n k : ℝ) ^ (1 / ((m : ℝ) + 1))) ^ (m - 1) * (n k : ℝ) ^ ((m : ℝ) / ((m : ℝ) + 1)) ≤
          (n k : ℝ) ^ (m - 1) := by
      rw [← Real.rpow_natCast _ (m - 1), ← Real.rpow_natCast (n k : ℝ) (m - 1),
        ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n k)) ?_
      have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [hm_sub, one_div_mul_eq_div, ← add_div, div_le_iff₀ hm1_pos]
      nlinarith
    have hwMax_pos : 0 < wMax (W k) :=
      hwMin.trans_le ((wMin_le (W k) ⟨0, hN_pos_nat⟩).trans (le_wMax (W k) ⟨0, hN_pos_nat⟩))
    have hwMax_lt :
        (wMax (W k)) ^ m <
          ((n k : ℝ) ^ ((m : ℝ) / ((m : ℝ) + 1)) / (2 : ℝ) ^ m) * (wMin (W k)) ^ m := by
      have h1 :
          (wMax (W k) / wMin (W k)) ^ m <
            (n k : ℝ) ^ ((m : ℝ) / ((m : ℝ) + 1)) / (2 : ℝ) ^ m := by
        rw [div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)] at hrat
        linarith [one_div_mul_eq_div ((2 : ℝ) ^ m) ((n k : ℝ) ^ ((m : ℝ) / ((m : ℝ) + 1)))]
      rwa [div_pow, div_lt_iff₀ (pow_pos hwMin m)] at h1
    have hnum_lt :
        (D.card : ℝ) ^ (m - 1) * (wMax (W k)) ^ m <
          ((n k : ℝ) ^ (m - 1) / (2 : ℝ) ^ m) * (wMin (W k)) ^ m := by
      refine (mul_lt_mul hD_pow_lt hwMax_lt.le (pow_pos hwMax_pos m)
        (pow_nonneg (Real.rpow_nonneg hn_pos.le _) _)).trans_le ?_
      rw [show ((n k : ℝ) ^ (1 / ((m : ℝ) + 1))) ^ (m - 1) *
            (((n k : ℝ) ^ ((m : ℝ) / ((m : ℝ) + 1)) / (2 : ℝ) ^ m) * (wMin (W k)) ^ m) =
          (((n k : ℝ) ^ (1 / ((m : ℝ) + 1))) ^ (m - 1) * (n k : ℝ) ^ ((m : ℝ) / ((m : ℝ) + 1))) /
            (2 : ℝ) ^ m * (wMin (W k)) ^ m by ring]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hrpow_ratio_le h2_pos.le)
        (pow_nonneg hwMin.le m)
    have hprod_lt :
        ((D.card : ℝ) ^ (m - 1) / (m.factorial : ℝ)) *
            ((wMax (W k)) ^ m / Real.log ((N k : ℝ) / (n k : ℝ))) <
          ((n k : ℝ) ^ (m - 1) / ((2 : ℝ) ^ m * (m.factorial : ℝ))) *
            ((wMin (W k)) ^ m / Real.log ((N k : ℝ) / (n k : ℝ))) := by
      rw [div_mul_div_comm]
      exact (div_lt_div_of_pos_right hnum_lt (mul_pos hfact_pos hlog_Nn_pos)).trans_eq (by ring)
    linarith
  · push Not at hDm
    have hD_zero := subsetSignalRatio_eq_zero_of_card_lt (rankOneProb (m := m) (W k)) hDm
    linarith

end OptimalSubsetLowerBound

/-! ### 3. Diagonal remainder asymptotic bound and uniform plug-in consistency -/

section PlugInConsistency

private lemma card_mul_wMin_le_weightSum {N : ℕ} (W : Fin N → unitInterval) (D : Finset (Fin N)) :
    (D.card : ℝ) * wMin W ≤ weightSum W D := by
  rw [weightSum_def, show (D.card : ℝ) * wMin W = ∑ _i ∈ D, wMin W by
    rw [Finset.sum_const, nsmul_eq_mul]]
  exact Finset.sum_le_sum fun i _ ↦ wMin_le W i

private lemma weightSum_le_card_mul_wMax {N : ℕ} (W : Fin N → unitInterval) (D : Finset (Fin N)) :
    weightSum W D ≤ (D.card : ℝ) * wMax W := by
  rw [weightSum_def, show (D.card : ℝ) * wMax W = ∑ _i ∈ D, wMax W by
    rw [Finset.sum_const, nsmul_eq_mul]]
  exact Finset.sum_le_sum fun i _ ↦ le_wMax W i

/-- Under `RankOneHeterogeneityCond`, for every $\eta > 0$, eventually for all $k$ and every
$D \subseteq \mathrm{Fin}\ N_k$ with $n_k^{1 / (m + 1)} \le |D|$,
$(\mathrm{nonInjectiveWeightSum}\ m\ (W_k)\ D / m!) / \mathbb{E}_0[A_D] \le \eta$. -/
theorem rank1_nonInjectiveWeightSum_div_nullExpectedEdges_tendsto_zero {m : ℕ} (hm : 2 ≤ m)
    {N n : ℕ → ℕ} (W : ∀ k, Fin (N k) → unitInterval) {δm : ℝ}
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hRank1 : RankOneHeterogeneityCond (m := m) W n δm) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in Filter.atTop, ∀ D : Finset (Fin (N k)),
      (n k : ℝ) ^ (1 / ((m : ℝ) + 1)) ≤ (D.card : ℝ) →
      ((nonInjectiveWeightSum m (W k) D) / (m.factorial : ℝ)) /
        nullExpectedEdges (rankOneProb (m := m) (W k)) D ≤ η := by
  have hchoose_pos : (0 : ℝ) < (m.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  let δ : ℝ := min (1 / 2) (η / (1 + η)) / (m.choose 2 : ℝ)
  have hδ_pos : 0 < δ :=
    div_pos (lt_min (by norm_num) (div_pos hη (by linarith))) hchoose_pos
  have hRank_unfold := hRank1
  rw [rankOneHeterogeneityCond_def] at hRank_unfold
  filter_upwards [hRank_unfold.2.2.eventually (gt_mem_nhds (pow_pos hδ_pos m)),
    hn_top.eventually (Filter.eventually_ge_atTop 1), hRank1.eventually_wMin_pos] with
    k hrat hn1 hwMin D hD
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hn1
  have hn_rpow_ge1 : (1 : ℝ) ≤ (n k : ℝ) ^ (1 / ((m : ℝ) + 1)) :=
    Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)
  have hD_rpos : (1 : ℝ) ≤ (D.card : ℝ) := hn_rpow_ge1.trans hD
  have hD1 : 1 ≤ D.card := by exact_mod_cast hD_rpos
  have hN_pos : (0 : ℝ) < (N k : ℝ) := by
    have hDN : D.card ≤ N k := by simpa using Finset.card_le_univ D
    exact Nat.cast_pos.mpr (hD1.trans hDN)
  have hmin_pos :
      0 < min ((n k : ℝ) ^ ((m : ℝ) / ((m : ℝ) + 1)))
        ((wMin (W k)) ^ m * ((N k : ℝ) / (n k : ℝ)) ^ ((m : ℝ) - 1 - δm)) :=
    lt_min (Real.rpow_pos_of_pos hn_pos _)
      (mul_pos (pow_pos hwMin m) (Real.rpow_pos_of_pos (div_pos hN_pos hn_pos) _))
  have hrat_first :
      (wMax (W k) / wMin (W k)) ^ m / (n k : ℝ) ^ ((m : ℝ) / ((m : ℝ) + 1)) < δ ^ m :=
    lt_of_le_of_lt (div_le_div_of_nonneg_left
      (pow_nonneg (div_nonneg (wMax_nonneg _) (wMin_nonneg _)) m) hmin_pos (min_le_left _ _)) hrat
  have hrpow_pow :
      ((n k : ℝ) ^ (1 / ((m : ℝ) + 1))) ^ m = (n k : ℝ) ^ ((m : ℝ) / ((m : ℝ) + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, one_div_mul_eq_div]
  have hquot_pow :
      ((wMax (W k) / wMin (W k)) / (n k : ℝ) ^ (1 / ((m : ℝ) + 1))) ^ m < δ ^ m := by
    rwa [div_pow, hrpow_pow]
  have hquot_lt : (wMax (W k) / wMin (W k)) / (n k : ℝ) ^ (1 / ((m : ℝ) + 1)) < δ := by
    by_contra hge
    push Not at hge
    have := pow_le_pow_left₀ hδ_pos.le hge m
    linarith
  have hD_quot_le : wMax (W k) / ((D.card : ℝ) * wMin (W k)) ≤ δ := by
    rw [← mul_comm (wMin (W k)), ← div_div]
    exact (div_le_div_of_nonneg_left (div_nonneg (wMax_nonneg _) hwMin.le)
      (Real.rpow_pos_of_pos hn_pos _) hD).trans hquot_lt.le
  let R : ℝ := (m.choose 2 : ℝ) * (wMax (W k) / ((D.card : ℝ) * wMin (W k)))
  have hR_le_min : R ≤ min (1 / 2) (η / (1 + η)) :=
    (mul_le_mul_of_nonneg_left hD_quot_le hchoose_pos.le).trans_eq
      (mul_div_cancel₀ _ hchoose_pos.ne')
  have hR_le_half : R ≤ 1 / 2 := hR_le_min.trans (min_le_left _ _)
  have hR_le_eta : R ≤ η / (1 + η) := hR_le_min.trans (min_le_right _ _)
  have hdiag_le := nonInjectiveWeightSum_le_div_card_mul_weightSum_pow hm (W k) hD1 hwMin
  have hdecomp := weightSum_pow_eq_factorial_mul_nullExpectedEdges_add m (W k) D
  have hWD_pos : 0 < weightSum (W k) D :=
    (mul_pos (by linarith) hwMin).trans_le (card_mul_wMin_le_weightSum (W k) D)
  have h1R_pos : 0 < 1 - R := by linarith
  have hexp_ge :
      (1 - R) * (weightSum (W k) D) ^ m ≤
        (m.factorial : ℝ) * nullExpectedEdges (rankOneProb (m := m) (W k)) D := by
    linarith
  have hR_nonneg : 0 ≤ R :=
    mul_nonneg hchoose_pos.le (div_nonneg (wMax_nonneg _) (mul_pos (by linarith) hwMin).le)
  rw [div_div]
  refine ((div_le_div₀ (mul_nonneg hR_nonneg (pow_nonneg hWD_pos.le m)) hdiag_le
    (mul_pos h1R_pos (pow_pos hWD_pos m)) hexp_ge).trans_eq
    (mul_div_mul_right R (1 - R) (pow_ne_zero m hWD_pos.ne'))).trans ?_
  rw [div_le_iff₀ h1R_pos]
  have := (le_div_iff₀ (by linarith)).mp hR_le_eta
  linarith

/-- Under `RankOneHeterogeneityCond`, for every $\eta > 0$, eventually for all $k$ and every
$D \subseteq \mathrm{Fin}\ N_k$ with $n_k^{1 / (m + 1)} \le |D|$,
$|((W_D)^m / m!) / \mathbb{E}_0[A_D] - 1| \le \eta$. -/
theorem rank1_weightSum_pow_div_nullExpectedEdges_tendsto_one {m : ℕ} (hm : 2 ≤ m)
    {N n : ℕ → ℕ} (W : ∀ k, Fin (N k) → unitInterval) {δm : ℝ}
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hRank1 : RankOneHeterogeneityCond (m := m) W n δm) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in Filter.atTop, ∀ D : Finset (Fin (N k)),
      (n k : ℝ) ^ (1 / ((m : ℝ) + 1)) ≤ (D.card : ℝ) →
      |((weightSum (W k) D) ^ m / (m.factorial : ℝ)) /
        nullExpectedEdges (rankOneProb (m := m) (W k)) D - 1| ≤ η := by
  filter_upwards [rank1_nonInjectiveWeightSum_div_nullExpectedEdges_tendsto_zero hm W hn_top hRank1
    hη, hn_top.eventually (Filter.eventually_ge_atTop (m ^ (m + 1))),
    hRank1.eventually_wMin_pos] with k hdiag hnm hwMin D hD
  have hDm : m ≤ D.card := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow_ge : ((m : ℝ) ^ (m + 1)) ≤ (n k : ℝ) := by exact_mod_cast hnm
    have hrpow_ge := Real.rpow_le_rpow (by positivity) hpow_ge
      (by positivity : 0 ≤ 1 / ((m : ℝ) + 1))
    have hrpow_eq : ((m : ℝ) ^ (m + 1)) ^ (1 / ((m : ℝ) + 1)) = (m : ℝ) := by
      rw [← Real.rpow_natCast (m : ℝ) (m + 1), ← Real.rpow_mul hm_pos.le]
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast, mul_one_div_cancel (by positivity), Real.rpow_one]
    rw [hrpow_eq] at hrpow_ge
    exact_mod_cast hrpow_ge.trans hD
  have hexp_pos : 0 < nullExpectedEdges (rankOneProb (m := m) (W k)) D :=
    lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hDm)) (pow_pos hwMin m))
      (nullExpectedEdges_rankOneProb_ge_choose_mul_wMin_pow (W k) D)
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hdecomp := weightSum_pow_eq_factorial_mul_nullExpectedEdges_add m (W k) D
  have hdiff_eq :
      ((weightSum (W k) D) ^ m / (m.factorial : ℝ)) /
          nullExpectedEdges (rankOneProb (m := m) (W k)) D - 1 =
        ((nonInjectiveWeightSum m (W k) D) / (m.factorial : ℝ)) /
          nullExpectedEdges (rankOneProb (m := m) (W k)) D := by
    rw [hdecomp, add_div, mul_div_cancel_left₀ _ hfact_pos.ne', add_div, div_self hexp_pos.ne',
      add_sub_cancel_left]
  rw [hdiff_eq, abs_of_nonneg (div_nonneg (div_nonneg (nonInjectiveWeightSum_nonneg m (W k) D)
    hfact_pos.le) hexp_pos.le)]
  exact hdiag D hD

/-- Expected cross-cut hyperedge count $\mathbb{E}_0[A_{D, D^c}]$ under $\mathcal{H}_m(N, p)$. -/
@[nolint defsWithUnderscore]
def nullExpectedOddCut {m N : ℕ} (p : Hyperedge m N → unitInterval) (D : Finset (Fin N)) : ℝ :=
  ∑ e ∈ oddCutHyperedges m D, (p e : ℝ)

/-- Definitional unfolding of `nullExpectedOddCut`. -/
theorem nullExpectedOddCut_def {m N : ℕ} (p : Hyperedge m N → unitInterval) (D : Finset (Fin N)) :
    nullExpectedOddCut p D = ∑ e ∈ oddCutHyperedges m D, (p e : ℝ) := by
  rfl

/-- `nullExpectedOddCut p D` is nonnegative. -/
theorem nullExpectedOddCut_nonneg {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (D : Finset (Fin N)) : 0 ≤ nullExpectedOddCut p D :=
  Finset.sum_nonneg fun e _ ↦ unitInterval.nonneg (p e)

/-- The Bochner integral of `oddCutEdgeCount D` under `nullMeasure p` equals
`nullExpectedOddCut p D`. -/
@[grind =]
theorem integral_oddCutEdgeCount_nullMeasure_eq_nullExpectedOddCut {m N : ℕ}
    (p : Hyperedge m N → unitInterval) (D : Finset (Fin N)) :
    ∫ ω, oddCutEdgeCount D ω ∂(nullMeasure p) = nullExpectedOddCut p D := by
  rw [integral_oddCutEdgeCount_nullMeasure, nullExpectedOddCut_def]

/-- Idealized population cross-cut weight sum
$$\frac{1}{m!} \sum_{j = 1}^{t_m} \binom{m}{2j - 1}
  \left(\sum_{i \in D^c} W_i\right)^{m - (2j - 1)}
  \left(\sum_{i \in D} W_i\right)^{2j - 1}.$$ -/
@[nolint defsWithUnderscore]
noncomputable def idealOddCutWeightSum (m : ℕ) {N : ℕ} (W : Fin N → unitInterval)
    (D : Finset (Fin N)) : ℝ :=
  (1 / (m.factorial : ℝ)) *
    ∑ j ∈ Finset.Icc 1 (halfIndex m),
      (m.choose (2 * j - 1) : ℝ) * (weightSum W Dᶜ) ^ (m - (2 * j - 1)) *
        (weightSum W D) ^ (2 * j - 1)

/-- Definitional unfolding of `idealOddCutWeightSum`. -/
theorem idealOddCutWeightSum_def (m : ℕ) {N : ℕ} (W : Fin N → unitInterval)
    (D : Finset (Fin N)) :
    idealOddCutWeightSum m W D =
      (1 / (m.factorial : ℝ)) *
        ∑ j ∈ Finset.Icc 1 (halfIndex m),
          (m.choose (2 * j - 1) : ℝ) * (weightSum W Dᶜ) ^ (m - (2 * j - 1)) *
            (weightSum W D) ^ (2 * j - 1) := by
  rfl

/-- `idealOddCutWeightSum m W D` is nonnegative. -/
theorem idealOddCutWeightSum_nonneg (m : ℕ) {N : ℕ} (W : Fin N → unitInterval)
    (D : Finset (Fin N)) : 0 ≤ idealOddCutWeightSum m W D := by
  rw [idealOddCutWeightSum_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (weightSum_nonneg W Dᶜ) _))
      (pow_nonneg (weightSum_nonneg W D) _))

/-- **Exact population root-difference identity**: when $m \ge 1$ and $W_D \le W_{D^c}$,
$$\frac{1}{2^m} \left(\left(\frac{W_{\mathcal{V}}^m}{m!}\right)^{1/m} -
  \left(\frac{W_{\mathcal{V}}^m}{m!} -
    2 \, \mathrm{idealOddCutWeightSum}\ m\ W\ D\right)^{1/m}\right)^m
  = \frac{W_D^m}{m!}.$$ -/
theorem adaptiveRootDiff_ideal_eq_weightSum_pow_div_factorial {m N : ℕ} (hm : 1 ≤ m)
    (W : Fin N → unitInterval) {D : Finset (Fin N)} (hD : weightSum W D ≤ weightSum W Dᶜ) :
    (1 / (2 : ℝ) ^ m) *
        (((weightSum W Finset.univ) ^ m / (m.factorial : ℝ)) ^ (1 / (m : ℝ)) -
          ((weightSum W Finset.univ) ^ m / (m.factorial : ℝ) -
            2 * idealOddCutWeightSum m W D) ^ (1 / (m : ℝ))) ^ m =
      (weightSum W D) ^ m / (m.factorial : ℝ) := by
  let a := weightSum W Dᶜ
  let b := weightSum W D
  have hb_nonneg : 0 ≤ b := weightSum_nonneg W D
  have hab_sub_nonneg : 0 ≤ a - b := sub_nonneg.mpr hD
  have hab_add_eq : a + b = weightSum W Finset.univ := by
    dsimp only [a, b]
    rw [add_comm, weightSum_def, weightSum_def, weightSum_def]
    exact Finset.sum_add_sum_compl D (fun i : Fin N ↦ (W i : ℝ))
  have hab_add_nonneg : 0 ≤ a + b := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hsub_id :
      (weightSum W Finset.univ) ^ m / (m.factorial : ℝ) - 2 * idealOddCutWeightSum m W D =
        (a - b) ^ m / (m.factorial : ℝ) := by
    rw [← hab_add_eq, idealOddCutWeightSum_def]
    have hbinom := sub_pow_eq_add_pow_sub_two_mul_odd_sum hm a b
    field_simp [hfact_pos.ne']
    linarith
  have hrpow_div :
      ∀ u ≥ (0 : ℝ),
        (u ^ m / (m.factorial : ℝ)) ^ (1 / (m : ℝ)) = u / (m.factorial : ℝ) ^ (1 / (m : ℝ)) :=
    fun u hu ↦ by
      rw [Real.div_rpow (pow_nonneg hu m) hfact_pos.le, ← Real.rpow_natCast u m,
        ← Real.rpow_mul hu, mul_one_div_cancel hm_pos.ne', Real.rpow_one]
  rw [hsub_id, ← hab_add_eq, hrpow_div (a + b) hab_add_nonneg, hrpow_div (a - b) hab_sub_nonneg,
    ← sub_div, show (a + b) - (a - b) = 2 * b by ring, div_pow, mul_pow]
  have hfact_rpow : ((m.factorial : ℝ) ^ (1 / (m : ℝ))) ^ m = (m.factorial : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hfact_pos.le, one_div_mul_cancel hm_pos.ne',
      Real.rpow_one]
  rw [hfact_rpow]
  have h2_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  dsimp only [b]
  field_simp [h2_ne, hfact_pos.ne']

/-- **Single-vertex cut lower bound**: for $m \ge 1$,
$$W_D \, \mathbb{E}_0[A^{(m - 1)}_{D^c}] \le \mathbb{E}_0[A_{D, D^c}].$$ -/
theorem weightSum_mul_nullExpectedEdges_compl_le_nullExpectedOddCut {m N : ℕ} (hm : 1 ≤ m)
    (W : Fin N → unitInterval) (D : Finset (Fin N)) :
    weightSum W D * nullExpectedEdges (rankOneProb (m := m - 1) W) Dᶜ ≤
      nullExpectedOddCut (rankOneProb (m := m) W) D := by
  classical
  rw [weightSum_def, nullExpectedEdges_def, nullExpectedOddCut_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← Finset.sum_product']
  let S := D ×ˢ subHyperedges (m - 1) Dᶜ
  have hcard_ins : ∀ p ∈ S, (insert p.1 (p.2 : Finset (Fin N))).card = m := fun p hp ↦ by
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have hnot : p.1 ∉ (p.2 : Finset (Fin N)) :=
      fun hmem ↦ (Finset.mem_compl.mp ((mem_subHyperedges_iff.mp hp2) hmem)) hp1
    rw [Finset.card_insert_of_notMem hnot, card_coe_hyperedge, Nat.sub_add_cancel hm]
  let φ : (p : Fin N × Hyperedge (m - 1) N) → p ∈ S → Hyperedge m N :=
    fun p hp ↦ ⟨insert p.1 (p.2 : Finset (Fin N)), hcard_ins p hp⟩
  have hinterD :
      ∀ (i : Fin N) (e : Finset (Fin N)), i ∈ D → e ⊆ Dᶜ → (insert i e) ∩ D = {i} :=
    fun i e hi he ↦ by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id (fun hx ↦ (Finset.mem_compl.mp (he hx) h2).elim),
        fun h ↦ ⟨Or.inl h, h.symm ▸ hi⟩⟩
  have hinterDc :
      ∀ (i : Fin N) (e : Finset (Fin N)), i ∈ D → e ⊆ Dᶜ → (insert i e) ∩ Dᶜ = e :=
    fun i e hi he ↦ by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_compl]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun hxi ↦ (h2 (hxi ▸ hi)).elim) id,
        fun hx ↦ ⟨Or.inr hx, Finset.mem_compl.mp (he hx)⟩⟩
  have hφ_mem :
      ∀ (p : Fin N × Hyperedge (m - 1) N) (hp : p ∈ S), φ p hp ∈ oddCutHyperedges m D :=
    fun p hp ↦ by
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rw [mem_oddCutHyperedges_iff]
      change Odd ((insert p.1 (p.2 : Finset (Fin N))) ∩ D).card
      rw [hinterD p.1 p.2 hp1 (mem_subHyperedges_iff.mp hp2), Finset.card_singleton]
      exact odd_one
  have hφ_inj : ∀ p₁ hp₁ p₂ hp₂, φ p₁ hp₁ = φ p₂ hp₂ → p₁ = p₂ :=
    fun p₁ hp₁ p₂ hp₂ heq ↦ by
      have hset : insert p₁.1 (p₁.2 : Finset (Fin N)) = insert p₂.1 (p₂.2 : Finset (Fin N)) :=
        congrArg Subtype.val heq
      rcases Finset.mem_product.mp hp₁ with ⟨hp₁1, hp₁2⟩
      rcases Finset.mem_product.mp hp₂ with ⟨hp₂1, hp₂2⟩
      have h1D := hinterD p₁.1 p₁.2 hp₁1 (mem_subHyperedges_iff.mp hp₁2)
      have h2D := hinterD p₂.1 p₂.2 hp₂1 (mem_subHyperedges_iff.mp hp₂2)
      have h1Dc := hinterDc p₁.1 p₁.2 hp₁1 (mem_subHyperedges_iff.mp hp₁2)
      have h2Dc := hinterDc p₂.1 p₂.2 hp₂1 (mem_subHyperedges_iff.mp hp₂2)
      rw [hset] at h1D h1Dc
      exact Prod.ext (Finset.singleton_injective (h1D.symm.trans h2D))
        (Subtype.ext (h1Dc.symm.trans h2Dc))
  have hφ_val :
      ∀ (p : Fin N × Hyperedge (m - 1) N) (hp : p ∈ S),
        (W p.1 : ℝ) * (rankOneProb (m := m - 1) W p.2 : ℝ) =
          (rankOneProb (m := m) W (φ p hp) : ℝ) :=
    fun p hp ↦ by
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      have hnot : p.1 ∉ (p.2 : Finset (Fin N)) :=
        fun hmem ↦ (Finset.mem_compl.mp ((mem_subHyperedges_iff.mp hp2) hmem)) hp1
      simp only [φ, coe_rankOneProb, Finset.prod_insert hnot]
  let img := S.attach.image (fun p ↦ φ p.1 p.2)
  have himg_sub : img ⊆ oddCutHyperedges m D := fun e he ↦ by
    rcases Finset.mem_image.mp he with ⟨p, _, rfl⟩
    exact hφ_mem p.1 p.2
  have himg_sum :
      (∑ p ∈ S.attach, (rankOneProb (m := m) W (φ p.1 p.2) : ℝ)) =
        ∑ e ∈ img, (rankOneProb (m := m) W e : ℝ) := by
    rw [Finset.sum_image]
    intro p₁ _ p₂ _ heq
    exact Subtype.ext (hφ_inj p₁.1 p₁.2 p₂.1 p₂.2 heq)
  rw [← Finset.sum_attach S (fun q : Fin N × Hyperedge (m - 1) N ↦
    (W q.1 : ℝ) * (rankOneProb (m := m - 1) W q.2 : ℝ)),
    Finset.sum_congr rfl fun p _ ↦ hφ_val p.1 p.2, himg_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub
    fun e _ _ ↦ unitInterval.nonneg (rankOneProb (m := m) W e)

private lemma card_image_univ_eq_iff_injective_fin {m N : ℕ} (idx : Fin m → Fin N) :
    (Finset.univ.image idx).card = m ↔ Function.Injective idx := by
  simpa [Set.injOn_univ] using
    (Finset.card_image_iff (s := (Finset.univ : Finset (Fin m))) (f := idx))

private lemma card_univ_filter_image_eq_factorial {m N : ℕ} (e : Finset (Fin N)) (he : e.card = m) :
    ((Finset.univ : Finset (Fin m → Fin N)).filter
      fun idx : Fin m → Fin N ↦ Finset.univ.image idx = e).card = m.factorial := by
  let F := (Finset.univ : Finset (Fin m → Fin N)).filter
    fun idx : Fin m → Fin N ↦ Finset.univ.image idx = e
  change F.card = m.factorial
  rw [← Fintype.card_coe]
  have hbij : ∀ idx : F, Function.Bijective (fun i : Fin m ↦ (⟨idx.1 i, by
      rw [← (Finset.mem_filter.mp idx.2).2]
      exact Finset.mem_image_of_mem idx.1 (Finset.mem_univ i)⟩ : e)) := fun idx ↦ by
    have hinj := (card_image_univ_eq_iff_injective_fin idx.1).mp
      (Eq.symm (Finset.mem_filter.mp idx.2).2 ▸ he)
    rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin, Fintype.card_coe, he]
    exact ⟨fun i j hij ↦ hinj (Subtype.ext_iff.mp hij), rfl⟩
  let toEquiv : F → (Fin m ≃ e) := fun idx ↦ Equiv.ofBijective _ (hbij idx)
  let ofEquiv : (Fin m ≃ e) → F := fun τ ↦ ⟨fun i ↦ (τ i : Fin N), by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (τ i).2, fun hv ↦ ⟨Equiv.symm τ ⟨v, hv⟩, by simp⟩⟩⟩
  have hEquiv : F ≃ (Fin m ≃ e) :=
    { toFun := toEquiv, invFun := ofEquiv,
      left_inv := fun idx ↦ by ext i; simp [toEquiv, ofEquiv],
      right_inv := fun τ ↦ by ext i; simp [toEquiv, ofEquiv] }
  have hev : e ≃ Fin m := Fintype.equivOfCardEq (by rw [Fintype.card_coe, he, Fintype.card_fin])
  rw [Fintype.card_congr hEquiv, Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin m)) hev),
    Fintype.card_perm, Fintype.card_fin]

/-- **Upper bound $\mathbb{E}_0[A_{D, D^c}] \le \mathrm{idealOddCutWeightSum}\ m\ W\ D$**. -/
theorem nullExpectedOddCut_le_idealOddCutWeightSum {m N : ℕ} (hm : 1 ≤ m)
    (W : Fin N → unitInterval) (D : Finset (Fin N)) :
    nullExpectedOddCut (rankOneProb (m := m) W) D ≤ idealOddCutWeightSum m W D := by
  classical
  let Podd := (Finset.univ : Finset (Fin m → Fin N)).filter
    fun idx ↦ Odd (Finset.univ.filter (fun r : Fin m ↦ idx r ∈ D)).card
  have hsum_add :
      (weightSum W Dᶜ + weightSum W D) ^ m =
        ∑ idx : Fin m → Fin N, ∏ r : Fin m, (W (idx r) : ℝ) := by
    have huniv : weightSum W Dᶜ + weightSum W D = weightSum W Finset.univ := by
      rw [add_comm, weightSum_def, weightSum_def, weightSum_def]
      exact Finset.sum_add_sum_compl D (fun i : Fin N ↦ (W i : ℝ))
    rw [huniv, show (weightSum W Finset.univ) ^ m = ∏ _r : Fin m, ∑ i : Fin N, (W i : ℝ) by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, weightSum_def]]
    exact Finset.prod_univ_sum (fun _ : Fin m ↦ (Finset.univ : Finset (Fin N)))
      (fun (_ : Fin m) (i : Fin N) ↦ (W i : ℝ))
  have hsum_sub :
      (weightSum W Dᶜ - weightSum W D) ^ m =
        ∑ idx : Fin m → Fin N,
          ((-1 : ℝ) ^ (Finset.univ.filter (fun r : Fin m ↦ idx r ∈ D)).card *
            ∏ r : Fin m, (W (idx r) : ℝ)) := by
    have hcoord :
        weightSum W Dᶜ - weightSum W D =
          ∑ i : Fin N, (if i ∈ D then (-1 : ℝ) else 1) * (W i : ℝ) := by
      simp_rw [ite_mul, neg_one_mul, one_mul, Finset.sum_ite]
      have h1 : (Finset.univ : Finset (Fin N)).filter (· ∈ D) = D := by ext x; simp
      have h2 : (Finset.univ : Finset (Fin N)).filter (· ∉ D) = Dᶜ := by ext x; simp
      rw [h1, h2]
      simp only [Finset.sum_neg_distrib, weightSum_def]
      ring
    rw [show (weightSum W Dᶜ - weightSum W D) ^ m =
          ∏ _r : Fin m, ∑ i : Fin N, (if i ∈ D then (-1 : ℝ) else 1) * (W i : ℝ) by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcoord],
      Finset.prod_univ_sum (fun _ : Fin m ↦ (Finset.univ : Finset (Fin N)))
        (fun (_ : Fin m) (i : Fin N) ↦ (if i ∈ D then (-1 : ℝ) else 1) * (W i : ℝ))]
    exact Finset.sum_congr rfl fun idx _ ↦ by
      rw [Finset.prod_mul_distrib, Finset.prod_ite]
      simp
  have hPodd_sum :
      (∑ idx ∈ Podd, ∏ r : Fin m, (W (idx r) : ℝ)) =
        (m.factorial : ℝ) * idealOddCutWeightSum m W D := by
    have hdiff :
        (weightSum W Dᶜ + weightSum W D) ^ m - (weightSum W Dᶜ - weightSum W D) ^ m =
          2 * ∑ idx ∈ Podd, ∏ r : Fin m, (W (idx r) : ℝ) := by
      rw [hsum_add, hsum_sub, ← Finset.sum_sub_distrib,
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m → Fin N))
          (fun idx ↦ Odd (Finset.univ.filter (fun r : Fin m ↦ idx r ∈ D)).card)]
      have hnot :
          (∑ idx ∈ (Finset.univ : Finset (Fin m → Fin N)).filter
              (fun idx ↦ ¬Odd (Finset.univ.filter (fun r : Fin m ↦ idx r ∈ D)).card),
            ((∏ r : Fin m, (W (idx r) : ℝ)) -
              (-1 : ℝ) ^ (Finset.univ.filter (fun r : Fin m ↦ idx r ∈ D)).card *
                ∏ r : Fin m, (W (idx r) : ℝ))) = 0 :=
        Finset.sum_eq_zero fun idx hidx ↦ by
          rw [(Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hidx).2).neg_one_pow, one_mul,
            sub_self]
      rw [hnot, add_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl fun idx hidx ↦ by
        rw [((Finset.mem_filter.mp hidx).2).neg_one_pow]
        ring
    have hbinom := sub_pow_eq_add_pow_sub_two_mul_odd_sum hm (weightSum W Dᶜ) (weightSum W D)
    have hfact_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
    rw [idealOddCutWeightSum_def, ← mul_assoc, mul_one_div_cancel hfact_ne, one_mul]
    linarith
  let Pinj := Podd.filter Function.Injective
  have hPinj_le :
      (∑ idx ∈ Pinj, ∏ r : Fin m, (W (idx r) : ℝ)) ≤
        ∑ idx ∈ Podd, ∏ r : Fin m, (W (idx r) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun idx _ _ ↦ Finset.prod_nonneg fun r _ ↦ unitInterval.nonneg (W (idx r))
  let E := (oddCutHyperedges m D).map ⟨Subtype.val, Subtype.val_injective⟩
  have hinter_img :
      ∀ idx : Fin m → Fin N,
        (Finset.univ.image idx) ∩ D =
          (Finset.univ.filter (fun r : Fin m ↦ idx r ∈ D)).image idx :=
    fun idx ↦ by
      ext v
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨⟨a, ha⟩, hv⟩ ↦ ⟨a, ha.symm ▸ hv, ha⟩, fun ⟨a, haD, ha⟩ ↦ ⟨⟨a, ha⟩, ha ▸ haD⟩⟩
  have hmaps : ∀ idx ∈ Pinj, Finset.univ.image idx ∈ E := fun idx hidx ↦ by
    rcases Finset.mem_filter.mp hidx with ⟨hPodd, hinj⟩
    rw [Finset.mem_map]
    refine ⟨⟨Finset.univ.image idx, (card_image_univ_eq_iff_injective_fin idx).mpr hinj⟩, ?_, rfl⟩
    rw [mem_oddCutHyperedges_iff]
    change Odd ((Finset.univ.image idx) ∩ D).card
    rw [hinter_img idx, Finset.card_image_of_injective _ hinj]
    exact (Finset.mem_filter.mp hPodd).2
  have hPinj_eq :
      (∑ idx ∈ Pinj, ∏ r : Fin m, (W (idx r) : ℝ)) =
        (m.factorial : ℝ) * nullExpectedOddCut (rankOneProb (m := m) W) D := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfiber :
        ∀ e ∈ E,
          (∑ idx ∈ Pinj.filter (fun idx ↦ Finset.univ.image idx = e),
            ∏ r : Fin m, (W (idx r) : ℝ)) =
          (m.factorial : ℝ) * ∏ i ∈ e, (W i : ℝ) := by
      intro e he
      rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
      change (∑ idx ∈ Pinj.filter (fun idx ↦ Finset.univ.image idx = (e' : Finset (Fin N))),
          ∏ r : Fin m, (W (idx r) : ℝ)) =
        (m.factorial : ℝ) * ∏ i ∈ (e' : Finset (Fin N)), (W i : ℝ)
      have he_odd : Odd ((e' : Finset (Fin N)) ∩ D).card := mem_oddCutHyperedges_iff.mp he'
      have hfilter_eq :
          Pinj.filter (fun idx ↦ Finset.univ.image idx = (e' : Finset (Fin N))) =
            (Finset.univ : Finset (Fin m → Fin N)).filter
              (fun idx ↦ Finset.univ.image idx = (e' : Finset (Fin N))) := by
        ext idx
        simp only [Pinj, Podd, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨_, heq⟩ ↦ heq, fun heq ↦ ?_⟩
        have hinj := (card_image_univ_eq_iff_injective_fin idx).mp (heq ▸ e'.2)
        have hcard_eq :
            (Finset.univ.filter (fun r : Fin m ↦ idx r ∈ D)).card =
              ((e' : Finset (Fin N)) ∩ D).card := by
          rw [← heq, hinter_img idx, Finset.card_image_of_injective _ hinj]
        exact ⟨⟨hcard_eq ▸ he_odd, hinj⟩, heq⟩
      have hterm :
          ∀ idx ∈ Pinj.filter (fun idx ↦ Finset.univ.image idx = (e' : Finset (Fin N))),
            (∏ r : Fin m, (W (idx r) : ℝ)) = ∏ i ∈ (e' : Finset (Fin N)), (W i : ℝ) :=
        fun idx hidx ↦ by
          rcases Finset.mem_filter.mp hidx with ⟨hPinj, heq⟩
          rw [← heq, Finset.prod_image (fun x _ y _ hxy ↦ (Finset.mem_filter.mp hPinj).2 hxy)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hfilter_eq,
        card_univ_filter_image_eq_factorial (e' : Finset (Fin N)) e'.2]
    rw [Finset.sum_congr rfl hfiber, ← Finset.mul_sum]
    congr 1
    dsimp only [E]
    rw [Finset.sum_map, nullExpectedOddCut_def]
    exact Finset.sum_congr rfl fun e _ ↦ by simp
  rw [hPinj_eq, hPodd_sum] at hPinj_le
  exact le_of_mul_le_mul_left hPinj_le (Nat.cast_pos.mpr (Nat.factorial_pos m))

private lemma nonInjectiveWeightSum_one_eq_zero {N : ℕ} (W : Fin N → unitInterval)
    (D : Finset (Fin N)) : nonInjectiveWeightSum 1 W D = 0 := by
  rw [nonInjectiveWeightSum_def]
  exact Finset.sum_eq_zero fun idx hidx ↦
    ((Finset.mem_filter.mp hidx).2 fun i j _ ↦ Subsingleton.elim i j).elim

private lemma nonInjectiveWeightSum_sub_one_le {m N : ℕ} (hm : 2 ≤ m)
    (W : Fin N → unitInterval) {D : Finset (Fin N)} (hD : 1 ≤ D.card) (hw : 0 < wMin W) :
    nonInjectiveWeightSum (m - 1) W D ≤
      ((m - 1).choose 2 : ℝ) * (wMax W / ((D.card : ℝ) * wMin W)) * (weightSum W D) ^ (m - 1) := by
  by_cases hm3 : 3 ≤ m
  · exact nonInjectiveWeightSum_le_div_card_mul_weightSum_pow (by omega) W hD hw
  · have hm2 : m = 2 := by omega
    subst hm2
    simp [nonInjectiveWeightSum_one_eq_zero]

private lemma idealOddCutWeightSum_le_one_add_mul {m N : ℕ} (hm : 1 ≤ m)
    (W : Fin N → unitInterval) (D : Finset (Fin N)) (hWV : 0 < weightSum W Finset.univ) :
    idealOddCutWeightSum m W D ≤
      (1 + (m : ℝ) * (2 : ℝ) ^ m * (weightSum W D / weightSum W Finset.univ)) *
        ((m : ℝ) * weightSum W D * (weightSum W Finset.univ) ^ (m - 1) / (m.factorial : ℝ)) := by
  let WV := weightSum W Finset.univ
  let WD := weightSum W D
  let WDc := weightSum W Dᶜ
  have hWD_nonneg : 0 ≤ WD := weightSum_nonneg W D
  have hWDc_nonneg : 0 ≤ WDc := weightSum_nonneg W Dᶜ
  have hsum_eq : WDc + WD = WV := by
    dsimp only [WD, WDc, WV]
    rw [add_comm, weightSum_def, weightSum_def, weightSum_def]
    exact Finset.sum_add_sum_compl D (fun i : Fin N ↦ (W i : ℝ))
  have hWD_le : WD ≤ WV := by linarith
  have hWDc_le : WDc ≤ WV := by linarith
  have hmem1 : 1 ∈ Finset.Icc 1 (halfIndex m) := by
    rw [Finset.mem_Icc, halfIndex_eq_add_one_div_two]
    omega
  rw [idealOddCutWeightSum_def, ← Finset.add_sum_erase _ _ hmem1]
  have hj1 :
      (m.choose (2 * 1 - 1) : ℝ) * WDc ^ (m - (2 * 1 - 1)) * WD ^ (2 * 1 - 1) ≤
        (m : ℝ) * WD * WV ^ (m - 1) := by
    change (m.choose 1 : ℝ) * WDc ^ (m - 1) * WD ^ 1 ≤ (m : ℝ) * WD * WV ^ (m - 1)
    rw [Nat.choose_one_right, pow_one,
      show (m : ℝ) * WDc ^ (m - 1) * WD = ((m : ℝ) * WD) * WDc ^ (m - 1) by ring]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hWDc_nonneg hWDc_le (m - 1))
      (mul_nonneg (Nat.cast_nonneg m) hWD_nonneg)).trans_eq (by ring)
  have hj_rest :
      ∀ j ∈ (Finset.Icc 1 (halfIndex m)).erase 1,
        (m.choose (2 * j - 1) : ℝ) * WDc ^ (m - (2 * j - 1)) * WD ^ (2 * j - 1) ≤
          (2 : ℝ) ^ m * (WD / WV) * ((m : ℝ) * WD * WV ^ (m - 1)) := by
    intro j hj
    rcases Finset.mem_erase.mp hj with ⟨hj_ne1, hj_mem⟩
    have hj_ge2 : 2 ≤ j := by have := (Finset.mem_Icc.mp hj_mem).1; omega
    by_cases h2j : 2 * j - 1 ≤ m
    · have hchoose_le : (m.choose (2 * j - 1) : ℝ) ≤ (2 : ℝ) ^ m * (m : ℝ) := by
        have h1 : (m.choose (2 * j - 1) : ℝ) ≤ (2 : ℝ) ^ m := by
          exact_mod_cast (Nat.choose_le_two_pow (n := m) (k := 2 * j - 1))
        have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith
      have hpow_split : WDc ^ (m - (2 * j - 1)) * WD ^ (2 * j - 1) ≤ WD ^ 2 * WV ^ (m - 2) := by
        have hWD_split : WD ^ (2 * j - 1) = WD ^ 2 * WD ^ (2 * j - 3) := by
          rw [← pow_add]
          congr 1
          omega
        have hWV_join : WV ^ (m - (2 * j - 1)) * WV ^ (2 * j - 3) = WV ^ (m - 2) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hWD_split, ← mul_assoc, mul_comm (WDc ^ _) (WD ^ 2), mul_assoc, ← hWV_join]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (pow_le_pow_left₀ hWDc_nonneg hWDc_le _)
            (pow_le_pow_left₀ hWD_nonneg hWD_le _)
            (pow_nonneg hWD_nonneg _) (pow_nonneg hWV.le _))
          (sq_nonneg WD)
      have hWV_pow : WV ^ (m - 1) = WV * WV ^ (m - 2) := by
        rw [← pow_succ']
        congr 1
        omega
      have halg : WD ^ 2 * WV ^ (m - 2) = (WD / WV) * (WD * WV ^ (m - 1)) := by
        rw [hWV_pow,
          show (WD / WV) * (WD * (WV * WV ^ (m - 2))) = (WD ^ 2 * WV ^ (m - 2)) * (WV / WV) by ring,
          div_self hWV.ne', mul_one]
      rw [mul_assoc (m.choose (2 * j - 1) : ℝ)]
      exact (mul_le_mul hchoose_le hpow_split
        (mul_nonneg (pow_nonneg hWDc_nonneg _) (pow_nonneg hWD_nonneg _)) (by positivity)).trans_eq
        (by rw [halg]; ring)
    · push Not at h2j
      rw [Nat.choose_eq_zero_of_lt h2j]
      simp only [Nat.cast_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (by positivity) (div_nonneg hWD_nonneg hWV.le))
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hWD_nonneg) (pow_nonneg hWV.le _))
  have hcard_le : (((Finset.Icc 1 (halfIndex m)).erase 1).card : ℝ) ≤ (m : ℝ) := by
    have h1 : ((Finset.Icc 1 (halfIndex m)).erase 1).card ≤ m := by
      refine (Finset.card_erase_le).trans ?_
      rw [Nat.card_Icc, halfIndex_eq_add_one_div_two]
      omega
    exact_mod_cast h1
  have hsum_rest :
      (∑ j ∈ (Finset.Icc 1 (halfIndex m)).erase 1,
          (m.choose (2 * j - 1) : ℝ) * WDc ^ (m - (2 * j - 1)) * WD ^ (2 * j - 1)) ≤
        (m : ℝ) * ((2 : ℝ) ^ m * (WD / WV) * ((m : ℝ) * WD * WV ^ (m - 1))) := by
    refine (Finset.sum_le_sum hj_rest).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard_le
      (mul_nonneg (mul_nonneg (by positivity) (div_nonneg hWD_nonneg hWV.le))
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hWD_nonneg) (pow_nonneg hWV.le _)))
  refine (mul_le_mul_of_nonneg_left (add_le_add hj1 hsum_rest)
    (by positivity : (0 : ℝ) ≤ 1 / (m.factorial : ℝ))).trans_eq ?_
  dsimp only [WD, WV]
  ring

/-- Under `RankOneHeterogeneityCond`, the ratio of `nullExpectedOddCut` to its leading term
$(m / m!) W_D W_{\mathcal{V}}^{m - 1}$ converges to `1` uniformly over $1 \le |D| \le n_k$. -/
theorem rank1_nullExpectedOddCut_div_tendsto_one {m : ℕ} (hm : 2 ≤ m) {N n : ℕ → ℕ}
    (W : ∀ k, Fin (N k) → unitInterval) {δm : ℝ} (hn : ∀ k, m ≤ n k ∧ n k < N k)
    (hnoN : Filter.Tendsto (fun k ↦ (n k : ℝ) / (N k : ℝ)) Filter.atTop (nhds 0))
    (hRank1 : RankOneHeterogeneityCond (m := m) W n δm) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in Filter.atTop, ∀ D : Finset (Fin (N k)), 1 ≤ D.card → D.card ≤ n k →
      |nullExpectedOddCut (rankOneProb (m := m) (W k)) D /
        ((m : ℝ) * weightSum (W k) D * (weightSum (W k) Finset.univ) ^ (m - 1) /
          (m.factorial : ℝ)) - 1| ≤ η := by
  have hm1 : 1 ≤ m := by omega
  have hratio_tendsto := hRank1.tendsto_div_mul_wMax_div_wMin hm hn
  have hcont_low :
      ContinuousAt (fun t : ℝ ↦ (1 - 2 * ((m - 1).choose 2 : ℝ) * t) * (1 - t) ^ (m - 1) - 1) 0 :=
    by fun_prop
  have hlow_ev :
      ∀ᶠ k in Filter.atTop,
        |((1 - 2 * ((m - 1).choose 2 : ℝ) *
              (((n k : ℝ) / (N k : ℝ)) * (wMax (W k) / wMin (W k)))) *
            (1 - ((n k : ℝ) / (N k : ℝ)) * (wMax (W k) / wMin (W k))) ^ (m - 1) - 1)| < η := by
    have hlim := (hcont_low.tendsto.comp hratio_tendsto).abs
    simp only [Function.comp_def, mul_zero, sub_zero, one_pow, mul_one, sub_self, abs_zero] at hlim
    exact (tendsto_order.mp hlim).2 η hη
  have hupp_ev :
      ∀ᶠ k in Filter.atTop,
        (m : ℝ) * (2 : ℝ) ^ m * (((n k : ℝ) / (N k : ℝ)) * (wMax (W k) / wMin (W k))) < η := by
    have hlim := hratio_tendsto.const_mul ((m : ℝ) * (2 : ℝ) ^ m)
    rw [mul_zero] at hlim
    exact (tendsto_order.mp hlim).2 η hη
  filter_upwards [hlow_ev, hupp_ev,
    hratio_tendsto.eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * ((m - 1).choose 2 : ℝ) + 2))),
    hnoN.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hRank1.eventually_wMin_pos] with k hlow hupp hsmall hnoNk hwMin D hD1 hDn
  let WV := weightSum (W k) Finset.univ
  let WD := weightSum (W k) D
  let WDc := weightSum (W k) Dᶜ
  let yId := (m : ℝ) * WD * WV ^ (m - 1) / (m.factorial : ℝ)
  let t := ((n k : ℝ) / (N k : ℝ)) * (wMax (W k) / wMin (W k))
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hm1.trans (hn k).1)
  have hN_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (by have := (hn k).2; omega)
  have hWV_ge : (N k : ℝ) * wMin (W k) ≤ WV := by
    simpa [WV] using card_mul_wMin_le_weightSum (W k) (Finset.univ : Finset (Fin (N k)))
  have hWV_pos : 0 < WV := (mul_pos hN_pos hwMin).trans_le hWV_ge
  have hWD_pos : 0 < WD :=
    (mul_pos (Nat.cast_pos.mpr hD1) hwMin).trans_le (card_mul_wMin_le_weightSum (W k) D)
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hyId_pos : 0 < yId :=
    div_pos (mul_pos (mul_pos (Nat.cast_pos.mpr hm1) hWD_pos) (pow_pos hWV_pos (m - 1))) hfact_pos
  have hWD_div_le : WD / WV ≤ t := by
    have hWD_le : WD ≤ (n k : ℝ) * wMax (W k) :=
      (weightSum_le_card_mul_wMax (W k) D).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hDn) (wMax_nonneg _))
    dsimp only [t]
    rw [div_mul_div_comm]
    exact div_le_div₀ (mul_nonneg hn_pos.le (wMax_nonneg _)) hWD_le (mul_pos hN_pos hwMin) hWV_ge
  have hupper_bound : nullExpectedOddCut (rankOneProb (m := m) (W k)) D / yId - 1 ≤ η := by
    have hdiv := (div_le_iff₀ hyId_pos).mpr
      ((nullExpectedOddCut_le_idealOddCutWeightSum hm1 (W k) D).trans
        (idealOddCutWeightSum_le_one_add_mul hm1 (W k) D hWV_pos))
    have h2 : (m : ℝ) * (2 : ℝ) ^ m * (WD / WV) ≤ (m : ℝ) * (2 : ℝ) ^ m * t :=
      mul_le_mul_of_nonneg_left hWD_div_le (by positivity)
    linarith
  have hDc_card_ge : (N k : ℝ) / 2 ≤ (Dᶜ.card : ℝ) := by
    have hsum_card : (D.card : ℝ) + (Dᶜ.card : ℝ) = (N k : ℝ) := by
      exact_mod_cast (by simp [Finset.card_add_card_compl] : D.card + Dᶜ.card = N k)
    have hn_lt : (n k : ℝ) < (N k : ℝ) / 2 := by
      have := (div_lt_iff₀ hN_pos).mp hnoNk
      linarith
    have hD_le_n : (D.card : ℝ) ≤ (n k : ℝ) := by exact_mod_cast hDn
    linarith
  have hDc1 : 1 ≤ Dᶜ.card := by
    have : (1 : ℝ) ≤ (N k : ℝ) / 2 := by
      have : (2 : ℝ) ≤ (N k : ℝ) := by
        exact_mod_cast (by have := (hn k).1; have := (hn k).2; omega : 2 ≤ N k)
      linarith
    exact_mod_cast this.trans hDc_card_ge
  have hDc_quot_le : wMax (W k) / ((Dᶜ.card : ℝ) * wMin (W k)) ≤ 2 * t := by
    have h1 :
        wMax (W k) / ((Dᶜ.card : ℝ) * wMin (W k)) ≤
          wMax (W k) / (((N k : ℝ) / 2) * wMin (W k)) :=
      div_le_div_of_nonneg_left (wMax_nonneg _) (mul_pos (by positivity) hwMin)
        (mul_le_mul_of_nonneg_right hDc_card_ge hwMin.le)
    have hEq :
        wMax (W k) / (((N k : ℝ) / 2) * wMin (W k)) =
          2 * ((1 / (N k : ℝ)) * (wMax (W k) / wMin (W k))) := by
      field_simp [hN_pos.ne', hwMin.ne']
    refine h1.trans (hEq.trans_le ?_)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by exact_mod_cast (hm1.trans (hn k).1)) hN_pos.le)
        (div_nonneg (wMax_nonneg _) hwMin.le))
      zero_le_two
  have hcompl_ge :
      (1 - 2 * ((m - 1).choose 2 : ℝ) * t) * (WDc ^ (m - 1) / ((m - 1).factorial : ℝ)) ≤
        nullExpectedEdges (rankOneProb (m := m - 1) (W k)) Dᶜ := by
    have hdecomp := weightSum_pow_eq_factorial_mul_nullExpectedEdges_add (m - 1) (W k) Dᶜ
    have hdiag2 :
        nonInjectiveWeightSum (m - 1) (W k) Dᶜ ≤
          2 * ((m - 1).choose 2 : ℝ) * t * WDc ^ (m - 1) :=
      (nonInjectiveWeightSum_sub_one_le hm (W k) hDc1 hwMin).trans
        ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hDc_quot_le (Nat.cast_nonneg ((m - 1).choose 2)))
          (pow_nonneg (weightSum_nonneg _ _) _)).trans_eq (by ring))
    have hfact_sub_pos : (0 : ℝ) < ((m - 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (m - 1))
    rw [← mul_div_assoc, div_le_iff₀ hfact_sub_pos, mul_comm _ (((m - 1).factorial : ℝ))]
    dsimp only [WDc] at hdiag2 ⊢
    linarith
  have hWDc_ge : (1 - t) * WV ≤ WDc := by
    have hsum_eq : WDc + WD = WV := by
      dsimp only [WD, WDc, WV]
      rw [add_comm, weightSum_def, weightSum_def, weightSum_def]
      exact Finset.sum_add_sum_compl D (fun i : Fin (N k) ↦ (W k i : ℝ))
    have hWD_le : WD ≤ t * WV := (div_le_iff₀ hWV_pos).mp hWD_div_le
    linarith
  have ht_lt_half : t < 1 / 2 := by
    have : (0 : ℝ) ≤ 2 * ((m - 1).choose 2 : ℝ) := by positivity
    exact hsmall.trans_le (one_div_le_one_div_of_le zero_lt_two (by linarith))
  have h1_sub_2choose_nonneg : 0 ≤ 1 - 2 * ((m - 1).choose 2 : ℝ) * t := by
    have hpos : (0 : ℝ) < 2 * ((m - 1).choose 2 : ℝ) + 2 := by positivity
    have := (lt_div_iff₀ hpos).mp hsmall
    nlinarith
  have hfact_split : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
    rcases m with _ | m'
    · omega
    · simp [Nat.factorial_succ]
  have hyId_eq : WD * (WV ^ (m - 1) / ((m - 1).factorial : ℝ)) = yId := by
    dsimp only [yId]
    rw [hfact_split]
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm1).ne'
    have hfs_ne : ((m - 1).factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos (m - 1))).ne'
    field_simp [hm_ne, hfs_ne]
  have hlower_cut :
      (1 - 2 * ((m - 1).choose 2 : ℝ) * t) * (1 - t) ^ (m - 1) * yId ≤
        nullExpectedOddCut (rankOneProb (m := m) (W k)) D := by
    have h1 := weightSum_mul_nullExpectedEdges_compl_le_nullExpectedOddCut hm1 (W k) D
    have h2 := mul_le_mul_of_nonneg_left hcompl_ge hWD_pos.le
    have hpow_ge : ((1 - t) * WV) ^ (m - 1) ≤ WDc ^ (m - 1) :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) hWV_pos.le) hWDc_ge (m - 1)
    rw [mul_pow] at hpow_ge
    have h3 :
        WD * ((1 - 2 * ((m - 1).choose 2 : ℝ) * t) *
            (((1 - t) ^ (m - 1) * WV ^ (m - 1)) / ((m - 1).factorial : ℝ))) ≤
          WD * ((1 - 2 * ((m - 1).choose 2 : ℝ) * t) *
            (WDc ^ (m - 1) / ((m - 1).factorial : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow_ge (Nat.cast_nonneg _))
          h1_sub_2choose_nonneg)
        hWD_pos.le
    have halg :
        WD * ((1 - 2 * ((m - 1).choose 2 : ℝ) * t) *
            (((1 - t) ^ (m - 1) * WV ^ (m - 1)) / ((m - 1).factorial : ℝ))) =
          (1 - 2 * ((m - 1).choose 2 : ℝ) * t) * (1 - t) ^ (m - 1) * yId := by
      rw [← hyId_eq]
      ring
    rw [← halg]
    exact h3.trans (h2.trans h1)
  have hlower_bound : -η ≤ nullExpectedOddCut (rankOneProb (m := m) (W k)) D / yId - 1 := by
    have hdiv := (le_div_iff₀ hyId_pos).mpr hlower_cut
    have habs := (abs_lt.mp hlow).1
    linarith
  exact abs_le.mpr ⟨hlower_bound, hupper_bound⟩


end PlugInConsistency

end Papers.arxiv_2104_04047
