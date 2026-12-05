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

public import Papers.arxiv_2105_08114.OptimizationTop
public import Papers.arxiv_2105_08114.SchemeLeakage

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Alternative Probabilistic PIR Scheme and Optimal Tradeoff

Formalization of the alternative probabilistic PIR scheme with shorter message length
$1 \le L < N - 1$ and $M = N (L + 1)^{K - 1}$ query options, its convex and epigraph KKT
optimality across finite and infinite Rényi orders and maximal leakage, its closed-form tradeoff
curves, and its endpoint values at $D = D_{\mathrm{unif}}^{alt}$, $D = 1 / C$, and $D = 1$
(`arXiv:2105.08114v1`, Section IV.A–IV.B, Lemma 2, Theorem 2), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_08114.altUniformRef`, `Papers.arxiv_2105_08114.altOptimalPMF`,
  `Papers.arxiv_2105_08114.altOptimalPMF_expectedDownloadCost`,
  `Papers.arxiv_2105_08114.twoLevelUnifCost_alt`: uniform reference, two-level optimal option
  distribution, and exact download-cost threshold.
- `Papers.arxiv_2105_08114.alt_renyiLeakage_min_ofReal`,
  `Papers.arxiv_2105_08114.alt_renyiLeakage_eq_min_ofReal_iff`,
  `Papers.arxiv_2105_08114.alt_renyiLeakage_min_top`,
  `Papers.arxiv_2105_08114.alt_renyiLeakage_eq_min_top_iff`,
  `Papers.arxiv_2105_08114.alt_exists_maxDiv_minimizer_ne`,
  `Papers.arxiv_2105_08114.alt_maximalLeakage_optimal`: optimality across finite orders
  $0 < \alpha < \infty$, max-divergence $\alpha = \infty$ (including converse failure), and
  maximal leakage.
- `Papers.arxiv_2105_08114.alt_tradeoff_ofReal`,
  `Papers.arxiv_2105_08114.alt_tradeoff_one`,
  `Papers.arxiv_2105_08114.alt_tradeoff_top`,
  `Papers.arxiv_2105_08114.alt_tradeoff_le_inv_pirCapacity`: closed-form tradeoff curves and
  specialization to $1 \le D \le 1 / C$.
- `Papers.arxiv_2105_08114.altOptimalPMF_unifCost`,
  `Papers.arxiv_2105_08114.alt_renyiLeakage_unifCost`,
  `Papers.arxiv_2105_08114.alt_renyiLeakage_pos_at_inv_pirCapacity`,
  `Papers.arxiv_2105_08114.alt_renyiLeakage_one`,
  `Papers.arxiv_2105_08114.alt_normalizedRenyiLeakage_one`: endpoint evaluations at
  $D = D_{\mathrm{unif}}^{alt}$, $D = 1 / C$, and $D = 1$.

## Source correspondence

In `PIR.tex` (`arXiv:2105.08114v1`):
- Section IV.A–IV.B: `altUniformRef`, `altOptimalPMF`,
  `alt_renyiLeakage_min_ofReal`, `alt_renyiLeakage_eq_min_ofReal_iff`, `alt_renyiLeakage_min_top`,
  `alt_renyiLeakage_eq_min_top_iff`, `alt_exists_maxDiv_minimizer_ne`,
  `alt_maximalLeakage_optimal`.
- Section IV.B:
  `alt_tradeoff_ofReal`, `alt_tradeoff_one`, `alt_tradeoff_top`, `alt_tradeoff_le_inv_pirCapacity`,
  `alt_renyiLeakage_unifCost`, `alt_renyiLeakage_pos_at_inv_pirCapacity`, `alt_renyiLeakage_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2105_08114

/-! ### Alternative PIR option distribution, feasibility, and optimality -/

/-- When $N > 0$, $K \ge 2$, and $L \ge 1$, the alternative option count $N (L + 1)^{K - 1}$
strictly exceeds $N$. -/
lemma lt_mul_succ_pow_of_pos {N K L : ℕ} (hN : 0 < N) (hK : 2 ≤ K) (hL : 1 ≤ L) :
    N < N * (L + 1) ^ (K - 1) := by
  have h2 : 2 ≤ (L + 1) ^ (K - 1) := by
    calc 2 ≤ L + 1 := by omega
      _ = (L + 1) ^ 1 := (pow_one _).symm
      _ ≤ (L + 1) ^ (K - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

private lemma add_two_le_mul_succ_pow {N K L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL : 1 ≤ L) :
    N + 2 ≤ N * (L + 1) ^ (K - 1) := by
  have h2 : 2 ≤ (L + 1) ^ (K - 1) := by
    calc 2 ≤ L + 1 := by omega
      _ = (L + 1) ^ 1 := (pow_one _).symm
      _ ≤ (L + 1) ^ (K - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

private lemma lt_pow_nat {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) : N < N ^ K := by
  calc N = N ^ 1 := (pow_one N).symm
    _ < N ^ K := Nat.pow_lt_pow_right (by omega) (by omega)

/-- Uniform privacy-achieving reference distribution on the $N (L + 1)^{K - 1}$ query options of
the alternative PIR scheme. -/
def altUniformRef (N K L : ℕ) (hN : 2 ≤ N) :
    PMF (Fin (N * (L + 1) ^ (K - 1))) :=
  uniformFinPMF _ (Nat.mul_pos (by omega) (pow_pos (Nat.succ_pos L) _))

/-- Definitional unfolding of `altUniformRef`. -/
lemma altUniformRef_def (N K L : ℕ) (hN : 2 ≤ N) :
    altUniformRef N K L hN =
      uniformFinPMF (N * (L + 1) ^ (K - 1))
        (Nat.mul_pos (by omega) (pow_pos (Nat.succ_pos L) _)) := by rfl

/-- Pointwise mass of `altUniformRef`. -/
lemma altUniformRef_apply (N K L : ℕ) (hN : 2 ≤ N)
    (m : Fin (N * (L + 1) ^ (K - 1))) :
    altUniformRef N K L hN m = ((N * (L + 1) ^ (K - 1) : ℕ) : ℝ≥0∞)⁻¹ :=
  uniformFinPMF_apply _ m

/-- Optimal two-level option probability distribution for the alternative PIR scheme with message
length $L \ge 1$ and target expected normalized download cost $D \in [1, 1 + L^{-1}]$. -/
def altOptimalPMF (N K L : ℕ) (hN : 2 ≤ N) (hK : 2 ≤ K) (hL : 1 ≤ L) (D : ℝ) (hD₁ : 1 ≤ D)
    (hD₂ : D ≤ 1 + (L : ℝ)⁻¹) : PMF (Fin (N * (L + 1) ^ (K - 1))) :=
  twoLevelPMF N (N * (L + 1) ^ (K - 1)) L (by omega)
    (lt_mul_succ_pow_of_pos (by omega) hK hL) hL D hD₁ hD₂

/-- Definitional unfolding of `altOptimalPMF`. -/
lemma altOptimalPMF_def (N K L : ℕ) (hN : 2 ≤ N) (hK : 2 ≤ K) (hL : 1 ≤ L) (D : ℝ) (hD₁ : 1 ≤ D)
    (hD₂ : D ≤ 1 + (L : ℝ)⁻¹) :
    altOptimalPMF N K L hN hK hL D hD₁ hD₂ =
      twoLevelPMF N (N * (L + 1) ^ (K - 1)) L (by omega)
        (lt_mul_succ_pow_of_pos (by omega) hK hL) hL D hD₁ hD₂ := by rfl

/-- Evaluation of `altOptimalPMF` on the low-cost direct-download options `m.1 < N`. -/
@[simp]
theorem altOptimalPMF_apply_lt (N K L : ℕ) (hN : 2 ≤ N) (hK : 2 ≤ K) (hL : 1 ≤ L) (D : ℝ)
    (hD₁ : 1 ≤ D) (hD₂ : D ≤ 1 + (L : ℝ)⁻¹) {m : Fin (N * (L + 1) ^ (K - 1))}
    (hm : m.1 < N) :
    (altOptimalPMF N K L hN hK hL D hD₁ hD₂ m).toReal =
      (1 - (L : ℝ) * (D - 1)) / (N : ℝ) := by
  rw [altOptimalPMF_def, toReal_twoLevelPMF_of_lt (by omega) _ hL hD₁ hD₂ hm,
    twoLevelLowProb_def]

/-- Evaluation of `altOptimalPMF` on the higher-step coded options `N ≤ m.1`. -/
@[simp]
theorem altOptimalPMF_apply_le (N K L : ℕ) (hN : 2 ≤ N) (hK : 2 ≤ K) (hL : 1 ≤ L) (D : ℝ)
    (hD₁ : 1 ≤ D) (hD₂ : D ≤ 1 + (L : ℝ)⁻¹) {m : Fin (N * (L + 1) ^ (K - 1))}
    (hm : N ≤ m.1) :
    (altOptimalPMF N K L hN hK hL D hD₁ hD₂ m).toReal =
      (L : ℝ) * (D - 1) / ((N * (L + 1) ^ (K - 1) - N : ℕ) : ℝ) := by
  rw [altOptimalPMF_def, toReal_twoLevelPMF_of_le (by omega) _ hL hD₁ hD₂ hm,
    twoLevelHighProb_def]

/-- Identification of the two-level uniform cost threshold on `N * (L + 1) ^ (K - 1)` options with
`altUniformDownloadCost L K`. -/
theorem twoLevelUnifCost_alt {N K L : ℕ} (hN : 2 ≤ N) :
    twoLevelUnifCost N (N * (L + 1) ^ (K - 1)) L = altUniformDownloadCost L K :=
  twoLevelUnifCost_mul_pow_eq_altUniformDownloadCost (by omega)

/-- Bounds $1 < D_{\mathrm{unif}}^{alt} < 1 + L^{-1}$ for $N \ge 2$, $K \ge 2$, and $L \ge 1$. -/
theorem one_lt_altUniformDownloadCost_and_lt {N K L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (hL : 1 ≤ L) :
    1 < altUniformDownloadCost L K ∧ altUniformDownloadCost L K < 1 + (L : ℝ)⁻¹ := by
  rw [← twoLevelUnifCost_alt hN (K := K) (L := L)]
  exact one_lt_twoLevelUnifCost_and_lt (by omega) (lt_mul_succ_pow_of_pos (by omega) hK hL) hL

/-- Equivalence between `subsetSumPIRProtocol.expectedDownloadCost` and `twoLevelNormalizedCost`
for every `1 ≤ L ≤ N - 1`. -/
theorem subsetSumPIRProtocol_expectedDownloadCost_eq_twoLevel {K N L : ℕ} (hN : 2 ≤ N)
    (hK : 1 ≤ K) (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A] [Fintype A]
    [Nontrivial A] (θ : Fin K) (p : PMF (Fin (N * (L + 1) ^ (K - 1)))) :
    (subsetSumPIRProtocol K N L hN hK A).expectedDownloadCost θ p =
      twoLevelNormalizedCost N L p :=
  (subsetSumPIRProtocol K N L hN hK A).expectedDownloadCost_eq_twoLevelNormalizedCost θ
    (fun m ↦ by
      rw [subsetSumPIRProtocol_optionDownloadCost hN hK hLN A θ m, twoLevelCost_apply])
    p

/-- `altOptimalPMF` achieves exact expected normalized download cost $D$ on
`subsetSumPIRProtocol`. -/
theorem altOptimalPMF_expectedDownloadCost {K N L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL1 : 1 ≤ L)
    (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A] [Fintype A] [Nontrivial A] (θ : Fin K)
    (D : ℝ) (hD₁ : 1 ≤ D) (hD₂ : D ≤ 1 + (L : ℝ)⁻¹) :
    (subsetSumPIRProtocol K N L hN (by omega) A).expectedDownloadCost θ
        (altOptimalPMF N K L hN hK hL1 D hD₁ hD₂) = D := by
  rw [subsetSumPIRProtocol_expectedDownloadCost_eq_twoLevel hN (by omega) hLN A θ,
    altOptimalPMF_def, twoLevelNormalizedCost_twoLevelPMF]

/-- Global optimality of `altOptimalPMF` for minimizing finite-order Rényi leakage
($0 < \alpha < \infty$) among all option distributions achieving download cost $D$ on
`subsetSumPIRProtocol`. -/
theorem alt_renyiLeakage_min_ofReal {K N L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL1 : 1 ≤ L)
    (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A] [Fintype A] [Nontrivial A] (θ : Fin K)
    {D α : ℝ} (hD₁ : 1 ≤ D) (hD₂ : D ≤ 1 + (L : ℝ)⁻¹) (hα : 0 < α)
    {p : PMF (Fin (N * (L + 1) ^ (K - 1)))}
    (hpD : (subsetSumPIRProtocol K N L hN (by omega) A).expectedDownloadCost θ p = D) :
    renyiLeakage (ENNReal.ofReal α) (altOptimalPMF N K L hN hK hL1 D hD₁ hD₂)
        (altUniformRef N K L hN) ≤
      renyiLeakage (ENNReal.ofReal α) p (altUniformRef N K L hN) := by
  rw [subsetSumPIRProtocol_expectedDownloadCost_eq_twoLevel hN (by omega) hLN A θ] at hpD
  exact renyiLeakage_twoLevelPMF_le_ofReal (by omega) (lt_mul_succ_pow_of_pos (by omega) hK hL1)
    hL1 hD₁ hD₂ hα hpD

/-- Strict uniqueness of `altOptimalPMF` among finite-order Rényi leakage minimizers
($0 < \alpha < \infty$) at expected download cost $D$. -/
theorem alt_renyiLeakage_eq_min_ofReal_iff {K N L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL1 : 1 ≤ L)
    (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A] [Fintype A] [Nontrivial A] (θ : Fin K)
    {D α : ℝ} (hD₁ : 1 ≤ D) (hD₂ : D ≤ 1 + (L : ℝ)⁻¹) (hα : 0 < α)
    {p : PMF (Fin (N * (L + 1) ^ (K - 1)))}
    (hpD : (subsetSumPIRProtocol K N L hN (by omega) A).expectedDownloadCost θ p = D) :
    renyiLeakage (ENNReal.ofReal α) p (altUniformRef N K L hN) =
        renyiLeakage (ENNReal.ofReal α) (altOptimalPMF N K L hN hK hL1 D hD₁ hD₂)
          (altUniformRef N K L hN) ↔
      p = altOptimalPMF N K L hN hK hL1 D hD₁ hD₂ := by
  rw [subsetSumPIRProtocol_expectedDownloadCost_eq_twoLevel hN (by omega) hLN A θ] at hpD
  exact renyiLeakage_eq_twoLevelPMF_ofReal_iff (by omega) (lt_mul_succ_pow_of_pos (by omega) hK hL1)
    hL1 hD₁ hD₂ hα hpD

/-- Global maximization of Rényi entropy `(pmfRenyiEntropy (ENNReal.ofReal α) ·).toReal` by
`altOptimalPMF` for $0 < \alpha < \infty$. -/
theorem alt_pmfRenyiEntropy_max_ofReal {K N L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL1 : 1 ≤ L)
    (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A] [Fintype A] [Nontrivial A] (θ : Fin K)
    {D α : ℝ} (hD₁ : 1 ≤ D) (hD₂ : D ≤ 1 + (L : ℝ)⁻¹) (hα : 0 < α)
    {p : PMF (Fin (N * (L + 1) ^ (K - 1)))}
    (hpD : (subsetSumPIRProtocol K N L hN (by omega) A).expectedDownloadCost θ p = D) :
    (pmfRenyiEntropy (ENNReal.ofReal α) p).toReal ≤
      (pmfRenyiEntropy (ENNReal.ofReal α) (altOptimalPMF N K L hN hK hL1 D hD₁ hD₂)).toReal := by
  rw [subsetSumPIRProtocol_expectedDownloadCost_eq_twoLevel hN (by omega) hLN A θ] at hpD
  exact pmfRenyiEntropy_le_twoLevelPMF_ofReal (by omega) (lt_mul_succ_pow_of_pos (by omega) hK hL1)
    hL1 hD₁ hD₂ hα hpD

/-- Strict uniqueness of `altOptimalPMF` as the finite-order Rényi entropy maximizer at expected
download cost $D$. -/
theorem alt_pmfRenyiEntropy_eq_max_ofReal_iff {K N L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL1 : 1 ≤ L)
    (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A] [Fintype A] [Nontrivial A] (θ : Fin K)
    {D α : ℝ} (hD₁ : 1 ≤ D) (hD₂ : D ≤ 1 + (L : ℝ)⁻¹) (hα : 0 < α)
    {p : PMF (Fin (N * (L + 1) ^ (K - 1)))}
    (hpD : (subsetSumPIRProtocol K N L hN (by omega) A).expectedDownloadCost θ p = D) :
    (pmfRenyiEntropy (ENNReal.ofReal α) p).toReal =
        (pmfRenyiEntropy (ENNReal.ofReal α) (altOptimalPMF N K L hN hK hL1 D hD₁ hD₂)).toReal ↔
      p = altOptimalPMF N K L hN hK hL1 D hD₁ hD₂ := by
  rw [subsetSumPIRProtocol_expectedDownloadCost_eq_twoLevel hN (by omega) hLN A θ] at hpD
  exact pmfRenyiEntropy_eq_twoLevelPMF_ofReal_iff (by omega)
    (lt_mul_succ_pow_of_pos (by omega) hK hL1) hL1 hD₁ hD₂ hα hpD

/-- Global optimality of `altOptimalPMF` for minimizing max-divergence leakage ($\alpha = \infty$)
across $1 \le D \le D_{\mathrm{unif}}^{alt}$. -/
theorem alt_renyiLeakage_min_top {K N L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL1 : 1 ≤ L)
    (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A] [Fintype A] [Nontrivial A] (θ : Fin K)
    {D : ℝ} (hD₁ : 1 ≤ D) (hDu : D ≤ altUniformDownloadCost L K)
    {p : PMF (Fin (N * (L + 1) ^ (K - 1)))}
    (hpD : (subsetSumPIRProtocol K N L hN (by omega) A).expectedDownloadCost θ p = D) :
    renyiLeakage ∞ (altOptimalPMF N K L hN hK hL1 D hD₁
        (hDu.trans (one_lt_altUniformDownloadCost_and_lt hN hK hL1).2.le))
        (altUniformRef N K L hN) ≤
      renyiLeakage ∞ p (altUniformRef N K L hN) := by
  rw [subsetSumPIRProtocol_expectedDownloadCost_eq_twoLevel hN (by omega) hLN A θ] at hpD
  rw [← twoLevelUnifCost_alt hN] at hDu
  exact renyiLeakage_twoLevelPMF_le_top (by omega) (lt_mul_succ_pow_of_pos (by omega) hK hL1)
    hL1 hD₁ hDu hpD

/-- Complete characterization of all max-divergence ($\alpha = \infty$) minimizers on the
alternative PIR scheme across $1 \le D \le D_{\mathrm{unif}}^{alt}$: $p_m = \frac{1 - L(D - 1)}{N}$
on $m < N$ and $p_m \le \frac{1 - L(D - 1)}{N}$ on $m \ge N$. -/
theorem alt_renyiLeakage_eq_min_top_iff {K N L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL1 : 1 ≤ L)
    (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A] [Fintype A] [Nontrivial A] (θ : Fin K)
    {D : ℝ} (hD₁ : 1 ≤ D) (hDu : D ≤ altUniformDownloadCost L K)
    {p : PMF (Fin (N * (L + 1) ^ (K - 1)))}
    (hpD : (subsetSumPIRProtocol K N L hN (by omega) A).expectedDownloadCost θ p = D) :
    renyiLeakage ∞ p (altUniformRef N K L hN) =
        renyiLeakage ∞ (altOptimalPMF N K L hN hK hL1 D hD₁
          (hDu.trans (one_lt_altUniformDownloadCost_and_lt hN hK hL1).2.le))
          (altUniformRef N K L hN) ↔
      (∀ m : Fin (N * (L + 1) ^ (K - 1)), m.1 < N →
          (p m).toReal = (1 - (L : ℝ) * (D - 1)) / (N : ℝ)) ∧
        (∀ m : Fin (N * (L + 1) ^ (K - 1)), N ≤ m.1 →
          (p m).toReal ≤ (1 - (L : ℝ) * (D - 1)) / (N : ℝ)) := by
  rw [subsetSumPIRProtocol_expectedDownloadCost_eq_twoLevel hN (by omega) hLN A θ] at hpD
  rw [← twoLevelUnifCost_alt hN] at hDu
  rw [altUniformRef_def, altOptimalPMF_def]
  have heq := renyiLeakage_eq_twoLevelPMF_top_iff (by omega)
    (lt_mul_succ_pow_of_pos (by omega) hK hL1) hL1 hD₁ hDu hpD
  simpa [twoLevelLowProb_def] using heq

/-- Global maximization of min-entropy `(pmfRenyiEntropy ∞ ·).toReal` by `altOptimalPMF` across
$1 \le D \le D_{\mathrm{unif}}^{alt}$. -/
theorem alt_pmfRenyiEntropy_max_top {K N L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL1 : 1 ≤ L)
    (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A] [Fintype A] [Nontrivial A] (θ : Fin K)
    {D : ℝ} (hD₁ : 1 ≤ D) (hDu : D ≤ altUniformDownloadCost L K)
    {p : PMF (Fin (N * (L + 1) ^ (K - 1)))}
    (hpD : (subsetSumPIRProtocol K N L hN (by omega) A).expectedDownloadCost θ p = D) :
    (pmfRenyiEntropy ∞ p).toReal ≤
      (pmfRenyiEntropy ∞ (altOptimalPMF N K L hN hK hL1 D hD₁
        (hDu.trans (one_lt_altUniformDownloadCost_and_lt hN hK hL1).2.le))).toReal := by
  rw [subsetSumPIRProtocol_expectedDownloadCost_eq_twoLevel hN (by omega) hLN A θ] at hpD
  rw [← twoLevelUnifCost_alt hN] at hDu
  exact pmfRenyiEntropy_le_twoLevelPMF_top (by omega) (lt_mul_succ_pow_of_pos (by omega) hK hL1)
    hL1 hD₁ hDu hpD

/-- Complete characterization of min-entropy (`pmfRenyiEntropy ∞`) maximizers on the alternative
PIR scheme across $1 \le D \le D_{\mathrm{unif}}^{alt}$. -/
theorem alt_pmfRenyiEntropy_eq_max_top_iff {K N L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL1 : 1 ≤ L)
    (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A] [Fintype A] [Nontrivial A] (θ : Fin K)
    {D : ℝ} (hD₁ : 1 ≤ D) (hDu : D ≤ altUniformDownloadCost L K)
    {p : PMF (Fin (N * (L + 1) ^ (K - 1)))}
    (hpD : (subsetSumPIRProtocol K N L hN (by omega) A).expectedDownloadCost θ p = D) :
    (pmfRenyiEntropy ∞ p).toReal =
        (pmfRenyiEntropy ∞ (altOptimalPMF N K L hN hK hL1 D hD₁
          (hDu.trans (one_lt_altUniformDownloadCost_and_lt hN hK hL1).2.le))).toReal ↔
      (∀ m : Fin (N * (L + 1) ^ (K - 1)), m.1 < N →
          (p m).toReal = (1 - (L : ℝ) * (D - 1)) / (N : ℝ)) ∧
        (∀ m : Fin (N * (L + 1) ^ (K - 1)), N ≤ m.1 →
          (p m).toReal ≤ (1 - (L : ℝ) * (D - 1)) / (N : ℝ)) := by
  rw [subsetSumPIRProtocol_expectedDownloadCost_eq_twoLevel hN (by omega) hLN A θ] at hpD
  rw [← twoLevelUnifCost_alt hN] at hDu
  rw [altOptimalPMF_def]
  have heq := pmfRenyiEntropy_eq_twoLevelPMF_top_iff (by omega)
    (lt_mul_succ_pow_of_pos (by omega) hK hL1) hL1 hD₁ hDu hpD
  simpa [twoLevelLowProb_def] using heq

/-- Converse failure between infinite-order and finite-order optimality on the alternative PIR
scheme: for any $1 < D < D_{\mathrm{unif}}^{alt}$, there exists a max-divergence minimizer `pAlt`
distinct from `altOptimalPMF` and strictly suboptimal for every finite order $0 < \alpha < \infty$.
-/
theorem alt_exists_maxDiv_minimizer_ne {K N L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL1 : 1 ≤ L)
    (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A] [Fintype A] [Nontrivial A] (θ : Fin K)
    {D : ℝ} (hD₁ : 1 < D) (hDu : D < altUniformDownloadCost L K) :
    let hD₂ : D ≤ 1 + (L : ℝ)⁻¹ :=
      hDu.le.trans (one_lt_altUniformDownloadCost_and_lt hN hK hL1).2.le
    let pStar := altOptimalPMF N K L hN hK hL1 D hD₁.le hD₂
    let U := altUniformRef N K L hN
    ∃ pAlt : PMF (Fin (N * (L + 1) ^ (K - 1))),
      (subsetSumPIRProtocol K N L hN (by omega) A).expectedDownloadCost θ pAlt = D ∧
      renyiLeakage ∞ pAlt U = renyiLeakage ∞ pStar U ∧
      pAlt ≠ pStar ∧
      ∀ α : ℝ, 0 < α →
        renyiLeakage (ENNReal.ofReal α) pStar U < renyiLeakage (ENNReal.ofReal α) pAlt U := by
  rw [← twoLevelUnifCost_alt hN] at hDu
  obtain ⟨pAlt, hpCost, hpTop, hpNe, hpLt⟩ := exists_maxDiv_minimizer_ne_twoLevelPMF
    (by omega : 0 < N) (add_two_le_mul_succ_pow hN hK hL1) hL1 hD₁ hDu
  refine ⟨pAlt, ?_, hpTop, hpNe, hpLt⟩
  rwa [subsetSumPIRProtocol_expectedDownloadCost_eq_twoLevel hN (by omega) hLN A θ]

/-- Closed-form maximal leakage of `altOptimalPMF` at every database `n` across
$1 \le D \le D_{\mathrm{unif}}^{alt}$. -/
theorem alt_maximalLeakage_eq {K N L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL1 : 1 ≤ L)
    (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A] {D : ℝ} (hD₁ : 1 ≤ D)
    (hDu : D ≤ altUniformDownloadCost L K) (n : Fin N) :
    let M := N * (L + 1) ^ (K - 1)
    let hD₂ : D ≤ 1 + (L : ℝ)⁻¹ :=
      hDu.trans (one_lt_altUniformDownloadCost_and_lt hN hK hL1).2.le
    (subsetSumPIRProtocol K N L hN (by omega) A).maximalLeakage
        (altOptimalPMF N K L hN hK hL1 D hD₁ hD₂) n =
      Real.log (((N + (K - 1) * L : ℕ) : ℝ) * ((1 - (L : ℝ) * (D - 1)) / (N : ℝ)) +
        ((M - (N + (K - 1) * L) : ℕ) : ℝ) *
          ((L : ℝ) * (D - 1) / ((M - N : ℕ) : ℝ))) := by
  intro M hD₂
  rw [← twoLevelUnifCost_alt hN] at hDu
  have hle : twoLevelHighProb N M L D ≤ twoLevelLowProb N L D :=
    (twoLevelHighProb_le_twoLevelLowProb_iff (by omega)
      (lt_mul_succ_pow_of_pos (by omega) hK hL1) hL1 D).2 hDu
  have hm := subsetSumPIRProtocol_maximalLeakage_twoLevel hN hK hLN A
    (p := altOptimalPMF N K L hN hK hL1 D hD₁ hD₂)
    (τ₁ := twoLevelLowProb N L D) (τ₂ := twoLevelHighProb N M L D)
    (fun m hm ↦ by rw [altOptimalPMF_apply_lt, twoLevelLowProb_def]; exact hm)
    (fun m hm ↦ by rw [altOptimalPMF_apply_le, twoLevelHighProb_def]; exact hm)
    hle n
  simpa [twoLevelLowProb_def, twoLevelHighProb_def] using hm

/-- Global maximal-leakage optimality of `altOptimalPMF` across all option distributions `p` with
expected normalized download cost $D \in [1, D_{\mathrm{unif}}^{alt}]$. -/
theorem alt_maximalLeakage_optimal {K N L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL1 : 1 ≤ L)
    (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A] [Fintype A] [Nontrivial A] (θ : Fin K)
    {D : ℝ} (hD₁ : 1 ≤ D) (hDu : D ≤ altUniformDownloadCost L K)
    {p : PMF (Fin (N * (L + 1) ^ (K - 1)))}
    (hpD : (subsetSumPIRProtocol K N L hN (by omega) A).expectedDownloadCost θ p = D)
    (n : Fin N) :
    let hD₂ : D ≤ 1 + (L : ℝ)⁻¹ :=
      hDu.trans (one_lt_altUniformDownloadCost_and_lt hN hK hL1).2.le
    let S := subsetSumPIRProtocol K N L hN (by omega) A
    let pStar := altOptimalPMF N K L hN hK hL1 D hD₁ hD₂
    (∃ n' : Fin N, S.maximalLeakage pStar n ≤ S.maximalLeakage p n') ∧
      S.maximalLeakage pStar n ≤ ⨆ n' : Fin N, S.maximalLeakage p n' := by
  intro hD₂ S pStar
  have hlb := subsetSumPIRProtocol_maximalLeakage_lower_bound hN hK hL1 hLN A hpD
  have heq := alt_maximalLeakage_eq hN hK hL1 hLN A hD₁ hDu n
  dsimp only at hlb heq
  rwa [← heq] at hlb

/-! ### Closed-form tradeoff curves and extreme endpoints -/

/-- Closed-form optimal Rényi leakage of the alternative PIR scheme for finite orders
$0 < \alpha < \infty$ with $\alpha \ne 1$ across $1 \le D \le D_{\mathrm{unif}}^{alt}$. -/
theorem alt_tradeoff_ofReal {N K L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL1 : 1 ≤ L) {α D : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≠ 1) (hD₁ : 1 ≤ D) (hDu : D ≤ altUniformDownloadCost L K) :
    let hD₂ : D ≤ 1 + (L : ℝ)⁻¹ :=
      hDu.trans (one_lt_altUniformDownloadCost_and_lt hN hK hL1).2.le
    renyiLeakage (ENNReal.ofReal α) (altOptimalPMF N K L hN hK hL1 D hD₁ hD₂)
        (altUniformRef N K L hN) =
      (α - 1)⁻¹ * Real.log ((N : ℝ) * ((1 - (L : ℝ) * (D - 1)) / (N : ℝ)) ^ α +
        ((N * (L + 1) ^ (K - 1) - N : ℕ) : ℝ) *
          ((L : ℝ) * (D - 1) / ((N * (L + 1) ^ (K - 1) - N : ℕ) : ℝ)) ^ α) +
        Real.log ((N * (L + 1) ^ (K - 1) : ℕ) : ℝ) := by
  intro hD₂
  rw [altOptimalPMF_def, altUniformRef_def,
    twoLevelOptimalLeakage_ofReal (by omega) (lt_mul_succ_pow_of_pos (by omega) hK hL1)
      hL1 hD₁ hD₂ hα₀ hα₁,
    twoLevelLowProb_def, twoLevelHighProb_def]

/-- Closed-form optimal Kullback–Leibler leakage ($\alpha = 1$) of the alternative PIR scheme across
$1 \le D \le D_{\mathrm{unif}}^{alt}$. -/
theorem alt_tradeoff_one {N K L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL1 : 1 ≤ L) {D : ℝ}
    (hD₁ : 1 ≤ D) (hDu : D ≤ altUniformDownloadCost L K) :
    let hD₂ : D ≤ 1 + (L : ℝ)⁻¹ :=
      hDu.trans (one_lt_altUniformDownloadCost_and_lt hN hK hL1).2.le
    renyiLeakage 1 (altOptimalPMF N K L hN hK hL1 D hD₁ hD₂) (altUniformRef N K L hN) =
      (1 - (L : ℝ) * (D - 1)) * Real.log ((1 - (L : ℝ) * (D - 1)) / (N : ℝ)) +
        (L : ℝ) * (D - 1) *
          Real.log ((L : ℝ) * (D - 1) / ((N * (L + 1) ^ (K - 1) - N : ℕ) : ℝ)) +
        Real.log ((N * (L + 1) ^ (K - 1) : ℕ) : ℝ) := by
  intro hD₂
  rw [altOptimalPMF_def, altUniformRef_def,
    twoLevelOptimalLeakage_one (by omega) (lt_mul_succ_pow_of_pos (by omega) hK hL1)
      hL1 hD₁ hD₂,
    twoLevelLowProb_def, twoLevelHighProb_def]

/-- Closed-form optimal max-divergence leakage ($\alpha = \infty$) of the alternative PIR scheme
across $1 \le D \le D_{\mathrm{unif}}^{alt}$. -/
theorem alt_tradeoff_top {N K L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL1 : 1 ≤ L) {D : ℝ}
    (hD₁ : 1 ≤ D) (hDu : D ≤ altUniformDownloadCost L K) :
    let hD₂ : D ≤ 1 + (L : ℝ)⁻¹ :=
      hDu.trans (one_lt_altUniformDownloadCost_and_lt hN hK hL1).2.le
    renyiLeakage ∞ (altOptimalPMF N K L hN hK hL1 D hD₁ hD₂) (altUniformRef N K L hN) =
      Real.log ((1 - (L : ℝ) * (D - 1)) / (N : ℝ)) +
        Real.log ((N * (L + 1) ^ (K - 1) : ℕ) : ℝ) := by
  intro hD₂
  rw [← twoLevelUnifCost_alt hN] at hDu
  rw [altOptimalPMF_def, altUniformRef_def,
    twoLevelOptimalLeakage_top (by omega) (lt_mul_succ_pow_of_pos (by omega) hK hL1)
      hL1 hD₁ hDu,
    twoLevelLowProb_def]

/-- Specialization of the alternative PIR optimal tradeoff formulas, achievability, and optimality
to the capacity interval $1 \le D \le 1 / C$ when $1 \le L < N - 1$ and $K \ge 2$. -/
theorem alt_tradeoff_le_inv_pirCapacity {N K L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL1 : 1 ≤ L)
    (hLN : L < N - 1) (A : Type*) [AddCommGroup A] [Fintype A] [Nontrivial A] (θ : Fin K)
    {D : ℝ} (hD₁ : 1 ≤ D) (hDC : D ≤ (pirCapacity N K)⁻¹) :
    let hDu : D ≤ altUniformDownloadCost L K :=
      hDC.trans (inv_pirCapacity_lt_altUniformDownloadCost hL1 hLN hK).1.le
    let hD₂ : D ≤ 1 + (L : ℝ)⁻¹ :=
      hDu.trans (one_lt_altUniformDownloadCost_and_lt hN hK hL1).2.le
    let S := subsetSumPIRProtocol K N L hN (by omega) A
    let pStar := altOptimalPMF N K L hN hK hL1 D hD₁ hD₂
    let U := altUniformRef N K L hN
    S.IsDecodable ∧
      S.expectedDownloadCost θ pStar = D ∧
      (∀ α : ℝ, 0 < α → α ≠ 1 →
        renyiLeakage (ENNReal.ofReal α) pStar U =
          (α - 1)⁻¹ * Real.log ((N : ℝ) * ((1 - (L : ℝ) * (D - 1)) / (N : ℝ)) ^ α +
            ((N * (L + 1) ^ (K - 1) - N : ℕ) : ℝ) *
              ((L : ℝ) * (D - 1) / ((N * (L + 1) ^ (K - 1) - N : ℕ) : ℝ)) ^ α) +
            Real.log ((N * (L + 1) ^ (K - 1) : ℕ) : ℝ)) ∧
      renyiLeakage 1 pStar U =
        (1 - (L : ℝ) * (D - 1)) * Real.log ((1 - (L : ℝ) * (D - 1)) / (N : ℝ)) +
          (L : ℝ) * (D - 1) *
            Real.log ((L : ℝ) * (D - 1) / ((N * (L + 1) ^ (K - 1) - N : ℕ) : ℝ)) +
          Real.log ((N * (L + 1) ^ (K - 1) : ℕ) : ℝ) ∧
      renyiLeakage ∞ pStar U =
        Real.log ((1 - (L : ℝ) * (D - 1)) / (N : ℝ)) +
          Real.log ((N * (L + 1) ^ (K - 1) : ℕ) : ℝ) ∧
      (∀ (p : PMF (Fin (N * (L + 1) ^ (K - 1)))),
        S.expectedDownloadCost θ p = D →
          (∀ α : ℝ, 0 < α →
            renyiLeakage (ENNReal.ofReal α) pStar U ≤ renyiLeakage (ENNReal.ofReal α) p U) ∧
          renyiLeakage ∞ pStar U ≤ renyiLeakage ∞ p U) := by
  intro hDu hD₂ S pStar U
  refine ⟨subsetSumPIRProtocol_isDecodable hN (by omega) (by omega) A,
    altOptimalPMF_expectedDownloadCost hN hK hL1 (by omega) A θ D hD₁ hD₂,
    fun α hα₀ hα₁ ↦ alt_tradeoff_ofReal hN hK hL1 hα₀ hα₁ hD₁ hDu,
    alt_tradeoff_one hN hK hL1 hD₁ hDu,
    alt_tradeoff_top hN hK hL1 hD₁ hDu,
    fun p hpD ↦ ⟨fun α hα ↦ alt_renyiLeakage_min_ofReal hN hK hL1 (by omega) A θ hD₁ hD₂ hα hpD,
      alt_renyiLeakage_min_top hN hK hL1 (by omega) A θ hD₁ hDu hpD⟩⟩

/-- At the uniform download cost $D = D_{\mathrm{unif}}^{alt}$, `altOptimalPMF` coincides with
`altUniformRef`. -/
theorem altOptimalPMF_unifCost {N K L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL1 : 1 ≤ L) :
    altOptimalPMF N K L hN hK hL1 (altUniformDownloadCost L K)
        (one_lt_altUniformDownloadCost_and_lt hN hK hL1).1.le
        (one_lt_altUniformDownloadCost_and_lt hN hK hL1).2.le = altUniformRef N K L hN := by
  rw [altOptimalPMF_def, altUniformRef_def]
  have hEq : altUniformDownloadCost L K = twoLevelUnifCost N (N * (L + 1) ^ (K - 1)) L :=
    (twoLevelUnifCost_alt hN).symm
  have h₁ : twoLevelPMF N (N * (L + 1) ^ (K - 1)) L (by omega)
      (lt_mul_succ_pow_of_pos (by omega) hK hL1) hL1 (altUniformDownloadCost L K)
      (one_lt_altUniformDownloadCost_and_lt hN hK hL1).1.le
      (one_lt_altUniformDownloadCost_and_lt hN hK hL1).2.le =
      twoLevelPMF N (N * (L + 1) ^ (K - 1)) L (by omega)
        (lt_mul_succ_pow_of_pos (by omega) hK hL1) hL1
        (twoLevelUnifCost N (N * (L + 1) ^ (K - 1)) L)
        (hEq ▸ (one_lt_altUniformDownloadCost_and_lt hN hK hL1).1.le)
        (hEq ▸ (one_lt_altUniformDownloadCost_and_lt hN hK hL1).2.le) := by ext m; simp [hEq]
  exact h₁.trans (twoLevelPMF_twoLevelUnifCost (by omega)
    (lt_mul_succ_pow_of_pos (by omega) hK hL1) hL1 _ _)

/-- At the uniform download cost $D = D_{\mathrm{unif}}^{alt}$, the alternative PIR scheme incurs
zero Rényi leakage for every order $\alpha \in [0, \infty]$. -/
theorem alt_renyiLeakage_unifCost {N K L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL1 : 1 ≤ L)
    (α : ℝ≥0∞) :
    renyiLeakage α (altOptimalPMF N K L hN hK hL1 (altUniformDownloadCost L K)
        (one_lt_altUniformDownloadCost_and_lt hN hK hL1).1.le
        (one_lt_altUniformDownloadCost_and_lt hN hK hL1).2.le)
        (altUniformRef N K L hN) = 0 := by
  rw [altOptimalPMF_unifCost hN hK hL1, renyiLeakage_def, renyiDiv_self, ENNReal.toReal_zero]

/-- At the capacity threshold $D = 1 / C$, when $1 \le L < N - 1$ and $K \ge 2$, the alternative
PIR scheme still has strictly positive Rényi leakage for every $\alpha \ne 0$, whereas the symmetric
TSC scheme achieves zero leakage. -/
theorem alt_renyiLeakage_pos_at_inv_pirCapacity {N K L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (hL1 : 1 ≤ L) (hLN : L < N - 1) {α : ℝ≥0∞} (hα : α ≠ 0) :
    let D := (pirCapacity N K)⁻¹
    let hD₁ : 1 ≤ D := one_le_inv_pirCapacity (by omega)
    let hD₂_alt : D ≤ 1 + (L : ℝ)⁻¹ :=
      (inv_pirCapacity_lt_altUniformDownloadCost hL1 hLN hK).1.le.trans
        (one_lt_altUniformDownloadCost_and_lt hN hK hL1).2.le
    let hD₂_tsc : D ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹ :=
      le_of_eq_of_le (twoLevelUnifCost_pow_eq_inv_pirCapacity (K := K) hN (by omega)).symm
        (one_lt_twoLevelUnifCost_and_lt (by omega : 0 < N)
          (lt_of_eq_of_lt (pow_one N).symm (Nat.pow_lt_pow_right (by omega) (by omega)))
          (Nat.sub_pos_of_lt (by omega : 1 < N))).2.le
    0 < renyiLeakage α (altOptimalPMF N K L hN hK hL1 D hD₁ hD₂_alt)
        (altUniformRef N K L hN) ∧
      renyiLeakage α
        (twoLevelPMF N (N ^ K) (N - 1) (by omega)
          (lt_of_eq_of_lt (pow_one N).symm (Nat.pow_lt_pow_right (by omega) (by omega)))
          (by omega) D hD₁ hD₂_tsc)
        (uniformFinPMF (N ^ K) (pow_pos (by omega) K)) = 0 := by
  intro D hD₁ hD₂_alt hD₂_tsc
  have hu_alt : ∀ m : Fin (N * (L + 1) ^ (K - 1)), altUniformRef N K L hN m ≠ 0 := fun m ↦ by
    rw [altUniformRef_apply]; exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  constructor
  · refine lt_of_le_of_ne (renyiLeakage_nonneg α _ _) fun h0 ↦ ?_
    have hEq := (renyiLeakage_eq_zero_iff hα _ hu_alt).1 h0.symm
    have hcost := congrArg (twoLevelNormalizedCost N L) hEq
    rw [altOptimalPMF_def, twoLevelNormalizedCost_twoLevelPMF, altUniformRef_def,
      twoLevelNormalizedCost_uniformFinPMF (by omega) (lt_mul_succ_pow_of_pos (by omega) hK hL1)
        hL1,
      twoLevelUnifCost_alt hN] at hcost
    exact (inv_pirCapacity_lt_altUniformDownloadCost hL1 hLN hK).1.ne hcost
  · have hEq : D = twoLevelUnifCost N (N ^ K) (N - 1) :=
      (twoLevelUnifCost_pow_eq_inv_pirCapacity hN (by omega)).symm
    have hpmf : twoLevelPMF N (N ^ K) (N - 1) (by omega) (lt_pow_nat hN hK)
        (by omega) D hD₁ hD₂_tsc = uniformFinPMF (N ^ K) (pow_pos (by omega) K) := by
      have htsc := twoLevelPMF_twoLevelUnifCost (N := N) (M := N ^ K) (L := N - 1)
        (by omega) (lt_pow_nat hN hK) (by omega) (hEq ▸ hD₁) (hEq ▸ hD₂_tsc)
      convert htsc using 2
    rw [hpmf, renyiLeakage_def, renyiDiv_self, ENNReal.toReal_zero]

private lemma succ_pow_ge_two {K L : ℕ} (hK : 2 ≤ K) (hL : 1 ≤ L) : 2 ≤ (L + 1) ^ (K - 1) :=
  calc 2 ≤ L + 1 := by omega
    _ = (L + 1) ^ 1 := (pow_one _).symm
    _ ≤ (L + 1) ^ (K - 1) := Nat.pow_le_pow_right (by omega) (by omega)

private lemma twoLevel_renyi_at_one_ofReal {N q L : ℕ} (hN : 0 < N) (hq : 2 ≤ q) (hL : 1 ≤ L)
    {α : ℝ} (hα : 0 < α) :
    let hNM : N < N * q := by nlinarith
    let hD₂ : (1 : ℝ) ≤ 1 + (L : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    renyiLeakage (ENNReal.ofReal α) (twoLevelPMF N (N * q) L hN hNM hL 1 le_rfl hD₂)
        (uniformFinPMF (N * q) (hN.trans hNM)) = Real.log (q : ℝ) := by
  intro hNM hD₂
  have hNpos : (0 : ℝ) < N := by positivity
  have hqpos : (0 : ℝ) < q := by positivity
  rcases eq_or_ne α 1 with rfl | hα₁
  · rw [ENNReal.ofReal_one, twoLevelOptimalLeakage_one hN hNM hL le_rfl hD₂, twoLevelLowProb_def]
    simp only [sub_self, mul_zero, sub_zero, one_mul, one_div]
    rw [Real.log_inv, Nat.cast_mul, Real.log_mul hNpos.ne' hqpos.ne']; ring
  · rw [twoLevelOptimalLeakage_ofReal hN hNM hL le_rfl hD₂ hα hα₁, twoLevelLowProb_def,
      twoLevelHighProb_def]
    simp only [sub_self, mul_zero, zero_div, Real.zero_rpow hα.ne', add_zero, sub_zero, one_div]
    have hlog : Real.log ((N : ℝ) * ((N : ℝ)⁻¹) ^ α) = (1 - α) * Real.log N := by
      rw [show (N : ℝ) * ((N : ℝ)⁻¹) ^ α = (N : ℝ) ^ (1 - α) by
        rw [Real.inv_rpow hNpos.le, ← Real.rpow_neg hNpos.le, sub_eq_add_neg,
          Real.rpow_add hNpos, Real.rpow_one], Real.log_rpow hNpos]
    rw [hlog, Nat.cast_mul, Real.log_mul hNpos.ne' hqpos.ne']
    have hα1 : α - 1 ≠ 0 := sub_ne_zero.2 hα₁
    field_simp [hα1]; ring

private lemma twoLevel_renyi_at_one_top {N q L : ℕ} (hN : 0 < N) (hq : 2 ≤ q) (hL : 1 ≤ L) :
    let hNM : N < N * q := by nlinarith
    let hDu : (1 : ℝ) ≤ twoLevelUnifCost N (N * q) L :=
      (one_lt_twoLevelUnifCost_and_lt hN hNM hL).1.le
    renyiLeakage ∞ (twoLevelPMF N (N * q) L hN hNM hL 1 le_rfl
        (hDu.trans (one_lt_twoLevelUnifCost_and_lt hN hNM hL).2.le))
        (uniformFinPMF (N * q) (hN.trans hNM)) = Real.log (q : ℝ) := by
  intro hNM hDu
  have hNpos : (0 : ℝ) < N := by positivity
  have hqpos : (0 : ℝ) < q := by positivity
  rw [twoLevelOptimalLeakage_top hN hNM hL le_rfl hDu, twoLevelLowProb_def]
  simp only [sub_self, mul_zero, sub_zero, one_div, Real.log_inv, Nat.cast_mul,
    Real.log_mul hNpos.ne' hqpos.ne']; ring

/-- General $D = 1$ Rényi leakage $\log q$ of `twoLevelPMF N M L` whenever $M = N q$ ($N > 0$,
$q \ge 2$, $L \ge 1$) for every positive order $\alpha \in (0, \infty]$. -/
lemma twoLevel_renyiLeakage_at_one {N M q L : ℕ} (hN : 0 < N) (hq : 2 ≤ q) (hL : 1 ≤ L)
    (hM : M = N * q) {α : ℝ≥0∞} (hα : 0 < α) :
    let hNM : N < M := by subst hM; nlinarith
    let hD₂ : (1 : ℝ) ≤ 1 + (L : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    renyiLeakage α (twoLevelPMF N M L hN hNM hL 1 le_rfl hD₂)
        (uniformFinPMF M (hN.trans hNM)) = Real.log (q : ℝ) := by
  subst hM
  intro hNM hD₂
  by_cases htop : α = ∞
  · subst htop; exact twoLevel_renyi_at_one_top hN hq hL
  · have h := twoLevel_renyi_at_one_ofReal hN hq hL (ENNReal.toReal_pos hα.ne' htop)
    rwa [ENNReal.ofReal_toReal htop] at h

/-- At minimum download cost $D = 1$, the alternative PIR scheme incurs Rényi leakage
$\log ((L + 1)^{K - 1})$ for every finite Rényi order $0 < \alpha < \infty$. -/
theorem alt_renyiLeakage_one_ofReal {N K L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL1 : 1 ≤ L)
    {α : ℝ} (hα : 0 < α) :
    let hD₂ : (1 : ℝ) ≤ 1 + (L : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    renyiLeakage (ENNReal.ofReal α) (altOptimalPMF N K L hN hK hL1 1 le_rfl hD₂)
        (altUniformRef N K L hN) = Real.log (((L + 1) ^ (K - 1) : ℕ) : ℝ) := by
  simpa [altOptimalPMF_def, altUniformRef_def] using
    twoLevel_renyi_at_one_ofReal (by omega) (succ_pow_ge_two hK hL1) hL1 hα

/-- At minimum download cost $D = 1$, the alternative PIR scheme incurs max-divergence leakage
($\alpha = \infty$) equal to $\log ((L + 1)^{K - 1})$. -/
theorem alt_renyiLeakage_one_top {N K L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL1 : 1 ≤ L) :
    let hD₂ : (1 : ℝ) ≤ 1 + (L : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    renyiLeakage ∞ (altOptimalPMF N K L hN hK hL1 1 le_rfl hD₂) (altUniformRef N K L hN) =
      Real.log (((L + 1) ^ (K - 1) : ℕ) : ℝ) := by
  simpa [altOptimalPMF_def, altUniformRef_def] using
    twoLevel_renyi_at_one_top (by omega) (succ_pow_ge_two hK hL1) hL1

/-- At minimum download cost $D = 1$, the alternative PIR scheme incurs Rényi leakage
$\log ((L + 1)^{K - 1})$ for every positive order $\alpha \in (0, \infty]$. -/
theorem alt_renyiLeakage_one {N K L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL1 : 1 ≤ L)
    {α : ℝ≥0∞} (hα : 0 < α) :
    let hD₂ : (1 : ℝ) ≤ 1 + (L : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    renyiLeakage α (altOptimalPMF N K L hN hK hL1 1 le_rfl hD₂) (altUniformRef N K L hN) =
      Real.log (((L + 1) ^ (K - 1) : ℕ) : ℝ) := by
  by_cases htop : α = ∞
  · subst htop; exact alt_renyiLeakage_one_top hN hK hL1
  · have h := alt_renyiLeakage_one_ofReal hN hK hL1 (ENNReal.toReal_pos hα.ne' htop)
    rwa [ENNReal.ofReal_toReal htop] at h

/-- Normalized Rényi leakage of the alternative PIR scheme at $D = 1$ for every positive order
$\alpha \in (0, \infty]$. -/
theorem alt_normalizedRenyiLeakage_one {N K L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL1 : 1 ≤ L)
    {α : ℝ≥0∞} (hα : 0 < α) :
    let hD₂ : (1 : ℝ) ≤ 1 + (L : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    normalizedRenyiLeakage α (altOptimalPMF N K L hN hK hL1 1 le_rfl hD₂)
        (altUniformRef N K L hN) =
      ((K - 1 : ℕ) : ℝ) * Real.log (L + 1 : ℝ) /
        (Real.log N + ((K - 1 : ℕ) : ℝ) * Real.log (L + 1 : ℝ)) := by
  intro hD₂
  have hM : 0 < N * (L + 1) ^ (K - 1) := Nat.mul_pos (by omega) (pow_pos (Nat.succ_pos L) _)
  have hNpos : (0 : ℝ) < N := by positivity
  have hpowpos : (0 : ℝ) < ((L + 1) ^ (K - 1) : ℕ) := by positivity
  rw [altUniformRef_def, normalizedRenyiLeakage_uniform_eq hM, ← altUniformRef_def N K L hN,
    alt_renyiLeakage_one hN hK hL1 hα, Nat.cast_mul, Real.log_mul hNpos.ne' hpowpos.ne']
  simp [Real.log_pow]

/-- Normalized Rényi leakage of the alternative PIR scheme at $D = 1$ for any $0 < \alpha < \infty$.
-/
theorem alt_normalizedRenyiLeakage_one_ofReal {N K L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL1 : 1 ≤ L)
    {α : ℝ} (hα : 0 < α) :
    let hD₂ : (1 : ℝ) ≤ 1 + (L : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    normalizedRenyiLeakage (ENNReal.ofReal α) (altOptimalPMF N K L hN hK hL1 1 le_rfl hD₂)
        (altUniformRef N K L hN) =
      ((K - 1 : ℕ) : ℝ) * Real.log (L + 1 : ℝ) /
        (Real.log N + ((K - 1 : ℕ) : ℝ) * Real.log (L + 1 : ℝ)) :=
  alt_normalizedRenyiLeakage_one hN hK hL1 (by simpa)

/-- Normalized Rényi leakage of the alternative PIR scheme at $D = 1$ for $\alpha = \infty$. -/
theorem alt_normalizedRenyiLeakage_one_top {N K L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (hL1 : 1 ≤ L) :
    let hD₂ : (1 : ℝ) ≤ 1 + (L : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    normalizedRenyiLeakage ∞ (altOptimalPMF N K L hN hK hL1 1 le_rfl hD₂)
        (altUniformRef N K L hN) =
      ((K - 1 : ℕ) : ℝ) * Real.log (L + 1 : ℝ) /
        (Real.log N + ((K - 1 : ℕ) : ℝ) * Real.log (L + 1 : ℝ)) :=
  alt_normalizedRenyiLeakage_one hN hK hL1 (by simp)

end Papers.arxiv_2105_08114
