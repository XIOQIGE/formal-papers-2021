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
public import Mathlib.Data.ZMod.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Optimal Tradeoff for the Symmetric Tian–Sun–Chen PIR Scheme

Optimal option distributions, Rényi-entropy and maximal-leakage alignments, closed-form
information-leakage vs. download-cost tradeoff curves across $\alpha \in (0, 1) \cup (1, \infty)$,
$\alpha = 1$, and $\alpha = \infty$, extreme-point evaluations, and concrete numerical examples
($N = 3, K = 2$ and $N = 4, K = 2$) for `symmetricTSCProtocol` (`arXiv:2105.08114v1`, Section
III.B–III.D, Lemma 1, Remarks 1–3, Theorem 1, and Tables I–II), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_08114.tscUniformRef`, `Papers.arxiv_2105_08114.tscOptimalPMF`,
  `Papers.arxiv_2105_08114.tscOptimalPMF_expectedDownloadCost`,
  `Papers.arxiv_2105_08114.twoLevelUnifCost_tsc`: uniform reference and optimal two-level
  option distribution on `Fin (N ^ K)`, operational download-cost realization, and capacity bridge.
- `Papers.arxiv_2105_08114.tsc_renyiLeakage_min_ofReal`,
  `Papers.arxiv_2105_08114.tsc_renyiLeakage_eq_min_ofReal_iff`,
  `Papers.arxiv_2105_08114.tsc_pmfRenyiEntropy_max_ofReal`,
  `Papers.arxiv_2105_08114.tsc_renyiLeakage_min_top`,
  `Papers.arxiv_2105_08114.tsc_renyiLeakage_eq_min_top_iff`,
  `Papers.arxiv_2105_08114.tsc_exists_maxDiv_minimizer_ne`,
  `Papers.arxiv_2105_08114.tsc_maximalLeakage_optimal`: optimality, strict finite-order
  uniqueness, Rényi-entropy maximization, $\alpha = \infty$ characterization and converse failure,
  and maximal-leakage optimality on `symmetricTSCProtocol`.
- `Papers.arxiv_2105_08114.tsc_tradeoff_ofReal`,
  `Papers.arxiv_2105_08114.tsc_tradeoff_one`, `Papers.arxiv_2105_08114.tsc_tradeoff_top`,
  `Papers.arxiv_2105_08114.tsc_optimal_tradeoff`: closed-form optimal tradeoff curves and
  bundled achievability/optimality theorem across $1 \le D \le 1 / C$.
- `Papers.arxiv_2105_08114.tsc_perfect_privacy_endpoint`,
  `Papers.arxiv_2105_08114.tsc_minimum_download_endpoint`: extreme-point evaluations at
  $D = 1 / C$ ($\rho_\alpha = 0$) and $D = 1$ ($\rho_\alpha = \log N^{K - 1}$).
- `Papers.arxiv_2105_08114.tsc_example_N3K2`, `Papers.arxiv_2105_08114.tsc_example_N4K2`,
  `Papers.arxiv_2105_08114.tsc_joint_nonvacuity`: concrete protocol instantiations on `ZMod 2`
  and joint satisfiability witness in the strict tradeoff interior.

## Source correspondence

In `PIR.tex` (`arXiv:2105.08114v1`):
- Section III.B:
  `tscUniformRef`, `tscOptimalPMF`, `tscOptimalPMF_apply_lt`, `tscOptimalPMF_apply_le`,
  `tsc_renyiLeakage_min_ofReal`, `tsc_renyiLeakage_eq_min_ofReal_iff`,
  `tsc_renyiLeakage_min_top`, `tsc_renyiLeakage_eq_min_top_iff`.
- Section III.B, Remarks 1–2 (`PIR.tex:819–827`): `tsc_pmfRenyiEntropy_max_ofReal`,
  `tsc_pmfRenyiEntropy_eq_max_ofReal_iff`, `tsc_pmfRenyiEntropy_max_top`,
  `tsc_pmfRenyiEntropy_eq_max_top_iff`, `tsc_exists_maxDiv_minimizer_ne`,
  `tscOptimalPMF_maximalLeakage`, `tsc_maximalLeakage_optimal`.
- Section III.C:
  `tsc_tradeoff_ofReal`, `tsc_tradeoff_one`, `tsc_tradeoff_top`, `tsc_optimal_tradeoff`.
- Section III.D (`\label{remark3}`, `PIR.tex:865–1055`): `tsc_perfect_privacy_endpoint`,
  `tsc_minimum_download_endpoint`, `tsc_example_N3K2`, `tsc_example_N4K2`, `tsc_joint_nonvacuity`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2105_08114

/-! ### Symmetric TSC reference, two-level option distribution, and cost feasibility -/

/-- For $N \ge 2$ and $K \ge 2$, the total option count strictly exceeds $N$: $N < N^K$. -/
lemma lt_pow_of_two_le {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) : N < N ^ K := by
  have hpow : 2 ≤ N ^ (K - 1) := by
    calc 2 ≤ N := hN
      _ = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ (K - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  calc N = N * 1 := (Nat.mul_one N).symm
    _ < N * 2 := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    _ ≤ N * N ^ (K - 1) := Nat.mul_le_mul_left N hpow
    _ = N ^ K := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]

private lemma add_two_le_pow_of_two_le {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) : N + 2 ≤ N ^ K := by
  have hpow : 2 ≤ N ^ (K - 1) := by
    calc 2 ≤ N := hN
      _ = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ (K - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hmul : 2 * N ≤ N * N ^ (K - 1) := Nat.mul_le_mul_right N hpow |>.trans_eq (mul_comm _ _)
  have hpow_eq : N * N ^ (K - 1) = N ^ K := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  omega

private lemma add_mul_pred_lt_pow {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) :
    N + (K - 1) * (N - 1) < N ^ K := by
  rw [← sum_stepOptionCount_tsc (by omega) (by omega)]
  have hsub01 : ({0, 1} : Finset ℕ) ⊆ Finset.range K := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_range.2 (by omega)
  have hle := Finset.sum_le_sum_of_subset hsub01 (f := stepOptionCount N K (N - 1))
  rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ 1)] at hle
  have h0 : stepOptionCount N K (N - 1) 0 = N := by simp [stepOptionCount_def]
  have h1' : stepOptionCount N K (N - 1) 1 = N * (N - 1) * (K - 1) := by
    simp [stepOptionCount_def]
  rw [h0, h1'] at hle
  have hstrict : (K - 1) * (N - 1) < N * (N - 1) * (K - 1) := by
    have hp : 0 < (N - 1) * (K - 1) := Nat.mul_pos (by omega) (by omega)
    calc (K - 1) * (N - 1) = 1 * ((N - 1) * (K - 1)) := by ring
      _ < N * ((N - 1) * (K - 1)) := Nat.mul_lt_mul_of_pos_right (by omega : 1 < N) hp
      _ = N * (N - 1) * (K - 1) := by ring
  omega

/-- Uniform reference option distribution on `Fin (N ^ K)` for the symmetric TSC scheme. -/
def tscUniformRef (N K : ℕ) (hN : 2 ≤ N) : PMF (Fin (N ^ K)) :=
  uniformFinPMF (N ^ K) (pow_pos (by omega) K)

/-- Definitional unfolding of `tscUniformRef`. -/
lemma tscUniformRef_def (N K : ℕ) (hN : 2 ≤ N) :
    tscUniformRef N K hN = uniformFinPMF (N ^ K) (pow_pos (by omega) K) := by rfl

/-- Optimal two-level option distribution on `Fin (N ^ K)` for the symmetric TSC scheme, assigning
probability $\frac{1 - (N - 1)(D - 1)}{N}$ to direct-download options (`m.1 < N`) and
$\frac{(N - 1)(D - 1)}{N^K - N}$ to higher-step options (`N ≤ m.1`). -/
def tscOptimalPMF (N K : ℕ) (hN : 2 ≤ N) (hK : 2 ≤ K) (D : ℝ) (hD₁ : 1 ≤ D)
    (hD₂ : D ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹) : PMF (Fin (N ^ K)) :=
  twoLevelPMF N (N ^ K) (N - 1) (by omega) (lt_pow_of_two_le hN hK) (by omega) D hD₁ hD₂

/-- Definitional unfolding of `tscOptimalPMF`. -/
lemma tscOptimalPMF_def (N K : ℕ) (hN : 2 ≤ N) (hK : 2 ≤ K) (D : ℝ) (hD₁ : 1 ≤ D)
    (hD₂ : D ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹) :
    tscOptimalPMF N K hN hK D hD₁ hD₂ =
      twoLevelPMF N (N ^ K) (N - 1) (by omega) (lt_pow_of_two_le hN hK) (by omega) D hD₁ hD₂ := by
  rfl

/-- Pointwise evaluation of `tscOptimalPMF` on the Step-1 direct-download block `m.1 < N`. -/
@[simp]
lemma tscOptimalPMF_apply_lt {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) {D : ℝ} (hD₁ : 1 ≤ D)
    (hD₂ : D ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹) {m : Fin (N ^ K)} (hm : m.1 < N) :
    (tscOptimalPMF N K hN hK D hD₁ hD₂ m).toReal =
      (1 - ((N - 1 : ℕ) : ℝ) * (D - 1)) / (N : ℝ) := by
  rw [tscOptimalPMF_def, toReal_twoLevelPMF_of_lt (by omega) (lt_pow_of_two_le hN hK) (by omega)
    hD₁ hD₂ hm, twoLevelLowProb_def]

/-- Pointwise evaluation of `tscOptimalPMF` on the higher-step block `N ≤ m.1`. -/
@[simp]
lemma tscOptimalPMF_apply_le {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) {D : ℝ} (hD₁ : 1 ≤ D)
    (hD₂ : D ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹) {m : Fin (N ^ K)} (hm : N ≤ m.1) :
    (tscOptimalPMF N K hN hK D hD₁ hD₂ m).toReal =
      ((N - 1 : ℕ) : ℝ) * (D - 1) / ((N ^ K - N : ℕ) : ℝ) := by
  rw [tscOptimalPMF_def, toReal_twoLevelPMF_of_le (by omega) (lt_pow_of_two_le hN hK) (by omega)
    hD₁ hD₂ hm, twoLevelHighProb_def]

/-- Uniform two-level normalized download cost on the symmetric TSC parameters equals the
reciprocal PIR capacity $1 / C$. -/
theorem twoLevelUnifCost_tsc {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) :
    twoLevelUnifCost N (N ^ K) (N - 1) = (pirCapacity N K)⁻¹ :=
  twoLevelUnifCost_pow_eq_inv_pirCapacity hN (by omega)

/-- Strict interval containment $1 < 1 / C < 1 + (N - 1)^{-1}$ for $N \ge 2$ and $K \ge 2$. -/
theorem one_lt_inv_pirCapacity_and_lt {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) :
    1 < (pirCapacity N K)⁻¹ ∧ (pirCapacity N K)⁻¹ < 1 + ((N - 1 : ℕ) : ℝ)⁻¹ := by
  rw [← twoLevelUnifCost_tsc hN hK]
  exact one_lt_twoLevelUnifCost_and_lt (by omega) (lt_pow_of_two_le hN hK) (by omega)

/-- Expected normalized download cost of `symmetricTSCProtocol` coincides with the two-level
normalized cost for $L = N - 1$ and $M = N^K$. -/
theorem symmetricTSCProtocol_expectedDownloadCost_eq_twoLevelNormalizedCost {K N : ℕ}
    (hN : 2 ≤ N) (hK : 1 ≤ K) (A : Type*) [AddCommGroup A] [Fintype A] [Nontrivial A]
    (θ : Fin K) (p : PMF (Fin (N ^ K))) :
    (symmetricTSCProtocol K N hN hK A).expectedDownloadCost θ p =
      twoLevelNormalizedCost N (N - 1) p := by
  refine ProbabilisticPIR.expectedDownloadCost_eq_twoLevelNormalizedCost _ θ (fun m ↦ ?_) p
  rw [symmetricTSCProtocol_optionDownloadCost hN hK A θ m, twoLevelCost_apply]
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [hcast]
  split_ifs <;> ring

/-- `tscOptimalPMF` achieves exact expected normalized download cost $D$ on
`symmetricTSCProtocol` for every desired message $\theta$ and nontrivial finite abelian group
alphabet $A$. -/
@[simp]
theorem tscOptimalPMF_expectedDownloadCost {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (A : Type*)
    [AddCommGroup A] [Fintype A] [Nontrivial A] (θ : Fin K) {D : ℝ} (hD₁ : 1 ≤ D)
    (hD₂ : D ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹) :
    (symmetricTSCProtocol K N hN (by omega) A).expectedDownloadCost θ
        (tscOptimalPMF N K hN hK D hD₁ hD₂) = D := by
  rw [symmetricTSCProtocol_expectedDownloadCost_eq_twoLevelNormalizedCost hN (by omega) A θ,
    tscOptimalPMF_def, twoLevelNormalizedCost_twoLevelPMF]

/-- Necessary feasibility interval $1 \le D \le 1 + (N - 1)^{-1}$ for any option distribution on
`symmetricTSCProtocol` achieving expected normalized download cost $D$. -/
theorem mem_Icc_of_tsc_expectedDownloadCost_eq {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) (A : Type*)
    [AddCommGroup A] [Fintype A] [Nontrivial A] {θ : Fin K} {p : PMF (Fin (N ^ K))} {D : ℝ}
    (hpD : (symmetricTSCProtocol K N hN hK A).expectedDownloadCost θ p = D) :
    1 ≤ D ∧ D ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹ := by
  rw [symmetricTSCProtocol_expectedDownloadCost_eq_twoLevelNormalizedCost hN hK A θ] at hpD
  exact mem_Icc_of_twoLevelNormalizedCost_eq (by omega : 1 ≤ N - 1) hpD

/-! ### Optimality, Rényi-entropy maximization, converse failure, and maximal leakage -/

/-- Global optimality of `tscOptimalPMF` for minimizing finite-order Rényi leakage
`renyiLeakage (ENNReal.ofReal α)` ($0 < \alpha < \infty$) among all option distributions
achieving expected download cost $D$ on `symmetricTSCProtocol`. -/
theorem tsc_renyiLeakage_min_ofReal {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (A : Type*)
    [AddCommGroup A] [Fintype A] [Nontrivial A] {θ : Fin K} {D : ℝ} (hD₁ : 1 ≤ D)
    (hD₂ : D ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹) {α : ℝ} (hα : 0 < α) {p : PMF (Fin (N ^ K))}
    (hpD : (symmetricTSCProtocol K N hN (by omega) A).expectedDownloadCost θ p = D) :
    renyiLeakage (ENNReal.ofReal α) (tscOptimalPMF N K hN hK D hD₁ hD₂)
        (tscUniformRef N K hN) ≤
      renyiLeakage (ENNReal.ofReal α) p (tscUniformRef N K hN) := by
  rw [symmetricTSCProtocol_expectedDownloadCost_eq_twoLevelNormalizedCost hN (by omega) A θ] at hpD
  exact renyiLeakage_twoLevelPMF_le_ofReal (by omega) (lt_pow_of_two_le hN hK) (by omega)
    hD₁ hD₂ hα hpD

/-- Strict uniqueness of `tscOptimalPMF` as the finite-order Rényi leakage minimizer ($0 < \alpha
< \infty$) on `symmetricTSCProtocol`. -/
theorem tsc_renyiLeakage_eq_min_ofReal_iff {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (A : Type*)
    [AddCommGroup A] [Fintype A] [Nontrivial A] {θ : Fin K} {D : ℝ} (hD₁ : 1 ≤ D)
    (hD₂ : D ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹) {α : ℝ} (hα : 0 < α) {p : PMF (Fin (N ^ K))}
    (hpD : (symmetricTSCProtocol K N hN (by omega) A).expectedDownloadCost θ p = D) :
    renyiLeakage (ENNReal.ofReal α) p (tscUniformRef N K hN) =
        renyiLeakage (ENNReal.ofReal α) (tscOptimalPMF N K hN hK D hD₁ hD₂)
          (tscUniformRef N K hN) ↔
      p = tscOptimalPMF N K hN hK D hD₁ hD₂ := by
  rw [symmetricTSCProtocol_expectedDownloadCost_eq_twoLevelNormalizedCost hN (by omega) A θ] at hpD
  exact renyiLeakage_eq_twoLevelPMF_ofReal_iff (by omega) (lt_pow_of_two_le hN hK) (by omega)
    hD₁ hD₂ hα hpD

/-- Global maximization of finite-order Rényi entropy `(pmfRenyiEntropy (ENNReal.ofReal α)
·).toReal` ($0 < \alpha < \infty$) by `tscOptimalPMF` among all option distributions achieving
expected download cost $D$ on `symmetricTSCProtocol`. -/
theorem tsc_pmfRenyiEntropy_max_ofReal {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (A : Type*)
    [AddCommGroup A] [Fintype A] [Nontrivial A] {θ : Fin K} {D : ℝ} (hD₁ : 1 ≤ D)
    (hD₂ : D ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹) {α : ℝ} (hα : 0 < α) {p : PMF (Fin (N ^ K))}
    (hpD : (symmetricTSCProtocol K N hN (by omega) A).expectedDownloadCost θ p = D) :
    (pmfRenyiEntropy (ENNReal.ofReal α) p).toReal ≤
      (pmfRenyiEntropy (ENNReal.ofReal α) (tscOptimalPMF N K hN hK D hD₁ hD₂)).toReal := by
  rw [symmetricTSCProtocol_expectedDownloadCost_eq_twoLevelNormalizedCost hN (by omega) A θ] at hpD
  exact pmfRenyiEntropy_le_twoLevelPMF_ofReal (by omega) (lt_pow_of_two_le hN hK) (by omega)
    hD₁ hD₂ hα hpD

/-- Strict uniqueness of `tscOptimalPMF` as the finite-order Rényi entropy maximizer ($0 < \alpha
< \infty$) on `symmetricTSCProtocol`. -/
theorem tsc_pmfRenyiEntropy_eq_max_ofReal_iff {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (A : Type*)
    [AddCommGroup A] [Fintype A] [Nontrivial A] {θ : Fin K} {D : ℝ} (hD₁ : 1 ≤ D)
    (hD₂ : D ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹) {α : ℝ} (hα : 0 < α) {p : PMF (Fin (N ^ K))}
    (hpD : (symmetricTSCProtocol K N hN (by omega) A).expectedDownloadCost θ p = D) :
    (pmfRenyiEntropy (ENNReal.ofReal α) p).toReal =
        (pmfRenyiEntropy (ENNReal.ofReal α) (tscOptimalPMF N K hN hK D hD₁ hD₂)).toReal ↔
      p = tscOptimalPMF N K hN hK D hD₁ hD₂ := by
  rw [symmetricTSCProtocol_expectedDownloadCost_eq_twoLevelNormalizedCost hN (by omega) A θ] at hpD
  exact pmfRenyiEntropy_eq_twoLevelPMF_ofReal_iff (by omega) (lt_pow_of_two_le hN hK) (by omega)
    hD₁ hD₂ hα hpD

/-- Global optimality of `tscOptimalPMF` for minimizing max-divergence leakage `renyiLeakage ∞`
across $1 \le D \le 1 / C$ on `symmetricTSCProtocol`. -/
theorem tsc_renyiLeakage_min_top {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (A : Type*)
    [AddCommGroup A] [Fintype A] [Nontrivial A] {θ : Fin K} {D : ℝ} (hD₁ : 1 ≤ D)
    (hDu : D ≤ (pirCapacity N K)⁻¹) {p : PMF (Fin (N ^ K))}
    (hpD : (symmetricTSCProtocol K N hN (by omega) A).expectedDownloadCost θ p = D) :
    renyiLeakage ∞
        (tscOptimalPMF N K hN hK D hD₁ (hDu.trans (one_lt_inv_pirCapacity_and_lt hN hK).2.le))
        (tscUniformRef N K hN) ≤
      renyiLeakage ∞ p (tscUniformRef N K hN) := by
  rw [symmetricTSCProtocol_expectedDownloadCost_eq_twoLevelNormalizedCost hN (by omega) A θ] at hpD
  rw [← twoLevelUnifCost_tsc hN hK] at hDu
  exact renyiLeakage_twoLevelPMF_le_top (by omega) (lt_pow_of_two_le hN hK) (by omega)
    hD₁ hDu hpD

/-- Complete iff characterization of all max-divergence (`α = ∞`) global minimizers across
$1 \le D \le 1 / C$ on `symmetricTSCProtocol`. -/
theorem tsc_renyiLeakage_eq_min_top_iff {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (A : Type*)
    [AddCommGroup A] [Fintype A] [Nontrivial A] {θ : Fin K} {D : ℝ} (hD₁ : 1 ≤ D)
    (hDu : D ≤ (pirCapacity N K)⁻¹) {p : PMF (Fin (N ^ K))}
    (hpD : (symmetricTSCProtocol K N hN (by omega) A).expectedDownloadCost θ p = D) :
    renyiLeakage ∞ p (tscUniformRef N K hN) =
        renyiLeakage ∞
          (tscOptimalPMF N K hN hK D hD₁ (hDu.trans (one_lt_inv_pirCapacity_and_lt hN hK).2.le))
          (tscUniformRef N K hN) ↔
      (∀ m : Fin (N ^ K), m.1 < N →
          (p m).toReal = (1 - ((N - 1 : ℕ) : ℝ) * (D - 1)) / (N : ℝ)) ∧
        (∀ m : Fin (N ^ K), N ≤ m.1 →
          (p m).toReal ≤ (1 - ((N - 1 : ℕ) : ℝ) * (D - 1)) / (N : ℝ)) := by
  rw [symmetricTSCProtocol_expectedDownloadCost_eq_twoLevelNormalizedCost hN (by omega) A θ] at hpD
  rw [← twoLevelUnifCost_tsc hN hK] at hDu
  rw [tscOptimalPMF_def, tscUniformRef_def]
  simpa [twoLevelLowProb_def] using renyiLeakage_eq_twoLevelPMF_top_iff (by omega)
    (lt_pow_of_two_le hN hK) (by omega) hD₁ hDu hpD

/-- Global maximization of min-entropy `(pmfRenyiEntropy ∞ ·).toReal` by `tscOptimalPMF` across
$1 \le D \le 1 / C$ on `symmetricTSCProtocol`. -/
theorem tsc_pmfRenyiEntropy_max_top {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (A : Type*)
    [AddCommGroup A] [Fintype A] [Nontrivial A] {θ : Fin K} {D : ℝ} (hD₁ : 1 ≤ D)
    (hDu : D ≤ (pirCapacity N K)⁻¹) {p : PMF (Fin (N ^ K))}
    (hpD : (symmetricTSCProtocol K N hN (by omega) A).expectedDownloadCost θ p = D) :
    (pmfRenyiEntropy ∞ p).toReal ≤
      (pmfRenyiEntropy ∞
        (tscOptimalPMF N K hN hK D hD₁
          (hDu.trans (one_lt_inv_pirCapacity_and_lt hN hK).2.le))).toReal := by
  rw [symmetricTSCProtocol_expectedDownloadCost_eq_twoLevelNormalizedCost hN (by omega) A θ] at hpD
  rw [← twoLevelUnifCost_tsc hN hK] at hDu
  exact pmfRenyiEntropy_le_twoLevelPMF_top (by omega) (lt_pow_of_two_le hN hK) (by omega)
    hD₁ hDu hpD

/-- Complete iff characterization of all min-entropy (`pmfRenyiEntropy ∞`) global maximizers across
$1 \le D \le 1 / C$ on `symmetricTSCProtocol`. -/
theorem tsc_pmfRenyiEntropy_eq_max_top_iff {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (A : Type*)
    [AddCommGroup A] [Fintype A] [Nontrivial A] {θ : Fin K} {D : ℝ} (hD₁ : 1 ≤ D)
    (hDu : D ≤ (pirCapacity N K)⁻¹) {p : PMF (Fin (N ^ K))}
    (hpD : (symmetricTSCProtocol K N hN (by omega) A).expectedDownloadCost θ p = D) :
    (pmfRenyiEntropy ∞ p).toReal =
        (pmfRenyiEntropy ∞
          (tscOptimalPMF N K hN hK D hD₁
            (hDu.trans (one_lt_inv_pirCapacity_and_lt hN hK).2.le))).toReal ↔
      (∀ m : Fin (N ^ K), m.1 < N →
          (p m).toReal = (1 - ((N - 1 : ℕ) : ℝ) * (D - 1)) / (N : ℝ)) ∧
        (∀ m : Fin (N ^ K), N ≤ m.1 →
          (p m).toReal ≤ (1 - ((N - 1 : ℕ) : ℝ) * (D - 1)) / (N : ℝ)) := by
  rw [symmetricTSCProtocol_expectedDownloadCost_eq_twoLevelNormalizedCost hN (by omega) A θ] at hpD
  rw [← twoLevelUnifCost_tsc hN hK] at hDu
  rw [tscOptimalPMF_def]
  simpa [twoLevelLowProb_def] using pmfRenyiEntropy_eq_twoLevelPMF_top_iff (by omega)
    (lt_pow_of_two_le hN hK) (by omega) hD₁ hDu hpD

/-- Strict converse failure between finite-order and infinite-order optimality on
`symmetricTSCProtocol`: for every $N \ge 2$, $K \ge 2$, and $1 < D < 1 / C$, there exists an
option distribution `pAlt` achieving download cost $D$ and optimal max-divergence leakage
`renyiLeakage ∞`, yet distinct from `tscOptimalPMF` and strictly suboptimal at every finite order
$0 < \alpha < \infty$. -/
theorem tsc_exists_maxDiv_minimizer_ne {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (A : Type*)
    [AddCommGroup A] [Fintype A] [Nontrivial A] (θ : Fin K) {D : ℝ} (hD₁ : 1 < D)
    (hDu : D < (pirCapacity N K)⁻¹) :
    let hD₂ : D ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹ :=
      hDu.le.trans (one_lt_inv_pirCapacity_and_lt hN hK).2.le
    let pStar := tscOptimalPMF N K hN hK D hD₁.le hD₂
    let U := tscUniformRef N K hN
    ∃ pAlt : PMF (Fin (N ^ K)),
      (symmetricTSCProtocol K N hN (by omega) A).expectedDownloadCost θ pAlt = D ∧
      renyiLeakage ∞ pAlt U = renyiLeakage ∞ pStar U ∧
      pAlt ≠ pStar ∧
      ∀ α : ℝ, 0 < α →
        renyiLeakage (ENNReal.ofReal α) pStar U < renyiLeakage (ENNReal.ofReal α) pAlt U := by
  intro hD₂ pStar U
  have hDu' : D < twoLevelUnifCost N (N ^ K) (N - 1) := by rwa [twoLevelUnifCost_tsc hN hK]
  obtain ⟨pAlt, hpCost, hpTop, hpNe, hpLt⟩ := exists_maxDiv_minimizer_ne_twoLevelPMF (by omega)
    (add_two_le_pow_of_two_le hN hK) (by omega : 1 ≤ N - 1) hD₁ hDu'
  refine ⟨pAlt, ?_, hpTop, hpNe, hpLt⟩
  rw [symmetricTSCProtocol_expectedDownloadCost_eq_twoLevelNormalizedCost hN (by omega) A θ]
  exact hpCost

/-- Exact constant maximal leakage achieved by `tscOptimalPMF` at every database `n : Fin N` across
$1 \le D \le 1 / C$. -/
theorem tscOptimalPMF_maximalLeakage {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (A : Type*)
    [AddCommGroup A] {D : ℝ} (hD₁ : 1 ≤ D) (hDu : D ≤ (pirCapacity N K)⁻¹) (n : Fin N) :
    (symmetricTSCProtocol K N hN (by omega) A).maximalLeakage
        (tscOptimalPMF N K hN hK D hD₁ (hDu.trans (one_lt_inv_pirCapacity_and_lt hN hK).2.le))
        n =
      Real.log (((N + (K - 1) * (N - 1) : ℕ) : ℝ) *
          ((1 - ((N - 1 : ℕ) : ℝ) * (D - 1)) / (N : ℝ)) +
        ((N ^ K - (N + (K - 1) * (N - 1)) : ℕ) : ℝ) *
          (((N - 1 : ℕ) : ℝ) * (D - 1) / ((N ^ K - N : ℕ) : ℝ))) := by
  have hD₂ : D ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹ := hDu.trans (one_lt_inv_pirCapacity_and_lt hN hK).2.le
  have hle : (((N - 1 : ℕ) : ℝ) * (D - 1) / ((N ^ K - N : ℕ) : ℝ)) ≤
      (1 - ((N - 1 : ℕ) : ℝ) * (D - 1)) / (N : ℝ) := by
    rw [← twoLevelHighProb_def, ← twoLevelLowProb_def,
      twoLevelHighProb_le_twoLevelLowProb_iff (by omega) (lt_pow_of_two_le hN hK) (by omega) D,
      twoLevelUnifCost_tsc hN hK]
    exact hDu
  exact symmetricTSCProtocol_maximalLeakage_twoLevel hN hK A
    (fun m hm ↦ tscOptimalPMF_apply_lt hN hK hD₁ hD₂ hm)
    (fun m hm ↦ tscOptimalPMF_apply_le hN hK hD₁ hD₂ hm) hle n

/-- Alignment with maximal leakage optimality across $1 \le D \le 1 / C$: `tscOptimalPMF` induces
identical maximal leakage across all databases and minimizes both worst-case and database-averaged
exponentiated maximal leakage among all option distributions achieving expected download cost
$D$. -/
theorem tsc_maximalLeakage_optimal {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (A : Type*)
    [AddCommGroup A] [Fintype A] [Nontrivial A] (θ : Fin K) {D : ℝ} (hD₁ : 1 ≤ D)
    (hDu : D ≤ (pirCapacity N K)⁻¹) :
    let hD₂ : D ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹ := hDu.trans (one_lt_inv_pirCapacity_and_lt hN hK).2.le
    let S := symmetricTSCProtocol K N hN (by omega) A
    let pStar := tscOptimalPMF N K hN hK D hD₁ hD₂
    (∀ n₁ n₂ : Fin N, S.maximalLeakage pStar n₁ = S.maximalLeakage pStar n₂) ∧
      ∀ {p : PMF (Fin (N ^ K))}, S.expectedDownloadCost θ p = D →
        (∃ n : Fin N, S.maximalLeakage pStar n ≤ S.maximalLeakage p n) ∧
          (⨆ n : Fin N, S.maximalLeakage pStar n) ≤ (⨆ n : Fin N, S.maximalLeakage p n) ∧
          (N : ℝ)⁻¹ * ∑ n : Fin N, Real.exp (S.maximalLeakage pStar n) ≤
            (N : ℝ)⁻¹ * ∑ n : Fin N, Real.exp (S.maximalLeakage p n) := by
  intro hD₂ S pStar
  have hconst : ∀ n : Fin N, S.maximalLeakage pStar n =
      Real.log (((N + (K - 1) * (N - 1) : ℕ) : ℝ) *
          ((1 - ((N - 1 : ℕ) : ℝ) * (D - 1)) / (N : ℝ)) +
        ((N ^ K - (N + (K - 1) * (N - 1)) : ℕ) : ℝ) *
          (((N - 1 : ℕ) : ℝ) * (D - 1) / ((N ^ K - N : ℕ) : ℝ))) :=
    fun n ↦ tscOptimalPMF_maximalLeakage hN hK A hD₁ hDu n
  refine ⟨fun n₁ n₂ ↦ (hconst n₁).trans (hconst n₂).symm, fun {p} hpD ↦ ?_⟩
  obtain ⟨⟨n₀, hn₀⟩, hsup_le⟩ := symmetricTSCProtocol_maximalLeakage_lower_bound hN hK A hpD
  have havg := symmetricTSCProtocol_avg_exp_maximalLeakage_ge hN hK A hpD
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have hX_pos : 0 < ((N + (K - 1) * (N - 1) : ℕ) : ℝ) *
        ((1 - ((N - 1 : ℕ) : ℝ) * (D - 1)) / (N : ℝ)) +
      ((N ^ K - (N + (K - 1) * (N - 1)) : ℕ) : ℝ) *
        (((N - 1 : ℕ) : ℝ) * (D - 1) / ((N ^ K - N : ℕ) : ℝ)) := by
    have hlow_nn : 0 ≤ (1 - ((N - 1 : ℕ) : ℝ) * (D - 1)) / (N : ℝ) := by
      rw [← twoLevelLowProb_def]
      exact twoLevelLowProb_nonneg (by omega) hD₂
    have hhigh_nn : 0 ≤ ((N - 1 : ℕ) : ℝ) * (D - 1) / ((N ^ K - N : ℕ) : ℝ) := by
      rw [← twoLevelHighProb_def]
      exact twoLevelHighProb_nonneg N (N ^ K) (N - 1) hD₁
    have hlt_M : N + (K - 1) * (N - 1) < N ^ K := add_mul_pred_lt_pow hN hK
    have hc1 : (0 : ℝ) < ((N + (K - 1) * (N - 1) : ℕ) : ℝ) := by positivity
    have hc2 : (0 : ℝ) < ((N ^ K - (N + (K - 1) * (N - 1)) : ℕ) : ℝ) :=
      Nat.cast_pos.2 (by omega)
    by_cases hhalf : ((N - 1 : ℕ) : ℝ) * (D - 1) ≤ 1 / 2
    · have ht1 : 0 < (1 - ((N - 1 : ℕ) : ℝ) * (D - 1)) / (N : ℝ) :=
        div_pos (by linarith) (by positivity)
      nlinarith
    · have hMN : (0 : ℝ) < ((N ^ K - N : ℕ) : ℝ) := by
        have := lt_pow_of_two_le hN hK
        exact Nat.cast_pos.2 (by omega)
      have ht2 : 0 < ((N - 1 : ℕ) : ℝ) * (D - 1) / ((N ^ K - N : ℕ) : ℝ) :=
        div_pos (by linarith) hMN
      nlinarith
  have hsup_eq : (⨆ n : Fin N, S.maximalLeakage pStar n) =
      Real.log (((N + (K - 1) * (N - 1) : ℕ) : ℝ) *
          ((1 - ((N - 1 : ℕ) : ℝ) * (D - 1)) / (N : ℝ)) +
        ((N ^ K - (N + (K - 1) * (N - 1)) : ℕ) : ℝ) *
          (((N - 1 : ℕ) : ℝ) * (D - 1) / ((N ^ K - N : ℕ) : ℝ))) := by
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    simp_rw [hconst]
    exact ciSup_const
  have hexp_eq : (N : ℝ)⁻¹ * ∑ n : Fin N, Real.exp (S.maximalLeakage pStar n) =
      ((N + (K - 1) * (N - 1) : ℕ) : ℝ) * ((1 - ((N - 1 : ℕ) : ℝ) * (D - 1)) / (N : ℝ)) +
        ((N ^ K - (N + (K - 1) * (N - 1)) : ℕ) : ℝ) *
          (((N - 1 : ℕ) : ℝ) * (D - 1) / ((N ^ K - N : ℕ) : ℝ)) := by
    simp_rw [hconst, Real.exp_log hX_pos, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, inv_mul_cancel_left₀ hNne]
  refine ⟨⟨n₀, by rw [hconst n₀]; exact hn₀⟩, ?_, ?_⟩
  · rw [hsup_eq]; exact hsup_le
  · rw [hexp_eq]; exact havg

/-! ### Optimal tradeoff curves across finite and infinite Rényi orders -/

/-- Closed-form optimal Rényi leakage vs. download-cost tradeoff for $0 < \alpha < \infty$,
$\alpha \ne 1$, across $1 \le D \le 1 / C$ on the symmetric TSC scheme. -/
theorem tsc_tradeoff_ofReal {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) {D : ℝ} (hD₁ : 1 ≤ D)
    (hDu : D ≤ (pirCapacity N K)⁻¹) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    renyiLeakage (ENNReal.ofReal α)
        (tscOptimalPMF N K hN hK D hD₁ (hDu.trans (one_lt_inv_pirCapacity_and_lt hN hK).2.le))
        (tscUniformRef N K hN) =
      (α - 1)⁻¹ * Real.log
          ((N : ℝ) * ((1 - ((N - 1 : ℕ) : ℝ) * (D - 1)) / (N : ℝ)) ^ α +
            ((N ^ K - N : ℕ) : ℝ) *
              (((N - 1 : ℕ) : ℝ) * (D - 1) / ((N ^ K - N : ℕ) : ℝ)) ^ α) +
        Real.log ((N ^ K : ℕ) : ℝ) := by
  rw [tscOptimalPMF_def, tscUniformRef_def, twoLevelOptimalLeakage_ofReal (by omega)
    (lt_pow_of_two_le hN hK) (by omega) hD₁ (hDu.trans (one_lt_inv_pirCapacity_and_lt hN hK).2.le)
    hα₀ hα₁, twoLevelLowProb_def, twoLevelHighProb_def]

/-- Closed-form optimal Kullback–Leibler leakage vs. download-cost tradeoff at $\alpha = 1$ across
$1 \le D \le 1 / C$ on the symmetric TSC scheme. -/
theorem tsc_tradeoff_one {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) {D : ℝ} (hD₁ : 1 ≤ D)
    (hDu : D ≤ (pirCapacity N K)⁻¹) :
    renyiLeakage 1
        (tscOptimalPMF N K hN hK D hD₁ (hDu.trans (one_lt_inv_pirCapacity_and_lt hN hK).2.le))
        (tscUniformRef N K hN) =
      (1 - ((N - 1 : ℕ) : ℝ) * (D - 1)) *
          Real.log ((1 - ((N - 1 : ℕ) : ℝ) * (D - 1)) / (N : ℝ)) +
        ((N - 1 : ℕ) : ℝ) * (D - 1) *
          Real.log (((N - 1 : ℕ) : ℝ) * (D - 1) / ((N ^ K - N : ℕ) : ℝ)) +
        Real.log ((N ^ K : ℕ) : ℝ) := by
  rw [tscOptimalPMF_def, tscUniformRef_def, twoLevelOptimalLeakage_one (by omega)
    (lt_pow_of_two_le hN hK) (by omega) hD₁ (hDu.trans (one_lt_inv_pirCapacity_and_lt hN hK).2.le),
    twoLevelLowProb_def, twoLevelHighProb_def]

/-- Closed-form optimal max-divergence leakage vs. download-cost tradeoff at $\alpha = \infty$
across $1 \le D \le 1 / C$ on the symmetric TSC scheme. -/
theorem tsc_tradeoff_top {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) {D : ℝ} (hD₁ : 1 ≤ D)
    (hDu : D ≤ (pirCapacity N K)⁻¹) :
    renyiLeakage ∞
        (tscOptimalPMF N K hN hK D hD₁ (hDu.trans (one_lt_inv_pirCapacity_and_lt hN hK).2.le))
        (tscUniformRef N K hN) =
      Real.log ((1 - ((N - 1 : ℕ) : ℝ) * (D - 1)) / (N : ℝ)) + Real.log ((N ^ K : ℕ) : ℝ) := by
  have hDu' : D ≤ twoLevelUnifCost N (N ^ K) (N - 1) := by rwa [twoLevelUnifCost_tsc hN hK]
  rw [tscOptimalPMF_def, tscUniformRef_def, twoLevelOptimalLeakage_top (by omega)
    (lt_pow_of_two_le hN hK) (by omega) hD₁ hDu', twoLevelLowProb_def]

/-- Unified extended-order optimality of `tscOptimalPMF` for minimizing `renyiLeakage α` across
every positive extended order $0 < \alpha \le \infty$ and every $1 \le D \le 1 / C$. -/
theorem tsc_renyiLeakage_min {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (A : Type*)
    [AddCommGroup A] [Fintype A] [Nontrivial A] {θ : Fin K} {D : ℝ} (hD₁ : 1 ≤ D)
    (hDu : D ≤ (pirCapacity N K)⁻¹) {α : ℝ≥0∞} (hα : 0 < α) {p : PMF (Fin (N ^ K))}
    (hpD : (symmetricTSCProtocol K N hN (by omega) A).expectedDownloadCost θ p = D) :
    renyiLeakage α
        (tscOptimalPMF N K hN hK D hD₁ (hDu.trans (one_lt_inv_pirCapacity_and_lt hN hK).2.le))
        (tscUniformRef N K hN) ≤
      renyiLeakage α p (tscUniformRef N K hN) := by
  by_cases htop : α = ∞
  · subst htop
    exact tsc_renyiLeakage_min_top hN hK A hD₁ hDu hpD
  · have hα_pos : 0 < α.toReal := ENNReal.toReal_pos hα.ne' htop
    simpa [ENNReal.ofReal_toReal htop] using tsc_renyiLeakage_min_ofReal hN hK A hD₁
      (hDu.trans (one_lt_inv_pirCapacity_and_lt hN hK).2.le) hα_pos hpD

/-- Complete achievability and optimality theorem on the symmetric TSC scheme across $1 \le D \le
1 / C$: `symmetricTSCProtocol` is decodable and conditional-entropy correct, `tscOptimalPMF`
achieves expected normalized download cost $D$, realizes the closed-form Rényi tradeoff curves for
all orders ($0 < \alpha \ne 1$, $\alpha = 1$, $\alpha = \infty$), and minimizes both Rényi leakage
(for every $0 < \alpha \le \infty$) and worst-case maximal leakage over all cost-$D$ option
distributions. -/
theorem tsc_optimal_tradeoff {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (A : Type*)
    [AddCommGroup A] [Fintype A] [Nontrivial A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace (SubsetSumQuery K (N - 1))]
    [MeasurableSingletonClass (SubsetSumQuery K (N - 1))] {D : ℝ} (hD₁ : 1 ≤ D)
    (hDu : D ≤ (pirCapacity N K)⁻¹) :
    let hD₂ : D ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹ := hDu.trans (one_lt_inv_pirCapacity_and_lt hN hK).2.le
    let S := symmetricTSCProtocol K N hN (by omega) A
    let pStar := tscOptimalPMF N K hN hK D hD₁ hD₂
    let U := tscUniformRef N K hN
    S.IsDecodable ∧
      S.IsEntropyCorrect ∧
      (∀ θ : Fin K, S.expectedDownloadCost θ pStar = D) ∧
      (∀ α : ℝ, 0 < α → α ≠ 1 →
        renyiLeakage (ENNReal.ofReal α) pStar U =
          (α - 1)⁻¹ * Real.log
              ((N : ℝ) * ((1 - ((N - 1 : ℕ) : ℝ) * (D - 1)) / (N : ℝ)) ^ α +
                ((N ^ K - N : ℕ) : ℝ) *
                  (((N - 1 : ℕ) : ℝ) * (D - 1) / ((N ^ K - N : ℕ) : ℝ)) ^ α) +
            Real.log ((N ^ K : ℕ) : ℝ)) ∧
      (renyiLeakage 1 pStar U =
        (1 - ((N - 1 : ℕ) : ℝ) * (D - 1)) *
            Real.log ((1 - ((N - 1 : ℕ) : ℝ) * (D - 1)) / (N : ℝ)) +
          ((N - 1 : ℕ) : ℝ) * (D - 1) *
            Real.log (((N - 1 : ℕ) : ℝ) * (D - 1) / ((N ^ K - N : ℕ) : ℝ)) +
          Real.log ((N ^ K : ℕ) : ℝ)) ∧
      (renyiLeakage ∞ pStar U =
        Real.log ((1 - ((N - 1 : ℕ) : ℝ) * (D - 1)) / (N : ℝ)) + Real.log ((N ^ K : ℕ) : ℝ)) ∧
      (∀ (α : ℝ≥0∞), 0 < α → ∀ (θ : Fin K) (p : PMF (Fin (N ^ K))),
        S.expectedDownloadCost θ p = D → renyiLeakage α pStar U ≤ renyiLeakage α p U) ∧
      (∀ (θ : Fin K) (p : PMF (Fin (N ^ K))), S.expectedDownloadCost θ p = D →
        (⨆ n : Fin N, S.maximalLeakage pStar n) ≤ ⨆ n : Fin N, S.maximalLeakage p n) := by
  intro hD₂ S pStar U
  refine ⟨symmetricTSCProtocol_isDecodable hN (by omega) A,
    symmetricTSCProtocol_isEntropyCorrect hN (by omega) A,
    fun θ ↦ tscOptimalPMF_expectedDownloadCost hN hK A θ hD₁ hD₂,
    fun α hα₀ hα₁ ↦ tsc_tradeoff_ofReal hN hK hD₁ hDu hα₀ hα₁,
    tsc_tradeoff_one hN hK hD₁ hDu,
    tsc_tradeoff_top hN hK hD₁ hDu,
    fun α hα θ p hpD ↦ tsc_renyiLeakage_min hN hK A hD₁ hDu hα hpD,
    fun θ p hpD ↦ (tsc_maximalLeakage_optimal hN hK A θ hD₁ hDu).2 hpD |>.2.1⟩

/-! ### Extreme points: perfect privacy and minimum download cost -/

/-- At the capacity-achieving endpoint $D = 1 / C$, `tscOptimalPMF` coincides with the uniform
reference distribution `tscUniformRef`. -/
theorem tscOptimalPMF_inv_pirCapacity {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (hD₁ : 1 ≤ (pirCapacity N K)⁻¹ := one_le_inv_pirCapacity (by omega))
    (hD₂ : (pirCapacity N K)⁻¹ ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹ :=
      (one_lt_inv_pirCapacity_and_lt hN hK).2.le) :
    tscOptimalPMF N K hN hK (pirCapacity N K)⁻¹ hD₁ hD₂ = tscUniformRef N K hN := by
  have h1 : 1 ≤ twoLevelUnifCost N (N ^ K) (N - 1) := by
    rw [twoLevelUnifCost_tsc hN hK]; exact hD₁
  have h2 : twoLevelUnifCost N (N ^ K) (N - 1) ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹ := by
    rw [twoLevelUnifCost_tsc hN hK]; exact hD₂
  have heq := twoLevelPMF_twoLevelUnifCost (by omega : 0 < N) (lt_pow_of_two_le hN hK)
    (by omega : 1 ≤ N - 1) h1 h2
  rw [tscOptimalPMF_def, tscUniformRef_def]
  convert heq using 1
  simp [twoLevelUnifCost_tsc hN hK]

/-- Perfect-privacy extreme point at $D = 1 / C$: `symmetricTSCProtocol` has perfect query privacy,
expected download cost $1 / C$, achievable rate $C$, zero Rényi leakage for all $\alpha \in
[0, \infty]$, and zero maximal leakage at every database. -/
theorem tsc_perfect_privacy_endpoint {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (A : Type*)
    [AddCommGroup A] [Fintype A] [Nontrivial A] :
    let hD₁ : 1 ≤ (pirCapacity N K)⁻¹ := one_le_inv_pirCapacity (by omega)
    let hD₂ : (pirCapacity N K)⁻¹ ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹ :=
      (one_lt_inv_pirCapacity_and_lt hN hK).2.le
    let S := symmetricTSCProtocol K N hN (by omega) A
    let pUnif := tscOptimalPMF N K hN hK (pirCapacity N K)⁻¹ hD₁ hD₂
    let U := tscUniformRef N K hN
    S.HasQueryPrivacy pUnif ∧
      (∀ θ : Fin K, S.expectedDownloadCost θ pUnif = (pirCapacity N K)⁻¹) ∧
      (∀ θ : Fin K, S.achievableRate θ pUnif = pirCapacity N K) ∧
      (∀ α : ℝ≥0∞, renyiLeakage α pUnif U = 0) ∧
      (∀ n : Fin N, S.maximalLeakage pUnif n = 0) := by
  intro hD₁ hD₂ S pUnif U
  have hpU : pUnif = U := tscOptimalPMF_inv_pirCapacity hN hK hD₁ hD₂
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hpU]; dsimp only [U]; rw [tscUniformRef_def]
    exact symmetricTSCProtocol_hasQueryPrivacy_uniform hN (by omega) A
  · intro θ
    rw [hpU]; dsimp only [U]; rw [tscUniformRef_def]
    exact symmetricTSCProtocol_expectedDownloadCost_uniform hN (by omega) A θ
  · intro θ
    rw [hpU]; dsimp only [U]; rw [tscUniformRef_def]
    exact symmetricTSCProtocol_achievableRate_uniform hN (by omega) A θ
  · intro α
    rw [hpU]
    rcases eq_or_ne α 0 with rfl | hα₀
    · rw [renyiLeakage_def, renyiDiv_zero_eq_zero_iff.2 Measure.AbsolutelyContinuous.rfl,
        ENNReal.toReal_zero]
    · exact (renyiLeakage_eq_zero_iff hα₀ U (fun m ↦ by
        simp [U, tscUniformRef_def, uniformFinPMF_apply])).2 rfl
  · intro n
    rw [hpU]; dsimp only [U]; rw [tscUniformRef_def]
    exact symmetricTSCProtocol_maximalLeakage_eq_zero_uniform hN (by omega) A n

/-- At the minimum download-cost endpoint $D = 1$, `tscOptimalPMF` assigns mass $N^{-1}$ to each
direct-download option `m.1 < N`. -/
theorem tscOptimalPMF_one_apply_lt {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (hD₂ : (1 : ℝ) ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity))
    {m : Fin (N ^ K)} (hm : m.1 < N) :
    (tscOptimalPMF N K hN hK 1 le_rfl hD₂ m).toReal = (N : ℝ)⁻¹ := by
  rw [tscOptimalPMF_apply_lt hN hK le_rfl hD₂ hm]
  simp

/-- At the minimum download-cost endpoint $D = 1$, `tscOptimalPMF` assigns zero mass to all
higher-step options `N ≤ m.1`. -/
theorem tscOptimalPMF_one_apply_le {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (hD₂ : (1 : ℝ) ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity))
    {m : Fin (N ^ K)} (hm : N ≤ m.1) :
    (tscOptimalPMF N K hN hK 1 le_rfl hD₂ m).toReal = 0 := by
  rw [tscOptimalPMF_apply_le hN hK le_rfl hD₂ hm]
  simp

private lemma neg_log_nat_add_log_pow_eq {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) :
    -Real.log (N : ℝ) + Real.log ((N ^ K : ℕ) : ℝ) = Real.log ((N ^ (K - 1) : ℕ) : ℝ) := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hNK : ((N ^ K : ℕ) : ℝ) = (N : ℝ) ^ K := by push_cast; rfl
  have hNK1 : ((N ^ (K - 1) : ℕ) : ℝ) = (N : ℝ) ^ (K - 1) := by push_cast; rfl
  rw [hNK, hNK1, Real.log_pow, Real.log_pow, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
  ring

/-- Minimum download-cost extreme point at $D = 1$: `tscOptimalPMF` achieves expected download cost
$1$ and incurs exact Rényi leakage $\log N^{K - 1}$ across all finite orders $0 < \alpha < \infty$
(including $\alpha = 1$) and at $\alpha = \infty$. -/
theorem tsc_minimum_download_endpoint {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) (A : Type*)
    [AddCommGroup A] [Fintype A] [Nontrivial A] :
    let hD₂ : (1 : ℝ) ≤ 1 + ((N - 1 : ℕ) : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
    let S := symmetricTSCProtocol K N hN (by omega) A
    let pMin := tscOptimalPMF N K hN hK 1 le_rfl hD₂
    let U := tscUniformRef N K hN
    (∀ θ : Fin K, S.expectedDownloadCost θ pMin = 1) ∧
      (∀ α : ℝ, 0 < α → renyiLeakage (ENNReal.ofReal α) pMin U =
        Real.log ((N ^ (K - 1) : ℕ) : ℝ)) ∧
      renyiLeakage 1 pMin U = Real.log ((N ^ (K - 1) : ℕ) : ℝ) ∧
      renyiLeakage ∞ pMin U = Real.log ((N ^ (K - 1) : ℕ) : ℝ) ∧
      (∀ α : ℝ≥0∞, 0 < α → renyiLeakage α pMin U = Real.log ((N ^ (K - 1) : ℕ) : ℝ)) := by
  intro hD₂ S pMin U
  have hNpos : (0 : ℝ) < N := by positivity
  have h1u : (1 : ℝ) ≤ (pirCapacity N K)⁻¹ := one_le_inv_pirCapacity (by omega)
  have htop_eq : renyiLeakage ∞ pMin U = Real.log ((N ^ (K - 1) : ℕ) : ℝ) := by
    rw [tsc_tradeoff_top hN hK le_rfl h1u]
    simp only [sub_self, mul_zero, sub_zero, one_div, Real.log_inv]
    exact neg_log_nat_add_log_pow_eq hN hK
  have hone_eq : renyiLeakage 1 pMin U = Real.log ((N ^ (K - 1) : ℕ) : ℝ) := by
    rw [tsc_tradeoff_one hN hK le_rfl h1u]
    simp only [sub_self, mul_zero, sub_zero, one_mul, one_div, zero_mul, add_zero, Real.log_inv]
    exact neg_log_nat_add_log_pow_eq hN hK
  have hofReal_eq : ∀ α : ℝ, 0 < α →
      renyiLeakage (ENNReal.ofReal α) pMin U = Real.log ((N ^ (K - 1) : ℕ) : ℝ) := by
    intro α hα₀
    rcases eq_or_ne α 1 with rfl | hα₁
    · simpa using hone_eq
    · rw [tsc_tradeoff_ofReal hN hK le_rfl h1u hα₀ hα₁]
      simp only [sub_self, mul_zero, sub_zero, zero_div, Real.zero_rpow hα₀.ne', mul_zero,
        add_zero, one_div]
      have harg : (N : ℝ) * ((N : ℝ)⁻¹) ^ α = ((N : ℝ)⁻¹) ^ (α - 1) := by
        rw [Real.rpow_sub (inv_pos.2 hNpos), Real.rpow_one, div_inv_eq_mul, mul_comm]
      rw [harg, Real.log_rpow (inv_pos.2 hNpos), ← mul_assoc,
        inv_mul_cancel₀ (sub_ne_zero.2 hα₁), one_mul, Real.log_inv]
      exact neg_log_nat_add_log_pow_eq hN hK
  refine ⟨fun θ ↦ tscOptimalPMF_expectedDownloadCost hN hK A θ le_rfl hD₂, hofReal_eq, hone_eq,
    htop_eq, fun α hα ↦ ?_⟩
  by_cases htop : α = ∞
  · subst htop; exact htop_eq
  · have hα_pos : 0 < α.toReal := ENNReal.toReal_pos hα.ne' htop
    simpa [ENNReal.ofReal_toReal htop] using hofReal_eq α.toReal hα_pos

/-! ### Section III.D numerical examples and joint non-vacuity witness -/

/-- Concrete instantiation of the symmetric TSC scheme with $N = 3$ databases, $K = 2$ messages,
message length $L = 2$, $M = 9$ query options, and alphabet `ZMod 2`: exact decodability and
entropy correctness, two-level option costs $2$ and $3$, capacity $3/4$, uniform perfect-privacy
cost $4/3$, and minimum-download leakage $\log 3 \in (1.098, 1.099)$ nats. -/
theorem tsc_example_N3K2 :
    let S := symmetricTSCProtocol 2 3 (by decide) (by decide) (ZMod 2)
    let U := tscUniformRef 3 2 (by decide)
    let pMin := tscOptimalPMF 3 2 (by decide) (by decide) 1 le_rfl (by norm_num)
    S.IsDecodable ∧
      (∀ [MeasurableSpace (SubsetSumQuery 2 (3 - 1))]
        [MeasurableSingletonClass (SubsetSumQuery 2 (3 - 1))], S.IsEntropyCorrect) ∧
      (∀ (θ : Fin 2) (m : Fin 9), S.optionDownloadCost θ m = if m.1 < 3 then 2 else 3) ∧
      ((pirCapacity 3 2)⁻¹ = 4 / 3 ∧ pirCapacity 3 2 = 3 / 4) ∧
      S.HasQueryPrivacy U ∧
      (∀ θ : Fin 2, S.expectedDownloadCost θ U = 4 / 3) ∧
      (∀ θ : Fin 2, S.expectedDownloadCost θ pMin = 1) ∧
      (∀ α : ℝ≥0∞, 0 < α → renyiLeakage α pMin U = Real.log 3) ∧
      (1.098 < Real.log 3 ∧ Real.log 3 < 1.099) := by
  intro S U pMin
  let _ : Nontrivial (ZMod 2) := ZMod.nontrivial_iff.2 (by decide)
  have hcap_inv : (pirCapacity 3 2)⁻¹ = 4 / 3 := by
    rw [inv_pirCapacity_eq_sum]
    simp [Finset.sum_range_succ]
    norm_num
  have hcap : pirCapacity 3 2 = 3 / 4 := by
    rw [← inv_inv (pirCapacity 3 2), hcap_inv]
    norm_num
  have hlog_bounds : (1.098 : ℝ) < Real.log 3 ∧ Real.log 3 < 1.099 :=
    ⟨by linarith [Real.log_three_gt_d9], by linarith [Real.log_three_lt_d9]⟩
  have hmin := tsc_minimum_download_endpoint (N := 3) (K := 2) (by decide) (by decide) (ZMod 2)
  refine ⟨symmetricTSCProtocol_isDecodable (by decide) (by decide) (ZMod 2),
    fun [MeasurableSpace (SubsetSumQuery 2 (3 - 1))]
        [MeasurableSingletonClass (SubsetSumQuery 2 (3 - 1))] ↦
      symmetricTSCProtocol_isEntropyCorrect (by decide) (by decide) (ZMod 2),
    fun θ m ↦ ?_, ⟨hcap_inv, hcap⟩, ?_, fun θ ↦ ?_, fun θ ↦ ?_, fun α hα ↦ ?_, hlog_bounds⟩
  · rw [symmetricTSCProtocol_optionDownloadCost (K := 2) (N := 3)
      (by decide) (by decide) (ZMod 2) θ m]
    split_ifs <;> norm_num
  · dsimp only [S, U]
    rw [tscUniformRef_def]
    exact symmetricTSCProtocol_hasQueryPrivacy_uniform (by decide) (by decide) (ZMod 2)
  · dsimp only [S, U]
    rw [tscUniformRef_def, symmetricTSCProtocol_expectedDownloadCost_uniform (K := 2) (N := 3)
      (by decide) (by decide) (ZMod 2) θ, hcap_inv]
  · exact hmin.1 θ
  · simpa using hmin.2.2.2.2 α hα

/-- Concrete instantiation of the symmetric TSC scheme with $N = 4$ databases, $K = 2$ messages,
message length $L = 3$, $M = 16$ query options, and alphabet `ZMod 2`: exact decodability and
entropy correctness, two-level option costs $3$ and $4$, capacity $4/5$, uniform perfect-privacy
cost $5/4$, and minimum-download leakage $\log 4 \in (1.386, 1.387)$ nats. -/
theorem tsc_example_N4K2 :
    let S := symmetricTSCProtocol 2 4 (by decide) (by decide) (ZMod 2)
    let U := tscUniformRef 4 2 (by decide)
    let pMin := tscOptimalPMF 4 2 (by decide) (by decide) 1 le_rfl (by norm_num)
    S.IsDecodable ∧
      (∀ [MeasurableSpace (SubsetSumQuery 2 (4 - 1))]
        [MeasurableSingletonClass (SubsetSumQuery 2 (4 - 1))], S.IsEntropyCorrect) ∧
      (∀ (θ : Fin 2) (m : Fin 16), S.optionDownloadCost θ m = if m.1 < 4 then 3 else 4) ∧
      ((pirCapacity 4 2)⁻¹ = 5 / 4 ∧ pirCapacity 4 2 = 4 / 5) ∧
      S.HasQueryPrivacy U ∧
      (∀ θ : Fin 2, S.expectedDownloadCost θ U = 5 / 4) ∧
      (∀ θ : Fin 2, S.expectedDownloadCost θ pMin = 1) ∧
      (∀ α : ℝ≥0∞, 0 < α → renyiLeakage α pMin U = Real.log 4) ∧
      (1.386 < Real.log 4 ∧ Real.log 4 < 1.387) := by
  intro S U pMin
  let _ : Nontrivial (ZMod 2) := ZMod.nontrivial_iff.2 (by decide)
  have hcap_inv : (pirCapacity 4 2)⁻¹ = 5 / 4 := by
    rw [inv_pirCapacity_eq_sum]
    simp [Finset.sum_range_succ]
    norm_num
  have hcap : pirCapacity 4 2 = 4 / 5 := by
    rw [← inv_inv (pirCapacity 4 2), hcap_inv]
    norm_num
  have hlog_bounds : (1.386 : ℝ) < Real.log 4 ∧ Real.log 4 < 1.387 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      ring
    rw [h4]
    exact ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩
  have hmin := tsc_minimum_download_endpoint (N := 4) (K := 2) (by decide) (by decide) (ZMod 2)
  refine ⟨symmetricTSCProtocol_isDecodable (by decide) (by decide) (ZMod 2),
    fun [MeasurableSpace (SubsetSumQuery 2 (4 - 1))]
        [MeasurableSingletonClass (SubsetSumQuery 2 (4 - 1))] ↦
      symmetricTSCProtocol_isEntropyCorrect (by decide) (by decide) (ZMod 2),
    fun θ m ↦ ?_, ⟨hcap_inv, hcap⟩, ?_, fun θ ↦ ?_, fun θ ↦ ?_, fun α hα ↦ ?_, hlog_bounds⟩
  · rw [symmetricTSCProtocol_optionDownloadCost (K := 2) (N := 4)
      (by decide) (by decide) (ZMod 2) θ m]
    split_ifs <;> norm_num
  · dsimp only [S, U]
    rw [tscUniformRef_def]
    exact symmetricTSCProtocol_hasQueryPrivacy_uniform (by decide) (by decide) (ZMod 2)
  · dsimp only [S, U]
    rw [tscUniformRef_def, symmetricTSCProtocol_expectedDownloadCost_uniform (K := 2) (N := 4)
      (by decide) (by decide) (ZMod 2) θ, hcap_inv]
  · exact hmin.1 θ
  · simpa using hmin.2.2.2.2 α hα

/-- Joint satisfiability witness in the strict tradeoff interior: for $N = 3, K = 2$, $A =
\mathrm{ZMod}\,2$, $D = 7 / 6 \in (1, 4 / 3)$, and $\alpha = 2$, `symmetricTSCProtocol` is
decodable and entropy-correct (with discrete query $\sigma$-algebra $\top$), `tscOptimalPMF`
strictly improves download cost below $1 / C = 4 / 3$, incurs exact positive Rényi leakage
$\log(3 / 2) > 0$, strictly minimizes Rényi leakage among all cost-$7 / 6$ distributions, and
coexists with an explicit max-divergence minimizer that is strictly suboptimal at $\alpha = 2$. -/
theorem tsc_joint_nonvacuity :
    let mQ : MeasurableSpace (SubsetSumQuery 2 (3 - 1)) := ⊤
    let S := symmetricTSCProtocol 2 3 (by decide) (by decide) (ZMod 2)
    let U := tscUniformRef 3 2 (by decide)
    let pStar := tscOptimalPMF 3 2 (by decide) (by decide) (7 / 6) (by norm_num) (by norm_num)
    (1 : ℝ) < 7 / 6 ∧ (7 / 6 : ℝ) < (pirCapacity 3 2)⁻¹ ∧
      S.IsDecodable ∧
      S.IsEntropyCorrect ∧
      (∀ θ : Fin 2, S.expectedDownloadCost θ pStar = 7 / 6 ∧
        S.expectedDownloadCost θ pStar < (pirCapacity 3 2)⁻¹) ∧
      renyiLeakage (ENNReal.ofReal 2) pStar U = Real.log (3 / 2) ∧
      0 < renyiLeakage (ENNReal.ofReal 2) pStar U ∧
      (∀ (θ : Fin 2) (p : PMF (Fin 9)), S.expectedDownloadCost θ p = 7 / 6 →
        renyiLeakage (ENNReal.ofReal 2) pStar U ≤ renyiLeakage (ENNReal.ofReal 2) p U ∧
          (p ≠ pStar →
            renyiLeakage (ENNReal.ofReal 2) pStar U < renyiLeakage (ENNReal.ofReal 2) p U)) ∧
      (∃ pAlt : PMF (Fin 9), S.expectedDownloadCost 0 pAlt = 7 / 6 ∧
        renyiLeakage ∞ pAlt U = renyiLeakage ∞ pStar U ∧
        pAlt ≠ pStar ∧
        renyiLeakage (ENNReal.ofReal 2) pStar U < renyiLeakage (ENNReal.ofReal 2) pAlt U) := by
  intro mQ S U pStar
  let _ : Nontrivial (ZMod 2) := ZMod.nontrivial_iff.2 (by decide)
  have hcap_inv : (pirCapacity 3 2)⁻¹ = 4 / 3 := by
    rw [inv_pirCapacity_eq_sum]
    simp [Finset.sum_range_succ]
    norm_num
  have hD₁ : (1 : ℝ) < 7 / 6 := by norm_num
  have hDu : (7 / 6 : ℝ) < (pirCapacity 3 2)⁻¹ := by rw [hcap_inv]; norm_num
  have hval : renyiLeakage (ENNReal.ofReal 2) pStar U = Real.log (3 / 2) := by
    have htr := tsc_tradeoff_ofReal (N := 3) (K := 2) (by decide) (by decide) hD₁.le hDu.le
      (α := 2) (by norm_num) (by norm_num)
    dsimp only [pStar, U]
    rw [htr]
    norm_num
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hpos : 0 < renyiLeakage (ENNReal.ofReal 2) pStar U := by
    rw [hval]
    exact Real.log_pos (by norm_num)
  have hconv := tsc_exists_maxDiv_minimizer_ne (N := 3) (K := 2) (by decide) (by decide)
    (ZMod 2) 0 hD₁ hDu
  obtain ⟨pAlt, hpAltCost, hpAltTop, hpAltNe, hpAltLt⟩ := hconv
  refine ⟨hD₁, hDu,
    symmetricTSCProtocol_isDecodable (by decide) (by decide) (ZMod 2),
    symmetricTSCProtocol_isEntropyCorrect (by decide) (by decide) (ZMod 2),
    fun θ ↦ ?_, hval, hpos, fun θ p hpD ↦ ?_,
    ⟨pAlt, hpAltCost, hpAltTop, hpAltNe, hpAltLt 2 (by norm_num)⟩⟩
  · have hE := tscOptimalPMF_expectedDownloadCost (N := 3) (K := 2) (by decide) (by decide)
      (ZMod 2) θ (D := 7 / 6) (by norm_num) (by norm_num)
    exact ⟨hE, hE.symm ▸ hDu⟩
  · have hle := tsc_renyiLeakage_min_ofReal (N := 3) (K := 2) (by decide) (by decide) (ZMod 2)
      (by norm_num) (by norm_num) (α := 2) (by norm_num) hpD
    refine ⟨hle, fun hne ↦ lt_of_le_of_ne hle fun hEq ↦ ?_⟩
    exact hne ((tsc_renyiLeakage_eq_min_ofReal_iff (N := 3) (K := 2) (by decide) (by decide)
      (ZMod 2) (by norm_num) (by norm_num) (α := 2) (by norm_num) hpD).1 hEq.symm)

end Papers.arxiv_2105_08114
