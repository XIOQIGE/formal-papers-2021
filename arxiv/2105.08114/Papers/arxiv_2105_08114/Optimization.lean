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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2105_08114.RenyiLeakage

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Two-Level Download-Cost Convex Optimization for Finite Rényi Orders

Convex optimization theory for minimizing Rényi divergence information leakage
$\rho_\alpha = D_\alpha(P \Vert U)$ (equivalently maximizing Rényi entropy $H_\alpha(P)$) at finite
orders $0 < \alpha < \infty$ over probability mass functions $P$ on `Fin M` subject to a two-level
expected normalized download-cost constraint $\frac{1}{L} \sum_{m=1}^M p_m d_m = D$ with $d_m = L$
for $m < N$ and $d_m = L + 1$ for $m \ge N$ (`arXiv:2105.08114v1`, Section III.B, Section IV.B,
Remark 1, and Appendix A), proved under standard Lean axioms. Infinite-order ($\alpha = \infty$)
epigraph KKT theory and max-divergence minimizers are formalized in
`Papers.arxiv_2105_08114.OptimizationTop`.

## Main declarations

- `Papers.arxiv_2105_08114.twoLevelCost`, `Papers.arxiv_2105_08114.twoLevelNormalizedCost`:
  two-level option download cost and normalized expected download cost.
- `Papers.arxiv_2105_08114.twoLevelLowProb`, `Papers.arxiv_2105_08114.twoLevelHighProb`,
  `Papers.arxiv_2105_08114.twoLevelUnifCost`, `Papers.arxiv_2105_08114.twoLevelPMF`:
  low-cost and high-cost block probabilities $\tau_1, \tau_2$, uniform-distribution download cost,
  and canonical two-level option distribution.
- `Papers.arxiv_2105_08114.lagrangianAlphaGtOne`,
  `Papers.arxiv_2105_08114.lagrangianAlphaLtOne`, `Papers.arxiv_2105_08114.lagrangianKL`:
  Lagrangian functionals, coordinate `HasDerivAt` formulas, and explicit interior Lagrange
  multipliers for $0 < \alpha < \infty$.
- `Papers.arxiv_2105_08114.renyiLeakage_twoLevelPMF_le_ofReal`,
  `Papers.arxiv_2105_08114.renyiLeakage_eq_twoLevelPMF_ofReal_iff`,
  `Papers.arxiv_2105_08114.twoLevelOptimalLeakage_ofReal`,
  `Papers.arxiv_2105_08114.twoLevelOptimalLeakage_one`: global optimality, strict uniqueness,
  and closed-form optimal values across all $1 \le D \le 1 + L^{-1}$ and $0 < \alpha < \infty$.

## Source correspondence

In `PIR.tex` (`arXiv:2105.08114v1`):
- Section III.B and Section IV.B: `twoLevelCost`, `twoLevelNormalizedCost`, `twoLevelLowProb`,
  `twoLevelHighProb`, `twoLevelPMF`, `renyiLeakage_twoLevelPMF_le_ofReal`,
  `renyiLeakage_eq_twoLevelPMF_ofReal_iff`, `twoLevelOptimalLeakage_ofReal`,
  `twoLevelOptimalLeakage_one`.
- Section III.B, Remark 1 (`PIR.tex:819–821`): `pmfRenyiEntropy_le_twoLevelPMF_ofReal`,
  `pmfRenyiEntropy_eq_twoLevelPMF_ofReal_iff`.
- Appendix A: `lagrangianAlphaGtOne`, `lagrangianAlphaLtOne`, `lagrangianKL`,
  `hasDerivAt_lagrangianAlphaGtOne`, `hasDerivAt_lagrangianAlphaLtOne`, `hasDerivAt_lagrangianKL`,
  `stationary_lagrangianAlphaGtOne_twoLevelPMF`, `stationary_lagrangianAlphaLtOne_twoLevelPMF`,
  `stationary_lagrangianKL_twoLevelPMF`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2105_08114

/-! ### Two-level download cost, mass conservation, and canonical two-level PMF -/

/-- Two-level per-option download cost assigning cost $L$ to the first $N$ direct-download options
(`m.1 < N`) and cost $L + 1$ to the remaining coded options (`N ≤ m.1`). -/
def twoLevelCost (N L : ℕ) {M : ℕ} (m : Fin M) : ℝ :=
  if m.1 < N then (L : ℝ) else (L + 1 : ℝ)

/-- Unapplied definitional unfolding of `twoLevelCost`. -/
lemma twoLevelCost_def (N L : ℕ) {M : ℕ} :
    twoLevelCost N L (M := M) = fun m ↦ if m.1 < N then (L : ℝ) else (L + 1 : ℝ) := by rfl

/-- Pointwise evaluation of `twoLevelCost`. -/
@[simp, grind =]
lemma twoLevelCost_apply (N L : ℕ) {M : ℕ} (m : Fin M) :
    twoLevelCost N L m = if m.1 < N then (L : ℝ) else (L + 1 : ℝ) := by rfl

/-- Expected normalized download cost $\frac{1}{L} \sum_{m=0}^{M-1} p_m d_m$ under the two-level
cost profile `twoLevelCost N L`. -/
def twoLevelNormalizedCost (N L : ℕ) {M : ℕ} (p : PMF (Fin M)) : ℝ :=
  (L : ℝ)⁻¹ * ∑ m : Fin M, (p m).toReal * twoLevelCost N L m

/-- Definitional unfolding of `twoLevelNormalizedCost`. -/
lemma twoLevelNormalizedCost_def (N L : ℕ) {M : ℕ} (p : PMF (Fin M)) :
    twoLevelNormalizedCost N L p =
      (L : ℝ)⁻¹ * ∑ m : Fin M, (p m).toReal * twoLevelCost N L m := by rfl

/-- When a probabilistic PIR protocol has per-option download cost `twoLevelCost N L`, its expected
normalized download cost agrees with `twoLevelNormalizedCost N L`. -/
theorem ProbabilisticPIR.expectedDownloadCost_eq_twoLevelNormalizedCost {K N M L : ℕ}
    {A Q Ans : Type*} [Fintype A] [Nonempty A] [Fintype Ans]
    (S : ProbabilisticPIR K N M L A Q Ans) (θ : Fin K)
    (hcost : ∀ m : Fin M, S.optionDownloadCost θ m = twoLevelCost N L m) (p : PMF (Fin M)) :
    S.expectedDownloadCost θ p = twoLevelNormalizedCost N L p := by
  rw [ProbabilisticPIR.expectedDownloadCost_def, twoLevelNormalizedCost_def]
  simp_rw [hcost]

/-- Cardinality $N$ of the low-cost option block `{m : Fin M | m.1 < N}` when $N \le M$. -/
lemma card_filter_lt_eq {N M : ℕ} (hNM : N ≤ M) :
    (Finset.univ.filter (fun m : Fin M ↦ m.1 < N)).card = N := by
  have himg : Finset.univ.filter (fun m : Fin M ↦ m.1 < N) =
      Finset.univ.image (Fin.castLE hNM) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hm ↦ ⟨⟨m.1, hm⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
  rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hNM), Finset.card_fin]

/-- Cardinality $M - N$ of the high-cost option block `{m : Fin M | N ≤ m.1}` when $N \le M$. -/
lemma card_filter_ge_eq {N M : ℕ} (hNM : N ≤ M) :
    (Finset.univ.filter (fun m : Fin M ↦ N ≤ m.1)).card = M - N := by
  have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin M)))
    (p := fun m : Fin M ↦ m.1 < N) (f := fun _ ↦ (1 : ℕ))
  have hneg : Finset.univ.filter (fun m : Fin M ↦ ¬ m.1 < N) =
      Finset.univ.filter (fun m : Fin M ↦ N ≤ m.1) := by ext m; simp
  rw [hneg] at hpart
  simp only [Finset.sum_const, smul_eq_mul, mul_one, card_filter_lt_eq hNM,
    Finset.card_fin] at hpart
  omega

/-- Decomposition $D = 1 + \frac{1}{L} \sum_{m \ge N} p_m$ of the normalized two-level download
cost for $L \ge 1$. -/
theorem twoLevelNormalizedCost_eq_one_add {N L M : ℕ} (hL : 1 ≤ L) (p : PMF (Fin M)) :
    twoLevelNormalizedCost N L p =
      1 + (L : ℝ)⁻¹ * ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ N ≤ m.1), (p m).toReal := by
  have hLne : (L : ℝ) ≠ 0 := by positivity
  rw [twoLevelNormalizedCost_def]
  have hsplit : ∀ m : Fin M, (p m).toReal * twoLevelCost N L m =
      (p m).toReal * (L : ℝ) + if N ≤ m.1 then (p m).toReal else 0 := fun m ↦ by
    rw [twoLevelCost_apply]
    by_cases hm : m.1 < N
    · have hnot : ¬ N ≤ m.1 := not_le.2 hm
      simp [hm, hnot]
    · have hge : N ≤ m.1 := not_lt.1 hm
      simp [hm, hge]; ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul, ← Finset.sum_filter,
    mul_add, inv_mul_cancel₀ hLne]

/-- High-cost block mass identity $\sum_{m \ge N} p_m = L (D - 1)$ whenever `p` has normalized
two-level cost `D` ($L \ge 1$). -/
theorem sum_high_eq_of_twoLevelNormalizedCost_eq {N L M : ℕ} (hL : 1 ≤ L) {p : PMF (Fin M)}
    {D : ℝ} (hD : twoLevelNormalizedCost N L p = D) :
    ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ N ≤ m.1), (p m).toReal = (L : ℝ) * (D - 1) := by
  have hLne : (L : ℝ) ≠ 0 := by positivity
  rw [twoLevelNormalizedCost_eq_one_add hL] at hD
  have hsub : (L : ℝ)⁻¹ * ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ N ≤ m.1), (p m).toReal =
      D - 1 := by linarith
  calc ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ N ≤ m.1), (p m).toReal
      = (L : ℝ) * ((L : ℝ)⁻¹ *
          ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ N ≤ m.1), (p m).toReal) := by
        rw [← mul_assoc, mul_inv_cancel₀ hLne, one_mul]
    _ = (L : ℝ) * (D - 1) := by rw [hsub]

/-- Low-cost block mass identity $\sum_{m < N} p_m = 1 - L (D - 1)$ whenever `p` has normalized
two-level cost `D` ($L \ge 1$). -/
theorem sum_low_eq_of_twoLevelNormalizedCost_eq {N L M : ℕ} (hL : 1 ≤ L) {p : PMF (Fin M)}
    {D : ℝ} (hD : twoLevelNormalizedCost N L p = D) :
    ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.1 < N), (p m).toReal =
      1 - (L : ℝ) * (D - 1) := by
  have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin M)))
    (p := fun m : Fin M ↦ m.1 < N) (f := fun m : Fin M ↦ (p m).toReal)
  have hneg : Finset.univ.filter (fun m : Fin M ↦ ¬ m.1 < N) =
      Finset.univ.filter (fun m : Fin M ↦ N ≤ m.1) := by
    ext m; simp
  rw [hneg, p.sum_toReal_eq_one, sum_high_eq_of_twoLevelNormalizedCost_eq hL hD] at hpart
  linarith

/-- Necessary download-cost feasibility bounds $1 \le D \le 1 + L^{-1}$ for any probability mass
function achieving normalized two-level cost $D$ ($L \ge 1$). -/
theorem mem_Icc_of_twoLevelNormalizedCost_eq {N L M : ℕ} (hL : 1 ≤ L) {p : PMF (Fin M)}
    {D : ℝ} (hD : twoLevelNormalizedCost N L p = D) :
    1 ≤ D ∧ D ≤ 1 + (L : ℝ)⁻¹ := by
  have hLpos : (0 : ℝ) < L := by positivity
  have hhigh_nn : 0 ≤ (L : ℝ) * (D - 1) := by
    rw [← sum_high_eq_of_twoLevelNormalizedCost_eq hL hD]
    exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hlow_nn : 0 ≤ 1 - (L : ℝ) * (D - 1) := by
    rw [← sum_low_eq_of_twoLevelNormalizedCost_eq hL hD]
    exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  constructor
  · have hsub : 0 ≤ D - 1 := nonneg_of_mul_nonneg_right hhigh_nn hLpos
    linarith
  · have hle : (L : ℝ) * (D - 1) ≤ (L : ℝ) * (L : ℝ)⁻¹ := by
      rw [mul_inv_cancel₀ hLpos.ne']
      linarith
    have hsub : D - 1 ≤ (L : ℝ)⁻¹ := le_of_mul_le_mul_left hle hLpos
    linarith

/-- Per-option probability $\tau_1 = \frac{1 - L (D - 1)}{N}$ on the low-cost block `m.1 < N`. -/
def twoLevelLowProb (N L : ℕ) (D : ℝ) : ℝ :=
  (1 - (L : ℝ) * (D - 1)) / (N : ℝ)

/-- Definitional unfolding of `twoLevelLowProb`. -/
lemma twoLevelLowProb_def (N L : ℕ) (D : ℝ) :
    twoLevelLowProb N L D = (1 - (L : ℝ) * (D - 1)) / (N : ℝ) := by rfl

/-- Per-option probability $\tau_2 = \frac{L (D - 1)}{M - N}$ on the high-cost block `N ≤ m.1`. -/
def twoLevelHighProb (N M L : ℕ) (D : ℝ) : ℝ :=
  ((L : ℝ) * (D - 1)) / ((M - N : ℕ) : ℝ)

/-- Definitional unfolding of `twoLevelHighProb`. -/
lemma twoLevelHighProb_def (N M L : ℕ) (D : ℝ) :
    twoLevelHighProb N M L D = ((L : ℝ) * (D - 1)) / ((M - N : ℕ) : ℝ) := by rfl

/-- Expected normalized download cost $1 + \frac{1 - N / M}{L}$ achieved by the uniform
distribution on `Fin M`. -/
def twoLevelUnifCost (N M L : ℕ) : ℝ :=
  1 + (1 - (N : ℝ) / (M : ℝ)) / (L : ℝ)

/-- Definitional unfolding of `twoLevelUnifCost`. -/
lemma twoLevelUnifCost_def (N M L : ℕ) :
    twoLevelUnifCost N M L = 1 + (1 - (N : ℝ) / (M : ℝ)) / (L : ℝ) := by rfl

/-- Nonnegativity of `twoLevelLowProb` when $L \ge 1$ and $D \le 1 + L^{-1}$. -/
theorem twoLevelLowProb_nonneg {N L : ℕ} (hL : 1 ≤ L) {D : ℝ} (hD₂ : D ≤ 1 + (L : ℝ)⁻¹) :
    0 ≤ twoLevelLowProb N L D := by
  rw [twoLevelLowProb_def]
  have hLpos : (0 : ℝ) < L := by positivity
  have hmul : (L : ℝ) * (D - 1) ≤ 1 := by
    calc (L : ℝ) * (D - 1) ≤ (L : ℝ) * (L : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (by linarith) hLpos.le
      _ = 1 := mul_inv_cancel₀ hLpos.ne'
  exact div_nonneg (by linarith) (Nat.cast_nonneg N)

/-- Strict positivity of `twoLevelLowProb` when $N > 0$, $L \ge 1$, and $D < 1 + L^{-1}$. -/
theorem twoLevelLowProb_pos {N L : ℕ} (hN : 0 < N) (hL : 1 ≤ L) {D : ℝ}
    (hD₂ : D < 1 + (L : ℝ)⁻¹) :
    0 < twoLevelLowProb N L D := by
  rw [twoLevelLowProb_def]
  have hLpos : (0 : ℝ) < L := by positivity
  have hNpos : (0 : ℝ) < N := by positivity
  have hmul : (L : ℝ) * (D - 1) < 1 := by
    calc (L : ℝ) * (D - 1) < (L : ℝ) * (L : ℝ)⁻¹ :=
          mul_lt_mul_of_pos_left (by linarith) hLpos
      _ = 1 := mul_inv_cancel₀ hLpos.ne'
  exact div_pos (by linarith) hNpos

/-- Nonnegativity of `twoLevelHighProb` when $D \ge 1$. -/
theorem twoLevelHighProb_nonneg (N M L : ℕ) {D : ℝ} (hD₁ : 1 ≤ D) :
    0 ≤ twoLevelHighProb N M L D := by
  rw [twoLevelHighProb_def]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg L) (by linarith)) (Nat.cast_nonneg _)

/-- Strict positivity of `twoLevelHighProb` when $N < M$, $L \ge 1$, and $D > 1$. -/
theorem twoLevelHighProb_pos {N M L : ℕ} (hNM : N < M) (hL : 1 ≤ L) {D : ℝ} (hD₁ : 1 < D) :
    0 < twoLevelHighProb N M L D := by
  rw [twoLevelHighProb_def]
  have hMN : 0 < M - N := by omega
  have hLpos : (0 : ℝ) < L := by positivity
  exact div_pos (mul_pos hLpos (by linarith)) (by positivity)

/-- Normalized two-level download cost of the uniform distribution on `Fin M` ($0 < N < M$,
$L \ge 1$). -/
theorem twoLevelNormalizedCost_uniformFinPMF {N M L : ℕ} (hN : 0 < N) (hNM : N < M)
    (hL : 1 ≤ L) :
    twoLevelNormalizedCost N L (uniformFinPMF M (hN.trans hNM)) = twoLevelUnifCost N M L := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hN.trans hNM
  rw [twoLevelNormalizedCost_eq_one_add hL, twoLevelUnifCost_def]
  simp only [uniformFinPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Finset.sum_const,
    card_filter_ge_eq hNM.le, nsmul_eq_mul, Nat.cast_sub hNM.le]
  field_simp [hMpos.ne']

/-- For $0 < N < M$ and $L \ge 1$, `twoLevelUnifCost N M L` lies strictly in $(1, 1 + L^{-1})$. -/
theorem one_lt_twoLevelUnifCost_and_lt {N M L : ℕ} (hN : 0 < N) (hNM : N < M) (hL : 1 ≤ L) :
    1 < twoLevelUnifCost N M L ∧ twoLevelUnifCost N M L < 1 + (L : ℝ)⁻¹ := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hN.trans hNM
  have hLpos : (0 : ℝ) < L := by positivity
  have hNM_real : (N : ℝ) < (M : ℝ) := by exact_mod_cast hNM
  have hdiv_pos : 0 < (N : ℝ) / (M : ℝ) := div_pos hNpos hMpos
  have hdiv_lt : (N : ℝ) / (M : ℝ) < 1 := (div_lt_one hMpos).2 hNM_real
  rw [twoLevelUnifCost_def]
  constructor
  · have : 0 < (1 - (N : ℝ) / (M : ℝ)) / (L : ℝ) := div_pos (by linarith) hLpos
    linarith
  · have hlt : (1 - (N : ℝ) / (M : ℝ)) / (L : ℝ) < 1 / (L : ℝ) :=
      div_lt_div_of_pos_right (by linarith) hLpos
    simpa [one_div] using add_lt_add_left hlt 1

/-- For $M = N^K$ and $L = N - 1$ ($N \ge 2$, $K \ge 1$), `twoLevelUnifCost` equals the reciprocal
classical PIR capacity $1 / C$. -/
theorem twoLevelUnifCost_pow_eq_inv_pirCapacity {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) :
    twoLevelUnifCost N (N ^ K) (N - 1) = (pirCapacity N K)⁻¹ := by
  rw [twoLevelUnifCost_def, inv_pirCapacity_eq_one_add_div hN hK]
  have hNpos : (0 : ℝ) < N := by positivity
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, Nat.cast_pow]
  have hdiv : (N : ℝ) / (N : ℝ) ^ (m + 1) = ((N : ℝ) ^ m)⁻¹ := by
    rw [pow_succ']
    field_simp [hNpos.ne']
  rw [hdiv]

/-- For $M = N (L + 1)^{K - 1}$ ($N > 0$), `twoLevelUnifCost` equals
`altUniformDownloadCost L K`. -/
theorem twoLevelUnifCost_mul_pow_eq_altUniformDownloadCost {N L K : ℕ} (hN : 0 < N) :
    twoLevelUnifCost N (N * (L + 1) ^ (K - 1)) L = altUniformDownloadCost L K := by
  rw [twoLevelUnifCost_def, altUniformDownloadCost_def]
  have hNpos : (0 : ℝ) < N := by positivity
  have hpow : (0 : ℝ) < ((L + 1 : ℝ) ^ (K - 1)) := by positivity
  push_cast
  have hdiv : (N : ℝ) / ((N : ℝ) * (L + 1 : ℝ) ^ (K - 1)) = ((L + 1 : ℝ) ^ (K - 1))⁻¹ := by
    field_simp [hNpos.ne', hpow.ne']
  rw [hdiv]

/-- Ordering characterization $\tau_2 \le \tau_1 \iff D \le D_{\mathrm{unif}}$ for $0 < N < M$ and
$L \ge 1$. -/
theorem twoLevelHighProb_le_twoLevelLowProb_iff {N M L : ℕ} (hN : 0 < N) (hNM : N < M)
    (hL : 1 ≤ L) (D : ℝ) :
    twoLevelHighProb N M L D ≤ twoLevelLowProb N L D ↔ D ≤ twoLevelUnifCost N M L := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hN.trans hNM
  have hLpos : (0 : ℝ) < L := by positivity
  have hMN : 0 < M - N := by omega
  have hMNpos : (0 : ℝ) < ((M - N : ℕ) : ℝ) := by positivity
  rw [twoLevelHighProb_def, twoLevelLowProb_def, twoLevelUnifCost_def, div_le_div_iff₀ hMNpos hNpos,
    Nat.cast_sub hNM.le]
  have hsub : ((M : ℝ) - (N : ℝ)) / (M : ℝ) = 1 - (N : ℝ) / (M : ℝ) := by
    rw [sub_div, div_self hMpos.ne']
  constructor
  · intro h
    have h1 : (L : ℝ) * (D - 1) * (M : ℝ) ≤ (M : ℝ) - (N : ℝ) := by nlinarith
    have h2 : (L : ℝ) * (D - 1) ≤ 1 - (N : ℝ) / (M : ℝ) := hsub ▸ (le_div_iff₀ hMpos).2 h1
    have h3 : D - 1 ≤ (1 - (N : ℝ) / (M : ℝ)) / (L : ℝ) := by
      rwa [le_div_iff₀ hLpos, mul_comm]
    linarith
  · intro h
    have h3 : (D - 1) * (L : ℝ) ≤ ((M : ℝ) - (N : ℝ)) / (M : ℝ) :=
      hsub.symm ▸ (le_div_iff₀ hLpos).1 (by linarith)
    rw [le_div_iff₀ hMpos] at h3
    nlinarith

/-- Strict ordering characterization $\tau_2 < \tau_1 \iff D < D_{\mathrm{unif}}$ for $0 < N < M$
and $L \ge 1$. -/
theorem twoLevelHighProb_lt_twoLevelLowProb_iff {N M L : ℕ} (hN : 0 < N) (hNM : N < M)
    (hL : 1 ≤ L) (D : ℝ) :
    twoLevelHighProb N M L D < twoLevelLowProb N L D ↔ D < twoLevelUnifCost N M L := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hN.trans hNM
  have hLpos : (0 : ℝ) < L := by positivity
  have hMN : 0 < M - N := by omega
  have hMNpos : (0 : ℝ) < ((M - N : ℕ) : ℝ) := by positivity
  rw [twoLevelHighProb_def, twoLevelLowProb_def, twoLevelUnifCost_def, div_lt_div_iff₀ hMNpos hNpos,
    Nat.cast_sub hNM.le]
  have hsub : ((M : ℝ) - (N : ℝ)) / (M : ℝ) = 1 - (N : ℝ) / (M : ℝ) := by
    rw [sub_div, div_self hMpos.ne']
  constructor
  · intro h
    have h1 : (L : ℝ) * (D - 1) * (M : ℝ) < (M : ℝ) - (N : ℝ) := by nlinarith
    have h2 : (L : ℝ) * (D - 1) < 1 - (N : ℝ) / (M : ℝ) := hsub ▸ (lt_div_iff₀ hMpos).2 h1
    have h3 : D - 1 < (1 - (N : ℝ) / (M : ℝ)) / (L : ℝ) := by
      rwa [lt_div_iff₀ hLpos, mul_comm]
    linarith
  · intro h
    have h3 : (D - 1) * (L : ℝ) < ((M : ℝ) - (N : ℝ)) / (M : ℝ) :=
      hsub.symm ▸ (lt_div_iff₀ hLpos).1 (by linarith)
    rw [lt_div_iff₀ hMpos] at h3
    nlinarith

/-- Equality characterization $\tau_2 = \tau_1 \iff D = D_{\mathrm{unif}}$ for $0 < N < M$ and
$L \ge 1$. -/
theorem twoLevelHighProb_eq_twoLevelLowProb_iff {N M L : ℕ} (hN : 0 < N) (hNM : N < M)
    (hL : 1 ≤ L) (D : ℝ) :
    twoLevelHighProb N M L D = twoLevelLowProb N L D ↔ D = twoLevelUnifCost N M L := by
  constructor
  · intro h
    exact le_antisymm ((twoLevelHighProb_le_twoLevelLowProb_iff hN hNM hL D).1 h.le)
      (not_lt.1 fun hlt ↦ ((twoLevelHighProb_lt_twoLevelLowProb_iff hN hNM hL D).2 hlt).ne h)
  · rintro rfl
    exact le_antisymm ((twoLevelHighProb_le_twoLevelLowProb_iff hN hNM hL _).2 le_rfl)
      (not_lt.1 fun hlt ↦ ((twoLevelHighProb_lt_twoLevelLowProb_iff hN hNM hL _).1 hlt).ne rfl)

/-- At $D = D_{\mathrm{unif}}$, `twoLevelLowProb` equals $M^{-1}$. -/
@[simp]
theorem twoLevelLowProb_twoLevelUnifCost {N M L : ℕ} (hN : 0 < N) (hNM : N < M) (hL : 1 ≤ L) :
    twoLevelLowProb N L (twoLevelUnifCost N M L) = (M : ℝ)⁻¹ := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hN.trans hNM
  have hLpos : (0 : ℝ) < L := by positivity
  rw [twoLevelLowProb_def, twoLevelUnifCost_def]
  field_simp [hNpos.ne', hMpos.ne', hLpos.ne']
  ring

/-- At $D = D_{\mathrm{unif}}$, `twoLevelHighProb` equals $M^{-1}$. -/
@[simp]
theorem twoLevelHighProb_twoLevelUnifCost {N M L : ℕ} (hN : 0 < N) (hNM : N < M) (hL : 1 ≤ L) :
    twoLevelHighProb N M L (twoLevelUnifCost N M L) = (M : ℝ)⁻¹ := by
  rw [twoLevelHighProb_eq_twoLevelLowProb_iff hN hNM hL _ |>.2 rfl,
    twoLevelLowProb_twoLevelUnifCost hN hNM hL]

private lemma sum_ite_lt_eq {N M : ℕ} (hNM : N ≤ M) (a b : ℝ) :
    ∑ m : Fin M, (if m.1 < N then a else b) = (N : ℝ) * a + ((M - N : ℕ) : ℝ) * b := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin M)))
    (p := fun m : Fin M ↦ m.1 < N)]
  have h1 : ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.1 < N), (if m.1 < N then a else b) =
      ∑ _m ∈ Finset.univ.filter (fun m : Fin M ↦ m.1 < N), a :=
    Finset.sum_congr rfl fun m hm ↦ by simp [(Finset.mem_filter.1 hm).2]
  have h2 : ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ ¬ m.1 < N), (if m.1 < N then a else b) =
      ∑ _m ∈ Finset.univ.filter (fun m : Fin M ↦ N ≤ m.1), b := by
    have hneg : Finset.univ.filter (fun m : Fin M ↦ ¬ m.1 < N) =
        Finset.univ.filter (fun m : Fin M ↦ N ≤ m.1) := by ext m; simp
    rw [hneg]
    exact Finset.sum_congr rfl fun m hm ↦ by
      have hnot : ¬ m.1 < N := not_lt.2 (Finset.mem_filter.1 hm).2
      simp [hnot]
  rw [h1, h2, Finset.sum_const, Finset.sum_const, card_filter_lt_eq hNM, card_filter_ge_eq hNM,
    nsmul_eq_mul, nsmul_eq_mul]

/-- Unit total mass identity $N \tau_1 + (M - N) \tau_2 = 1$ summed across `Fin M` ($0 < N < M$). -/
lemma sum_twoLevel_probs_eq_one {N M L : ℕ} (hN : 0 < N) (hNM : N < M) (D : ℝ) :
    ∑ m : Fin M, (if m.1 < N then twoLevelLowProb N L D else twoLevelHighProb N M L D) = 1 := by
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have hMN : 0 < M - N := by omega
  have hMNne : ((M - N : ℕ) : ℝ) ≠ 0 := by positivity
  rw [sum_ite_lt_eq hNM.le, twoLevelLowProb_def, twoLevelHighProb_def, mul_div_cancel₀ _ hNne,
    mul_div_cancel₀ _ hMNne]
  ring

/-- Canonical two-level probability mass function on `Fin M` assigning probability
`twoLevelLowProb N L D` to `m.1 < N` and `twoLevelHighProb N M L D` to `N ≤ m.1` across the entire
feasible interval $1 \le D \le 1 + L^{-1}$. -/
def twoLevelPMF (N M L : ℕ) (hN : 0 < N) (hNM : N < M) (hL : 1 ≤ L) (D : ℝ) (hD₁ : 1 ≤ D)
    (hD₂ : D ≤ 1 + (L : ℝ)⁻¹) : PMF (Fin M) :=
  PMF.ofFintype
    (fun m : Fin M ↦
      ENNReal.ofReal (if m.1 < N then twoLevelLowProb N L D else twoLevelHighProb N M L D))
    (by
      have hnn : ∀ m : Fin M,
          0 ≤ (if m.1 < N then twoLevelLowProb N L D else twoLevelHighProb N M L D) := fun m ↦ by
        split_ifs
        · exact twoLevelLowProb_nonneg hL hD₂
        · exact twoLevelHighProb_nonneg N M L hD₁
      rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hnn m, sum_twoLevel_probs_eq_one hN hNM D,
        ENNReal.ofReal_one])

/-- Pointwise evaluation of `twoLevelPMF` in `ℝ≥0∞`. -/
@[simp, grind =]
lemma twoLevelPMF_apply (N M L : ℕ) (hN : 0 < N) (hNM : N < M) (hL : 1 ≤ L) (D : ℝ)
    (hD₁ : 1 ≤ D) (hD₂ : D ≤ 1 + (L : ℝ)⁻¹) (m : Fin M) :
    twoLevelPMF N M L hN hNM hL D hD₁ hD₂ m =
      ENNReal.ofReal (if m.1 < N then twoLevelLowProb N L D else twoLevelHighProb N M L D) := by
  simp [twoLevelPMF]

/-- Real-valued pointwise evaluation of `twoLevelPMF`. -/
@[grind =]
lemma toReal_twoLevelPMF_apply (N M L : ℕ) (hN : 0 < N) (hNM : N < M) (hL : 1 ≤ L) (D : ℝ)
    (hD₁ : 1 ≤ D) (hD₂ : D ≤ 1 + (L : ℝ)⁻¹) (m : Fin M) :
    (twoLevelPMF N M L hN hNM hL D hD₁ hD₂ m).toReal =
      if m.1 < N then twoLevelLowProb N L D else twoLevelHighProb N M L D := by
  rw [twoLevelPMF_apply, ENNReal.toReal_ofReal]
  split_ifs
  · exact twoLevelLowProb_nonneg hL hD₂
  · exact twoLevelHighProb_nonneg N M L hD₁

/-- Real-valued evaluation of `twoLevelPMF` on the low-cost block `m.1 < N`. -/
lemma toReal_twoLevelPMF_of_lt {N M L : ℕ} (hN : 0 < N) (hNM : N < M) (hL : 1 ≤ L)
    {D : ℝ} (hD₁ : 1 ≤ D) (hD₂ : D ≤ 1 + (L : ℝ)⁻¹) {m : Fin M} (hm : m.1 < N) :
    (twoLevelPMF N M L hN hNM hL D hD₁ hD₂ m).toReal = twoLevelLowProb N L D := by
  rw [toReal_twoLevelPMF_apply]; simp [hm]

/-- Real-valued evaluation of `twoLevelPMF` on the high-cost block `N ≤ m.1`. -/
lemma toReal_twoLevelPMF_of_le {N M L : ℕ} (hN : 0 < N) (hNM : N < M) (hL : 1 ≤ L)
    {D : ℝ} (hD₁ : 1 ≤ D) (hD₂ : D ≤ 1 + (L : ℝ)⁻¹) {m : Fin M} (hm : N ≤ m.1) :
    (twoLevelPMF N M L hN hNM hL D hD₁ hD₂ m).toReal = twoLevelHighProb N M L D := by
  rw [toReal_twoLevelPMF_apply]; simp [not_lt.2 hm]

private lemma sum_twoLevelPMF_comp {N M L : ℕ} (hN : 0 < N) (hNM : N < M) (hL : 1 ≤ L)
    {D : ℝ} (hD₁ : 1 ≤ D) (hD₂ : D ≤ 1 + (L : ℝ)⁻¹) (f : ℝ → ℝ) :
    ∑ m : Fin M, f (twoLevelPMF N M L hN hNM hL D hD₁ hD₂ m).toReal =
      (N : ℝ) * f (twoLevelLowProb N L D) +
        ((M - N : ℕ) : ℝ) * f (twoLevelHighProb N M L D) := by
  have hcongr : ∑ m : Fin M, f (twoLevelPMF N M L hN hNM hL D hD₁ hD₂ m).toReal =
      ∑ m : Fin M,
        (if m.1 < N then f (twoLevelLowProb N L D) else f (twoLevelHighProb N M L D)) :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [toReal_twoLevelPMF_apply]
      split_ifs <;> rfl
  rw [hcongr, sum_ite_lt_eq hNM.le]

/-- `twoLevelPMF` achieves exact normalized two-level download cost $D$. -/
@[simp]
theorem twoLevelNormalizedCost_twoLevelPMF (N M L : ℕ) (hN : 0 < N) (hNM : N < M) (hL : 1 ≤ L)
    (D : ℝ) (hD₁ : 1 ≤ D) (hD₂ : D ≤ 1 + (L : ℝ)⁻¹) :
    twoLevelNormalizedCost N L (twoLevelPMF N M L hN hNM hL D hD₁ hD₂) = D := by
  have hLne : (L : ℝ) ≠ 0 := by positivity
  have hMN : 0 < M - N := by omega
  have hMNne : ((M - N : ℕ) : ℝ) ≠ 0 := by positivity
  rw [twoLevelNormalizedCost_eq_one_add hL]
  have hsum : ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ N ≤ m.1),
      (twoLevelPMF N M L hN hNM hL D hD₁ hD₂ m).toReal =
      ∑ _m ∈ Finset.univ.filter (fun m : Fin M ↦ N ≤ m.1), twoLevelHighProb N M L D :=
    Finset.sum_congr rfl fun m hm ↦
      toReal_twoLevelPMF_of_le hN hNM hL hD₁ hD₂ (Finset.mem_filter.1 hm).2
  rw [hsum, Finset.sum_const, card_filter_ge_eq hNM.le, nsmul_eq_mul, twoLevelHighProb_def,
    mul_div_cancel₀ _ hMNne, inv_mul_cancel_left₀ hLne]
  ring

/-- At $D = D_{\mathrm{unif}}$, `twoLevelPMF` coincides with the uniform distribution on `Fin M`. -/
theorem twoLevelPMF_twoLevelUnifCost {N M L : ℕ} (hN : 0 < N) (hNM : N < M) (hL : 1 ≤ L)
    (hD₁ : 1 ≤ twoLevelUnifCost N M L) (hD₂ : twoLevelUnifCost N M L ≤ 1 + (L : ℝ)⁻¹) :
    twoLevelPMF N M L hN hNM hL (twoLevelUnifCost N M L) hD₁ hD₂ =
      uniformFinPMF M (hN.trans hNM) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hN.trans hNM
  ext m
  rw [twoLevelPMF_apply, uniformFinPMF_apply, twoLevelLowProb_twoLevelUnifCost hN hNM hL,
    twoLevelHighProb_twoLevelUnifCost hN hNM hL, ite_self, ENNReal.ofReal_inv_of_pos hMpos,
    ENNReal.ofReal_natCast]

/-! ### Lagrangians, partial derivatives, and interior multipliers for finite Rényi orders -/

/-- Reduced convex Lagrangian $\sum_m p_m^\alpha + \lambda (\frac{1}{L} \sum_m p_m d_m - D) +
\nu (\sum_m p_m - 1)$ for finite Rényi order $\alpha > 1$. -/
def lagrangianAlphaGtOne (L : ℕ) {M : ℕ} (α D : ℝ) (d p : Fin M → ℝ) (lam ν : ℝ) : ℝ :=
  (∑ m : Fin M, p m ^ α) + lam * ((L : ℝ)⁻¹ * (∑ m : Fin M, p m * d m) - D) +
    ν * ((∑ m : Fin M, p m) - 1)

/-- Definitional unfolding of `lagrangianAlphaGtOne`. -/
lemma lagrangianAlphaGtOne_def (L : ℕ) {M : ℕ} (α D : ℝ) (d p : Fin M → ℝ) (lam ν : ℝ) :
    lagrangianAlphaGtOne L α D d p lam ν =
      (∑ m : Fin M, p m ^ α) + lam * ((L : ℝ)⁻¹ * (∑ m : Fin M, p m * d m) - D) +
        ν * ((∑ m : Fin M, p m) - 1) := by rfl

/-- Reduced convex Lagrangian $-\sum_m p_m^\alpha + \lambda (\frac{1}{L} \sum_m p_m d_m - D) +
\nu (\sum_m p_m - 1)$ for finite Rényi order $0 < \alpha < 1$. -/
def lagrangianAlphaLtOne (L : ℕ) {M : ℕ} (α D : ℝ) (d p : Fin M → ℝ) (lam ν : ℝ) : ℝ :=
  -(∑ m : Fin M, p m ^ α) + lam * ((L : ℝ)⁻¹ * (∑ m : Fin M, p m * d m) - D) +
    ν * ((∑ m : Fin M, p m) - 1)

/-- Definitional unfolding of `lagrangianAlphaLtOne`. -/
lemma lagrangianAlphaLtOne_def (L : ℕ) {M : ℕ} (α D : ℝ) (d p : Fin M → ℝ) (lam ν : ℝ) :
    lagrangianAlphaLtOne L α D d p lam ν =
      -(∑ m : Fin M, p m ^ α) + lam * ((L : ℝ)⁻¹ * (∑ m : Fin M, p m * d m) - D) +
        ν * ((∑ m : Fin M, p m) - 1) := by rfl

/-- Kullback–Leibler Lagrangian $\sum_m p_m \log p_m + \lambda (\frac{1}{L} \sum_m p_m d_m - D) +
\nu (\sum_m p_m - 1)$ at Rényi order $\alpha = 1$. -/
def lagrangianKL (L : ℕ) {M : ℕ} (D : ℝ) (d p : Fin M → ℝ) (lam ν : ℝ) : ℝ :=
  (∑ m : Fin M, p m * Real.log (p m)) + lam * ((L : ℝ)⁻¹ * (∑ m : Fin M, p m * d m) - D) +
    ν * ((∑ m : Fin M, p m) - 1)

/-- Definitional unfolding of `lagrangianKL`. -/
lemma lagrangianKL_def (L : ℕ) {M : ℕ} (D : ℝ) (d p : Fin M → ℝ) (lam ν : ℝ) :
    lagrangianKL L D d p lam ν =
      (∑ m : Fin M, p m * Real.log (p m)) + lam * ((L : ℝ)⁻¹ * (∑ m : Fin M, p m * d m) - D) +
        ν * ((∑ m : Fin M, p m) - 1) := by rfl

private lemma hasDerivAt_sum_update {M : ℕ} (g : Fin M → ℝ → ℝ) (p : Fin M → ℝ) (m : Fin M)
    {f' : ℝ} (hg : HasDerivAt (g m) f' (p m)) :
    HasDerivAt (fun x : ℝ ↦ ∑ i : Fin M, g i (Function.update p m x i)) f' (p m) := by
  have heq : (fun x : ℝ ↦ ∑ i : Fin M, g i (Function.update p m x i)) =
      fun x : ℝ ↦ g m x + ∑ i ∈ Finset.univ.erase m, g i (p i) := by
    funext x
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ g i (Function.update p m x i))
      (Finset.mem_univ m), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [heq]
  exact hg.add_const _

private lemma hasDerivAt_constraint_part (L : ℕ) {M : ℕ} (D : ℝ) (d p : Fin M → ℝ) (lam ν : ℝ)
    (m : Fin M) :
    HasDerivAt
      (fun x : ℝ ↦ lam * ((L : ℝ)⁻¹ * (∑ i : Fin M, Function.update p m x i * d i) - D) +
        ν * ((∑ i : Fin M, Function.update p m x i) - 1))
      ((L : ℝ)⁻¹ * lam * d m + ν) (p m) := by
  have hd : HasDerivAt (fun x : ℝ ↦ ∑ i : Fin M, Function.update p m x i * d i) (d m) (p m) :=
    hasDerivAt_sum_update (fun i y ↦ y * d i) p m (by simpa using (hasDerivAt_id (p m)).mul_const _)
  have hp1 : HasDerivAt (fun x : ℝ ↦ ∑ i : Fin M, Function.update p m x i) 1 (p m) :=
    hasDerivAt_sum_update (fun _ y ↦ y) p m (hasDerivAt_id (p m))
  have h1 := ((hd.const_mul (L : ℝ)⁻¹).sub_const D).const_mul lam
  have h2 := (hp1.sub_const 1).const_mul ν
  convert h1.add h2 using 1
  ring

/-- Partial derivative $\frac{\partial \mathfrak{L}}{\partial p_m} = \alpha p_m^{\alpha - 1} +
\frac{1}{L} \lambda d_m + \nu$ of `lagrangianAlphaGtOne` at $p_m > 0$. -/
theorem hasDerivAt_lagrangianAlphaGtOne (L : ℕ) {M : ℕ} (α D : ℝ) (d p : Fin M → ℝ) (lam ν : ℝ)
    (m : Fin M) (hp : 0 < p m) :
    HasDerivAt (fun x ↦ lagrangianAlphaGtOne L α D d (Function.update p m x) lam ν)
      (α * p m ^ (α - 1) + (L : ℝ)⁻¹ * lam * d m + ν) (p m) := by
  have hobj : HasDerivAt (fun x : ℝ ↦ ∑ i : Fin M, Function.update p m x i ^ α)
      (α * p m ^ (α - 1)) (p m) :=
    hasDerivAt_sum_update (fun _ y ↦ y ^ α) p m (Real.hasDerivAt_rpow_const (Or.inl hp.ne'))
  have hsum := hobj.add (hasDerivAt_constraint_part L D d p lam ν m)
  have hfun : (fun x ↦ lagrangianAlphaGtOne L α D d (Function.update p m x) lam ν) =
      (fun x ↦ ∑ i : Fin M, Function.update p m x i ^ α) +
        fun x ↦ lam * ((L : ℝ)⁻¹ * (∑ i : Fin M, Function.update p m x i * d i) - D) +
          ν * ((∑ i : Fin M, Function.update p m x i) - 1) := by
    funext x; simp [lagrangianAlphaGtOne_def]; ring
  rw [hfun, add_assoc]
  exact hsum

/-- Partial derivative $\frac{\partial \mathfrak{L}}{\partial p_m} = -\alpha p_m^{\alpha - 1} +
\frac{1}{L} \lambda d_m + \nu$ of `lagrangianAlphaLtOne` at $p_m > 0$. -/
theorem hasDerivAt_lagrangianAlphaLtOne (L : ℕ) {M : ℕ} (α D : ℝ) (d p : Fin M → ℝ) (lam ν : ℝ)
    (m : Fin M) (hp : 0 < p m) :
    HasDerivAt (fun x ↦ lagrangianAlphaLtOne L α D d (Function.update p m x) lam ν)
      (-α * p m ^ (α - 1) + (L : ℝ)⁻¹ * lam * d m + ν) (p m) := by
  have hobj : HasDerivAt (fun x : ℝ ↦ -(∑ i : Fin M, Function.update p m x i ^ α))
      (-(α * p m ^ (α - 1))) (p m) :=
    (hasDerivAt_sum_update (fun _ y ↦ y ^ α) p m (Real.hasDerivAt_rpow_const (Or.inl hp.ne'))).neg
  have hsum := hobj.add (hasDerivAt_constraint_part L D d p lam ν m)
  have hfun : (fun x ↦ lagrangianAlphaLtOne L α D d (Function.update p m x) lam ν) =
      (fun x ↦ -(∑ i : Fin M, Function.update p m x i ^ α)) +
        fun x ↦ lam * ((L : ℝ)⁻¹ * (∑ i : Fin M, Function.update p m x i * d i) - D) +
          ν * ((∑ i : Fin M, Function.update p m x i) - 1) := by
    funext x; simp [lagrangianAlphaLtOne_def]; ring
  have hder : -α * p m ^ (α - 1) + (L : ℝ)⁻¹ * lam * d m + ν =
      -(α * p m ^ (α - 1)) + ((L : ℝ)⁻¹ * lam * d m + ν) := by ring
  rw [hfun, hder]
  exact hsum

/-- Partial derivative $\frac{\partial \mathfrak{L}}{\partial p_m} = \log p_m + 1 +
\frac{1}{L} \lambda d_m + \nu$ of `lagrangianKL` at $p_m > 0$. -/
theorem hasDerivAt_lagrangianKL (L : ℕ) {M : ℕ} (D : ℝ) (d p : Fin M → ℝ) (lam ν : ℝ)
    (m : Fin M) (hp : 0 < p m) :
    HasDerivAt (fun x ↦ lagrangianKL L D d (Function.update p m x) lam ν)
      (Real.log (p m) + 1 + (L : ℝ)⁻¹ * lam * d m + ν) (p m) := by
  have hobj : HasDerivAt (fun x : ℝ ↦ ∑ i : Fin M,
      Function.update p m x i * Real.log (Function.update p m x i)) (Real.log (p m) + 1) (p m) :=
    hasDerivAt_sum_update (fun _ y ↦ y * Real.log y) p m (Real.hasDerivAt_mul_log hp.ne')
  have hsum := hobj.add (hasDerivAt_constraint_part L D d p lam ν m)
  have hfun : (fun x ↦ lagrangianKL L D d (Function.update p m x) lam ν) =
      (fun x ↦ ∑ i : Fin M, Function.update p m x i * Real.log (Function.update p m x i)) +
        fun x ↦ lam * ((L : ℝ)⁻¹ * (∑ i : Fin M, Function.update p m x i * d i) - D) +
          ν * ((∑ i : Fin M, Function.update p m x i) - 1) := by
    funext x; simp [lagrangianKL_def]; ring
  rw [hfun, add_assoc]
  exact hsum

private lemma toReal_twoLevelPMF_pos {N M L : ℕ} (hN : 0 < N) (hNM : N < M) (hL : 1 ≤ L)
    {D : ℝ} (hD₁ : 1 < D) (hD₂ : D < 1 + (L : ℝ)⁻¹) (m : Fin M) :
    0 < (twoLevelPMF N M L hN hNM hL D hD₁.le hD₂.le m).toReal := by
  rw [toReal_twoLevelPMF_apply]
  split_ifs
  · exact twoLevelLowProb_pos hN hL hD₂
  · exact twoLevelHighProb_pos hNM hL hD₁

/-- Explicit interior Lagrange multipliers $(\lambda, \nu)$ for $\alpha > 1$ and
$1 < D < 1 + L^{-1}$ making every coordinate derivative of `lagrangianAlphaGtOne` vanish at
`twoLevelPMF` and recovering $(p_m)_{m \in \mathrm{Fin}\,M}$ via the closed-form stationary root
$\{-\alpha^{-1} (\frac{1}{L} \lambda d_m + \nu)\}^{1 / (\alpha - 1)}$. -/
theorem stationary_lagrangianAlphaGtOne_twoLevelPMF {N M L : ℕ} (hN : 0 < N) (hNM : N < M)
    (hL : 1 ≤ L) {α D : ℝ} (hα : 1 < α) (hD₁ : 1 < D) (hD₂ : D < 1 + (L : ℝ)⁻¹) :
    let p : Fin M → ℝ := fun m ↦ (twoLevelPMF N M L hN hNM hL D hD₁.le hD₂.le m).toReal
    let lam : ℝ := (L : ℝ) * α *
      (twoLevelLowProb N L D ^ (α - 1) - twoLevelHighProb N M L D ^ (α - 1))
    let ν : ℝ := -α * twoLevelLowProb N L D ^ (α - 1) - lam
    ∀ m : Fin M,
      HasDerivAt
        (fun x ↦ lagrangianAlphaGtOne L α D (twoLevelCost N L) (Function.update p m x) lam ν)
        0 (p m) ∧
      (-α⁻¹ * ((L : ℝ)⁻¹ * lam * twoLevelCost N L m + ν)) ^ ((α - 1)⁻¹) = p m := by
  intro p lam ν m
  have hLne : (L : ℝ) ≠ 0 := by positivity
  have hαne : α ≠ 0 := by linarith
  have hα1ne : α - 1 ≠ 0 := by linarith
  have hp_pos : 0 < p m := toReal_twoLevelPMF_pos hN hNM hL hD₁ hD₂ m
  have hlin : (L : ℝ)⁻¹ * lam * twoLevelCost N L m + ν = -α * p m ^ (α - 1) := by
    dsimp [p]; rw [toReal_twoLevelPMF_apply, twoLevelCost_apply]
    split_ifs <;> · dsimp [ν, lam]; field_simp [hLne]; ring
  refine ⟨?_, ?_⟩
  · convert hasDerivAt_lagrangianAlphaGtOne L α D (twoLevelCost N L) p lam ν m hp_pos using 1
    linarith
  · rw [hlin]
    have hmul : -α⁻¹ * (-α * p m ^ (α - 1)) = p m ^ (α - 1) := by field_simp [hαne]
    rw [hmul, ← Real.rpow_mul hp_pos.le, mul_inv_cancel₀ hα1ne, Real.rpow_one]

/-- Explicit interior Lagrange multipliers $(\lambda, \nu)$ for $0 < \alpha < 1$ and
$1 < D < 1 + L^{-1}$ making every coordinate derivative of `lagrangianAlphaLtOne` vanish at
`twoLevelPMF` and recovering $(p_m)_{m \in \mathrm{Fin}\,M}$ via the closed-form stationary root
$\{\alpha^{-1} (\frac{1}{L} \lambda d_m + \nu)\}^{1 / (\alpha - 1)}$. -/
theorem stationary_lagrangianAlphaLtOne_twoLevelPMF {N M L : ℕ} (hN : 0 < N) (hNM : N < M)
    (hL : 1 ≤ L) {α D : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hD₁ : 1 < D)
    (hD₂ : D < 1 + (L : ℝ)⁻¹) :
    let p : Fin M → ℝ := fun m ↦ (twoLevelPMF N M L hN hNM hL D hD₁.le hD₂.le m).toReal
    let lam : ℝ := (L : ℝ) * α *
      (twoLevelHighProb N M L D ^ (α - 1) - twoLevelLowProb N L D ^ (α - 1))
    let ν : ℝ := α * twoLevelLowProb N L D ^ (α - 1) - lam
    ∀ m : Fin M,
      HasDerivAt
        (fun x ↦ lagrangianAlphaLtOne L α D (twoLevelCost N L) (Function.update p m x) lam ν)
        0 (p m) ∧
      (α⁻¹ * ((L : ℝ)⁻¹ * lam * twoLevelCost N L m + ν)) ^ ((α - 1)⁻¹) = p m := by
  intro p lam ν m
  have hLne : (L : ℝ) ≠ 0 := by positivity
  have hαne : α ≠ 0 := hα₀.ne'
  have hα1ne : α - 1 ≠ 0 := by linarith
  have hp_pos : 0 < p m := toReal_twoLevelPMF_pos hN hNM hL hD₁ hD₂ m
  have hlin : (L : ℝ)⁻¹ * lam * twoLevelCost N L m + ν = α * p m ^ (α - 1) := by
    dsimp [p]; rw [toReal_twoLevelPMF_apply, twoLevelCost_apply]
    split_ifs <;> · dsimp [ν, lam]; field_simp [hLne]; ring
  refine ⟨?_, ?_⟩
  · convert hasDerivAt_lagrangianAlphaLtOne L α D (twoLevelCost N L) p lam ν m hp_pos using 1
    linarith
  · rw [hlin, inv_mul_cancel_left₀ hαne, ← Real.rpow_mul hp_pos.le, mul_inv_cancel₀ hα1ne,
      Real.rpow_one]

/-- Explicit interior Lagrange multipliers $(\lambda, \nu)$ at $\alpha = 1$ and
$1 < D < 1 + L^{-1}$ making every coordinate derivative of `lagrangianKL` vanish at `twoLevelPMF`
and recovering $(p_m)_{m \in \mathrm{Fin}\,M}$ via $\exp(\frac{1}{L} \lambda d_m + \nu + 1)^{-1}$.
-/
theorem stationary_lagrangianKL_twoLevelPMF {N M L : ℕ} (hN : 0 < N) (hNM : N < M) (hL : 1 ≤ L)
    {D : ℝ} (hD₁ : 1 < D) (hD₂ : D < 1 + (L : ℝ)⁻¹) :
    let p : Fin M → ℝ := fun m ↦ (twoLevelPMF N M L hN hNM hL D hD₁.le hD₂.le m).toReal
    let lam : ℝ := (L : ℝ) *
      (Real.log (twoLevelLowProb N L D) - Real.log (twoLevelHighProb N M L D))
    let ν : ℝ := -Real.log (twoLevelLowProb N L D) - 1 - lam
    ∀ m : Fin M,
      HasDerivAt
        (fun x ↦ lagrangianKL L D (twoLevelCost N L) (Function.update p m x) lam ν) 0 (p m) ∧
      (Real.exp ((L : ℝ)⁻¹ * lam * twoLevelCost N L m + ν + 1))⁻¹ = p m := by
  intro p lam ν m
  have hLne : (L : ℝ) ≠ 0 := by positivity
  have hp_pos : 0 < p m := toReal_twoLevelPMF_pos hN hNM hL hD₁ hD₂ m
  have hlin : (L : ℝ)⁻¹ * lam * twoLevelCost N L m + ν + 1 = -Real.log (p m) := by
    dsimp [p]; rw [toReal_twoLevelPMF_apply, twoLevelCost_apply]
    split_ifs <;> · dsimp [ν, lam]; field_simp [hLne]; ring
  refine ⟨?_, ?_⟩
  · convert hasDerivAt_lagrangianKL L D (twoLevelCost N L) p lam ν m hp_pos using 1
    linarith
  · rw [hlin, Real.exp_neg, inv_inv, Real.exp_log hp_pos]

/-! ### Global optimality, strict uniqueness, and closed forms for finite Rényi orders -/

private lemma sum_strictConvexOn_ge_iff {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f) {x : ι → ℝ} (hx : ∀ i ∈ S, 0 ≤ x i) :
    (S.card : ℝ) * f ((∑ i ∈ S, x i) / (S.card : ℝ)) ≤ ∑ i ∈ S, f (x i) ∧
      ((S.card : ℝ) * f ((∑ i ∈ S, x i) / (S.card : ℝ)) = ∑ i ∈ S, f (x i) ↔
        ∀ i ∈ S, x i = (∑ j ∈ S, x j) / (S.card : ℝ)) := by
  have hc_pos : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
  have hc_ne : (S.card : ℝ) ≠ 0 := hc_pos.ne'
  let w : ι → ℝ := fun _ ↦ (S.card : ℝ)⁻¹
  have hw_pos : ∀ i ∈ S, 0 < w i := fun _ _ ↦ inv_pos.2 hc_pos
  have hw_nn : ∀ i ∈ S, 0 ≤ w i := fun i hi ↦ (hw_pos i hi).le
  have hw_sum : ∑ i ∈ S, w i = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc_ne]
  have hw_x : ∑ i ∈ S, w i • x i = (∑ i ∈ S, x i) / (S.card : ℝ) := by
    simp [w, smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul]
  have hw_f : ∑ i ∈ S, w i • f (x i) = (S.card : ℝ)⁻¹ * ∑ i ∈ S, f (x i) := by
    simp [w, smul_eq_mul, ← Finset.mul_sum]
  constructor
  · have hj := hf.convexOn.map_sum_le hw_nn hw_sum hx
    rw [hw_x, hw_f] at hj
    calc (S.card : ℝ) * f ((∑ i ∈ S, x i) / (S.card : ℝ))
        ≤ (S.card : ℝ) * ((S.card : ℝ)⁻¹ * ∑ i ∈ S, f (x i)) :=
          mul_le_mul_of_nonneg_left hj hc_pos.le
      _ = ∑ i ∈ S, f (x i) := mul_inv_cancel_left₀ hc_ne _
  · have heq := hf.map_sum_eq_iff hw_pos hw_sum hx
    rw [hw_x, hw_f] at heq
    rw [← heq]
    constructor
    · intro h
      calc f ((∑ i ∈ S, x i) / (S.card : ℝ))
          = (S.card : ℝ)⁻¹ * ((S.card : ℝ) * f ((∑ i ∈ S, x i) / (S.card : ℝ))) := by
            rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
        _ = (S.card : ℝ)⁻¹ * ∑ i ∈ S, f (x i) := by rw [h]
    · intro h
      rw [h, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]

private lemma sum_twoLevel_strictConvexOn_le_iff {N M L : ℕ} (hN : 0 < N) (hNM : N < M)
    (hL : 1 ≤ L) {D : ℝ} (hD₁ : 1 ≤ D) (hD₂ : D ≤ 1 + (L : ℝ)⁻¹)
    {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f) {p : PMF (Fin M)}
    (hpD : twoLevelNormalizedCost N L p = D) :
    let pStar := twoLevelPMF N M L hN hNM hL D hD₁ hD₂
    (∑ m : Fin M, f (pStar m).toReal ≤ ∑ m : Fin M, f (p m).toReal) ∧
      (∑ m : Fin M, f (pStar m).toReal = ∑ m : Fin M, f (p m).toReal ↔ p = pStar) := by
  intro pStar
  let B₁ : Finset (Fin M) := Finset.univ.filter (fun m : Fin M ↦ m.1 < N)
  let B₂ : Finset (Fin M) := Finset.univ.filter (fun m : Fin M ↦ N ≤ m.1)
  have hB₁_card : B₁.card = N := card_filter_lt_eq hNM.le
  have hB₂_card : B₂.card = M - N := card_filter_ge_eq hNM.le
  have hB₁_ne : B₁.Nonempty := Finset.card_pos.1 (by omega)
  have hB₂_ne : B₂.Nonempty := Finset.card_pos.1 (by omega)
  have hsplit : ∀ g : Fin M → ℝ, ∑ m : Fin M, g m = (∑ m ∈ B₁, g m) + ∑ m ∈ B₂, g m := fun g ↦ by
    have h := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin M)))
      (p := fun m : Fin M ↦ m.1 < N) (f := g)).symm
    have hneg : Finset.univ.filter (fun m : Fin M ↦ ¬ m.1 < N) = B₂ := by ext m; simp [B₂]
    rwa [hneg] at h
  have havg₁ : (∑ m ∈ B₁, (p m).toReal) / (B₁.card : ℝ) = twoLevelLowProb N L D := by
    rw [sum_low_eq_of_twoLevelNormalizedCost_eq hL hpD, hB₁_card, twoLevelLowProb_def]
  have havg₂ : (∑ m ∈ B₂, (p m).toReal) / (B₂.card : ℝ) = twoLevelHighProb N M L D := by
    rw [sum_high_eq_of_twoLevelNormalizedCost_eq hL hpD, hB₂_card, twoLevelHighProb_def]
  have hpStar₁ : ∑ m ∈ B₁, f (pStar m).toReal = (B₁.card : ℝ) * f (twoLevelLowProb N L D) := by
    have hc : ∑ m ∈ B₁, f (pStar m).toReal = ∑ _m ∈ B₁, f (twoLevelLowProb N L D) :=
      Finset.sum_congr rfl fun m hm ↦ by
        rw [toReal_twoLevelPMF_of_lt hN hNM hL hD₁ hD₂ (Finset.mem_filter.1 hm).2]
    rw [hc, Finset.sum_const, nsmul_eq_mul]
  have hpStar₂ : ∑ m ∈ B₂, f (pStar m).toReal = (B₂.card : ℝ) * f (twoLevelHighProb N M L D) := by
    have hc : ∑ m ∈ B₂, f (pStar m).toReal = ∑ _m ∈ B₂, f (twoLevelHighProb N M L D) :=
      Finset.sum_congr rfl fun m hm ↦ by
        rw [toReal_twoLevelPMF_of_le hN hNM hL hD₁ hD₂ (Finset.mem_filter.1 hm).2]
    rw [hc, Finset.sum_const, nsmul_eq_mul]
  obtain ⟨hle₁, heq₁⟩ := sum_strictConvexOn_ge_iff B₁ hB₁_ne hf (fun _ _ ↦ ENNReal.toReal_nonneg)
  obtain ⟨hle₂, heq₂⟩ := sum_strictConvexOn_ge_iff B₂ hB₂_ne hf (fun _ _ ↦ ENNReal.toReal_nonneg)
  rw [havg₁, ← hpStar₁] at hle₁ heq₁
  rw [havg₂, ← hpStar₂] at hle₂ heq₂
  rw [hsplit (fun m ↦ f (pStar m).toReal), hsplit (fun m ↦ f (p m).toReal)]
  refine ⟨add_le_add hle₁ hle₂, ?_⟩
  constructor
  · intro hsum_eq
    have h₁ : ∑ m ∈ B₁, f (pStar m).toReal = ∑ m ∈ B₁, f (p m).toReal := by linarith
    have h₂ : ∑ m ∈ B₂, f (pStar m).toReal = ∑ m ∈ B₂, f (p m).toReal := by linarith
    have hall₁ := heq₁.1 h₁
    have hall₂ := heq₂.1 h₂
    ext m
    rw [← ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top m) (pStar.apply_ne_top m),
      toReal_twoLevelPMF_apply]
    by_cases hm : m.1 < N
    · simp [hm, hall₁ m (Finset.mem_filter.2 ⟨Finset.mem_univ m, hm⟩)]
    · simp [hm, hall₂ m (Finset.mem_filter.2 ⟨Finset.mem_univ m, not_lt.1 hm⟩)]
  · rintro rfl
    rfl

private lemma strictConvexOn_neg_rpow {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    StrictConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ -x ^ α) := by
  have hc := Real.strictConcaveOn_rpow hα₀ hα₁
  refine ⟨hc.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h := hc.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  linarith

private lemma sum_rpow_pos_of_pmf {M : ℕ} (p : PMF (Fin M)) (α : ℝ) :
    0 < ∑ m : Fin M, (p m).toReal ^ α := by
  obtain ⟨a, ha⟩ := p.support_nonempty
  exact (Real.rpow_pos_of_pos (ENNReal.toReal_pos ((p.mem_support_iff a).1 ha) (p.apply_ne_top a))
    α).trans_le (Finset.single_le_sum (fun m _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg α)
      (Finset.mem_univ a))

/-- Global optimality and strict uniqueness of `twoLevelPMF` for minimizing
`renyiLeakage (ENNReal.ofReal α)` at any finite Rényi order $0 < \alpha < \infty$ with
$\alpha \ne 1$ across all feasible download costs $1 \le D \le 1 + L^{-1}$. -/
theorem renyiLeakage_twoLevelPMF_le_of_ne_one {N M L : ℕ} (hN : 0 < N) (hNM : N < M)
    (hL : 1 ≤ L) {D : ℝ} (hD₁ : 1 ≤ D) (hD₂ : D ≤ 1 + (L : ℝ)⁻¹) {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≠ 1) {p : PMF (Fin M)} (hpD : twoLevelNormalizedCost N L p = D) :
    let pStar := twoLevelPMF N M L hN hNM hL D hD₁ hD₂
    let U := uniformFinPMF M (hN.trans hNM)
    renyiLeakage (ENNReal.ofReal α) pStar U ≤ renyiLeakage (ENNReal.ofReal α) p U ∧
      (renyiLeakage (ENNReal.ofReal α) p U = renyiLeakage (ENNReal.ofReal α) pStar U ↔
        p = pStar) := by
  intro pStar U
  have hM : 0 < M := hN.trans hNM
  rw [renyiLeakage_uniform_ofReal_eq hM hα₀ hα₁ pStar,
    renyiLeakage_uniform_ofReal_eq hM hα₀ hα₁ p]
  have hposStar : 0 < ∑ m : Fin M, (pStar m).toReal ^ α := sum_rpow_pos_of_pmf pStar α
  have hposP : 0 < ∑ m : Fin M, (p m).toReal ^ α := sum_rpow_pos_of_pmf p α
  rcases lt_or_gt_of_ne hα₁ with hlt | hgt
  · obtain ⟨hle, heq⟩ := sum_twoLevel_strictConvexOn_le_iff hN hNM hL hD₁ hD₂
      (strictConvexOn_neg_rpow hα₀ hlt) hpD
    simp only [Finset.sum_neg_distrib, neg_le_neg_iff, neg_inj] at hle heq
    have hinv_neg : (α - 1)⁻¹ < 0 := inv_lt_zero.2 (by linarith)
    have hlog_le : Real.log (∑ m : Fin M, (p m).toReal ^ α) ≤
        Real.log (∑ m : Fin M, (pStar m).toReal ^ α) := Real.log_le_log hposP hle
    have hmul_le := mul_le_mul_of_nonpos_left hlog_le hinv_neg.le
    refine ⟨by linarith, ?_⟩
    constructor
    · intro hEq
      have hmul_eq : (α - 1)⁻¹ * Real.log (∑ m : Fin M, (p m).toReal ^ α) =
          (α - 1)⁻¹ * Real.log (∑ m : Fin M, (pStar m).toReal ^ α) := by linarith
      have hlog_eq := mul_left_cancel₀ hinv_neg.ne hmul_eq
      have hsum_eq : ∑ m : Fin M, (pStar m).toReal ^ α = ∑ m : Fin M, (p m).toReal ^ α :=
        (Real.log_injOn_pos hposP hposStar hlog_eq).symm
      exact heq.1 hsum_eq
    · rintro rfl; rfl
  · obtain ⟨hle, heq⟩ := sum_twoLevel_strictConvexOn_le_iff hN hNM hL hD₁ hD₂
      (strictConvexOn_rpow hgt) hpD
    have hinv_pos : 0 < (α - 1)⁻¹ := inv_pos.2 (by linarith)
    have hlog_le : Real.log (∑ m : Fin M, (pStar m).toReal ^ α) ≤
        Real.log (∑ m : Fin M, (p m).toReal ^ α) := Real.log_le_log hposStar hle
    have hmul_le := mul_le_mul_of_nonneg_left hlog_le hinv_pos.le
    refine ⟨by linarith, ?_⟩
    constructor
    · intro hEq
      have hmul_eq : (α - 1)⁻¹ * Real.log (∑ m : Fin M, (p m).toReal ^ α) =
          (α - 1)⁻¹ * Real.log (∑ m : Fin M, (pStar m).toReal ^ α) := by linarith
      have hlog_eq := mul_left_cancel₀ hinv_pos.ne' hmul_eq
      have hsum_eq : ∑ m : Fin M, (pStar m).toReal ^ α = ∑ m : Fin M, (p m).toReal ^ α :=
        (Real.log_injOn_pos hposP hposStar hlog_eq).symm
      exact heq.1 hsum_eq
    · rintro rfl; rfl

/-- Global optimality of `twoLevelPMF` for minimizing Kullback–Leibler leakage `renyiLeakage 1`
across all feasible download costs $1 \le D \le 1 + L^{-1}$. -/
theorem renyiLeakage_twoLevelPMF_le_one {N M L : ℕ} (hN : 0 < N) (hNM : N < M) (hL : 1 ≤ L)
    {D : ℝ} (hD₁ : 1 ≤ D) (hD₂ : D ≤ 1 + (L : ℝ)⁻¹) {p : PMF (Fin M)}
    (hpD : twoLevelNormalizedCost N L p = D) :
    renyiLeakage 1 (twoLevelPMF N M L hN hNM hL D hD₁ hD₂) (uniformFinPMF M (hN.trans hNM)) ≤
      renyiLeakage 1 p (uniformFinPMF M (hN.trans hNM)) := by
  have hM : 0 < M := hN.trans hNM
  rw [renyiLeakage_uniform_one_eq hM, renyiLeakage_uniform_one_eq hM]
  have hle :=
    (sum_twoLevel_strictConvexOn_le_iff hN hNM hL hD₁ hD₂ Real.strictConvexOn_mul_log hpD).1
  linarith

/-- Strict uniqueness of `twoLevelPMF` among Kullback–Leibler leakage minimizers at $\alpha = 1$
across all feasible download costs $1 \le D \le 1 + L^{-1}$. -/
theorem renyiLeakage_eq_twoLevelPMF_one_iff {N M L : ℕ} (hN : 0 < N) (hNM : N < M) (hL : 1 ≤ L)
    {D : ℝ} (hD₁ : 1 ≤ D) (hD₂ : D ≤ 1 + (L : ℝ)⁻¹) {p : PMF (Fin M)}
    (hpD : twoLevelNormalizedCost N L p = D) :
    renyiLeakage 1 p (uniformFinPMF M (hN.trans hNM)) =
      renyiLeakage 1 (twoLevelPMF N M L hN hNM hL D hD₁ hD₂) (uniformFinPMF M (hN.trans hNM)) ↔
      p = twoLevelPMF N M L hN hNM hL D hD₁ hD₂ := by
  have hM : 0 < M := hN.trans hNM
  rw [renyiLeakage_uniform_one_eq hM, renyiLeakage_uniform_one_eq hM]
  obtain ⟨_, heq⟩ :=
    sum_twoLevel_strictConvexOn_le_iff hN hNM hL hD₁ hD₂ Real.strictConvexOn_mul_log hpD
  constructor
  · intro h; exact heq.1 (by linarith)
  · rintro rfl; rfl

/-- Unified global optimality of `twoLevelPMF` for minimizing `renyiLeakage (ENNReal.ofReal α)`
across all finite orders $0 < \alpha < \infty$ (including $\alpha = 1$) and all feasible download
costs $1 \le D \le 1 + L^{-1}$. -/
theorem renyiLeakage_twoLevelPMF_le_ofReal {N M L : ℕ} (hN : 0 < N) (hNM : N < M) (hL : 1 ≤ L)
    {D : ℝ} (hD₁ : 1 ≤ D) (hD₂ : D ≤ 1 + (L : ℝ)⁻¹) {α : ℝ} (hα : 0 < α) {p : PMF (Fin M)}
    (hpD : twoLevelNormalizedCost N L p = D) :
    renyiLeakage (ENNReal.ofReal α) (twoLevelPMF N M L hN hNM hL D hD₁ hD₂)
      (uniformFinPMF M (hN.trans hNM)) ≤
      renyiLeakage (ENNReal.ofReal α) p (uniformFinPMF M (hN.trans hNM)) := by
  rcases eq_or_ne α 1 with rfl | hα₁
  · simpa using renyiLeakage_twoLevelPMF_le_one hN hNM hL hD₁ hD₂ hpD
  · exact (renyiLeakage_twoLevelPMF_le_of_ne_one hN hNM hL hD₁ hD₂ hα hα₁ hpD).1

/-- Unified strict uniqueness characterization: for every finite order $0 < \alpha < \infty$ and
every $p$ with normalized cost $D \in [1, 1 + L^{-1}]$, Rényi leakage equals that of `twoLevelPMF`
if and only if `p = twoLevelPMF`. -/
theorem renyiLeakage_eq_twoLevelPMF_ofReal_iff {N M L : ℕ} (hN : 0 < N) (hNM : N < M)
    (hL : 1 ≤ L) {D : ℝ} (hD₁ : 1 ≤ D) (hD₂ : D ≤ 1 + (L : ℝ)⁻¹) {α : ℝ} (hα : 0 < α)
    {p : PMF (Fin M)} (hpD : twoLevelNormalizedCost N L p = D) :
    renyiLeakage (ENNReal.ofReal α) p (uniformFinPMF M (hN.trans hNM)) =
      renyiLeakage (ENNReal.ofReal α) (twoLevelPMF N M L hN hNM hL D hD₁ hD₂)
        (uniformFinPMF M (hN.trans hNM)) ↔
      p = twoLevelPMF N M L hN hNM hL D hD₁ hD₂ := by
  rcases eq_or_ne α 1 with rfl | hα₁
  · simpa using renyiLeakage_eq_twoLevelPMF_one_iff hN hNM hL hD₁ hD₂ hpD
  · exact (renyiLeakage_twoLevelPMF_le_of_ne_one hN hNM hL hD₁ hD₂ hα hα₁ hpD).2

/-- Strict suboptimality of every feasible distribution $p \ne \mathrm{twoLevelPMF}$ for every
finite Rényi order $0 < \alpha < \infty$. -/
theorem renyiLeakage_twoLevelPMF_lt_ofReal_of_ne {N M L : ℕ} (hN : 0 < N) (hNM : N < M)
    (hL : 1 ≤ L) {D : ℝ} (hD₁ : 1 ≤ D) (hD₂ : D ≤ 1 + (L : ℝ)⁻¹) {α : ℝ} (hα : 0 < α)
    {p : PMF (Fin M)} (hpD : twoLevelNormalizedCost N L p = D)
    (hne : p ≠ twoLevelPMF N M L hN hNM hL D hD₁ hD₂) :
    renyiLeakage (ENNReal.ofReal α) (twoLevelPMF N M L hN hNM hL D hD₁ hD₂)
      (uniformFinPMF M (hN.trans hNM)) <
      renyiLeakage (ENNReal.ofReal α) p (uniformFinPMF M (hN.trans hNM)) :=
  lt_of_le_of_ne (renyiLeakage_twoLevelPMF_le_ofReal hN hNM hL hD₁ hD₂ hα hpD) fun hEq ↦
    hne ((renyiLeakage_eq_twoLevelPMF_ofReal_iff hN hNM hL hD₁ hD₂ hα hpD).1 hEq.symm)

/-- Global maximization of Rényi entropy `(pmfRenyiEntropy (ENNReal.ofReal α) ·).toReal` by
`twoLevelPMF` across all finite orders $0 < \alpha < \infty$ and $1 \le D \le 1 + L^{-1}$. -/
theorem pmfRenyiEntropy_le_twoLevelPMF_ofReal {N M L : ℕ} (hN : 0 < N) (hNM : N < M)
    (hL : 1 ≤ L) {D : ℝ} (hD₁ : 1 ≤ D) (hD₂ : D ≤ 1 + (L : ℝ)⁻¹) {α : ℝ} (hα : 0 < α)
    {p : PMF (Fin M)} (hpD : twoLevelNormalizedCost N L p = D) :
    (pmfRenyiEntropy (ENNReal.ofReal α) p).toReal ≤
      (pmfRenyiEntropy (ENNReal.ofReal α) (twoLevelPMF N M L hN hNM hL D hD₁ hD₂)).toReal := by
  have hM : 0 < M := hN.trans hNM
  have h1 := renyiLeakage_uniform_add_entropy hM (ENNReal.ofReal α) p
  have h2 := renyiLeakage_uniform_add_entropy hM (ENNReal.ofReal α)
    (twoLevelPMF N M L hN hNM hL D hD₁ hD₂)
  have hle := renyiLeakage_twoLevelPMF_le_ofReal hN hNM hL hD₁ hD₂ hα hpD
  linarith

/-- Strict uniqueness of `twoLevelPMF` as the Rényi entropy maximizer for every finite order
$0 < \alpha < \infty$. -/
theorem pmfRenyiEntropy_eq_twoLevelPMF_ofReal_iff {N M L : ℕ} (hN : 0 < N) (hNM : N < M)
    (hL : 1 ≤ L) {D : ℝ} (hD₁ : 1 ≤ D) (hD₂ : D ≤ 1 + (L : ℝ)⁻¹) {α : ℝ} (hα : 0 < α)
    {p : PMF (Fin M)} (hpD : twoLevelNormalizedCost N L p = D) :
    (pmfRenyiEntropy (ENNReal.ofReal α) p).toReal =
      (pmfRenyiEntropy (ENNReal.ofReal α) (twoLevelPMF N M L hN hNM hL D hD₁ hD₂)).toReal ↔
      p = twoLevelPMF N M L hN hNM hL D hD₁ hD₂ := by
  have hM : 0 < M := hN.trans hNM
  have h1 := renyiLeakage_uniform_add_entropy hM (ENNReal.ofReal α) p
  have h2 := renyiLeakage_uniform_add_entropy hM (ENNReal.ofReal α)
    (twoLevelPMF N M L hN hNM hL D hD₁ hD₂)
  rw [← renyiLeakage_eq_twoLevelPMF_ofReal_iff hN hNM hL hD₁ hD₂ hα hpD]
  constructor <;> intro h <;> linarith

/-- Closed-form optimal Rényi leakage
$\rho_\alpha = \frac{1}{\alpha - 1} \log (N \tau_1^\alpha + (M - N) \tau_2^\alpha) + \log M$ for
$0 < \alpha < \infty$, $\alpha \ne 1$, and $1 \le D \le 1 + L^{-1}$. -/
theorem twoLevelOptimalLeakage_ofReal {N M L : ℕ} (hN : 0 < N) (hNM : N < M) (hL : 1 ≤ L)
    {D : ℝ} (hD₁ : 1 ≤ D) (hD₂ : D ≤ 1 + (L : ℝ)⁻¹) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    renyiLeakage (ENNReal.ofReal α) (twoLevelPMF N M L hN hNM hL D hD₁ hD₂)
      (uniformFinPMF M (hN.trans hNM)) =
      (α - 1)⁻¹ * Real.log ((N : ℝ) * twoLevelLowProb N L D ^ α +
        ((M - N : ℕ) : ℝ) * twoLevelHighProb N M L D ^ α) + Real.log M := by
  rw [renyiLeakage_uniform_ofReal_eq (hN.trans hNM) hα₀ hα₁,
    sum_twoLevelPMF_comp hN hNM hL hD₁ hD₂ (fun x ↦ x ^ α)]

/-- Closed-form optimal Kullback–Leibler leakage
$\rho_1 = (1 - L (D - 1)) \log \tau_1 + L (D - 1) \log \tau_2 + \log M$ across all
$1 \le D \le 1 + L^{-1}$. -/
theorem twoLevelOptimalLeakage_one {N M L : ℕ} (hN : 0 < N) (hNM : N < M) (hL : 1 ≤ L)
    {D : ℝ} (hD₁ : 1 ≤ D) (hD₂ : D ≤ 1 + (L : ℝ)⁻¹) :
    renyiLeakage 1 (twoLevelPMF N M L hN hNM hL D hD₁ hD₂) (uniformFinPMF M (hN.trans hNM)) =
      (1 - (L : ℝ) * (D - 1)) * Real.log (twoLevelLowProb N L D) +
        (L : ℝ) * (D - 1) * Real.log (twoLevelHighProb N M L D) + Real.log M := by
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have hMN : 0 < M - N := by omega
  have hMNne : ((M - N : ℕ) : ℝ) ≠ 0 := by positivity
  rw [renyiLeakage_uniform_one_eq (hN.trans hNM),
    sum_twoLevelPMF_comp hN hNM hL hD₁ hD₂ (fun x ↦ x * Real.log x), ← mul_assoc,
    ← mul_assoc, twoLevelLowProb_def, twoLevelHighProb_def, mul_div_cancel₀ _ hNne,
    mul_div_cancel₀ _ hMNne]

end Papers.arxiv_2105_08114
