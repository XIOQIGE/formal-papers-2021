module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing-Yu Ma, Quan-Lin Li, "Sensitivity-Based
   Optimization for Blockchain Selfish Mining", arXiv:2111.07070 (v1),
   https://arxiv.org/abs/2111.07070. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.SensitivityOptimization
public import Papers.arxiv_2111_07070.Stationary

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Performance Difference, Sensitivity Derivative, and Optimal Selfish-Mining Policies

Formalization of Section 4 of Jing-Yu Ma and Quan-Lin Li,
*Sensitivity-Based Optimization for Blockchain Selfish Mining*, `arXiv:2111.07070v1`:

1. **Performance difference and repaired difference expansion**
   (Lemma 1, Eq. (12), repaired Eqs. (13)–(14)):
   - `Papers.arxiv_2111_07070.rewardSlope`, `Papers.arxiv_2111_07070.unitRewardSlope`, and
     `Papers.arxiv_2111_07070.sensitivityKernel`.
   - `Papers.arxiv_2111_07070.generatorDiff_mulVec_add_rewardDiff` and
     `Papers.arxiv_2111_07070.lemma1_performance_difference`.
   - `Papers.arxiv_2111_07070.repaired_eq13_performance_difference`,
     `Papers.arxiv_2111_07070.sum_partA1_eq_nested`,
     `Papers.arxiv_2111_07070.repaired_eq13_nested_sum`, and
     `Papers.arxiv_2111_07070.repaired_eq14_difference_quotient`.
2. **Continuity, parametric derivative, and repaired sensitivity equations**
   (repaired Eqs. (15)–(16)):
   - `Papers.arxiv_2111_07070.correctedABar`, `Papers.arxiv_2111_07070.avgProfitDeriv`,
     `Papers.arxiv_2111_07070.unitAvgProfitDeriv`,
     `Papers.arxiv_2111_07070.avgProfitDeriv_eq_potential_sum`, and
     `Papers.arxiv_2111_07070.avgProfitDeriv_eq_rewardPerBlock_mul`.
   - `Papers.arxiv_2111_07070.continuousOn_stationaryDist` and
     `Papers.arxiv_2111_07070.continuousOn_avgProfit`.
   - `Papers.arxiv_2111_07070.hasDerivWithinAt_avgProfit`,
     `Papers.arxiv_2111_07070.hasDerivAt_avgProfit`,
     `Papers.arxiv_2111_07070.hasDerivWithinAt_unitAvgProfit`, and
     `Papers.arxiv_2111_07070.hasDerivAt_unitAvgProfit`.
3. **Optimal policy existence, first-order condition, scaling invariance, and repaired
   Theorems 2–4**:
   - `Papers.arxiv_2111_07070.exists_isMaxOn_avgProfit` and
     `Papers.arxiv_2111_07070.eq_zero_of_isMaxOn_Ioo_avgProfit`.
   - `Papers.arxiv_2111_07070.avgProfit_le_iff_unitAvgProfit_le` and
     `Papers.arxiv_2111_07070.isMaxOn_avgProfit_iff_unitAvgProfit`.
   - `Papers.arxiv_2111_07070.repaired_theorem2_strictMono_of_deriv_pos`,
     `Papers.arxiv_2111_07070.repaired_theorem2_of_correctedABar_pos`,
     `Papers.arxiv_2111_07070.repaired_theorem3_strictAnti_of_deriv_neg`,
     `Papers.arxiv_2111_07070.repaired_theorem3_of_correctedABar_neg`,
     `Papers.arxiv_2111_07070.repaired_theorem4_const_of_deriv_zero`,
     `Papers.arxiv_2111_07070.repaired_theorem4_of_correctedABar_eq_zero`, and
     `Papers.arxiv_2111_07070.repaired_theorem4_of_rewardPerBlock_eq_zero`.
   - Concrete zero-reward intended-domain witness `Papers.arxiv_2111_07070.zeroRewardParams`.

## Main declarations

* `Papers.arxiv_2111_07070.rewardSlope`, `Papers.arxiv_2111_07070.unitRewardSlope`,
  `Papers.arxiv_2111_07070.sensitivityKernel`, `Papers.arxiv_2111_07070.coordEval`.
* `Papers.arxiv_2111_07070.lemma1_performance_difference`,
  `Papers.arxiv_2111_07070.repaired_eq13_performance_difference`,
  `Papers.arxiv_2111_07070.sum_partA1_eq_nested`,
  `Papers.arxiv_2111_07070.repaired_eq13_nested_sum`,
  `Papers.arxiv_2111_07070.repaired_eq14_difference_quotient`.
* `Papers.arxiv_2111_07070.correctedABar`, `Papers.arxiv_2111_07070.avgProfitDeriv`,
  `Papers.arxiv_2111_07070.unitAvgProfitDeriv`,
  `Papers.arxiv_2111_07070.avgProfitDeriv_eq_potential_sum`,
  `Papers.arxiv_2111_07070.avgProfitDeriv_eq_rewardPerBlock_mul`,
  `Papers.arxiv_2111_07070.continuousOn_stationaryDist`,
  `Papers.arxiv_2111_07070.continuousOn_avgProfit`,
  `Papers.arxiv_2111_07070.hasDerivWithinAt_avgProfit`,
  `Papers.arxiv_2111_07070.hasDerivAt_avgProfit`,
  `Papers.arxiv_2111_07070.hasDerivWithinAt_unitAvgProfit`,
  `Papers.arxiv_2111_07070.hasDerivAt_unitAvgProfit`.
* `Papers.arxiv_2111_07070.exists_isMaxOn_avgProfit`,
  `Papers.arxiv_2111_07070.eq_zero_of_isMaxOn_Ioo_avgProfit`,
  `Papers.arxiv_2111_07070.avgProfit_le_iff_unitAvgProfit_le`,
  `Papers.arxiv_2111_07070.repaired_theorem2_strictMono_of_deriv_pos`,
  `Papers.arxiv_2111_07070.repaired_theorem2_of_correctedABar_pos`,
  `Papers.arxiv_2111_07070.repaired_theorem3_strictAnti_of_deriv_neg`,
  `Papers.arxiv_2111_07070.repaired_theorem3_of_correctedABar_neg`,
  `Papers.arxiv_2111_07070.repaired_theorem4_const_of_deriv_zero`,
  `Papers.arxiv_2111_07070.repaired_theorem4_of_correctedABar_eq_zero`,
  `Papers.arxiv_2111_07070.zeroRewardParams`.

## Source correspondence

* `LiQL-OptimizationBlockchain.tex` (`arXiv:2111.07070v1`),
  Section 4 (Monotonicity and Optimality):
  * Lemma 1 (Eq. (12)): `lemma1_performance_difference`.
  * Repaired Eqs. (13)–(14): `repaired_eq13_performance_difference`, `sum_partA1_eq_nested`,
    `repaired_eq13_nested_sum`, `repaired_eq14_difference_quotient`.
  * Repaired Eqs. (15)–(16): `correctedABar`, `avgProfitDeriv`,
    `avgProfitDeriv_eq_potential_sum`, `avgProfitDeriv_eq_rewardPerBlock_mul`,
    `hasDerivWithinAt_avgProfit`, `hasDerivAt_avgProfit`.
  * Repaired Theorems 2–4: `repaired_theorem2_strictMono_of_deriv_pos`,
    `repaired_theorem2_of_correctedABar_pos`, `repaired_theorem3_strictAnti_of_deriv_neg`,
    `repaired_theorem3_of_correctedABar_neg`, `repaired_theorem4_const_of_deriv_zero`,
    `repaired_theorem4_of_correctedABar_eq_zero`,
    `repaired_theorem4_of_rewardPerBlock_eq_zero`, and `zeroRewardParams`.

## Formalization Notes

* In Eqs. (13)–(15) of `arXiv:2111.07070v1`, the reset term in the sensitivity kernel omits the
  root potential factor $g^{(p)}(0, 0)$ (writing $\mu$ instead of $\mu g^{(p)}(0, 0)$).
* In Eq. (16) and Theorems 2–4 of `arXiv:2111.07070v1`, the constant shift in $g^{(p)} = R a + b$
  cancels from the sensitivity kernel because $\mu - (\mu - \lambda_2) - \lambda_2 = 0$, so
  $\overline{b} = 0$ identically and
  $\mathrm{d}\eta^p / \mathrm{d}p = R \overline{a}_{\mathrm{corr}}$.
  Consequently, Theorems 2–4 require the sign of $\mathrm{d}\eta^p / \mathrm{d}p$ (equivalently
  the sign of $\overline{a}_{\mathrm{corr}}$ when $R > 0$), and Theorem 3 does not apply at $R = 0$
  where $\eta^p = -C$ is constant on $[0, 1]$ (`zeroRewardParams`).
-/

@[expose] public section

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2111_07070

/-! ### 1. Performance difference and repaired difference expansion -/

/-- Policy derivative of the net profit rate vector `rewardVec P p` with respect to `p`: equals
`n₂ * R * μ` on Part A-1 and `0` elsewhere. -/
noncomputable def rewardSlope (P : SelfishMiningParams) (s : OmegaState P.m) : ℝ :=
  if inPartA1 P.m s then (s.n2 : ℝ) * P.rewardPerBlock * P.mu else 0

/-- Definitional expansion of `rewardSlope`. -/
theorem rewardSlope_def (P : SelfishMiningParams) (s : OmegaState P.m) :
    rewardSlope P s = if inPartA1 P.m s then (s.n2 : ℝ) * P.rewardPerBlock * P.mu else 0 :=
  rfl

/-- Pointwise evaluation of `rewardSlope`. -/
@[simp, grind =]
theorem rewardSlope_apply (P : SelfishMiningParams) (s : OmegaState P.m) :
    rewardSlope P s = if inPartA1 P.m s then (s.n2 : ℝ) * P.rewardPerBlock * P.mu else 0 :=
  rfl

/-- Evaluation of `rewardSlope` on Part A-1. -/
@[grind =]
theorem rewardSlope_of_inPartA1 (P : SelfishMiningParams) {s : OmegaState P.m}
    (hs : inPartA1 P.m s = true) :
    rewardSlope P s = (s.n2 : ℝ) * P.rewardPerBlock * P.mu := by
  simp [rewardSlope_apply, hs]

/-- Evaluation of `rewardSlope` outside Part A-1. -/
@[grind =]
theorem rewardSlope_of_not_inPartA1 (P : SelfishMiningParams) {s : OmegaState P.m}
    (hs : inPartA1 P.m s = false) :
    rewardSlope P s = 0 := by
  simp [rewardSlope_apply, hs]

/-- Exact affine policy difference of `rewardVec`:
`rewardVec P p' - rewardVec P p = (p' - p) • rewardSlope P`. -/
theorem rewardVec_sub_rewardVec (P : SelfishMiningParams) (p' p : ℝ) :
    rewardVec P p' - rewardVec P p = (p' - p) • rewardSlope P := by
  ext s
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, rewardVec_apply, peggingProb_def,
    rewardSlope_apply]
  split_ifs <;> ring

/-- Policy derivative of the unit-reward vector `unitRewardVec P p` with respect to `p`: equals
`n₂ * μ` on Part A-1 and `0` elsewhere. -/
noncomputable def unitRewardSlope (P : SelfishMiningParams) (s : OmegaState P.m) : ℝ :=
  if inPartA1 P.m s then (s.n2 : ℝ) * P.mu else 0

/-- Definitional expansion of `unitRewardSlope`. -/
theorem unitRewardSlope_def (P : SelfishMiningParams) (s : OmegaState P.m) :
    unitRewardSlope P s = if inPartA1 P.m s then (s.n2 : ℝ) * P.mu else 0 :=
  rfl

/-- Pointwise evaluation of `unitRewardSlope`. -/
@[simp, grind =]
theorem unitRewardSlope_apply (P : SelfishMiningParams) (s : OmegaState P.m) :
    unitRewardSlope P s = if inPartA1 P.m s then (s.n2 : ℝ) * P.mu else 0 :=
  rfl

/-- Evaluation of `unitRewardSlope` on Part A-1. -/
@[grind =]
theorem unitRewardSlope_of_inPartA1 (P : SelfishMiningParams) {s : OmegaState P.m}
    (hs : inPartA1 P.m s = true) :
    unitRewardSlope P s = (s.n2 : ℝ) * P.mu := by
  simp [unitRewardSlope_apply, hs]

/-- Evaluation of `unitRewardSlope` outside Part A-1. -/
@[grind =]
theorem unitRewardSlope_of_not_inPartA1 (P : SelfishMiningParams) {s : OmegaState P.m}
    (hs : inPartA1 P.m s = false) :
    unitRewardSlope P s = 0 := by
  simp [unitRewardSlope_apply, hs]

/-- Exact affine policy difference of `unitRewardVec`:
`unitRewardVec P p' - unitRewardVec P p = (p' - p) • unitRewardSlope P`. -/
theorem unitRewardVec_sub_unitRewardVec (P : SelfishMiningParams) (p' p : ℝ) :
    unitRewardVec P p' - unitRewardVec P p = (p' - p) • unitRewardSlope P := by
  ext s
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, unitRewardVec_apply, peggingProb_def,
    unitRewardSlope_apply]
  split_ifs <;> ring

/-- Sensitivity kernel `((Q^(1) - Q^(0)) *ᵥ g + f_slope) s` for block reward `R` and potential `g`:
equals `μ g(0, 0) - (μ - λ₂) g(n₁, n₂) - λ₂ g(n₁, n₂ + 1) + n₂ R μ` on Part A-1 and `0`
elsewhere. -/
noncomputable def sensitivityKernel (P : SelfishMiningParams) (R : ℝ)
    (g : OmegaState P.m → ℝ) (s : OmegaState P.m) : ℝ :=
  if hs : inPartA1 P.m s = true then
    P.mu * g (rootState P.m) - (P.mu - P.lambda2) * g s -
      P.lambda2 * g (rightStep s (lt_of_inPartA1 hs)) + (s.n2 : ℝ) * R * P.mu
  else 0

/-- Definitional expansion of `sensitivityKernel`. -/
theorem sensitivityKernel_def (P : SelfishMiningParams) (R : ℝ)
    (g : OmegaState P.m → ℝ) (s : OmegaState P.m) :
    sensitivityKernel P R g s =
      if hs : inPartA1 P.m s = true then
        P.mu * g (rootState P.m) - (P.mu - P.lambda2) * g s -
          P.lambda2 * g (rightStep s (lt_of_inPartA1 hs)) + (s.n2 : ℝ) * R * P.mu
      else 0 :=
  rfl

/-- Evaluation of `sensitivityKernel` on Part A-1. -/
@[simp, grind =]
theorem sensitivityKernel_of_inPartA1 (P : SelfishMiningParams) (R : ℝ)
    (g : OmegaState P.m → ℝ) {s : OmegaState P.m} (hs : inPartA1 P.m s = true) :
    sensitivityKernel P R g s =
      P.mu * g (rootState P.m) - (P.mu - P.lambda2) * g s -
        P.lambda2 * g (rightStep s (lt_of_inPartA1 hs)) + (s.n2 : ℝ) * R * P.mu := by
  simp [sensitivityKernel_def, hs]

/-- Evaluation of `sensitivityKernel` outside Part A-1. -/
@[simp, grind =]
theorem sensitivityKernel_of_not_inPartA1 (P : SelfishMiningParams) (R : ℝ)
    (g : OmegaState P.m → ℝ) {s : OmegaState P.m} (hs : inPartA1 P.m s = false) :
    sensitivityKernel P R g s = 0 := by
  simp [sensitivityKernel_def, hs]

/-- Scaling homogeneity of `sensitivityKernel` in the block reward and potential. -/
theorem sensitivityKernel_smul (P : SelfishMiningParams) (c R : ℝ)
    (g : OmegaState P.m → ℝ) (s : OmegaState P.m) :
    sensitivityKernel P (c * R) (c • g) s = c * sensitivityKernel P R g s := by
  by_cases hs : inPartA1 P.m s = true
  · simp only [sensitivityKernel_of_inPartA1 _ _ _ hs, Pi.smul_apply, smul_eq_mul]
    ring
  · have hfalse : inPartA1 P.m s = false := Bool.eq_false_iff.mpr hs
    simp [hfalse]

/-- Exact proportionality of `sensitivityKernel P P.rewardPerBlock (perfPotential P p)` to the
unit-reward kernel `sensitivityKernel P 1 (unitPerfPotential P p)`. -/
theorem sensitivityKernel_perfPotential_eq (P : SelfishMiningParams) (p : ℝ)
    (s : OmegaState P.m) :
    sensitivityKernel P P.rewardPerBlock (perfPotential P p) s =
      P.rewardPerBlock * sensitivityKernel P 1 (unitPerfPotential P p) s := by
  rw [perfPotential_eq_rewardPerBlock_smul P p]
  simpa only [mul_one] using
    sensitivityKernel_smul P P.rewardPerBlock 1 (unitPerfPotential P p) s

/-- Pointwise slope identity `((Q^(1) - Q^(0)) *ᵥ g + rewardSlope P) s =
sensitivityKernel P P.rewardPerBlock g s`. -/
theorem generatorSlope_mulVec_add_rewardSlope (P : SelfishMiningParams)
    (g : OmegaState P.m → ℝ) (s : OmegaState P.m) :
    ((generator P 1 - generator P 0) *ᵥ g + rewardSlope P) s =
      sensitivityKernel P P.rewardPerBlock g s := by
  rw [Pi.add_apply, generatorSlope_mulVec_apply]
  split_ifs with hs
  · rw [rewardSlope_of_inPartA1 P hs, sensitivityKernel_of_inPartA1 P P.rewardPerBlock g hs]
  · have hfalse : inPartA1 P.m s = false := Bool.eq_false_iff.mpr hs
    rw [rewardSlope_of_not_inPartA1 P hfalse,
      sensitivityKernel_of_not_inPartA1 P P.rewardPerBlock g hfalse, add_zero]

/-- Exact policy-difference vector identity for any observable `g : OmegaState P.m → ℝ`:
`(Q^(p') - Q^(p)) *ᵥ g + (f^(p') - f^(p)) = (p' - p) • sensitivityKernel P P.rewardPerBlock g`. -/
theorem generatorDiff_mulVec_add_rewardDiff (P : SelfishMiningParams) (p' p : ℝ)
    (g : OmegaState P.m → ℝ) :
    (generator P p' - generator P p) *ᵥ g + (rewardVec P p' - rewardVec P p) =
      (p' - p) • sensitivityKernel P P.rewardPerBlock g := by
  ext s
  rw [generator_sub_generator P p' p, rewardVec_sub_rewardVec P p' p,
    Matrix.smul_mulVec, ← smul_add, Pi.smul_apply, smul_eq_mul,
    generatorSlope_mulVec_add_rewardSlope, Pi.smul_apply, smul_eq_mul]

/-- Performance difference formula for any two policies `p, p' ∈ [0, 1]`:
`η^(p') - η^(p) = π^(p') ⬝ᵥ ((Q^(p') - Q^(p)) *ᵥ g^(p) + (f^(p') - f^(p)))`. -/
theorem lemma1_performance_difference (P : SelfishMiningParams) {p p' : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) :
    avgProfit P p' - avgProfit P p =
      stationaryDist P p' ⬝ᵥ
        ((generator P p' - generator P p) *ᵥ perfPotential P p +
          (rewardVec P p' - rewardVec P p)) :=
  ProbabilityTheory.ctmc_performance_difference
    (stationaryDist_vecMul_generator P hp')
    (isProbDist_stationaryDist P p').sum_eq_one
    (isNormCTMCPoissonPotential_perfPotential P hp).1

/-- Repaired performance difference expansion over Part A-1 for `p, p' ∈ [0, 1]`:
`η^(p') - η^(p) = (p' - p) * ∑ s ∈ PartA1, π^(p')(s) * sensitivityKernel P R g^(p) s`. -/
theorem repaired_eq13_performance_difference (P : SelfishMiningParams) {p p' : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) :
    avgProfit P p' - avgProfit P p =
      (p' - p) * ∑ s ∈ Finset.univ.filter (fun s : OmegaState P.m ↦ inPartA1 P.m s = true),
        stationaryDist P p' s * sensitivityKernel P P.rewardPerBlock (perfPotential P p) s := by
  rw [lemma1_performance_difference P hp hp', generatorDiff_mulVec_add_rewardDiff,
    dotProduct_smul, smul_eq_mul]
  congr 1
  simp only [dotProduct]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun s : OmegaState P.m ↦ inPartA1 P.m s = true)]
  have hzero :
      ∑ s ∈ Finset.univ.filter (fun s : OmegaState P.m ↦ ¬ (inPartA1 P.m s = true)),
        stationaryDist P p' s * sensitivityKernel P P.rewardPerBlock (perfPotential P p) s = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hnot : inPartA1 P.m s = false :=
      Bool.eq_false_iff.mpr (Finset.mem_filter.mp hs).2
    rw [sensitivityKernel_of_not_inPartA1 P P.rewardPerBlock (perfPotential P p) hnot, mul_zero]
  rw [hzero, add_zero]

/-- Bijection rewriting a sum over Part A-1 states in `OmegaState m` as a nested sum over
`n₁ ∈ [0, m - 3]` and `n₂ ∈ [n₁ + 2, m - 1]`. -/
theorem sum_partA1_eq_nested (m : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ s ∈ Finset.univ.filter (fun s : OmegaState m ↦ inPartA1 m s = true), F s.n1 s.n2 =
      ∑ n1 ∈ Finset.range (m - 2), ∑ n2 ∈ Finset.Icc (n1 + 2) (m - 1), F n1 n2 := by
  have hsig :
      ∑ n1 ∈ Finset.range (m - 2), ∑ n2 ∈ Finset.Icc (n1 + 2) (m - 1), F n1 n2 =
        ∑ x ∈ (Finset.range (m - 2)).sigma (fun n1 ↦ Finset.Icc (n1 + 2) (m - 1)),
          F x.1 x.2 :=
    (Finset.sum_sigma (Finset.range (m - 2)) (fun n1 ↦ Finset.Icc (n1 + 2) (m - 1))
      (fun x ↦ F x.1 x.2)).symm
  rw [hsig]
  refine Finset.sum_nbij (fun s : OmegaState m ↦ (⟨s.n1, s.n2⟩ : Σ _ : ℕ, ℕ))
    (fun s hs ↦ ?_) (fun s₁ _ s₂ _ h ↦ ?_) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
  · have hs' := (inPartA1_eq_true_iff m s).mp (Finset.mem_filter.mp hs).2
    have hm3 : 3 ≤ m := by omega
    have hlt : s.n1 < m - 2 := by omega
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_range.mpr hlt, Finset.mem_Icc.mpr ⟨hs'.2.1, hs'.2.2⟩⟩
  · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
    exact OmegaState.ext h1 (eq_of_heq h2)
  · obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.mp hx
    rw [Finset.mem_range] at hx1
    rw [Finset.mem_Icc] at hx2
    have hm3 : 3 ≤ m := by omega
    have hle : x.1 ≤ m - 3 := by omega
    refine ⟨⟨x.1, x.2, by omega, fun _ ↦ by omega, by omega⟩, ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter, inPartA1_eq_true_iff]
    exact ⟨Finset.mem_univ _, hle, hx2.1, hx2.2⟩

/-- Coordinate evaluation of a vector `v : OmegaState m → ℝ` at integer coordinates `(n₁, n₂)`,
returning `0` outside `OmegaState m`. -/
def coordEval {m : ℕ} (v : OmegaState m → ℝ) (n1 n2 : ℕ) : ℝ :=
  if h : n1 ≤ m + 2 ∧ (2 ≤ n1 → n1 - 2 ≤ n2) ∧ n2 ≤ m then
    v ⟨n1, n2, h.1, h.2.1, h.2.2⟩
  else 0

/-- Definitional expansion of `coordEval`. -/
theorem coordEval_def {m : ℕ} (v : OmegaState m → ℝ) (n1 n2 : ℕ) :
    coordEval v n1 n2 =
      if h : n1 ≤ m + 2 ∧ (2 ≤ n1 → n1 - 2 ≤ n2) ∧ n2 ≤ m then
        v ⟨n1, n2, h.1, h.2.1, h.2.2⟩
      else 0 :=
  rfl

/-- Evaluation of `coordEval v` at the coordinates of a valid state `s : OmegaState m`. -/
@[simp, grind =]
theorem coordEval_state {m : ℕ} (v : OmegaState m → ℝ) (s : OmegaState m) :
    coordEval v s.n1 s.n2 = v s := by
  rw [coordEval_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨s.hn1, s.hn2_lower, s.hn2_upper⟩ h

/-- Evaluation of `coordEval v` at `(0, 0)` equals `v (rootState m)`. -/
@[simp, grind =]
theorem coordEval_root {m : ℕ} (v : OmegaState m → ℝ) :
    coordEval v 0 0 = v (rootState m) :=
  coordEval_state v (rootState m)

/-- Evaluation of `coordEval v` at `(s.n1, s.n2 + 1)` when `s.n2 < m`. -/
@[simp, grind =]
theorem coordEval_rightStep {m : ℕ} (v : OmegaState m → ℝ) (s : OmegaState m) (h : s.n2 < m) :
    coordEval v s.n1 (s.n2 + 1) = v (rightStep s h) :=
  coordEval_state v (rightStep s h)

/-- Nested-sum form of the repaired performance difference formula over `(n₁, n₂)` in Part A-1. -/
theorem repaired_eq13_nested_sum (P : SelfishMiningParams) {p p' : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) :
    avgProfit P p' - avgProfit P p =
      (p' - p) * ∑ n1 ∈ Finset.range (P.m - 2), ∑ n2 ∈ Finset.Icc (n1 + 2) (P.m - 1),
        coordEval (stationaryDist P p') n1 n2 *
          (P.mu * coordEval (perfPotential P p) 0 0 -
            (P.mu - P.lambda2) * coordEval (perfPotential P p) n1 n2 -
            P.lambda2 * coordEval (perfPotential P p) n1 (n2 + 1) +
            (n2 : ℝ) * P.rewardPerBlock * P.mu) := by
  rw [repaired_eq13_performance_difference P hp hp']
  congr 1
  have hcongr :
      ∑ s ∈ Finset.univ.filter (fun s : OmegaState P.m ↦ inPartA1 P.m s = true),
        stationaryDist P p' s * sensitivityKernel P P.rewardPerBlock (perfPotential P p) s =
      ∑ s ∈ Finset.univ.filter (fun s : OmegaState P.m ↦ inPartA1 P.m s = true),
        coordEval (stationaryDist P p') s.n1 s.n2 *
          (P.mu * coordEval (perfPotential P p) 0 0 -
            (P.mu - P.lambda2) * coordEval (perfPotential P p) s.n1 s.n2 -
            P.lambda2 * coordEval (perfPotential P p) s.n1 (s.n2 + 1) +
            (s.n2 : ℝ) * P.rewardPerBlock * P.mu) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsA1 : inPartA1 P.m s = true := (Finset.mem_filter.mp hs).2
    rw [sensitivityKernel_of_inPartA1 P P.rewardPerBlock (perfPotential P p) hsA1,
      coordEval_state, coordEval_root, coordEval_state, coordEval_rightStep]
  rw [hcongr]
  exact sum_partA1_eq_nested P.m fun n1 n2 ↦
    coordEval (stationaryDist P p') n1 n2 *
      (P.mu * coordEval (perfPotential P p) 0 0 -
        (P.mu - P.lambda2) * coordEval (perfPotential P p) n1 n2 -
        P.lambda2 * coordEval (perfPotential P p) n1 (n2 + 1) +
        (n2 : ℝ) * P.rewardPerBlock * P.mu)

/-- Repaired difference-quotient formula for two distinct policies `p, p' ∈ [0, 1]`. -/
theorem repaired_eq14_difference_quotient (P : SelfishMiningParams) {p p' : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) (hne : p' ≠ p) :
    (avgProfit P p' - avgProfit P p) / (p' - p) =
      ∑ n1 ∈ Finset.range (P.m - 2), ∑ n2 ∈ Finset.Icc (n1 + 2) (P.m - 1),
        coordEval (stationaryDist P p') n1 n2 *
          (P.mu * coordEval (perfPotential P p) 0 0 -
            (P.mu - P.lambda2) * coordEval (perfPotential P p) n1 n2 -
            P.lambda2 * coordEval (perfPotential P p) n1 (n2 + 1) +
            (n2 : ℝ) * P.rewardPerBlock * P.mu) := by
  rw [repaired_eq13_nested_sum P hp hp', mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne)]

/-! ### 2. Continuity, parametric derivative, and repaired sensitivity equations -/

/-- Corrected unit-reward sensitivity coefficient `ā_corr(P, p)` summing the unit-reward
sensitivity kernel against `stationaryDist P p` over Part A-1. -/
noncomputable def correctedABar (P : SelfishMiningParams) (p : ℝ) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : OmegaState P.m ↦ inPartA1 P.m s = true),
    stationaryDist P p s * sensitivityKernel P 1 (unitPerfPotential P p) s

/-- Definitional expansion of `correctedABar`. -/
theorem correctedABar_def (P : SelfishMiningParams) (p : ℝ) :
    correctedABar P p =
      ∑ s ∈ Finset.univ.filter (fun s : OmegaState P.m ↦ inPartA1 P.m s = true),
        stationaryDist P p s * sensitivityKernel P 1 (unitPerfPotential P p) s :=
  rfl

/-- Nested-sum coordinate form of `correctedABar P p`. -/
theorem correctedABar_eq_nested_sum (P : SelfishMiningParams) (p : ℝ) :
    correctedABar P p =
      ∑ n1 ∈ Finset.range (P.m - 2), ∑ n2 ∈ Finset.Icc (n1 + 2) (P.m - 1),
        coordEval (stationaryDist P p) n1 n2 *
          (P.mu * coordEval (unitPerfPotential P p) 0 0 -
            (P.mu - P.lambda2) * coordEval (unitPerfPotential P p) n1 n2 -
            P.lambda2 * coordEval (unitPerfPotential P p) n1 (n2 + 1) +
            (n2 : ℝ) * P.mu) := by
  rw [correctedABar_def]
  have hcongr :
      ∑ s ∈ Finset.univ.filter (fun s : OmegaState P.m ↦ inPartA1 P.m s = true),
        stationaryDist P p s * sensitivityKernel P 1 (unitPerfPotential P p) s =
      ∑ s ∈ Finset.univ.filter (fun s : OmegaState P.m ↦ inPartA1 P.m s = true),
        coordEval (stationaryDist P p) s.n1 s.n2 *
          (P.mu * coordEval (unitPerfPotential P p) 0 0 -
            (P.mu - P.lambda2) * coordEval (unitPerfPotential P p) s.n1 s.n2 -
            P.lambda2 * coordEval (unitPerfPotential P p) s.n1 (s.n2 + 1) +
            (s.n2 : ℝ) * P.mu) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsA1 : inPartA1 P.m s = true := (Finset.mem_filter.mp hs).2
    rw [sensitivityKernel_of_inPartA1 P 1 (unitPerfPotential P p) hsA1, mul_one,
      coordEval_state, coordEval_root, coordEval_state, coordEval_rightStep]
  rw [hcongr]
  exact sum_partA1_eq_nested P.m fun n1 n2 ↦
    coordEval (stationaryDist P p) n1 n2 *
      (P.mu * coordEval (unitPerfPotential P p) 0 0 -
        (P.mu - P.lambda2) * coordEval (unitPerfPotential P p) n1 n2 -
        P.lambda2 * coordEval (unitPerfPotential P p) n1 (n2 + 1) +
        (n2 : ℝ) * P.mu)

/-- Parametric policy derivative `dη^p / dp` of the long-run average profit. -/
noncomputable def avgProfitDeriv (P : SelfishMiningParams) (p : ℝ) : ℝ :=
  stationaryDist P p ⬝ᵥ ((generator P 1 - generator P 0) *ᵥ perfPotential P p + rewardSlope P)

/-- Definitional expansion of `avgProfitDeriv`. -/
theorem avgProfitDeriv_def (P : SelfishMiningParams) (p : ℝ) :
    avgProfitDeriv P p =
      stationaryDist P p ⬝ᵥ
        ((generator P 1 - generator P 0) *ᵥ perfPotential P p + rewardSlope P) :=
  rfl

/-- Part A-1 sum representation of `avgProfitDeriv P p` via `sensitivityKernel`. -/
theorem avgProfitDeriv_eq_potential_sum (P : SelfishMiningParams) (p : ℝ) :
    avgProfitDeriv P p =
      ∑ s ∈ Finset.univ.filter (fun s : OmegaState P.m ↦ inPartA1 P.m s = true),
        stationaryDist P p s * sensitivityKernel P P.rewardPerBlock (perfPotential P p) s := by
  rw [avgProfitDeriv_def]
  simp only [dotProduct, generatorSlope_mulVec_add_rewardSlope]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun s : OmegaState P.m ↦ inPartA1 P.m s = true)]
  have hzero :
      ∑ s ∈ Finset.univ.filter (fun s : OmegaState P.m ↦ ¬ (inPartA1 P.m s = true)),
        stationaryDist P p s * sensitivityKernel P P.rewardPerBlock (perfPotential P p) s = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hnot : inPartA1 P.m s = false :=
      Bool.eq_false_iff.mpr (Finset.mem_filter.mp hs).2
    rw [sensitivityKernel_of_not_inPartA1 P P.rewardPerBlock (perfPotential P p) hnot, mul_zero]
  rw [hzero, add_zero]

/-- Nested-sum coordinate representation of `avgProfitDeriv P p`. -/
theorem avgProfitDeriv_eq_nested_sum (P : SelfishMiningParams) (p : ℝ) :
    avgProfitDeriv P p =
      ∑ n1 ∈ Finset.range (P.m - 2), ∑ n2 ∈ Finset.Icc (n1 + 2) (P.m - 1),
        coordEval (stationaryDist P p) n1 n2 *
          (P.mu * coordEval (perfPotential P p) 0 0 -
            (P.mu - P.lambda2) * coordEval (perfPotential P p) n1 n2 -
            P.lambda2 * coordEval (perfPotential P p) n1 (n2 + 1) +
            (n2 : ℝ) * P.rewardPerBlock * P.mu) := by
  rw [avgProfitDeriv_eq_potential_sum]
  have hcongr :
      ∑ s ∈ Finset.univ.filter (fun s : OmegaState P.m ↦ inPartA1 P.m s = true),
        stationaryDist P p s * sensitivityKernel P P.rewardPerBlock (perfPotential P p) s =
      ∑ s ∈ Finset.univ.filter (fun s : OmegaState P.m ↦ inPartA1 P.m s = true),
        coordEval (stationaryDist P p) s.n1 s.n2 *
          (P.mu * coordEval (perfPotential P p) 0 0 -
            (P.mu - P.lambda2) * coordEval (perfPotential P p) s.n1 s.n2 -
            P.lambda2 * coordEval (perfPotential P p) s.n1 (s.n2 + 1) +
            (s.n2 : ℝ) * P.rewardPerBlock * P.mu) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsA1 : inPartA1 P.m s = true := (Finset.mem_filter.mp hs).2
    rw [sensitivityKernel_of_inPartA1 P P.rewardPerBlock (perfPotential P p) hsA1,
      coordEval_state, coordEval_root, coordEval_state, coordEval_rightStep]
  rw [hcongr]
  exact sum_partA1_eq_nested P.m fun n1 n2 ↦
    coordEval (stationaryDist P p) n1 n2 *
      (P.mu * coordEval (perfPotential P p) 0 0 -
        (P.mu - P.lambda2) * coordEval (perfPotential P p) n1 n2 -
        P.lambda2 * coordEval (perfPotential P p) n1 (n2 + 1) +
        (n2 : ℝ) * P.rewardPerBlock * P.mu)

/-- Repaired linear decomposition of `avgProfitDeriv`: `avgProfitDeriv P p = R * correctedABar P p`,
showing that the constant shift in the performance potential contributes zero to the policy
derivative. -/
theorem avgProfitDeriv_eq_rewardPerBlock_mul (P : SelfishMiningParams) (p : ℝ) :
    avgProfitDeriv P p = P.rewardPerBlock * correctedABar P p := by
  rw [avgProfitDeriv_eq_potential_sum, correctedABar_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [sensitivityKernel_perfPotential_eq]
  ring

private noncomputable def smoothStationaryExt (P : SelfishMiningParams) (p : ℝ) :
    OmegaState P.m → ℝ :=
  (fun _ : OmegaState P.m ↦ (1 : ℝ)) ᵥ*
    (ProbabilityTheory.ctmcFundamentalShift (generator P p))⁻¹

private lemma continuous_ctmcFundamentalShift_generator (P : SelfishMiningParams) :
    Continuous (fun p : ℝ ↦ ProbabilityTheory.ctmcFundamentalShift (generator P p)) := by
  refine continuous_pi fun s ↦ continuous_pi fun t ↦ ?_
  have hentry : ∀ p : ℝ,
      ProbabilityTheory.ctmcFundamentalShift (generator P p) s t =
        1 - (generator P 0 s t + p * (generator P 1 s t - generator P 0 s t)) := by
    intro p
    have hsub := congr_fun (congr_fun (generator_sub_generator P p 0) s) t
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_zero] at hsub
    rw [ProbabilityTheory.ctmcFundamentalShift_apply]
    linarith
  simp_rw [hentry]
  exact continuous_const.sub (continuous_const.add (continuous_id.mul continuous_const))

private lemma continuousAt_smoothStationaryExt (P : SelfishMiningParams) {p₀ : ℝ}
    (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousAt (smoothStationaryExt P) p₀ := by
  have hunit := isUnit_ctmcFundamentalShift_generator P hp₀
  have hinv := (ProbabilityTheory.continuousAt_inv_of_isUnit
    (continuous_ctmcFundamentalShift_generator P).continuousAt hunit).2
  refine tendsto_pi_nhds.mpr fun t ↦ ?_
  simp only [smoothStationaryExt, Matrix.vecMul, dotProduct]
  exact tendsto_finsetSum Finset.univ fun s _ ↦
    tendsto_const_nhds.mul ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hinv s)) t)

private lemma smoothStationaryExt_eq_stationaryDist (P : SelfishMiningParams) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    smoothStationaryExt P p = stationaryDist P p :=
  (stationaryDist_eq_ones_vecMul_inv P hp).symm

private lemma generator_mulVec_ones_eq_zero (P : SelfishMiningParams) (p : ℝ) :
    generator P p *ᵥ (1 : OmegaState P.m → ℝ) = 0 := by
  ext s
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply, generator_def]
  exact ProbabilityTheory.sum_jumpRateMatrix_row (offDiagRate P p) s

private lemma smoothStationaryExt_sum_and_vecMul (P : SelfishMiningParams) {p : ℝ}
    (hUnit : IsUnit (ProbabilityTheory.ctmcFundamentalShift (generator P p))) :
    (∑ s : OmegaState P.m, smoothStationaryExt P p s = 1) ∧
      smoothStationaryExt P p ᵥ* generator P p = 0 := by
  set A : Matrix (OmegaState P.m) (OmegaState P.m) ℝ :=
    ProbabilityTheory.ctmcFundamentalShift (generator P p)
  have hQ1 : generator P p *ᵥ (1 : OmegaState P.m → ℝ) = 0 :=
    generator_mulVec_ones_eq_zero P p
  have hA1 : A *ᵥ (1 : OmegaState P.m → ℝ) =
      (Fintype.card (OmegaState P.m) : ℝ) • (1 : OmegaState P.m → ℝ) := by
    ext s
    have hs := congr_fun hQ1 s
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at hs
    simp only [A, Matrix.mulVec, dotProduct, ProbabilityTheory.ctmcFundamentalShift_apply,
      Pi.one_apply, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Pi.smul_apply, smul_eq_mul]
    linarith
  have hinv_mul : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
  have hcard : (Fintype.card (OmegaState P.m) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hinv1 : A⁻¹ *ᵥ (1 : OmegaState P.m → ℝ) =
      (Fintype.card (OmegaState P.m) : ℝ)⁻¹ • (1 : OmegaState P.m → ℝ) := by
    calc A⁻¹ *ᵥ (1 : OmegaState P.m → ℝ)
        = (Fintype.card (OmegaState P.m) : ℝ)⁻¹ •
            (A⁻¹ *ᵥ ((Fintype.card (OmegaState P.m) : ℝ) • (1 : OmegaState P.m → ℝ))) := by
              rw [Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hcard, one_smul]
      _ = (Fintype.card (OmegaState P.m) : ℝ)⁻¹ • (A⁻¹ *ᵥ (A *ᵥ (1 : OmegaState P.m → ℝ))) := by
              rw [hA1]
      _ = (Fintype.card (OmegaState P.m) : ℝ)⁻¹ • (1 : OmegaState P.m → ℝ) := by
              rw [Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]
  have hsum : ∑ s : OmegaState P.m, smoothStationaryExt P p s = 1 := by
    have hdot : smoothStationaryExt P p ⬝ᵥ (1 : OmegaState P.m → ℝ) = 1 := by
      calc smoothStationaryExt P p ⬝ᵥ (1 : OmegaState P.m → ℝ)
          = ((fun _ : OmegaState P.m ↦ (1 : ℝ)) ᵥ* A⁻¹) ⬝ᵥ (1 : OmegaState P.m → ℝ) := rfl
        _ = (fun _ : OmegaState P.m ↦ (1 : ℝ)) ⬝ᵥ (A⁻¹ *ᵥ (1 : OmegaState P.m → ℝ)) :=
              (Matrix.dotProduct_mulVec _ _ _).symm
        _ = (fun _ : OmegaState P.m ↦ (1 : ℝ)) ⬝ᵥ
              ((Fintype.card (OmegaState P.m) : ℝ)⁻¹ • (1 : OmegaState P.m → ℝ)) := by
              rw [hinv1]
        _ = 1 := by
              simp [dotProduct]
    simpa [dotProduct] using hdot
  have hpiA : smoothStationaryExt P p ᵥ* A = fun _ : OmegaState P.m ↦ (1 : ℝ) := by
    calc smoothStationaryExt P p ᵥ* A
        = ((fun _ : OmegaState P.m ↦ (1 : ℝ)) ᵥ* A⁻¹) ᵥ* A := rfl
      _ = (fun _ : OmegaState P.m ↦ (1 : ℝ)) ᵥ* (A⁻¹ * A) := Matrix.vecMul_vecMul _ _ _
      _ = fun _ : OmegaState P.m ↦ (1 : ℝ) := by rw [hinv_mul, Matrix.vecMul_one]
  refine ⟨hsum, ?_⟩
  ext t
  have ht := congr_fun hpiA t
  simp only [A, Matrix.vecMul, dotProduct, ProbabilityTheory.ctmcFundamentalShift_apply,
    mul_sub, mul_one, Finset.sum_sub_distrib, hsum] at ht
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  linarith

private lemma hasDerivAt_smoothCtmcAvgReward (P : SelfishMiningParams)
    (f : ℝ → OmegaState P.m → ℝ) (fSlope : OmegaState P.m → ℝ)
    (hf : ∀ p q : ℝ, f p - f q = (p - q) • fSlope) {p₀ : ℝ}
    (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun p ↦ ProbabilityTheory.ctmcAvgReward (smoothStationaryExt P p) (f p))
      (stationaryDist P p₀ ⬝ᵥ
        ((generator P 1 - generator P 0) *ᵥ
          ProbabilityTheory.ctmcPotential (generator P p₀) (stationaryDist P p₀) (f p₀) +
          fSlope)) p₀ := by
  set g₀ : OmegaState P.m → ℝ :=
    ProbabilityTheory.ctmcPotential (generator P p₀) (stationaryDist P p₀) (f p₀)
  have hg₀ : ProbabilityTheory.IsCTMCPoissonPotential (generator P p₀) (stationaryDist P p₀)
      (f p₀) g₀ :=
    (ProbabilityTheory.isNormCTMCPoissonPotential_ctmcPotential
      (isMarkovGenerator_generator P hp₀) (isProbDist_stationaryDist P p₀)
      (stationaryDist_vecMul_generator P hp₀) (isUnit_ctmcFundamentalShift_generator P hp₀)
      (f p₀)).1
  have hunit_ev :
      ∀ᶠ p in 𝓝 p₀, IsUnit (ProbabilityTheory.ctmcFundamentalShift (generator P p)) :=
    (ProbabilityTheory.continuousAt_inv_of_isUnit
      (continuous_ctmcFundamentalShift_generator P).continuousAt
      (isUnit_ctmcFundamentalShift_generator P hp₀)).1
  have hcont_pi : ContinuousAt (smoothStationaryExt P) p₀ :=
    continuousAt_smoothStationaryExt P hp₀
  have hlim :
      Tendsto
        (fun p : ℝ ↦
          smoothStationaryExt P p ⬝ᵥ ((generator P 1 - generator P 0) *ᵥ g₀ + fSlope))
        (𝓝[≠] p₀)
        (𝓝 (stationaryDist P p₀ ⬝ᵥ ((generator P 1 - generator P 0) *ᵥ g₀ + fSlope))) := by
    rw [← smoothStationaryExt_eq_stationaryDist P hp₀]
    simp only [dotProduct, Pi.add_apply]
    refine tendsto_finsetSum Finset.univ fun s _ ↦ ?_
    exact (tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_apply s).continuousAt.comp hcont_pi)).mul tendsto_const_nhds
  rw [hasDerivAt_iff_tendsto_slope]
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hunit_ev, self_mem_nhdsWithin] with p hp_unit hp_ne
  obtain ⟨hsum_p, hstat_p⟩ := smoothStationaryExt_sum_and_vecMul P hp_unit
  have hdiff := ProbabilityTheory.ctmc_performance_difference hstat_p hsum_p hg₀ (f' := f p)
  rw [← smoothStationaryExt_eq_stationaryDist P hp₀] at hdiff
  rw [generator_sub_generator P p p₀, hf p p₀, Matrix.smul_mulVec, ← smul_add,
    dotProduct_smul, smul_eq_mul] at hdiff
  rw [slope_def_field, hdiff, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hp_ne)]

/-- Continuity of the stationary distribution `stationaryDist P` on `[0, 1]`. -/
theorem continuousOn_stationaryDist (P : SelfishMiningParams) :
    ContinuousOn (stationaryDist P) (Set.Icc (0 : ℝ) 1) := fun _ hp ↦
  (continuousAt_smoothStationaryExt P hp).continuousWithinAt.congr
    (fun _ hq ↦ (smoothStationaryExt_eq_stationaryDist P hq).symm)
    (smoothStationaryExt_eq_stationaryDist P hp).symm

/-- Within-`[0, 1]` differentiability of `avgProfit P` at every `p ∈ [0, 1]` (including endpoints
`p = 0` and `p = 1`) with derivative `avgProfitDeriv P p`. -/
theorem hasDerivWithinAt_avgProfit (P : SelfishMiningParams) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (avgProfit P) (avgProfitDeriv P p) (Set.Icc 0 1) p := by
  have hd : HasDerivAt
      (fun t ↦ ProbabilityTheory.ctmcAvgReward (smoothStationaryExt P t) (rewardVec P t))
      (avgProfitDeriv P p) p := by
    simpa [avgProfitDeriv_def, perfPotential_def] using
      hasDerivAt_smoothCtmcAvgReward P (rewardVec P) (rewardSlope P)
        (rewardVec_sub_rewardVec P) hp
  exact hd.hasDerivWithinAt.congr
    (fun _ ht ↦ by simp [avgProfit_def, smoothStationaryExt_eq_stationaryDist P ht])
    (by simp [avgProfit_def, smoothStationaryExt_eq_stationaryDist P hp])

/-- Differentiability of `avgProfit P` on `(0, 1)` with derivative `avgProfitDeriv P p`. -/
theorem hasDerivAt_avgProfit (P : SelfishMiningParams) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (avgProfit P) (avgProfitDeriv P p) p :=
  (hasDerivWithinAt_avgProfit P (Set.Ioo_subset_Icc_self hp)).hasDerivAt
    (Icc_mem_nhds hp.1 hp.2)

/-- Continuity of the long-run average profit `avgProfit P` on `[0, 1]`. -/
theorem continuousOn_avgProfit (P : SelfishMiningParams) :
    ContinuousOn (avgProfit P) (Set.Icc (0 : ℝ) 1) := fun _ hp ↦
  (hasDerivWithinAt_avgProfit P hp).continuousWithinAt

/-- Parametric policy derivative of the unit-reward long-run average profit `unitAvgProfit P`. -/
noncomputable def unitAvgProfitDeriv (P : SelfishMiningParams) (p : ℝ) : ℝ :=
  correctedABar P p

/-- Definitional expansion of `unitAvgProfitDeriv`. -/
theorem unitAvgProfitDeriv_def (P : SelfishMiningParams) (p : ℝ) :
    unitAvgProfitDeriv P p = correctedABar P p :=
  rfl

/-- Exact proportionality `avgProfitDeriv P p = P.rewardPerBlock * unitAvgProfitDeriv P p`. -/
theorem avgProfitDeriv_eq_rewardPerBlock_mul_unit (P : SelfishMiningParams) (p : ℝ) :
    avgProfitDeriv P p = P.rewardPerBlock * unitAvgProfitDeriv P p :=
  avgProfitDeriv_eq_rewardPerBlock_mul P p

private lemma unitAvgProfitDeriv_eq_dotProduct (P : SelfishMiningParams) (p : ℝ) :
    unitAvgProfitDeriv P p =
      stationaryDist P p ⬝ᵥ
        ((generator P 1 - generator P 0) *ᵥ unitPerfPotential P p + unitRewardSlope P) := by
  rw [unitAvgProfitDeriv_def, correctedABar_def]
  have hpt : ∀ s : OmegaState P.m,
      ((generator P 1 - generator P 0) *ᵥ unitPerfPotential P p + unitRewardSlope P) s =
        sensitivityKernel P 1 (unitPerfPotential P p) s := by
    intro s
    rw [Pi.add_apply, generatorSlope_mulVec_apply]
    split_ifs with hs
    · rw [unitRewardSlope_of_inPartA1 P hs,
        sensitivityKernel_of_inPartA1 P 1 (unitPerfPotential P p) hs, mul_one]
    · have hfalse : inPartA1 P.m s = false := Bool.eq_false_iff.mpr hs
      rw [unitRewardSlope_of_not_inPartA1 P hfalse,
        sensitivityKernel_of_not_inPartA1 P 1 (unitPerfPotential P p) hfalse, add_zero]
  simp only [dotProduct, hpt]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun s : OmegaState P.m ↦ inPartA1 P.m s = true)]
  have hzero :
      ∑ s ∈ Finset.univ.filter (fun s : OmegaState P.m ↦ ¬ (inPartA1 P.m s = true)),
        stationaryDist P p s * sensitivityKernel P 1 (unitPerfPotential P p) s = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hnot : inPartA1 P.m s = false :=
      Bool.eq_false_iff.mpr (Finset.mem_filter.mp hs).2
    rw [sensitivityKernel_of_not_inPartA1 P 1 (unitPerfPotential P p) hnot, mul_zero]
  rw [hzero, add_zero]

/-- Within-`[0, 1]` differentiability of `unitAvgProfit P` at every `p ∈ [0, 1]` with derivative
`unitAvgProfitDeriv P p`. -/
theorem hasDerivWithinAt_unitAvgProfit (P : SelfishMiningParams) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (unitAvgProfit P) (unitAvgProfitDeriv P p) (Set.Icc 0 1) p := by
  have hd : HasDerivAt
      (fun t ↦ ProbabilityTheory.ctmcAvgReward (smoothStationaryExt P t) (unitRewardVec P t))
      (unitAvgProfitDeriv P p) p := by
    simpa [unitAvgProfitDeriv_eq_dotProduct, unitPerfPotential_def] using
      hasDerivAt_smoothCtmcAvgReward P (unitRewardVec P) (unitRewardSlope P)
        (unitRewardVec_sub_unitRewardVec P) hp
  exact hd.hasDerivWithinAt.congr
    (fun _ ht ↦ by simp [unitAvgProfit_def, smoothStationaryExt_eq_stationaryDist P ht])
    (by simp [unitAvgProfit_def, smoothStationaryExt_eq_stationaryDist P hp])

/-- Differentiability of `unitAvgProfit P` on `(0, 1)` with derivative
`unitAvgProfitDeriv P p`. -/
theorem hasDerivAt_unitAvgProfit (P : SelfishMiningParams) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (unitAvgProfit P) (unitAvgProfitDeriv P p) p :=
  (hasDerivWithinAt_unitAvgProfit P (Set.Ioo_subset_Icc_self hp)).hasDerivAt
    (Icc_mem_nhds hp.1 hp.2)

/-- Continuity of `unitAvgProfit P` on `[0, 1]`. -/
theorem continuousOn_unitAvgProfit (P : SelfishMiningParams) :
    ContinuousOn (unitAvgProfit P) (Set.Icc (0 : ℝ) 1) := fun _ hp ↦
  (hasDerivWithinAt_unitAvgProfit P hp).continuousWithinAt

/-! ### 3. Optimal policy existence, first-order condition, and monotonicity theorems -/

/-- Existence of a globally optimal blockchain-pegged policy `p* ∈ [0, 1]` maximizing
`avgProfit P`. -/
theorem exists_isMaxOn_avgProfit (P : SelfishMiningParams) :
    ∃ pStar ∈ Set.Icc (0 : ℝ) 1, IsMaxOn (avgProfit P) (Set.Icc (0 : ℝ) 1) pStar :=
  isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) (continuousOn_avgProfit P)

/-- First-order interior optimality condition: any interior maximizer `p* ∈ (0, 1)` of
`avgProfit P` on `[0, 1]` satisfies `avgProfitDeriv P p* = 0`. -/
theorem eq_zero_of_isMaxOn_Ioo_avgProfit (P : SelfishMiningParams) {pStar : ℝ}
    (hp : pStar ∈ Set.Ioo (0 : ℝ) 1)
    (hmax : IsMaxOn (avgProfit P) (Set.Icc (0 : ℝ) 1) pStar) :
    avgProfitDeriv P pStar = 0 :=
  ProbabilityTheory.eq_zero_of_isLocalMax_Ioo hp
    (fun _ hy ↦ hmax (Set.Ioo_subset_Icc_self hy)) (hasDerivAt_avgProfit P hp)

/-- When the block reward `P.rewardPerBlock` is strictly positive, any interior maximizer
`p* ∈ (0, 1)` satisfies `correctedABar P p* = 0`. -/
theorem correctedABar_eq_zero_of_isMaxOn_Ioo_avgProfit (P : SelfishMiningParams) {pStar : ℝ}
    (hR : 0 < P.rewardPerBlock) (hp : pStar ∈ Set.Ioo (0 : ℝ) 1)
    (hmax : IsMaxOn (avgProfit P) (Set.Icc (0 : ℝ) 1) pStar) :
    correctedABar P pStar = 0 := by
  have hderiv := eq_zero_of_isMaxOn_Ioo_avgProfit P hp hmax
  rw [avgProfitDeriv_eq_rewardPerBlock_mul] at hderiv
  exact (mul_eq_zero.mp hderiv).resolve_left hR.ne'

/-- Order equivalence between `avgProfit P` and `unitAvgProfit P` whenever `0 < P.rewardPerBlock`.
-/
theorem avgProfit_le_iff_unitAvgProfit_le (P : SelfishMiningParams)
    (hR : 0 < P.rewardPerBlock) (p q : ℝ) :
    avgProfit P p ≤ avgProfit P q ↔ unitAvgProfit P p ≤ unitAvgProfit P q := by
  rw [avgProfit_eq_affine P p, avgProfit_eq_affine P q, sub_le_sub_iff_right,
    mul_le_mul_iff_right₀ hR]

/-- Scaling invariance of optimal policies: when `0 < P.rewardPerBlock`, `p*` maximizes
`avgProfit P` on `[0, 1]` if and only if `p*` maximizes `unitAvgProfit P` on `[0, 1]`. -/
theorem isMaxOn_avgProfit_iff_unitAvgProfit (P : SelfishMiningParams)
    (hR : 0 < P.rewardPerBlock) (pStar : ℝ) :
    IsMaxOn (avgProfit P) (Set.Icc (0 : ℝ) 1) pStar ↔
      IsMaxOn (unitAvgProfit P) (Set.Icc (0 : ℝ) 1) pStar := by
  simp only [IsMaxOn, IsMaxFilter, eventually_principal, Set.mem_Icc,
    avgProfit_le_iff_unitAvgProfit_le P hR]

/-- Repaired strict monotonicity and boundary optimality at `p* = 1`: if `0 < avgProfitDeriv P p`
on `(0, 1)`, then `avgProfit P` is strictly increasing on `[0, 1]` and uniquely maximized at `1`.
-/
theorem repaired_theorem2_strictMono_of_deriv_pos (P : SelfishMiningParams)
    (hpos : ∀ p ∈ Set.Ioo (0 : ℝ) 1, 0 < avgProfitDeriv P p) :
    StrictMonoOn (avgProfit P) (Set.Icc 0 1) ∧
      ∀ p ∈ Set.Icc (0 : ℝ) 1,
        avgProfit P p ≤ avgProfit P 1 ∧ (avgProfit P p = avgProfit P 1 → p = 1) := by
  have hmono : StrictMonoOn (avgProfit P) (Set.Icc 0 1) :=
    ProbabilityTheory.strictMonoOn_of_deriv_pos_Ioo (continuousOn_avgProfit P)
      (fun p hp ↦ hasDerivAt_avgProfit P hp) hpos
  exact ⟨hmono, ProbabilityTheory.unique_max_one_of_strictMonoOn hmono⟩

/-- Repaired strict monotonicity and boundary optimality at `p* = 1` in terms of `correctedABar`:
if `0 < P.rewardPerBlock` and `0 < correctedABar P p` on `(0, 1)`, then `avgProfit P` is strictly
increasing on `[0, 1]` and uniquely maximized at `1`. -/
theorem repaired_theorem2_of_correctedABar_pos (P : SelfishMiningParams)
    (hR : 0 < P.rewardPerBlock)
    (hpos : ∀ p ∈ Set.Ioo (0 : ℝ) 1, 0 < correctedABar P p) :
    StrictMonoOn (avgProfit P) (Set.Icc 0 1) ∧
      ∀ p ∈ Set.Icc (0 : ℝ) 1,
        avgProfit P p ≤ avgProfit P 1 ∧ (avgProfit P p = avgProfit P 1 → p = 1) := by
  refine repaired_theorem2_strictMono_of_deriv_pos P fun p hp ↦ ?_
  rw [avgProfitDeriv_eq_rewardPerBlock_mul]
  exact mul_pos hR (hpos p hp)

/-- Repaired strict antitonicity and boundary optimality at `p* = 0`: if `avgProfitDeriv P p < 0`
on `(0, 1)`, then `avgProfit P` is strictly decreasing on `[0, 1]` and uniquely maximized at `0`.
-/
theorem repaired_theorem3_strictAnti_of_deriv_neg (P : SelfishMiningParams)
    (hneg : ∀ p ∈ Set.Ioo (0 : ℝ) 1, avgProfitDeriv P p < 0) :
    StrictAntiOn (avgProfit P) (Set.Icc 0 1) ∧
      ∀ p ∈ Set.Icc (0 : ℝ) 1,
        avgProfit P p ≤ avgProfit P 0 ∧ (avgProfit P p = avgProfit P 0 → p = 0) := by
  have hanti : StrictAntiOn (avgProfit P) (Set.Icc 0 1) :=
    ProbabilityTheory.strictAntiOn_of_deriv_neg_Ioo (continuousOn_avgProfit P)
      (fun p hp ↦ hasDerivAt_avgProfit P hp) hneg
  exact ⟨hanti, ProbabilityTheory.unique_max_zero_of_strictAntiOn hanti⟩

/-- Repaired strict antitonicity and boundary optimality at `p* = 0` in terms of `correctedABar`:
if `0 < P.rewardPerBlock` and `correctedABar P p < 0` on `(0, 1)`, then `avgProfit P` is strictly
decreasing on `[0, 1]` and uniquely maximized at `0`. -/
theorem repaired_theorem3_of_correctedABar_neg (P : SelfishMiningParams)
    (hR : 0 < P.rewardPerBlock)
    (hneg : ∀ p ∈ Set.Ioo (0 : ℝ) 1, correctedABar P p < 0) :
    StrictAntiOn (avgProfit P) (Set.Icc 0 1) ∧
      ∀ p ∈ Set.Icc (0 : ℝ) 1,
        avgProfit P p ≤ avgProfit P 0 ∧ (avgProfit P p = avgProfit P 0 → p = 0) := by
  refine repaired_theorem3_strictAnti_of_deriv_neg P fun p hp ↦ ?_
  rw [avgProfitDeriv_eq_rewardPerBlock_mul]
  exact mul_neg_of_pos_of_neg hR (hneg p hp)

/-- Repaired constancy criterion: if `avgProfitDeriv P p = 0` on `(0, 1)`, then `avgProfit P` is
constant on `[0, 1]`. -/
theorem repaired_theorem4_const_of_deriv_zero (P : SelfishMiningParams)
    (hzero : ∀ p ∈ Set.Ioo (0 : ℝ) 1, avgProfitDeriv P p = 0) :
    ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Set.Icc (0 : ℝ) 1, avgProfit P p = avgProfit P q :=
  ProbabilityTheory.constOn_of_deriv_zero_Ioo (continuousOn_avgProfit P)
    (fun p hp ↦ by simpa [hzero p hp] using hasDerivAt_avgProfit P hp)

/-- Repaired constancy criterion in terms of `correctedABar`: if `correctedABar P p = 0` on
`(0, 1)`, then `avgProfit P` is constant on `[0, 1]`. -/
theorem repaired_theorem4_of_correctedABar_eq_zero (P : SelfishMiningParams)
    (hzero : ∀ p ∈ Set.Ioo (0 : ℝ) 1, correctedABar P p = 0) :
    ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Set.Icc (0 : ℝ) 1, avgProfit P p = avgProfit P q := by
  refine repaired_theorem4_const_of_deriv_zero P fun p hp ↦ ?_
  rw [avgProfitDeriv_eq_rewardPerBlock_mul, hzero p hp, mul_zero]

/-- Exact zero-reward evaluation: whenever `P.rewardPerBlock = 0`, the long-run average profit is
identically `-P.costRate` for every policy `p`. -/
theorem repaired_theorem4_of_rewardPerBlock_eq_zero (P : SelfishMiningParams)
    (hR : P.rewardPerBlock = 0) (p : ℝ) :
    avgProfit P p = -P.costRate := by
  rw [avgProfit_eq_affine, hR, zero_mul, zero_sub]

/-- Concrete intended-domain witness with zero block reward and zero transaction fee
(`rB = 0`, `rF = 0`), satisfying the honest-majority condition while exhibiting constant average
profit `-19/20` and vanishing sensitivity derivative across all policies `p`. -/
noncomputable def zeroRewardParams : SelfishMiningParams where
  m := 5
  hm := by decide
  alpha1 := 6 / 5
  alpha2Tilde := 4 / 5
  tau := 1 / 9
  gamma := 1 / 10
  mu := 1 / 2
  rB := 0
  rF := 0
  cP := 1 / 2
  cA := 1 / 2
  halpha1 := by norm_num
  halpha2Tilde := by norm_num
  htau := by norm_num
  hgamma_nonneg := by norm_num
  hgamma_lt := by norm_num
  hmu := by norm_num
  hrB := by norm_num
  hrF := by norm_num
  hcP := by norm_num
  hcA := by norm_num

/-- The zero-reward parameter witness `zeroRewardParams` satisfies the honest-majority condition. -/
theorem isHonestMajority_zeroRewardParams : zeroRewardParams.IsHonestMajority := by
  simp only [SelfishMiningParams.isHonestMajority_iff, SelfishMiningParams.alpha2_def,
    SelfishMiningParams.lambda1_def, SelfishMiningParams.lambda2_def, zeroRewardParams]
  norm_num

/-- Under `zeroRewardParams`, the long-run average profit equals `-zeroRewardParams.costRate`
(`-19/20`) for every policy `p`. -/
theorem avgProfit_zeroRewardParams_eq (p : ℝ) :
    avgProfit zeroRewardParams p = -zeroRewardParams.costRate := by
  refine repaired_theorem4_of_rewardPerBlock_eq_zero zeroRewardParams ?_ p
  simp [SelfishMiningParams.rewardPerBlock_def, zeroRewardParams]

/-- Exact numerical value of `zeroRewardParams.costRate` (`19/20`). -/
theorem costRate_zeroRewardParams : zeroRewardParams.costRate = 19 / 20 := by
  simp [SelfishMiningParams.costRate_def, zeroRewardParams]
  norm_num

/-- Under `zeroRewardParams`, the policy derivative `avgProfitDeriv zeroRewardParams p` vanishes for
every `p : ℝ`. -/
theorem avgProfitDeriv_zeroRewardParams_eq (p : ℝ) :
    avgProfitDeriv zeroRewardParams p = 0 := by
  have hR : zeroRewardParams.rewardPerBlock = 0 := by
    simp [SelfishMiningParams.rewardPerBlock_def, zeroRewardParams]
  rw [avgProfitDeriv_eq_rewardPerBlock_mul, hR, zero_mul]

end Papers.arxiv_2111_07070
