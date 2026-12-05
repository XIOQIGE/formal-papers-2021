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

public import Papers.arxiv_2111_07070.BenchmarkWitnesses

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Unadjusted Sensitivity Equations and Non-Vacuity Witnesses

Formal verification of the mathematical discrepancies in Section 4 of Jing-Yu Ma and Quan-Lin Li,
*Sensitivity-Based Optimization for Blockchain Selfish Mining*, `arXiv:2111.07070v1`, together with
certified non-vacuity and interior-optimality witnesses:

1. **Unadjusted sensitivity formulas of `arXiv:2111.07070v1` (Eqs. (13)–(16))**:
   - `Papers.arxiv_2111_07070.paperEq13RHS`, `Papers.arxiv_2111_07070.paperEq14RHS`,
     `Papers.arxiv_2111_07070.paperEq15RHS`, `Papers.arxiv_2111_07070.paperABar`,
     `Papers.arxiv_2111_07070.paperBBar`, and `Papers.arxiv_2111_07070.paperEq16RHS`.
   - Exact structural gap identities `repaired_eq13_sub_paperEq13RHS`,
     `avgProfitDeriv_sub_paperEq15RHS`, `sensitivityKernel_add_const`, and
     `paperBBar_pos_of_lt_one`.
2. **Formal refutations on honest-majority parameter instances**:
   - `Papers.arxiv_2111_07070.refute_paperEq13` and
     `Papers.arxiv_2111_07070.refute_paperEq14` (sign reversal in Eqs. (13)–(14)).
   - `Papers.arxiv_2111_07070.refute_paperEq15_and_eq16` (sign reversal in Eqs. (15)–(16)).
   - `Papers.arxiv_2111_07070.refute_paperTheorem2_nonMonotone` and
     `Papers.arxiv_2111_07070.refute_paperTheorem2_strictAnti_and_optimalZero` (refuting both
     strict monotonicity and `p* = 1` optimality in Theorem 2).
   - `Papers.arxiv_2111_07070.refute_paperTheorem3_posReward` and
     `Papers.arxiv_2111_07070.refute_paperTheorem3_zeroReward` (refuting Theorem 3 both for
     positive `R < -b̄/ā` and at the zero-reward boundary `R = 0`).
   - `Papers.arxiv_2111_07070.refute_paperTheorem4` (non-constancy at `R = -b̄/ā`).
3. **Intended-domain non-vacuity and interior global maximizer witnesses**:
   - `Papers.arxiv_2111_07070.nonvacuity_repairedTheorem2`,
     `Papers.arxiv_2111_07070.nonvacuity_repairedTheorem3`, and
     `Papers.arxiv_2111_07070.nonvacuity_repairedTheorem4`.
   - `Papers.arxiv_2111_07070.exists_interior_max_avgProfit`: interior global maximizer
     `p* ∈ (0, 1)` with vanishing sensitivity derivative `avgProfitDeriv P p* = 0`.

## Main declarations

* `Papers.arxiv_2111_07070.paperEq13RHS`, `Papers.arxiv_2111_07070.paperEq14RHS`,
  `Papers.arxiv_2111_07070.paperEq15RHS`, `Papers.arxiv_2111_07070.paperABar`,
  `Papers.arxiv_2111_07070.paperBBar`, `Papers.arxiv_2111_07070.paperEq16RHS`.
* `Papers.arxiv_2111_07070.repaired_eq13_sub_paperEq13RHS`,
  `Papers.arxiv_2111_07070.avgProfitDeriv_sub_paperEq15RHS`,
  `Papers.arxiv_2111_07070.sensitivityKernel_add_const`,
  `Papers.arxiv_2111_07070.paperBBar_pos_of_lt_one`.
* `Papers.arxiv_2111_07070.refute_paperEq13`, `Papers.arxiv_2111_07070.refute_paperEq14`,
  `Papers.arxiv_2111_07070.refute_paperEq15_and_eq16`,
  `Papers.arxiv_2111_07070.refute_paperTheorem2_nonMonotone`,
  `Papers.arxiv_2111_07070.refute_paperTheorem2_strictAnti_and_optimalZero`,
  `Papers.arxiv_2111_07070.refute_paperTheorem3_posReward`,
  `Papers.arxiv_2111_07070.refute_paperTheorem3_zeroReward`,
  `Papers.arxiv_2111_07070.refute_paperTheorem4`.
* `Papers.arxiv_2111_07070.nonvacuity_repairedTheorem2`,
  `Papers.arxiv_2111_07070.nonvacuity_repairedTheorem3`,
  `Papers.arxiv_2111_07070.nonvacuity_repairedTheorem4`,
  `Papers.arxiv_2111_07070.exists_interior_max_avgProfit`.

## Source correspondence

* `LiQL-OptimizationBlockchain.tex` (`arXiv:2111.07070v1`),
  Section 4, Eqs. (13)–(16) and Theorems 2–4.

## Formalization Notes

* Formally proves the counterexamples and repaired structural identities for Eqs. (13)–(16) and
  Theorems 2–4 of `arXiv:2111.07070v1`.
-/

@[expose] public section

open Finset ProbabilityTheory

namespace Papers.arxiv_2111_07070

/-! ### 1. Unadjusted sensitivity expressions of `arXiv:2111.07070v1` -/

/-- Right-hand side of unadjusted Eq. (13) (``) in `arXiv:2111.07070v1`, which omits the
root potential factor `g^(p)(0, 0)` on the leading `μ` term. -/
noncomputable def paperEq13RHS (P : SelfishMiningParams) (p p' : ℝ) : ℝ :=
  (p' - p) * ∑ n1 ∈ Finset.range (P.m - 2), ∑ n2 ∈ Finset.Icc (n1 + 2) (P.m - 1),
    coordEval (stationaryDist P p') n1 n2 *
      (P.mu - (P.mu - P.lambda2) * coordEval (perfPotential P p) n1 n2 -
        P.lambda2 * coordEval (perfPotential P p) n1 (n2 + 1) +
        (n2 : ℝ) * P.rewardPerBlock * P.mu)

/-- Right-hand side of unadjusted Eq. (14) in `arXiv:2111.07070v1` for the difference quotient
`(η^(p') - η^(p)) / (p' - p)`. -/
noncomputable def paperEq14RHS (P : SelfishMiningParams) (p p' : ℝ) : ℝ :=
  ∑ n1 ∈ Finset.range (P.m - 2), ∑ n2 ∈ Finset.Icc (n1 + 2) (P.m - 1),
    coordEval (stationaryDist P p') n1 n2 *
      (P.mu - (P.mu - P.lambda2) * coordEval (perfPotential P p) n1 n2 -
        P.lambda2 * coordEval (perfPotential P p) n1 (n2 + 1) +
        (n2 : ℝ) * P.rewardPerBlock * P.mu)

/-- Right-hand side of unadjusted Eq. (15) (``) in `arXiv:2111.07070v1` for the policy
derivative `dη^p / dp`. -/
noncomputable def paperEq15RHS (P : SelfishMiningParams) (p : ℝ) : ℝ :=
  ∑ n1 ∈ Finset.range (P.m - 2), ∑ n2 ∈ Finset.Icc (n1 + 2) (P.m - 1),
    coordEval (stationaryDist P p) n1 n2 *
      (P.mu - (P.mu - P.lambda2) * coordEval (perfPotential P p) n1 n2 -
        P.lambda2 * coordEval (perfPotential P p) n1 (n2 + 1) +
        (n2 : ℝ) * P.rewardPerBlock * P.mu)

/-- Paper slope coefficient `ā` in Eq. (16) (``) of `arXiv:2111.07070v1`, evaluated on
the normalized potential decomposition `g^(p) = R a + b` (`a = unitPerfPotential P p`, `b = 0`),
which omits `μ a(0, 0)`. -/
noncomputable def paperABar (P : SelfishMiningParams) (p : ℝ) : ℝ :=
  ∑ n1 ∈ Finset.range (P.m - 2), ∑ n2 ∈ Finset.Icc (n1 + 2) (P.m - 1),
    coordEval (stationaryDist P p) n1 n2 *
      ((P.lambda2 - P.mu) * coordEval (unitPerfPotential P p) n1 n2 -
        P.lambda2 * coordEval (unitPerfPotential P p) n1 (n2 + 1) +
        (n2 : ℝ) * P.mu)

/-- Paper intercept coefficient `b̄` in Eq. (16) (``) of `arXiv:2111.07070v1`, evaluated
on the normalized potential decomposition `g^(p) = R a + b` (`b = 0`). -/
noncomputable def paperBBar (P : SelfishMiningParams) (p : ℝ) : ℝ :=
  ∑ n1 ∈ Finset.range (P.m - 2), ∑ n2 ∈ Finset.Icc (n1 + 2) (P.m - 1),
    coordEval (stationaryDist P p) n1 n2 * P.mu

/-- Right-hand side `ā R + b̄` of Eq. (16) (``) in `arXiv:2111.07070v1`. -/
noncomputable def paperEq16RHS (P : SelfishMiningParams) (p : ℝ) : ℝ :=
  P.rewardPerBlock * paperABar P p + paperBBar P p

/-! ### 2. Exact structural gap identities -/

/-- Exact gauge invariance of `sensitivityKernel`: shifting any potential `g` by a constant
`c : ℝ` leaves `sensitivityKernel P R g s` unchanged, proving that the additive constant term in
`g^(p) = R a + b` contributes identically `0` to `dη^p / dp`. -/
theorem sensitivityKernel_add_const (P : SelfishMiningParams) (R : ℝ)
    (g : OmegaState P.m → ℝ) (c : ℝ) (s : OmegaState P.m) :
    sensitivityKernel P R (fun u ↦ g u + c) s = sensitivityKernel P R g s := by
  by_cases hs : inPartA1 P.m s = true
  · simp only [sensitivityKernel_of_inPartA1 _ _ _ hs]
    ring
  · have hfalse : inPartA1 P.m s = false := Bool.eq_false_iff.mpr hs
    simp [hfalse]

/-- Exact algebraic gap between the repaired performance difference formula and the paper's
unadjusted Eq. (13): `P.mu * (perfPotential P p (rootState P.m) - 1)` per Part A-1 state. -/
theorem repaired_eq13_sub_paperEq13RHS (P : SelfishMiningParams) {p p' : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) :
    avgProfit P p' - avgProfit P p - paperEq13RHS P p p' =
      (p' - p) * P.mu * (perfPotential P p (rootState P.m) - 1) *
        ∑ s ∈ Finset.univ.filter (fun s : OmegaState P.m ↦ inPartA1 P.m s = true),
          stationaryDist P p' s := by
  rw [repaired_eq13_nested_sum P hp hp', paperEq13RHS, ← mul_sub]
  have hdiff :
      (∑ n1 ∈ Finset.range (P.m - 2), ∑ n2 ∈ Finset.Icc (n1 + 2) (P.m - 1),
        coordEval (stationaryDist P p') n1 n2 *
          (P.mu * coordEval (perfPotential P p) 0 0 -
            (P.mu - P.lambda2) * coordEval (perfPotential P p) n1 n2 -
            P.lambda2 * coordEval (perfPotential P p) n1 (n2 + 1) +
            (n2 : ℝ) * P.rewardPerBlock * P.mu)) -
      (∑ n1 ∈ Finset.range (P.m - 2), ∑ n2 ∈ Finset.Icc (n1 + 2) (P.m - 1),
        coordEval (stationaryDist P p') n1 n2 *
          (P.mu - (P.mu - P.lambda2) * coordEval (perfPotential P p) n1 n2 -
            P.lambda2 * coordEval (perfPotential P p) n1 (n2 + 1) +
            (n2 : ℝ) * P.rewardPerBlock * P.mu)) =
      ∑ n1 ∈ Finset.range (P.m - 2), ∑ n2 ∈ Finset.Icc (n1 + 2) (P.m - 1),
        coordEval (stationaryDist P p') n1 n2 *
          (P.mu * (perfPotential P p (rootState P.m) - 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n1 _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n2 _ ↦ ?_
    rw [coordEval_root]
    ring
  rw [hdiff]
  have hnest := sum_partA1_eq_nested P.m (fun n1 n2 ↦
    coordEval (stationaryDist P p') n1 n2 * (P.mu * (perfPotential P p (rootState P.m) - 1)))
  have hcongr :
      ∑ s ∈ Finset.univ.filter (fun s : OmegaState P.m ↦ inPartA1 P.m s = true),
        coordEval (stationaryDist P p') s.n1 s.n2 *
          (P.mu * (perfPotential P p (rootState P.m) - 1)) =
      ∑ s ∈ Finset.univ.filter (fun s : OmegaState P.m ↦ inPartA1 P.m s = true),
        stationaryDist P p' s * (P.mu * (perfPotential P p (rootState P.m) - 1)) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [coordEval_state]
  rw [← hnest, hcongr, ← Finset.sum_mul]
  ring

/-- Exact algebraic gap between `avgProfitDeriv P p` and the paper's unadjusted Eq. (15). -/
theorem avgProfitDeriv_sub_paperEq15RHS (P : SelfishMiningParams) (p : ℝ) :
    avgProfitDeriv P p - paperEq15RHS P p =
      P.mu * (perfPotential P p (rootState P.m) - 1) *
        ∑ s ∈ Finset.univ.filter (fun s : OmegaState P.m ↦ inPartA1 P.m s = true),
          stationaryDist P p s := by
  rw [avgProfitDeriv_eq_nested_sum, paperEq15RHS]
  have hdiff :
      (∑ n1 ∈ Finset.range (P.m - 2), ∑ n2 ∈ Finset.Icc (n1 + 2) (P.m - 1),
        coordEval (stationaryDist P p) n1 n2 *
          (P.mu * coordEval (perfPotential P p) 0 0 -
            (P.mu - P.lambda2) * coordEval (perfPotential P p) n1 n2 -
            P.lambda2 * coordEval (perfPotential P p) n1 (n2 + 1) +
            (n2 : ℝ) * P.rewardPerBlock * P.mu)) -
      (∑ n1 ∈ Finset.range (P.m - 2), ∑ n2 ∈ Finset.Icc (n1 + 2) (P.m - 1),
        coordEval (stationaryDist P p) n1 n2 *
          (P.mu - (P.mu - P.lambda2) * coordEval (perfPotential P p) n1 n2 -
            P.lambda2 * coordEval (perfPotential P p) n1 (n2 + 1) +
            (n2 : ℝ) * P.rewardPerBlock * P.mu)) =
      ∑ n1 ∈ Finset.range (P.m - 2), ∑ n2 ∈ Finset.Icc (n1 + 2) (P.m - 1),
        coordEval (stationaryDist P p) n1 n2 *
          (P.mu * (perfPotential P p (rootState P.m) - 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n1 _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n2 _ ↦ ?_
    rw [coordEval_root]
    ring
  rw [hdiff]
  have hnest := sum_partA1_eq_nested P.m (fun n1 n2 ↦
    coordEval (stationaryDist P p) n1 n2 * (P.mu * (perfPotential P p (rootState P.m) - 1)))
  have hcongr :
      ∑ s ∈ Finset.univ.filter (fun s : OmegaState P.m ↦ inPartA1 P.m s = true),
        coordEval (stationaryDist P p) s.n1 s.n2 *
          (P.mu * (perfPotential P p (rootState P.m) - 1)) =
      ∑ s ∈ Finset.univ.filter (fun s : OmegaState P.m ↦ inPartA1 P.m s = true),
        stationaryDist P p s * (P.mu * (perfPotential P p (rootState P.m) - 1)) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [coordEval_state]
  rw [← hnest, hcongr, ← Finset.sum_mul]
  ring

/-- Identity `paperEq16RHS P p = paperEq15RHS P p` under the normalized potential decomposition
`perfPotential P p = P.rewardPerBlock • unitPerfPotential P p`. -/
theorem paperEq16RHS_eq_paperEq15RHS (P : SelfishMiningParams) (p : ℝ) :
    paperEq16RHS P p = paperEq15RHS P p := by
  simp only [paperEq16RHS, paperABar, paperBBar, paperEq15RHS, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n1 _ ↦ Finset.sum_congr rfl fun n2 _ ↦ ?_
  have h1 : coordEval (perfPotential P p) n1 n2 =
      P.rewardPerBlock * coordEval (unitPerfPotential P p) n1 n2 := by
    rw [perfPotential_eq_rewardPerBlock_smul]
    simp only [coordEval_def, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have h2 : coordEval (perfPotential P p) n1 (n2 + 1) =
      P.rewardPerBlock * coordEval (unitPerfPotential P p) n1 (n2 + 1) := by
    rw [perfPotential_eq_rewardPerBlock_smul]
    simp only [coordEval_def, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [h1, h2]
  ring

/-- Exact expression for `paperBBar P p` as `P.mu` times the stationary mass of Part A-1. -/
theorem paperBBar_eq (P : SelfishMiningParams) (p : ℝ) :
    paperBBar P p =
      P.mu * ∑ s ∈ Finset.univ.filter (fun s : OmegaState P.m ↦ inPartA1 P.m s = true),
        stationaryDist P p s := by
  rw [paperBBar]
  have hnest := sum_partA1_eq_nested P.m (fun n1 n2 ↦ coordEval (stationaryDist P p) n1 n2 * P.mu)
  have hcongr :
      ∑ s ∈ Finset.univ.filter (fun s : OmegaState P.m ↦ inPartA1 P.m s = true),
        coordEval (stationaryDist P p) s.n1 s.n2 * P.mu =
      ∑ s ∈ Finset.univ.filter (fun s : OmegaState P.m ↦ inPartA1 P.m s = true),
        stationaryDist P p s * P.mu := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [coordEval_state]
  rw [← hnest, hcongr, ← Finset.sum_mul, mul_comm]

/-- For every `P : SelfishMiningParams` and every interior/left-boundary policy `p ∈ [0, 1)`, the
paper's intercept `paperBBar P p` is strictly positive (`0 < paperBBar P p`), whereas the true
constant term in `avgProfitDeriv P p` is identically `0`. -/
theorem paperBBar_pos_of_lt_one (P : SelfishMiningParams) {p : ℝ}
    (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    0 < paperBBar P p := by
  rw [paperBBar_eq]
  have hm5 := P.hm
  let s02 : OmegaState P.m :=
    { n1 := 0
      n2 := 2
      hn1 := by omega
      hn2_lower := fun h ↦ absurd h (by omega)
      hn2_upper := by omega }
  have hs02_mem :
      s02 ∈ Finset.univ.filter (fun s : OmegaState P.m ↦ inPartA1 P.m s = true) := by
    rw [Finset.mem_filter, inPartA1_eq_true_iff]
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩ <;> · dsimp [s02]; omega
  have hpos_s02 : 0 < stationaryDist P p s02 := stationaryDist_pos_of_lt_one P hp s02
  have hle :
      stationaryDist P p s02 ≤
        ∑ s ∈ Finset.univ.filter (fun s : OmegaState P.m ↦ inPartA1 P.m s = true),
          stationaryDist P p s :=
    Finset.single_le_sum
      (fun s _ ↦ (isProbDist_stationaryDist P p).nonneg s) hs02_mem
  exact mul_pos P.hmu (lt_of_lt_of_le hpos_s02 hle)

/-! ### 3. Rational evaluators for unadjusted paper sensitivity quantities -/

/-- Rational coordinate evaluator matching `coordEval`. -/
def coordEvalRat (m : ℕ) (v : ℕ → ℕ → ℚ) (n1 n2 : ℕ) : ℚ :=
  if n1 ≤ m + 2 ∧ (2 ≤ n1 → n1 - 2 ≤ n2) ∧ n2 ≤ m then v n1 n2 else 0

private lemma coordEvalRat_eq (m : ℕ) (v : ℕ → ℕ → ℚ) {f : OmegaState m → ℝ}
    (hf : ∀ s : OmegaState m, f s = ((v s.n1 s.n2 : ℚ) : ℝ)) (n1 n2 : ℕ) :
    ((coordEvalRat m v n1 n2 : ℚ) : ℝ) = coordEval f n1 n2 := by
  simp only [coordEvalRat, coordEval_def]
  split_ifs with h
  · exact (hf ⟨n1, n2, h.1, h.2.1, h.2.2⟩).symm
  · exact Rat.cast_zero

/-- Rational evaluator for the paper's unadjusted slope coefficient `paperABar`. -/
def paperABarRat (m : ℕ) (lam2 mu : ℚ) (w a : ℕ → ℕ → ℚ) : ℚ :=
  (∑ n1 ∈ Finset.range (m - 2), ∑ n2 ∈ Finset.Icc (n1 + 2) (m - 1),
    coordEvalRat m w n1 n2 *
      ((lam2 - mu) * coordEvalRat m a n1 n2 -
        lam2 * coordEvalRat m a n1 (n2 + 1) +
        (n2 : ℚ) * mu)) / totalWeightRat m w

/-- Rational evaluator for the paper's unadjusted intercept `paperBBar`. -/
def paperBBarRat (m : ℕ) (mu : ℚ) (w : ℕ → ℕ → ℚ) : ℚ :=
  (∑ n1 ∈ Finset.range (m - 2), ∑ n2 ∈ Finset.Icc (n1 + 2) (m - 1),
    coordEvalRat m w n1 n2 * mu) / totalWeightRat m w

/-- Rational evaluator for the paper's unadjusted Eq. (15)/(16) derivative `ā R + b̄`. -/
def paperEq15RHSRat (m : ℕ) (lam2 mu R : ℚ) (w a : ℕ → ℕ → ℚ) : ℚ :=
  R * paperABarRat m lam2 mu w a + paperBBarRat m mu w

/-- Rational evaluator for the paper's unadjusted Eq. (14) difference quotient. -/
def paperEq14RHSRat (m : ℕ) (lam2 mu R : ℚ) (w' a : ℕ → ℕ → ℚ) : ℚ :=
  R * paperABarRat m lam2 mu w' a + paperBBarRat m mu w'

/-- Rational evaluator for the paper's unadjusted Eq. (13) performance difference. -/
def paperEq13RHSRat (m : ℕ) (lam2 mu R p p' : ℚ) (w' a : ℕ → ℕ → ℚ) : ℚ :=
  (p' - p) * paperEq14RHSRat m lam2 mu R w' a

private lemma coordEval_perfPotential_eq_rat (P : SelfishMiningParams) (p : ℝ) (R : ℚ)
    (a : ℕ → ℕ → ℚ) (hR : P.rewardPerBlock = (R : ℝ))
    (ha : ∀ s : OmegaState P.m, unitPerfPotential P p s = ((a s.n1 s.n2 : ℚ) : ℝ))
    (n1 n2 : ℕ) :
    coordEval (perfPotential P p) n1 n2 =
      ((R * coordEvalRat P.m a n1 n2 : ℚ) : ℝ) := by
  have hperf : ∀ s : OmegaState P.m,
      perfPotential P p s = ((R * a s.n1 s.n2 : ℚ) : ℝ) := by
    intro s
    rw [perfPotential_eq_rewardPerBlock_smul, Pi.smul_apply, smul_eq_mul, hR, ha s, Rat.cast_mul]
  rw [← coordEvalRat_eq P.m (fun i j ↦ R * a i j) hperf]
  simp only [coordEvalRat]
  split_ifs <;> simp

private lemma coordEval_stationaryDist_eq_rat (P : SelfishMiningParams) (p : ℝ)
    (w : ℕ → ℕ → ℚ)
    (hw : ∀ s : OmegaState P.m,
      stationaryDist P p s = ((w s.n1 s.n2 / totalWeightRat P.m w : ℚ) : ℝ))
    (n1 n2 : ℕ) :
    coordEval (stationaryDist P p) n1 n2 =
      ((coordEvalRat P.m w n1 n2 / totalWeightRat P.m w : ℚ) : ℝ) := by
  rw [← coordEvalRat_eq P.m (fun i j ↦ w i j / totalWeightRat P.m w) hw]
  simp only [coordEvalRat]
  split_ifs <;> simp

/-- Rational evaluation of `paperABar P p`. -/
theorem paperABar_eq_rat (P : SelfishMiningParams) (p : ℝ) (lam2 mu : ℚ)
    (w a : ℕ → ℕ → ℚ) (h2 : P.lambda2 = (lam2 : ℝ)) (h3 : P.mu = (mu : ℝ))
    (hw : ∀ s : OmegaState P.m,
      stationaryDist P p s = ((w s.n1 s.n2 / totalWeightRat P.m w : ℚ) : ℝ))
    (ha : ∀ s : OmegaState P.m,
      unitPerfPotential P p s = ((a s.n1 s.n2 : ℚ) : ℝ)) :
    paperABar P p = ((paperABarRat P.m lam2 mu w a : ℚ) : ℝ) := by
  simp only [paperABar, paperABarRat, Rat.cast_div, Rat.cast_sum, Rat.cast_mul, Rat.cast_sub,
    Rat.cast_add, Rat.cast_natCast, coordEval_stationaryDist_eq_rat P p w hw,
    ← coordEvalRat_eq P.m a ha, h2, h3]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]

/-- Rational evaluation of `paperBBar P p`. -/
theorem paperBBar_eq_rat (P : SelfishMiningParams) (p : ℝ) (mu : ℚ)
    (w : ℕ → ℕ → ℚ) (h3 : P.mu = (mu : ℝ))
    (hw : ∀ s : OmegaState P.m,
      stationaryDist P p s = ((w s.n1 s.n2 / totalWeightRat P.m w : ℚ) : ℝ)) :
    paperBBar P p = ((paperBBarRat P.m mu w : ℚ) : ℝ) := by
  simp only [paperBBar, paperBBarRat, Rat.cast_div, Rat.cast_sum, Rat.cast_mul,
    coordEval_stationaryDist_eq_rat P p w hw, h3]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]

/-- Rational evaluation of `paperEq14RHS P (p : ℝ) (p' : ℝ)`. -/
theorem paperEq14RHS_eq_rat (P : SelfishMiningParams) (p p' : ℚ)
    (lam2 mu R : ℚ) (w' a : ℕ → ℕ → ℚ)
    (h2 : P.lambda2 = (lam2 : ℝ)) (h3 : P.mu = (mu : ℝ))
    (hR : P.rewardPerBlock = (R : ℝ))
    (hw' : ∀ s : OmegaState P.m,
      stationaryDist P (p' : ℝ) s = ((w' s.n1 s.n2 / totalWeightRat P.m w' : ℚ) : ℝ))
    (ha : ∀ s : OmegaState P.m,
      unitPerfPotential P (p : ℝ) s = ((a s.n1 s.n2 : ℚ) : ℝ)) :
    paperEq14RHS P (p : ℝ) (p' : ℝ) =
      ((paperEq14RHSRat P.m lam2 mu R w' a : ℚ) : ℝ) := by
  simp only [paperEq14RHS, paperEq14RHSRat, paperABarRat, paperBBarRat,
    Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_sum, Rat.cast_sub, Rat.cast_natCast,
    coordEval_stationaryDist_eq_rat P (p' : ℝ) w' hw',
    coordEval_perfPotential_eq_rat P (p : ℝ) R a hR ha, h2, h3, hR]
  simp_rw [div_mul_eq_mul_div]
  simp_rw [← Finset.sum_div]
  rw [mul_div_assoc', ← add_div]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n1 _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n2 _ ↦ ?_
  ring

/-- Rational evaluation of `paperEq13RHS P (p : ℝ) (p' : ℝ)`. -/
theorem paperEq13RHS_eq_rat (P : SelfishMiningParams) (p p' : ℚ)
    (lam2 mu R : ℚ) (w' a : ℕ → ℕ → ℚ)
    (h2 : P.lambda2 = (lam2 : ℝ)) (h3 : P.mu = (mu : ℝ))
    (hR : P.rewardPerBlock = (R : ℝ))
    (hw' : ∀ s : OmegaState P.m,
      stationaryDist P (p' : ℝ) s = ((w' s.n1 s.n2 / totalWeightRat P.m w' : ℚ) : ℝ))
    (ha : ∀ s : OmegaState P.m,
      unitPerfPotential P (p : ℝ) s = ((a s.n1 s.n2 : ℚ) : ℝ)) :
    paperEq13RHS P (p : ℝ) (p' : ℝ) =
      ((paperEq13RHSRat P.m lam2 mu R p p' w' a : ℚ) : ℝ) := by
  have h14 : paperEq13RHS P (p : ℝ) (p' : ℝ) =
      ((p' : ℝ) - (p : ℝ)) * paperEq14RHS P (p : ℝ) (p' : ℝ) := rfl
  rw [h14, paperEq14RHS_eq_rat P p p' lam2 mu R w' a h2 h3 hR hw' ha]
  simp only [paperEq13RHSRat, Rat.cast_mul, Rat.cast_sub]

/-! ### 4. Formal refutations on honest-majority parameter instances -/

private def partA1MassRat (m : ℕ) (w : ℕ → ℕ → ℚ) : ℚ :=
  (∑ n1 ∈ Finset.range (m - 2), ∑ n2 ∈ Finset.Icc (n1 + 2) (m - 1),
    coordEvalRat m w n1 n2) / totalWeightRat m w

private lemma sum_partA1_stationaryDist_eq_rat (P : SelfishMiningParams) (p : ℝ)
    (w : ℕ → ℕ → ℚ)
    (hw : ∀ s : OmegaState P.m,
      stationaryDist P p s = ((w s.n1 s.n2 / totalWeightRat P.m w : ℚ) : ℝ)) :
    (∑ s ∈ Finset.univ.filter (fun s : OmegaState P.m ↦ inPartA1 P.m s = true),
      stationaryDist P p s) = ((partA1MassRat P.m w : ℚ) : ℝ) := by
  have hcongr :
      ∑ s ∈ Finset.univ.filter (fun s : OmegaState P.m ↦ inPartA1 P.m s = true),
        stationaryDist P p s =
      ∑ s ∈ Finset.univ.filter (fun s : OmegaState P.m ↦ inPartA1 P.m s = true),
        coordEval (stationaryDist P p) s.n1 s.n2 := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [coordEval_state]
  rw [hcongr, sum_partA1_eq_nested]
  simp only [partA1MassRat, coordEval_stationaryDist_eq_rat P p w hw,
    Rat.cast_div, Rat.cast_sum, ← Finset.sum_div]

private theorem check_wAHalf_counter :
    checkStationaryRat 5 (11 / 10) 1 (1 / 2) (1 / 2) wAHalfTable = true := by
  decide +kernel

private theorem check_wA1_counter :
    checkStationaryRat 5 (11 / 10) 1 (1 / 2) 1 wA1Table = true := by
  decide +kernel

private theorem val_uAHalf :
    unitAvgProfitRat 5 (1 / 2) (1 / 2) wAHalfTable =
      5302343847057539857462125 / 42926488124659465907658646 := by
  decide +kernel

private theorem val_uA0 :
    unitAvgProfitRat 5 (1 / 2) 0 wA0Table = 427027254478125 / 3446540180705302 := by
  decide +kernel

private theorem val_massAHalf :
    partA1MassRat 5 wAHalfTable =
      1496059346910724614144000 / 21463244062329732953829323 := by
  decide +kernel

private theorem val_aA0_root :
    aA0Table 0 0 = 837494405957932227920806693750 / 80180814716208916410821653650627 := by
  decide +kernel

private theorem check_eq13_counter :
    (10 : ℚ) * (unitAvgProfitRat 5 (1 / 2) (1 / 2) wAHalfTable -
        unitAvgProfitRat 5 (1 / 2) 0 wA0Table) < 0 ∧
      0 < (10 : ℚ) * (unitAvgProfitRat 5 (1 / 2) (1 / 2) wAHalfTable -
          unitAvgProfitRat 5 (1 / 2) 0 wA0Table) -
        (1 / 2 : ℚ) * (1 / 2 : ℚ) * (10 * aA0Table 0 0 - 1) * partA1MassRat 5 wAHalfTable := by
  rw [val_uAHalf, val_uA0, val_massAHalf, val_aA0_root]
  norm_num

private theorem check_eq15_counter :
    correctedABarRat 5 1 (1 / 2) wA0Table aA0Table < 0 ∧
      0 < paperEq15RHSRat 5 1 (1 / 2) 10 wA0Table aA0Table := by
  decide +kernel

private theorem check_thm2_A :
    paperABarRat 5 1 (1 / 2) wA0Table aA0Table ≠ 0 ∧
      -paperBBarRat 5 (1 / 2) wA0Table / paperABarRat 5 1 (1 / 2) wA0Table aA0Table < 30 ∧
      unitAvgProfitRat 5 (1 / 2) (1 / 2) wAHalfTable <
        unitAvgProfitRat 5 (1 / 2) 0 wA0Table := by
  decide +kernel

private theorem check_thm2_B :
    paperABarRat 5 1 (1 / 10) wB0Table aB0Table ≠ 0 ∧
      -paperBBarRat 5 (1 / 10) wB0Table / paperABarRat 5 1 (1 / 10) wB0Table aB0Table < 100 := by
  decide +kernel

private theorem check_thm3_A :
    paperABarRat 5 1 (1 / 2) wA0Table aA0Table ≠ 0 ∧
      (10 : ℚ) <
        -paperBBarRat 5 (1 / 2) wA0Table / paperABarRat 5 1 (1 / 2) wA0Table aA0Table ∧
      unitAvgProfitRat 5 (1 / 2) 0 wA0Table < unitAvgProfitRat 5 (1 / 2) 1 wA1Table := by
  decide +kernel

private theorem check_thm3_zero :
    paperABarRat 5 1 (1 / 2) wA0Table aA0Table ≠ 0 ∧
      (0 : ℚ) <
        -paperBBarRat 5 (1 / 2) wA0Table / paperABarRat 5 1 (1 / 2) wA0Table aA0Table := by
  decide +kernel

/-- Exact paper threshold `-b̄_paper(0) / ā_paper(0)` for `counterexampleAParams` at `p = 0`. -/
def counterexampleAR0 : ℚ :=
  -paperBBarRat 5 (1 / 2) wA0Table / paperABarRat 5 1 (1 / 2) wA0Table aA0Table

private theorem check_thm4_A :
    0 < counterexampleAR0 ∧
      unitAvgProfitRat 5 (1 / 2) (1 / 2) wAHalfTable <
        unitAvgProfitRat 5 (1 / 2) 0 wA0Table ∧
      unitAvgProfitRat 5 (1 / 2) 0 wA0Table < unitAvgProfitRat 5 (1 / 2) 1 wA1Table := by
  decide +kernel

/-- Positivity of the exact threshold `counterexampleAR0`. -/
theorem counterexampleAR0_pos : (0 : ℚ) < counterexampleAR0 :=
  check_thm4_A.1

private lemma counterexampleA_m (rB rF : ℝ) (hrB : 0 ≤ rB) (hrF : 0 ≤ rF) :
    (counterexampleAParams rB rF hrB hrF).m = 5 := rfl

private lemma counterexampleA_mu (rB rF : ℝ) (hrB : 0 ≤ rB) (hrF : 0 ≤ rF) :
    (counterexampleAParams rB rF hrB hrF).mu = ((1 / 2 : ℚ) : ℝ) := by
  change (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ)
  norm_num

private lemma counterexampleA_lambda1 (rB rF : ℝ) (hrB : 0 ≤ rB) (hrF : 0 ≤ rF) :
    (counterexampleAParams rB rF hrB hrF).lambda1 = ((11 / 10 : ℚ) : ℝ) := by
  rw [SelfishMiningParams.lambda1_def]
  change (6 / 5 : ℝ) - 1 / 10 = ((11 / 10 : ℚ) : ℝ)
  norm_num

private lemma counterexampleA_lambda2 (rB rF : ℝ) (hrB : 0 ≤ rB) (hrF : 0 ≤ rF) :
    (counterexampleAParams rB rF hrB hrF).lambda2 = ((1 : ℚ) : ℝ) := by
  rw [SelfishMiningParams.lambda2_def]
  change ((4 / 5 : ℝ) + 1 / 10) * (1 + 1 / 9) = ((1 : ℚ) : ℝ)
  norm_num

private lemma counterexampleA_rewardPerBlock (rB rF : ℝ) (hrB : 0 ≤ rB) (hrF : 0 ≤ rF) :
    (counterexampleAParams rB rF hrB hrF).rewardPerBlock = rB + rF :=
  SelfishMiningParams.rewardPerBlock_def _

private lemma counterexampleB_mu (rB rF : ℝ) (hrB : 0 ≤ rB) (hrF : 0 ≤ rF) :
    (counterexampleBParams rB rF hrB hrF).mu = ((1 / 10 : ℚ) : ℝ) := by
  change (1 / 10 : ℝ) = ((1 / 10 : ℚ) : ℝ)
  norm_num

private lemma counterexampleB_lambda2 (rB rF : ℝ) (hrB : 0 ≤ rB) (hrF : 0 ≤ rF) :
    (counterexampleBParams rB rF hrB hrF).lambda2 = ((1 : ℚ) : ℝ) := by
  rw [SelfishMiningParams.lambda2_def]
  change ((4 / 5 : ℝ) + 1 / 10) * (1 + 1 / 9) = ((1 : ℚ) : ℝ)
  norm_num

private lemma counterexampleB_rewardPerBlock (rB rF : ℝ) (hrB : 0 ≤ rB) (hrF : 0 ≤ rF) :
    (counterexampleBParams rB rF hrB hrF).rewardPerBlock = rB + rF :=
  SelfishMiningParams.rewardPerBlock_def _

private lemma strictMono_rewardPerBlock : strictMonoParams.rewardPerBlock = 1 := by
  rw [SelfishMiningParams.rewardPerBlock_def]
  change (1 : ℝ) + 0 = 1
  norm_num

private lemma strictMono_costRate_pos : 0 < strictMonoParams.costRate := by
  rw [SelfishMiningParams.costRate_def]
  change 0 < ((4 / 5 : ℝ) + 1 / 10) * (1 / 2 + 1 / 2 * (1 + 1 / 9))
  norm_num

private lemma interiorMax_rewardPerBlock : interiorMaxParams.rewardPerBlock = 1 := by
  rw [SelfishMiningParams.rewardPerBlock_def]
  change (1 : ℝ) + 0 = 1
  norm_num

private lemma zeroReward_rewardPerBlock : zeroRewardParams.rewardPerBlock = 0 := by
  rw [SelfishMiningParams.rewardPerBlock_def]
  change (0 : ℝ) + 0 = 0
  norm_num

private lemma zeroReward_mu : zeroRewardParams.mu = ((1 / 2 : ℚ) : ℝ) := by
  change (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ)
  norm_num

private lemma zeroReward_lambda2 : zeroRewardParams.lambda2 = ((1 : ℚ) : ℝ) := by
  rw [SelfishMiningParams.lambda2_def]
  change ((4 / 5 : ℝ) + 1 / 10) * (1 + 1 / 9) = ((1 : ℚ) : ℝ)
  norm_num

/-- Certified stationary distribution of `counterexampleAParams` at `p = 1/2`. -/
theorem stationaryDist_counterexampleA_half (rB rF : ℝ) (hrB : 0 ≤ rB) (hrF : 0 ≤ rF)
    (s : OmegaState 5) :
    stationaryDist (counterexampleAParams rB rF hrB hrF) (1 / 2) s =
      ((wAHalfTable s.n1 s.n2 / totalWeightRat 5 wAHalfTable : ℚ) : ℝ) := by
  have h := stationaryDist_eq_of_checkStationaryRat (counterexampleAParams rB rF hrB hrF)
    (11 / 10) 1 (1 / 2) (1 / 2) wAHalfTable
    (counterexampleA_lambda1 rB rF hrB hrF)
    (counterexampleA_lambda2 rB rF hrB hrF)
    (counterexampleA_mu rB rF hrB hrF)
    (by norm_num) (by norm_num) check_wAHalf_counter s
  have hm : totalWeightRat (counterexampleAParams rB rF hrB hrF).m wAHalfTable =
      totalWeightRat 5 wAHalfTable := by
    rw [counterexampleA_m]
  rw [hm] at h
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h

/-- Certified stationary distribution of `counterexampleAParams` at `p = 1`. -/
theorem stationaryDist_counterexampleA_one (rB rF : ℝ) (hrB : 0 ≤ rB) (hrF : 0 ≤ rF)
    (s : OmegaState 5) :
    stationaryDist (counterexampleAParams rB rF hrB hrF) 1 s =
      ((wA1Table s.n1 s.n2 / totalWeightRat 5 wA1Table : ℚ) : ℝ) := by
  have h := stationaryDist_eq_of_checkStationaryRat (counterexampleAParams rB rF hrB hrF)
    (11 / 10) 1 (1 / 2) 1 wA1Table
    (counterexampleA_lambda1 rB rF hrB hrF)
    (counterexampleA_lambda2 rB rF hrB hrF)
    (counterexampleA_mu rB rF hrB hrF)
    (by norm_num) (by norm_num) check_wA1_counter s
  have hm : totalWeightRat (counterexampleAParams rB rF hrB hrF).m wA1Table =
      totalWeightRat 5 wA1Table := by
    rw [counterexampleA_m]
  rw [hm] at h
  simpa only [Rat.cast_one] using h

private lemma paperABar_counterexampleA_zero (rB rF : ℝ) (hrB : 0 ≤ rB) (hrF : 0 ≤ rF) :
    paperABar (counterexampleAParams rB rF hrB hrF) 0 =
      ((paperABarRat 5 1 (1 / 2) wA0Table aA0Table : ℚ) : ℝ) :=
  paperABar_eq_rat (counterexampleAParams rB rF hrB hrF) 0 1 (1 / 2) wA0Table aA0Table
    (counterexampleA_lambda2 rB rF hrB hrF)
    (counterexampleA_mu rB rF hrB hrF)
    (stationaryDist_counterexampleA_zero rB rF hrB hrF)
    (unitPerfPotential_counterexampleA_zero rB rF hrB hrF)

private lemma paperBBar_counterexampleA_zero (rB rF : ℝ) (hrB : 0 ≤ rB) (hrF : 0 ≤ rF) :
    paperBBar (counterexampleAParams rB rF hrB hrF) 0 =
      ((paperBBarRat 5 (1 / 2) wA0Table : ℚ) : ℝ) :=
  paperBBar_eq_rat (counterexampleAParams rB rF hrB hrF) 0 (1 / 2) wA0Table
    (counterexampleA_mu rB rF hrB hrF)
    (stationaryDist_counterexampleA_zero rB rF hrB hrF)

private lemma paperABar_counterexampleB_zero (rB rF : ℝ) (hrB : 0 ≤ rB) (hrF : 0 ≤ rF) :
    paperABar (counterexampleBParams rB rF hrB hrF) 0 =
      ((paperABarRat 5 1 (1 / 10) wB0Table aB0Table : ℚ) : ℝ) :=
  paperABar_eq_rat (counterexampleBParams rB rF hrB hrF) 0 1 (1 / 10) wB0Table aB0Table
    (counterexampleB_lambda2 rB rF hrB hrF)
    (counterexampleB_mu rB rF hrB hrF)
    (stationaryDist_counterexampleB_zero rB rF hrB hrF)
    (unitPerfPotential_counterexampleB_zero rB rF hrB hrF)

private lemma paperBBar_counterexampleB_zero (rB rF : ℝ) (hrB : 0 ≤ rB) (hrF : 0 ≤ rF) :
    paperBBar (counterexampleBParams rB rF hrB hrF) 0 =
      ((paperBBarRat 5 (1 / 10) wB0Table : ℚ) : ℝ) :=
  paperBBar_eq_rat (counterexampleBParams rB rF hrB hrF) 0 (1 / 10) wB0Table
    (counterexampleB_mu rB rF hrB hrF)
    (stationaryDist_counterexampleB_zero rB rF hrB hrF)

/-- Formal refutation of unadjusted Eq. (13) (``) on an honest-majority instance:
at `R = 10`, `avgProfit P (1/2) - avgProfit P 0 < 0` whereas `paperEq13RHS P 0 (1/2) > 0`. -/
theorem refute_paperEq13 :
    let P := counterexampleAParams 10 0 (by norm_num) (by norm_num)
    P.IsHonestMajority ∧ 0 < P.rewardPerBlock ∧ 0 < P.costRate ∧
      avgProfit P (1 / 2) - avgProfit P 0 < 0 ∧ 0 < paperEq13RHS P 0 (1 / 2) ∧
      avgProfit P (1 / 2) - avgProfit P 0 ≠ paperEq13RHS P 0 (1 / 2) := by
  intro P
  have hhm : P.IsHonestMajority :=
    isHonestMajority_counterexampleAParams 10 0 (by norm_num) (by norm_num)
  have hR : P.rewardPerBlock = 10 := by
    rw [counterexampleA_rewardPerBlock]
    norm_num
  have hC : 0 < P.costRate := by
    rw [costRate_counterexampleAParams]
    norm_num
  have hmu : P.mu = ((1 / 2 : ℚ) : ℝ) := counterexampleA_mu 10 0 (by norm_num) (by norm_num)
  have hwH : ∀ s : OmegaState P.m,
      stationaryDist P (1 / 2) s =
        ((wAHalfTable s.n1 s.n2 / totalWeightRat P.m wAHalfTable : ℚ) : ℝ) :=
    stationaryDist_counterexampleA_half 10 0 (by norm_num) (by norm_num)
  have hroot : perfPotential P 0 (rootState P.m) = ((10 * aA0Table 0 0 : ℚ) : ℝ) := by
    rw [perfPotential_eq_rewardPerBlock_smul, Pi.smul_apply, smul_eq_mul, hR]
    have hpot : unitPerfPotential P 0 (rootState P.m) = ((aA0Table 0 0 : ℚ) : ℝ) :=
      unitPerfPotential_counterexampleA_zero 10 0 (by norm_num) (by norm_num) (rootState 5)
    rw [hpot]
    push_cast
    ring
  have hmass :
      (∑ s ∈ Finset.univ.filter (fun s : OmegaState P.m ↦ inPartA1 P.m s = true),
        stationaryDist P (1 / 2) s) = ((partA1MassRat 5 wAHalfTable : ℚ) : ℝ) :=
    sum_partA1_stationaryDist_eq_rat P (1 / 2) wAHalfTable hwH
  have hdiff :
      avgProfit P (1 / 2) - avgProfit P 0 =
        (((10 : ℚ) * (unitAvgProfitRat 5 (1 / 2) (1 / 2) wAHalfTable -
          unitAvgProfitRat 5 (1 / 2) 0 wA0Table) : ℚ) : ℝ) := by
    rw [avgProfit_eq_affine P (1 / 2), avgProfit_eq_affine P 0,
      show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num,
      unitAvgProfit_counterexampleA_half, unitAvgProfit_counterexampleA_zero, hR]
    push_cast
    ring
  have hgap := repaired_eq13_sub_paperEq13RHS P
    (p := 0) (p' := 1 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hgap_val :
      (1 / 2 - 0) * P.mu * (perfPotential P 0 (rootState P.m) - 1) *
        (∑ s ∈ Finset.univ.filter (fun s : OmegaState P.m ↦ inPartA1 P.m s = true),
          stationaryDist P (1 / 2) s) =
      (((1 / 2 : ℚ) * (1 / 2 : ℚ) * (10 * aA0Table 0 0 - 1) *
        partA1MassRat 5 wAHalfTable : ℚ) : ℝ) := by
    rw [hmu, hroot, hmass]
    push_cast
    ring
  have heq13 :
      paperEq13RHS P 0 (1 / 2) =
        (((10 : ℚ) * (unitAvgProfitRat 5 (1 / 2) (1 / 2) wAHalfTable -
            unitAvgProfitRat 5 (1 / 2) 0 wA0Table) -
          (1 / 2 : ℚ) * (1 / 2 : ℚ) * (10 * aA0Table 0 0 - 1) *
            partA1MassRat 5 wAHalfTable : ℚ) : ℝ) := by
    have hsub : paperEq13RHS P 0 (1 / 2) =
        (avgProfit P (1 / 2) - avgProfit P 0) -
          (1 / 2 - 0) * P.mu * (perfPotential P 0 (rootState P.m) - 1) *
            (∑ s ∈ Finset.univ.filter (fun s : OmegaState P.m ↦ inPartA1 P.m s = true),
              stationaryDist P (1 / 2) s) := by
      linarith [hgap]
    rw [hsub, hdiff, hgap_val]
    push_cast
    ring
  have h1 : avgProfit P (1 / 2) - avgProfit P 0 < 0 := by
    rw [hdiff]
    exact_mod_cast check_eq13_counter.1
  have h2 : 0 < paperEq13RHS P 0 (1 / 2) := by
    rw [heq13]
    exact_mod_cast check_eq13_counter.2
  refine ⟨hhm, by rw [hR]; norm_num, hC, h1, h2, by linarith⟩

/-- Formal refutation of unadjusted Eq. (14) on an honest-majority instance:
at `R = 10`, `(avgProfit P (1/2) - avgProfit P 0) / (1/2 - 0) < 0` whereas
`paperEq14RHS P 0 (1/2) > 0`. -/
theorem refute_paperEq14 :
    let P := counterexampleAParams 10 0 (by norm_num) (by norm_num)
    P.IsHonestMajority ∧ 0 < P.rewardPerBlock ∧ 0 < P.costRate ∧
      (avgProfit P (1 / 2) - avgProfit P 0) / (1 / 2 - 0) < 0 ∧
      0 < paperEq14RHS P 0 (1 / 2) ∧
      (avgProfit P (1 / 2) - avgProfit P 0) / (1 / 2 - 0) ≠ paperEq14RHS P 0 (1 / 2) := by
  intro P
  obtain ⟨hhm, hR, hC, hdiff, h13, _⟩ := refute_paperEq13
  have heq14 : paperEq14RHS P 0 (1 / 2) = 2 * paperEq13RHS P 0 (1 / 2) := by
    have h : paperEq13RHS P 0 (1 / 2) = (1 / 2 - 0) * paperEq14RHS P 0 (1 / 2) := rfl
    linarith
  have hquo :
      (avgProfit P (1 / 2) - avgProfit P 0) / (1 / 2 - 0) =
        2 * (avgProfit P (1 / 2) - avgProfit P 0) := by
    ring
  rw [heq14, hquo]
  exact ⟨hhm, hR, hC, by linarith, by linarith, by linarith⟩

/-- Formal refutation of unadjusted Eqs. (15)–(16) on an honest-majority instance:
at `R = 10` and `p = 0`, `avgProfitDeriv P 0 < 0` whereas both `paperEq15RHS P 0 > 0` and
`paperEq16RHS P 0 > 0`. -/
theorem refute_paperEq15_and_eq16 :
    let P := counterexampleAParams 10 0 (by norm_num) (by norm_num)
    P.IsHonestMajority ∧ 0 < P.rewardPerBlock ∧ 0 < P.costRate ∧
      avgProfitDeriv P 0 < 0 ∧ 0 < paperEq15RHS P 0 ∧ 0 < paperEq16RHS P 0 ∧
      avgProfitDeriv P 0 ≠ paperEq15RHS P 0 ∧ avgProfitDeriv P 0 ≠ paperEq16RHS P 0 := by
  intro P
  have hhm : P.IsHonestMajority :=
    isHonestMajority_counterexampleAParams 10 0 (by norm_num) (by norm_num)
  have hR : P.rewardPerBlock = ((10 : ℚ) : ℝ) := by
    rw [counterexampleA_rewardPerBlock]
    norm_num
  have hC : 0 < P.costRate := by
    rw [costRate_counterexampleAParams]
    norm_num
  have hca : correctedABar P 0 = ((correctedABarRat 5 1 (1 / 2) wA0Table aA0Table : ℚ) : ℝ) := by
    have h := correctedABar_eq_of_checkUnitPotentialRat P (11 / 10) 1 (1 / 2) 0 wA0Table aA0Table
      (counterexampleA_lambda1 10 0 (by norm_num) (by norm_num))
      (counterexampleA_lambda2 10 0 (by norm_num) (by norm_num))
      (counterexampleA_mu 10 0 (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)
      (by decide +kernel)
    rw [counterexampleA_m] at h
    simpa only [Rat.cast_zero] using h
  have ha_pap := paperABar_counterexampleA_zero 10 0 (by norm_num) (by norm_num)
  have hb_pap := paperBBar_counterexampleA_zero 10 0 (by norm_num) (by norm_num)
  have hderiv : avgProfitDeriv P 0 < 0 := by
    rw [avgProfitDeriv_eq_rewardPerBlock_mul, hR, hca]
    have hneg : correctedABarRat 5 1 (1 / 2) wA0Table aA0Table < 0 := check_eq15_counter.1
    exact mul_neg_of_pos_of_neg (by norm_num) (by exact_mod_cast hneg)
  have heq16 : 0 < paperEq16RHS P 0 := by
    rw [paperEq16RHS, hR, ha_pap, hb_pap, ← Rat.cast_mul, ← Rat.cast_add]
    exact_mod_cast check_eq15_counter.2
  have heq15 : 0 < paperEq15RHS P 0 := by
    rw [← paperEq16RHS_eq_paperEq15RHS]
    exact heq16
  refine ⟨hhm, by rw [hR]; norm_num, hC, hderiv, heq15, heq16, by linarith, by linarith⟩

/-- Refutation of Theorem 2 (`R > -b̄/ā`) on a non-monotone honest-majority instance:
at `R = 30`, `P.rewardPerBlock > -paperBBar P 0 / paperABar P 0` holds, yet `avgProfit P` fails
to be strictly monotone on `[0, 1]` because `avgProfit P (1/2) < avgProfit P 0`. -/
theorem refute_paperTheorem2_nonMonotone :
    let P := counterexampleAParams 30 0 (by norm_num) (by norm_num)
    P.IsHonestMajority ∧ 0 < P.rewardPerBlock ∧ 0 < P.costRate ∧
      paperABar P 0 ≠ 0 ∧ -paperBBar P 0 / paperABar P 0 < P.rewardPerBlock ∧
      avgProfit P (1 / 2) < avgProfit P 0 ∧ ¬ StrictMonoOn (avgProfit P) (Set.Icc 0 1) := by
  intro P
  have hhm : P.IsHonestMajority :=
    isHonestMajority_counterexampleAParams 30 0 (by norm_num) (by norm_num)
  have hR : P.rewardPerBlock = 30 := by
    rw [counterexampleA_rewardPerBlock]
    norm_num
  have hC : 0 < P.costRate := by
    rw [costRate_counterexampleAParams]
    norm_num
  have ha_pap := paperABar_counterexampleA_zero 30 0 (by norm_num) (by norm_num)
  have hb_pap := paperBBar_counterexampleA_zero 30 0 (by norm_num) (by norm_num)
  have ha_ne : paperABar P 0 ≠ 0 := by
    rw [ha_pap]
    exact Rat.cast_ne_zero.mpr check_thm2_A.1
  have hthresh : -paperBBar P 0 / paperABar P 0 < P.rewardPerBlock := by
    rw [ha_pap, hb_pap, hR]
    exact_mod_cast check_thm2_A.2.1
  have hdrop : avgProfit P (1 / 2) < avgProfit P 0 := by
    rw [avgProfit_eq_affine P (1 / 2), avgProfit_eq_affine P 0,
      show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num,
      unitAvgProfit_counterexampleA_half, unitAvgProfit_counterexampleA_zero, hR]
    have hlt : (unitAvgProfitRat 5 (1 / 2) (1 / 2) wAHalfTable : ℝ) <
        (unitAvgProfitRat 5 (1 / 2) 0 wA0Table : ℝ) := by
      exact_mod_cast check_thm2_A.2.2
    linarith
  have hnotmono : ¬ StrictMonoOn (avgProfit P) (Set.Icc 0 1) := by
    intro hmono
    have hle := hmono (a := 0) (b := 1 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num : (0 : ℝ) < 1 / 2)
    linarith
  exact ⟨hhm, by rw [hR]; norm_num, hC, ha_ne, hthresh, hdrop, hnotmono⟩

/-- Strong refutation of Theorem 2 (`R > -b̄/ā`) on a strictly decreasing honest-majority instance:
at `R = 100`, `P.rewardPerBlock > -paperBBar P 0 / paperABar P 0` holds, yet `avgProfit P` is
strictly decreasing on `[0, 1]` and uniquely maximized at `p* = 0` (refuting both strict
monotonicity and `p* = 1` optimality). -/
theorem refute_paperTheorem2_strictAnti_and_optimalZero :
    let P := counterexampleBParams 100 0 (by norm_num) (by norm_num)
    P.IsHonestMajority ∧ 0 < P.rewardPerBlock ∧ 0 < P.costRate ∧
      paperABar P 0 ≠ 0 ∧ -paperBBar P 0 / paperABar P 0 < P.rewardPerBlock ∧
      StrictAntiOn (avgProfit P) (Set.Icc 0 1) ∧
      (∀ p ∈ Set.Icc (0 : ℝ) 1,
        avgProfit P p ≤ avgProfit P 0 ∧ (avgProfit P p = avgProfit P 0 → p = 0)) ∧
      ¬ StrictMonoOn (avgProfit P) (Set.Icc 0 1) ∧
      ¬ IsMaxOn (avgProfit P) (Set.Icc 0 1) 1 := by
  intro P
  have hhm : P.IsHonestMajority :=
    isHonestMajority_counterexampleBParams 100 0 (by norm_num) (by norm_num)
  have hR : P.rewardPerBlock = 100 := by
    rw [counterexampleB_rewardPerBlock]
    norm_num
  have hC : 0 < P.costRate := by
    rw [costRate_counterexampleBParams]
    norm_num
  have ha_pap := paperABar_counterexampleB_zero 100 0 (by norm_num) (by norm_num)
  have hb_pap := paperBBar_counterexampleB_zero 100 0 (by norm_num) (by norm_num)
  have ha_ne : paperABar P 0 ≠ 0 := by
    rw [ha_pap]
    exact Rat.cast_ne_zero.mpr check_thm2_B.1
  have hthresh : -paperBBar P 0 / paperABar P 0 < P.rewardPerBlock := by
    rw [ha_pap, hb_pap, hR]
    exact_mod_cast check_thm2_B.2
  have hrep := repaired_theorem3_of_correctedABar_neg P (by rw [hR]; norm_num)
    (fun p hp ↦ correctedABar_neg_counterexampleBParams 100 0 (by norm_num) (by norm_num) hp)
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h1mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hnotmono : ¬ StrictMonoOn (avgProfit P) (Set.Icc 0 1) := by
    intro hmono
    have h1 := hmono h0mem h1mem zero_lt_one
    have h2 := hrep.1 h0mem h1mem zero_lt_one
    linarith
  have hnotmax1 : ¬ IsMaxOn (avgProfit P) (Set.Icc 0 1) 1 := by
    intro hmax
    have hle : avgProfit P 0 ≤ avgProfit P 1 := hmax h0mem
    have hlt := hrep.1 h0mem h1mem zero_lt_one
    linarith
  exact ⟨hhm, by rw [hR]; norm_num, hC, ha_ne, hthresh, hrep.1, hrep.2, hnotmono, hnotmax1⟩

/-- Refutation of Theorem 3 (`0 ≤ R < -b̄/ā`) for positive block reward:
at `R = 10`, `0 ≤ P.rewardPerBlock < -paperBBar P 0 / paperABar P 0` holds, yet
`avgProfit P 0 < avgProfit P 1`, refuting both strict antitonicity and `p* = 0` optimality. -/
theorem refute_paperTheorem3_posReward :
    let P := counterexampleAParams 10 0 (by norm_num) (by norm_num)
    P.IsHonestMajority ∧ 0 ≤ P.rewardPerBlock ∧ 0 < P.costRate ∧
      paperABar P 0 ≠ 0 ∧ P.rewardPerBlock < -paperBBar P 0 / paperABar P 0 ∧
      avgProfit P 0 < avgProfit P 1 ∧
      ¬ StrictAntiOn (avgProfit P) (Set.Icc 0 1) ∧
      ¬ IsMaxOn (avgProfit P) (Set.Icc 0 1) 0 := by
  intro P
  have hhm : P.IsHonestMajority :=
    isHonestMajority_counterexampleAParams 10 0 (by norm_num) (by norm_num)
  have hR : P.rewardPerBlock = 10 := by
    rw [counterexampleA_rewardPerBlock]
    norm_num
  have hC : 0 < P.costRate := by
    rw [costRate_counterexampleAParams]
    norm_num
  have ha_pap := paperABar_counterexampleA_zero 10 0 (by norm_num) (by norm_num)
  have hb_pap := paperBBar_counterexampleA_zero 10 0 (by norm_num) (by norm_num)
  have ha_ne : paperABar P 0 ≠ 0 := by
    rw [ha_pap]
    exact Rat.cast_ne_zero.mpr check_thm3_A.1
  have hthresh : P.rewardPerBlock < -paperBBar P 0 / paperABar P 0 := by
    rw [ha_pap, hb_pap, hR]
    exact_mod_cast check_thm3_A.2.1
  have hrise : avgProfit P 0 < avgProfit P 1 := by
    rw [avgProfit_eq_affine P 0, avgProfit_eq_affine P 1,
      unitAvgProfit_counterexampleA_zero, unitAvgProfit_counterexampleA_one, hR]
    have hlt : (unitAvgProfitRat 5 (1 / 2) 0 wA0Table : ℝ) <
        (unitAvgProfitRat 5 (1 / 2) 1 wA1Table : ℝ) := by
      exact_mod_cast check_thm3_A.2.2
    linarith
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h1mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hnotanti : ¬ StrictAntiOn (avgProfit P) (Set.Icc 0 1) := by
    intro hanti
    have hlt := hanti h0mem h1mem zero_lt_one
    linarith
  have hnotmax0 : ¬ IsMaxOn (avgProfit P) (Set.Icc 0 1) 0 := by
    intro hmax
    have hle : avgProfit P 1 ≤ avgProfit P 0 := hmax h1mem
    linarith
  exact ⟨hhm, by rw [hR]; norm_num, hC, ha_ne, hthresh, hrise, hnotanti, hnotmax0⟩

/-- Refutation of Theorem 3 (`0 ≤ R < -b̄/ā`) at the zero-reward boundary `R = 0`:
on `zeroRewardParams`, `0 ≤ rewardPerBlock < -paperBBar zeroRewardParams 0 / paperABar
zeroRewardParams 0` holds, yet `avgProfit zeroRewardParams` is identically `-19/20` on `[0, 1]`,
so it is neither strictly decreasing nor uniquely maximized at `0`. -/
theorem refute_paperTheorem3_zeroReward :
    zeroRewardParams.IsHonestMajority ∧ zeroRewardParams.rewardPerBlock = 0 ∧
      0 < zeroRewardParams.costRate ∧
      paperABar zeroRewardParams 0 ≠ 0 ∧
      zeroRewardParams.rewardPerBlock <
        -paperBBar zeroRewardParams 0 / paperABar zeroRewardParams 0 ∧
      (∀ p ∈ Set.Icc (0 : ℝ) 1, avgProfit zeroRewardParams p = -19 / 20) ∧
      ¬ StrictAntiOn (avgProfit zeroRewardParams) (Set.Icc 0 1) := by
  have hR : zeroRewardParams.rewardPerBlock = 0 := zeroReward_rewardPerBlock
  have hC : 0 < zeroRewardParams.costRate := by
    rw [costRate_zeroRewardParams]
    norm_num
  have hstat0 : ∀ s : OmegaState 5,
      stationaryDist zeroRewardParams 0 s =
        ((wA0Table s.n1 s.n2 / totalWeightRat 5 wA0Table : ℚ) : ℝ) :=
    stationaryDist_counterexampleA_zero 0 0 (by norm_num) (by norm_num)
  have hpot0 : ∀ s : OmegaState 5,
      unitPerfPotential zeroRewardParams 0 s = ((aA0Table s.n1 s.n2 : ℚ) : ℝ) :=
    unitPerfPotential_counterexampleA_zero 0 0 (by norm_num) (by norm_num)
  have ha_pap : paperABar zeroRewardParams 0 =
      ((paperABarRat 5 1 (1 / 2) wA0Table aA0Table : ℚ) : ℝ) :=
    paperABar_eq_rat zeroRewardParams 0 1 (1 / 2) wA0Table aA0Table
      zeroReward_lambda2 zeroReward_mu hstat0 hpot0
  have hb_pap : paperBBar zeroRewardParams 0 =
      ((paperBBarRat 5 (1 / 2) wA0Table : ℚ) : ℝ) :=
    paperBBar_eq_rat zeroRewardParams 0 (1 / 2) wA0Table zeroReward_mu hstat0
  have ha_ne : paperABar zeroRewardParams 0 ≠ 0 := by
    rw [ha_pap]
    exact Rat.cast_ne_zero.mpr check_thm3_zero.1
  have hthresh : zeroRewardParams.rewardPerBlock <
      -paperBBar zeroRewardParams 0 / paperABar zeroRewardParams 0 := by
    rw [ha_pap, hb_pap, hR]
    exact_mod_cast check_thm3_zero.2
  have hconst : ∀ p ∈ Set.Icc (0 : ℝ) 1, avgProfit zeroRewardParams p = -19 / 20 := by
    intro p _
    rw [avgProfit_zeroRewardParams_eq p, costRate_zeroRewardParams]
    ring
  have hnotanti : ¬ StrictAntiOn (avgProfit zeroRewardParams) (Set.Icc 0 1) := by
    intro hanti
    have hlt := hanti (a := 0) (b := 1) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      zero_lt_one
    have h0 := hconst 0 ⟨by norm_num, by norm_num⟩
    have h1 := hconst 1 ⟨by norm_num, by norm_num⟩
    linarith
  exact ⟨isHonestMajority_zeroRewardParams, hR, hC, ha_ne, hthresh, hconst, hnotanti⟩

/-- Refutation of Theorem 4 (`R = -b̄/ā`) on an honest-majority instance:
at the exact rational reward `R = counterexampleAR0 > 0`, `P.rewardPerBlock = -paperBBar P 0 /
paperABar P 0` holds, yet `avgProfit P (1/2) < avgProfit P 0 < avgProfit P 1`. -/
theorem refute_paperTheorem4 :
    let P := counterexampleAParams (counterexampleAR0 : ℝ) 0
      (by exact_mod_cast counterexampleAR0_pos.le) (by norm_num)
    P.IsHonestMajority ∧ 0 < P.rewardPerBlock ∧ 0 < P.costRate ∧
      paperABar P 0 ≠ 0 ∧ P.rewardPerBlock = -paperBBar P 0 / paperABar P 0 ∧
      avgProfit P (1 / 2) < avgProfit P 0 ∧ avgProfit P 0 < avgProfit P 1 := by
  intro P
  have hhm : P.IsHonestMajority := isHonestMajority_counterexampleAParams (counterexampleAR0 : ℝ) 0
    (by exact_mod_cast counterexampleAR0_pos.le) (by norm_num)
  have hR_pos : (0 : ℝ) < counterexampleAR0 := by exact_mod_cast counterexampleAR0_pos
  have hR : P.rewardPerBlock = (counterexampleAR0 : ℝ) := by
    rw [counterexampleA_rewardPerBlock]
    ring
  have hC : 0 < P.costRate := by
    rw [costRate_counterexampleAParams]
    norm_num
  have ha_pap := paperABar_counterexampleA_zero (counterexampleAR0 : ℝ) 0
    (by exact_mod_cast counterexampleAR0_pos.le) (by norm_num)
  have hb_pap := paperBBar_counterexampleA_zero (counterexampleAR0 : ℝ) 0
    (by exact_mod_cast counterexampleAR0_pos.le) (by norm_num)
  have ha_ne : paperABar P 0 ≠ 0 := by
    rw [ha_pap]
    exact Rat.cast_ne_zero.mpr check_thm3_zero.1
  have hthresh : P.rewardPerBlock = -paperBBar P 0 / paperABar P 0 := by
    rw [ha_pap, hb_pap, hR, counterexampleAR0]
    push_cast
    rfl
  have h1 : avgProfit P (1 / 2) < avgProfit P 0 := by
    rw [avgProfit_eq_affine P (1 / 2), avgProfit_eq_affine P 0,
      show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num,
      unitAvgProfit_counterexampleA_half, unitAvgProfit_counterexampleA_zero, hR]
    have hlt : (unitAvgProfitRat 5 (1 / 2) (1 / 2) wAHalfTable : ℝ) <
        (unitAvgProfitRat 5 (1 / 2) 0 wA0Table : ℝ) := by
      exact_mod_cast check_thm4_A.2.1
    exact sub_lt_sub_right (mul_lt_mul_of_pos_left hlt hR_pos) _
  have h2 : avgProfit P 0 < avgProfit P 1 := by
    rw [avgProfit_eq_affine P 0, avgProfit_eq_affine P 1,
      unitAvgProfit_counterexampleA_zero, unitAvgProfit_counterexampleA_one, hR]
    have hlt : (unitAvgProfitRat 5 (1 / 2) 0 wA0Table : ℝ) <
        (unitAvgProfitRat 5 (1 / 2) 1 wA1Table : ℝ) := by
      exact_mod_cast check_thm4_A.2.2
    exact sub_lt_sub_right (mul_lt_mul_of_pos_left hlt hR_pos) _
  exact ⟨hhm, by rw [hR]; exact hR_pos, hC, ha_ne, hthresh, h1, h2⟩

/-! ### 5. Non-vacuity and interior global maximizer witnesses -/

/-- Non-vacuity witness for Repaired Theorem 2 (`repaired_theorem2_of_correctedABar_pos`):
`strictMonoParams` satisfies `IsHonestMajority`, `0 < rewardPerBlock`, `0 < costRate`, global
positivity `∀ p ∈ (0, 1), 0 < correctedABar strictMonoParams p`, strict monotonicity on `[0, 1]`,
and unique global optimality at `p* = 1`. -/
theorem nonvacuity_repairedTheorem2 :
    strictMonoParams.IsHonestMajority ∧ 0 < strictMonoParams.rewardPerBlock ∧
      0 < strictMonoParams.costRate ∧
      (∀ p ∈ Set.Ioo (0 : ℝ) 1, 0 < correctedABar strictMonoParams p) ∧
      StrictMonoOn (avgProfit strictMonoParams) (Set.Icc 0 1) ∧
      ∀ p ∈ Set.Icc (0 : ℝ) 1,
        avgProfit strictMonoParams p ≤ avgProfit strictMonoParams 1 ∧
          (avgProfit strictMonoParams p = avgProfit strictMonoParams 1 → p = 1) := by
  have hR : 0 < strictMonoParams.rewardPerBlock := by
    rw [strictMono_rewardPerBlock]
    exact zero_lt_one
  have hC : 0 < strictMonoParams.costRate := strictMono_costRate_pos
  have hpos : ∀ p ∈ Set.Ioo (0 : ℝ) 1, 0 < correctedABar strictMonoParams p :=
    fun p hp ↦ correctedABar_pos_strictMonoParams hp
  have hrep := repaired_theorem2_of_correctedABar_pos strictMonoParams hR hpos
  exact ⟨isHonestMajority_strictMonoParams, hR, hC, hpos, hrep.1, hrep.2⟩

/-- Non-vacuity witness for Repaired Theorem 3 (`repaired_theorem3_of_correctedABar_neg`):
`counterexampleBParams 1 0` satisfies `IsHonestMajority`, `0 < rewardPerBlock`, `0 < costRate`,
global negativity `∀ p ∈ (0, 1), correctedABar P p < 0`, strict antitonicity on `[0, 1]`, and
unique global optimality at `p* = 0`. -/
theorem nonvacuity_repairedTheorem3 :
    let P := counterexampleBParams 1 0 (by norm_num) (by norm_num)
    P.IsHonestMajority ∧ 0 < P.rewardPerBlock ∧ 0 < P.costRate ∧
      (∀ p ∈ Set.Ioo (0 : ℝ) 1, correctedABar P p < 0) ∧
      StrictAntiOn (avgProfit P) (Set.Icc 0 1) ∧
      ∀ p ∈ Set.Icc (0 : ℝ) 1,
        avgProfit P p ≤ avgProfit P 0 ∧ (avgProfit P p = avgProfit P 0 → p = 0) := by
  intro P
  have hhm : P.IsHonestMajority :=
    isHonestMajority_counterexampleBParams 1 0 (by norm_num) (by norm_num)
  have hR : 0 < P.rewardPerBlock := by
    rw [counterexampleB_rewardPerBlock]
    norm_num
  have hC : 0 < P.costRate := by
    rw [costRate_counterexampleBParams]
    norm_num
  have hneg : ∀ p ∈ Set.Ioo (0 : ℝ) 1, correctedABar P p < 0 :=
    fun p hp ↦ correctedABar_neg_counterexampleBParams 1 0 (by norm_num) (by norm_num) hp
  have hrep := repaired_theorem3_of_correctedABar_neg P hR hneg
  exact ⟨hhm, hR, hC, hneg, hrep.1, hrep.2⟩

/-- Non-vacuity witness for Repaired Theorem 4 (`repaired_theorem4_const_of_deriv_zero`):
`zeroRewardParams` satisfies `IsHonestMajority`, `0 < costRate`, vanishing derivative
`avgProfitDeriv zeroRewardParams p = 0`, and global constancy on `[0, 1]`. -/
theorem nonvacuity_repairedTheorem4 :
    zeroRewardParams.IsHonestMajority ∧ 0 < zeroRewardParams.costRate ∧
      (∀ p ∈ Set.Ioo (0 : ℝ) 1, avgProfitDeriv zeroRewardParams p = 0) ∧
      ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Set.Icc (0 : ℝ) 1,
        avgProfit zeroRewardParams p = avgProfit zeroRewardParams q := by
  have hC : 0 < zeroRewardParams.costRate := by
    rw [costRate_zeroRewardParams]
    norm_num
  have hderiv : ∀ p ∈ Set.Ioo (0 : ℝ) 1, avgProfitDeriv zeroRewardParams p = 0 :=
    fun p _ ↦ avgProfitDeriv_zeroRewardParams_eq p
  have hconst := repaired_theorem4_const_of_deriv_zero zeroRewardParams hderiv
  exact ⟨isHonestMajority_zeroRewardParams, hC, hderiv, hconst⟩

private theorem check_interiorMax_C :
    unitAvgProfitRat 7 15 0 wC0Table < unitAvgProfitRat 7 15 (1 / 100) wCOptTable ∧
      unitAvgProfitRat 7 15 1 wC1Table < unitAvgProfitRat 7 15 (1 / 100) wCOptTable := by
  decide +kernel

/-- Existence of a strictly interior global maximizer `p* ∈ (0, 1)` on `interiorMaxParams`,
together with its vanishing first-order sensitivity derivative `avgProfitDeriv interiorMaxParams
p* = 0` (`correctedABar interiorMaxParams p* = 0`). -/
theorem exists_interior_max_avgProfit :
    ∃ pStar ∈ Set.Ioo (0 : ℝ) 1,
      IsMaxOn (avgProfit interiorMaxParams) (Set.Icc 0 1) pStar ∧
        avgProfitDeriv interiorMaxParams pStar = 0 ∧
        correctedABar interiorMaxParams pStar = 0 := by
  obtain ⟨pStar, hpIcc, hmax⟩ := exists_isMaxOn_avgProfit interiorMaxParams
  have hR : interiorMaxParams.rewardPerBlock = 1 := interiorMax_rewardPerBlock
  have hopt_mem : ((1 / 100 : ℚ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h0_lt :
      avgProfit interiorMaxParams 0 < avgProfit interiorMaxParams ((1 / 100 : ℚ) : ℝ) := by
    rw [avgProfit_eq_affine interiorMaxParams 0,
      avgProfit_eq_affine interiorMaxParams ((1 / 100 : ℚ) : ℝ),
      unitAvgProfit_interiorMax_zero, unitAvgProfit_interiorMax_opt, hR]
    have hlt : (unitAvgProfitRat 7 15 0 wC0Table : ℝ) <
        (unitAvgProfitRat 7 15 (1 / 100) wCOptTable : ℝ) := by
      exact_mod_cast check_interiorMax_C.1
    linarith
  have h1_lt :
      avgProfit interiorMaxParams 1 < avgProfit interiorMaxParams ((1 / 100 : ℚ) : ℝ) := by
    rw [avgProfit_eq_affine interiorMaxParams 1,
      avgProfit_eq_affine interiorMaxParams ((1 / 100 : ℚ) : ℝ),
      unitAvgProfit_interiorMax_one, unitAvgProfit_interiorMax_opt, hR]
    have hlt : (unitAvgProfitRat 7 15 1 wC1Table : ℝ) <
        (unitAvgProfitRat 7 15 (1 / 100) wCOptTable : ℝ) := by
      exact_mod_cast check_interiorMax_C.2
    linarith
  have hp_le : avgProfit interiorMaxParams ((1 / 100 : ℚ) : ℝ) ≤
      avgProfit interiorMaxParams pStar :=
    hmax hopt_mem
  have hne0 : pStar ≠ 0 := by
    intro h0
    rw [h0] at hp_le
    linarith
  have hne1 : pStar ≠ 1 := by
    intro h1
    rw [h1] at hp_le
    linarith
  have hpIoo : pStar ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hpIcc.1 hne0.symm, lt_of_le_of_ne hpIcc.2 hne1⟩
  have hderiv := eq_zero_of_isMaxOn_Ioo_avgProfit interiorMaxParams hpIoo hmax
  have habar := correctedABar_eq_zero_of_isMaxOn_Ioo_avgProfit interiorMaxParams
    (by rw [hR]; exact zero_lt_one) hpIoo hmax
  exact ⟨pStar, hpIoo, hmax, hderiv, habar⟩

end Papers.arxiv_2111_07070
