module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weihua Wu, Runzi Liu, Qinghai Yang, Tony Q.
   S. Quek, "Learning-Based Robust Resource allocation for D2D Underlaying Cellular Network",
   arXiv:2105.08324 (v1), https://arxiv.org/abs/2105.08324. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08324.GlobalOptimum

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bisection Search Algorithm (Algorithm 1) and Quantile-SVC Polytope Coverage

This module formalizes the fixed-`pd` Subproblem (30) oracle, the repaired interval-halving
bisection search algorithm (``, Algorithm 1), convergence bounds (including the
`≤ 17`-iteration bound for `P_max^d = 20 dBm = 0.1 W` at `ζ = 10⁻⁶`), concrete counterexamples
to the literal loop guard and strict three-way branch conditions in Algorithm 1, and exact
training-sample coverage of the Quantile-SVC WGIK polytope (`Section V-A` / `V-B`) of Wu, Liu,
Yang, and Quek, *"Learning-Based Robust Resource allocation for D2D Underlaying Cellular Network"*
(arXiv:2105.08324v1), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08324.optPd_pos`,
  `Papers.arxiv_2105_08324.subproblem30Feasible_nonempty_of_optPd_le`,
  `Papers.arxiv_2105_08324.subproblemMaxPc_lt_pcMax_of_lt_optPd`,
  `Papers.arxiv_2105_08324.pcMax_le_subproblemMaxPc_of_regimeOne`,
  `Papers.arxiv_2105_08324.pcMax_lt_subproblemMaxPc_of_regimeOne_lt`,
  `Papers.arxiv_2105_08324.subproblemMaxPc_lt_pcMax_of_regimeTwo`: complete regime-by-regime
  oracle characterization of Subproblem (30).
* `Papers.arxiv_2105_08324.bisectStep`, `Papers.arxiv_2105_08324.bisectIter`,
  `Papers.arxiv_2105_08324.bisectMid`, `Papers.arxiv_2105_08324.bisectionIterBound`:
  corrected bisection iteration over `[0, pdMax]`, bracket invariant (`lo_n ≤ optPd ≤ hi_n`),
  geometric halving `hi_n - lo_n = pdMax / 2^n`, monotonic convergence of `profileRate` with
  `O(2⁻ⁿ)` rate-gap bound, `Nat.ceil (Real.logb 2 (pdMax / ζ))` stopping bound, and the concrete
  17-iteration certificate `bisection_seventeen_iters_at_twenty_dBm`.
* `Papers.arxiv_2105_08324.literal_alg1_three_way_branch_gap`,
  `Papers.arxiv_2105_08324.exists_literal_alg1_nontermination_and_branch_gap`: formal
  counterexamples for the literal `while p_k^d < P_max^d - ζ` guard and the open strict
  inequalities `P_max^c - ζ < p_m^c < P_max^c + ζ` in Algorithm 1.
* `Papers.arxiv_2105_08324.quantileSvc_wgikPolytope_empirical_coverage_ge`,
  `Papers.arxiv_2105_08324.quantileSvc_polytope_subset_of_eps_le`: exact `(1 - ε)` training
  coverage and nested shrinkage of the 2D Quantile-SVC WGIK polytope under `ε₁ ≤ ε₂`.

## Formalization Notes

* Algorithm 1 (lines 394--403): the literal loop condition `while p_k^d < P_max^d - ζ` uses an
  uninitialized `p_k^d` and never turns false in Regime 1 when `optPd < P_max^d - ζ`; the open
  strict inequalities `P_max^c - ζ < p_m^c < P_max^c + ζ` skip both boundary values `P_max^c ± ζ`
  across all three `if / elseif / elseif` branches
  (`exists_literal_alg1_nontermination_and_branch_gap`).
* Section V-B (line 760): the narrative claim that the 2D Quantile-SVC polytope cannot achieve
  `(1 - ε)` coverage of the CSI samples refers to out-of-sample test performance or the literal
  unsquared score (Eqs. (55)--(56)); on the training sample under constant-diagonal WGIK, the
  2D polytope matches the feature sphere and always covers at least `1 - ε` of the samples
  (`quantileSvc_wgikPolytope_empirical_coverage_ge`).
-/

public section

namespace Papers.arxiv_2105_08324

open Matrix Set Finset
open scoped InnerProductSpace

/-! ### 1. Subproblem (30) Feasibility and Regime Oracle -/

section SubproblemOracle

private lemma optPd_pos_of_feasible {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    (hprm : IsValidParams prm) (hg_pos : ∃ g₀ ∈ G, 0 < g₀ 1)
    {pc pd : ℝ} (hpc0 : 0 ≤ pc) (hpd0 : 0 ≤ pd)
    (hd : ∀ g ∈ G, prm.γdMin ≤ ⟪powerVec prm.σ2 prm.γdMin pc pd, g⟫_ℝ) : 0 < pd := by
  rcases hpd0.eq_or_lt with rfl | hpos
  · exfalso
    obtain ⟨g₀, hg₀, hg₀_pos⟩ := hg_pos
    have h := hd g₀ hg₀
    rw [inner_powerVec_eq, zero_mul, zero_sub, le_div_iff₀ hprm.σ2_pos] at h
    have hnn : 0 ≤ pc * prm.γdMin * g₀ 1 :=
      mul_nonneg (mul_nonneg hpc0 hprm.γdMin_pos.le) hg₀_pos.le
    nlinarith [hprm.γdMin_pos, hprm.σ2_pos]
  · exact hpos

/-- Whenever `RobustAllocationFeasible G prm` is nonempty under `IsValidParams` and
`∃ g₀ ∈ G, 0 < g₀ 1`, the optimal D2D transmit power `optPd G prm` is strictly positive. -/
theorem optPd_pos {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    (hprm : IsValidParams prm) (hg_nn : ∀ g ∈ G, 0 ≤ g 0 ∧ 0 ≤ g 1)
    (hg_pos : ∃ g₀ ∈ G, 0 < g₀ 1)
    (hfeas : ∃ pc pd, RobustAllocationFeasible G prm pc pd) :
    0 < optPd G prm := by
  have hopt := (isOptimalPowerPair_iff.mp (isOptimalPowerPair_optPair hprm hg_nn hg_pos hfeas)).1
  have hf := robustAllocationFeasible_iff.mp hopt
  exact optPd_pos_of_feasible hprm hg_pos hf.2.2.1 hf.2.2.2.2.1 hf.2.1

/-- For every `pd ≥ optPd G prm`, Subproblem (30) is feasible and `subproblemMaxPc` equals
`d2dMaxPc G prm pd`. -/
theorem subproblem30Feasible_nonempty_of_optPd_le {G : Set (EuclideanSpace ℝ (Fin 2))}
    {prm : D2DNetworkParams} (hprm : IsValidParams prm) (hg_nn : ∀ g ∈ G, 0 ≤ g 0 ∧ 0 ≤ g 1)
    (hg_pos : ∃ g₀ ∈ G, 0 < g₀ 1)
    (hfeas : ∃ pc pd, RobustAllocationFeasible G prm pc pd)
    {pd : ℝ} (hpd_ge : optPd G prm ≤ pd) :
    {pc | Subproblem30Feasible G prm pd pc}.Nonempty ∧
      subproblemMaxPc G prm pd = d2dMaxPc G prm pd := by
  have hopt := (isOptimalPowerPair_iff.mp (isOptimalPowerPair_optPair hprm hg_nn hg_pos hfeas)).1
  have hpc_pos : 0 < optPc G prm := hopt.pc_pos hprm
  have hpd_opt_pos : 0 < optPd G prm := optPd_pos hprm hg_nn hg_pos hfeas
  have hf := robustAllocationFeasible_iff.mp hopt
  let α : ℝ := pd / optPd G prm
  have hα : 1 ≤ α := (one_le_div hpd_opt_pos).mpr hpd_ge
  have hα0 : 0 ≤ α := zero_le_one.trans hα
  have hpd_sc : α * optPd G prm = pd := div_mul_cancel₀ _ hpd_opt_pos.ne'
  have hc : prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB (α * optPc G prm) pd := by
    rw [← hpd_sc]
    rcases hα.eq_or_lt with heq | hlt
    · rw [← heq, one_mul, one_mul]; exact hf.1
    · exact hf.1.trans (cellularSinr_lt_scale hprm.σ2_pos hprm.gc_pos hprm.gdB_nonneg hlt
        hpc_pos hpd_opt_pos.le).le
  have hne : {pc | Subproblem30Feasible G prm pd pc}.Nonempty := by
    refine ⟨α * optPc G prm, subproblem30Feasible_iff.mpr ⟨hc, fun g hg ↦ ?_, ?_⟩⟩
    · have hpv := powerVec_smul prm.σ2 prm.γdMin (optPc G prm) (optPd G prm) α
      rw [hpd_sc] at hpv
      rw [hpv, real_inner_smul_left]
      calc prm.γdMin = 1 * prm.γdMin := (one_mul _).symm
        _ ≤ α * prm.γdMin := mul_le_mul_of_nonneg_right hα hprm.γdMin_pos.le
        _ ≤ α * ⟪powerVec prm.σ2 prm.γdMin (optPc G prm) (optPd G prm), g⟫_ℝ :=
            mul_le_mul_of_nonneg_left (hf.2.1 g hg) hα0
    · exact mul_nonneg hα0 hpc_pos.le
  have hpd0 : 0 ≤ pd := hpd_opt_pos.le.trans hpd_ge
  exact ⟨hne, (subproblemMaxPc_eq_d2dMaxPc_and_isMaxOn hprm hg_pos hpd0 hne).1⟩

/-- Whenever `0 ≤ pd < optPd G prm`, the Subproblem (30) optimal cellular power is strictly below
`prm.pcMax` (whether Subproblem (30) is feasible or infeasible at `pd`). -/
theorem subproblemMaxPc_lt_pcMax_of_lt_optPd {G : Set (EuclideanSpace ℝ (Fin 2))}
    {prm : D2DNetworkParams} (hprm : IsValidParams prm) (hg_nn : ∀ g ∈ G, 0 ≤ g 0 ∧ 0 ≤ g 1)
    (hg_pos : ∃ g₀ ∈ G, 0 < g₀ 1) {pd : ℝ} (hpd0 : 0 ≤ pd) (hlt : pd < optPd G prm) :
    subproblemMaxPc G prm pd < prm.pcMax := by
  have hg1 : ∀ g ∈ G, 0 ≤ g 1 := fun g hg ↦ (hg_nn g hg).2
  have hpd_Icc := optPd_mem_Icc hprm hg1 hg_pos
  by_cases hne : {pc | Subproblem30Feasible G prm pd pc}.Nonempty
  · have heq := (subproblemMaxPc_eq_d2dMaxPc_and_isMaxOn hprm hg_pos hpd0 hne).1
    rw [heq]
    by_contra hle
    have hpc_le : prm.pcMax ≤ d2dMaxPc G prm pd := not_lt.mp hle
    have hmem : pd ∈ regimeOnePdSet G prm :=
      mem_regimeOnePdSet_iff.mpr ⟨⟨hpd0, hlt.le.trans hpd_Icc.2⟩, hpc_le⟩
    by_cases hreg : (regimeOnePdSet G prm).Nonempty
    · have hinf : optPd G prm ≤ pd := by
        rw [optPd_of_nonempty hreg]
        exact csInf_le ⟨0, fun _ hx ↦ (mem_regimeOnePdSet_iff.mp hx).1.1⟩ hmem
      linarith
    · exact hreg ⟨pd, hmem⟩
  · rw [subproblemMaxPc_eq_zero_of_empty (Set.not_nonempty_iff_eq_empty.mp hne)]
    exact hprm.pcMax_pos

/-- In Regime 1, every `pd ≥ optPd G prm` satisfies `prm.pcMax ≤ subproblemMaxPc G prm pd`. -/
theorem pcMax_le_subproblemMaxPc_of_regimeOne {G : Set (EuclideanSpace ℝ (Fin 2))}
    {prm : D2DNetworkParams} (hprm : IsValidParams prm) (hg_nn : ∀ g ∈ G, 0 ≤ g 0 ∧ 0 ≤ g 1)
    (hg_pos : ∃ g₀ ∈ G, 0 < g₀ 1)
    (hfeas : ∃ pc pd, RobustAllocationFeasible G prm pc pd)
    (hreg : (regimeOnePdSet G prm).Nonempty) {pd : ℝ} (hpd_ge : optPd G prm ≤ pd) :
    prm.pcMax ≤ subproblemMaxPc G prm pd := by
  have hg0 : ∀ g ∈ G, 0 ≤ g 0 := fun g hg ↦ (hg_nn g hg).1
  have hg1 : ∀ g ∈ G, 0 ≤ g 1 := fun g hg ↦ (hg_nn g hg).2
  have heq := (subproblem30Feasible_nonempty_of_optPd_le hprm hg_nn hg_pos hfeas hpd_ge).2
  have hmem_pd : optPd G prm ∈ regimeOnePdSet G prm := by
    rw [optPd_of_nonempty hreg]
    exact (isClosed_regimeOnePdSet hprm hg1 hg_pos).csInf_mem hreg
      ⟨0, fun _ hx ↦ (mem_regimeOnePdSet_iff.mp hx).1.1⟩
  have hmono := monotone_d2dMaxPc hprm.σ2_pos hprm.γdMin_pos hg0 hg_pos hpd_ge
  rw [heq]
  exact (mem_regimeOnePdSet_iff.mp hmem_pd).2.trans hmono

/-- In Regime 1, strict inequality `optPd G prm < pd` yields
`prm.pcMax < subproblemMaxPc G prm pd`. -/
theorem pcMax_lt_subproblemMaxPc_of_regimeOne_lt {G : Set (EuclideanSpace ℝ (Fin 2))}
    {prm : D2DNetworkParams} (hprm : IsValidParams prm) (hg_nn : ∀ g ∈ G, 0 ≤ g 0 ∧ 0 ≤ g 1)
    (hg_pos : ∃ g₀ ∈ G, 0 < g₀ 1)
    (hfeas : ∃ pc pd, RobustAllocationFeasible G prm pc pd)
    (hreg : (regimeOnePdSet G prm).Nonempty) {pd : ℝ} (hpd_gt : optPd G prm < pd) :
    prm.pcMax < subproblemMaxPc G prm pd := by
  have hg1 : ∀ g ∈ G, 0 ≤ g 1 := fun g hg ↦ (hg_nn g hg).2
  have hpd_pos : 0 < optPd G prm := optPd_pos hprm hg_nn hg_pos hfeas
  have heq := (subproblem30Feasible_nonempty_of_optPd_le hprm hg_nn hg_pos hfeas hpd_gt.le).2
  have hmem_pd : optPd G prm ∈ regimeOnePdSet G prm := by
    rw [optPd_of_nonempty hreg]
    exact (isClosed_regimeOnePdSet hprm hg1 hg_pos).csInf_mem hreg
      ⟨0, fun _ hx ↦ (mem_regimeOnePdSet_iff.mp hx).1.1⟩
  let α : ℝ := pd / optPd G prm
  have hα : 1 < α := (one_lt_div hpd_pos).mpr hpd_gt
  have hpd_sc : α * optPd G prm = pd := div_mul_cancel₀ _ hpd_pos.ne'
  have hsc := mul_d2dMaxPc_le hprm.σ2_pos hprm.γdMin_pos hg_pos (pd := optPd G prm) hα.le
  rw [hpd_sc, ← heq] at hsc
  have hmul : prm.pcMax < α * d2dMaxPc G prm (optPd G prm) := by
    have hpc_le := (mem_regimeOnePdSet_iff.mp hmem_pd).2
    calc prm.pcMax = 1 * prm.pcMax := (one_mul _).symm
      _ < α * prm.pcMax := mul_lt_mul_of_pos_right hα hprm.pcMax_pos
      _ ≤ α * d2dMaxPc G prm (optPd G prm) :=
          mul_le_mul_of_nonneg_left hpc_le (zero_le_one.trans hα.le)
  exact hmul.trans_le hsc

/-- In Regime 2 (`regimeOnePdSet G prm = ∅`), `subproblemMaxPc G prm pd < prm.pcMax` holds for
every `pd ∈ [0, prm.pdMax]`. -/
theorem subproblemMaxPc_lt_pcMax_of_regimeTwo {G : Set (EuclideanSpace ℝ (Fin 2))}
    {prm : D2DNetworkParams} (hprm : IsValidParams prm) (hg_pos : ∃ g₀ ∈ G, 0 < g₀ 1)
    (hempty : ¬ (regimeOnePdSet G prm).Nonempty) {pd : ℝ} (hpd : pd ∈ Set.Icc 0 prm.pdMax) :
    subproblemMaxPc G prm pd < prm.pcMax := by
  by_cases hne : {pc | Subproblem30Feasible G prm pd pc}.Nonempty
  · rw [(subproblemMaxPc_eq_d2dMaxPc_and_isMaxOn hprm hg_pos hpd.1 hne).1]
    by_contra hle
    exact hempty ⟨pd, mem_regimeOnePdSet_iff.mpr ⟨hpd, not_lt.mp hle⟩⟩
  · rw [subproblemMaxPc_eq_zero_of_empty (Set.not_nonempty_iff_eq_empty.mp hne)]
    exact hprm.pcMax_pos

end SubproblemOracle

/-! ### 2. Repaired Bisection Search Algorithm (Algorithm 1) -/

section BisectionAlgorithm

/-- One interval-halving step of the repaired bisection search algorithm (``,
Algorithm 1): evaluate `subproblemMaxPc G prm mid` at `mid = (I.1 + I.2) / 2`, raising the lower
endpoint to `mid` when `subproblemMaxPc < prm.pcMax` and lowering the upper endpoint to `mid`
otherwise. -/
noncomputable def bisectStep (G : Set (EuclideanSpace ℝ (Fin 2))) (prm : D2DNetworkParams)
    (I : ℝ × ℝ) : ℝ × ℝ := by
  classical
  let mid := (I.1 + I.2) / 2
  exact if subproblemMaxPc G prm mid < prm.pcMax then (mid, I.2) else (I.1, mid)

/-- Lower-branch update of `bisectStep`. -/
theorem bisectStep_of_lt {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    {I : ℝ × ℝ} (hlt : subproblemMaxPc G prm ((I.1 + I.2) / 2) < prm.pcMax) :
    bisectStep G prm I = ((I.1 + I.2) / 2, I.2) := by
  rw [bisectStep]
  split_ifs with h
  · rfl
  · exact absurd hlt h

/-- Upper-branch update of `bisectStep`. -/
theorem bisectStep_of_le {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    {I : ℝ × ℝ} (hle : prm.pcMax ≤ subproblemMaxPc G prm ((I.1 + I.2) / 2)) :
    bisectStep G prm I = (I.1, (I.1 + I.2) / 2) := by
  rw [bisectStep]
  split_ifs with h
  · exfalso; linarith
  · rfl

/-- `n`-th bisection bracket `(p_{n,min}^d, p_{n,max}^d)` starting from `(0, prm.pdMax)`. -/
noncomputable def bisectIter (G : Set (EuclideanSpace ℝ (Fin 2))) (prm : D2DNetworkParams)
    (n : ℕ) : ℝ × ℝ :=
  (bisectStep G prm)^[n] (0, prm.pdMax)

/-- Zero-step base evaluation of `bisectIter`. -/
@[simp, grind =]
theorem bisectIter_zero (G : Set (EuclideanSpace ℝ (Fin 2))) (prm : D2DNetworkParams) :
    bisectIter G prm 0 = (0, prm.pdMax) := by
  rw [bisectIter, Function.iterate_zero, id_eq]

/-- Recursive step evaluation of `bisectIter`. -/
@[simp]
theorem bisectIter_succ (G : Set (EuclideanSpace ℝ (Fin 2))) (prm : D2DNetworkParams) (n : ℕ) :
    bisectIter G prm (n + 1) = bisectStep G prm (bisectIter G prm n) := by
  rw [bisectIter, Function.iterate_succ_apply', bisectIter]

/-- Midpoint iterate `p_n^d = (lo_n + hi_n) / 2` evaluated by Subproblem (30) at step `n`. -/
noncomputable def bisectMid (G : Set (EuclideanSpace ℝ (Fin 2))) (prm : D2DNetworkParams)
    (n : ℕ) : ℝ :=
  ((bisectIter G prm n).1 + (bisectIter G prm n).2) / 2

/-- Definitional unfolding of `bisectMid`. -/
theorem bisectMid_def (G : Set (EuclideanSpace ℝ (Fin 2))) (prm : D2DNetworkParams) (n : ℕ) :
    bisectMid G prm n = ((bisectIter G prm n).1 + (bisectIter G prm n).2) / 2 := by rfl

/-- Analytical iteration bound `⌈log₂(pdMax / ζ)⌉₊` for interval width `≤ ζ`. -/
noncomputable def bisectionIterBound (pdMax ζ : ℝ) : ℕ :=
  Nat.ceil (Real.logb 2 (pdMax / ζ))

/-- Definitional unfolding of `bisectionIterBound`. -/
theorem bisectionIterBound_def (pdMax ζ : ℝ) :
    bisectionIterBound pdMax ζ = Nat.ceil (Real.logb 2 (pdMax / ζ)) := by rfl

/-- Bounds and exact geometric halving width for `bisectIter G prm n`. -/
theorem bisectIter_bounds_and_width (G : Set (EuclideanSpace ℝ (Fin 2))) {prm : D2DNetworkParams}
    (hpdMax : 0 ≤ prm.pdMax) (n : ℕ) :
    0 ≤ (bisectIter G prm n).1 ∧
      (bisectIter G prm n).1 ≤ (bisectIter G prm n).2 ∧
      (bisectIter G prm n).2 ≤ prm.pdMax ∧
      (bisectIter G prm n).2 - (bisectIter G prm n).1 = prm.pdMax / 2 ^ n := by
  induction n with
  | zero => simp [hpdMax]
  | succ k ih =>
      rcases ih with ⟨h0, hle, hM, hw⟩
      rw [bisectIter_succ]
      rcases lt_or_ge
          (subproblemMaxPc G prm (((bisectIter G prm k).1 + (bisectIter G prm k).2) / 2))
          prm.pcMax with hlt | hge
      · rw [bisectStep_of_lt hlt]
        refine ⟨by linarith, by linarith, hM, ?_⟩
        have hhalf : prm.pdMax / (2 ^ k * 2) = (prm.pdMax / 2 ^ k) / 2 := by ring
        dsimp only; rw [pow_succ]; linarith
      · rw [bisectStep_of_le hge]
        refine ⟨h0, by linarith, by linarith, ?_⟩
        have hhalf : prm.pdMax / (2 ^ k * 2) = (prm.pdMax / 2 ^ k) / 2 := by ring
        dsimp only; rw [pow_succ]; linarith

/-- Bracket invariant: `(bisectIter G prm n).1 ≤ optPd G prm ≤ (bisectIter G prm n).2` holds at
every step `n` in both regimes. -/
theorem bisectIter_brackets_optPd {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    (hprm : IsValidParams prm) (hg_nn : ∀ g ∈ G, 0 ≤ g 0 ∧ 0 ≤ g 1)
    (hg_pos : ∃ g₀ ∈ G, 0 < g₀ 1)
    (hfeas : ∃ pc pd, RobustAllocationFeasible G prm pc pd) (n : ℕ) :
    (bisectIter G prm n).1 ≤ optPd G prm ∧ optPd G prm ≤ (bisectIter G prm n).2 := by
  have hg1 : ∀ g ∈ G, 0 ≤ g 1 := fun g hg ↦ (hg_nn g hg).2
  induction n with
  | zero =>
      rw [bisectIter_zero]
      exact optPd_mem_Icc hprm hg1 hg_pos
  | succ k ih =>
      obtain ⟨h0, hle, hM, _⟩ := bisectIter_bounds_and_width G hprm.pdMax_pos.le k
      set lo := (bisectIter G prm k).1
      set hi := (bisectIter G prm k).2
      set mid := (lo + hi) / 2
      have hmid_Icc : mid ∈ Set.Icc 0 prm.pdMax :=
        ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
      rw [bisectIter_succ]
      by_cases hlt : subproblemMaxPc G prm mid < prm.pcMax
      · rw [bisectStep_of_lt hlt]
        refine ⟨?_, ih.2⟩
        by_cases hreg : (regimeOnePdSet G prm).Nonempty
        · by_contra hgt
          have hpc := pcMax_le_subproblemMaxPc_of_regimeOne hprm hg_nn hg_pos hfeas hreg
            (not_le.mp hgt).le
          linarith
        · obtain ⟨hopt_eq, _, _⟩ := optPc_lt_pcMax_of_regimeTwo hprm hreg
          rw [hopt_eq]
          exact hmid_Icc.2
      · have hge : prm.pcMax ≤ subproblemMaxPc G prm mid := not_lt.mp hlt
        rw [bisectStep_of_le hge]
        refine ⟨ih.1, ?_⟩
        by_contra hgt
        have hlt_sub := subproblemMaxPc_lt_pcMax_of_lt_optPd hprm hg_nn hg_pos hmid_Icc.1
          (not_le.mp hgt)
        linarith

/-- Monotonicity of the bracket endpoints: `lo_n ≤ lo_{n+1}` and `hi_{n+1} ≤ hi_n`. -/
theorem bisectIter_nested (G : Set (EuclideanSpace ℝ (Fin 2))) {prm : D2DNetworkParams}
    (hpdMax : 0 ≤ prm.pdMax) (n : ℕ) :
    (bisectIter G prm n).1 ≤ (bisectIter G prm (n + 1)).1 ∧
      (bisectIter G prm (n + 1)).2 ≤ (bisectIter G prm n).2 := by
  obtain ⟨_, hle, _, _⟩ := bisectIter_bounds_and_width G hpdMax n
  rw [bisectIter_succ]
  rcases lt_or_ge (subproblemMaxPc G prm (((bisectIter G prm n).1 + (bisectIter G prm n).2) / 2))
      prm.pcMax with hlt | hge
  · rw [bisectStep_of_lt hlt]; exact ⟨by linarith, le_rfl⟩
  · rw [bisectStep_of_le hge]; exact ⟨le_rfl, by linarith⟩

/-- Error bound for the lower endpoint iterate: `|(bisectIter G prm n).1 - optPd| ≤ pdMax / 2^n`.
-/
theorem bisectIter_lo_error_le {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    (hprm : IsValidParams prm) (hg_nn : ∀ g ∈ G, 0 ≤ g 0 ∧ 0 ≤ g 1)
    (hg_pos : ∃ g₀ ∈ G, 0 < g₀ 1)
    (hfeas : ∃ pc pd, RobustAllocationFeasible G prm pc pd) (n : ℕ) :
    |(bisectIter G prm n).1 - optPd G prm| ≤ prm.pdMax / 2 ^ n := by
  have hbr := bisectIter_brackets_optPd hprm hg_nn hg_pos hfeas n
  have hw := (bisectIter_bounds_and_width G hprm.pdMax_pos.le n).2.2.2
  rw [abs_of_nonpos (sub_nonpos.mpr hbr.1)]
  linarith

/-- Error bound for the upper endpoint iterate: `|(bisectIter G prm n).2 - optPd| ≤ pdMax / 2^n`.
-/
theorem bisectIter_hi_error_le {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    (hprm : IsValidParams prm) (hg_nn : ∀ g ∈ G, 0 ≤ g 0 ∧ 0 ≤ g 1)
    (hg_pos : ∃ g₀ ∈ G, 0 < g₀ 1)
    (hfeas : ∃ pc pd, RobustAllocationFeasible G prm pc pd) (n : ℕ) :
    |(bisectIter G prm n).2 - optPd G prm| ≤ prm.pdMax / 2 ^ n := by
  have hbr := bisectIter_brackets_optPd hprm hg_nn hg_pos hfeas n
  have hw := (bisectIter_bounds_and_width G hprm.pdMax_pos.le n).2.2.2
  rw [abs_of_nonneg (sub_nonneg.mpr hbr.2)]
  linarith

/-- Sharper midpoint error bound: `|bisectMid G prm n - optPd| ≤ pdMax / 2 ^ (n + 1)`. -/
theorem bisectMid_error_le {G : Set (EuclideanSpace ℝ (Fin 2))} {prm : D2DNetworkParams}
    (hprm : IsValidParams prm) (hg_nn : ∀ g ∈ G, 0 ≤ g 0 ∧ 0 ≤ g 1)
    (hg_pos : ∃ g₀ ∈ G, 0 < g₀ 1)
    (hfeas : ∃ pc pd, RobustAllocationFeasible G prm pc pd) (n : ℕ) :
    |bisectMid G prm n - optPd G prm| ≤ prm.pdMax / 2 ^ (n + 1) := by
  have hbr := bisectIter_brackets_optPd hprm hg_nn hg_pos hfeas n
  have hw := (bisectIter_bounds_and_width G hprm.pdMax_pos.le n).2.2.2
  have hhalf : prm.pdMax / 2 ^ (n + 1) = (prm.pdMax / 2 ^ n) / 2 := by rw [pow_succ]; ring
  rw [bisectMid_def, abs_le]
  constructor <;> linarith

/-- In Regime 2 (`regimeOnePdSet G prm = ∅`), the upper bracket endpoint stays equal to
`prm.pdMax = optPd G prm` at every iteration. -/
theorem bisectIter_hi_eq_pdMax_of_regimeTwo {G : Set (EuclideanSpace ℝ (Fin 2))}
    {prm : D2DNetworkParams} (hprm : IsValidParams prm) (hg_pos : ∃ g₀ ∈ G, 0 < g₀ 1)
    (hempty : ¬ (regimeOnePdSet G prm).Nonempty) (n : ℕ) :
    (bisectIter G prm n).2 = prm.pdMax ∧ (bisectIter G prm n).2 = optPd G prm := by
  have hhi : (bisectIter G prm n).2 = prm.pdMax := by
    induction n with
    | zero => simp
    | succ k ih =>
        obtain ⟨h0, _, hM, _⟩ := bisectIter_bounds_and_width G hprm.pdMax_pos.le k
        have hmid_Icc : ((bisectIter G prm k).1 + (bisectIter G prm k).2) / 2 ∈
            Set.Icc 0 prm.pdMax := ⟨by linarith, by linarith⟩
        have hlt := subproblemMaxPc_lt_pcMax_of_regimeTwo hprm hg_pos hempty hmid_Icc
        rw [bisectIter_succ, bisectStep_of_lt hlt]
        exact ih
  exact ⟨hhi, hhi.trans (optPd_of_not_nonempty hempty).symm⟩

/-- The upper bracket endpoint `hi_n` always satisfies the D2D robust constraint at
`profilePc G prm hi_n`; moreover, `RobustAllocationFeasible` holds whenever `hi_n` also preserves
the cellular SINR floor `prm.γcMin` (automatically true in Regime 2, and in Regime 1 whenever
`prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB prm.pcMax prm.pdMax` or for large `n` when
`optPd` has strict cellular slack). -/
theorem bisectIter_hi_d2d_and_feasible_of_sinr {G : Set (EuclideanSpace ℝ (Fin 2))}
    {prm : D2DNetworkParams} (hprm : IsValidParams prm) (hg_nn : ∀ g ∈ G, 0 ≤ g 0 ∧ 0 ≤ g 1)
    (hg_pos : ∃ g₀ ∈ G, 0 < g₀ 1)
    (hfeas : ∃ pc pd, RobustAllocationFeasible G prm pc pd) (n : ℕ) :
    (∀ g ∈ G, prm.γdMin ≤
        ⟪powerVec prm.σ2 prm.γdMin (profilePc G prm (bisectIter G prm n).2)
          (bisectIter G prm n).2, g⟫_ℝ) ∧
      (prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB
          (profilePc G prm (bisectIter G prm n).2) (bisectIter G prm n).2 →
        RobustAllocationFeasible G prm
          (profilePc G prm (bisectIter G prm n).2) (bisectIter G prm n).2) := by
  have hg0 : ∀ g ∈ G, 0 ≤ g 0 := fun g hg ↦ (hg_nn g hg).1
  have hg1 : ∀ g ∈ G, 0 ≤ g 1 := fun g hg ↦ (hg_nn g hg).2
  have hbr := bisectIter_brackets_optPd hprm hg_nn hg_pos hfeas n
  obtain ⟨h0, hle, hM, _⟩ := bisectIter_bounds_and_width G hprm.pdMax_pos.le n
  have hhi0 : 0 ≤ (bisectIter G prm n).2 := h0.trans hle
  have hpc_nonneg : 0 ≤ profilePc G prm (bisectIter G prm n).2 := by
    rw [profilePc_def]
    exact le_min hprm.pcMax_pos.le
      (d2dMaxPc_nonneg (bddAbove_d2dPcSet_of_exists_pos hprm.σ2_pos hprm.γdMin_pos hg_pos _))
  have hd2d : ∀ g ∈ G, prm.γdMin ≤
      ⟪powerVec prm.σ2 prm.γdMin (profilePc G prm (bisectIter G prm n).2)
        (bisectIter G prm n).2, g⟫_ℝ := by
    by_cases hreg : (regimeOnePdSet G prm).Nonempty
    · have hmem_pd : optPd G prm ∈ regimeOnePdSet G prm := by
        rw [optPd_of_nonempty hreg]
        exact (isClosed_regimeOnePdSet hprm hg1 hg_pos).csInf_mem hreg
          ⟨0, fun _ hx ↦ (mem_regimeOnePdSet_iff.mp hx).1.1⟩
      have hd2d_le : prm.pcMax ≤ d2dMaxPc G prm (bisectIter G prm n).2 :=
        (mem_regimeOnePdSet_iff.mp hmem_pd).2.trans
          (monotone_d2dMaxPc hprm.σ2_pos hprm.γdMin_pos hg0 hg_pos hbr.2)
      have hpc_eq : profilePc G prm (bisectIter G prm n).2 = prm.pcMax := by
        rw [profilePc_def]; exact min_eq_left hd2d_le
      rw [hpc_eq]
      exact (mem_d2dPcSet_iff.mp ((pcMax_le_d2dMaxPc_iff hprm hg1 hg_pos _).mp hd2d_le)).2
    · obtain ⟨_, hhi_eq⟩ := bisectIter_hi_eq_pdMax_of_regimeTwo hprm hg_pos hreg n
      have hpc_eq : profilePc G prm (bisectIter G prm n).2 = optPc G prm := by
        rw [profilePc_def, optPc_def, hhi_eq]
      rw [hpc_eq, hhi_eq]
      exact (robustAllocationFeasible_iff.mp
        (isOptimalPowerPair_iff.mp (isOptimalPowerPair_optPair hprm hg_nn hg_pos hfeas)).1).2.1
  refine ⟨hd2d, fun hc ↦ robustAllocationFeasible_iff.mpr ⟨hc, hd2d, hpc_nonneg, ?_, hhi0, hM⟩⟩
  rw [profilePc_def]
  exact min_le_left _ _

/-- Monotone upward convergence of `profileRate G prm (bisectIter G prm n).2` towards
`optRate G prm`, together with an explicit exponential rate-gap bound `O(2⁻ⁿ)`. -/
theorem bisectIter_profileRate_mono_and_gap_le {G : Set (EuclideanSpace ℝ (Fin 2))}
    {prm : D2DNetworkParams} (hprm : IsValidParams prm) (hg_nn : ∀ g ∈ G, 0 ≤ g 0 ∧ 0 ≤ g 1)
    (hg_pos : ∃ g₀ ∈ G, 0 < g₀ 1)
    (hfeas : ∃ pc pd, RobustAllocationFeasible G prm pc pd) (n : ℕ) :
    profileRate G prm (bisectIter G prm n).2 ≤
        profileRate G prm (bisectIter G prm (n + 1)).2 ∧
      profileRate G prm (bisectIter G prm n).2 ≤ optRate G prm ∧
      0 ≤ optRate G prm - profileRate G prm (bisectIter G prm n).2 ∧
      optRate G prm - profileRate G prm (bisectIter G prm n).2 ≤
        (prm.B * prm.pcMax * prm.gc * prm.gdB / (Real.log 2 * prm.σ2 ^ 2)) *
          (prm.pdMax / 2 ^ n) := by
  have hg0 : ∀ g ∈ G, 0 ≤ g 0 := fun g hg ↦ (hg_nn g hg).1
  have hg1 : ∀ g ∈ G, 0 ≤ g 1 := fun g hg ↦ (hg_nn g hg).2
  have hanti := profileRate_antiOn_optPd_Icc hprm hg_nn hg_pos
  have hbr_n := bisectIter_brackets_optPd hprm hg_nn hg_pos hfeas n
  have hbr_s := bisectIter_brackets_optPd hprm hg_nn hg_pos hfeas (n + 1)
  have hbw_n := bisectIter_bounds_and_width G hprm.pdMax_pos.le n
  have hbw_s := bisectIter_bounds_and_width G hprm.pdMax_pos.le (n + 1)
  have hnest := bisectIter_nested G hprm.pdMax_pos.le n
  have hpd_Icc := optPd_mem_Icc hprm hg1 hg_pos
  have hmono_step :
      profileRate G prm (bisectIter G prm n).2 ≤
        profileRate G prm (bisectIter G prm (n + 1)).2 :=
    hanti ⟨hbr_s.2, hbw_s.2.2.1⟩ ⟨hbr_n.2, hbw_n.2.2.1⟩ hnest.2
  have hopt_prof : optRate G prm = profileRate G prm (optPd G prm) := by
    rw [optRate_eq_cellularRate, profileRate_def, optPc_def, profilePc_def]
  have hle_opt : profileRate G prm (bisectIter G prm n).2 ≤ optRate G prm := by
    rw [hopt_prof]
    exact hanti ⟨le_rfl, hpd_Icc.2⟩ ⟨hbr_n.2, hbw_n.2.2.1⟩ hbr_n.2
  have hgap :
      optRate G prm - profileRate G prm (bisectIter G prm n).2 ≤
        (prm.B * prm.pcMax * prm.gc * prm.gdB / (Real.log 2 * prm.σ2 ^ 2)) *
          (prm.pdMax / 2 ^ n) := by
    by_cases hreg : (regimeOnePdSet G prm).Nonempty
    · have hmem_pd : optPd G prm ∈ regimeOnePdSet G prm := by
        rw [optPd_of_nonempty hreg]
        exact (isClosed_regimeOnePdSet hprm hg1 hg_pos).csInf_mem hreg
          ⟨0, fun _ hx ↦ (mem_regimeOnePdSet_iff.mp hx).1.1⟩
      have hpc_opt : optPc G prm = prm.pcMax := optPc_eq_pcMax_of_regimeOne hprm hg1 hg_pos hreg
      have hd2d_hi : prm.pcMax ≤ d2dMaxPc G prm (bisectIter G prm n).2 :=
        (mem_regimeOnePdSet_iff.mp hmem_pd).2.trans
          (monotone_d2dMaxPc hprm.σ2_pos hprm.γdMin_pos hg0 hg_pos hbr_n.2)
      have hpc_hi : profilePc G prm (bisectIter G prm n).2 = prm.pcMax := by
        rw [profilePc_def]; exact min_eq_left hd2d_hi
      set hi := (bisectIter G prm n).2
      set s1 := cellularSinr prm.σ2 prm.gc prm.gdB prm.pcMax (optPd G prm)
      set s2 := cellularSinr prm.σ2 prm.gc prm.gdB prm.pcMax hi
      have hs1_nn : 0 ≤ s1 := cellularSinr_nonneg hprm.σ2_pos hprm.gc_pos.le hprm.gdB_nonneg
        hprm.pcMax_pos.le hpd_Icc.1
      have hs2_nn : 0 ≤ s2 := cellularSinr_nonneg hprm.σ2_pos hprm.gc_pos.le hprm.gdB_nonneg
        hprm.pcMax_pos.le (hpd_Icc.1.trans hbr_n.2)
      have h1s1 : 0 < 1 + s1 := by linarith
      have h1s2 : 0 < 1 + s2 := by linarith
      have hlog_eq :
          optRate G prm - profileRate G prm hi =
            (prm.B / Real.log 2) * Real.log ((1 + s1) / (1 + s2)) := by
        rw [optRate_eq_cellularRate, profileRate_def, hpc_opt, hpc_hi,
          cellularRate_def, cellularRate_def, Real.logb, Real.logb,
          Real.log_div h1s1.ne' h1s2.ne']
        ring
      have hlog_le : Real.log ((1 + s1) / (1 + s2)) ≤ s1 - s2 := by
        have hpos_div : 0 < (1 + s1) / (1 + s2) := div_pos h1s1 h1s2
        have h1 := Real.log_le_sub_one_of_pos hpos_div
        have hsub : (1 + s1) / (1 + s2) - 1 = (s1 - s2) / (1 + s2) := by
          field_simp [h1s2.ne']; ring
        have hs2_le : s2 ≤ s1 := cellularSinr_antitone_pd hprm.σ2_pos hprm.gc_pos.le
          hprm.gdB_nonneg hprm.pcMax_pos.le hpd_Icc.1 hbr_n.2
        have hdiv_le : (s1 - s2) / (1 + s2) ≤ s1 - s2 :=
          div_le_self (sub_nonneg.mpr hs2_le) (by linarith)
        linarith
      have hden1 : 0 < prm.σ2 + optPd G prm * prm.gdB := by
        have := mul_nonneg hpd_Icc.1 hprm.gdB_nonneg; linarith [hprm.σ2_pos]
      have hden2 : 0 < prm.σ2 + hi * prm.gdB := by
        have := mul_nonneg (hpd_Icc.1.trans hbr_n.2) hprm.gdB_nonneg; linarith [hprm.σ2_pos]
      have hs_diff :
          s1 - s2 =
            prm.pcMax * prm.gc * prm.gdB * (hi - optPd G prm) /
              ((prm.σ2 + optPd G prm * prm.gdB) * (prm.σ2 + hi * prm.gdB)) := by
        dsimp [s1, s2]
        rw [cellularSinr_def, cellularSinr_def]
        have hden1' : prm.σ2 + prm.gdB * optPd G prm ≠ 0 := by linarith [hden1]
        have hden2' : prm.σ2 + prm.gdB * hi ≠ 0 := by linarith [hden2]
        field_simp [hden1', hden2']
        ring
      have hden_ge : prm.σ2 ^ 2 ≤
          (prm.σ2 + optPd G prm * prm.gdB) * (prm.σ2 + hi * prm.gdB) := by
        have h1 : prm.σ2 ≤ prm.σ2 + optPd G prm * prm.gdB :=
          le_add_of_nonneg_right (mul_nonneg hpd_Icc.1 hprm.gdB_nonneg)
        have h2 : prm.σ2 ≤ prm.σ2 + hi * prm.gdB :=
          le_add_of_nonneg_right (mul_nonneg (hpd_Icc.1.trans hbr_n.2) hprm.gdB_nonneg)
        simpa [sq] using mul_le_mul h1 h2 hprm.σ2_pos.le hden1.le
      have hnum_nn : 0 ≤ prm.pcMax * prm.gc * prm.gdB * (hi - optPd G prm) :=
        mul_nonneg (mul_nonneg (mul_nonneg hprm.pcMax_pos.le hprm.gc_pos.le) hprm.gdB_nonneg)
          (sub_nonneg.mpr hbr_n.2)
      have hs_bound :
          s1 - s2 ≤ (prm.pcMax * prm.gc * prm.gdB / prm.σ2 ^ 2) * (hi - optPd G prm) := by
        rw [hs_diff]
        calc prm.pcMax * prm.gc * prm.gdB * (hi - optPd G prm) /
              ((prm.σ2 + optPd G prm * prm.gdB) * (prm.σ2 + hi * prm.gdB))
            ≤ prm.pcMax * prm.gc * prm.gdB * (hi - optPd G prm) / prm.σ2 ^ 2 :=
                div_le_div_of_nonneg_left hnum_nn (sq_pos_of_pos hprm.σ2_pos) hden_ge
          _ = (prm.pcMax * prm.gc * prm.gdB / prm.σ2 ^ 2) * (hi - optPd G prm) := by ring
      have hhi_err : hi - optPd G prm ≤ prm.pdMax / 2 ^ n := by
        linarith [hbr_n.1, hbw_n.2.2.2]
      have hconst_nn : 0 ≤ prm.pcMax * prm.gc * prm.gdB / prm.σ2 ^ 2 := by
        exact div_nonneg (mul_nonneg (mul_nonneg hprm.pcMax_pos.le hprm.gc_pos.le) hprm.gdB_nonneg)
          (sq_nonneg _)
      have hB_nn : 0 ≤ prm.B / Real.log 2 :=
        div_nonneg hprm.B_pos.le (Real.log_pos one_lt_two).le
      rw [hlog_eq]
      calc (prm.B / Real.log 2) * Real.log ((1 + s1) / (1 + s2))
          ≤ (prm.B / Real.log 2) * (s1 - s2) := mul_le_mul_of_nonneg_left hlog_le hB_nn
        _ ≤ (prm.B / Real.log 2) *
              ((prm.pcMax * prm.gc * prm.gdB / prm.σ2 ^ 2) * (hi - optPd G prm)) :=
            mul_le_mul_of_nonneg_left hs_bound hB_nn
        _ ≤ (prm.B / Real.log 2) *
              ((prm.pcMax * prm.gc * prm.gdB / prm.σ2 ^ 2) * (prm.pdMax / 2 ^ n)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhi_err hconst_nn) hB_nn
        _ = (prm.B * prm.pcMax * prm.gc * prm.gdB / (Real.log 2 * prm.σ2 ^ 2)) *
              (prm.pdMax / 2 ^ n) := by ring
    · obtain ⟨_, hhi_eq⟩ := bisectIter_hi_eq_pdMax_of_regimeTwo hprm hg_pos hreg n
      have hprof_eq : profileRate G prm (bisectIter G prm n).2 = optRate G prm := by
        rw [hhi_eq, hopt_prof]
      rw [hprof_eq, sub_self]
      have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
      positivity [hprm.B_pos, hprm.pcMax_pos, hprm.gc_pos, hprm.gdB_nonneg, hprm.pdMax_pos]
  exact ⟨hmono_step, hle_opt, sub_nonneg.mpr hle_opt, hgap⟩

/-- Iteration complexity theorem: once `bisectionIterBound pdMax ζ ≤ n`, the bracket width is at
most `ζ` (`pdMax / 2 ^ n ≤ ζ`), so both endpoints lie within `ζ` of `optPd G prm` and the
midpoint lies within `ζ / 2` of `optPd G prm`. -/
theorem bisectIter_width_le_of_iterBound_le {pdMax ζ : ℝ} (hpdMax : 0 < pdMax) (hζ : 0 < ζ)
    {n : ℕ} (hn : bisectionIterBound pdMax ζ ≤ n) :
    pdMax / 2 ^ n ≤ ζ := by
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  by_cases hle1 : pdMax ≤ ζ
  · calc pdMax / 2 ^ n ≤ pdMax / 1 := by
          refine div_le_div_of_nonneg_left hpdMax.le zero_lt_one ?_
          exact_mod_cast Nat.one_le_two_pow
      _ = pdMax := div_one _
      _ ≤ ζ := hle1
  · have hratio_gt : 1 < pdMax / ζ := (one_lt_div hζ).mpr (not_le.mp hle1)
    have hlog_le : Real.logb 2 (pdMax / ζ) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have hpow : (2 : ℝ) ^ Real.logb 2 (pdMax / ζ) ≤ (2 : ℝ) ^ (n : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two hlog_le
    rw [Real.rpow_logb zero_lt_two (by norm_num) (zero_lt_one.trans hratio_gt),
      Real.rpow_natCast] at hpow
    rw [div_le_iff₀ h2n_pos]
    have hmul := (div_le_iff₀ hζ).mp hpow
    linarith

/-- Concrete 17-iteration convergence certificate for the simulation setup (`P_max^d = 20 dBm =
100 mW = 0.1 W`, termination threshold `ζ = 10⁻⁶`, Section V-B / Figs. 5--6): `bisectionIterBound`
evaluates to `17`, guaranteeing bracket width `< 10⁻⁶` and midpoint error `< 5 × 10⁻⁷` within `17`
iterations (whereas `16` iterations only achieve width `0.1 / 2^16 > 10⁻⁶`). -/
theorem bisection_seventeen_iters_at_twenty_dBm :
    bisectionIterBound (1 / 10 : ℝ) (1 / 10 ^ 6) = 17 ∧
      (1 / 10 : ℝ) / 2 ^ 17 < 1 / 10 ^ 6 ∧
      (1 / 10 ^ 6 : ℝ) < (1 / 10 : ℝ) / 2 ^ 16 := by
  have hlog_gt : (16 : ℝ) < Real.logb 2 ((1 / 10 : ℝ) / (1 / 10 ^ 6)) := by
    have h16 : (16 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (16 : ℕ)) := by
      rw [← Real.rpow_natCast, Real.logb_rpow zero_lt_two (by norm_num)]; norm_num
    rw [h16]
    exact Real.logb_lt_logb one_lt_two (by positivity) (by norm_num)
  have hlog_le : Real.logb 2 ((1 / 10 : ℝ) / (1 / 10 ^ 6)) ≤ (17 : ℝ) := by
    have h17 : (17 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (17 : ℕ)) := by
      rw [← Real.rpow_natCast, Real.logb_rpow zero_lt_two (by norm_num)]; norm_num
    rw [h17]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) (by norm_num)
  have hceil : bisectionIterBound (1 / 10 : ℝ) (1 / 10 ^ 6) = 17 := by
    rw [bisectionIterBound_def]
    exact le_antisymm (Nat.ceil_le.mpr hlog_le) (Nat.lt_ceil.mpr hlog_gt)
  exact ⟨hceil, by norm_num, by norm_num⟩

end BisectionAlgorithm

/-! ### 3. Counterexamples to Literal Algorithm 1 (``, lines 394--403) -/

section LiteralAlgorithm1Errata

/-- Literal Algorithm 1 (`L396--402`) branches strictly using `p_m^c > P_max^c + ζ`,
`p_m^c < P_max^c - ζ`, and `P_max^c - ζ < p_m^c < P_max^c + ζ`: at both boundary values
`p_m^c = P_max^c - ζ` and `p_m^c = P_max^c + ζ`, all three branch guards are simultaneously
false for every `ζ > 0`. -/
theorem literal_alg1_three_way_branch_gap {pcMax ζ : ℝ} (hζ : 0 < ζ) :
    (let pmc := pcMax - ζ;
      ¬ (pmc > pcMax + ζ) ∧ ¬ (pmc < pcMax - ζ) ∧ ¬ (pcMax - ζ < pmc ∧ pmc < pcMax + ζ)) ∧
    (let pmc := pcMax + ζ;
      ¬ (pmc > pcMax + ζ) ∧ ¬ (pmc < pcMax - ζ) ∧ ¬ (pcMax - ζ < pmc ∧ pmc < pcMax + ζ)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> (intro h; linarith)

/-- Concrete Regime 1 D2D instance (`G = {!₂[6, 1]}`, `pcMax = pdMax = 1`, `optPd = 1 / 3`)
refuting two literal features of Algorithm 1 (lines 394--403) for `ζ = 1 / 4`:
(1) `bisectMid G prm n ≤ 1 / 2 < prm.pdMax - ζ` for ALL `n : ℕ`, so the literal loop condition
`while p_k^d < P_max^d - ζ` never becomes false; and
(2) at iteration `n = 2` (`bisectMid G prm 2 = 3 / 8`), `subproblemMaxPc G prm (bisectMid G prm 2) =
prm.pcMax + ζ`, hitting the open-interval gap of all three literal `if / elseif / elseif`
branches. -/
theorem exists_literal_alg1_nontermination_and_branch_gap :
    ∃ (G : Set (EuclideanSpace ℝ (Fin 2))) (prm : D2DNetworkParams) (ζ : ℝ),
      IsValidParams prm ∧ (∀ g ∈ G, 0 ≤ g 0 ∧ 0 ≤ g 1) ∧ (∃ g₀ ∈ G, 0 < g₀ 1) ∧
      0 < ζ ∧ ζ < 1 ∧ (∃ pc pd, RobustAllocationFeasible G prm pc pd) ∧
      optPd G prm = 1 / 3 ∧
      (∀ n : ℕ, bisectMid G prm n < prm.pdMax - ζ) ∧
      (let pmc2 := subproblemMaxPc G prm (bisectMid G prm 2);
        pmc2 = prm.pcMax + ζ ∧
        ¬ (pmc2 > prm.pcMax + ζ) ∧ ¬ (pmc2 < prm.pcMax - ζ) ∧
        ¬ (prm.pcMax - ζ < pmc2 ∧ pmc2 < prm.pcMax + ζ)) := by
  let G : Set (EuclideanSpace ℝ (Fin 2)) := {(!₂[6, 1] : EuclideanSpace ℝ (Fin 2))}
  let prm : D2DNetworkParams := ⟨1, 1, 2, 1, 1, 1, 1, 1, 1 / 4⟩
  let ζ : ℝ := 1 / 4
  have hprm : IsValidParams prm := by simp [prm]; norm_num
  have hg_nn : ∀ g ∈ G, 0 ≤ g 0 ∧ 0 ≤ g 1 := by
    intro g hg; rw [Set.mem_singleton_iff] at hg; subst hg; simp
  have hg_pos : ∃ g₀ ∈ G, 0 < g₀ 1 := ⟨!₂[6, 1], rfl, by simp⟩
  have hd2d_iff : ∀ pd pc, (∀ g ∈ G, prm.γdMin ≤ ⟪powerVec prm.σ2 prm.γdMin pc pd, g⟫_ℝ) ↔
      pc ≤ 6 * pd - 1 := fun pd pc ↦ by
    simp only [G, Set.mem_singleton_iff, forall_eq, inner_powerVec_eq, prm]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> intro h <;> linarith
  have hfeas : ∃ pc pd, RobustAllocationFeasible G prm pc pd := by
    refine ⟨1, 1 / 3, robustAllocationFeasible_iff.mpr ⟨?_, ?_, by norm_num, by norm_num [prm],
      by norm_num, by norm_num [prm]⟩⟩
    · rw [cellularSinr_def]; dsimp [prm]; norm_num
    · rw [hd2d_iff]; norm_num
  have hsub_val : ∀ pd, 1 / 3 ≤ pd → subproblemMaxPc G prm pd = 6 * pd - 1 := fun pd hpd ↦ by
    have hpc_nonneg : 0 ≤ 6 * pd - 1 := by linarith
    have hpc_le : 6 * pd - 1 ≤ 6 * pd - 1 := le_rfl
    have hsinr : prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB (6 * pd - 1) pd := by
      rw [cellularSinr_def, le_div_iff₀ (by dsimp [prm]; positivity)]
      dsimp [prm]; nlinarith
    have hmem : 6 * pd - 1 ∈ {pc | Subproblem30Feasible G prm pd pc} :=
      subproblem30Feasible_iff.mpr ⟨hsinr, (hd2d_iff pd _).mpr hpc_le, hpc_nonneg⟩
    have hbdd : ∀ pc ∈ {pc | Subproblem30Feasible G prm pd pc}, pc ≤ 6 * pd - 1 := fun pc hpc ↦
      (hd2d_iff pd pc).mp (subproblem30Feasible_iff.mp hpc).2.1
    rw [subproblemMaxPc_def]
    exact le_antisymm (csSup_le ⟨6 * pd - 1, hmem⟩ hbdd) (le_csSup ⟨6 * pd - 1, hbdd⟩ hmem)
  have hsub_lt : ∀ pd, pd < 1 / 3 → subproblemMaxPc G prm pd < 1 := fun pd hpd ↦ by
    by_cases hne : {pc | Subproblem30Feasible G prm pd pc}.Nonempty
    · rw [subproblemMaxPc_def]
      have hsup : sSup {pc | Subproblem30Feasible G prm pd pc} ≤ 6 * pd - 1 :=
        csSup_le hne fun pc hpc ↦ (hd2d_iff pd pc).mp (subproblem30Feasible_iff.mp hpc).2.1
      linarith
    · rw [subproblemMaxPc_eq_zero_of_empty (Set.not_nonempty_iff_eq_empty.mp hne)]
      exact one_pos
  have hmem_one_third : (1 / 3 : ℝ) ∈ regimeOnePdSet G prm := by
    refine mem_regimeOnePdSet_iff.mpr ⟨⟨by norm_num, by norm_num [prm]⟩, ?_⟩
    rw [d2dMaxPc_def]
    have hmem : (1 : ℝ) ∈ d2dPcSet G prm (1 / 3) :=
      mem_d2dPcSet_iff.mpr ⟨by norm_num, (hd2d_iff (1 / 3) 1).mpr (by norm_num)⟩
    have hbdd := bddAbove_d2dPcSet_of_exists_pos hprm.σ2_pos hprm.γdMin_pos hg_pos (1 / 3)
    simpa [prm] using le_csSup hbdd hmem
  have hreg : (regimeOnePdSet G prm).Nonempty := ⟨1 / 3, hmem_one_third⟩
  have hopt_eq : optPd G prm = 1 / 3 := by
    rw [optPd_of_nonempty hreg]
    refine le_antisymm (csInf_le ⟨0, fun _ hx ↦ (mem_regimeOnePdSet_iff.mp hx).1.1⟩
      hmem_one_third) (le_csInf hreg fun pd hpd ↦ ?_)
    have hle := (mem_regimeOnePdSet_iff.mp hpd).2
    by_contra hlt
    have hlt' : pd < 1 / 3 := not_le.mp hlt
    have hnot : d2dMaxPc G prm pd < prm.pcMax := by
      by_cases hne_d : (d2dPcSet G prm pd).Nonempty
      · rw [d2dMaxPc_def]
        have hsup : sSup (d2dPcSet G prm pd) ≤ 6 * pd - 1 :=
          csSup_le hne_d fun pc hpc ↦ (hd2d_iff pd pc).mp (mem_d2dPcSet_iff.mp hpc).2
        dsimp [prm]; linarith
      · rw [d2dMaxPc_eq_zero_of_empty (Set.not_nonempty_iff_eq_empty.mp hne_d)]
        exact hprm.pcMax_pos
    linarith
  have hiter0 : bisectIter G prm 0 = (0, 1) := by simp [prm]
  have hiter1 : bisectIter G prm 1 = (0, 1 / 2) := by
    rw [bisectIter_succ, hiter0]
    have hmid : ((0 : ℝ) + 1) / 2 = 1 / 2 := by norm_num
    have hge : prm.pcMax ≤ subproblemMaxPc G prm (((0 : ℝ) + 1) / 2) := by
      rw [hmid, hsub_val (1 / 2) (by norm_num)]; norm_num [prm]
    rw [bisectStep_of_le hge, hmid]
  have hiter2 : bisectIter G prm 2 = (1 / 4, 1 / 2) := by
    rw [bisectIter_succ, hiter1]
    have hmid : ((0 : ℝ) + 1 / 2) / 2 = 1 / 4 := by norm_num
    have hlt : subproblemMaxPc G prm (((0 : ℝ) + 1 / 2) / 2) < prm.pcMax := by
      rw [hmid]; simpa [prm] using hsub_lt (1 / 4) (by norm_num)
    rw [bisectStep_of_lt hlt, hmid]
  have hhi_le : ∀ n : ℕ, 1 ≤ n → (bisectIter G prm n).2 ≤ 1 / 2 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [hiter1]
    | succ k _ ih => exact (bisectIter_nested G hprm.pdMax_pos.le k).2.trans ih
  have hmid_lt : ∀ n : ℕ, bisectMid G prm n < prm.pdMax - ζ := by
    intro n
    cases n with
    | zero =>
        rw [bisectMid_def, hiter0]
        norm_num [prm, ζ]
    | succ k =>
        have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
        have hle_k := (bisectIter_bounds_and_width G hprm.pdMax_pos.le (k + 1)).2.1
        have hhi_k := hhi_le (k + 1) hk1
        rw [bisectMid_def]
        dsimp [prm, ζ]
        linarith
  have hmid2 : bisectMid G prm 2 = 3 / 8 := by
    rw [bisectMid_def, hiter2]; norm_num
  have hpmc2 : subproblemMaxPc G prm (bisectMid G prm 2) = prm.pcMax + ζ := by
    rw [hmid2, hsub_val (3 / 8) (by norm_num)]
    norm_num [prm, ζ]
  have hgap :=
    (literal_alg1_three_way_branch_gap (pcMax := prm.pcMax) (ζ := ζ) (by norm_num [ζ])).2
  dsimp only at hgap
  refine ⟨G, prm, ζ, hprm, hg_nn, hg_pos, by norm_num [ζ], by norm_num [ζ], hfeas, hopt_eq,
    hmid_lt, hpmc2, ?_⟩
  rw [hpmc2]
  exact hgap

end LiteralAlgorithm1Errata

/-! ### 4. Quantile-SVC Polytope Training Coverage and Monotone Shrinkage (Section V) -/

section QuantileSVCCoverage

/-- Exact `(1 - ε)` empirical training coverage of the 2D Quantile-SVC WGIK polytope
`wgikPolytopeSet Q ξ lam (wgikPolytopeRadius Q ξ lam lε)` under any constant-diagonal WGIK kernel
feature realization (`Section V-A / V-B`, clarifying line 760): when calibrated with the repaired
squared score (`quantileSvcScore`), the 2D polytope equals the feature sphere and always covers at
least `1 - ε` of the empirical sample measure. -/
theorem quantileSvc_wgikPolytope_empirical_coverage_ge {N : ℕ} (hN : 0 < N)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : EuclideanSpace ℝ (Fin 2) → H} {ξ : Fin N → EuclideanSpace ℝ (Fin 2)}
    {ρ : H} {lam : Fin N → ℝ} (hρ : ρ = Optimization.svddDualCenter φ ξ lam)
    (hlam_nn : ∀ i, 0 ≤ lam i) {Ξ : Fin 2 → ℝ} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hξ_inner : ∀ i j : Fin N, ⟪φ (ξ i), φ (ξ j)⟫_ℝ = d2dWgikKernel Ξ Q (ξ i) (ξ j))
    {ε : ℝ} (hε : 0 ≤ ε) {lε : Fin N}
    (hlε : quantileSvcScore φ ρ (ξ lε) = quantileSvcRadius hN φ ρ ξ ε) :
    1 - ε ≤
      (TauCeti.Probability.empiricalFiniteMeasure ξ :
          MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))).real
        (wgikPolytopeSet Q ξ lam (wgikPolytopeRadius Q ξ lam lε)) := by
  classical
  have hmeas := measurableSet_wgikPolytopeSet Q ξ lam (wgikPolytopeRadius Q ξ lam lε)
  have hreal :
      (TauCeti.Probability.empiricalFiniteMeasure ξ :
          MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))).real
          (wgikPolytopeSet Q ξ lam (wgikPolytopeRadius Q ξ lam lε)) =
        ((Finset.univ.filter fun i ↦
          ‖φ (ξ i) - ρ‖ ^ 2 ≤ quantileSvcRadius hN φ ρ ξ ε).card : ℝ) / (N : ℝ) := by
    rw [MeasureTheory.Measure.real, TauCeti.Probability.empiricalFiniteMeasure_apply hmeas,
      Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun i _ ↦ by
        by_cases hm : ξ i ∈ wgikPolytopeSet Q ξ lam (wgikPolytopeRadius Q ξ lam lε)
        · rw [Set.indicator_of_mem hm]; simp
        · rw [Set.indicator_of_notMem hm]; simp),
      Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiag : ‖φ (ξ i)‖ ^ 2 = d2dWgikKernel Ξ Q (ξ i) (ξ i) :=
      (real_inner_self_eq_norm_sq _).symm.trans (hξ_inner i i)
    have hequiv := quantileSvc_uncertaintySet_eq_wgikPolytopeSet_of_kernel hρ hlam_nn
      hdiag (fun j ↦ hξ_inner i j) hξ_inner hlε.symm
    rw [mem_svcUncertaintySet_iff] at hequiv
    by_cases hm : ξ i ∈ wgikPolytopeSet Q ξ lam (wgikPolytopeRadius Q ξ lam lε)
    · have hsq : ‖φ (ξ i) - ρ‖ ^ 2 ≤ quantileSvcRadius hN φ ρ ξ ε := hequiv.mpr hm
      rw [Set.indicator_of_mem hm]
      simp [hsq]
    · have hnsq : ¬ (‖φ (ξ i) - ρ‖ ^ 2 ≤ quantileSvcRadius hN φ ρ ξ ε) :=
        fun h ↦ hm (hequiv.mp h)
      rw [Set.indicator_of_notMem hm]
      simp [hnsq]
  rw [hreal]
  exact quantileSvcRadius_empirical_coverage_ge hN φ ρ ξ hε

/-- Nested shrinkage of the Quantile-SVC WGIK polytope (`L690`, `L698`): increasing outage
tolerance `ε₁ ≤ ε₂` shrinks the calibrated WGIK polytope while keeping `lam` and the support set
`svcSupportSet lam` unchanged. -/
theorem quantileSvc_polytope_subset_of_eps_le {N : ℕ} (hN : 0 < N)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : EuclideanSpace ℝ (Fin 2) → H} {ξ : Fin N → EuclideanSpace ℝ (Fin 2)}
    {ρ : H} {lam : Fin N → ℝ} (hρ : ρ = Optimization.svddDualCenter φ ξ lam)
    (hlam_nn : ∀ i, 0 ≤ lam i) {Ξ : Fin 2 → ℝ} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hξ_inner : ∀ i j : Fin N, ⟪φ (ξ i), φ (ξ j)⟫_ℝ = d2dWgikKernel Ξ Q (ξ i) (ξ j))
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {l₁ l₂ : Fin N}
    (hl₁ : quantileSvcScore φ ρ (ξ l₁) = quantileSvcRadius hN φ ρ ξ ε₁)
    (hl₂ : quantileSvcScore φ ρ (ξ l₂) = quantileSvcRadius hN φ ρ ξ ε₂) :
    wgikPolytopeSet Q ξ lam (wgikPolytopeRadius Q ξ lam l₂) ⊆
      wgikPolytopeSet Q ξ lam (wgikPolytopeRadius Q ξ lam l₁) :=
  wgikPolytopeSet_mono Q ξ lam
    (quantileSvc_wgikPolytopeRadius_mono_of_eps hN hρ hlam_nn hξ_inner hε hl₁ hl₂)

end QuantileSVCCoverage

end Papers.arxiv_2105_08324

end
