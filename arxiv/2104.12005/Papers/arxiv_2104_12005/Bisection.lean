module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pavlos S. Bouzinis, Panagiotis D. Diamantoulakis,
and George K. Karagiannidis, "Wireless Federated Learning (WFL) for 6G Networks - Part II:
The Compute-then-Transmit NOMA Paradigm", arXiv:2104.12005 (v1),
https://arxiv.org/abs/2104.12005. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Nonconvex.OneDimUnimodal.Search
public import Papers.arxiv_2104_12005.TimeSharing

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compute-then-Transmit NOMA with Time-Sharing: Unimodal Delay Structure and 1D Search

Formalization of Section 3.1 (Lemma 2, Eq. (19), and Algorithm 1 ``) of
`arXiv:2104.12005v1` (*Wireless Federated Learning (WFL) for 6G Networks -- Part II: The
Compute-then-Transmit NOMA Paradigm*) under standard Lean axioms:

1. **Regularity, strict convexity, and unique global minimizer**: upward-closure and convexity of
   `{τ | FeasibleAt net τ}`, continuity of `TauCeti.decSort (gainCoeff net ·) i` and
   `suffixGainSum` on `(0, +∞)`, continuity of `lambertArg`, `branchOptTime`,
   `optTransmissionTime`, and `totalDelay` on `{τ | FeasibleAt net τ}`, strict antitonicity and
   strict convexity of `optTransmissionTime`, strict convexity and coercivity of `totalDelay`, and
   existence and uniqueness of the global minimizer `optCompTime`.
2. **Optimal computation-time bracket (Lemma 2, Eq. (19))**: bounds `τ_low ≤ τ* < T(τ̄)` (hence
   `τ_low ≤ τ* ≤ T(τ̄)`) for every feasible `τ̄`, primary-problem minimizer equivalence, and
   optimal CPU-frequency / transmit-energy recovery.
3. **Literal Algorithm 1 counterexamples and repaired golden-section solver (``)**:
   faithful iteration `literalAlg1Step` / `literalAlg1Iter` of lines 1–13 of Algorithm 1, explicit
   counterexamples (`literalAlg1_misses_minimizer_quad` and `literalAlg1_misses_minimizer_wfl`)
   showing permanent exclusion of `τ*` and midpoints stepping into `{τ | ¬ FeasibleAt net τ}`, and
   a repaired feasibility-guarded solver built on `Optimization.goldenSectionIter` converging in
   `O(N log_2((τ_up - τ_min) / ε))` closed-form branch evaluations.

## Main declarations

* `Papers.arxiv_2104_12005.card_nonempty_mac_subsets`,
  `Papers.arxiv_2104_12005.sortedSuffixFeasible_iff_modelSize_le_div`,
  `Papers.arxiv_2104_12005.exists_active_constraint_at_optTransmissionTime`,
  `Papers.arxiv_2104_12005.optTransmissionTime_lt_of_forall_strict`.
* `Papers.arxiv_2104_12005.feasibleAt_mono`, `Papers.arxiv_2104_12005.convex_feasibleAtSet`,
  `Papers.arxiv_2104_12005.continuousOn_decSort_gainCoeff`,
  `Papers.arxiv_2104_12005.continuousOn_suffixGainSum`,
  `Papers.arxiv_2104_12005.continuousOn_lambertArg`,
  `Papers.arxiv_2104_12005.continuousOn_branchOptTime`,
  `Papers.arxiv_2104_12005.continuousOn_optTransmissionTime`,
  `Papers.arxiv_2104_12005.continuousOn_totalDelay`.
* `Papers.arxiv_2104_12005.strictConvexOn_optTransmissionTime`,
  `Papers.arxiv_2104_12005.strictConvexOn_totalDelay`,
  `Papers.arxiv_2104_12005.tendsto_totalDelay_atTop`,
  `Papers.arxiv_2104_12005.existsUnique_optCompTime`, `Papers.arxiv_2104_12005.optCompTime`.
* `Papers.arxiv_2104_12005.lemma2_optCompTime_bounds`,
  `Papers.arxiv_2104_12005.primaryOptimal_compTime_bounds`.
* `Papers.arxiv_2104_12005.literalAlg1Step`, `Papers.arxiv_2104_12005.literalAlg1Iter`,
  `Papers.arxiv_2104_12005.literalAlg1_misses_minimizer_quad`,
  `Papers.arxiv_2104_12005.literalAlg1_misses_minimizer_wfl`,
  `Papers.arxiv_2104_12005.wflTwoUserAlg1CounterexampleNet`,
  `Papers.arxiv_2104_12005.literalAlg1_misses_minimizer_twoUser`.
* `Papers.arxiv_2104_12005.feasibleLowerBracket`,
  `Papers.arxiv_2104_12005.repairedDelayBracket`,
  `Papers.arxiv_2104_12005.repairedDelayApprox`,
  `Papers.arxiv_2104_12005.isStrictUnimodalMinOn_totalDelay`,
  `Papers.arxiv_2104_12005.abs_repairedDelayApprox_sub_le_of_tol`,
  `Papers.arxiv_2104_12005.goldenSearchSteps`,
  `Papers.arxiv_2104_12005.repairedDelayApprox_converges_in_goldenSearchSteps`,
  `Papers.arxiv_2104_12005.repairedDelaySolver_complexity_bound`.

## Source correspondence

* `FL_NOMA.tex` (`arXiv:2104.12005v1`):
  - Section 3.1, subset-constraint count, ``, & Lemma 1 proof Eq. (18)
    (lines 137, 165, 196–201): `card_nonempty_mac_subsets`,
    `sortedSuffixFeasible_iff_modelSize_le_div`,
    `exists_active_constraint_at_optTransmissionTime`,
    `optTransmissionTime_lt_of_forall_strict`.
  - Section 3.1, Lemma 2 & Eq. (19) (lines 205–214): `lemma2_optCompTime_bounds`,
    `optCompTime_mem_Icc`, `primaryOptimal_compTime_bounds`.
  - Section 3.1, post-optimization recovery & complexity prose (line 216): `optCpuFreq`,
    `optCpuFreq_spec`, `goldenSearchSteps`, `repairedDelayApprox_converges_in_goldenSearchSteps`,
    `repairedDelaySolver_complexity_bound`.
  - Section 3.1, Algorithm 1 `` (lines 220–239): `literalAlg1Init`, `literalAlg1Step`,
    `literalAlg1Iter`, `literalAlg1_misses_minimizer_quad`, `wflAlg1CounterexampleNet`,
    `literalAlg1_misses_minimizer_wfl`, `wflTwoUserAlg1CounterexampleNet`,
    `literalAlg1_misses_minimizer_twoUser`, `feasibleLowerBracket`, `repairedDelayBracket`,
    `repairedDelayApprox`, `isStrictUnimodalMinOn_totalDelay`,
    `abs_repairedDelayApprox_sub_le_of_tol`.

## Formalization Notes

* **Lemma 2 proof remark (line 213)**: `τ ≥ τ_low` is necessary (`tauLow_le_of_primaryFeasible`)
  rather than sufficient for feasibility when `a_1 ≤ a_2`, while `τ_low ≤ τ* < T(τ̄)` holds
  unconditionally for every feasible `τ̄` (`lemma2_optCompTime_bounds`).
* **Algorithm 1 (``, lines 224–238)**: comparing only `T(τ_m)` against `T(τ_up)`
  discards `[τ_m, τ_up]` whenever `τ* ∈ (τ_m, τ_up)` satisfies `T(τ_m) < T(τ_up)` (at step 1 with
  `τ_m = τ̄` and `τ_up = T(τ̄)`, `T(τ̄) = τ_up < T(τ_up)` always holds), and setting
  `τ_low = max{a_1, a_2}` allows `τ_m` to enter `{τ | ¬ FeasibleAt net τ}`
  (`literalAlg1_misses_minimizer_wfl`, `literalAlg1_misses_minimizer_twoUser`). Golden-section
  search on `[τ_min, T(τ̄)]` restores convergence in `O(N log_2((τ_up - τ_min) / ε))` operations.
-/

public section

open Filter Finset PaperLib PaperLib.Optimization Set
open scoped Topology

namespace Papers.arxiv_2104_12005

/-! ### 0. Constraint Cardinality, Divided Suffix Form, and Active-Constraint Optimality -/

/-- The number of nonempty user subsets `S ⊆ Fin N` indexing the `MAC` capacity constraints is
`2 ^ N - 1`. -/
theorem card_nonempty_mac_subsets (N : ℕ) :
    (Finset.univ.filter (fun S : Finset (Fin N) ↦ S.Nonempty)).card = 2 ^ N - 1 := by
  have hpart := Finset.card_filter_add_card_filter_not
    (fun S : Finset (Fin N) ↦ S.Nonempty) (s := Finset.univ)
  have hnot : Finset.univ.filter (fun S : Finset (Fin N) ↦ ¬ S.Nonempty) = {∅} := by
    ext S
    simp [Finset.not_nonempty_iff_eq_empty]
  rw [hnot, Finset.card_singleton, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    at hpart
  omega

/-- Equivalence between `SortedSuffixFeasible` and the per-user divided suffix-capacity bound
`Z ≤ t B log_2(1 + (∑_{i ≥ n} A_i) / (t B N_0)) / (N - n)`. -/
theorem sortedSuffixFeasible_iff_modelSize_le_div {N : ℕ} (net : WflNetwork N) (τ t : ℝ) :
    SortedSuffixFeasible net τ t ↔
      0 < t ∧ ∀ n : Fin N,
        net.modelSize ≤
          net.bandwidth * t *
            Real.logb 2 (1 + suffixGainSum net τ n / (t * net.bandwidth * net.noisePsd)) /
              ((N - n.val : ℕ) : ℝ) := by
  rw [sortedSuffixFeasible_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun n ↦ ?_
  have hn_pos : (0 : ℝ) < ((N - n.val : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt n.isLt)
  rw [← suffixGainSum_def, le_div_iff₀ hn_pos, mul_comm net.modelSize]

/-- At the optimal transmission duration `optTransmissionTime net τ`, at least one suffix rate
constraint holds with equality. -/
theorem exists_active_constraint_at_optTransmissionTime {N : ℕ} {net : WflNetwork N}
    [IsWellPosed net] {τ : ℝ} (hτ : FeasibleAt net τ) :
    ∃ n : Fin N,
      net.bandwidth * optTransmissionTime net τ *
          Real.logb 2
            (1 + suffixGainSum net τ n /
              (optTransmissionTime net τ * net.bandwidth * net.noisePsd)) =
        ((N - n.val : ℕ) : ℝ) * net.modelSize := by
  have hN : 0 < N := IsWellPosed.n_pos (net := net)
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨n, _, hn⟩ := Finset.exists_mem_eq_sup' hne (branchOptTime net τ)
  refine ⟨n, ?_⟩
  rw [optTransmissionTime_def, dite_eq_left hN, hn]
  exact rateOfDuration_eq_at_branchOptTime hτ n

/-- Strict-slackness non-optimality: if `t' > 0` satisfies all `N` suffix rate constraints with
strict inequality, then `optTransmissionTime net τ < t'`. -/
theorem optTransmissionTime_lt_of_forall_strict {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ t' : ℝ} (hτ : FeasibleAt net τ) (ht' : 0 < t')
    (hstrict : ∀ n : Fin N,
      ((N - n.val : ℕ) : ℝ) * net.modelSize <
        net.bandwidth * t' *
          Real.logb 2 (1 + suffixGainSum net τ n / (t' * net.bandwidth * net.noisePsd))) :
    optTransmissionTime net τ < t' := by
  have hN : 0 < N := IsWellPosed.n_pos (net := net)
  rw [optTransmissionTime_def, dite_eq_left hN]
  exact (Finset.sup'_lt_iff _).mpr fun n _ ↦ (branchOptTime_lt_iff hτ n ht').mpr (hstrict n)

/-! ### 1. Monotonicity and Continuity of the Reduced Delay Objective -/

private lemma decSort_add_const {N : ℕ} (x : Fin N → ℝ) (c : ℝ) (i : Fin N) :
    TauCeti.decSort (fun m ↦ x m + c) i = TauCeti.decSort x i + c :=
  congr_fun (TauCeti.decSort_comp_monotone (f := fun t : ℝ ↦ t + c)
    (fun _ _ hab ↦ add_le_add_left hab c) x) i

private lemma abs_decSort_sub_le {N : ℕ} (x y : Fin N → ℝ) {C : ℝ}
    (hC : ∀ m : Fin N, |x m - y m| ≤ C) (i : Fin N) :
    |TauCeti.decSort x i - TauCeti.decSort y i| ≤ C := by
  have hle1 : x ≤ fun m ↦ y m + C := fun m ↦ by linarith [(abs_le.mp (hC m)).2]
  have hle2 : y ≤ fun m ↦ x m + C := fun m ↦ by linarith [(abs_le.mp (hC m)).1]
  have hd1 : TauCeti.decSort x i ≤ TauCeti.decSort y i + C := by
    simpa only [decSort_add_const] using TauCeti.decSort_mono hle1 i
  have hd2 : TauCeti.decSort y i ≤ TauCeti.decSort x i + C := by
    simpa only [decSort_add_const] using TauCeti.decSort_mono hle2 i
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma feasibleAt_pos {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ : ℝ} (hτ : FeasibleAt net τ) : 0 < τ :=
  lt_of_lt_of_le (tauLow_pos net) ((feasibleAt_iff net τ).mp hτ).1

private lemma suffixGainSum_pos {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ : ℝ} (hτ : FeasibleAt net τ) (n : Fin N) : 0 < suffixGainSum net τ n := by
  have hzn : (0 : ℝ) < ((N - n.val : ℕ) : ℝ) * net.modelSize * net.noisePsd * Real.log 2 :=
    mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt n.isLt))
      (IsWellPosed.modelSize_pos (net := net))) (IsWellPosed.noisePsd_pos (net := net)))
      (Real.log_pos one_lt_two)
  rw [suffixGainSum_def]; exact hzn.trans (((feasibleAt_iff net τ).mp hτ).2 n)

/-- Strict monotonicity of `TauCeti.decSort (gainCoeff net τ) i` on `(0, +∞)`. -/
theorem strictMonoOn_decSort_gainCoeff {N : ℕ} (net : WflNetwork N) [IsWellPosed net]
    (i : Fin N) : StrictMonoOn (fun τ ↦ TauCeti.decSort (gainCoeff net τ) i) (Set.Ioi 0) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨i, Finset.mem_univ i⟩
  let δ : ℝ := Finset.univ.inf' hne (fun m ↦ gainCoeff net τ₂ m - gainCoeff net τ₁ m)
  have hδ_pos : 0 < δ :=
    (Finset.lt_inf'_iff hne).mpr fun m _ ↦ sub_pos.mpr (gainCoeff_strictMonoOn net m hτ₁ hτ₂ hlt)
  have hle : (fun m ↦ gainCoeff net τ₁ m + δ) ≤ gainCoeff net τ₂ := fun m ↦ by
    linarith [Finset.inf'_le
      (fun k ↦ gainCoeff net τ₂ k - gainCoeff net τ₁ k) (Finset.mem_univ m)]
  have hdec := TauCeti.decSort_mono hle i
  rw [decSort_add_const] at hdec; linarith

/-- Strict monotonicity of `suffixGainSum net τ n` on `(0, +∞)`. -/
theorem strictMonoOn_suffixGainSum {N : ℕ} (net : WflNetwork N) [IsWellPosed net] (n : Fin N) :
    StrictMonoOn (fun τ ↦ suffixGainSum net τ n) (Set.Ioi 0) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  change suffixGainSum net τ₁ n < suffixGainSum net τ₂ n
  rw [suffixGainSum_def, suffixGainSum_def]
  exact Finset.sum_lt_sum_of_nonempty ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, le_rfl⟩⟩
    fun i _ ↦ strictMonoOn_decSort_gainCoeff net i hτ₁ hτ₂ hlt

/-- Upward-closure of `FeasibleAt net`: increasing computation duration preserves feasibility. -/
theorem feasibleAt_mono {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ₁ τ₂ : ℝ} (h₁ : FeasibleAt net τ₁) (hle : τ₁ ≤ τ₂) : FeasibleAt net τ₂ := by
  have hτ₁_pos : 0 < τ₁ := feasibleAt_pos h₁
  rw [feasibleAt_iff] at h₁ ⊢
  refine ⟨h₁.1.trans hle, fun n ↦ (h₁.2 n).trans_le ?_⟩
  rw [← suffixGainSum_def, ← suffixGainSum_def]
  exact (strictMonoOn_suffixGainSum net n).monotoneOn hτ₁_pos (hτ₁_pos.trans_le hle) hle

/-- Convexity of the feasible computation-time domain `{τ | FeasibleAt net τ}`. -/
theorem convex_feasibleAtSet {N : ℕ} (net : WflNetwork N) [IsWellPosed net] :
    Convex ℝ {τ : ℝ | FeasibleAt net τ} := by
  intro τ₁ h₁ τ₂ h₂ a b ha hb hab
  have hmin_feas : FeasibleAt net (min τ₁ τ₂) := by
    rcases min_cases τ₁ τ₂ with ⟨hEq, _⟩ | ⟨hEq, _⟩ <;> rw [hEq] <;> assumption
  have ha1 := mul_le_mul_of_nonneg_left (min_le_left τ₁ τ₂) ha
  have hb2 := mul_le_mul_of_nonneg_left (min_le_right τ₁ τ₂) hb
  exact feasibleAt_mono hmin_feas (by linear_combination ha1 + hb2 + (min τ₁ τ₂) * hab.symm)

private lemma continuousOn_gainCoeff {N : ℕ} (net : WflNetwork N) (n : Fin N) :
    ContinuousOn (fun τ ↦ gainCoeff net τ n) (Set.Ioi 0) := by
  have hfun : (fun τ ↦ gainCoeff net τ n) = fun τ ↦ (net.maxEnergy n -
      net.switchedCap * (net.cyclesPerSample n ^ 3 * net.dataSamples n ^ 3) / τ ^ 2) *
      net.channelGain n := by
    ext τ; rw [gainCoeff_def, optEnergy_def, localCompEnergyOfTime_def]
  rw [hfun]
  exact (continuousOn_const.sub (continuousOn_const.div (continuousOn_id.pow 2)
    fun _ hτ ↦ pow_ne_zero 2 (Set.mem_Ioi.mp hτ).ne')).mul continuousOn_const

/-- Continuity of `τ ↦ TauCeti.decSort (gainCoeff net τ) i` on `(0, +∞)`. -/
theorem continuousOn_decSort_gainCoeff {N : ℕ} (net : WflNetwork N) (i : Fin N) :
    ContinuousOn (fun τ ↦ TauCeti.decSort (gainCoeff net τ) i) (Set.Ioi 0) := by
  rw [Metric.continuousOn_iff]
  intro τ₀ hτ₀ ε hε
  have hcont : ∀ m : Fin N, ∃ δ > 0, ∀ τ ∈ Set.Ioi (0 : ℝ),
      dist τ τ₀ < δ → dist (gainCoeff net τ m) (gainCoeff net τ₀ m) < ε / 2 :=
    fun m ↦ Metric.continuousOn_iff.mp (continuousOn_gainCoeff net m) τ₀ hτ₀ (ε / 2) (half_pos hε)
  choose δf hδ_pos hδ_spec using hcont
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨i, Finset.mem_univ i⟩
  refine ⟨Finset.univ.inf' hne δf, (Finset.lt_inf'_iff hne).mpr fun m _ ↦ hδ_pos m,
    fun τ hτ hdist ↦ ?_⟩
  rw [Real.dist_eq]
  have hbound : ∀ m : Fin N, |gainCoeff net τ m - gainCoeff net τ₀ m| ≤ ε / 2 := fun m ↦
    (Real.dist_eq _ _ ▸
      hδ_spec m τ hτ (hdist.trans_le (Finset.inf'_le δf (Finset.mem_univ m)))).le
  exact (abs_decSort_sub_le _ _ hbound i).trans_lt (half_lt_self hε)

private lemma continuousOn_finset_sum' {ι : Type*} (s : Finset ι) {t : Set ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuousOn_const
  | insert a s has ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert has
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `τ ↦ suffixGainSum net τ n` on `(0, +∞)`. -/
theorem continuousOn_suffixGainSum {N : ℕ} (net : WflNetwork N) (n : Fin N) :
    ContinuousOn (fun τ ↦ suffixGainSum net τ n) (Set.Ioi 0) := by
  have hfun : (fun τ ↦ suffixGainSum net τ n) = fun τ ↦
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ n ≤ i), TauCeti.decSort (gainCoeff net τ) i := by
    ext τ; exact suffixGainSum_def net τ n
  rw [hfun]; exact continuousOn_finset_sum' _ fun i _ ↦ continuousOn_decSort_gainCoeff net i

/-- Continuity of `τ ↦ lambertArg net τ n` on `{τ | FeasibleAt net τ}`. -/
theorem continuousOn_lambertArg {N : ℕ} (net : WflNetwork N) [IsWellPosed net] (n : Fin N) :
    ContinuousOn (fun τ ↦ lambertArg net τ n) {τ : ℝ | FeasibleAt net τ} := by
  have hs_cont : ContinuousOn (fun τ ↦ suffixGainSum net τ n) {τ : ℝ | FeasibleAt net τ} :=
    (continuousOn_suffixGainSum net n).mono fun _ hτ ↦ feasibleAt_pos hτ
  have hs_ne : ∀ τ ∈ {τ : ℝ | FeasibleAt net τ}, suffixGainSum net τ n ≠ 0 :=
    fun _ hτ ↦ (suffixGainSum_pos hτ n).ne'
  have hfun : (fun τ ↦ lambertArg net τ n) = fun τ ↦
      -((2 : ℝ) ^ (-((((N - n.val : ℕ) : ℝ) * net.modelSize * net.noisePsd) /
          suffixGainSum net τ n))) *
        ((((N - n.val : ℕ) : ℝ) * net.modelSize) * net.noisePsd * Real.log 2) /
        suffixGainSum net τ n := by ext τ; exact lambertArg_def net τ n
  rw [hfun]
  exact ((ContinuousOn.rpow continuousOn_const (continuousOn_const.div hs_cont hs_ne).neg
    fun _ _ ↦ Or.inl two_ne_zero).neg.mul continuousOn_const).div hs_cont hs_ne

/-- Continuity of `τ ↦ branchOptTime net τ n` on `{τ | FeasibleAt net τ}`. -/
theorem continuousOn_branchOptTime {N : ℕ} (net : WflNetwork N) [IsWellPosed net] (n : Fin N) :
    ContinuousOn (fun τ ↦ branchOptTime net τ n) {τ : ℝ | FeasibleAt net τ} := by
  have hs_cont : ContinuousOn (fun τ ↦ suffixGainSum net τ n) {τ : ℝ | FeasibleAt net τ} :=
    (continuousOn_suffixGainSum net n).mono fun _ hτ ↦ feasibleAt_pos hτ
  have hw_cont : ContinuousOn (fun τ ↦ Real.lambertWNeg (lambertArg net τ n))
      {τ : ℝ | FeasibleAt net τ} :=
    Real.continuousOn_lambertWNeg.comp (continuousOn_lambertArg net n) fun _ hτ ↦
      ⟨(lambertArg_mem_Ioo hτ n).1.le, (lambertArg_mem_Ioo hτ n).2⟩
  have hfun : (fun τ ↦ branchOptTime net τ n) = fun τ ↦
      -((((N - n.val : ℕ) : ℝ) * net.modelSize) * Real.log 2 * suffixGainSum net τ n) /
        (net.bandwidth * ((((N - n.val : ℕ) : ℝ) * net.modelSize) * net.noisePsd * Real.log 2 +
          Real.lambertWNeg (lambertArg net τ n) * suffixGainSum net τ n)) := by
    ext τ; exact branchOptTime_def net τ n
  rw [hfun]
  refine (continuousOn_const.mul hs_cont).neg.div
    (continuousOn_const.mul (continuousOn_const.add (hw_cont.mul hs_cont))) fun τ hτ hden ↦ ?_
  have hpos := branchOptTime_pos hτ n
  rw [branchOptTime_def, hden, div_zero] at hpos; exact lt_irrefl 0 hpos

private lemma continuousOn_finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {t : Set ℝ} {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ s.sup' hs (fun i ↦ f i x)) t := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa only [Finset.sup'_singleton] using hf i (Finset.mem_singleton_self i)
  | cons i s his hs ih =>
    have hfun : (fun x ↦ (Finset.cons i s his).sup' ⟨i, Finset.mem_cons_self i s⟩
        (fun j ↦ f j x)) = fun x ↦ max (f i x) (s.sup' hs (fun j ↦ f j x)) := by
      ext x; exact Finset.sup'_cons hs (fun j ↦ f j x)
    rw [hfun]
    exact (hf i (Finset.mem_cons_self i s)).sup
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

/-- Continuity of `optTransmissionTime net` on `{τ | FeasibleAt net τ}`. -/
theorem continuousOn_optTransmissionTime {N : ℕ} (net : WflNetwork N) [IsWellPosed net] :
    ContinuousOn (optTransmissionTime net) {τ : ℝ | FeasibleAt net τ} := by
  have hN : 0 < N := IsWellPosed.n_pos (net := net)
  have hfun : optTransmissionTime net = fun τ ↦
      Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun n ↦ branchOptTime net τ n) := by
    ext τ; rw [optTransmissionTime_def, dite_eq_left hN]
  rw [hfun]; exact continuousOn_finset_sup' _ fun n _ ↦ continuousOn_branchOptTime net n

/-- Continuity of `totalDelay net` on `{τ | FeasibleAt net τ}`. -/
theorem continuousOn_totalDelay {N : ℕ} (net : WflNetwork N) [IsWellPosed net] :
    ContinuousOn (totalDelay net) {τ : ℝ | FeasibleAt net τ} := by
  have hfun : totalDelay net = fun τ ↦ τ + optTransmissionTime net τ := by
    ext τ; exact totalDelay_def net τ
  rw [hfun]; exact continuousOn_id.add (continuousOn_optTransmissionTime net)

/-- Strict decreasing monotonicity of `optTransmissionTime net` on `{τ | FeasibleAt net τ}`. -/
theorem strictAntiOn_optTransmissionTime {N : ℕ} (net : WflNetwork N) [IsWellPosed net] :
    StrictAntiOn (optTransmissionTime net) {τ : ℝ | FeasibleAt net τ} := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  have hN : 0 < N := IsWellPosed.n_pos (net := net)
  have hB : 0 < net.bandwidth := IsWellPosed.bandwidth_pos (net := net)
  have hN₀ : 0 < net.noisePsd := IsWellPosed.noisePsd_pos (net := net)
  rw [optTransmissionTime_def net τ₂, dite_eq_left hN]
  refine (Finset.sup'_lt_iff _).mpr fun n _ ↦ ?_
  have ht₁_le : branchOptTime net τ₁ n ≤ optTransmissionTime net τ₁ := by
    rw [optTransmissionTime_def, dite_eq_left hN]
    exact Finset.le_sup' (branchOptTime net τ₁) (Finset.mem_univ n)
  have hopt₁_pos : 0 < optTransmissionTime net τ₁ := (branchOptTime_pos hτ₁ n).trans_le ht₁_le
  rw [branchOptTime_lt_iff hτ₂ n hopt₁_pos]
  have hs_lt := strictMonoOn_suffixGainSum net n (feasibleAt_pos hτ₁) (feasibleAt_pos hτ₂) hlt
  have hs₁_pos : 0 < suffixGainSum net τ₁ n := suffixGainSum_pos hτ₁ n
  have hden : 0 < optTransmissionTime net τ₁ * net.bandwidth * net.noisePsd :=
    mul_pos (mul_pos hopt₁_pos hB) hN₀
  have harg1 : 0 < 1 + suffixGainSum net τ₁ n /
      (optTransmissionTime net τ₁ * net.bandwidth * net.noisePsd) := by positivity
  have harg_lt : 1 + suffixGainSum net τ₁ n /
      (optTransmissionTime net τ₁ * net.bandwidth * net.noisePsd) <
      1 + suffixGainSum net τ₂ n /
        (optTransmissionTime net τ₁ * net.bandwidth * net.noisePsd) := by gcongr
  exact ((branchOptTime_le_iff hτ₁ n hopt₁_pos).mp ht₁_le).trans_lt
    (mul_lt_mul_of_pos_left (Real.logb_lt_logb one_lt_two harg1 harg_lt) (mul_pos hB hopt₁_pos))

/-! ### 2. Strict Convexity, Coercivity, and Global Minimizer Existence & Uniqueness -/

/-- Every `τ` satisfying `FeasibleAt net τ` yields a primary feasible tuple
`(τ, optTransmissionTime net τ, optEnergy net τ)`. -/
theorem primaryFeasible_at_feasibleAt {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ : ℝ} (hτ : FeasibleAt net τ) :
    PrimaryFeasible net τ (optTransmissionTime net τ) (optEnergy net τ) := by
  have hlow : tauLow net ≤ τ := ((feasibleAt_iff net τ).mp hτ).1
  exact (reducedTSFeasible_iff_primaryFeasible_optEnergy hlow).mp
    ((sortedSuffixFeasible_iff_reducedTSFeasible hlow).mp
      (sortedSuffixFeasible_optTransmissionTime hτ))

private lemma optEnergy_strict_concave_comb {N : ℕ} (net : WflNetwork N) [IsWellPosed net]
    {τ₁ τ₂ a b : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hne : τ₁ ≠ τ₂)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (n : Fin N) :
    a * optEnergy net τ₁ n + b * optEnergy net τ₂ n < optEnergy net (a * τ₁ + b * τ₂) n := by
  have hsc := (strictConvexOn_localCompEnergyOfTime (IsWellPosed.switchedCap_pos (net := net))
    (IsWellPosed.cyclesPerSample_pos (net := net) n)
    (IsWellPosed.dataSamples_pos (net := net) n)).2 hτ₁ hτ₂ hne ha hb hab
  simp only [smul_eq_mul] at hsc
  rw [optEnergy_def, optEnergy_def, optEnergy_def]
  linarith [show a * net.maxEnergy n + b * net.maxEnergy n = net.maxEnergy n by
    linear_combination net.maxEnergy n * hab]

/-- Strict convexity of `optTransmissionTime net` on `{τ | FeasibleAt net τ}`. -/
theorem strictConvexOn_optTransmissionTime {N : ℕ} (net : WflNetwork N) [IsWellPosed net] :
    StrictConvexOn ℝ {τ : ℝ | FeasibleAt net τ} (optTransmissionTime net) := by
  refine ⟨convex_feasibleAtSet net, fun τ₁ hτ₁ τ₂ hτ₂ hne a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set τm : ℝ := a * τ₁ + b * τ₂
  set tm : ℝ := a * optTransmissionTime net τ₁ + b * optTransmissionTime net τ₂
  have hτm : FeasibleAt net τm := convex_feasibleAtSet net hτ₁ hτ₂ ha.le hb.le hab
  have htm_pos : 0 < tm :=
    add_pos (mul_pos ha (optTransmissionTime_pos hτ₁)) (mul_pos hb (optTransmissionTime_pos hτ₂))
  have hp_comb : PrimaryFeasible net τm tm
      (fun i ↦ a * optEnergy net τ₁ i + b * optEnergy net τ₂ i) := by
    have hmem := convex_primaryFeasibleSet net
      (show (τ₁, optTransmissionTime net τ₁, optEnergy net τ₁) ∈
        {p | PrimaryFeasible net p.1 p.2.1 p.2.2} from primaryFeasible_at_feasibleAt hτ₁)
      (show (τ₂, optTransmissionTime net τ₂, optEnergy net τ₂) ∈
        {p | PrimaryFeasible net p.1 p.2.1 p.2.2} from primaryFeasible_at_feasibleAt hτ₂)
      ha.le hb.le hab
    change PrimaryFeasible net τm tm (a • optEnergy net τ₁ + b • optEnergy net τ₂) at hmem
    have hpi : a • optEnergy net τ₁ + b • optEnergy net τ₂ =
        fun i ↦ a * optEnergy net τ₁ i + b * optEnergy net τ₂ i := by ext i; simp [smul_eq_mul]
    rwa [hpi] at hmem
  have hmac_comb := (inMacCapacityRegion_iff _ _ _ _ _ _).mp
    ((primaryFeasible_iff _ _ _ _).mp hp_comb).2.1
  have hEnn₁ := ((optEnergy_nonneg_iff net τ₁).mp ((feasibleAt_iff net τ₁).mp hτ₁).1).2
  have hEnn₂ := ((optEnergy_nonneg_iff net τ₂).mp ((feasibleAt_iff net τ₂).mp hτ₂).1).2
  have hN : 0 < N := IsWellPosed.n_pos (net := net)
  have hB : 0 < net.bandwidth := IsWellPosed.bandwidth_pos (net := net)
  have hN₀ : 0 < net.noisePsd := IsWellPosed.noisePsd_pos (net := net)
  rw [optTransmissionTime_def net τm, dite_eq_left hN]
  refine (Finset.sup'_lt_iff _).mpr fun n _ ↦ ?_
  rw [branchOptTime_lt_iff hτm n htm_pos]
  let σ := Tuple.sortDesc (gainCoeff net τm)
  let F := Finset.univ.filter (fun i : Fin N ↦ n ≤ i)
  let S : Finset (Fin N) := F.map σ.toEmbedding
  have hSne : S.Nonempty :=
    ⟨σ n, Finset.mem_map.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, le_rfl⟩, rfl⟩⟩
  have hF_card : F.card = N - n.val := by
    have hmap : F.map ⟨Fin.val, Fin.val_injective⟩ = Finset.Ico n.val N := by
      ext k; simp only [F, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_Ico]
      exact ⟨fun ⟨i, hi, hEq⟩ ↦ hEq ▸ ⟨Fin.le_def.mp hi, i.isLt⟩,
        fun ⟨hk1, hk2⟩ ↦ ⟨⟨k, hk2⟩, Fin.le_def.mpr hk1, rfl⟩⟩
    rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap, Nat.card_Ico]
  have hS_sumZ : ∑ _i ∈ S, net.modelSize = ((N - n.val : ℕ) : ℝ) * net.modelSize := by
    simp [S, hF_card, Finset.sum_const, nsmul_eq_mul]
  have hS_sumA : ∑ i ∈ S, optEnergy net τm i * net.channelGain i = suffixGainSum net τm n := by
    rw [suffixGainSum_def, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change optEnergy net τm (σ i) * net.channelGain (σ i) = TauCeti.decSort (gainCoeff net τm) i
    rw [← gainCoeff_def, TauCeti.decSort_eq_comp_sortDesc]; rfl
  have hsum_strict : ∑ i ∈ S, (a * optEnergy net τ₁ i + b * optEnergy net τ₂ i) *
      net.channelGain i < suffixGainSum net τm n := by
    rw [← hS_sumA]
    refine Finset.sum_lt_sum_of_nonempty hSne fun i _ ↦ mul_lt_mul_of_pos_right ?_
      (IsWellPosed.channelGain_pos (net := net) i)
    exact optEnergy_strict_concave_comb net
      (feasibleAt_pos hτ₁) (feasibleAt_pos hτ₂) hne ha hb hab i
  have hsum_nn : 0 ≤ ∑ i ∈ S, (a * optEnergy net τ₁ i + b * optEnergy net τ₂ i) *
      net.channelGain i := Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (add_nonneg (mul_nonneg ha.le (hEnn₁ i)) (mul_nonneg hb.le (hEnn₂ i)))
    (IsWellPosed.channelGain_pos (net := net) i).le
  have hle_comb := hmac_comb S hSne
  rw [hS_sumZ, macCapacityBound_def, mul_comm tm net.bandwidth,
    show net.bandwidth * tm * net.noisePsd = tm * net.bandwidth * net.noisePsd by ring] at hle_comb
  have hden : 0 < tm * net.bandwidth * net.noisePsd := mul_pos (mul_pos htm_pos hB) hN₀
  have harg1 : 0 < 1 + (∑ i ∈ S, (a * optEnergy net τ₁ i + b * optEnergy net τ₂ i) *
      net.channelGain i) / (tm * net.bandwidth * net.noisePsd) := by positivity
  have harg_lt : 1 + (∑ i ∈ S, (a * optEnergy net τ₁ i + b * optEnergy net τ₂ i) *
      net.channelGain i) / (tm * net.bandwidth * net.noisePsd) <
      1 + suffixGainSum net τm n / (tm * net.bandwidth * net.noisePsd) := by gcongr
  exact hle_comb.trans_lt (mul_lt_mul_of_pos_left
    (Real.logb_lt_logb one_lt_two harg1 harg_lt) (mul_pos hB htm_pos))

/-- Strict convexity of `totalDelay net` on `{τ | FeasibleAt net τ}`. -/
theorem strictConvexOn_totalDelay {N : ℕ} (net : WflNetwork N) [IsWellPosed net] :
    StrictConvexOn ℝ {τ : ℝ | FeasibleAt net τ} (totalDelay net) := by
  refine ⟨convex_feasibleAtSet net, fun τ₁ hτ₁ τ₂ hτ₂ hne a b ha hb hab ↦ ?_⟩
  have hopt := (strictConvexOn_optTransmissionTime net).2 hτ₁ hτ₂ hne ha hb hab
  simp only [smul_eq_mul] at hopt ⊢; rw [totalDelay_def, totalDelay_def, totalDelay_def]; linarith

/-- Coercivity of `totalDelay net`: whenever `{τ | FeasibleAt net τ}` is nonempty,
`totalDelay net τ → +∞` as `τ → +∞`. -/
theorem tendsto_totalDelay_atTop {N : ℕ} (net : WflNetwork N) [IsWellPosed net]
    (hFeas : ∃ τBar : ℝ, FeasibleAt net τBar) : Tendsto (totalDelay net) atTop atTop := by
  obtain ⟨τBar, hBar⟩ := hFeas
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop τBar] with τ hτ
  exact (totalDelay_gt (feasibleAt_mono hBar hτ)).le

private def sublevelBracketSet {N : ℕ} (net : WflNetwork N) (M : ℝ) : Set ℝ :=
  {τ : ℝ | τ ∈ Set.Icc (tauLow net) M ∧ SortedSuffixFeasible net τ M}

private lemma isCompact_sublevelBracketSet {N : ℕ} (net : WflNetwork N) [IsWellPosed net]
    {M : ℝ} (hM : 0 < M) : IsCompact (sublevelBracketSet net M) := by
  have hden : 0 < M * net.bandwidth * net.noisePsd :=
    mul_pos (mul_pos hM (IsWellPosed.bandwidth_pos (net := net)))
      (IsWellPosed.noisePsd_pos (net := net))
  let rateFn : Fin N → ℝ → ℝ := fun n τ ↦ net.bandwidth * M *
    Real.logb 2 (1 + suffixGainSum net τ n / (M * net.bandwidth * net.noisePsd))
  have hrate_cont : ∀ n : Fin N, ContinuousOn (rateFn n) (Set.Icc (tauLow net) M) := fun n ↦ by
    have hs_cont : ContinuousOn (fun τ ↦ suffixGainSum net τ n) (Set.Icc (tauLow net) M) :=
      (continuousOn_suffixGainSum net n).mono fun _ hτ ↦ lt_of_lt_of_le (tauLow_pos net) hτ.1
    have hinner : ContinuousOn
        (fun τ ↦ 1 + suffixGainSum net τ n / (M * net.bandwidth * net.noisePsd))
        (Set.Icc (tauLow net) M) :=
      continuousOn_const.add (hs_cont.div_const (M * net.bandwidth * net.noisePsd))
    have hpos : ∀ τ ∈ Set.Icc (tauLow net) M,
        1 + suffixGainSum net τ n / (M * net.bandwidth * net.noisePsd) ≠ 0 := fun τ hτ ↦ by
      have hs_nn : 0 ≤ suffixGainSum net τ n := by
        rw [suffixGainSum_def]; refine Finset.sum_nonneg fun i _ ↦ ?_
        rw [TauCeti.decSort_eq_comp_sortDesc]; exact gainCoeff_nonneg_of_tauLow_le hτ.1 _
      exact (by positivity :
        0 < 1 + suffixGainSum net τ n / (M * net.bandwidth * net.noisePsd)).ne'
    have hfun : rateFn n = fun τ ↦ (net.bandwidth * M / Real.log 2) *
        Real.log (1 + suffixGainSum net τ n / (M * net.bandwidth * net.noisePsd)) := by
      ext τ; dsimp only [rateFn]; rw [Real.logb]; ring
    rw [hfun]; exact continuousOn_const.mul (hinner.log hpos)
  have hEq : sublevelBracketSet net M = Set.Icc (tauLow net) M ∩
      ⋂ n : Fin N, Set.Icc (tauLow net) M ∩
        (rateFn n) ⁻¹' Set.Ici (((N - n.val : ℕ) : ℝ) * net.modelSize) := by
    ext τ; simp only [sublevelBracketSet, Set.mem_ofPred_eq, sortedSuffixFeasible_iff,
      ← suffixGainSum_def, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Ici,
      rateFn]
    exact ⟨fun ⟨hIcc, _, hall⟩ ↦ ⟨hIcc, fun n ↦ ⟨hIcc, hall n⟩⟩,
      fun ⟨hIcc, hall⟩ ↦ ⟨hIcc, hM, fun n ↦ (hall n).2⟩⟩
  refine isCompact_Icc.of_isClosed_subset ?_ fun _ h ↦ h.1
  rw [hEq]
  exact isClosed_Icc.inter (isClosed_iInter fun n ↦
    (hrate_cont n).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)

private lemma mem_sublevelBracketSet_self {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τBar : ℝ} (hBar : FeasibleAt net τBar) :
    τBar ∈ sublevelBracketSet net (totalDelay net τBar) := by
  refine ⟨⟨((feasibleAt_iff net τBar).mp hBar).1, (totalDelay_gt hBar).le⟩, ?_⟩
  rw [sortedSuffixFeasible_iff_optTransmissionTime_le hBar, totalDelay_def]
  linarith [feasibleAt_pos hBar]

/-- Existence and uniqueness of the global minimizer of `totalDelay net` over
`{τ | FeasibleAt net τ}` whenever `{τ | FeasibleAt net τ}` is nonempty. -/
theorem existsUnique_optCompTime {N : ℕ} (net : WflNetwork N) [IsWellPosed net]
    (hFeas : ∃ τBar : ℝ, FeasibleAt net τBar) :
    ∃! τStar : ℝ, FeasibleAt net τStar ∧
      ∀ τ : ℝ, FeasibleAt net τ → totalDelay net τStar ≤ totalDelay net τ := by
  obtain ⟨τBar, hBar⟩ := hFeas
  set M : ℝ := totalDelay net τBar
  have hComp : IsCompact (sublevelBracketSet net M) :=
    isCompact_sublevelBracketSet net ((feasibleAt_pos hBar).trans (totalDelay_gt hBar))
  have hBar_mem : τBar ∈ sublevelBracketSet net M := mem_sublevelBracketSet_self hBar
  obtain ⟨τStar, hStar_mem, hStar_min⟩ := hComp.exists_isMinOn ⟨τBar, hBar_mem⟩
    ((continuousOn_totalDelay net).mono fun _ h ↦ feasibleAt_of_sortedSuffixFeasible h.1.1 h.2)
  have hStar_feas : FeasibleAt net τStar :=
    feasibleAt_of_sortedSuffixFeasible hStar_mem.1.1 hStar_mem.2
  have hStar_le_M : totalDelay net τStar ≤ M := hStar_min hBar_mem
  have hStar_global : ∀ τ : ℝ, FeasibleAt net τ → totalDelay net τStar ≤ totalDelay net τ := by
    intro τ hτ
    by_cases hle : τ ≤ M
    · by_cases hsuf : SortedSuffixFeasible net τ M
      · exact hStar_min ⟨⟨((feasibleAt_iff net τ).mp hτ).1, hle⟩, hsuf⟩
      · have hgt : M < optTransmissionTime net τ := not_le.mp fun hopt ↦
          hsuf ((sortedSuffixFeasible_iff_optTransmissionTime_le hτ M).mpr hopt)
        rw [totalDelay_def net τ]; linarith [feasibleAt_pos hτ]
    · push Not at hle; exact hStar_le_M.trans (hle.trans (totalDelay_gt hτ)).le
  refine ⟨τStar, ⟨hStar_feas, hStar_global⟩, fun τ' ⟨hτ'_feas, hτ'_min⟩ ↦ ?_⟩
  by_contra hne
  have h12_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have h12_sum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hmid := (strictConvexOn_totalDelay net).2 hτ'_feas hStar_feas hne h12_pos h12_pos h12_sum
  simp only [smul_eq_mul] at hmid
  have hmid_feas : FeasibleAt net (1 / 2 * τ' + 1 / 2 * τStar) :=
    convex_feasibleAtSet net hτ'_feas hStar_feas h12_pos.le h12_pos.le h12_sum
  linarith [hStar_global _ hmid_feas, hτ'_min _ hmid_feas]

/-- Unique optimal local computation duration `τ*` minimizing `totalDelay net` over
`{τ | FeasibleAt net τ}`. -/
noncomputable def optCompTime {N : ℕ} (net : WflNetwork N) : ℝ :=
  sInf {τStar : ℝ | FeasibleAt net τStar ∧
    ∀ τ : ℝ, FeasibleAt net τ → totalDelay net τStar ≤ totalDelay net τ}

/-- Definitional characterization of `optCompTime`. -/
theorem optCompTime_def {N : ℕ} (net : WflNetwork N) :
    optCompTime net = sInf {τStar : ℝ | FeasibleAt net τStar ∧
      ∀ τ : ℝ, FeasibleAt net τ → totalDelay net τStar ≤ totalDelay net τ} := by rfl

private lemma optCompTime_eq_unique {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    (hFeas : ∃ τBar : ℝ, FeasibleAt net τBar) :
    FeasibleAt net (optCompTime net) ∧
      ∀ τ : ℝ, FeasibleAt net τ → totalDelay net (optCompTime net) ≤ totalDelay net τ := by
  obtain ⟨τ₀, hτ₀, huniq⟩ := existsUnique_optCompTime net hFeas
  have hset : {τStar : ℝ | FeasibleAt net τStar ∧
      ∀ τ : ℝ, FeasibleAt net τ → totalDelay net τStar ≤ totalDelay net τ} = {τ₀} := by
    ext x; exact ⟨fun hx ↦ huniq x hx, fun hx ↦ hx.symm ▸ hτ₀⟩
  rw [optCompTime_def, hset, csInf_singleton]; exact hτ₀

/-- Feasibility of `optCompTime net` whenever `{τ | FeasibleAt net τ}` is nonempty. -/
theorem feasibleAt_optCompTime {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    (hFeas : ∃ τBar : ℝ, FeasibleAt net τBar) : FeasibleAt net (optCompTime net) :=
  (optCompTime_eq_unique hFeas).1

/-- Global optimality of `optCompTime net` over `{τ | FeasibleAt net τ}`. -/
theorem totalDelay_optCompTime_le {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ : ℝ} (hτ : FeasibleAt net τ) : totalDelay net (optCompTime net) ≤ totalDelay net τ :=
  (optCompTime_eq_unique ⟨τ, hτ⟩).2 τ hτ

/-- Any feasible global minimizer of `totalDelay net` equals `optCompTime net`. -/
theorem eq_optCompTime_of_isMin {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τStar : ℝ} (hStar : FeasibleAt net τStar)
    (hMin : ∀ τ : ℝ, FeasibleAt net τ → totalDelay net τStar ≤ totalDelay net τ) :
    τStar = optCompTime net :=
  (existsUnique_optCompTime net ⟨τStar, hStar⟩).unique ⟨hStar, hMin⟩
    ⟨feasibleAt_optCompTime ⟨τStar, hStar⟩, fun _ hτ ↦ totalDelay_optCompTime_le hτ⟩

/-- Strict global optimality of `optCompTime net` against any distinct feasible `τ`. -/
theorem totalDelay_optCompTime_lt_of_ne {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ : ℝ} (hτ : FeasibleAt net τ) (hne : τ ≠ optCompTime net) :
    totalDelay net (optCompTime net) < totalDelay net τ :=
  lt_of_le_of_ne (totalDelay_optCompTime_le hτ) fun hEq ↦ hne
    (eq_optCompTime_of_isMin hτ fun _ hτ' ↦ hEq.symm.trans_le (totalDelay_optCompTime_le hτ'))

/-- Optimal CPU clock frequency `f_n*(τ) = c_n D_n / τ` assigned to user `n`. -/
noncomputable def optCpuFreq {N : ℕ} (net : WflNetwork N) (τ : ℝ) (n : Fin N) : ℝ :=
  net.cyclesPerSample n * net.dataSamples n / τ

/-- Definitional unfolding of `optCpuFreq`. -/
theorem optCpuFreq_def {N : ℕ} (net : WflNetwork N) (τ : ℝ) (n : Fin N) :
    optCpuFreq net τ n = net.cyclesPerSample n * net.dataSamples n / τ := by rfl

/-- Post-optimization recovery of optimal transmit energies `optEnergy net τ*` and CPU frequencies
`optCpuFreq net τ*` at `τ* = optCompTime net`. -/
theorem optCpuFreq_spec {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    (hFeas : ∃ τBar : ℝ, FeasibleAt net τBar) :
    let τStar := optCompTime net
    PrimaryFeasible net τStar (optTransmissionTime net τStar) (optEnergy net τStar) ∧
      (∀ τ t : ℝ, ∀ E : Fin N → ℝ, PrimaryFeasible net τ t E → totalDelay net τStar ≤ τ + t) ∧
      (∀ n : Fin N, 0 < optCpuFreq net τStar n ∧ optCpuFreq net τStar n ≤ net.maxCpuFreq n ∧
        localCompTime (net.cyclesPerSample n) (net.dataSamples n) (optCpuFreq net τStar n) =
          τStar ∧
        localCompEnergy net.switchedCap (net.cyclesPerSample n) (net.dataSamples n)
          (optCpuFreq net τStar n) + optEnergy net τStar n = net.maxEnergy n) := by
  intro τStar
  have hStar : FeasibleAt net τStar := feasibleAt_optCompTime hFeas
  have hpStar := primaryFeasible_at_feasibleAt hStar
  have hτ_pos : 0 < τStar := feasibleAt_pos hStar
  refine ⟨hpStar, fun τ t E hp ↦ ?_, fun n ↦ ?_⟩
  · have hτ : FeasibleAt net τ := feasibleAt_of_primaryFeasible hp
    have ht_le := optTransmissionTime_le_of_primaryFeasible hτ hp
    have hmin := totalDelay_optCompTime_le hτ
    rw [totalDelay_def net τ] at hmin; exact hmin.trans (by linarith)
  · have hfreq_le : minCompTimeFreq net ≤ τStar := ((primaryFeasible_iff _ _ _ _).mp hpStar).2.2.1
    have hid := localCompTime_of_energy net.switchedCap
      (IsWellPosed.cyclesPerSample_pos (net := net) n).ne'
      (IsWellPosed.dataSamples_pos (net := net) n).ne' hτ_pos.ne'
    refine ⟨?_, ?_, by rw [optCpuFreq_def]; exact hid.1,
      by rw [optCpuFreq_def, hid.2, optEnergy_def]; ring⟩
    · rw [optCpuFreq_def]
      exact div_pos (mul_pos (IsWellPosed.cyclesPerSample_pos (net := net) n)
        (IsWellPosed.dataSamples_pos (net := net) n)) hτ_pos
    · rw [optCpuFreq_def]; exact (minCompTimeFreq_le_iff net hτ_pos).mpr hfreq_le n

/-! ### 3. Optimal Computation Time Interval Bounds (Lemma 2, Eq. (19)) -/

/-- Bounds `τ_low ≤ τ* < T(τ̄)` on any global minimizer `τ*` of `totalDelay net` over
`{τ | FeasibleAt net τ}`, given any feasible computation time `τ̄`. -/
theorem lemma2_optCompTime_bounds {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τBar τStar : ℝ} (hBar : FeasibleAt net τBar) (hStar : FeasibleAt net τStar)
    (hMin : ∀ τ : ℝ, FeasibleAt net τ → totalDelay net τStar ≤ totalDelay net τ) :
    tauLow net ≤ τStar ∧ τStar < totalDelay net τBar :=
  ⟨((feasibleAt_iff net τStar).mp hStar).1, (totalDelay_gt hStar).trans_le (hMin τBar hBar)⟩

/-- For every feasible `τ̄`, `optCompTime net ∈ [tauLow net, totalDelay net τ̄]` with strict upper
bound `optCompTime net < totalDelay net τ̄`. -/
theorem optCompTime_mem_Icc {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τBar : ℝ} (hBar : FeasibleAt net τBar) :
    optCompTime net ∈ Set.Icc (tauLow net) (totalDelay net τBar) ∧
      optCompTime net < totalDelay net τBar := by
  have hb := lemma2_optCompTime_bounds hBar (feasibleAt_optCompTime ⟨τBar, hBar⟩)
    fun _ hτ ↦ totalDelay_optCompTime_le hτ
  exact ⟨⟨hb.1, hb.2.le⟩, hb.2⟩

/-- Primary-problem optimal computation-time bounds: if `(τ*, t*, E*)` globally minimizes `τ + t`
over `PrimaryFeasible net` and `FeasibleAt net τ̄`, then `τ* = optCompTime net`,
`t* = optTransmissionTime net τ*`, and `tauLow net ≤ τ* ∧ τ* ≤ totalDelay net τ̄` (with strict
upper bound `τ* < totalDelay net τ̄`). -/
theorem primaryOptimal_compTime_bounds {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τBar τStar tStar : ℝ} {EStar : Fin N → ℝ}
    (hBar : FeasibleAt net τBar) (hStar : PrimaryFeasible net τStar tStar EStar)
    (hMin : ∀ τ t : ℝ, ∀ E : Fin N → ℝ, PrimaryFeasible net τ t E → τStar + tStar ≤ τ + t) :
    tauLow net ≤ τStar ∧ τStar < totalDelay net τBar ∧
      tauLow net ≤ τStar ∧ τStar ≤ totalDelay net τBar ∧
      τStar = optCompTime net ∧ tStar = optTransmissionTime net τStar := by
  have hStar_feas : FeasibleAt net τStar := feasibleAt_of_primaryFeasible hStar
  have ht_le := optTransmissionTime_le_of_primaryFeasible hStar_feas hStar
  have hT_min : ∀ τ : ℝ, FeasibleAt net τ → totalDelay net τStar ≤ totalDelay net τ :=
    fun τ hτ ↦ by
      have hp := hMin τ (optTransmissionTime net τ) (optEnergy net τ)
        (primaryFeasible_at_feasibleAt hτ)
      rw [totalDelay_def, totalDelay_def]; linarith
  have hbounds := lemma2_optCompTime_bounds hBar hStar_feas hT_min
  have hle_self := hMin τStar (optTransmissionTime net τStar) (optEnergy net τStar)
    (primaryFeasible_at_feasibleAt hStar_feas)
  exact ⟨hbounds.1, hbounds.2, hbounds.1, hbounds.2.le,
    eq_optCompTime_of_isMin hStar_feas hT_min, by linarith⟩

/-! ### 4. Literal Algorithm 1 Dynamics and Counterexamples -/

/-- Initial state `(τ_low, τ_m, τ_up) = (tauLow net, τ̄, totalDelay net τ̄)` of the literal
two-point bisection procedure. -/
noncomputable def literalAlg1Init {N : ℕ} (net : WflNetwork N) (τBar : ℝ) : ℝ × ℝ × ℝ :=
  (tauLow net, τBar, totalDelay net τBar)

/-- Definitional unfolding of `literalAlg1Init`. -/
theorem literalAlg1Init_def {N : ℕ} (net : WflNetwork N) (τBar : ℝ) :
    literalAlg1Init net τBar = (tauLow net, τBar, totalDelay net τBar) := by rfl

/-- Single iteration of the literal two-point comparison update on `s = (τ_low, τ_m, τ_up)`:
if `T(τ_m) < T(τ_up)` then `τ_up := τ_m`, else `τ_low := τ_m`, followed by
`τ_m := (τ_low + τ_up) / 2`. -/
noncomputable def literalAlg1Step (T : ℝ → ℝ) (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if T s.2.1 < T s.2.2 then (s.1, (s.1 + s.2.1) / 2, s.2.1)
  else (s.2.1, (s.2.1 + s.2.2) / 2, s.2.2)

/-- Definitional unfolding of `literalAlg1Step`. -/
theorem literalAlg1Step_def (T : ℝ → ℝ) (s : ℝ × ℝ × ℝ) :
    literalAlg1Step T s = if T s.2.1 < T s.2.2 then (s.1, (s.1 + s.2.1) / 2, s.2.1)
      else (s.2.1, (s.2.1 + s.2.2) / 2, s.2.2) := by rfl

/-- `k`-fold iteration of `literalAlg1Step T` from initial state `s₀ = (τ_low, τ_m, τ_up)`. -/
noncomputable def literalAlg1Iter (T : ℝ → ℝ) (k : ℕ) (s₀ : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (literalAlg1Step T)^[k] s₀

/-- Definitional unfolding of `literalAlg1Iter`. -/
theorem literalAlg1Iter_def (T : ℝ → ℝ) (k : ℕ) (s₀ : ℝ × ℝ × ℝ) :
    literalAlg1Iter T k s₀ = (literalAlg1Step T)^[k] s₀ := by rfl

@[simp]
theorem literalAlg1Iter_zero (T : ℝ → ℝ) (s₀ : ℝ × ℝ × ℝ) :
    literalAlg1Iter T 0 s₀ = s₀ := by rfl

/-- Step equation for `literalAlg1Iter`. -/
theorem literalAlg1Iter_succ (T : ℝ → ℝ) (k : ℕ) (s₀ : ℝ × ℝ × ℝ) :
    literalAlg1Iter T (k + 1) s₀ = literalAlg1Step T (literalAlg1Iter T k s₀) := by
  exact Function.iterate_succ_apply' (literalAlg1Step T) k s₀

/-- Bracket-nesting invariant of `literalAlg1Iter`: if `s₀.1 ≤ s₀.2.1 ≤ s₀.2.2`, every subsequent
state maintains ordering and stays inside `[s₀.1, s₀.2.2]`. -/
theorem literalAlg1Iter_subset_Icc (T : ℝ → ℝ) (k : ℕ) {s₀ : ℝ × ℝ × ℝ}
    (h₁ : s₀.1 ≤ s₀.2.1) (h₂ : s₀.2.1 ≤ s₀.2.2) :
    (literalAlg1Iter T k s₀).1 ≤ (literalAlg1Iter T k s₀).2.1 ∧
      (literalAlg1Iter T k s₀).2.1 ≤ (literalAlg1Iter T k s₀).2.2 ∧
      Set.Icc (literalAlg1Iter T k s₀).1 (literalAlg1Iter T k s₀).2.2 ⊆
        Set.Icc s₀.1 s₀.2.2 := by
  induction k with
  | zero => exact ⟨h₁, h₂, Subset.rfl⟩
  | succ k ih =>
    rcases ih with ⟨hk1, hk2, hsub⟩
    rw [literalAlg1Iter_succ, literalAlg1Step_def]; split_ifs with hlt
    · exact ⟨by linarith, by linarith, fun _ hx ↦ hsub ⟨hx.1, hx.2.trans hk2⟩⟩
    · exact ⟨by linarith, by linarith, fun _ hx ↦ hsub ⟨hk1.trans hx.1, hx.2⟩⟩

/-- Quadratic counterexample to `literalAlg1Iter`: for `f x = (x - 7 / 2)^2` on `[1, 5]` with
midpoint `s₀ = (1, 3, 5)`, `f 3 = 1 / 4 < 9 / 4 = f 5` causes step 1 to shrink `[1, 5]` to
`[1, 3]`, permanently excluding the unique minimizer `7 / 2` for all `k ≥ 1`. -/
theorem literalAlg1_misses_minimizer_quad :
    let f : ℝ → ℝ := fun x ↦ (x - 7 / 2) ^ 2
    IsStrictUnimodalMinOn f 1 5 (7 / 2) ∧
      literalAlg1Step f (1, 3, 5) = (1, 2, 3) ∧
      ∀ k : ℕ, 1 ≤ k →
        (7 / 2 : ℝ) ∉ Set.Icc (literalAlg1Iter f k (1, 3, 5)).1
          (literalAlg1Iter f k (1, 3, 5)).2.2 ∧
        (1 / 2 : ℝ) ≤ |(literalAlg1Iter f k (1, 3, 5)).2.2 - 7 / 2| := by
  intro f
  have huni := Optimization.isStrictUnimodalMinOn_sub_sq (a := 1) (b := 5) (c := 7 / 2)
    (by constructor <;> norm_num)
  have hstep1 : literalAlg1Step f (1, 3, 5) = (1, 2, 3) := by
    rw [literalAlg1Step_def]
    have hlt : f 3 < f 5 := by dsimp only [f]; norm_num
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd hlt hn]; norm_num
  refine ⟨huni, hstep1, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  have hiter_eq : literalAlg1Iter f (m + 1) (1, 3, 5) = literalAlg1Iter f m (1, 2, 3) := by
    rw [literalAlg1Iter_def, Function.iterate_succ_apply, hstep1, ← literalAlg1Iter_def]
  rw [hiter_eq]
  have hord := literalAlg1Iter_subset_Icc f m (s₀ := (1, 2, 3)) (by norm_num) (by norm_num)
  have hu_le : (literalAlg1Iter f m (1, 2, 3)).2.2 ≤ 3 :=
    (hord.2.2 ⟨hord.1.trans hord.2.1, le_rfl⟩).2
  refine ⟨fun hmem ↦ by linarith [(hord.2.2 hmem).2], ?_⟩
  rw [abs_of_neg (by linarith)]; linarith

/-- Concrete well-posed single-user `WflNetwork` exhibiting both bracket-exclusion and
infeasibility-entry under `literalAlg1Iter`. -/
noncomputable def wflAlg1CounterexampleNet : WflNetwork 1 where
  dataSamples := fun _ ↦ 1
  cyclesPerSample := fun _ ↦ 1
  maxCpuFreq := fun _ ↦ 2
  maxEnergy := fun _ ↦ 1
  channelGain := fun _ ↦ 25 / 9
  bandwidth := 1
  noisePsd := 1
  switchedCap := 1
  modelSize := 1

/-- Well-posedness instance for `wflAlg1CounterexampleNet`. -/
instance instIsWellPosedWflAlg1CounterexampleNet : IsWellPosed wflAlg1CounterexampleNet where
  n_pos := by decide
  dataSamples_pos _ := by norm_num [wflAlg1CounterexampleNet]
  cyclesPerSample_pos _ := by norm_num [wflAlg1CounterexampleNet]
  maxCpuFreq_pos _ := by norm_num [wflAlg1CounterexampleNet]
  maxEnergy_pos _ := by norm_num [wflAlg1CounterexampleNet]
  channelGain_pos _ := by norm_num [wflAlg1CounterexampleNet]
  bandwidth_pos := by norm_num [wflAlg1CounterexampleNet]
  noisePsd_pos := by norm_num [wflAlg1CounterexampleNet]
  switchedCap_pos := by norm_num [wflAlg1CounterexampleNet]
  modelSize_pos := by norm_num [wflAlg1CounterexampleNet]

private lemma two_div_three_lt_log_two : (2 / 3 : ℝ) < Real.log 2 := by
  have hexp2 : Real.exp 2 < 8 := by
    have h1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have hsq := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num : 2 ≠ 0)
    have hmul : Real.exp 1 ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (2.72 : ℝ) ^ 2 < 8 by norm_num]
  have hpow3 : Real.exp (2 / 3) ^ 3 = Real.exp 2 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  have hexp_lt : Real.exp (2 / 3) < 2 := by
    by_contra hge; push Not at hge
    linarith [pow_le_pow_left₀ (by norm_num) hge 3, show (2 : ℝ) ^ 3 = 8 by norm_num]
  simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp_lt

private lemma log_two_lt_one : Real.log 2 < 1 := by
  simpa only [Real.log_exp] using Real.log_lt_log two_pos
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)] : (2 : ℝ) < Real.exp 1)

private lemma tauLow_wflAlg1CounterexampleNet : tauLow wflAlg1CounterexampleNet = 1 := by
  have ha1 : minCompTimeFreq wflAlg1CounterexampleNet = 1 / 2 := by
    rw [minCompTimeFreq_def, dite_eq_left Nat.one_pos]; simp [wflAlg1CounterexampleNet]
  have ha2 : minCompTimeEnergy wflAlg1CounterexampleNet = 1 := by
    rw [minCompTimeEnergy_def, dite_eq_left Nat.one_pos]; simp [wflAlg1CounterexampleNet]
  rw [tauLow_def, ha1, ha2]; norm_num

private lemma suffixGainSum_wflAlg1CounterexampleNet (τ : ℝ) :
    suffixGainSum wflAlg1CounterexampleNet τ 0 = (1 - 1 / τ ^ 2) * (25 / 9) := by
  rw [suffixGainSum_def]
  have hfilt : Finset.univ.filter (fun i : Fin 1 ↦ (0 : Fin 1) ≤ i) = {0} := by
    ext i; rw [Subsingleton.elim i 0]; simp
  have hanti : Antitone (gainCoeff wflAlg1CounterexampleNet τ) := fun i j _ ↦ by
    rw [Subsingleton.elim i j]
  rw [hfilt, Finset.sum_singleton, TauCeti.decSort_eq_self_of_antitone hanti, gainCoeff_def,
    optEnergy_def, localCompEnergyOfTime_def]
  simp [wflAlg1CounterexampleNet]

/-- Concrete `WflNetwork` counterexample to `literalAlg1Iter`: on `wflAlg1CounterexampleNet` with
feasible initializer `τ̄ = 5 / 4`, the unique global minimizer `τ*` lies strictly inside
`(5 / 4, totalDelay ... (5 / 4))`, yet step 1 both moves the probe point `τ_m` to `9 / 8` inside
the infeasible set `{τ | ¬ FeasibleAt wflAlg1CounterexampleNet τ}` and shrinks the bracket to
`[1, 5 / 4]`, permanently excluding `τ*` for every `k ≥ 1`. -/
theorem literalAlg1_misses_minimizer_wfl :
    let net := wflAlg1CounterexampleNet
    let s₀ := literalAlg1Init net (5 / 4)
    let τStar := optCompTime net
    FeasibleAt net (5 / 4) ∧
      5 / 4 < τStar ∧ τStar < totalDelay net (5 / 4) ∧
      ¬ FeasibleAt net (literalAlg1Step (totalDelay net) s₀).2.1 ∧
      ∀ k : ℕ, 1 ≤ k →
        τStar ∉ Set.Icc (literalAlg1Iter (totalDelay net) k s₀).1
          (literalAlg1Iter (totalDelay net) k s₀).2.2 ∧
        τStar - 5 / 4 ≤ |(literalAlg1Iter (totalDelay net) k s₀).2.2 - τStar| := by
  dsimp only
  have hlow : tauLow wflAlg1CounterexampleNet = 1 := tauLow_wflAlg1CounterexampleNet
  have hfeas_54 : FeasibleAt wflAlg1CounterexampleNet (5 / 4) := by
    rw [feasibleAt_iff, hlow]; refine ⟨by norm_num, fun n ↦ ?_⟩
    rw [Subsingleton.elim n 0, ← suffixGainSum_def, suffixGainSum_wflAlg1CounterexampleNet]
    have hval : ((1 - (0 : Fin 1).val : ℕ) : ℝ) * wflAlg1CounterexampleNet.modelSize *
        wflAlg1CounterexampleNet.noisePsd * Real.log 2 = Real.log 2 := by
      simp [wflAlg1CounterexampleNet]
    rw [hval]
    linarith [log_two_lt_one, show (1 : ℝ) = (1 - 1 / (5 / 4 : ℝ) ^ 2) * (25 / 9) by norm_num]
  have ht_54 : optTransmissionTime wflAlg1CounterexampleNet (5 / 4) = 1 := by
    have hbr_eq : optTransmissionTime wflAlg1CounterexampleNet (5 / 4) =
        branchOptTime wflAlg1CounterexampleNet (5 / 4) 0 := by
      rw [optTransmissionTime_def, dite_eq_left Nat.one_pos]
      exact le_antisymm (Finset.sup'_le _ _ fun n _ ↦ by rw [Subsingleton.elim n 0])
        (Finset.le_sup' _ (Finset.mem_univ 0))
    have hr1 : wflAlg1CounterexampleNet.bandwidth * 1 *
        Real.logb 2 (1 + suffixGainSum wflAlg1CounterexampleNet (5 / 4) 0 /
          (1 * wflAlg1CounterexampleNet.bandwidth * wflAlg1CounterexampleNet.noisePsd)) =
        ((1 - (0 : Fin 1).val : ℕ) : ℝ) * wflAlg1CounterexampleNet.modelSize := by
      rw [suffixGainSum_wflAlg1CounterexampleNet]
      simp [wflAlg1CounterexampleNet]
      norm_num [Real.logb_self_eq_one one_lt_two]
    rw [hbr_eq]
    exact le_antisymm ((branchOptTime_le_iff hfeas_54 0 zero_lt_one).mpr hr1.ge)
      (not_lt.mp fun hlt ↦ ((branchOptTime_lt_iff hfeas_54 0 zero_lt_one).mp hlt).ne hr1.symm)
  have hT_54 : totalDelay wflAlg1CounterexampleNet (5 / 4) = 9 / 4 := by
    rw [totalDelay_def, ht_54]; norm_num
  have hfeas_32 : FeasibleAt wflAlg1CounterexampleNet (3 / 2) :=
    feasibleAt_mono hfeas_54 (by norm_num)
  have ht_32_lt : optTransmissionTime wflAlg1CounterexampleNet (3 / 2) < 1 / 2 := by
    rw [optTransmissionTime_def, dite_eq_left Nat.one_pos]
    refine (Finset.sup'_lt_iff _).mpr fun n _ ↦ ?_
    rw [Subsingleton.elim n 0, branchOptTime_lt_iff hfeas_32 0 (by norm_num),
      suffixGainSum_wflAlg1CounterexampleNet,
      show wflAlg1CounterexampleNet.bandwidth = 1 from rfl,
      show wflAlg1CounterexampleNet.noisePsd = 1 from rfl,
      show ((1 - (0 : Fin 1).val : ℕ) : ℝ) * wflAlg1CounterexampleNet.modelSize = 1 by
        simp [wflAlg1CounterexampleNet],
      show 1 + (1 - 1 / (3 / 2 : ℝ) ^ 2) * (25 / 9) / ((1 / 2) * 1 * 1) = 331 / 81 by norm_num]
    have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]; norm_num
    have hlog := Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num : (4 : ℝ) < 331 / 81)
    rw [hlog4] at hlog; linarith
  have hT_32_lt : totalDelay wflAlg1CounterexampleNet (3 / 2) < 2 := by
    rw [totalDelay_def]; linarith
  set τStar := optCompTime wflAlg1CounterexampleNet
  have hStar_feas : FeasibleAt wflAlg1CounterexampleNet τStar :=
    feasibleAt_optCompTime ⟨5 / 4, hfeas_54⟩
  have hStar_gt_54 : 5 / 4 < τStar := by
    have hTStar_lt : totalDelay wflAlg1CounterexampleNet τStar <
        totalDelay wflAlg1CounterexampleNet (5 / 4) :=
      (totalDelay_optCompTime_le hfeas_32).trans_lt (by linarith)
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with hEq | hlt
    · exact (hEq ▸ hTStar_lt).false
    · have hopen : (5 / 4 : ℝ) ∈ openSegment ℝ τStar (3 / 2) := by
        rw [openSegment_eq_Ioo (hlt.trans (by norm_num))]; exact ⟨hlt, by norm_num⟩
      obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hopen
      have hsc := (strictConvexOn_totalDelay wflAlg1CounterexampleNet).2 hStar_feas hfeas_32
        (hlt.trans (by norm_num)).ne ha hb hab
      simp only [smul_eq_mul] at hcomb hsc; rw [hcomb] at hsc
      linarith [mul_lt_mul_of_pos_left hTStar_lt ha,
        mul_lt_mul_of_pos_left (by linarith : totalDelay wflAlg1CounterexampleNet (3 / 2) <
          totalDelay wflAlg1CounterexampleNet (5 / 4)) hb,
        show a * totalDelay wflAlg1CounterexampleNet (5 / 4) +
          b * totalDelay wflAlg1CounterexampleNet (5 / 4) =
          totalDelay wflAlg1CounterexampleNet (5 / 4) by
          linear_combination totalDelay wflAlg1CounterexampleNet (5 / 4) * hab]
  have hstep1 : literalAlg1Step (totalDelay wflAlg1CounterexampleNet)
      (literalAlg1Init wflAlg1CounterexampleNet (5 / 4)) = (1, 9 / 8, 5 / 4) := by
    rw [literalAlg1Init_def, hlow, hT_54, literalAlg1Step_def]
    have hlt_94 : totalDelay wflAlg1CounterexampleNet (5 / 4) <
        totalDelay wflAlg1CounterexampleNet (9 / 4) := by
      rw [hT_54]; exact totalDelay_gt (feasibleAt_mono hfeas_54 (by norm_num))
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd hlt_94 hn]; norm_num
  have hnot_feas_98 : ¬ FeasibleAt wflAlg1CounterexampleNet (9 / 8) := by
    intro hf98
    have hn0 := ((feasibleAt_iff wflAlg1CounterexampleNet (9 / 8)).mp hf98).2 0
    rw [← suffixGainSum_def, suffixGainSum_wflAlg1CounterexampleNet] at hn0
    have hval : ((1 - (0 : Fin 1).val : ℕ) : ℝ) * wflAlg1CounterexampleNet.modelSize *
        wflAlg1CounterexampleNet.noisePsd * Real.log 2 = Real.log 2 := by
      simp [wflAlg1CounterexampleNet]
    rw [hval] at hn0
    have h98 : (1 - 1 / (9 / 8 : ℝ) ^ 2) * (25 / 9) < 2 / 3 := by norm_num
    linarith [two_div_three_lt_log_two]
  refine ⟨hfeas_54, hStar_gt_54, (optCompTime_mem_Icc hfeas_54).2,
    hstep1.symm ▸ hnot_feas_98, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  have hiter_eq : literalAlg1Iter (totalDelay wflAlg1CounterexampleNet) (m + 1)
      (literalAlg1Init wflAlg1CounterexampleNet (5 / 4)) =
      literalAlg1Iter (totalDelay wflAlg1CounterexampleNet) m (1, 9 / 8, 5 / 4) := by
    rw [literalAlg1Iter_def, Function.iterate_succ_apply, hstep1, ← literalAlg1Iter_def]
  rw [hiter_eq]
  have hord := literalAlg1Iter_subset_Icc (totalDelay wflAlg1CounterexampleNet) m
    (s₀ := (1, 9 / 8, 5 / 4)) (by norm_num) (by norm_num)
  have hu_le : (literalAlg1Iter (totalDelay wflAlg1CounterexampleNet) m (1, 9 / 8, 5 / 4)).2.2 ≤
      5 / 4 := (hord.2.2 ⟨hord.1.trans hord.2.1, le_rfl⟩).2
  exact ⟨fun hmem ↦ by linarith [(hord.2.2 hmem).2], by rw [abs_of_neg (by linarith)]; linarith⟩

/-- Concrete well-posed 2-user `WflNetwork` with strictly heterogeneous channel gains
(`g_0 = 125 / 9 > 25 / 9 = g_1`) exhibiting infeasibility at `tauLow` and both bracket-exclusion
and infeasibility-entry under `literalAlg1Iter`. -/
noncomputable def wflTwoUserAlg1CounterexampleNet : WflNetwork 2 where
  dataSamples := fun _ ↦ 1
  cyclesPerSample := fun _ ↦ 1
  maxCpuFreq := fun _ ↦ 2
  maxEnergy := fun _ ↦ 1
  channelGain := ![125 / 9, 25 / 9]
  bandwidth := 1
  noisePsd := 1
  switchedCap := 1
  modelSize := 1

/-- Well-posedness instance for `wflTwoUserAlg1CounterexampleNet`. -/
instance instIsWellPosedWflTwoUserAlg1CounterexampleNet :
    IsWellPosed wflTwoUserAlg1CounterexampleNet where
  n_pos := by decide
  dataSamples_pos := Fin.forall_fin_two.mpr ⟨by norm_num [wflTwoUserAlg1CounterexampleNet],
    by norm_num [wflTwoUserAlg1CounterexampleNet]⟩
  cyclesPerSample_pos := Fin.forall_fin_two.mpr ⟨by norm_num [wflTwoUserAlg1CounterexampleNet],
    by norm_num [wflTwoUserAlg1CounterexampleNet]⟩
  maxCpuFreq_pos := Fin.forall_fin_two.mpr ⟨by norm_num [wflTwoUserAlg1CounterexampleNet],
    by norm_num [wflTwoUserAlg1CounterexampleNet]⟩
  maxEnergy_pos := Fin.forall_fin_two.mpr ⟨by norm_num [wflTwoUserAlg1CounterexampleNet],
    by norm_num [wflTwoUserAlg1CounterexampleNet]⟩
  channelGain_pos := Fin.forall_fin_two.mpr ⟨by norm_num [wflTwoUserAlg1CounterexampleNet],
    by norm_num [wflTwoUserAlg1CounterexampleNet]⟩
  bandwidth_pos := by norm_num [wflTwoUserAlg1CounterexampleNet]
  noisePsd_pos := by norm_num [wflTwoUserAlg1CounterexampleNet]
  switchedCap_pos := by norm_num [wflTwoUserAlg1CounterexampleNet]
  modelSize_pos := by norm_num [wflTwoUserAlg1CounterexampleNet]

private lemma tauLow_wflTwoUserAlg1CounterexampleNet :
    tauLow wflTwoUserAlg1CounterexampleNet = 1 := by
  have hN : 0 < (2 : ℕ) := by decide
  have ha1 : minCompTimeFreq wflTwoUserAlg1CounterexampleNet = 1 / 2 := by
    rw [minCompTimeFreq_def, dite_eq_left hN]
    refine le_antisymm (Finset.sup'_le _ _ (Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩)) ?_
    · norm_num [wflTwoUserAlg1CounterexampleNet]
    · norm_num [wflTwoUserAlg1CounterexampleNet]
    · simpa [wflTwoUserAlg1CounterexampleNet] using Finset.le_sup'
        (fun n : Fin 2 ↦ wflTwoUserAlg1CounterexampleNet.cyclesPerSample n *
          wflTwoUserAlg1CounterexampleNet.dataSamples n /
          wflTwoUserAlg1CounterexampleNet.maxCpuFreq n)
        (Finset.mem_univ (0 : Fin 2))
  have ha2 : minCompTimeEnergy wflTwoUserAlg1CounterexampleNet = 1 := by
    rw [minCompTimeEnergy_def, dite_eq_left hN]
    refine le_antisymm (Finset.sup'_le _ _ (Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩)) ?_
    · norm_num [wflTwoUserAlg1CounterexampleNet]
    · norm_num [wflTwoUserAlg1CounterexampleNet]
    · refine le_trans ?_ (Finset.le_sup'
        (fun n : Fin 2 ↦ Real.sqrt (wflTwoUserAlg1CounterexampleNet.switchedCap *
          (wflTwoUserAlg1CounterexampleNet.cyclesPerSample n ^ 3 *
            wflTwoUserAlg1CounterexampleNet.dataSamples n ^ 3) /
          wflTwoUserAlg1CounterexampleNet.maxEnergy n))
        (Finset.mem_univ (0 : Fin 2)))
      norm_num [wflTwoUserAlg1CounterexampleNet]
  rw [tauLow_def, ha1, ha2]; norm_num

private lemma suffixGainSum_wflTwoUserAlg1CounterexampleNet {τ : ℝ} (hτ : 1 ≤ τ) :
    suffixGainSum wflTwoUserAlg1CounterexampleNet τ 0 = (1 - 1 / τ ^ 2) * (150 / 9) ∧
      suffixGainSum wflTwoUserAlg1CounterexampleNet τ 1 = (1 - 1 / τ ^ 2) * (25 / 9) := by
  have h1_nn : 0 ≤ 1 - 1 / τ ^ 2 := by
    have hsq : (1 : ℝ) ≤ τ ^ 2 := by nlinarith
    have hdiv : 1 / τ ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hsq
    linarith
  have hanti : Antitone (gainCoeff wflTwoUserAlg1CounterexampleNet τ) :=
    Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ le_rfl, fun _ ↦ by
      rw [gainCoeff_def, gainCoeff_def, optEnergy_def, optEnergy_def, localCompEnergyOfTime_def,
        localCompEnergyOfTime_def]
      simp only [wflTwoUserAlg1CounterexampleNet, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_pow, mul_one]
      nlinarith⟩,
      Fin.forall_fin_two.mpr ⟨fun h ↦ absurd h (by decide), fun _ ↦ le_rfl⟩⟩
  have hfilt0 : Finset.univ.filter (fun i : Fin 2 ↦ (0 : Fin 2) ≤ i) = {0, 1} := by decide
  have hfilt1 : Finset.univ.filter (fun i : Fin 2 ↦ (1 : Fin 2) ≤ i) = {1} := by decide
  constructor
  · rw [suffixGainSum_def, hfilt0, TauCeti.decSort_eq_self_of_antitone hanti,
      Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), gainCoeff_def, gainCoeff_def, optEnergy_def,
      optEnergy_def, localCompEnergyOfTime_def, localCompEnergyOfTime_def]
    simp only [wflTwoUserAlg1CounterexampleNet, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_pow, mul_one]
    ring
  · rw [suffixGainSum_def, hfilt1, TauCeti.decSort_eq_self_of_antitone hanti,
      Finset.sum_singleton, gainCoeff_def, optEnergy_def, localCompEnergyOfTime_def]
    simp only [wflTwoUserAlg1CounterexampleNet, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_pow, mul_one]

/-- Multi-user heterogeneous `WflNetwork 2` counterexample (`g_1 < g_0`): at `tauLow net = 1`,
no transmission duration `t` satisfies `SortedSuffixFeasible net (tauLow net) t`; and from the
strictly feasible initializer `τ̄ = 5 / 4`, the unique global minimizer `τ*` lies strictly inside
`(5 / 4, totalDelay net (5 / 4))`, yet step 1 of `literalAlg1Iter` places `τ_m = 9 / 8` inside
`{τ | ¬ FeasibleAt net τ}` and permanently excludes `τ*` for every `k ≥ 1`. -/
theorem literalAlg1_misses_minimizer_twoUser :
    let net := wflTwoUserAlg1CounterexampleNet
    let s₀ := literalAlg1Init net (5 / 4)
    let τStar := optCompTime net
    net.channelGain 1 < net.channelGain 0 ∧
      ¬ FeasibleAt net (tauLow net) ∧
      (¬ ∃ t : ℝ, SortedSuffixFeasible net (tauLow net) t) ∧
      FeasibleAt net (5 / 4) ∧
      5 / 4 < τStar ∧ τStar < totalDelay net (5 / 4) ∧
      ¬ FeasibleAt net (literalAlg1Step (totalDelay net) s₀).2.1 ∧
      ∀ k : ℕ, 1 ≤ k →
        τStar ∉ Set.Icc (literalAlg1Iter (totalDelay net) k s₀).1
          (literalAlg1Iter (totalDelay net) k s₀).2.2 ∧
        τStar - 5 / 4 ≤ |(literalAlg1Iter (totalDelay net) k s₀).2.2 - τStar| := by
  dsimp only
  set net := wflTwoUserAlg1CounterexampleNet
  have hN : 0 < (2 : ℕ) := by decide
  have hlow : tauLow net = 1 := tauLow_wflTwoUserAlg1CounterexampleNet
  have hgain_lt : net.channelGain 1 < net.channelGain 0 := by
    norm_num [net, wflTwoUserAlg1CounterexampleNet]
  have hnot_low : ¬ FeasibleAt net (tauLow net) :=
    not_feasibleAt_tauLow_of_minCompTimeFreq_le net (by
      have ha1 : minCompTimeFreq net = 1 / 2 := by
        rw [minCompTimeFreq_def, dite_eq_left hN]
        refine le_antisymm
          (Finset.sup'_le _ _ (Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩)) ?_
        · norm_num [net, wflTwoUserAlg1CounterexampleNet]
        · norm_num [net, wflTwoUserAlg1CounterexampleNet]
        · simpa [net, wflTwoUserAlg1CounterexampleNet] using Finset.le_sup'
            (fun n : Fin 2 ↦ net.cyclesPerSample n * net.dataSamples n / net.maxCpuFreq n)
            (Finset.mem_univ (0 : Fin 2))
      have ha2 : minCompTimeEnergy net = 1 := by
        rw [tauLow_def, ha1] at hlow
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [max_lt (by norm_num : (1 / 2 : ℝ) < 1) hlt]
        · linarith [le_max_right (1 / 2 : ℝ) (minCompTimeEnergy net)]
      linarith)
  have hnot_ex_low : ¬ ∃ t : ℝ, SortedSuffixFeasible net (tauLow net) t :=
    not_exists_sortedSuffixFeasible_of_not_feasibleAt le_rfl hnot_low
  obtain ⟨hs0_54, hs1_54⟩ :=
    suffixGainSum_wflTwoUserAlg1CounterexampleNet (τ := 5 / 4) (by norm_num)
  have hfeas_54 : FeasibleAt net (5 / 4) := by
    rw [feasibleAt_iff, hlow]
    refine ⟨by norm_num, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · rw [← suffixGainSum_def, hs0_54]
      have hval : ((2 - (0 : Fin 2).val : ℕ) : ℝ) * net.modelSize * net.noisePsd * Real.log 2 =
          2 * Real.log 2 := by simp [net, wflTwoUserAlg1CounterexampleNet]
      rw [hval]
      linarith [log_two_lt_one, show (6 : ℝ) = (1 - 1 / (5 / 4 : ℝ) ^ 2) * (150 / 9) by norm_num]
    · rw [← suffixGainSum_def, hs1_54]
      have hval : ((2 - (1 : Fin 2).val : ℕ) : ℝ) * net.modelSize * net.noisePsd * Real.log 2 =
          Real.log 2 := by simp [net, wflTwoUserAlg1CounterexampleNet]
      rw [hval]
      linarith [log_two_lt_one, show (1 : ℝ) = (1 - 1 / (5 / 4 : ℝ) ^ 2) * (25 / 9) by norm_num]
  have ht_54 : optTransmissionTime net (5 / 4) = 1 := by
    have hbr0_le : branchOptTime net (5 / 4) 0 ≤ 1 := by
      rw [branchOptTime_le_iff hfeas_54 0 zero_lt_one, hs0_54,
        show net.bandwidth = 1 from rfl, show net.noisePsd = 1 from rfl,
        show ((2 - (0 : Fin 2).val : ℕ) : ℝ) * net.modelSize = 2 by
          simp [net, wflTwoUserAlg1CounterexampleNet],
        show 1 + (1 - 1 / (5 / 4 : ℝ) ^ 2) * (150 / 9) / (1 * 1 * 1) = 7 by norm_num]
      have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one one_lt_two]; norm_num
      have hle := (Real.logb_le_logb one_lt_two (by norm_num) (by norm_num : (0 : ℝ) < 7)).mpr
        (by norm_num : (4 : ℝ) ≤ 7)
      linarith
    have hbr1_eq : branchOptTime net (5 / 4) 1 = 1 := by
      have hr1 : net.bandwidth * 1 * Real.logb 2 (1 + suffixGainSum net (5 / 4) 1 /
          (1 * net.bandwidth * net.noisePsd)) =
          ((2 - (1 : Fin 2).val : ℕ) : ℝ) * net.modelSize := by
        rw [hs1_54]; simp [net, wflTwoUserAlg1CounterexampleNet]
        norm_num [Real.logb_self_eq_one one_lt_two]
      exact le_antisymm ((branchOptTime_le_iff hfeas_54 1 zero_lt_one).mpr hr1.ge)
        (not_lt.mp fun hlt ↦ ((branchOptTime_lt_iff hfeas_54 1 zero_lt_one).mp hlt).ne hr1.symm)
    rw [optTransmissionTime_def, dite_eq_left hN]
    refine le_antisymm
      (Finset.sup'_le _ _ (Fin.forall_fin_two.mpr ⟨fun _ ↦ hbr0_le, fun _ ↦ hbr1_eq.le⟩)) ?_
    exact hbr1_eq.symm.trans_le (Finset.le_sup' (branchOptTime net (5 / 4))
      (Finset.mem_univ (1 : Fin 2)))
  have hT_54 : totalDelay net (5 / 4) = 9 / 4 := by rw [totalDelay_def, ht_54]; norm_num
  have hfeas_32 : FeasibleAt net (3 / 2) := feasibleAt_mono hfeas_54 (by norm_num)
  obtain ⟨hs0_32, hs1_32⟩ :=
    suffixGainSum_wflTwoUserAlg1CounterexampleNet (τ := 3 / 2) (by norm_num)
  have ht_32_lt : optTransmissionTime net (3 / 2) < 1 / 2 := by
    refine optTransmissionTime_lt_of_forall_strict hfeas_32 (by norm_num)
      (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · rw [hs0_32, show net.bandwidth = 1 from rfl, show net.noisePsd = 1 from rfl,
        show ((2 - (0 : Fin 2).val : ℕ) : ℝ) * net.modelSize = 2 by
          simp [net, wflTwoUserAlg1CounterexampleNet],
        show 1 + (1 - 1 / (3 / 2 : ℝ) ^ 2) * (150 / 9) / ((1 / 2) * 1 * 1) = 527 / 27 by norm_num]
      have hlog16 : Real.logb 2 (16 : ℝ) = 4 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one one_lt_two]; norm_num
      have hlog := Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num : (16 : ℝ) < 527 / 27)
      rw [hlog16] at hlog; linarith
    · rw [hs1_32, show net.bandwidth = 1 from rfl, show net.noisePsd = 1 from rfl,
        show ((2 - (1 : Fin 2).val : ℕ) : ℝ) * net.modelSize = 1 by
          simp [net, wflTwoUserAlg1CounterexampleNet],
        show 1 + (1 - 1 / (3 / 2 : ℝ) ^ 2) * (25 / 9) / ((1 / 2) * 1 * 1) = 331 / 81 by norm_num]
      have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one one_lt_two]; norm_num
      have hlog := Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num : (4 : ℝ) < 331 / 81)
      rw [hlog4] at hlog; linarith
  have hT_32_lt : totalDelay net (3 / 2) < 2 := by rw [totalDelay_def]; linarith
  set τStar := optCompTime net
  have hStar_feas : FeasibleAt net τStar := feasibleAt_optCompTime ⟨5 / 4, hfeas_54⟩
  have hStar_gt_54 : 5 / 4 < τStar := by
    have hTStar_lt : totalDelay net τStar < totalDelay net (5 / 4) :=
      (totalDelay_optCompTime_le hfeas_32).trans_lt (by linarith)
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with hEq | hlt
    · exact (hEq ▸ hTStar_lt).false
    · have hopen : (5 / 4 : ℝ) ∈ openSegment ℝ τStar (3 / 2) := by
        rw [openSegment_eq_Ioo (hlt.trans (by norm_num))]; exact ⟨hlt, by norm_num⟩
      obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hopen
      have hsc := (strictConvexOn_totalDelay net).2 hStar_feas hfeas_32
        (hlt.trans (by norm_num)).ne ha hb hab
      simp only [smul_eq_mul] at hcomb hsc; rw [hcomb] at hsc
      linarith [mul_lt_mul_of_pos_left hTStar_lt ha,
        mul_lt_mul_of_pos_left (by linarith : totalDelay net (3 / 2) < totalDelay net (5 / 4)) hb,
        show a * totalDelay net (5 / 4) + b * totalDelay net (5 / 4) = totalDelay net (5 / 4) by
          linear_combination totalDelay net (5 / 4) * hab]
  have hstep1 : literalAlg1Step (totalDelay net) (literalAlg1Init net (5 / 4)) =
      (1, 9 / 8, 5 / 4) := by
    rw [literalAlg1Init_def, hlow, hT_54, literalAlg1Step_def]
    have hlt_94 : totalDelay net (5 / 4) < totalDelay net (9 / 4) := by
      rw [hT_54]; exact totalDelay_gt (feasibleAt_mono hfeas_54 (by norm_num))
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd hlt_94 hn]; norm_num
  obtain ⟨_, hs1_98⟩ := suffixGainSum_wflTwoUserAlg1CounterexampleNet (τ := 9 / 8) (by norm_num)
  have hnot_feas_98 : ¬ FeasibleAt net (9 / 8) := by
    intro hf98
    have hn1 := ((feasibleAt_iff net (9 / 8)).mp hf98).2 1
    rw [← suffixGainSum_def, hs1_98] at hn1
    have hval : ((2 - (1 : Fin 2).val : ℕ) : ℝ) * net.modelSize * net.noisePsd * Real.log 2 =
        Real.log 2 := by simp [net, wflTwoUserAlg1CounterexampleNet]
    rw [hval] at hn1
    have h98 : (1 - 1 / (9 / 8 : ℝ) ^ 2) * (25 / 9) < 2 / 3 := by norm_num
    linarith [two_div_three_lt_log_two]
  refine ⟨hgain_lt, hnot_low, hnot_ex_low, hfeas_54, hStar_gt_54,
    (optCompTime_mem_Icc hfeas_54).2, hstep1.symm ▸ hnot_feas_98, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  have hiter_eq : literalAlg1Iter (totalDelay net) (m + 1) (literalAlg1Init net (5 / 4)) =
      literalAlg1Iter (totalDelay net) m (1, 9 / 8, 5 / 4) := by
    rw [literalAlg1Iter_def, Function.iterate_succ_apply, hstep1, ← literalAlg1Iter_def]
  rw [hiter_eq]
  have hord := literalAlg1Iter_subset_Icc (totalDelay net) m
    (s₀ := (1, 9 / 8, 5 / 4)) (by norm_num) (by norm_num)
  have hu_le : (literalAlg1Iter (totalDelay net) m (1, 9 / 8, 5 / 4)).2.2 ≤ 5 / 4 :=
    (hord.2.2 ⟨hord.1.trans hord.2.1, le_rfl⟩).2
  exact ⟨fun hmem ↦ by linarith [(hord.2.2 hmem).2], by rw [abs_of_neg (by linarith)]; linarith⟩

/-! ### 5. Repaired Feasibility-Guarded Golden-Section Solver & Complexity Bound -/

/-- Canonical feasible lower bracket `τ_min` associated with a feasible initial point `τ̄`,
defined as the minimum of `{τ ∈ [tauLow net, T(τ̄)] | SortedSuffixFeasible net τ (T(τ̄))}`. -/
noncomputable def feasibleLowerBracket {N : ℕ} (net : WflNetwork N) (τBar : ℝ) : ℝ :=
  sInf (sublevelBracketSet net (totalDelay net τBar))

/-- Definitional characterization of `feasibleLowerBracket`. -/
theorem feasibleLowerBracket_def {N : ℕ} (net : WflNetwork N) (τBar : ℝ) :
    feasibleLowerBracket net τBar =
      sInf {τ : ℝ | τ ∈ Set.Icc (tauLow net) (totalDelay net τBar) ∧
        SortedSuffixFeasible net τ (totalDelay net τBar)} := by rfl

/-- For every feasible `τ̄`, `feasibleLowerBracket net τ̄` satisfies `tauLow net ≤ τ_min`,
`FeasibleAt net τ_min`, and `τ_min ≤ optCompTime net`. -/
theorem feasibleLowerBracket_spec {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τBar : ℝ} (hBar : FeasibleAt net τBar) :
    tauLow net ≤ feasibleLowerBracket net τBar ∧
      FeasibleAt net (feasibleLowerBracket net τBar) ∧
      feasibleLowerBracket net τBar ≤ optCompTime net := by
  set M : ℝ := totalDelay net τBar
  have hComp : IsCompact (sublevelBracketSet net M) :=
    isCompact_sublevelBracketSet net ((feasibleAt_pos hBar).trans (totalDelay_gt hBar))
  have hInf_mem : sInf (sublevelBracketSet net M) ∈ sublevelBracketSet net M :=
    hComp.isClosed.csInf_mem ⟨τBar, mem_sublevelBracketSet_self hBar⟩ hComp.bddBelow
  have hStar_feas : FeasibleAt net (optCompTime net) := feasibleAt_optCompTime ⟨τBar, hBar⟩
  have hStar_mem : optCompTime net ∈ sublevelBracketSet net M := by
    refine ⟨(optCompTime_mem_Icc hBar).1, ?_⟩
    rw [sortedSuffixFeasible_iff_optTransmissionTime_le hStar_feas M]
    have hT_le : totalDelay net (optCompTime net) ≤ M := totalDelay_optCompTime_le hBar
    rw [totalDelay_def] at hT_le; linarith [feasibleAt_pos hStar_feas]
  rw [feasibleLowerBracket_def]
  change tauLow net ≤ sInf (sublevelBracketSet net M) ∧
    FeasibleAt net (sInf (sublevelBracketSet net M)) ∧
    sInf (sublevelBracketSet net M) ≤ optCompTime net
  exact ⟨hInf_mem.1.1, feasibleAt_of_sortedSuffixFeasible hInf_mem.1.1 hInf_mem.2,
    csInf_le hComp.bddBelow hStar_mem⟩

/-- Strict unimodality of `totalDelay net` on `[τ_min, totalDelay net τ̄]` around the global
minimizer `τ*`, for any feasible lower bracket `τ_min ≤ τ*` and feasible `τ̄`. -/
theorem isStrictUnimodalMinOn_totalDelay {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τMin τBar τStar : ℝ} (hMinFeas : FeasibleAt net τMin) (hBar : FeasibleAt net τBar)
    (hStar : FeasibleAt net τStar)
    (hOpt : ∀ τ : ℝ, FeasibleAt net τ → totalDelay net τStar ≤ totalDelay net τ)
    (hMinLe : τMin ≤ τStar) :
    IsStrictUnimodalMinOn (totalDelay net) τMin (totalDelay net τBar) τStar := by
  have hSub : Set.Icc τMin (totalDelay net τBar) ⊆ {τ : ℝ | FeasibleAt net τ} :=
    fun _ hx ↦ feasibleAt_mono hMinFeas hx.1
  exact Optimization.isStrictUnimodalMinOn_of_strictConvexOn_of_isMinOn
    ((strictConvexOn_totalDelay net).subset hSub (convex_Icc _ _))
    ⟨hMinLe, (lemma2_optCompTime_bounds hBar hStar hOpt).2.le⟩ fun τ hτ ↦ hOpt τ (hSub hτ)

/-- Specialization of `isStrictUnimodalMinOn_totalDelay` to `[tauLow net, totalDelay net τ̄]`
whenever `FeasibleAt net (tauLow net)` holds. -/
theorem isStrictUnimodalMinOn_totalDelay_tauLow {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τBar : ℝ} (hLow : FeasibleAt net (tauLow net)) (hBar : FeasibleAt net τBar) :
    IsStrictUnimodalMinOn (totalDelay net) (tauLow net) (totalDelay net τBar)
      (optCompTime net) :=
  isStrictUnimodalMinOn_totalDelay hLow hBar (feasibleAt_optCompTime ⟨τBar, hBar⟩)
    (fun _ hτ ↦ totalDelay_optCompTime_le hτ) (optCompTime_mem_Icc hBar).1.1

/-- Repaired feasibility-guarded `k`-step golden-section search bracket on
`[τ_min, totalDelay net τ̄]` for `totalDelay net`. -/
noncomputable def repairedDelayBracket {N : ℕ} (net : WflNetwork N) (k : ℕ)
    (τMin τBar : ℝ) : ℝ × ℝ :=
  Optimization.goldenSectionIter (totalDelay net) k τMin (totalDelay net τBar)

/-- Definitional unfolding of `repairedDelayBracket`. -/
theorem repairedDelayBracket_def {N : ℕ} (net : WflNetwork N) (k : ℕ) (τMin τBar : ℝ) :
    repairedDelayBracket net k τMin τBar =
      Optimization.goldenSectionIter (totalDelay net) k τMin (totalDelay net τBar) := by rfl

/-- Midpoint approximation to `optCompTime net` after `k` golden-section steps on
`[τ_min, totalDelay net τ̄]`. -/
noncomputable def repairedDelayApprox {N : ℕ} (net : WflNetwork N) (k : ℕ)
    (τMin τBar : ℝ) : ℝ :=
  midpoint ℝ (repairedDelayBracket net k τMin τBar).1 (repairedDelayBracket net k τMin τBar).2

/-- Definitional unfolding of `repairedDelayApprox`. -/
theorem repairedDelayApprox_def {N : ℕ} (net : WflNetwork N) (k : ℕ) (τMin τBar : ℝ) :
    repairedDelayApprox net k τMin τBar = midpoint ℝ
      (repairedDelayBracket net k τMin τBar).1 (repairedDelayBracket net k τMin τBar).2 := by rfl

/-- Every point inside the `k`-th repaired golden-section bracket `[l_k, u_k]` (including
`repairedDelayApprox`) remains strictly feasible (`FeasibleAt net`). -/
theorem feasibleAt_repairedDelayBracket {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τMin τBar τStar : ℝ} (hMinFeas : FeasibleAt net τMin) (hBar : FeasibleAt net τBar)
    (hStar : FeasibleAt net τStar)
    (hOpt : ∀ τ : ℝ, FeasibleAt net τ → totalDelay net τStar ≤ totalDelay net τ)
    (hMinLe : τMin ≤ τStar) (k : ℕ) :
    (∀ τ ∈ Set.Icc (repairedDelayBracket net k τMin τBar).1
        (repairedDelayBracket net k τMin τBar).2, FeasibleAt net τ) ∧
      FeasibleAt net (repairedDelayApprox net k τMin τBar) := by
  have hUni := isStrictUnimodalMinOn_totalDelay hMinFeas hBar hStar hOpt hMinLe
  have hBr := Optimization.goldenSectionIter_mem_bracket hUni k
  rw [← repairedDelayBracket_def] at hBr
  have hall : ∀ τ ∈ Set.Icc (repairedDelayBracket net k τMin τBar).1
      (repairedDelayBracket net k τMin τBar).2, FeasibleAt net τ :=
    fun τ hτ ↦ feasibleAt_mono hMinFeas (hBr.2 hτ).1
  refine ⟨hall, hall _ ?_⟩
  have hle := Optimization.goldenSectionIter_le (totalDelay net) k hUni.le
  rw [← repairedDelayBracket_def] at hle
  rw [repairedDelayApprox_def, midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul]
  exact ⟨by linarith, by linarith⟩

/-- Guaranteed `ε`-accuracy of `repairedDelayApprox` after `K` steps whenever
`(Real.goldenRatio⁻¹) ^ K * (totalDelay net τ̄ - τ_min) / 2 ≤ ε`. -/
theorem abs_repairedDelayApprox_sub_le_of_tol {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τMin τBar τStar ε : ℝ} (hMinFeas : FeasibleAt net τMin) (hBar : FeasibleAt net τBar)
    (hStar : FeasibleAt net τStar)
    (hOpt : ∀ τ : ℝ, FeasibleAt net τ → totalDelay net τStar ≤ totalDelay net τ)
    (hMinLe : τMin ≤ τStar) (K : ℕ)
    (hTol : (Real.goldenRatio⁻¹) ^ K * (totalDelay net τBar - τMin) / 2 ≤ ε) :
    |repairedDelayApprox net K τMin τBar - τStar| ≤ ε := by
  have hUni := isStrictUnimodalMinOn_totalDelay hMinFeas hBar hStar hOpt hMinLe
  rw [repairedDelayApprox_def, repairedDelayBracket_def]
  exact (Optimization.abs_midpoint_goldenSectionIter_sub_le hUni K).trans hTol

/-- Convergence `repairedDelayApprox net k τ_min τ̄ → τ*` as `k → ∞`. -/
theorem tendsto_repairedDelayApprox {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τMin τBar τStar : ℝ} (hMinFeas : FeasibleAt net τMin) (hBar : FeasibleAt net τBar)
    (hStar : FeasibleAt net τStar)
    (hOpt : ∀ τ : ℝ, FeasibleAt net τ → totalDelay net τStar ≤ totalDelay net τ)
    (hMinLe : τMin ≤ τStar) :
    Tendsto (fun k ↦ repairedDelayApprox net k τMin τBar) atTop (𝓝 τStar) := by
  have hUni := isStrictUnimodalMinOn_totalDelay hMinFeas hBar hStar hOpt hMinLe
  simpa only [repairedDelayApprox_def, repairedDelayBracket_def] using
    Optimization.tendsto_midpoint_goldenSectionIter hUni

/-- Iteration count `⌈log_φ((τ_up - τ_min) / ε)⌉` guaranteeing bracket width at most `ε` under
golden-section search. -/
noncomputable def goldenSearchSteps (τMin τUp ε : ℝ) : ℕ :=
  Nat.ceil (Real.logb Real.goldenRatio ((τUp - τMin) / ε))

/-- Definitional unfolding of `goldenSearchSteps`. -/
theorem goldenSearchSteps_def (τMin τUp ε : ℝ) :
    goldenSearchSteps τMin τUp ε =
      Nat.ceil (Real.logb Real.goldenRatio ((τUp - τMin) / ε)) := by rfl

private lemma goldenRatio_inv_pow_mul_le {τMin τUp ε : ℝ} (hLe : τMin ≤ τUp) (hε : 0 < ε) :
    (Real.goldenRatio⁻¹) ^ goldenSearchSteps τMin τUp ε * (τUp - τMin) ≤ ε := by
  have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ_pos : 0 < Real.goldenRatio := zero_lt_one.trans hφ1
  rcases eq_or_lt_of_le (sub_nonneg.mpr hLe) with hw0 | hw_pos
  · rw [← hw0, mul_zero]; exact hε.le
  · set K := goldenSearchSteps τMin τUp ε
    have hlog_le : Real.logb Real.goldenRatio ((τUp - τMin) / ε) ≤ (K : ℝ) := Nat.le_ceil _
    have hrpow_le : (τUp - τMin) / ε ≤ Real.goldenRatio ^ K := by
      have h1 := (Real.rpow_le_rpow_left_iff hφ1).mpr hlog_le
      rwa [Real.rpow_logb hφ_pos hφ1.ne' (div_pos hw_pos hε), Real.rpow_natCast] at h1
    have hdiv_le : τUp - τMin ≤ Real.goldenRatio ^ K * ε := (div_le_iff₀ hε).mp hrpow_le
    rw [inv_pow]; exact (inv_mul_le_iff₀ (pow_pos hφ_pos K)).mpr (by linarith)

/-- After `K = goldenSearchSteps τ_min (totalDelay net τ̄) ε` iterations (for any `0 < ε`), the
repaired golden-section bracket has width at most `ε`, its upper endpoint is within `ε` of `τ*`,
and `repairedDelayApprox` is within `ε / 2` (hence within `ε`) of `τ*`. -/
theorem repairedDelayApprox_converges_in_goldenSearchSteps {N : ℕ} {net : WflNetwork N}
    [IsWellPosed net] {τMin τBar τStar ε : ℝ}
    (hMinFeas : FeasibleAt net τMin) (hBar : FeasibleAt net τBar)
    (hStar : FeasibleAt net τStar)
    (hOpt : ∀ τ : ℝ, FeasibleAt net τ → totalDelay net τStar ≤ totalDelay net τ)
    (hMinLe : τMin ≤ τStar) (hε : 0 < ε) :
    let K := goldenSearchSteps τMin (totalDelay net τBar) ε
    (repairedDelayBracket net K τMin τBar).2 - (repairedDelayBracket net K τMin τBar).1 ≤ ε ∧
      |(repairedDelayBracket net K τMin τBar).2 - τStar| ≤ ε ∧
      |repairedDelayApprox net K τMin τBar - τStar| ≤ ε / 2 ∧
      |repairedDelayApprox net K τMin τBar - τStar| ≤ ε := by
  intro K
  have hUni := isStrictUnimodalMinOn_totalDelay hMinFeas hBar hStar hOpt hMinLe
  have hWidth_le := goldenRatio_inv_pow_mul_le hUni.le hε
  have hw : (repairedDelayBracket net K τMin τBar).2 -
      (repairedDelayBracket net K τMin τBar).1 ≤ ε := by
    rw [repairedDelayBracket_def, Optimization.goldenSectionIter_width]; exact hWidth_le
  have hSnd : |(repairedDelayBracket net K τMin τBar).2 - τStar| ≤ ε := by
    rw [repairedDelayBracket_def]
    exact (Optimization.abs_snd_goldenSectionIter_sub_le hUni K).trans hWidth_le
  have hMid : |repairedDelayApprox net K τMin τBar - τStar| ≤ ε / 2 :=
    abs_repairedDelayApprox_sub_le_of_tol hMinFeas hBar hStar hOpt hMinLe K
      (div_le_div_of_nonneg_right hWidth_le zero_le_two)
  exact ⟨hw, hSnd, hMid, hMid.trans (by linarith)⟩

/-- Complexity bound `O(N log_2((τ_up - τ_min) / ε))` for the repaired solver: when
`0 < ε ≤ τ_up - τ_min`, `K = goldenSearchSteps τ_min τ_up ε` satisfies
`K ≤ 2 log_2((τ_up - τ_min) / ε) + 1`, and the total number `2 N K` of closed-form Lambert-branch
evaluations across all `K` steps is at most `4 N log_2((τ_up - τ_min) / ε) + 2 N`. -/
theorem repairedDelaySolver_complexity_bound (N : ℕ) {τMin τUp ε : ℝ}
    (hε : 0 < ε) (hWidth : ε ≤ τUp - τMin) :
    let K := goldenSearchSteps τMin τUp ε
    (K : ℝ) ≤ 2 * Real.logb 2 ((τUp - τMin) / ε) + 1 ∧
      ((2 * N * K : ℕ) : ℝ) ≤ 4 * (N : ℝ) * Real.logb 2 ((τUp - τMin) / ε) + 2 * (N : ℝ) := by
  intro K
  have hφ_sq : (2 : ℝ) < Real.goldenRatio ^ 2 := by
    rw [Real.goldenRatio_sq]; linarith [Real.one_lt_goldenRatio]
  have hlogφ_gt : (1 / 2 : ℝ) < Real.logb 2 Real.goldenRatio := by
    have hlog_sq := Real.logb_lt_logb one_lt_two two_pos hφ_sq
    rw [Real.logb_self_eq_one one_lt_two, Real.logb_pow] at hlog_sq
    push_cast at hlog_sq; linarith
  have hrat_ge : 1 ≤ (τUp - τMin) / ε := (one_le_div hε).mpr hWidth
  have hlog2_nn : 0 ≤ Real.logb 2 ((τUp - τMin) / ε) := Real.logb_nonneg one_lt_two hrat_ge
  have hlogφ_le : Real.logb Real.goldenRatio ((τUp - τMin) / ε) ≤
      2 * Real.logb 2 ((τUp - τMin) / ε) := by
    have hchange : Real.logb Real.goldenRatio ((τUp - τMin) / ε) =
        Real.logb 2 ((τUp - τMin) / ε) / Real.logb 2 Real.goldenRatio := by
      simp only [Real.logb]
      field_simp [(Real.log_pos one_lt_two).ne', (Real.log_pos Real.one_lt_goldenRatio).ne']
    rw [hchange, div_le_iff₀ (by linarith)]; nlinarith
  have hK_lt : (K : ℝ) < Real.logb Real.goldenRatio ((τUp - τMin) / ε) + 1 :=
    Nat.ceil_lt_add_one (Real.logb_nonneg Real.one_lt_goldenRatio hrat_ge)
  have hK_le : (K : ℝ) ≤ 2 * Real.logb 2 ((τUp - τMin) / ε) + 1 := by linarith
  refine ⟨hK_le, ?_⟩
  push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) N]

end Papers.arxiv_2104_12005
