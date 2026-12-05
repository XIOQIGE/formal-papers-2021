module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick S. Hagan, Andrew Lesniewski,
   Georgios E. Skoufis, Diana E. Woodward, "Portfolio risk allocation through Shapley value",
   arXiv:2103.05453 (v1), https://arxiv.org/abs/2103.05453, DOI:
   https://doi.org/10.13140/RG.2.2.34681.80484. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05453.ShapleyFoundations
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import PaperLib.Statistics.Dependence.Correlation

import Mathlib.Data.Fin.Rev
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variance and Volatility Portfolio Risk Games

This module formalizes Section 3 (specifically Subsection 3.1) of Hagan, Lesniewski, Skoufis, and
Woodward, *Portfolio risk allocation through Shapley value* (`arXiv:2103.05453v1`), under standard
Lean axioms on top of `ProbabilityTheory.variance`, `ProbabilityTheory.covariance`,
`ProbabilityTheory.pearsonCorr`, and `GameTheory.Coalition.shapleyValue`:

1. **Coalition partial sums and the variance game**: `coalitionSum` (`X_S = ∑ j ∈ S, X_j`,
   Eq. 7) and `varianceGame` (`v(S) = Var[X_S; μ]`, Eq. 6), verifying `IsCoalitionalGame` and
   establishing the double-sum covariance expansion (`varianceGame_eq_sum_covariance`, Eq. 8).
2. **Set-theoretic covariance decomposition and marginal variance**: the inclusion–exclusion
   covariance identity `varianceGame_union_add_inter` (Eq. 9) and the
   single-player marginal variance formula `varianceGame_insert` (Eq. 10).
3. **Permutation reversal symmetry and closed-form Shapley value**: the order-reversing
   involution `π ↦ π.trans Fin.revPerm` exchanging `predCoalition` and `succCoalition`, yielding
   the closed-form Shapley allocation `shapleyValue_varianceGame` (`Sh_i(v) = cov[X_i, X; μ]`,
   Eq. 11), efficiency (`sum_shapleyValue_varianceGame`), and the uncorrelated
   diagonal reduction (`shapleyValue_varianceGame_of_pairwise_uncorrelated`).
4. **Volatility game and correlation approximation**: `volatilityGame` (`σ(S) = √Var[X_S; μ]`,
   Eq. 12), its coalitional-game and square properties, the correlation-based approximation
   `volatilityShapleyApprox` (`ρ(X_i, X) √Var[X_i; μ] = cov[X_i, X; μ] / √Var[X; μ]`, Eq. 13,
   unconditionally for square-integrable factors via covariance Cauchy–Schwarz
   in `volatilityShapleyApprox_eq_cov_div_std_of_memLp`), its exact efficiency
   (`sum_volatilityShapleyApprox`), and its direct bridge to `Sh_i(varianceGame X μ) / σ(𝒩)`
   (`volatilityShapleyApprox_eq_shapleyValue_varianceGame_div`, linking Eq. 5,
   Eq. 11, and `main.tex:395`).
5. **Conditional variance given the complement coalition**: `condVarGivenComplement`, the exact
   conditional-variance identity `condVar_eq_varianceGame_of_indepFun` (`main.tex:343-344`) when
   `X_S` and `X_{Sᶜ}` are independent, an independent `Bool × Bool` Rademacher non-vacuity witness
   (`condVar_eq_varianceGame_indep_rademacher_witness`), and a `Fin 2` Rademacher counterexample
   (`condVar_ne_varianceGame_correlated_counterexample`) for correlated `X_S` and `X_{Sᶜ}`.
-/

public section

namespace Papers.arxiv_2103_05453

open MeasureTheory
open scoped ProbabilityTheory

/-! ### 1. Coalition partial sums and the variance game -/

section VarianceGameDefs

/-- Aggregate random payoff `X_S(ω) = ∑ j ∈ S, X j ω` of a coalition `S : Finset ι` (Eq. 7,
`main.tex:349`). -/
@[expose] noncomputable def coalitionSum {ι Ω : Type*} (X : ι → Ω → ℝ) (S : Finset ι)
    (ω : Ω) : ℝ :=
  ∑ j ∈ S, X j ω

/-- Definitional unfolding of `coalitionSum`. -/
theorem coalitionSum_def {ι Ω : Type*} (X : ι → Ω → ℝ) (S : Finset ι) :
    coalitionSum X S = fun ω ↦ ∑ j ∈ S, X j ω := rfl

/-- Pointwise evaluation of `coalitionSum`. -/
@[simp, grind =]
theorem coalitionSum_apply {ι Ω : Type*} (X : ι → Ω → ℝ) (S : Finset ι) (ω : Ω) :
    coalitionSum X S ω = ∑ j ∈ S, X j ω := rfl

/-- The empty coalition has identically zero aggregate payoff. -/
@[simp]
theorem coalitionSum_empty {ι Ω : Type*} (X : ι → Ω → ℝ) :
    coalitionSum X ∅ = 0 := by
  ext ω
  simp

/-- Pointwise decomposition of `coalitionSum` under inserting a new player `i ∉ S`. -/
theorem coalitionSum_insert {ι Ω : Type*} [DecidableEq ι] (X : ι → Ω → ℝ) {i : ι}
    {S : Finset ι} (hi : i ∉ S) (ω : Ω) :
    coalitionSum X (insert i S) ω = X i ω + coalitionSum X S ω := by
  simp [Finset.sum_insert hi]

private lemma coalitionSum_eq_sum {ι Ω : Type*} (X : ι → Ω → ℝ) (S : Finset ι) :
    coalitionSum X S = ∑ j ∈ S, X j := by
  ext ω
  simp [Finset.sum_apply]

/-- Square-integrability (`MemLp · 2 μ`) of `coalitionSum X S` from square-integrability of the
constituent risk factors `X j` for `j ∈ S`. -/
theorem memLp_coalitionSum {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : ι → Ω → ℝ} {S : Finset ι} (hX : ∀ j ∈ S, MemLp (X j) 2 μ) :
    MemLp (coalitionSum X S) 2 μ :=
  MeasureTheory.memLp_finsetSum S hX

/-- Characteristic function `v(S) = Var[X_S; μ]` of the portfolio variance game (Eq. 6,
`main.tex:344`). -/
@[expose] noncomputable def varianceGame {ι Ω : Type*} {mΩ : MeasurableSpace Ω} (X : ι → Ω → ℝ)
    (μ : Measure Ω) (S : Finset ι) : ℝ :=
  Var[coalitionSum X S; μ]

/-- Definitional unfolding of `varianceGame`. -/
theorem varianceGame_def {ι Ω : Type*} {mΩ : MeasurableSpace Ω} (X : ι → Ω → ℝ)
    (μ : Measure Ω) :
    varianceGame X μ = fun S ↦ Var[coalitionSum X S; μ] := rfl

/-- Evaluation of `varianceGame` on a coalition `S`. -/
@[simp, grind =]
theorem varianceGame_apply {ι Ω : Type*} {mΩ : MeasurableSpace Ω} (X : ι → Ω → ℝ)
    (μ : Measure Ω) (S : Finset ι) :
    varianceGame X μ S = Var[coalitionSum X S; μ] := rfl

/-- The variance game satisfies `v(∅) = 0`, hence defines a valid coalitional game. -/
theorem isCoalitionalGame_varianceGame {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : ι → Ω → ℝ) (μ : Measure Ω) :
    IsCoalitionalGame (varianceGame X μ) := by
  rw [isCoalitionalGame_iff, varianceGame_apply, coalitionSum_empty,
    ProbabilityTheory.variance_zero]

/-- Double-sum covariance expansion of the variance game (Eq. 8, `main.tex:353`):
`v(S) = ∑ j ∈ S, ∑ k ∈ S, cov[X_j, X_k; μ]`. -/
theorem varianceGame_eq_sum_covariance {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ι → Ω → ℝ} {S : Finset ι}
    (hX : ∀ j ∈ S, MemLp (X j) 2 μ) :
    varianceGame X μ S = ∑ j ∈ S, ∑ k ∈ S, cov[X j, X k; μ] := by
  rw [varianceGame_apply, coalitionSum_def, ProbabilityTheory.variance_fun_sum' hX]

end VarianceGameDefs

/-! ### 2. Set-theoretic covariance decomposition and marginal variance -/

section VarianceDecomposition

private lemma coalitionSum_eq_sdiff_add_inter {ι Ω : Type*} [DecidableEq ι]
    (X : ι → Ω → ℝ) (S T : Finset ι) :
    coalitionSum X S = coalitionSum X (S \ T) + coalitionSum X (S ∩ T) := by
  ext ω
  simp only [coalitionSum_apply, Pi.add_apply]
  rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]

private lemma coalitionSum_union_eq_sdiff_add_inter {ι Ω : Type*} [DecidableEq ι]
    (X : ι → Ω → ℝ) (S T : Finset ι) :
    coalitionSum X (S ∪ T) =
      (coalitionSum X (S \ T) + coalitionSum X (T \ S)) + coalitionSum X (S ∩ T) := by
  ext ω
  simp only [coalitionSum_apply, Pi.add_apply]
  have hdisj1 : Disjoint (S \ T) (T \ S) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hdisj2 : Disjoint ((S \ T) ∪ (T \ S)) (S ∩ T) := by
    rw [Finset.disjoint_union_left]
    refine ⟨Finset.disjoint_sdiff_inter S T, ?_⟩
    rw [Finset.inter_comm]
    exact Finset.disjoint_sdiff_inter T S
  have hunion : ((S \ T) ∪ (T \ S)) ∪ (S ∩ T) = S ∪ T := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, hunion]

/-- Set-theoretic inclusion–exclusion covariance decomposition for the variance game (Eq. 9,
`main.tex:359`):
`v(S ∪ T) + v(S ∩ T) = v(S) + v(T) + 2 * cov[X_{S \ T}, X_{T \ S}; μ]`. -/
theorem varianceGame_union_add_inter {ι Ω : Type*} [DecidableEq ι] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ι → Ω → ℝ} {S T : Finset ι}
    (hX : ∀ j ∈ S ∪ T, MemLp (X j) 2 μ) :
    varianceGame X μ (S ∪ T) + varianceGame X μ (S ∩ T) =
      varianceGame X μ S + varianceGame X μ T +
        2 * cov[coalitionSum X (S \ T), coalitionSum X (T \ S); μ] := by
  have hST_diff : MemLp (coalitionSum X (S \ T)) 2 μ :=
    memLp_coalitionSum fun j hj ↦ hX j (Finset.mem_union_left _ (Finset.mem_sdiff.mp hj).1)
  have hTS_diff : MemLp (coalitionSum X (T \ S)) 2 μ :=
    memLp_coalitionSum fun j hj ↦ hX j (Finset.mem_union_right _ (Finset.mem_sdiff.mp hj).1)
  have hST_inter : MemLp (coalitionSum X (S ∩ T)) 2 μ :=
    memLp_coalitionSum fun j hj ↦ hX j (Finset.mem_union_left _ (Finset.mem_inter.mp hj).1)
  have hS_eq : Var[coalitionSum X S; μ] =
      Var[coalitionSum X (S \ T); μ] +
        2 * cov[coalitionSum X (S \ T), coalitionSum X (S ∩ T); μ] +
        Var[coalitionSum X (S ∩ T); μ] := by
    rw [coalitionSum_eq_sdiff_add_inter X S T,
      ProbabilityTheory.variance_add hST_diff hST_inter]
  have hT_eq : Var[coalitionSum X T; μ] =
      Var[coalitionSum X (T \ S); μ] +
        2 * cov[coalitionSum X (T \ S), coalitionSum X (S ∩ T); μ] +
        Var[coalitionSum X (S ∩ T); μ] := by
    rw [coalitionSum_eq_sdiff_add_inter X T S, Finset.inter_comm T S,
      ProbabilityTheory.variance_add hTS_diff hST_inter]
  have hU_eq : Var[coalitionSum X (S ∪ T); μ] =
      Var[coalitionSum X (S \ T); μ] +
        2 * cov[coalitionSum X (S \ T), coalitionSum X (T \ S); μ] +
        Var[coalitionSum X (T \ S); μ] +
        2 * (cov[coalitionSum X (S \ T), coalitionSum X (S ∩ T); μ] +
          cov[coalitionSum X (T \ S), coalitionSum X (S ∩ T); μ]) +
        Var[coalitionSum X (S ∩ T); μ] := by
    rw [coalitionSum_union_eq_sdiff_add_inter X S T,
      ProbabilityTheory.variance_add (hST_diff.add hTS_diff) hST_inter,
      ProbabilityTheory.variance_add hST_diff hTS_diff,
      ProbabilityTheory.covariance_add_left hST_diff hTS_diff hST_inter]
  simp only [varianceGame_apply]
  linarith

/-- Double-sum covariance form of the inclusion–exclusion decomposition (Eq. 9,
`main.tex:358`). -/
theorem varianceGame_union_add_inter_eq_sum {ι Ω : Type*} [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {X : ι → Ω → ℝ}
    {S T : Finset ι} (hX : ∀ j ∈ S ∪ T, MemLp (X j) 2 μ) :
    varianceGame X μ (S ∪ T) + varianceGame X μ (S ∩ T) =
      varianceGame X μ S + varianceGame X μ T +
        2 * ∑ j ∈ S \ T, ∑ k ∈ T \ S, cov[X j, X k; μ] := by
  have hST_diff : ∀ j ∈ S \ T, MemLp (X j) 2 μ :=
    fun j hj ↦ hX j (Finset.mem_union_left _ (Finset.mem_sdiff.mp hj).1)
  have hTS_diff : ∀ j ∈ T \ S, MemLp (X j) 2 μ :=
    fun j hj ↦ hX j (Finset.mem_union_right _ (Finset.mem_sdiff.mp hj).1)
  rw [varianceGame_union_add_inter hX, coalitionSum_def, coalitionSum_def,
    ProbabilityTheory.covariance_fun_sum_fun_sum' hST_diff hTS_diff]

/-- Marginal variance formula upon inserting a player `i ∉ S` (Eq. 10, `main.tex:366`):
`v(S ∪ {i}) = v(S) + Var[X_i; μ] + 2 * cov[X_i, X_S; μ]`. -/
theorem varianceGame_insert {ι Ω : Type*} [DecidableEq ι] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ι → Ω → ℝ} {i : ι} {S : Finset ι}
    (hi : i ∉ S) (hXi : MemLp (X i) 2 μ) (hXS : ∀ j ∈ S, MemLp (X j) 2 μ) :
    varianceGame X μ (insert i S) =
      varianceGame X μ S + Var[X i; μ] + 2 * cov[X i, coalitionSum X S; μ] := by
  have hins : coalitionSum X (insert i S) = X i + coalitionSum X S := by
    ext ω
    exact coalitionSum_insert X hi ω
  rw [varianceGame_apply, varianceGame_apply, hins,
    ProbabilityTheory.variance_add hXi (memLp_coalitionSum hXS)]
  ring

end VarianceDecomposition

/-! ### 3. Permutation reversal symmetry and variance-game Shapley value -/

section VarianceShapley

/-- Reversing the rank order of a permutation `π : Equiv.Perm (Fin n)` via `π.trans Fin.revPerm`
exchanges the predecessor coalition `predCoalition π i` and the successor coalition
`succCoalition π i`. -/
theorem predCoalition_trans_revPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    predCoalition (π.trans Fin.revPerm) i = succCoalition π i := by
  ext j
  simp only [mem_predCoalition, mem_succCoalition, Equiv.trans_apply, Fin.revPerm_apply,
    Fin.rev_lt_rev]

private lemma revPerm_trans_involutive (n : ℕ) :
    Function.Involutive (fun π : Equiv.Perm (Fin n) ↦ π.trans Fin.revPerm) := by
  intro π
  ext j
  simp

/-- Permutation reversal symmetry of predecessor and successor covariances (`main.tex:371-372`):
`∑ π, cov[X_i, X_{S^i_π}; μ] = ∑ π, cov[X_i, X_{\overline{S}^i_π}; μ]`. -/
theorem sum_perm_covariance_predCoalition_eq_succCoalition {n : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (X : Fin n → Ω → ℝ) (μ : Measure Ω) (i : Fin n) :
    ∑ π : Equiv.Perm (Fin n), cov[X i, coalitionSum X (predCoalition π i); μ] =
      ∑ π : Equiv.Perm (Fin n), cov[X i, coalitionSum X (succCoalition π i); μ] := by
  refine Finset.sum_bijective (fun π : Equiv.Perm (Fin n) ↦ π.trans Fin.revPerm)
    (revPerm_trans_involutive n).bijective (fun _ ↦ by simp) fun π _ ↦ ?_
  have hinv : (π.trans Fin.revPerm).trans Fin.revPerm = π := revPerm_trans_involutive n π
  rw [← predCoalition_trans_revPerm (π.trans Fin.revPerm) i, hinv]

/-- Partition of the grand-coalition payoff `X_𝒩(ω)` into player `i`, its predecessors
`predCoalition π i`, and its successors `succCoalition π i` under any permutation `π`. -/
theorem coalitionSum_univ_eq_add_pred_succ {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ)
    (π : Equiv.Perm (Fin n)) (i : Fin n) (ω : Ω) :
    X i ω + coalitionSum X (predCoalition π i) ω + coalitionSum X (succCoalition π i) ω =
      coalitionSum X Finset.univ ω := by
  have hdisj : Disjoint (predCoalition π i) (succCoalition π i) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 : π j < π i := (mem_predCoalition π i j).mp hj1
    have h2 : π i < π j := (mem_succCoalition π i j).mp hj2
    exact lt_asymm h1 h2
  simp only [coalitionSum_apply]
  rw [add_assoc, ← Finset.sum_union hdisj, predCoalition_union_succCoalition,
    Finset.add_sum_erase Finset.univ (fun j ↦ X j ω) (Finset.mem_univ i)]

/-- Closed-form Shapley value of the variance game on `Fin n` (Eq. 11,
`main.tex:386`): `Sh_i(v) = cov[X_i, X; μ]`. -/
theorem shapleyValue_varianceGame_fin {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (X : Fin n → Ω → ℝ) (hX : ∀ j, MemLp (X j) 2 μ)
    (i : Fin n) :
    GameTheory.Coalition.shapleyValue (varianceGame X μ) i =
      cov[X i, coalitionSum X Finset.univ; μ] := by
  have h_marg :
      ∑ π : Equiv.Perm (Fin n),
        (varianceGame X μ (insert i (predCoalition π i)) -
          varianceGame X μ (predCoalition π i)) =
      ∑ π : Equiv.Perm (Fin n),
        (Var[X i; μ] + 2 * cov[X i, coalitionSum X (predCoalition π i); μ]) := by
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have hi : i ∉ predCoalition π i :=
      fun h ↦ (Finset.mem_erase.mp (predCoalition_subset_erase π i h)).1 rfl
    rw [varianceGame_insert hi (hX i) (fun j _ ↦ hX j)]
    ring
  have h_split :
      (∑ π : Equiv.Perm (Fin n),
        (Var[X i; μ] + 2 * cov[X i, coalitionSum X (predCoalition π i); μ])) =
      (∑ _π : Equiv.Perm (Fin n), Var[X i; μ]) +
        (∑ π : Equiv.Perm (Fin n), cov[X i, coalitionSum X (predCoalition π i); μ]) +
        (∑ π : Equiv.Perm (Fin n), cov[X i, coalitionSum X (succCoalition π i); μ]) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, two_mul, add_assoc,
      sum_perm_covariance_predCoalition_eq_succCoalition]
  have h_recomb :
      (∑ _π : Equiv.Perm (Fin n), Var[X i; μ]) +
        (∑ π : Equiv.Perm (Fin n), cov[X i, coalitionSum X (predCoalition π i); μ]) +
        (∑ π : Equiv.Perm (Fin n), cov[X i, coalitionSum X (succCoalition π i); μ]) =
      ∑ _π : Equiv.Perm (Fin n), cov[X i, coalitionSum X Finset.univ; μ] := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have hPred : MemLp (coalitionSum X (predCoalition π i)) 2 μ :=
      memLp_coalitionSum fun j _ ↦ hX j
    have hSucc : MemLp (coalitionSum X (succCoalition π i)) 2 μ :=
      memLp_coalitionSum fun j _ ↦ hX j
    have hpart :
        X i + coalitionSum X (predCoalition π i) + coalitionSum X (succCoalition π i) =
          coalitionSum X Finset.univ := by
      ext ω
      exact coalitionSum_univ_eq_add_pred_succ X π i ω
    rw [← ProbabilityTheory.covariance_self (hX i).aemeasurable,
      ← ProbabilityTheory.covariance_add_right (hX i) (hX i) hPred,
      ← ProbabilityTheory.covariance_add_right (hX i) ((hX i).add hPred) hSucc, hpart]
  rw [shapleyValue_eq_perm_sum, h_marg, h_split, h_recomb, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

/-- Closed-form Shapley value of the variance game for any finite player type `ι` (Eq. 11,
`main.tex:386`): `Sh_i(v) = cov[X_i, X; μ]`. -/
theorem shapleyValue_varianceGame {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (X : ι → Ω → ℝ)
    (hX : ∀ j, MemLp (X j) 2 μ) (i : ι) :
    GameTheory.Coalition.shapleyValue (varianceGame X μ) i =
      cov[X i, coalitionSum X Finset.univ; μ] := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hgame :
      (fun S : Finset (Fin (Fintype.card ι)) ↦ varianceGame X μ (S.map e.toEmbedding)) =
        varianceGame (fun k ↦ X (e k)) μ := by
    ext S
    simp only [varianceGame_apply]
    congr 1
    ext ω
    simp [Finset.sum_map]
  have huniv :
      coalitionSum (fun k ↦ X (e k)) Finset.univ = coalitionSum X Finset.univ := by
    ext ω
    simp only [coalitionSum_apply]
    exact Equiv.sum_comp e (fun j ↦ X j ω)
  have hcomp := GameTheory.Coalition.shapleyValue_comp_equiv e (varianceGame X μ) (e.symm i)
  rw [Equiv.apply_symm_apply, hgame] at hcomp
  rw [← hcomp, shapleyValue_varianceGame_fin (fun k ↦ X (e k)) (fun k ↦ hX (e k)) (e.symm i),
    Equiv.apply_symm_apply, huniv]

/-- Efficiency of the variance-game Shapley allocation: the Shapley values sum to the total
portfolio variance `Var[X; μ]`. -/
theorem sum_shapleyValue_varianceGame {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} (X : ι → Ω → ℝ) (μ : Measure Ω) :
    ∑ i : ι, GameTheory.Coalition.shapleyValue (varianceGame X μ) i =
      Var[coalitionSum X Finset.univ; μ] := by
  rw [sum_shapleyValue_of_isCoalitionalGame (isCoalitionalGame_varianceGame X μ),
    varianceGame_apply]

/-- Uncorrelated reduction of the variance-game Shapley allocation: if `X_i` has zero covariance
with every `X_j` for `j ≠ i`, then `Sh_i(v) = Var[X_i; μ]`. -/
theorem shapleyValue_varianceGame_of_pairwise_uncorrelated {ι Ω : Type*} [Fintype ι]
    [DecidableEq ι] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (X : ι → Ω → ℝ) (hX : ∀ j, MemLp (X j) 2 μ) {i : ι}
    (huncorr : ∀ j ≠ i, cov[X i, X j; μ] = 0) :
    GameTheory.Coalition.shapleyValue (varianceGame X μ) i = Var[X i; μ] := by
  rw [shapleyValue_varianceGame X hX i, coalitionSum_def,
    ProbabilityTheory.covariance_fun_sum_right hX (hX i)]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ huncorr j hji) (fun hi ↦ (hi (Finset.mem_univ i)).elim),
    ProbabilityTheory.covariance_self (hX i).aemeasurable]

end VarianceShapley

/-! ### 4. Volatility game and correlation approximation -/

section VolatilityGame

/-- Characteristic function `σ(S) = √Var[X_S; μ]` of the portfolio volatility game (Eq. 12,
`main.tex:391`). -/
@[expose] noncomputable def volatilityGame {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : ι → Ω → ℝ) (μ : Measure Ω) (S : Finset ι) : ℝ :=
  √(varianceGame X μ S)

/-- Definitional unfolding of `volatilityGame`. -/
theorem volatilityGame_def {ι Ω : Type*} {mΩ : MeasurableSpace Ω} (X : ι → Ω → ℝ)
    (μ : Measure Ω) :
    volatilityGame X μ = fun S ↦ √(varianceGame X μ S) := rfl

/-- Evaluation of `volatilityGame` on a coalition `S`. -/
@[simp, grind =]
theorem volatilityGame_apply {ι Ω : Type*} {mΩ : MeasurableSpace Ω} (X : ι → Ω → ℝ)
    (μ : Measure Ω) (S : Finset ι) :
    volatilityGame X μ S = √(varianceGame X μ S) := rfl

/-- The volatility game satisfies `σ(∅) = 0`, hence defines a valid coalitional game. -/
theorem isCoalitionalGame_volatilityGame {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : ι → Ω → ℝ) (μ : Measure Ω) :
    IsCoalitionalGame (volatilityGame X μ) := by
  rw [isCoalitionalGame_iff, volatilityGame_apply,
    (isCoalitionalGame_iff _).mp (isCoalitionalGame_varianceGame X μ), Real.sqrt_zero]

/-- Squaring the volatility characteristic function recovers the variance characteristic function
`σ(S)^2 = v(S)`. -/
theorem volatilityGame_sq {ι Ω : Type*} {mΩ : MeasurableSpace Ω} (X : ι → Ω → ℝ)
    (μ : Measure Ω) (S : Finset ι) :
    volatilityGame X μ S ^ 2 = varianceGame X μ S := by
  rw [volatilityGame_apply, varianceGame_apply,
    Real.sq_sqrt (ProbabilityTheory.variance_nonneg _ μ)]

/-- Analytic correlation-based approximation `ρ(X_i, X) √Var[X_i; μ]` to the Shapley value of
the volatility game (Eq. 13, `main.tex:400`). -/
@[expose] noncomputable def volatilityShapleyApprox {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} (X : ι → Ω → ℝ) (μ : Measure Ω) (i : ι) : ℝ :=
  ProbabilityTheory.pearsonCorr (X i) (coalitionSum X Finset.univ) μ * √Var[X i; μ]

/-- Definitional unfolding of `volatilityShapleyApprox`. -/
theorem volatilityShapleyApprox_def {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    (X : ι → Ω → ℝ) (μ : Measure Ω) :
    volatilityShapleyApprox X μ = fun i ↦
      ProbabilityTheory.pearsonCorr (X i) (coalitionSum X Finset.univ) μ * √Var[X i; μ] := rfl

/-- Evaluation of `volatilityShapleyApprox` for player `i`. -/
@[simp, grind =]
theorem volatilityShapleyApprox_apply {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    (X : ι → Ω → ℝ) (μ : Measure Ω) (i : ι) :
    volatilityShapleyApprox X μ i =
      ProbabilityTheory.pearsonCorr (X i) (coalitionSum X Finset.univ) μ * √Var[X i; μ] := rfl

/-- Equivalence between the correlation form `ρ(X_i, X) √Var[X_i; μ]` (Eq. 13)
and the covariance-to-volatility ratio `cov[X_i, X; μ] / √Var[X; μ]` (`main.tex:395`) whenever
`Var[X_i; μ] > 0`. -/
theorem volatilityShapleyApprox_eq_cov_div_std {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    (X : ι → Ω → ℝ) (μ : Measure Ω) {i : ι} (hVar : 0 < Var[X i; μ]) :
    volatilityShapleyApprox X μ i =
      cov[X i, coalitionSum X Finset.univ; μ] / √Var[coalitionSum X Finset.univ; μ] := by
  have hsqrt_ne : √Var[X i; μ] ≠ 0 := Real.sqrt_ne_zero'.mpr hVar
  rw [volatilityShapleyApprox_apply, ProbabilityTheory.pearsonCorr_def]
  field_simp [hsqrt_ne]

/-- Equivalence between `volatilityShapleyApprox X μ i` (Eq. 13) and
`cov[X_i, X; μ] / √Var[X; μ]` (`main.tex:395`) for square-integrable risk factors under a finite
measure, without requiring `0 < Var[X_i; μ]`: when `Var[X_i; μ] = 0`, covariance Cauchy–Schwarz
forces `cov[X_i, X; μ] = 0`. -/
theorem volatilityShapleyApprox_eq_cov_div_std_of_memLp {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (X : ι → Ω → ℝ) {i : ι}
    (hXi : MemLp (X i) 2 μ) (hUniv : MemLp (coalitionSum X Finset.univ) 2 μ) :
    volatilityShapleyApprox X μ i =
      cov[X i, coalitionSum X Finset.univ; μ] / √Var[coalitionSum X Finset.univ; μ] := by
  rcases eq_or_lt_of_le (ProbabilityTheory.variance_nonneg (X i) μ) with hzero | hpos
  · have hcov_le := ProbabilityTheory.abs_covariance_le_sqrt_variance_mul hXi hUniv
    rw [← hzero, Real.sqrt_zero, zero_mul, abs_nonpos_iff] at hcov_le
    rw [volatilityShapleyApprox_apply, ← hzero, Real.sqrt_zero, mul_zero, hcov_le, zero_div]
  · exact volatilityShapleyApprox_eq_cov_div_std X μ hpos

/-- Exact efficiency of the correlation-based volatility Shapley approximation (`main.tex:395-400`):
for square-integrable risk factors with strictly positive total portfolio variance, the approximate
allocations sum identically to the total portfolio volatility `σ(𝒩) = √Var[X; μ]`. -/
theorem sum_volatilityShapleyApprox {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (X : ι → Ω → ℝ) (hX : ∀ j, MemLp (X j) 2 μ)
    (hTot : 0 < Var[coalitionSum X Finset.univ; μ]) :
    ∑ i : ι, volatilityShapleyApprox X μ i = volatilityGame X μ Finset.univ := by
  have hUniv : MemLp (coalitionSum X Finset.univ) 2 μ :=
    memLp_coalitionSum fun j _ ↦ hX j
  have hsum_cov :
      ∑ i : ι, cov[X i, coalitionSum X Finset.univ; μ] = Var[coalitionSum X Finset.univ; μ] := by
    rw [← ProbabilityTheory.covariance_sum_left hX hUniv, ← coalitionSum_eq_sum,
      ProbabilityTheory.covariance_self hUniv.aemeasurable]
  have hsqrt_tot_ne : √Var[coalitionSum X Finset.univ; μ] ≠ 0 :=
    Real.sqrt_ne_zero'.mpr hTot
  calc
    ∑ i : ι, volatilityShapleyApprox X μ i
        = ∑ i : ι,
            cov[X i, coalitionSum X Finset.univ; μ] / √Var[coalitionSum X Finset.univ; μ] :=
          Finset.sum_congr rfl fun i _ ↦
            volatilityShapleyApprox_eq_cov_div_std_of_memLp X (hX i) hUniv
    _ = (∑ i : ι, cov[X i, coalitionSum X Finset.univ; μ]) /
          √Var[coalitionSum X Finset.univ; μ] := (Finset.sum_div _ _ _).symm
    _ = Var[coalitionSum X Finset.univ; μ] / √Var[coalitionSum X Finset.univ; μ] := by
          rw [hsum_cov]
    _ = (√Var[coalitionSum X Finset.univ; μ] * √Var[coalitionSum X Finset.univ; μ]) /
          √Var[coalitionSum X Finset.univ; μ] := by
          rw [Real.mul_self_sqrt hTot.le]
    _ = volatilityGame X μ Finset.univ := by
          rw [mul_div_cancel_right₀ _ hsqrt_tot_ne, volatilityGame_apply, varianceGame_apply]

/-- Direct link between Eq. 5, Eq. 11, and
`main.tex:395`: for square-integrable risk factors under a finite measure `μ`, the correlation-based
volatility Shapley approximation `volatilityShapleyApprox X μ i` equals
`Sh_i(varianceGame X μ) / σ(𝒩)` (where `varianceGame X μ S = volatilityGame X μ S ^ 2` by
`volatilityGame_sq`). -/
theorem volatilityShapleyApprox_eq_shapleyValue_varianceGame_div {ι Ω : Type*} [Fintype ι]
    [DecidableEq ι] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (X : ι → Ω → ℝ) (hX : ∀ j, MemLp (X j) 2 μ) (i : ι) :
    volatilityShapleyApprox X μ i =
      GameTheory.Coalition.shapleyValue (varianceGame X μ) i /
        volatilityGame X μ Finset.univ := by
  rw [volatilityShapleyApprox_eq_cov_div_std_of_memLp X (hX i)
      (memLp_coalitionSum fun j _ ↦ hX j),
    shapleyValue_varianceGame X hX i, volatilityGame_apply, varianceGame_apply]

end VolatilityGame

/-! ### 5. Conditional variance given the complement coalition -/

section ConditionalVariance

/-- Expected conditional variance of the total portfolio payoff `X_𝒩` given the complement
coalition payoff `X_{Sᶜ}` (`main.tex:343`):
`∫ ω, (X_𝒩 ω - μ[X_𝒩 | σ(X_{Sᶜ})] ω) ^ 2 ∂μ`. -/
@[expose] noncomputable def condVarGivenComplement {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} (X : ι → Ω → ℝ) (μ : Measure Ω) (S : Finset ι) : ℝ :=
  ∫ ω, (coalitionSum X Finset.univ ω -
    μ[coalitionSum X Finset.univ |
      MeasurableSpace.comap (coalitionSum X Sᶜ) inferInstance] ω) ^ 2 ∂μ

/-- Definitional unfolding of `condVarGivenComplement`. -/
theorem condVarGivenComplement_def {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} (X : ι → Ω → ℝ) (μ : Measure Ω) :
    condVarGivenComplement X μ = fun S ↦ ∫ ω, (coalitionSum X Finset.univ ω -
      μ[coalitionSum X Finset.univ |
        MeasurableSpace.comap (coalitionSum X Sᶜ) inferInstance] ω) ^ 2 ∂μ := rfl

/-- Evaluation of `condVarGivenComplement` on a coalition `S`. -/
@[simp, grind =]
theorem condVarGivenComplement_apply {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} (X : ι → Ω → ℝ) (μ : Measure Ω) (S : Finset ι) :
    condVarGivenComplement X μ S = ∫ ω, (coalitionSum X Finset.univ ω -
      μ[coalitionSum X Finset.univ |
        MeasurableSpace.comap (coalitionSum X Sᶜ) inferInstance] ω) ^ 2 ∂μ := rfl

/-- Conditional variance identity (`main.tex:343-344`): under a probability measure `μ`, if
`X_S` and `X_{Sᶜ}` are measurable, square-integrable, and independent (`IndepFun`), then the
expected conditional variance given `X_{Sᶜ}` equals `varianceGame X μ S = Var[X_S; μ]`. -/
theorem condVar_eq_varianceGame_of_indepFun {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (S : Finset ι)
    (hSm : Measurable (coalitionSum X S)) (hScm : Measurable (coalitionSum X Sᶜ))
    (hSLp : MemLp (coalitionSum X S) 2 μ) (hScLp : MemLp (coalitionSum X Sᶜ) 2 μ)
    (hIndep : ProbabilityTheory.IndepFun (coalitionSum X S) (coalitionSum X Sᶜ) μ) :
    condVarGivenComplement X μ S = varianceGame X μ S := by
  let mS : MeasurableSpace Ω := MeasurableSpace.comap (coalitionSum X S) inferInstance
  let mSc : MeasurableSpace Ω := MeasurableSpace.comap (coalitionSum X Sᶜ) inferInstance
  have hmS_le : mS ≤ mΩ := hSm.comap_le
  have hmSc_le : mSc ≤ mΩ := hScm.comap_le
  have hS_sm : StronglyMeasurable[mS] (coalitionSum X S) :=
    (Measurable.of_comap_le le_rfl).stronglyMeasurable
  have hSc_sm : StronglyMeasurable[mSc] (coalitionSum X Sᶜ) :=
    (Measurable.of_comap_le le_rfl).stronglyMeasurable
  have hS_int : Integrable (coalitionSum X S) μ := hSLp.integrable one_le_two
  have hSc_int : Integrable (coalitionSum X Sᶜ) μ := hScLp.integrable one_le_two
  have huniv_eq : coalitionSum X Finset.univ = coalitionSum X S + coalitionSum X Sᶜ := by
    ext ω
    simp only [coalitionSum_apply, Pi.add_apply]
    exact (Finset.sum_add_sum_compl S (fun j ↦ X j ω)).symm
  have hindep_m : ProbabilityTheory.Indep mS mSc μ :=
    (ProbabilityTheory.IndepFun_iff_Indep (coalitionSum X S) (coalitionSum X Sᶜ) μ).mp hIndep
  have hce_S : μ[coalitionSum X S | mSc] =ᵐ[μ] fun _ ↦ ∫ ω, coalitionSum X S ω ∂μ :=
    MeasureTheory.condExp_indep_eq hmS_le hmSc_le hS_sm hindep_m
  have hce_Sc : μ[coalitionSum X Sᶜ | mSc] = coalitionSum X Sᶜ :=
    MeasureTheory.condExp_of_stronglyMeasurable hmSc_le hSc_sm hSc_int
  have hce_add :
      μ[coalitionSum X Finset.univ | mSc] =ᵐ[μ]
        μ[coalitionSum X S | mSc] + μ[coalitionSum X Sᶜ | mSc] := by
    rw [huniv_eq]
    exact MeasureTheory.condExp_add hS_int hSc_int mSc
  have hres_ae :
      (fun ω ↦ (coalitionSum X Finset.univ ω - μ[coalitionSum X Finset.univ | mSc] ω) ^ 2) =ᵐ[μ]
        fun ω ↦ (coalitionSum X S ω - ∫ ω', coalitionSum X S ω' ∂μ) ^ 2 := by
    filter_upwards [hce_add, hce_S] with ω hω_add hω_S
    have hω_univ : coalitionSum X Finset.univ ω =
        coalitionSum X S ω + coalitionSum X Sᶜ ω := congrFun huniv_eq ω
    have hω_Sc : μ[coalitionSum X Sᶜ | mSc] ω = coalitionSum X Sᶜ ω := congrFun hce_Sc ω
    rw [Pi.add_apply] at hω_add
    rw [hω_univ, hω_add, hω_S, hω_Sc]
    have halg :
        (coalitionSum X S ω + coalitionSum X Sᶜ ω -
          ((∫ ω', coalitionSum X S ω' ∂μ) + coalitionSum X Sᶜ ω)) ^ 2 =
        (coalitionSum X S ω - ∫ ω', coalitionSum X S ω' ∂μ) ^ 2 := by ring
    exact halg
  rw [condVarGivenComplement_apply]
  change (∫ ω, (coalitionSum X Finset.univ ω - μ[coalitionSum X Finset.univ | mSc] ω) ^ 2 ∂μ) =
    varianceGame X μ S
  rw [integral_congr_ae hres_ae, varianceGame_apply,
    ← ProbabilityTheory.variance_eq_integral hSm.aemeasurable]

/-- Non-vacuity witness for `condVar_eq_varianceGame_of_indepFun`: on `Bool × Bool` with product
measure `fairBoolMeasure.prod fairBoolMeasure`, the independent Rademacher factors
`X 0 p = rademacherBool p.1` and `X 1 p = rademacherBool p.2` with `S = {0}` satisfy all
hypotheses (`Measurable`, `MemLp`, `IndepFun`) and yield
`condVarGivenComplement X μ S = 1` and `varianceGame X μ S = 1`. -/
theorem condVar_eq_varianceGame_indep_rademacher_witness :
    let X : Fin 2 → Bool × Bool → ℝ :=
      fun j p ↦ if j = 0 then ProbabilityTheory.rademacherBool p.1
        else ProbabilityTheory.rademacherBool p.2
    let μ : Measure (Bool × Bool) :=
      ProbabilityTheory.fairBoolMeasure.prod ProbabilityTheory.fairBoolMeasure
    let S : Finset (Fin 2) := {0}
    Measurable (coalitionSum X S) ∧
      Measurable (coalitionSum X Sᶜ) ∧
      MemLp (coalitionSum X S) 2 μ ∧
      MemLp (coalitionSum X Sᶜ) 2 μ ∧
      ProbabilityTheory.IndepFun (coalitionSum X S) (coalitionSum X Sᶜ) μ ∧
      condVarGivenComplement X μ S = 1 ∧
      varianceGame X μ S = 1 := by
  dsimp only
  let X : Fin 2 → Bool × Bool → ℝ :=
    fun j p ↦ if j = 0 then ProbabilityTheory.rademacherBool p.1
      else ProbabilityTheory.rademacherBool p.2
  let μ : Measure (Bool × Bool) :=
    ProbabilityTheory.fairBoolMeasure.prod ProbabilityTheory.fairBoolMeasure
  let S : Finset (Fin 2) := {0}
  have hcompl : Sᶜ = ({1} : Finset (Fin 2)) := by decide
  have hXS : coalitionSum X S = fun p : Bool × Bool ↦ ProbabilityTheory.rademacherBool p.1 := by
    ext p
    simp [S, coalitionSum_apply, X]
  have hXSc : coalitionSum X Sᶜ = fun p : Bool × Bool ↦ ProbabilityTheory.rademacherBool p.2 := by
    ext p
    simp [hcompl, coalitionSum_apply, X]
  have hSm : Measurable (coalitionSum X S) := measurable_of_countable _
  have hScm : Measurable (coalitionSum X Sᶜ) := measurable_of_countable _
  have hmap_fst : μ.map Prod.fst = ProbabilityTheory.fairBoolMeasure := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hSLp : MemLp (coalitionSum X S) 2 μ := by
    rw [hXS]
    refine (MeasureTheory.memLp_map_measure_iff
      (measurable_of_countable ProbabilityTheory.rademacherBool).aestronglyMeasurable
      measurable_fst.aemeasurable).mp ?_
    rw [hmap_fst]
    exact ProbabilityTheory.memLp_rademacherBool
  have hmap_snd : μ.map Prod.snd = ProbabilityTheory.fairBoolMeasure := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hScLp : MemLp (coalitionSum X Sᶜ) 2 μ := by
    rw [hXSc]
    refine (MeasureTheory.memLp_map_measure_iff
      (measurable_of_countable ProbabilityTheory.rademacherBool).aestronglyMeasurable
      measurable_snd.aemeasurable).mp ?_
    rw [hmap_snd]
    exact ProbabilityTheory.memLp_rademacherBool
  have hIndep : ProbabilityTheory.IndepFun (coalitionSum X S) (coalitionSum X Sᶜ) μ := by
    rw [hXS, hXSc]
    exact ProbabilityTheory.indepFun_prod
      (measurable_of_countable ProbabilityTheory.rademacherBool)
      (measurable_of_countable ProbabilityTheory.rademacherBool)
  have hvar : varianceGame X μ S = 1 := by
    rw [varianceGame_apply, hXS]
    change Var[ProbabilityTheory.rademacherBool ∘ Prod.fst; μ] = 1
    rw [← ProbabilityTheory.variance_map
      (measurable_of_countable ProbabilityTheory.rademacherBool).aemeasurable
      measurable_fst.aemeasurable, hmap_fst]
    exact ProbabilityTheory.variance_rademacherBool
  have hcond : condVarGivenComplement X μ S = 1 :=
    (condVar_eq_varianceGame_of_indepFun X S hSm hScm hSLp hScLp hIndep).trans hvar
  exact ⟨hSm, hScm, hSLp, hScLp, hIndep, hcond, hvar⟩

/-- Counterexample to the unconditional identity `v(S) = Var(X | X_{Sᶜ}) = Var(X_S)` in
`main.tex:343-344` for correlated risk factors: on `Bool` equipped with `fairBoolMeasure`, two
identical Rademacher variables `X 0 = X 1 = rademacherBool` are square-integrable and satisfy
`varianceGame X μ {0} = 1`, whereas `X_univ = 2 * X_1` is `σ(X_{Sᶜ})`-measurable so
`condVarGivenComplement X μ {0} = 0 ≠ 1`. -/
theorem condVar_ne_varianceGame_correlated_counterexample :
    let X : Fin 2 → Bool → ℝ := fun _ ↦ ProbabilityTheory.rademacherBool
    let μ : Measure Bool := ProbabilityTheory.fairBoolMeasure
    let S : Finset (Fin 2) := {0}
    (∀ j : Fin 2, MemLp (X j) 2 μ) ∧
      condVarGivenComplement X μ S = 0 ∧
      varianceGame X μ S = 1 ∧
      condVarGivenComplement X μ S ≠ varianceGame X μ S := by
  dsimp only
  let X : Fin 2 → Bool → ℝ := fun _ ↦ ProbabilityTheory.rademacherBool
  let μ : Measure Bool := ProbabilityTheory.fairBoolMeasure
  let S : Finset (Fin 2) := {0}
  have hMem : ∀ j : Fin 2, MemLp (X j) 2 μ := fun _ ↦ ProbabilityTheory.memLp_rademacherBool
  have hcompl : Sᶜ = ({1} : Finset (Fin 2)) := by decide
  have hXSc : coalitionSum X Sᶜ = ProbabilityTheory.rademacherBool := by
    ext b
    simp [S, hcompl, coalitionSum_apply, X]
  have huniv_eq : coalitionSum X Finset.univ = fun b ↦ (2 : ℝ) * coalitionSum X Sᶜ b := by
    ext b
    rw [coalitionSum_apply, Fin.sum_univ_two, hXSc]
    simp [X, two_mul]
  have huniv_int : Integrable (coalitionSum X Finset.univ) μ :=
    (memLp_coalitionSum fun j _ ↦ hMem j).integrable one_le_two
  have hce :
      μ[coalitionSum X Finset.univ |
        MeasurableSpace.comap (coalitionSum X Sᶜ) inferInstance] =
        coalitionSum X Finset.univ := by
    refine MeasureTheory.condExp_of_stronglyMeasurable
      (measurable_of_countable (coalitionSum X Sᶜ)).comap_le ?_ huniv_int
    have hSc_meas :
        Measurable[MeasurableSpace.comap (coalitionSum X Sᶜ) inferInstance]
          (coalitionSum X Sᶜ) := Measurable.of_comap_le le_rfl
    rw [huniv_eq]
    exact (hSc_meas.const_mul 2).stronglyMeasurable
  have hcond_zero : condVarGivenComplement X μ S = 0 := by
    rw [condVarGivenComplement_apply, hce]
    simp
  have hvar_one : varianceGame X μ S = 1 := by
    have hXS : coalitionSum X S = ProbabilityTheory.rademacherBool := by
      ext b
      simp [S, coalitionSum_apply, X]
    rw [varianceGame_apply, hXS]
    exact ProbabilityTheory.variance_rademacherBool
  refine ⟨hMem, hcond_zero, hvar_one, ?_⟩
  rw [hcond_zero, hvar_one]
  exact zero_ne_one

end ConditionalVariance

end Papers.arxiv_2103_05453
