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
public import Papers.arxiv_2111_07070.Model

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stationary Distribution, Reward, and Performance Potential

Formalization of Sections 3.2–3.4 of Jing-Yu Ma and Quan-Lin Li,
*Sensitivity-Based Optimization for Blockchain Selfish Mining*, `arXiv:2111.07070v1`:

1. **Stationary distribution and fundamental shift** (Section 3.2):
   - `Papers.arxiv_2111_07070.isUnit_ctmcFundamentalShift_generator`: invertibility of
     `ctmcFundamentalShift (generator P p)` for all `p ∈ [0, 1]`.
   - `Papers.arxiv_2111_07070.stationaryDist`: unique stationary probability distribution
     $\bm{\pi}^{(p)}$ on `OmegaState P.m`, together with `isProbDist_stationaryDist`,
     `stationaryDist_vecMul_generator`, `eq_stationaryDist_of_vecMul_eq_zero`,
     `stationaryDist_eq_ones_vecMul_inv`, strict global positivity `stationaryDist_pos_of_lt_one`
     for `p ∈ [0, 1)`, and root positivity `stationaryDist_rootState_pos` for all `p ∈ [0, 1]`.
2. **Block-upper-Hessenberg decomposition and Theorem 1** (Section 3.2, Eqs. (3)–(5)):
   - `Papers.arxiv_2111_07070.levelSlice`, `Papers.arxiv_2111_07070.blockGenerator`,
     `Papers.arxiv_2111_07070.isBlockUpperHessenberg_blockGenerator`,
     `Papers.arxiv_2111_07070.isUnit_neg_subBlock_blockGenerator`,
     `Papers.arxiv_2111_07070.stepBlockMatrix`,
     `Papers.arxiv_2111_07070.levelTransitionMatrix`, and the full stationary block factorization
     `Papers.arxiv_2111_07070.theorem1_stationary_block_factorization`.
3. **Reward function and long-run average profit** (Section 3.3, Eqs. (6)–(7)):
   - `Papers.arxiv_2111_07070.unitRewardVec`, `Papers.arxiv_2111_07070.rewardVec`,
     `Papers.arxiv_2111_07070.unitAvgProfit`, `Papers.arxiv_2111_07070.avgProfit`,
     `Papers.arxiv_2111_07070.avgProfit_eq_affine`,
     `Papers.arxiv_2111_07070.abs_cesaro_avgProfit_sub_le`, and
     `Papers.arxiv_2111_07070.tendsto_cesaro_avgProfit`.
4. **Performance potential and linearity in $R$** (Section 3.4, Eqs. (8)–(11)):
   - `Papers.arxiv_2111_07070.unitPerfPotential`, `Papers.arxiv_2111_07070.perfPotential`,
     `Papers.arxiv_2111_07070.isNormCTMCPoissonPotential_perfPotential`,
     `Papers.arxiv_2111_07070.eq_perfPotential_of_isNormCTMCPoissonPotential`,
     `Papers.arxiv_2111_07070.perfPotential_eq_rewardPerBlock_smul`, and
     `Papers.arxiv_2111_07070.exists_eq_rewardPerBlock_smul_add_const_of_isCTMCPoissonPotential`.

## Main declarations

* `Papers.arxiv_2111_07070.isUnit_ctmcFundamentalShift_generator`,
  `Papers.arxiv_2111_07070.stationaryDist`,
  `Papers.arxiv_2111_07070.isProbDist_stationaryDist`,
  `Papers.arxiv_2111_07070.stationaryDist_vecMul_generator`,
  `Papers.arxiv_2111_07070.eq_stationaryDist_of_vecMul_eq_zero`,
  `Papers.arxiv_2111_07070.stationaryDist_eq_ones_vecMul_inv`,
  `Papers.arxiv_2111_07070.stationaryDist_pos_of_lt_one`,
  `Papers.arxiv_2111_07070.stationaryDist_rootState_pos`.
* `Papers.arxiv_2111_07070.levelSlice`, `Papers.arxiv_2111_07070.blockGenerator`,
  `Papers.arxiv_2111_07070.isBlockUpperHessenberg_blockGenerator`,
  `Papers.arxiv_2111_07070.isUnit_neg_subBlock_blockGenerator`,
  `Papers.arxiv_2111_07070.stepBlockMatrix`,
  `Papers.arxiv_2111_07070.levelTransitionMatrix`,
  `Papers.arxiv_2111_07070.theorem1_stationary_block_factorization`,
  `Papers.arxiv_2111_07070.stationaryDist_levelSlice_eq`,
  `Papers.arxiv_2111_07070.stationaryDist_levelZero_boundary`.
* `Papers.arxiv_2111_07070.unitRewardVec`, `Papers.arxiv_2111_07070.rewardVec`,
  `Papers.arxiv_2111_07070.unitAvgProfit`, `Papers.arxiv_2111_07070.avgProfit`,
  `Papers.arxiv_2111_07070.avgProfit_eq_affine`,
  `Papers.arxiv_2111_07070.abs_cesaro_avgProfit_sub_le`,
  `Papers.arxiv_2111_07070.tendsto_cesaro_avgProfit`.
* `Papers.arxiv_2111_07070.unitPerfPotential`, `Papers.arxiv_2111_07070.perfPotential`,
  `Papers.arxiv_2111_07070.isNormCTMCPoissonPotential_perfPotential`,
  `Papers.arxiv_2111_07070.isNormCTMCPoissonPotential_unitPerfPotential`,
  `Papers.arxiv_2111_07070.eq_perfPotential_of_isNormCTMCPoissonPotential`,
  `Papers.arxiv_2111_07070.perfPotential_eq_rewardPerBlock_smul`,
  `Papers.arxiv_2111_07070.exists_eq_rewardPerBlock_smul_add_const_of_isCTMCPoissonPotential`.

## Source correspondence

* `LiQL-OptimizationBlockchain.tex` (`arXiv:2111.07070v1`):
  * Section 3.1–3.2 (The stationary probability vector), Eqs. (3)–(5) and Theorem 1:
    `isUnit_ctmcFundamentalShift_generator`, `stationaryDist`, `levelSlice`, `blockGenerator`,
    `isBlockUpperHessenberg_blockGenerator`, `isUnit_neg_subBlock_blockGenerator`,
    `stepBlockMatrix`, `levelTransitionMatrix`, and `theorem1_stationary_block_factorization`.
  * Section 3.3 (The reward function), Eqs. (6)–(7): `unitRewardVec`, `rewardVec`,
    `unitAvgProfit`, `avgProfit`, `abs_cesaro_avgProfit_sub_le`, and `tendsto_cesaro_avgProfit`.
  * Section 3.4 (The performance potential), Eqs. (8)–(11): `unitPerfPotential`,
    `perfPotential`, `perfPotential_eq_rewardPerBlock_smul`, and
    `exists_eq_rewardPerBlock_smul_add_const_of_isCTMCPoissonPotential`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2111_07070

/-! ### 1. Stationary distribution and fundamental shift -/

/-- For every threshold policy `p ∈ [0, 1]`, the rank-one shifted generator
`ctmcFundamentalShift (generator P p)` is invertible. -/
theorem isUnit_ctmcFundamentalShift_generator (P : SelfishMiningParams) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsUnit (ProbabilityTheory.ctmcFundamentalShift (generator P p)) := by
  have hQ : (generator P p).IsMarkovGenerator := isMarkovGenerator_generator P hp
  have hΛ : 0 < (generator P p).maxDepartureRate + 1 := by
    linarith [Matrix.maxDepartureRate_nonneg hQ.isMetzler (S := OmegaState P.m)]
  exact ProbabilityTheory.isUnit_ctmcFundamentalShift_of_isUnichain hΛ
    (isUnichain_uniformizedChain_generator P hp)

/-- Stationary probability distribution of the fork-attack continuous-time Markov chain under
blockchain-pegged policy `p` (extended by the Dirac distribution at `rootState P.m` outside
`[0, 1]`). -/
noncomputable def stationaryDist (P : SelfishMiningParams) (p : ℝ) : OmegaState P.m → ℝ :=
  if hp : p ∈ Set.Icc (0 : ℝ) 1 then
    (isUnichain_uniformizedChain_generator P hp).stationary
  else
    Pi.single (rootState P.m) (1 : ℝ)

/-- Definitional expansion of `stationaryDist`. -/
theorem stationaryDist_def (P : SelfishMiningParams) (p : ℝ) :
    stationaryDist P p =
      if hp : p ∈ Set.Icc (0 : ℝ) 1 then
        (isUnichain_uniformizedChain_generator P hp).stationary
      else
        Pi.single (rootState P.m) (1 : ℝ) :=
  rfl

/-- For every `p : ℝ`, `stationaryDist P p` is a probability distribution on `OmegaState P.m`. -/
theorem isProbDist_stationaryDist (P : SelfishMiningParams) (p : ℝ) :
    IsProbDist (stationaryDist P p) := by
  rw [stationaryDist_def]
  split_ifs with hp
  · exact (isUnichain_uniformizedChain_generator P hp).isProbDist_stationary
  · refine ⟨fun s ↦ ?_, ?_⟩
    · by_cases hs : s = rootState P.m <;> simp [hs]
    · simp

/-- For every `p ∈ [0, 1]`, `stationaryDist P p` satisfies the global balance equation
`stationaryDist P p ᵥ* generator P p = 0`. -/
theorem stationaryDist_vecMul_generator (P : SelfishMiningParams) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    stationaryDist P p ᵥ* generator P p = 0 := by
  rw [stationaryDist_def]
  split_ifs
  have hQ : (generator P p).IsMarkovGenerator := isMarkovGenerator_generator P hp
  have hΛ : (generator P p).maxDepartureRate + 1 ≠ 0 := by
    linarith [Matrix.maxDepartureRate_nonneg hQ.isMetzler (S := OmegaState P.m)]
  exact (Matrix.isStationaryMeasure_uniformizedChain_iff (generator P p) hΛ _).mp
    (isUnichain_uniformizedChain_generator P hp).isStationaryMeasure_stationary

/-- Uniqueness of the stationary probability distribution for `p ∈ [0, 1]`: any probability
distribution `π` satisfying `π ᵥ* generator P p = 0` coincides with `stationaryDist P p`. -/
theorem eq_stationaryDist_of_vecMul_eq_zero (P : SelfishMiningParams) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {π : OmegaState P.m → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : π ᵥ* generator P p = 0) :
    π = stationaryDist P p := by
  rw [stationaryDist_def]
  split_ifs
  have hQ : (generator P p).IsMarkovGenerator := isMarkovGenerator_generator P hp
  have hΛ : (generator P p).maxDepartureRate + 1 ≠ 0 := by
    linarith [Matrix.maxDepartureRate_nonneg hQ.isMetzler (S := OmegaState P.m)]
  have hstat := (Matrix.isStationaryMeasure_uniformizedChain_iff (generator P p) hΛ π).mpr hπ_stat
  exact (isUnichain_uniformizedChain_generator P hp).eq_stationary hπ_prob hstat

/-- Recovery of `stationaryDist P p` from the inverse of `ctmcFundamentalShift (generator P p)`
for `p ∈ [0, 1]`. -/
theorem stationaryDist_eq_ones_vecMul_inv (P : SelfishMiningParams) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    stationaryDist P p =
      (fun _ ↦ 1) ᵥ* (ProbabilityTheory.ctmcFundamentalShift (generator P p))⁻¹ :=
  ProbabilityTheory.stationary_eq_ones_vecMul_inv_ctmcFundamentalShift
    (isProbDist_stationaryDist P p) (stationaryDist_vecMul_generator P hp)
    (isUnit_ctmcFundamentalShift_generator P hp)

/-- For every `p ∈ [0, 1)`, `stationaryDist P p` is strictly positive at every state. -/
theorem stationaryDist_pos_of_lt_one (P : SelfishMiningParams) {p : ℝ}
    (hp : p ∈ Set.Ico (0 : ℝ) 1) (s : OmegaState P.m) :
    0 < stationaryDist P p s := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.le⟩
  exact (isMarkovGenerator_generator P hpIcc).pos_of_isStationary_isProbDist_of_isIrreducible
    (isIrreducible_offDiagPart_generator P hp) (isProbDist_stationaryDist P p)
    (stationaryDist_vecMul_generator P hpIcc) s

private lemma pow_apply_pos_mul {S : Type*} [Fintype S] [DecidableEq S]
    {A : Matrix S S ℝ} (hA : ∀ u v, 0 ≤ A u v) {k₁ k₂ : ℕ} {u v w : S}
    (h1 : 0 < (A ^ k₁) u v) (h2 : 0 < (A ^ k₂) v w) :
    0 < (A ^ (k₁ + k₂)) u w := by
  rw [pow_add, Matrix.mul_apply]
  exact Finset.sum_pos'
    (fun x _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hA k₁ u x) (Matrix.pow_apply_nonneg hA k₂ x w))
    ⟨v, Finset.mem_univ v, mul_pos h1 h2⟩

private lemma exists_pow_pos_to_partB_aux {m : ℕ} (A : Matrix (OmegaState m) (OmegaState m) ℝ)
    (hA : ∀ u v, 0 ≤ A u v)
    (hdown : ∀ u (h : inPartB u = false), 0 < A u (downStep u h)) :
    ∀ d : ℕ, ∀ s : OmegaState m, s.n2 + 2 - s.n1 = d →
      ∃ k : ℕ, ∃ t : OmegaState m, inPartB t = true ∧ 0 < (A ^ k) s t := by
  intro d
  induction d with
  | zero =>
    intro s hd
    have hle : s.n1 ≤ s.n2 + 2 := by
      have := s.hn2_lower
      omega
    have heq : s.n2 + 2 = s.n1 := by omega
    have hB : inPartB s = true := (inPartB_eq_true_iff s).mpr ⟨by omega, heq⟩
    exact ⟨0, s, hB, by simp⟩
  | succ d ih =>
    intro s hd
    have hlt : s.n1 < s.n2 + 2 := by omega
    have hnotB : inPartB s = false := by
      rw [Bool.eq_false_iff, ne_eq, inPartB_eq_true_iff]
      omega
    let s' := downStep s hnotB
    have hd' : s'.n2 + 2 - s'.n1 = d := by
      simp only [s', downStep_n1, downStep_n2]
      omega
    obtain ⟨k, t, htB, hk⟩ := ih s' hd'
    have h1 : 0 < (A ^ 1) s s' := by simpa using hdown s hnotB
    exact ⟨1 + k, t, htB, pow_apply_pos_mul hA h1 hk⟩

private lemma mem_closedClass_of_pow_pos {S : Type*} [Fintype S] [DecidableEq S]
    {U : Matrix S S ℝ} (hU : ∀ u v, 0 ≤ U u v) {C : Set S}
    (hclosed : ∀ x ∈ C, ∀ z ∉ C, U x z = 0) :
    ∀ n : ℕ, ∀ a b : S, a ∈ C → 0 < (U ^ n) a b → b ∈ C := by
  intro n
  induction n with
  | zero =>
    intro a b ha hpos
    by_cases hab : a = b
    · exact hab ▸ ha
    · simp [pow_zero, Matrix.one_apply_ne hab] at hpos
  | succ n ih =>
    intro a b ha hpos
    rw [pow_succ, Matrix.mul_apply] at hpos
    obtain ⟨c, -, hc_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    have hU_nonneg : 0 ≤ (U ^ n) a c := Matrix.pow_apply_nonneg hU n a c
    have hc_pos : 0 < (U ^ n) a c * U c b :=
      (mul_nonneg hU_nonneg (hU c b)).lt_of_ne' hc_ne
    have hac : 0 < (U ^ n) a c := pos_of_mul_pos_left hc_pos (hU c b)
    have hcb : 0 < U c b := pos_of_mul_pos_right hc_pos hU_nonneg
    have hc : c ∈ C := ih a c ha hac
    by_contra hb
    rw [hclosed c hc b hb] at hcb
    exact lt_irrefl 0 hcb

/-- For every `p ∈ [0, 1]` (including `p = 1`), the root state `(0, 0)` belongs to the unique
closed communicating class and thus has strictly positive stationary probability. -/
theorem stationaryDist_rootState_pos (P : SelfishMiningParams) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 < stationaryDist P p (rootState P.m) := by
  rw [stationaryDist_def]
  split_ifs
  have hQ : (generator P p).IsMarkovGenerator := isMarkovGenerator_generator P hp
  set Λ : ℝ := (generator P p).maxDepartureRate + 1
  have hΛpos : 0 < Λ := by
    linarith [Matrix.maxDepartureRate_nonneg hQ.isMetzler (S := OmegaState P.m)]
  let U : Matrix (OmegaState P.m) (OmegaState P.m) ℝ := (generator P p).uniformizedChain Λ
  have hU : U.IsUnichain := isUnichain_uniformizedChain_generator P hp
  rw [hU.stationary_pos_iff_mem_uniqueClosedClass (rootState P.m)]
  obtain ⟨⟨y, hy⟩, hclosed⟩ := hU.uniqueClosedClass_spec
  have hy_mem : y ∈ hU.uniqueClosedClass := by
    rw [hy]
    exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  have hdown : ∀ u (h : inPartB u = false), 0 < U u (downStep u h) := fun u h ↦ by
    have hne : u ≠ downStep u h := (downStep_ne_self u h).symm
    simp only [U, Matrix.uniformizedChain_of_ne _ _ hne, generator_apply_of_ne P p hne,
      offDiagRate_downStep]
    exact mul_pos (inv_pos.mpr hΛpos) P.lambda1_pos
  have hreset : ∀ u, inPartB u = true → 0 < U u (rootState P.m) := fun u h ↦ by
    have hne : u ≠ rootState P.m := ne_rootState_of_inPartB h
    have hnotA1 : inPartA1 P.m u = false := inPartA1_eq_false_of_inPartB u h
    simp only [U, Matrix.uniformizedChain_of_ne _ _ hne, generator_apply_of_ne P p hne,
      offDiagRate_rootState P p hne, hnotA1, Bool.false_eq_true, ↓reduceIte, h, Bool.or_true]
    exact mul_pos (inv_pos.mpr hΛpos) P.hmu
  obtain ⟨k, t, htB, hk⟩ :=
    exists_pow_pos_to_partB_aux U hU.isStochasticMatrix.nonneg hdown (y.n2 + 2 - y.n1) y rfl
  have h1 : 0 < (U ^ 1) t (rootState P.m) := by simpa using hreset t htB
  have hreach := pow_apply_pos_mul hU.isStochasticMatrix.nonneg hk h1
  exact mem_closedClass_of_pow_pos hU.isStochasticMatrix.nonneg hclosed (k + 1) y
    (rootState P.m) hy_mem hreach
where
  inPartA1_eq_false_of_inPartB (u : OmegaState P.m) (h : inPartB u = true) :
      inPartA1 P.m u = false := by
    cases hb : inPartA1 P.m u
    · rfl
    · exact absurd ⟨hb, h⟩ (not_inPartA1_and_inPartB u)

/-! ### 2. Block-upper-Hessenberg decomposition and stationary factorization -/

/-- Level-`k` slice restriction of a vector `v : OmegaState m → ℝ` to `OmegaLevel m k → ℝ`. -/
def levelSlice {m : ℕ} (v : OmegaState m → ℝ) (k : Fin (m + 3)) : OmegaLevel m k → ℝ :=
  fun i ↦ v i.1

/-- Definitional expansion of `levelSlice`. -/
theorem levelSlice_def {m : ℕ} (v : OmegaState m → ℝ) (k : Fin (m + 3)) :
    levelSlice v k = fun i : OmegaLevel m k ↦ v i.1 :=
  rfl

/-- Pointwise evaluation of `levelSlice`. -/
@[simp, grind =]
theorem levelSlice_apply {m : ℕ} (v : OmegaState m → ℝ) (k : Fin (m + 3))
    (i : OmegaLevel m k) :
    levelSlice v k i = v i.1 :=
  rfl

/-- Sigma-indexed block reindexing of `generator P p` across levels `k = 0, ..., m + 2`. -/
noncomputable def blockGenerator (P : SelfishMiningParams) (p : ℝ) :
    Matrix ((k : Fin (P.m + 3)) × OmegaLevel P.m k)
      ((k : Fin (P.m + 3)) × OmegaLevel P.m k) ℝ :=
  Matrix.reindex (omegaSigmaEquiv P.m) (omegaSigmaEquiv P.m) (generator P p)

/-- Definitional expansion of `blockGenerator`. -/
theorem blockGenerator_def (P : SelfishMiningParams) (p : ℝ) :
    blockGenerator P p =
      Matrix.reindex (omegaSigmaEquiv P.m) (omegaSigmaEquiv P.m) (generator P p) :=
  rfl

/-- Entrywise evaluation of `blockGenerator`. -/
@[simp, grind =]
theorem blockGenerator_apply (P : SelfishMiningParams) (p : ℝ)
    (x y : (k : Fin (P.m + 3)) × OmegaLevel P.m k) :
    blockGenerator P p x y = generator P p x.2.1 y.2.1 :=
  rfl

/-- The level-decomposed generator `blockGenerator P p` is block-upper-Hessenberg with level-`0`
resets. -/
theorem isBlockUpperHessenberg_blockGenerator (P : SelfishMiningParams) (p : ℝ) :
    ProbabilityTheory.IsBlockUpperHessenberg (blockGenerator P p) := by
  intro k j i i' hj0 hjk hjk1
  rw [blockGenerator_apply]
  have hne : i.1 ≠ i'.1 := fun h ↦ hjk (by rw [← i.2, ← i'.2, h])
  rw [generator_apply_of_ne P p hne, offDiagRate_def]
  have h1 : ¬ (i'.1.n1 = i.1.n1 + 1 ∧ i'.1.n2 = i.1.n2) := fun h ↦
    hjk1 (by rw [← i.2, ← i'.2, h.1])
  have h2 : ¬ (i'.1.n1 = i.1.n1 ∧ i'.1.n2 = i.1.n2 + 1) := fun h ↦
    hjk (by rw [← i.2, ← i'.2, h.1])
  have h3 : ¬ (i.1 ≠ rootState P.m ∧ i'.1 = rootState P.m) := fun h ↦
    hj0 (by rw [← i'.2, h.2, rootState_n1])
  simp [h1, h2, h3]

@[instance_reducible]
private noncomputable def omegaLevelLinearOrder (m : ℕ) (k : Fin (m + 3)) :
    LinearOrder (OmegaLevel m k) :=
  LinearOrder.lift' (fun s : OmegaLevel m k ↦ s.1.n2)
    fun a b h ↦ Subtype.ext (OmegaState.ext (a.2.trans b.2.symm) h)

/-- For every policy `p ∈ [0, 1]` and every positive level `k.succ`, the negated diagonal block
`-subBlock (blockGenerator P p) k.succ k.succ` is invertible. -/
theorem isUnit_neg_subBlock_blockGenerator (P : SelfishMiningParams) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : Fin (P.m + 2)) :
    IsUnit (-ProbabilityTheory.subBlock (blockGenerator P p) k.succ k.succ) := by
  let _ : LinearOrder (OmegaLevel P.m k.succ) := omegaLevelLinearOrder P.m k.succ
  set M : Matrix (OmegaLevel P.m k.succ) (OmegaLevel P.m k.succ) ℝ :=
    -ProbabilityTheory.subBlock (blockGenerator P p) k.succ k.succ
  have hTri : M.IsUpperTriangular := by
    intro i j hij
    have hn2 : j.1.n2 < i.1.n2 := hij
    have hne : i.1 ≠ j.1 := fun h ↦ Nat.lt_irrefl _ (h ▸ hn2)
    simp only [M, Matrix.neg_apply, ProbabilityTheory.subBlock_apply, blockGenerator_apply,
      generator_apply_of_ne P p hne, offDiagRate_def]
    have h1 : ¬ (j.1.n1 = i.1.n1 + 1 ∧ j.1.n2 = i.1.n2) := fun h ↦ by omega
    have h2 : ¬ (j.1.n1 = i.1.n1 ∧ j.1.n2 = i.1.n2 + 1) := fun h ↦ by omega
    have h3 : ¬ (i.1 ≠ rootState P.m ∧ j.1 = rootState P.m) := fun h ↦ by
      have hj0 : j.1.n1 = 0 := by rw [h.2, rootState_n1]
      have hjk : j.1.n1 = k.succ.val := j.2
      simp only [Fin.val_succ] at hjk
      omega
    simp [h1, h2, h3]
  have hdiag : ∀ i : OmegaLevel P.m k.succ, M.diag i ≠ 0 := by
    intro i
    have hpos : 0 < M.diag i := by
      simp only [M, Matrix.diag_apply, Matrix.neg_apply, ProbabilityTheory.subBlock_apply,
        blockGenerator_apply]
      cases hA1 : inPartA1 P.m i.1
      · cases hA2 : inPartA2 P.m i.1
        · cases hB : inPartB i.1
          · rcases lt_or_eq_of_le i.1.hn2_upper with hlt | heq
            · rw [generator_diag_of_competitive_of_lt P p hA1 hA2 hB hlt, neg_neg]
              exact add_pos P.lambda1_pos P.lambda2_pos
            · rw [generator_diag_of_competitive_of_eq P p hA1 hA2 hB heq, neg_neg]
              exact P.lambda1_pos
          · rcases lt_or_eq_of_le i.1.hn2_upper with hlt | heq
            · rw [generator_diag_of_inPartB_of_lt P p hB hlt, neg_neg]
              exact add_pos P.lambda2_pos P.hmu
            · rw [generator_diag_of_inPartB_of_eq P p hB heq, neg_neg]
              exact P.hmu
        · rw [generator_diag_of_inPartA2 P p hA2, neg_neg]
          exact add_pos P.lambda1_pos P.hmu
      · rw [generator_diag_of_inPartA1 P p hA1, neg_neg]
        have h1 : 0 < P.lambda1 := P.lambda1_pos
        have h2 : 0 ≤ (1 - p) * P.lambda2 := mul_nonneg (sub_nonneg.mpr hp.2) P.lambda2_pos.le
        have h3 : 0 ≤ P.mu * p := mul_nonneg P.hmu.le hp.1
        linarith
    exact hpos.ne'
  rw [Matrix.isUnit_iff_isUnit_det]
  exact Ne.isUnit (hTri.det_ne_zero_iff.mpr hdiag)

/-- One-step block transition matrix `B_k * (-Q_{k+1, k+1})⁻¹` from level `k` to level `k + 1`. -/
noncomputable def stepBlockMatrix (P : SelfishMiningParams) (p : ℝ) (k : Fin (P.m + 2)) :
    Matrix (OmegaLevel P.m k.castSucc) (OmegaLevel P.m k.succ) ℝ :=
  ProbabilityTheory.blockHessenbergStep (blockGenerator P p) k

/-- Definitional expansion of `stepBlockMatrix`. -/
theorem stepBlockMatrix_def (P : SelfishMiningParams) (p : ℝ) (k : Fin (P.m + 2)) :
    stepBlockMatrix P p k = ProbabilityTheory.blockHessenbergStep (blockGenerator P p) k :=
  rfl

/-- Cumulative level-transition product `∏_{l=1}^k D_l` from level `0` to level `k`, with
`levelTransitionMatrix P p 0 = 1`. -/
noncomputable def levelTransitionMatrix (P : SelfishMiningParams) (p : ℝ) :
    (k : Fin (P.m + 3)) → Matrix (OmegaLevel P.m 0) (OmegaLevel P.m k) ℝ :=
  Fin.induction 1 fun k prev ↦ prev * stepBlockMatrix P p k

/-- Base case `levelTransitionMatrix P p 0 = 1`. -/
@[simp]
theorem levelTransitionMatrix_zero (P : SelfishMiningParams) (p : ℝ) :
    levelTransitionMatrix P p 0 = 1 :=
  rfl

/-- Inductive step `levelTransitionMatrix P p k.succ = levelTransitionMatrix P p k.castSucc *
stepBlockMatrix P p k`. -/
@[simp]
theorem levelTransitionMatrix_succ (P : SelfishMiningParams) (p : ℝ) (k : Fin (P.m + 2)) :
    levelTransitionMatrix P p k.succ =
      levelTransitionMatrix P p k.castSucc * stepBlockMatrix P p k :=
  Fin.induction_succ _ _ k

private lemma vecMul_generator_iff_blockGenerator (P : SelfishMiningParams) (p : ℝ)
    (π : OmegaState P.m → ℝ) :
    π ᵥ* generator P p = 0 ↔
      (fun x : (k : Fin (P.m + 3)) × OmegaLevel P.m k ↦ π x.2.1) ᵥ* blockGenerator P p = 0 := by
  let πBlk : ((k : Fin (P.m + 3)) × OmegaLevel P.m k) → ℝ := fun x ↦ π x.2.1
  constructor
  · intro h
    ext ⟨j, i'⟩
    simp only [Matrix.vecMul, dotProduct, blockGenerator_apply, Pi.zero_apply]
    have hsum := Fintype.sum_equiv (omegaSigmaEquiv P.m).symm
      (fun x : (k : Fin (P.m + 3)) × OmegaLevel P.m k ↦ π x.2.1 * generator P p x.2.1 i'.1)
      (fun s : OmegaState P.m ↦ π s * generator P p s i'.1) (fun _ ↦ rfl)
    rw [hsum]
    exact congr_fun h i'.1
  · intro h
    ext t
    have hsum := Fintype.sum_equiv (omegaSigmaEquiv P.m)
      (fun s : OmegaState P.m ↦ π s * generator P p s t)
      (fun x : (k : Fin (P.m + 3)) × OmegaLevel P.m k ↦
        πBlk x * blockGenerator P p x (omegaSigmaEquiv P.m t))
      (fun _ ↦ rfl)
    change ∑ s : OmegaState P.m, π s * generator P p s t = 0
    rw [hsum]
    exact congr_fun h (omegaSigmaEquiv P.m t)

private lemma sum_omegaState_eq_sum_levelSlice {m : ℕ} (v : OmegaState m → ℝ) :
    ∑ s : OmegaState m, v s = ∑ k : Fin (m + 3), ∑ i : OmegaLevel m k, levelSlice v k i := by
  rw [Fintype.sum_equiv (omegaSigmaEquiv m) v (fun x ↦ v x.2.1) (fun _ ↦ rfl)]
  exact Fintype.sum_sigma (fun x : (k : Fin (m + 3)) × OmegaLevel m k ↦ v x.2.1)

private lemma sum_vecMul {ι m n : Type*} [Fintype m] (s : Finset ι)
    (v : m → ℝ) (A : ι → Matrix m n ℝ) :
    ∑ k ∈ s, v ᵥ* A k = v ᵥ* ∑ k ∈ s, A k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Matrix.vecMul_add]

private lemma sum_dotProduct {ι m : Type*} [Fintype m] (s : Finset ι)
    (v : m → ℝ) (w : ι → m → ℝ) :
    ∑ k ∈ s, v ⬝ᵥ w k = v ⬝ᵥ ∑ k ∈ s, w k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, dotProduct_add]

/-- Full block-upper-Hessenberg stationary factorization: for any `p ∈ [0, 1]`, a vector `π` is a
stationary probability distribution of `generator P p` if and only if each level slice `k`
satisfies `π_k = π_0 ᵥ* ∏_{l=1}^k D_l` and `π_0` solves the level-`0` reset and total-mass
linear system. -/
theorem theorem1_stationary_block_factorization (P : SelfishMiningParams) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (π : OmegaState P.m → ℝ) :
    (IsProbDist π ∧ π ᵥ* generator P p = 0) ↔
      (∀ k : Fin (P.m + 3),
        levelSlice π k = levelSlice π 0 ᵥ* levelTransitionMatrix P p k) ∧
      (levelSlice π 0 ᵥ*
          (∑ k : Fin (P.m + 3),
            levelTransitionMatrix P p k *
              ProbabilityTheory.subBlock (blockGenerator P p) k 0) = 0 ∧
        levelSlice π 0 ⬝ᵥ
          (∑ k : Fin (P.m + 3),
            levelTransitionMatrix P p k *ᵥ (fun _ ↦ (1 : ℝ))) = 1) := by
  have hsum_iff : (IsProbDist π ∧ π ᵥ* generator P p = 0) ↔
      (∑ s : OmegaState P.m, π s = 1 ∧ π ᵥ* generator P p = 0) := by
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.sum_eq_one, h2⟩, fun ⟨hsum, hstat⟩ ↦ ⟨?_, hstat⟩⟩
    have hleft : π ᵥ* ProbabilityTheory.ctmcFundamentalShift (generator P p) = fun _ ↦ 1 := by
      ext j
      have hj := congr_fun hstat j
      simp only [Matrix.vecMul, dotProduct, ProbabilityTheory.ctmcFundamentalShift_apply,
        mul_sub, mul_one, Finset.sum_sub_distrib, Pi.zero_apply] at hj ⊢
      rw [hj, hsum, sub_zero]
    have hUnit := isUnit_ctmcFundamentalShift_generator P hp
    have hmul : ProbabilityTheory.ctmcFundamentalShift (generator P p) *
        (ProbabilityTheory.ctmcFundamentalShift (generator P p))⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
    have hπ_eq : π = stationaryDist P p := by
      rw [stationaryDist_eq_ones_vecMul_inv P hp]
      calc π = π ᵥ* (1 : Matrix (OmegaState P.m) (OmegaState P.m) ℝ) := (Matrix.vecMul_one π).symm
        _ = π ᵥ* (ProbabilityTheory.ctmcFundamentalShift (generator P p) *
              (ProbabilityTheory.ctmcFundamentalShift (generator P p))⁻¹) := by rw [hmul]
        _ = (π ᵥ* ProbabilityTheory.ctmcFundamentalShift (generator P p)) ᵥ*
              (ProbabilityTheory.ctmcFundamentalShift (generator P p))⁻¹ :=
              (Matrix.vecMul_vecMul _ _ _).symm
        _ = (fun _ ↦ 1) ᵥ* (ProbabilityTheory.ctmcFundamentalShift (generator P p))⁻¹ := by
              rw [hleft]
    exact hπ_eq ▸ isProbDist_stationaryDist P p
  rw [hsum_iff, vecMul_generator_iff_blockGenerator]
  rw [ProbabilityTheory.vecMul_eq_zero_iff_blockHessenberg
    (isBlockUpperHessenberg_blockGenerator P p)
    (fun k ↦ isUnit_neg_subBlock_blockGenerator P hp k)]
  have hstep_iff :
      (∀ k : Fin (P.m + 2),
        levelSlice π k.succ = levelSlice π k.castSucc ᵥ* stepBlockMatrix P p k) ↔
      (∀ k : Fin (P.m + 3),
        levelSlice π k = levelSlice π 0 ᵥ* levelTransitionMatrix P p k) := by
    constructor
    · intro hstep k
      induction k using Fin.induction with
      | zero => simp
      | succ k ih =>
        rw [hstep k, ih, levelTransitionMatrix_succ, Matrix.vecMul_vecMul]
    · intro hprod k
      rw [hprod k.succ, levelTransitionMatrix_succ, ← Matrix.vecMul_vecMul, ← hprod k.castSucc]
  have hboundary_eq (hprod : ∀ k : Fin (P.m + 3),
      levelSlice π k = levelSlice π 0 ᵥ* levelTransitionMatrix P p k) :
      (∑ k : Fin (P.m + 3),
          (fun i : OmegaLevel P.m k ↦ π i.1) ᵥ*
            ProbabilityTheory.subBlock (blockGenerator P p) k 0 =
        levelSlice π 0 ᵥ*
          (∑ k : Fin (P.m + 3),
            levelTransitionMatrix P p k *
              ProbabilityTheory.subBlock (blockGenerator P p) k 0)) ∧
      (∑ s : OmegaState P.m, π s =
        levelSlice π 0 ⬝ᵥ
          (∑ k : Fin (P.m + 3),
            levelTransitionMatrix P p k *ᵥ (fun _ ↦ (1 : ℝ)))) := by
    refine ⟨?_, ?_⟩
    · rw [← sum_vecMul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change levelSlice π k ᵥ* ProbabilityTheory.subBlock (blockGenerator P p) k 0 = _
      rw [hprod k, Matrix.vecMul_vecMul]
    · rw [sum_omegaState_eq_sum_levelSlice π, ← sum_dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hdot : ∑ i : OmegaLevel P.m k, levelSlice π k i =
          levelSlice π k ⬝ᵥ (fun _ ↦ (1 : ℝ)) := by
        simp [dotProduct]
      rw [hdot, hprod k, Matrix.dotProduct_mulVec]
  constructor
  · rintro ⟨hsum, h0, hstep⟩
    have hprod := hstep_iff.mp hstep
    obtain ⟨hb0, hb1⟩ := hboundary_eq hprod
    exact ⟨hprod, hb0 ▸ h0, hb1 ▸ hsum⟩
  · rintro ⟨hprod, hb0, hb1⟩
    obtain ⟨hb0_eq, hb1_eq⟩ := hboundary_eq hprod
    exact ⟨hb1_eq.trans hb1, hb0_eq.trans hb0, hstep_iff.mpr hprod⟩

/-- Explicit block product formula `π_k = π_0 ᵥ* ∏_{l=1}^k D_l` for the stationary distribution
`stationaryDist P p` at every level `k` when `p ∈ [0, 1]`. -/
theorem stationaryDist_levelSlice_eq (P : SelfishMiningParams) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : Fin (P.m + 3)) :
    levelSlice (stationaryDist P p) k =
      levelSlice (stationaryDist P p) 0 ᵥ* levelTransitionMatrix P p k :=
  ((theorem1_stationary_block_factorization P hp (stationaryDist P p)).mp
    ⟨isProbDist_stationaryDist P p, stationaryDist_vecMul_generator P hp⟩).1 k

/-- Boundary linear equations satisfied by `levelSlice (stationaryDist P p) 0` for `p ∈ [0, 1]`. -/
theorem stationaryDist_levelZero_boundary (P : SelfishMiningParams) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    levelSlice (stationaryDist P p) 0 ᵥ*
        (∑ k : Fin (P.m + 3),
          levelTransitionMatrix P p k *
            ProbabilityTheory.subBlock (blockGenerator P p) k 0) = 0 ∧
      levelSlice (stationaryDist P p) 0 ⬝ᵥ
        (∑ k : Fin (P.m + 3),
          levelTransitionMatrix P p k *ᵥ (fun _ ↦ (1 : ℝ))) = 1 :=
  ((theorem1_stationary_block_factorization P hp (stationaryDist P p)).mp
    ⟨isProbDist_stationaryDist P p, stationaryDist_vecMul_generator P hp⟩).2

/-! ### 3. Reward function and long-run average profit -/

/-- Unit-reward rate vector `n₂ * μ * peggingProb P.m p s` per unit block reward `R`. -/
noncomputable def unitRewardVec (P : SelfishMiningParams) (p : ℝ) (s : OmegaState P.m) : ℝ :=
  (s.n2 : ℝ) * P.mu * peggingProb P.m p s

/-- Definitional expansion of `unitRewardVec`. -/
theorem unitRewardVec_def (P : SelfishMiningParams) (p : ℝ) :
    unitRewardVec P p = fun s : OmegaState P.m ↦ (s.n2 : ℝ) * P.mu * peggingProb P.m p s :=
  rfl

/-- Pointwise evaluation of `unitRewardVec`. -/
@[simp, grind =]
theorem unitRewardVec_apply (P : SelfishMiningParams) (p : ℝ) (s : OmegaState P.m) :
    unitRewardVec P p s = (s.n2 : ℝ) * P.mu * peggingProb P.m p s :=
  rfl

/-- Evaluation of `unitRewardVec` on Part A-1. -/
@[grind =]
theorem unitRewardVec_of_inPartA1 (P : SelfishMiningParams) (p : ℝ) {s : OmegaState P.m}
    (h : inPartA1 P.m s = true) :
    unitRewardVec P p s = (s.n2 : ℝ) * P.mu * p := by
  simp [unitRewardVec_apply, h]

/-- Evaluation of `unitRewardVec` on Part A-2. -/
@[grind =]
theorem unitRewardVec_of_inPartA2 (P : SelfishMiningParams) (p : ℝ) {s : OmegaState P.m}
    (h : inPartA2 P.m s = true) :
    unitRewardVec P p s = (P.m : ℝ) * P.mu := by
  have hn2 : s.n2 = P.m := ((inPartA2_eq_true_iff P.m s).mp h).2
  simp [unitRewardVec_apply, peggingProb_of_inPartA2 P.hm p h, hn2]

/-- Evaluation of `unitRewardVec` outside Part A-1 and Part A-2. -/
@[grind =]
theorem unitRewardVec_of_not_inPartA (P : SelfishMiningParams) (p : ℝ) {s : OmegaState P.m}
    (h1 : inPartA1 P.m s = false) (h2 : inPartA2 P.m s = false) :
    unitRewardVec P p s = 0 := by
  simp [unitRewardVec_apply, h1, h2]

/-- Net profit rate vector `f^(p)` of the dishonest mining pool across states in `OmegaState P.m`.
-/
noncomputable def rewardVec (P : SelfishMiningParams) (p : ℝ) (s : OmegaState P.m) : ℝ :=
  (s.n2 : ℝ) * P.rewardPerBlock * P.mu * peggingProb P.m p s - P.costRate

/-- Definitional expansion of `rewardVec`. -/
theorem rewardVec_def (P : SelfishMiningParams) (p : ℝ) :
    rewardVec P p =
      fun s : OmegaState P.m ↦
        (s.n2 : ℝ) * P.rewardPerBlock * P.mu * peggingProb P.m p s - P.costRate :=
  rfl

/-- Pointwise evaluation of `rewardVec`. -/
@[simp, grind =]
theorem rewardVec_apply (P : SelfishMiningParams) (p : ℝ) (s : OmegaState P.m) :
    rewardVec P p s =
      (s.n2 : ℝ) * P.rewardPerBlock * P.mu * peggingProb P.m p s - P.costRate :=
  rfl

/-- Exact affine decomposition of `rewardVec` in terms of the block reward `R = P.rewardPerBlock`
and total mining cost rate `C = P.costRate`. -/
theorem rewardVec_eq_affine (P : SelfishMiningParams) (p : ℝ) :
    rewardVec P p =
      P.rewardPerBlock • unitRewardVec P p - P.costRate • (1 : OmegaState P.m → ℝ) := by
  ext s
  simp only [rewardVec_apply, Pi.sub_apply, Pi.smul_apply, unitRewardVec_apply, Pi.one_apply,
    smul_eq_mul, mul_one]
  ring

/-- Three-branch piecewise evaluation of `rewardVec` across Part A-1, Part A-2, and the
competitive/honest-winning complement. -/
theorem rewardVec_eq_piecewise (P : SelfishMiningParams) (p : ℝ) (s : OmegaState P.m) :
    rewardVec P p s =
      if inPartA1 P.m s then
        (s.n2 : ℝ) * P.rewardPerBlock * P.mu * p - P.costRate
      else if inPartA2 P.m s then
        (P.m : ℝ) * P.rewardPerBlock * P.mu - P.costRate
      else
        -P.costRate := by
  rw [rewardVec_apply, peggingProb_def]
  split_ifs with h1 h2
  · rfl
  · have hn2 : s.n2 = P.m := ((inPartA2_eq_true_iff P.m s).mp h2).2
    rw [hn2, mul_one]
  · ring

/-- Evaluation of `rewardVec` on Part A-1. -/
@[grind =]
theorem rewardVec_of_inPartA1 (P : SelfishMiningParams) (p : ℝ) {s : OmegaState P.m}
    (h : inPartA1 P.m s = true) :
    rewardVec P p s = (s.n2 : ℝ) * P.rewardPerBlock * P.mu * p - P.costRate := by
  simp [rewardVec_apply, h]

/-- Evaluation of `rewardVec` on Part A-2. -/
@[grind =]
theorem rewardVec_of_inPartA2 (P : SelfishMiningParams) (p : ℝ) {s : OmegaState P.m}
    (h : inPartA2 P.m s = true) :
    rewardVec P p s = (P.m : ℝ) * P.rewardPerBlock * P.mu - P.costRate := by
  have hn2 : s.n2 = P.m := ((inPartA2_eq_true_iff P.m s).mp h).2
  simp [rewardVec_apply, peggingProb_of_inPartA2 P.hm p h, hn2]

/-- Evaluation of `rewardVec` outside Part A-1 and Part A-2. -/
@[grind =]
theorem rewardVec_of_not_inPartA (P : SelfishMiningParams) (p : ℝ) {s : OmegaState P.m}
    (h1 : inPartA1 P.m s = false) (h2 : inPartA2 P.m s = false) :
    rewardVec P p s = -P.costRate := by
  simp [rewardVec_apply, h1, h2]

/-- Long-run average unit-reward rate under policy `p`. -/
noncomputable def unitAvgProfit (P : SelfishMiningParams) (p : ℝ) : ℝ :=
  ProbabilityTheory.ctmcAvgReward (stationaryDist P p) (unitRewardVec P p)

/-- Definitional expansion of `unitAvgProfit`. -/
theorem unitAvgProfit_def (P : SelfishMiningParams) (p : ℝ) :
    unitAvgProfit P p =
      ProbabilityTheory.ctmcAvgReward (stationaryDist P p) (unitRewardVec P p) :=
  rfl

/-- Long-run average profit `η^p` of the dishonest mining pool under policy `p`. -/
noncomputable def avgProfit (P : SelfishMiningParams) (p : ℝ) : ℝ :=
  ProbabilityTheory.ctmcAvgReward (stationaryDist P p) (rewardVec P p)

/-- Definitional expansion of `avgProfit`. -/
theorem avgProfit_def (P : SelfishMiningParams) (p : ℝ) :
    avgProfit P p =
      ProbabilityTheory.ctmcAvgReward (stationaryDist P p) (rewardVec P p) :=
  rfl

/-- Exact affine dependence of `avgProfit P p` on the block reward `P.rewardPerBlock` and cost rate
`P.costRate`: `avgProfit P p = P.rewardPerBlock * unitAvgProfit P p - P.costRate`. -/
theorem avgProfit_eq_affine (P : SelfishMiningParams) (p : ℝ) :
    avgProfit P p = P.rewardPerBlock * unitAvgProfit P p - P.costRate := by
  rw [avgProfit_def, unitAvgProfit_def, rewardVec_eq_affine,
    ProbabilityTheory.ctmcAvgReward_sub, ProbabilityTheory.ctmcAvgReward_smul,
    ProbabilityTheory.ctmcAvgReward_smul_one (isProbDist_stationaryDist P p)]

/-- Quantitative finite-horizon bound for the continuous-time Cesàro average profit of the
dishonest mining pool under policy `p ∈ [0, 1]`. -/
theorem abs_cesaro_avgProfit_sub_le (P : SelfishMiningParams) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {μ : OmegaState P.m → ℝ} (hμ : IsProbDist μ)
    {T : ℝ} (hT : 0 < T) :
    |(T⁻¹ * ∫ t in (0 : ℝ)..T,
        (μ ᵥ* NormedSpace.exp (t • generator P p)) ⬝ᵥ rewardVec P p) - avgProfit P p| ≤
      (2 * ∑ s : OmegaState P.m,
        |ProbabilityTheory.ctmcPotential (generator P p) (stationaryDist P p)
          (rewardVec P p) s|) / T := by
  have hpot := ProbabilityTheory.isNormCTMCPoissonPotential_ctmcPotential
    (isMarkovGenerator_generator P hp) (isProbDist_stationaryDist P p)
    (stationaryDist_vecMul_generator P hp) (isUnit_ctmcFundamentalShift_generator P hp)
    (rewardVec P p)
  exact ProbabilityTheory.abs_cesaro_integral_sub_ctmcAvgReward_le
    (isMarkovGenerator_generator P hp) (isProbDist_stationaryDist P p)
    (stationaryDist_vecMul_generator P hp) hpot.1 hμ hT

/-- Continuous-time Cesàro ergodic averaging theorem: for every `p ∈ [0, 1]` and initial
distribution `μ`, the time-averaged expected profit converges to `avgProfit P p` as `T → ∞`. -/
theorem tendsto_cesaro_avgProfit (P : SelfishMiningParams) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {μ : OmegaState P.m → ℝ} (hμ : IsProbDist μ) :
    Tendsto (fun T : ℝ ↦
        T⁻¹ * ∫ t in (0 : ℝ)..T,
          (μ ᵥ* NormedSpace.exp (t • generator P p)) ⬝ᵥ rewardVec P p)
      atTop (𝓝 (avgProfit P p)) := by
  have hpot := ProbabilityTheory.isNormCTMCPoissonPotential_ctmcPotential
    (isMarkovGenerator_generator P hp) (isProbDist_stationaryDist P p)
    (stationaryDist_vecMul_generator P hp) (isUnit_ctmcFundamentalShift_generator P hp)
    (rewardVec P p)
  exact ProbabilityTheory.tendsto_cesaro_integral_vecMul_exp_smul
    (isMarkovGenerator_generator P hp) (isProbDist_stationaryDist P p)
    (stationaryDist_vecMul_generator P hp) hpot.1 hμ

/-! ### 4. Performance potential and linearity in $R$ -/

/-- Stationary-normalized performance potential vector associated with the unit-reward rate
`unitRewardVec P p`. -/
noncomputable def unitPerfPotential (P : SelfishMiningParams) (p : ℝ) :
    OmegaState P.m → ℝ :=
  ProbabilityTheory.ctmcPotential (generator P p) (stationaryDist P p) (unitRewardVec P p)

/-- Definitional expansion of `unitPerfPotential`. -/
theorem unitPerfPotential_def (P : SelfishMiningParams) (p : ℝ) :
    unitPerfPotential P p =
      ProbabilityTheory.ctmcPotential (generator P p) (stationaryDist P p) (unitRewardVec P p) :=
  rfl

/-- Stationary-normalized performance potential vector `g^(p)` associated with the net profit
rate `rewardVec P p`. -/
noncomputable def perfPotential (P : SelfishMiningParams) (p : ℝ) :
    OmegaState P.m → ℝ :=
  ProbabilityTheory.ctmcPotential (generator P p) (stationaryDist P p) (rewardVec P p)

/-- Definitional expansion of `perfPotential`. -/
theorem perfPotential_def (P : SelfishMiningParams) (p : ℝ) :
    perfPotential P p =
      ProbabilityTheory.ctmcPotential (generator P p) (stationaryDist P p) (rewardVec P p) :=
  rfl

/-- For every `p ∈ [0, 1]`, `perfPotential P p` solves the `stationaryDist P p`-normalized
continuous-time Poisson equation for `(generator P p, rewardVec P p)`. -/
theorem isNormCTMCPoissonPotential_perfPotential (P : SelfishMiningParams) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.IsNormCTMCPoissonPotential (generator P p) (stationaryDist P p)
      (rewardVec P p) (perfPotential P p) :=
  ProbabilityTheory.isNormCTMCPoissonPotential_ctmcPotential
    (isMarkovGenerator_generator P hp) (isProbDist_stationaryDist P p)
    (stationaryDist_vecMul_generator P hp) (isUnit_ctmcFundamentalShift_generator P hp)
    (rewardVec P p)

/-- For every `p ∈ [0, 1]`, `unitPerfPotential P p` solves the `stationaryDist P p`-normalized
continuous-time Poisson equation for `(generator P p, unitRewardVec P p)`. -/
theorem isNormCTMCPoissonPotential_unitPerfPotential (P : SelfishMiningParams) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.IsNormCTMCPoissonPotential (generator P p) (stationaryDist P p)
      (unitRewardVec P p) (unitPerfPotential P p) :=
  ProbabilityTheory.isNormCTMCPoissonPotential_ctmcPotential
    (isMarkovGenerator_generator P hp) (isProbDist_stationaryDist P p)
    (stationaryDist_vecMul_generator P hp) (isUnit_ctmcFundamentalShift_generator P hp)
    (unitRewardVec P p)

/-- Uniqueness of the normalized performance potential: any `stationaryDist P p`-normalized
Poisson potential for `(generator P p, rewardVec P p)` equals `perfPotential P p`. -/
theorem eq_perfPotential_of_isNormCTMCPoissonPotential (P : SelfishMiningParams) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {g : OmegaState P.m → ℝ}
    (hg : ProbabilityTheory.IsNormCTMCPoissonPotential (generator P p) (stationaryDist P p)
      (rewardVec P p) g) :
    g = perfPotential P p :=
  ProbabilityTheory.eq_of_isNormCTMCPoissonPotential
    (isMarkovGenerator_generator P hp) (isProbDist_stationaryDist P p)
    (stationaryDist_vecMul_generator P hp) (isUnit_ctmcFundamentalShift_generator P hp) hg

/-- Exact linearity of the normalized performance potential in `R = P.rewardPerBlock`:
`perfPotential P p = P.rewardPerBlock • unitPerfPotential P p`. -/
theorem perfPotential_eq_rewardPerBlock_smul (P : SelfishMiningParams) (p : ℝ) :
    perfPotential P p = P.rewardPerBlock • unitPerfPotential P p := by
  rw [perfPotential_def, unitPerfPotential_def, rewardVec_eq_affine]
  exact ProbabilityTheory.ctmcPotential_affine_reward (generator P p)
    (isProbDist_stationaryDist P p) P.rewardPerBlock P.costRate (unitRewardVec P p)

/-- Any solution `g` to the unnormalized Poisson equation for `(generator P p, rewardVec P p)`
differs from `P.rewardPerBlock • unitPerfPotential P p` by a constant vector `c • 1`. -/
theorem exists_eq_rewardPerBlock_smul_add_const_of_isCTMCPoissonPotential
    (P : SelfishMiningParams) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {g : OmegaState P.m → ℝ}
    (hg : ProbabilityTheory.IsCTMCPoissonPotential (generator P p) (stationaryDist P p)
      (rewardVec P p) g) :
    ∃ c : ℝ, g = P.rewardPerBlock • unitPerfPotential P p + c • (1 : OmegaState P.m → ℝ) := by
  set c : ℝ := stationaryDist P p ⬝ᵥ g
  set g₀ : OmegaState P.m → ℝ := g - c • (1 : OmegaState P.m → ℝ)
  have hQ : (generator P p).IsMarkovGenerator := isMarkovGenerator_generator P hp
  have hπ : IsProbDist (stationaryDist P p) := isProbDist_stationaryDist P p
  have hnorm : ProbabilityTheory.IsNormCTMCPoissonPotential (generator P p) (stationaryDist P p)
      (rewardVec P p) g₀ := by
    rw [ProbabilityTheory.isNormCTMCPoissonPotential_iff,
      ProbabilityTheory.isCTMCPoissonPotential_iff]
    refine ⟨?_, ?_⟩
    · have hQ1 : generator P p *ᵥ (1 : OmegaState P.m → ℝ) = 0 := by
        change generator P p *ᵥ (fun _ ↦ 1) = 0
        exact hQ.mulVec_const 1
      change -generator P p *ᵥ (g - c • (1 : OmegaState P.m → ℝ)) =
        rewardVec P p - avgProfit P p • (1 : OmegaState P.m → ℝ)
      rw [Matrix.neg_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul, hQ1, smul_zero, sub_zero,
        ← Matrix.neg_mulVec]
      exact (ProbabilityTheory.isCTMCPoissonPotential_iff _ _ _ _).mp hg
    · change stationaryDist P p ⬝ᵥ (g - c • (1 : OmegaState P.m → ℝ)) = 0
      simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
        mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ.sum_eq_one, one_mul, c, sub_self]
  have hg₀_eq : g₀ = perfPotential P p :=
    eq_perfPotential_of_isNormCTMCPoissonPotential P hp hnorm
  refine ⟨c, ?_⟩
  rw [← perfPotential_eq_rewardPerBlock_smul P p, ← hg₀_eq]
  ext s
  simp [g₀]

end Papers.arxiv_2111_07070
