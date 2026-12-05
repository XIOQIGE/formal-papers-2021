module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reed Phillips, A. J. Hildebrand, "The
   Number of Optimal Strategies in the Penney-Ante Game", arXiv:2107.06952,
   https://arxiv.org/abs/2107.06952. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_06952.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Real

/-!
# Conway's Algorithm and Small-Length Optimal Strategies

This module proves Conway's algorithm (``, Proposition 2.3) for
pairwise winning odds and probabilities in the Penney-Ante game via Li's finite-horizon gambler
telescoping argument, and establishes the exact numerical values in Tables 1–3 and the optimal
strategy counts $c_3 = 4$ and $c_4 = 2$.

## Main declarations

- `penneyAnteWinProb_add_symm`, `penneyAnteWinProb_pos`: distinct words appear a.s. in finite
  time and each wins with positive probability summing to `1`.
- `penneyAnteWinProb_eq_conway`, `penneyAnteWinProb_eq_conway_sub`, `penneyAnteOdds_eq_conway`,
  `penneyAnteOdds_eq_conway_sub`, `penneyAnteOdds_symm`, `conway_algorithm`: Conway's formula.
- `conwayWinProbRat`, `penneyAnteWinProb_eq_rat`: computable rational Conway formula.
- `playerIWorstWinProb_add_playerIIBestWinProb`: complementarity of Player I/II optimal probs.
- `table_prob_matrix_three`, `table_optimal_responses_three`, `table_optimal_responses_four`:
  exact Tables 1–3 for lengths `3` and `4`.
- `playerIWorstWinProb_optimal_three`, `isOptimalPlayerIStrategy_three_iff`,
  `optStratCount_three`, `playerIWorstWinProb_optimal_four`,
  `isOptimalPlayerIStrategy_four_iff`, `optStratCount_four`: exact $c_3 = 4$ and $c_4 = 2$.

## Source correspondence

Corresponds to `penney-ante-final.tex` (`arXiv:2107.06952`):
- `` (Section 2, Proposition 2.3): `conway_algorithm` and siblings.
- `` (Table 1): `table_prob_matrix_three`.
- `` (Table 2): `table_optimal_responses_three`.
- `` (Table 3): `table_optimal_responses_four`.
- ``: `optStratCount_three`, `optStratCount_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_06952

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

section CylinderIntegration

private def prefixProj (N : ℕ) (ω : ℕ → Bool) : Fin N → Bool := fun i ↦ ω i.1

private def cylinder (N : ℕ) (w : Fin N → Bool) : Set (ℕ → Bool) :=
  {ω | ∀ i : Fin N, ω i.1 = w i}

private lemma mem_cylinder_iff {N : ℕ} {w : Fin N → Bool} {ω : ℕ → Bool} :
    ω ∈ cylinder N w ↔ prefixProj N ω = w := by simp [cylinder, prefixProj, funext_iff]

private lemma measurableSet_cylinder (N : ℕ) (w : Fin N → Bool) :
    MeasurableSet (cylinder N w) := by
  have heq : cylinder N w = ⋂ i : Fin N, (fun ω : ℕ → Bool ↦ ω i.1) ⁻¹' {w i} := by
    ext ω; simp [cylinder]
  rw [heq]; exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i.1) (MeasurableSet.singleton _)

private lemma pairwise_disjoint_cylinder (N : ℕ) :
    Pairwise (fun w₁ w₂ : Fin N → Bool ↦ Disjoint (cylinder N w₁) (cylinder N w₂)) := by
  intro w₁ w₂ hne; rw [Set.disjoint_left]; intro ω h₁ h₂
  rw [mem_cylinder_iff] at h₁ h₂; exact hne (h₁.symm.trans h₂)

private lemma cylinder_eq_pi (N : ℕ) (w : Fin N → Bool) :
    cylinder N w =
      Set.pi (Finset.range N : Set ℕ) (fun k ↦ if hk : k < N then {w ⟨k, hk⟩} else Set.univ) := by
  ext ω; simp only [cylinder, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
  exact ⟨fun h k hk ↦ by split_ifs; exact h ⟨k, hk⟩,
    fun h i ↦ by simpa [i.isLt] using h i.1 i.isLt⟩

private lemma fairCoinMeasure_cylinder (N : ℕ) (w : Fin N → Bool) :
    fairCoinMeasure (cylinder N w) = (2 : ℝ≥0∞)⁻¹ ^ N := by
  rw [fairCoinMeasure_def, cylinder_eq_pi,
    Measure.infinitePi_pi (fun _ : ℕ ↦ fairBoolMeasure) fun k hk ↦ by
      simp only [Finset.mem_range.mp hk, ↓reduceDIte]; exact MeasurableSet.singleton _]
  calc ∏ k ∈ Finset.range N, fairBoolMeasure (if hk' : k < N then {w ⟨k, hk'⟩} else Set.univ)
      = ∏ _k ∈ Finset.range N, (2 : ℝ≥0∞)⁻¹ := Finset.prod_congr rfl fun k hk ↦ by
        simp [Finset.mem_range.mp hk, fairBoolMeasure_singleton]
    _ = (2 : ℝ≥0∞)⁻¹ ^ N := by rw [Finset.prod_const, Finset.card_range]

private lemma fairCoinMeasure_real_cylinder (N : ℕ) (w : Fin N → Bool) :
    fairCoinMeasure.real (cylinder N w) = ((2 : ℝ) ^ N)⁻¹ := by
  rw [Measure.real_def, fairCoinMeasure_cylinder, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, inv_pow]

private lemma prefixProj_indicator_eq (N : ℕ) (f : (Fin N → Bool) → ℝ) (ω : ℕ → Bool) :
    f (prefixProj N ω) = ∑ w : Fin N → Bool, (cylinder N w).indicator (fun _ ↦ f w) ω := by
  symm; rw [Finset.sum_eq_single (prefixProj N ω)]
  · rw [Set.indicator_of_mem (mem_cylinder_iff.mpr rfl)]
  · intro w _ hne; exact Set.indicator_of_notMem (by rw [mem_cylinder_iff]; exact hne.symm) _
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma integrable_prefixProj (N : ℕ) (f : (Fin N → Bool) → ℝ) :
    Integrable (fun ω ↦ f (prefixProj N ω)) fairCoinMeasure := by
  simp_rw [prefixProj_indicator_eq]
  refine integrable_finsetSum _ fun w _ ↦ ?_
  rw [integrable_indicator_iff (measurableSet_cylinder N w)]; exact integrableOn_const (by simp)

private lemma integral_prefixProj_eq (N : ℕ) (f : (Fin N → Bool) → ℝ) :
    ∫ ω, f (prefixProj N ω) ∂fairCoinMeasure = (∑ w : Fin N → Bool, f w) / (2 : ℝ) ^ N := by
  simp_rw [prefixProj_indicator_eq]
  rw [integral_finsetSum _ fun w _ ↦ by
    rw [integrable_indicator_iff (measurableSet_cylinder N w)]; exact integrableOn_const (by simp)]
  have hterm : ∀ w : Fin N → Bool,
      ∫ ω, (cylinder N w).indicator (fun _ ↦ f w) ω ∂fairCoinMeasure = ((2 : ℝ) ^ N)⁻¹ * f w :=
    fun w ↦ by rw [integral_indicator_const _ (measurableSet_cylinder N w), smul_eq_mul,
      fairCoinMeasure_real_cylinder]
  simp_rw [hterm, ← Finset.mul_sum, inv_mul_eq_div]

private lemma fairCoinMeasure_prefixProj_mem (N : ℕ) (S : Finset (Fin N → Bool)) :
    fairCoinMeasure {ω | prefixProj N ω ∈ S} = (S.card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N := by
  have heq : {ω | prefixProj N ω ∈ S} = ⋃ w ∈ S, cylinder N w := by ext ω; simp [mem_cylinder_iff]
  rw [heq, measure_biUnion_finset (fun w₁ _ w₂ _ h ↦ pairwise_disjoint_cylinder N h)
    (fun w _ ↦ measurableSet_cylinder N w)]
  simp_rw [fairCoinMeasure_cylinder]; rw [Finset.sum_const, nsmul_eq_mul]

end CylinderIntegration

section StoppingTimeTail

private lemma block_index_lt {k n r j : ℕ} (hr : r < k) (hj : j < n) : r * n + j < k * n :=
  lt_of_lt_of_le (Nat.add_lt_add_left hj (r * n))
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n hr)

private def noBlockMatch {n : ℕ} (A : Fin n → Bool) (k : ℕ) : Finset (Fin (k * n) → Bool) :=
  Finset.univ.filter fun w ↦
    ∀ r : Fin k, ¬ (∀ j : Fin n, w ⟨r.1 * n + j.1, block_index_lt r.isLt j.isLt⟩ = A j)

private def finMulEquiv (k n : ℕ) :
    (Fin ((k + 1) * n) → Bool) ≃ (Fin (k * n) → Bool) × (Fin n → Bool) where
  toFun w :=
    (fun i ↦ w ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.mul_le_mul_right n (Nat.le_succ k))⟩,
     fun j ↦ w ⟨k * n + j.1, block_index_lt (Nat.lt_succ_self k) j.isLt⟩)
  invFun p idx :=
    if h : idx.1 < k * n then p.1 ⟨idx.1, h⟩
    else p.2 ⟨idx.1 - k * n, by
      have hlt : idx.1 < k * n + n := by simpa [Nat.succ_mul] using idx.isLt
      omega⟩
  left_inv w := by
    funext idx; dsimp; split_ifs
    · rfl
    · exact congrArg w (Fin.ext (by dsimp; omega))
  right_inv p := by
    refine Prod.ext (funext fun idx ↦ by dsimp; simp [idx.isLt]) (funext fun idx ↦ ?_)
    dsimp; have hnot : ¬ k * n + idx.1 < k * n := by omega
    simp only [hnot, ↓reduceDIte]; exact congrArg p.2 (Fin.ext (by dsimp; omega))

private lemma card_noBlockMatch {n : ℕ} (A : Fin n → Bool) (k : ℕ) :
    (noBlockMatch A k).card = (2 ^ n - 1) ^ k := by
  induction k with
  | zero =>
    have hcard : (noBlockMatch A 0).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨fun i ↦ absurd i.isLt (by simp), ?_⟩; ext w
      simp only [noBlockMatch, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      refine iff_of_true (fun r ↦ absurd r.isLt (Nat.not_lt_zero r.1)) ?_
      funext i; exact absurd i.isLt (by simp)
    simpa using hcard
  | succ k ih =>
    have heqv : (noBlockMatch A (k + 1)).card =
        ((noBlockMatch A k) ×ˢ (Finset.univ.erase A)).card := by
      refine Finset.card_equiv (finMulEquiv k n) fun w ↦ ?_
      simp only [Finset.mem_product, noBlockMatch, Finset.mem_filter, Finset.mem_univ,
        true_and, and_true, Finset.mem_erase, ne_eq, finMulEquiv, Equiv.coe_fn_mk]
      constructor
      · intro hw
        exact ⟨fun r h ↦ hw ⟨r.1, Nat.lt_succ_of_lt r.isLt⟩ h,
          fun hA ↦ hw ⟨k, Nat.lt_succ_self k⟩ fun j ↦ congrFun hA j⟩
      · rintro ⟨hw₁, hw₂⟩ r hr
        rcases Nat.lt_succ_iff_lt_or_eq.mp r.isLt with hlt | heq
        · exact hw₁ ⟨r.1, hlt⟩ hr
        · apply hw₂; ext j; simpa [heq] using hr j
    rw [heqv, Finset.card_product, ih, Finset.card_erase_of_mem (Finset.mem_univ A),
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_succ]

private lemma measurableSet_appearsAt {n : ℕ} (A : Fin n → Bool) (t : ℕ) :
    MeasurableSet {ω : ℕ → Bool | appearsAt ω A t} := by
  have heq : {ω : ℕ → Bool | appearsAt ω A t} =
      ⋂ j : Fin n, (fun ω : ℕ → Bool ↦ ω (t + j.1)) ⁻¹' {A j} := by
    ext ω; simp [appearsAt_iff]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    (measurable_pi_apply (t + j.1)) (MeasurableSet.singleton (A j))

private lemma measurableSet_coe_le_firstOccurrence {n : ℕ} (A : Fin n → Bool) (k : ℕ) :
    MeasurableSet {ω : ℕ → Bool | (k : ℕ∞) ≤ firstOccurrence ω A} := by
  have heq : {ω : ℕ → Bool | (k : ℕ∞) ≤ firstOccurrence ω A} =
      ⋂ t : Fin k, {ω : ℕ → Bool | appearsAt ω A t.1}ᶜ := by
    ext ω; simp [coe_le_firstOccurrence_iff, Fin.forall_iff]
  rw [heq]
  exact MeasurableSet.iInter fun t ↦ (measurableSet_appearsAt A t.1).compl

private lemma measurable_firstOccurrence {n : ℕ} (A : Fin n → Bool) :
    Measurable (fun ω ↦ firstOccurrence ω A) := by
  refine measurable_to_countable fun ω ↦ ?_
  rcases eq_or_ne (firstOccurrence ω A) ⊤ with htop | hne
  · rw [htop]
    have heq : (fun ω' ↦ firstOccurrence ω' A) ⁻¹' {⊤} =
        ⋂ t : ℕ, {ω' : ℕ → Bool | appearsAt ω' A t}ᶜ := by
      ext ω'; simp [firstOccurrence_eq_top_iff]
    rw [heq]; exact MeasurableSet.iInter fun t ↦ (measurableSet_appearsAt A t).compl
  · let k := (firstOccurrence ω A).toNat
    have hk : firstOccurrence ω A = (k : ℕ∞) := (ENat.natCast_toNat hne).symm
    rw [hk]
    have heq : (fun ω' ↦ firstOccurrence ω' A) ⁻¹' {(k : ℕ∞)} =
        {ω' | appearsAt ω' A k} ∩ {ω' | (k : ℕ∞) ≤ firstOccurrence ω' A} := by
      ext ω'; simp [firstOccurrence_eq_coe_iff, coe_le_firstOccurrence_iff]
    rw [heq]
    exact (measurableSet_appearsAt A k).inter (measurableSet_coe_le_firstOccurrence A k)

private lemma measurableSet_appearsBefore {n : ℕ} (A B : Fin n → Bool) :
    MeasurableSet (appearsBefore A B) := by
  have heq : appearsBefore A B =
      ⋃ k : ℕ, {ω | firstOccurrence ω A = (k : ℕ∞)} ∩
        {ω | ((k + 1 : ℕ) : ℕ∞) ≤ firstOccurrence ω B} := by
    ext ω
    simp only [mem_appearsBefore_iff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hlt
      let k := (firstOccurrence ω A).toNat
      have hk : firstOccurrence ω A = (k : ℕ∞) := (ENat.natCast_toNat (ne_top_of_lt hlt)).symm
      refine ⟨k, hk, ?_⟩; rw [hk] at hlt; exact Order.add_one_le_of_lt hlt
    · rintro ⟨k, hk, hle⟩
      rw [hk]; exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self k)) hle
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦
    ((measurable_firstOccurrence A) (MeasurableSet.singleton (k : ℕ∞))).inter
      (measurableSet_coe_le_firstOccurrence B (k + 1))

private lemma fairCoinMeasure_block_tail_le {n : ℕ} (hn : 1 ≤ n) (A : Fin n → Bool) (k : ℕ) :
    fairCoinMeasure {ω : ℕ → Bool | ((k * n : ℕ) : ℕ∞) ≤ firstOccurrence ω A} ≤
      (((2 ^ n - 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) ^ k := by
  have hsub : {ω : ℕ → Bool | ((k * n : ℕ) : ℕ∞) ≤ firstOccurrence ω A} ⊆
      {ω : ℕ → Bool | prefixProj (k * n) ω ∈ noBlockMatch A k} := by
    intro ω hle; rw [Set.mem_ofPred_eq, coe_le_firstOccurrence_iff] at hle
    simp only [Set.mem_ofPred_eq, noBlockMatch, Finset.mem_filter, Finset.mem_univ, true_and]
    intro r happ
    have hlt : r.1 * n < k * n := by
      have hle' : (r.1 + 1) * n ≤ k * n := Nat.mul_le_mul_right n r.isLt
      rw [Nat.succ_mul] at hle'; omega
    exact hle (r.1 * n) hlt ((appearsAt_iff _ _ _).mpr fun j ↦ happ j)
  refine (measure_mono hsub).trans_eq ?_
  rw [fairCoinMeasure_prefixProj_mem, card_noBlockMatch, Nat.cast_pow, div_eq_mul_inv, mul_pow,
    mul_comm k n, pow_mul, ENNReal.inv_pow]

private lemma fairCoinMeasure_firstOccurrence_eq_top {n : ℕ} (hn : 1 ≤ n) (A : Fin n → Bool) :
    fairCoinMeasure {ω : ℕ → Bool | firstOccurrence ω A = ⊤} = 0 := by
  let q : ℝ≥0∞ := ((2 ^ n - 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n
  have hq : q < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (by simp)) (Or.inl (by simp)), one_mul]
    norm_cast; exact Nat.sub_lt (Nat.two_pow_pos n) Nat.zero_lt_one
  have hle : ∀ k : ℕ, fairCoinMeasure {ω : ℕ → Bool | firstOccurrence ω A = ⊤} ≤ q ^ k := fun k ↦
    (measure_mono fun ω h ↦ by simp only [Set.mem_ofPred_eq] at h ⊢; rw [h]; exact le_top).trans
      (fairCoinMeasure_block_tail_le hn A k)
  exact le_antisymm
    (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) (Eventually.of_forall hle))
    zero_le

private lemma ae_firstOccurrence_lt_top {n : ℕ} (hn : 1 ≤ n) (A : Fin n → Bool) :
    ∀ᵐ ω ∂fairCoinMeasure, firstOccurrence ω A < ⊤ := by
  rw [ae_iff]; convert fairCoinMeasure_firstOccurrence_eq_top hn A using 2; ext ω; simp

private lemma fairCoinMeasure_appearsBefore_union_compl {n : ℕ} (hn : 1 ≤ n)
    {A B : Fin n → Bool} (hne : A ≠ B) :
    fairCoinMeasure (appearsBefore A B ∪ appearsBefore B A)ᶜ = 0 := by
  have hcompl : (appearsBefore A B ∪ appearsBefore B A)ᶜ ⊆
      {ω | firstOccurrence ω A = ⊤} ∪ {ω | firstOccurrence ω B = ⊤} := by
    intro ω hnot
    simp only [Set.mem_compl_iff, Set.mem_union, mem_appearsBefore_iff, not_or, not_lt] at hnot
    have heq : firstOccurrence ω A = firstOccurrence ω B := le_antisymm hnot.2 hnot.1
    by_contra hnone; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnone
    let k := (firstOccurrence ω A).toNat
    have hk : firstOccurrence ω A = (k : ℕ∞) := (ENat.natCast_toNat hnone.1).symm
    exact firstOccurrence_ne_of_ne hne k hk (heq.symm.trans hk)
  exact measure_mono_null hcompl
    (measure_union_null (fairCoinMeasure_firstOccurrence_eq_top hn A)
      (fairCoinMeasure_firstOccurrence_eq_top hn B))

/-- Winning probabilities of distinct strings `A ≠ B` of length `n ≥ 1` sum to `1`. -/
theorem penneyAnteWinProb_add_symm {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → Bool} (hne : A ≠ B) :
    penneyAnteWinProb A B + penneyAnteWinProb B A = 1 := by
  rw [penneyAnteWinProb_def, penneyAnteWinProb_def]
  have hdisj : Disjoint (appearsBefore A B) (appearsBefore B A) := by
    rw [Set.disjoint_left]; intro ω h₁ h₂; rw [mem_appearsBefore_iff] at h₁ h₂
    exact (lt_trans h₁ h₂).false
  have hnull := fairCoinMeasure_appearsBefore_union_compl hn hne
  have hunion : fairCoinMeasure (appearsBefore A B ∪ appearsBefore B A) = 1 := by
    have hm := (measurableSet_appearsBefore A B).union (measurableSet_appearsBefore B A)
    have hadd := measure_add_measure_compl hm (μ := fairCoinMeasure)
    rw [hnull, add_zero, measure_univ] at hadd; exact hadd
  have hsum : fairCoinMeasure (appearsBefore A B) + fairCoinMeasure (appearsBefore B A) = 1 := by
    rw [← measure_union hdisj (measurableSet_appearsBefore B A), hunion]
  have hreal : fairCoinMeasure.real (appearsBefore A B) +
      fairCoinMeasure.real (appearsBefore B A) =
      (fairCoinMeasure (appearsBefore A B) + fairCoinMeasure (appearsBefore B A)).toReal := by
    rw [Measure.real_def, Measure.real_def, ENNReal.toReal_add (measure_ne_top _ _)
      (measure_ne_top _ _)]
  rw [hreal, hsum, ENNReal.toReal_one]

private lemma measurableSet_coe_le_min {n : ℕ} (A B : Fin n → Bool) (k : ℕ) :
    MeasurableSet
      {ω : ℕ → Bool | (k : ℕ∞) ≤ min (firstOccurrence ω A) (firstOccurrence ω B)} := by
  have heq : {ω : ℕ → Bool | (k : ℕ∞) ≤ min (firstOccurrence ω A) (firstOccurrence ω B)} =
      {ω : ℕ → Bool | (k : ℕ∞) ≤ firstOccurrence ω A} ∩
        {ω : ℕ → Bool | (k : ℕ∞) ≤ firstOccurrence ω B} := by ext ω; simp
  rw [heq]
  exact (measurableSet_coe_le_firstOccurrence A k).inter
    (measurableSet_coe_le_firstOccurrence B k)

private lemma measurableSet_min_le_coe {n : ℕ} (A B : Fin n → Bool) (k : ℕ) :
    MeasurableSet
      {ω : ℕ → Bool | min (firstOccurrence ω A) (firstOccurrence ω B) ≤ (k : ℕ∞)} := by
  have heq : {ω : ℕ → Bool | min (firstOccurrence ω A) (firstOccurrence ω B) ≤ (k : ℕ∞)} =
      {ω : ℕ → Bool | ((k + 1 : ℕ) : ℕ∞) ≤ min (firstOccurrence ω A) (firstOccurrence ω B)}ᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
    cases h : min (firstOccurrence ω A) (firstOccurrence ω B) with
    | top => simp
    | coe m => norm_cast; omega
  rw [heq]; exact (measurableSet_coe_le_min A B (k + 1)).compl

private lemma measurable_tau_toNat {n : ℕ} (A B : Fin n → Bool) :
    Measurable (fun ω ↦ ((min (firstOccurrence ω A) (firstOccurrence ω B)).toNat : ℝ)) := by
  let τ : (ℕ → Bool) → ℕ∞ := fun ω ↦ min (firstOccurrence ω A) (firstOccurrence ω B)
  refine measurable_from_top.comp (measurable_to_countable fun ω ↦ ?_)
  rcases Nat.eq_zero_or_pos (τ ω).toNat with hm0 | hmpos
  · rw [hm0]
    have heq : (fun ω' ↦ (τ ω').toNat) ⁻¹' {0} =
        {ω' | ((1 : ℕ) : ℕ∞) ≤ τ ω'}ᶜ ∪ ⋂ k : ℕ, {ω' | (k : ℕ∞) ≤ τ ω'} := by
      ext ω'
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_compl_iff,
        Set.mem_iInter, Set.mem_ofPred_eq]
      rcases eq_or_ne (τ ω') ⊤ with htop | hne
      · simp [htop]
      · let c := (τ ω').toNat
        have hc : τ ω' = (c : ℕ∞) := (ENat.natCast_toNat hne).symm
        rw [hc, ENat.toNat_natCast]
        refine ⟨fun h0 ↦ Or.inl (by norm_cast; omega), ?_⟩
        rintro (h1 | hall)
        · norm_cast at h1; omega
        · have hk := hall (c + 1); norm_cast at hk; omega
    rw [heq]
    exact (measurableSet_coe_le_min A B 1).compl.union
      (MeasurableSet.iInter fun k ↦ measurableSet_coe_le_min A B k)
  · obtain ⟨k, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hmpos)
    rw [hm]
    have heq : (fun ω' ↦ (τ ω').toNat) ⁻¹' {k + 1} =
        {ω' | ((k + 1 : ℕ) : ℕ∞) ≤ τ ω'} \ {ω' | ((k + 2 : ℕ) : ℕ∞) ≤ τ ω'} := by
      ext ω'; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
      rcases eq_or_ne (τ ω') ⊤ with htop | hne
      · simp [htop]
      · rw [← ENat.natCast_toNat hne, ENat.toNat_natCast]; norm_cast; omega
    rw [heq]
    exact (measurableSet_coe_le_min A B (k + 1)).diff (measurableSet_coe_le_min A B (k + 2))

private lemma integrable_tau_toNat {n : ℕ} (hn : 1 ≤ n) (A B : Fin n → Bool) :
    Integrable (fun ω ↦ (((min (firstOccurrence ω A) (firstOccurrence ω B)).toNat : ℕ) : ℝ))
      fairCoinMeasure := by
  let τ : (ℕ → Bool) → ℕ∞ := fun ω ↦ min (firstOccurrence ω A) (firstOccurrence ω B)
  refine ⟨(measurable_tau_toNat A B).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hpt : ∀ ω : ℕ → Bool, ‖((τ ω).toNat : ℝ)‖ₑ ≤
      ∑' r : ℕ, {ω' : ℕ → Bool | ((r * n : ℕ) : ℕ∞) ≤ τ ω'}.indicator
        (fun _ ↦ (n : ℝ≥0∞)) ω := by
    intro ω; rw [Real.eNorm_natCast]; set m : ℕ := (τ ω).toNat
    by_cases hm0 : m = 0
    · simp [hm0]
    · have hτ_eq : τ ω = (m : ℕ∞) := (ENat.natCast_toNat fun ht ↦ hm0 (by simp [m, ht])).symm
      let R : ℕ := (m - 1) / n + 1
      have hm_le : m ≤ R * n := by
        have hlt := Nat.lt_div_mul_add (a := m - 1) hn
        have hR : R * n = (m - 1) / n * n + n := by dsimp [R]; rw [Nat.add_mul, one_mul]
        omega
      have hcongr : ∑ r ∈ Finset.range R,
          {ω' : ℕ → Bool | ((r * n : ℕ) : ℕ∞) ≤ τ ω'}.indicator
            (fun _ ↦ (n : ℝ≥0∞)) ω = ∑ _r ∈ Finset.range R, (n : ℝ≥0∞) := by
        refine Finset.sum_congr rfl fun r hr ↦ Set.indicator_of_mem ?_ _
        rw [Set.mem_ofPred_eq, hτ_eq]
        have hr_lt : r < R := Finset.mem_range.mp hr
        have hmul := Nat.mul_le_mul_right n (show r ≤ (m - 1) / n by omega)
        have hdiv := Nat.div_mul_le_self (m - 1) n
        exact Nat.cast_le.mpr (by omega)
      exact (show (m : ℝ≥0∞) ≤ _ by
        rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; exact_mod_cast hm_le).trans
        (sum_le_tsum (Finset.range R))
  refine lt_of_le_of_lt (lintegral_mono hpt) ?_
  have hae : ∀ r : ℕ,
      AEMeasurable (fun ω ↦ {ω' : ℕ → Bool | ((r * n : ℕ) : ℕ∞) ≤ τ ω'}.indicator
        (fun _ ↦ (n : ℝ≥0∞)) ω) fairCoinMeasure := fun r ↦
    (Measurable.indicator measurable_const (measurableSet_coe_le_min A B (r * n))).aemeasurable
  rw [lintegral_tsum hae]
  let q : ℝ≥0∞ := ((2 ^ n - 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n
  have hq : q < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (by simp)) (Or.inl (by simp)), one_mul]
    norm_cast; exact Nat.sub_lt (Nat.two_pow_pos n) Nat.zero_lt_one
  have hterm : ∀ r : ℕ,
      ∫⁻ ω, {ω' : ℕ → Bool | ((r * n : ℕ) : ℕ∞) ≤ τ ω'}.indicator
        (fun _ ↦ (n : ℝ≥0∞)) ω ∂fairCoinMeasure ≤ (n : ℝ≥0∞) * q ^ r := fun r ↦ by
    rw [lintegral_indicator (measurableSet_coe_le_min A B (r * n)), setLIntegral_const]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    refine (measure_mono fun ω' h ↦ ?_).trans (fairCoinMeasure_block_tail_le hn A r)
    rw [Set.mem_ofPred_eq] at h ⊢; exact h.trans (min_le_left _ _)
  refine lt_of_le_of_lt (tsum_le_tsum hterm) ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hq))

private lemma tendsto_nat_mul_tail_zero {n : ℕ} (hn : 1 ≤ n) (A B : Fin n → Bool) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * fairCoinMeasure.real
      {ω : ℕ → Bool | (N : ℕ∞) < min (firstOccurrence ω A) (firstOccurrence ω B) + (n : ℕ∞)})
      atTop (𝓝 0) := by
  let r : ℝ := ((2 ^ n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [div_lt_one (by positivity)]; norm_cast; exact Nat.sub_lt (Nat.two_pow_pos n) Nat.zero_lt_one
  have ht1 : Tendsto (fun k : ℕ ↦ (k : ℝ) * r ^ k) atTop (𝓝 0) := by
    have hnorm : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr0] using hr1
    simpa using (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).tendsto_atTop_zero
  have hcomb : Tendsto (fun k : ℕ ↦ ((n : ℝ) * (k : ℝ) + 2 * (n : ℝ)) * r ^ k) atTop (𝓝 0) := by
    have hring : (fun k : ℕ ↦ ((n : ℝ) * (k : ℝ) + 2 * (n : ℝ)) * r ^ k) =
        fun k : ℕ ↦ (n : ℝ) * ((k : ℝ) * r ^ k) + (2 * (n : ℝ)) * r ^ k := by ext k; ring
    rw [hring]
    simpa using ((ht1.const_mul (n : ℝ)).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (2 * (n : ℝ))))
  have hdiv : Tendsto (fun N : ℕ ↦ (N - n) / n) atTop atTop := by
    rw [tendsto_atTop_atTop]
    exact fun b ↦ ⟨b * n + n, fun N hN ↦ Nat.le_div_iff_mul_le hn |>.mpr (by omega)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hcomb.comp hdiv)
    (Eventually.of_forall fun N ↦ mul_nonneg (Nat.cast_nonneg N) ENNReal.toReal_nonneg) ?_
  rw [eventually_atTop]
  refine ⟨n, fun N hN ↦ ?_⟩
  let k : ℕ := (N - n) / n
  have hsub : {ω : ℕ → Bool | (N : ℕ∞) <
      min (firstOccurrence ω A) (firstOccurrence ω B) + (n : ℕ∞)} ⊆
      {ω : ℕ → Bool | ((k * n : ℕ) : ℕ∞) ≤ firstOccurrence ω A} := by
    intro ω hlt; rw [Set.mem_ofPred_eq] at hlt ⊢
    refine le_trans ?_ (min_le_left (firstOccurrence ω A) (firstOccurrence ω B))
    cases hτ : min (firstOccurrence ω A) (firstOccurrence ω B) with
    | top => exact le_top
    | coe m =>
      rw [hτ] at hlt; have hm_gt : N < m + n := by norm_cast at hlt
      have hkn : k * n ≤ N - n := Nat.div_mul_le_self (N - n) n
      exact Nat.cast_le.mpr (by omega)
  have hmeas : fairCoinMeasure.real
      {ω : ℕ → Bool | (N : ℕ∞) < min (firstOccurrence ω A) (firstOccurrence ω B) + (n : ℕ∞)} ≤
      r ^ k := by
    have h1 := MeasureTheory.measureReal_mono (μ := fairCoinMeasure) hsub
    have h3 : fairCoinMeasure.real {ω : ℕ → Bool | ((k * n : ℕ) : ℕ∞) ≤ firstOccurrence ω A} ≤
        ((((2 ^ n - 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) ^ k).toReal :=
      ENNReal.toReal_mono (ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) (by positivity)))
        (fairCoinMeasure_block_tail_le hn A k)
    have h4 : ((((2 ^ n - 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) ^ k).toReal = r ^ k := by
      rw [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow,
        ENNReal.toReal_ofNat]
    exact h1.trans (h3.trans_eq h4)
  have hN_le : (N : ℝ) ≤ (n : ℝ) * (k : ℝ) + 2 * (n : ℝ) := by
    have hlt' := Nat.lt_div_mul_add (a := N - n) hn
    have hNat : N ≤ n * k + 2 * n := by dsimp [k]; rw [Nat.mul_comm n]; omega
    exact_mod_cast hNat
  exact mul_le_mul hN_le hmeas ENNReal.toReal_nonneg (by positivity)

end StoppingTimeTail

section LiGamblerTelescoping

private abbrev stoppedBefore {n : ℕ} (ω : ℕ → Bool) (A B : Fin n → Bool) (t : ℕ) : Prop :=
  ∃ u ≤ t, u + n ≤ t ∧ (appearsAt ω A u ∨ appearsAt ω B u)

private lemma stoppedBefore_iff_tau_add_le {n : ℕ} (ω : ℕ → Bool) (A B : Fin n → Bool) (t : ℕ) :
    stoppedBefore ω A B t ↔
      min (firstOccurrence ω A) (firstOccurrence ω B) + (n : ℕ∞) ≤ (t : ℕ∞) := by
  constructor
  · rintro ⟨u, _, hun, hA | hB⟩
    · refine (add_le_add ((min_le_left _ _).trans (firstOccurrence_le_coe hA)) le_rfl).trans ?_
      rw [← Nat.cast_add]; exact Nat.cast_le.mpr hun
    · refine (add_le_add ((min_le_right _ _).trans (firstOccurrence_le_coe hB)) le_rfl).trans ?_
      rw [← Nat.cast_add]; exact Nat.cast_le.mpr hun
  · intro hle
    have hne_top : min (firstOccurrence ω A) (firstOccurrence ω B) ≠ ⊤ := by
      intro htop; rw [htop, top_add] at hle; exact ENat.natCast_ne_top t (top_unique hle)
    let u := (min (firstOccurrence ω A) (firstOccurrence ω B)).toNat
    have hmin : min (firstOccurrence ω A) (firstOccurrence ω B) = (u : ℕ∞) :=
      (ENat.natCast_toNat hne_top).symm
    rw [hmin] at hle
    have hun : u + n ≤ t := by exact_mod_cast hle
    refine ⟨u, by omega, hun, ?_⟩
    rcases min_cases (firstOccurrence ω A) (firstOccurrence ω B) with ⟨hA, _⟩ | ⟨hB, _⟩
    · left; exact (firstOccurrence_eq_coe_iff.mp (hA.symm.trans hmin)).1
    · right; exact (firstOccurrence_eq_coe_iff.mp (hB.symm.trans hmin)).1

private lemma stoppedBefore_congr_lt {n : ℕ} (A B : Fin n → Bool) {ω₁ ω₂ : ℕ → Bool} {t : ℕ}
    (hcongr : ∀ k < t, ω₁ k = ω₂ k) :
    stoppedBefore ω₁ A B t ↔ stoppedBefore ω₂ A B t := by
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ and_congr_right fun hun ↦ ?_
  have hA : appearsAt ω₁ A u ↔ appearsAt ω₂ A u := by
    simp only [appearsAt_iff]; exact forall_congr' fun j ↦ by rw [hcongr (u + j.1) (by omega)]
  have hB : appearsAt ω₁ B u ↔ appearsAt ω₂ B u := by
    simp only [appearsAt_iff]; exact forall_congr' fun j ↦ by rw [hcongr (u + j.1) (by omega)]
  rw [hA, hB]

private def bitSign (a b : Bool) : ℝ := if a = b then 1 else -1

private lemma bitSign_not_left (a b : Bool) : bitSign (! a) b = - bitSign a b := by
  cases a <;> cases b <;> simp [bitSign]

private lemma abs_bitSign (a b : Bool) : |bitSign a b| = 1 := by
  cases a <;> cases b <;> simp [bitSign]

private def stepBet {n : ℕ} (X A B : Fin n → Bool) (ω : ℕ → Bool) (t s : ℕ) : ℝ :=
  if h : s ≤ t ∧ t - s < n ∧ ¬ stoppedBefore ω A B t ∧
      (∀ j : Fin n, j.1 < t - s → ω (s + j.1) = X j)
  then (2 : ℝ) ^ (t - s) * bitSign (ω t) (X ⟨t - s, h.2.1⟩)
  else 0

private def betGain {n : ℕ} (X A B : Fin n → Bool) (N : ℕ) (ω : ℕ → Bool) : ℝ :=
  ∑ t ∈ Finset.range N, ∑ s ∈ Finset.range N, stepBet X A B ω t s

private def extendPrefix {N : ℕ} (w : Fin N → Bool) : ℕ → Bool :=
  fun k ↦ if hk : k < N then w ⟨k, hk⟩ else false

private def flipBit {N : ℕ} (t : Fin N) : (Fin N → Bool) ≃ (Fin N → Bool) where
  toFun w := Function.update w t (! w t)
  invFun w := Function.update w t (! w t)
  left_inv w := by ext i; by_cases hi : i = t <;> simp [hi]
  right_inv w := by ext i; by_cases hi : i = t <;> simp [hi]

private lemma stepBet_congr_le {n : ℕ} (X A B : Fin n → Bool) {ω₁ ω₂ : ℕ → Bool} {t s : ℕ}
    (hcongr : ∀ k ≤ t, ω₁ k = ω₂ k) :
    stepBet X A B ω₁ t s = stepBet X A B ω₂ t s := by
  have hstop := stoppedBefore_congr_lt A B (t := t) fun k hk ↦ hcongr k hk.le
  have hhist : ∀ _ : s ≤ t, (∀ j : Fin n, j.1 < t - s → ω₁ (s + j.1) = X j) ↔
      (∀ j : Fin n, j.1 < t - s → ω₂ (s + j.1) = X j) :=
    fun _ ↦ forall_congr' fun j ↦ imp_congr_right fun hj ↦ by rw [hcongr (s + j.1) (by omega)]
  by_cases h₁ : s ≤ t ∧ t - s < n ∧ ¬ stoppedBefore ω₁ A B t ∧
      (∀ j : Fin n, j.1 < t - s → ω₁ (s + j.1) = X j)
  · have h₂ : s ≤ t ∧ t - s < n ∧ ¬ stoppedBefore ω₂ A B t ∧
        (∀ j : Fin n, j.1 < t - s → ω₂ (s + j.1) = X j) :=
      ⟨h₁.1, h₁.2.1, fun hs ↦ h₁.2.2.1 (hstop.mpr hs), (hhist h₁.1).mp h₁.2.2.2⟩
    simp only [stepBet, eq_true h₁, eq_true h₂, ↓reduceDIte, hcongr t le_rfl]
  · have h₂ : ¬ (s ≤ t ∧ t - s < n ∧ ¬ stoppedBefore ω₂ A B t ∧
        (∀ j : Fin n, j.1 < t - s → ω₂ (s + j.1) = X j)) :=
      fun h₂ ↦ h₁ ⟨h₂.1, h₂.2.1, fun hs ↦ h₂.2.2.1 (hstop.mp hs), (hhist h₂.1).mpr h₂.2.2.2⟩
    simp only [stepBet, eq_false h₁, eq_false h₂, ↓reduceDIte]

private lemma stepBet_flip {n N : ℕ} (X A B : Fin n → Bool) (t : Fin N) (w : Fin N → Bool)
    (s : ℕ) :
    stepBet X A B (extendPrefix (flipBit t w)) t.1 s =
      - stepBet X A B (extendPrefix w) t.1 s := by
  have hlt : ∀ k < t.1, extendPrefix (flipBit t w) k = extendPrefix w k := fun k hk ↦ by
    have hkN : k < N := lt_trans hk t.isLt
    have hne : (⟨k, hkN⟩ : Fin N) ≠ t := fun h ↦ Nat.ne_of_lt hk (congrArg Fin.val h)
    simp [extendPrefix, flipBit, hkN, Function.update_of_ne hne]
  have hstop := stoppedBefore_congr_lt A B (t := t.1) hlt
  have hhist : ∀ _ : s ≤ t.1,
      (∀ j : Fin n, j.1 < t.1 - s → extendPrefix (flipBit t w) (s + j.1) = X j) ↔
        (∀ j : Fin n, j.1 < t.1 - s → extendPrefix w (s + j.1) = X j) :=
    fun _ ↦ forall_congr' fun j ↦ imp_congr_right fun hj ↦ by rw [hlt (s + j.1) (by omega)]
  have hat : extendPrefix (flipBit t w) t.1 = ! extendPrefix w t.1 := by
    simp [extendPrefix, flipBit, t.isLt]
  by_cases h₁ : s ≤ t.1 ∧ t.1 - s < n ∧ ¬ stoppedBefore (extendPrefix (flipBit t w)) A B t.1 ∧
      (∀ j : Fin n, j.1 < t.1 - s → extendPrefix (flipBit t w) (s + j.1) = X j)
  · have h₂ : s ≤ t.1 ∧ t.1 - s < n ∧ ¬ stoppedBefore (extendPrefix w) A B t.1 ∧
        (∀ j : Fin n, j.1 < t.1 - s → extendPrefix w (s + j.1) = X j) :=
      ⟨h₁.1, h₁.2.1, fun hs ↦ h₁.2.2.1 (hstop.mpr hs), (hhist h₁.1).mp h₁.2.2.2⟩
    simp only [stepBet, eq_true h₁, eq_true h₂, ↓reduceDIte, hat, bitSign_not_left]; ring
  · have h₂ : ¬ (s ≤ t.1 ∧ t.1 - s < n ∧ ¬ stoppedBefore (extendPrefix w) A B t.1 ∧
        (∀ j : Fin n, j.1 < t.1 - s → extendPrefix w (s + j.1) = X j)) :=
      fun h₂ ↦ h₁ ⟨h₂.1, h₂.2.1, fun hs ↦ h₂.2.2.1 (hstop.mp hs), (hhist h₂.1).mpr h₂.2.2.2⟩
    simp only [stepBet, eq_false h₁, eq_false h₂, ↓reduceDIte, neg_zero]

private lemma betGain_eq_prefixProj {n : ℕ} (X A B : Fin n → Bool) (N : ℕ) (ω : ℕ → Bool) :
    betGain X A B N ω = betGain X A B N (extendPrefix (prefixProj N ω)) := by
  refine Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  refine stepBet_congr_le X A B fun k hk ↦ ?_
  have hkN : k < N := lt_of_le_of_lt hk (Finset.mem_range.mp ht)
  simp [extendPrefix, prefixProj, hkN]

private lemma integrable_betGain {n : ℕ} (X A B : Fin n → Bool) (N : ℕ) :
    Integrable (betGain X A B N) fairCoinMeasure := by
  have heq : betGain X A B N = fun ω ↦ betGain X A B N (extendPrefix (prefixProj N ω)) :=
    funext (betGain_eq_prefixProj X A B N)
  rw [heq]; exact integrable_prefixProj N (fun w ↦ betGain X A B N (extendPrefix w))

private lemma integral_betGain_eq_zero {n : ℕ} (X A B : Fin n → Bool) (N : ℕ) :
    ∫ ω, betGain X A B N ω ∂fairCoinMeasure = 0 := by
  have heq : (fun ω ↦ betGain X A B N ω) =
      fun ω ↦ betGain X A B N (extendPrefix (prefixProj N ω)) :=
    funext (betGain_eq_prefixProj X A B N)
  rw [heq, integral_prefixProj_eq N (fun w ↦ betGain X A B N (extendPrefix w))]
  have hsum : ∑ w : Fin N → Bool, betGain X A B N (extendPrefix w) = 0 := by
    dsimp [betGain]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    let t' : Fin N := ⟨t, Finset.mem_range.mp ht⟩
    have hneg : ∑ w : Fin N → Bool, ∑ s ∈ Finset.range N, stepBet X A B (extendPrefix w) t'.1 s =
        - ∑ w : Fin N → Bool, ∑ s ∈ Finset.range N, stepBet X A B (extendPrefix w) t'.1 s := by
      calc ∑ w : Fin N → Bool, ∑ s ∈ Finset.range N, stepBet X A B (extendPrefix w) t'.1 s
          = ∑ w : Fin N → Bool,
              ∑ s ∈ Finset.range N, stepBet X A B (extendPrefix (flipBit t' w)) t'.1 s := by
            symm; exact Fintype.sum_equiv (flipBit t') _ _ (fun _ ↦ rfl)
        _ = ∑ w : Fin N → Bool,
              (- ∑ s ∈ Finset.range N, stepBet X A B (extendPrefix w) t'.1 s) := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun s _ ↦ stepBet_flip X A B t' w s
        _ = - ∑ w : Fin N → Bool, ∑ s ∈ Finset.range N, stepBet X A B (extendPrefix w) t'.1 s := by
            rw [Finset.sum_neg_distrib]
    linarith
  rw [hsum, zero_div]

private lemma gamblerGain_eq {n : ℕ} (X : Fin n → Bool) (ω : ℕ → Bool) (s L : ℕ)
    (hL : L ≤ n) :
    (∑ m ∈ Finset.range L,
      if hm : m < n ∧ ∀ j : Fin n, j.1 < m → ω (s + j.1) = X j then
        (2 : ℝ) ^ m * bitSign (ω (s + m)) (X ⟨m, hm.1⟩)
      else 0) =
      (if ∀ j : Fin n, j.1 < L → ω (s + j.1) = X j then (2 : ℝ) ^ L else 0) - 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have hLn : L < n := by omega
    by_cases h : ∀ j : Fin n, j.1 < L → ω (s + j.1) = X j
    · by_cases hlast : ω (s + L) = X ⟨L, hLn⟩
      · have hsucc : ∀ j : Fin n, j.1 < L + 1 → ω (s + j.1) = X j := fun j hj ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · exact h j hlt
          · obtain rfl : j = ⟨L, hLn⟩ := Fin.ext heq; exact hlast
        simp only [eq_true hLn, eq_true h, true_and, eq_true hsucc, ↓reduceDIte, ↓reduceIte,
          bitSign, eq_true hlast, pow_succ]
        ring
      · have hnsucc : ¬ (∀ j : Fin n, j.1 < L + 1 → ω (s + j.1) = X j) :=
          fun hall ↦ hlast (hall ⟨L, hLn⟩ (Nat.lt_succ_self L))
        simp only [eq_true hLn, eq_true h, true_and, eq_false hnsucc, ↓reduceDIte, ↓reduceIte,
          bitSign, eq_false hlast]
        ring
    · have hnsucc : ¬ (∀ j : Fin n, j.1 < L + 1 → ω (s + j.1) = X j) :=
        fun hall ↦ h fun j hj ↦ hall j (Nat.lt_succ_of_lt hj)
      simp only [eq_false h, and_false, eq_false hnsucc, ↓reduceDIte, ↓reduceIte]
      ring

private lemma betGain_eq_of_tau_add_le {n : ℕ} {X A B W : Fin n → Bool}
    (hX : X = A ∨ X = B) {N T : ℕ} {ω : ℕ → Bool}
    (hτ : min (firstOccurrence ω A) (firstOccurrence ω B) = (T : ℕ∞))
    (hTN : T + n ≤ N) (hW : appearsAt ω W T) :
    betGain X A B N ω = 2 * (conwayNumber W X : ℝ) - ((T + n : ℕ) : ℝ) := by
  rw [betGain, Finset.sum_comm]
  have hstop_iff : ∀ t : ℕ, ¬ stoppedBefore ω A B t ↔ t < T + n := fun t ↦ by
    rw [stoppedBefore_iff_tau_add_le, hτ]; norm_cast; omega
  have hsplit_s : ∑ s ∈ Finset.range N, ∑ t ∈ Finset.range N, stepBet X A B ω t s =
      ∑ s ∈ Finset.range (T + n), ∑ t ∈ Finset.range N, stepBet X A B ω t s := by
    symm
    refine Finset.sum_subset (Finset.range_mono hTN) fun s _ hnot ↦ Finset.sum_eq_zero fun t _ ↦ ?_
    have hs : T + n ≤ s := by simp [Finset.mem_range] at hnot; omega
    dsimp only [stepBet]; split_ifs with h
    · exfalso; have hlt := (hstop_iff t).mp h.2.2.1; omega
    · rfl
  rw [hsplit_s]
  have hinner : ∀ s ∈ Finset.range (T + n),
      ∑ t ∈ Finset.range N, stepBet X A B ω t s =
        (if ∀ j : Fin n, j.1 < min n (T + n - s) → ω (s + j.1) = X j then
          (2 : ℝ) ^ min n (T + n - s) else 0) - 1 := by
    intro s hs; have hs_lt : s < T + n := Finset.mem_range.mp hs
    let L : ℕ := min n (T + n - s)
    have hL_le : L ≤ n := min_le_left _ _
    have hsL_le : s + L ≤ N := by have : L ≤ T + n - s := min_le_right _ _; omega
    have hsub : Finset.Ico s (s + L) ⊆ Finset.range N := fun t ht ↦
      Finset.mem_range.mpr (by rw [Finset.mem_Ico] at ht; omega)
    have hIco : ∑ t ∈ Finset.range N, stepBet X A B ω t s =
        ∑ t ∈ Finset.Ico s (s + L), stepBet X A B ω t s := by
      symm; refine Finset.sum_subset hsub fun t _ hnot ↦ ?_
      rw [Finset.mem_Ico] at hnot; dsimp only [stepBet]; split_ifs with h
      · exfalso; have hlt := (hstop_iff t).mp h.2.2.1
        have hLt : t - s < L := lt_min h.2.1 (by omega); exact hnot ⟨h.1, by omega⟩
      · rfl
    rw [hIco, Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]
    have hcongr : ∑ m ∈ Finset.range L, stepBet X A B ω (s + m) s =
        ∑ m ∈ Finset.range L,
          if hm : m < n ∧ ∀ j : Fin n, j.1 < m → ω (s + j.1) = X j then
            (2 : ℝ) ^ m * bitSign (ω (s + m)) (X ⟨m, hm.1⟩)
          else 0 := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_lt : m < L := Finset.mem_range.mp hm
      have hm_stop : ¬ stoppedBefore ω A B (s + m) := by
        rw [hstop_iff]; have : L ≤ T + n - s := min_le_right _ _; omega
      dsimp only [stepBet]; simp only [Nat.add_sub_cancel_left]
      by_cases h₂ : m < n ∧ ∀ j : Fin n, j.1 < m → ω (s + j.1) = X j
      · have h₁ : s ≤ s + m ∧ m < n ∧ ¬ stoppedBefore ω A B (s + m) ∧
            (∀ j : Fin n, j.1 < m → ω (s + j.1) = X j) :=
          ⟨Nat.le_add_right s m, h₂.1, hm_stop, h₂.2⟩
        simp only [eq_true h₁, eq_true h₂, ↓reduceDIte]
      · have h₁ : ¬ (s ≤ s + m ∧ m < n ∧ ¬ stoppedBefore ω A B (s + m) ∧
            (∀ j : Fin n, j.1 < m → ω (s + j.1) = X j)) :=
          fun h₁ ↦ h₂ ⟨h₁.2.1, h₁.2.2.2⟩
        simp only [eq_false h₁, eq_false h₂, ↓reduceDIte]
    rw [hcongr]; exact gamblerGain_eq X ω s L hL_le
  rw [Finset.sum_congr rfl hinner, Finset.sum_range_add]
  have hbefore : ∀ s ∈ Finset.range T,
      (if ∀ j : Fin n, j.1 < min n (T + n - s) → ω (s + j.1) = X j then
        (2 : ℝ) ^ min n (T + n - s) else 0) - 1 = -1 := by
    intro s hs; have hs_lt : s < T := Finset.mem_range.mp hs
    have hnot : ¬ (∀ j : Fin n, j.1 < min n (T + n - s) → ω (s + j.1) = X j) := by
      intro hall; have hmin : min n (T + n - s) = n := min_eq_left (by omega)
      have happ : appearsAt ω X s :=
        (appearsAt_iff _ _ _).mpr fun j ↦ hall j (by rw [hmin]; exact j.isLt)
      have hle : min (firstOccurrence ω A) (firstOccurrence ω B) ≤ (s : ℕ∞) := by
        rcases hX with rfl | rfl
        · exact (min_le_left _ _).trans (firstOccurrence_le_coe happ)
        · exact (min_le_right _ _).trans (firstOccurrence_le_coe happ)
      rw [hτ] at hle; have hNat : T ≤ s := Nat.cast_le.mp hle; omega
    simp only [hnot, ↓reduceIte]; ring
  rw [Finset.sum_congr rfl hbefore, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hafter : ∑ i ∈ Finset.range n,
      ((if ∀ j : Fin n, j.1 < min n (T + n - (T + i)) → ω ((T + i) + j.1) = X j then
        (2 : ℝ) ^ min n (T + n - (T + i)) else 0) - 1) =
      2 * (conwayNumber W X : ℝ) - (n : ℝ) := by
    have hfin : ∑ i ∈ Finset.range n,
        ((if ∀ j : Fin n, j.1 < min n (T + n - (T + i)) → ω ((T + i) + j.1) = X j then
          (2 : ℝ) ^ min n (T + n - (T + i)) else 0) - 1) =
        ∑ i : Fin n, ((if conwayMatch W X i then 2 * (2 : ℝ) ^ (n - 1 - i.1) else 0) - 1) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmin : min n (T + n - (T + i.1)) = n - i.1 := by
        rw [show T + n - (T + i.1) = n - i.1 by omega]; exact min_eq_right (Nat.sub_le n i.1)
      have hmatch : (∀ j : Fin n, j.1 < n - i.1 → ω (T + i.1 + j.1) = X j) ↔
          conwayMatch W X i := by
        rw [conwayMatch_iff]; constructor
        · intro h j
          have hW' := (appearsAt_iff ω W T).mp hW ⟨i.1 + j.1, by omega⟩
          simpa [Fin.val_mk, add_assoc] using (hW'.symm.trans (by
            rw [← add_assoc]; exact h ⟨j.1, by omega⟩ (by dsimp; omega)))
        · intro h j hj
          have hW' := (appearsAt_iff ω W T).mp hW ⟨i.1 + j.1, by omega⟩
          dsimp only [Fin.val_mk] at hW'; rw [add_assoc, hW']; exact h ⟨j.1, by omega⟩
      have hpow : (2 : ℝ) ^ (n - i.1) = 2 * (2 : ℝ) ^ (n - 1 - i.1) := by
        rw [show n - i.1 = (n - 1 - i.1) + 1 by omega, pow_succ']
      congr 1; simp only [hmin, hpow]; exact if_congr hmatch rfl rfl
    rw [hfin, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    congr 1; rw [conwayNumber_def]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [conwayDelta_def]; split_ifs <;> simp [mul_comm]
  rw [hafter, Nat.cast_add]; ring

private lemma abs_betGain_le {n : ℕ} (X A B : Fin n → Bool) (N : ℕ) (ω : ℕ → Bool) :
    |betGain X A B N ω| ≤ (N : ℝ) * (2 : ℝ) ^ n := by
  rw [betGain, Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hs : ∀ s ∈ Finset.range N,
      |∑ t ∈ Finset.range N, stepBet X A B ω t s| ≤ (2 : ℝ) ^ n := by
    intro s _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ t ∈ Finset.range N,
        |stepBet X A B ω t s| ≤ if s ≤ t ∧ t - s < n then (2 : ℝ) ^ (t - s) else 0 := by
      intro t _; dsimp only [stepBet]; split_ifs with h₁ h₂
      · rw [abs_mul, abs_of_nonneg (by positivity), abs_bitSign, mul_one]
      · exfalso; exact h₂ ⟨h₁.1, h₁.2.1⟩
      · simp
      · simp
    refine (Finset.sum_le_sum hterm).trans ?_
    have hsum : ∑ t ∈ Finset.range N, (if s ≤ t ∧ t - s < n then (2 : ℝ) ^ (t - s) else 0) ≤
        ∑ t ∈ Finset.Ico s (s + n), (2 : ℝ) ^ (t - s) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
      intro t ht; rw [Finset.mem_filter] at ht; rw [Finset.mem_Ico]; omega
    refine hsum.trans ?_
    rw [Finset.sum_Ico_eq_sum_range]; simp_rw [add_tsub_cancel_left]
    have hgeom : ∑ m ∈ Finset.range n, (2 : ℕ) ^ m ≤ 2 ^ n := by
      rw [Nat.geomSum_eq (by norm_num : 1 < 2)]; simp only [Nat.reduceSub, Nat.div_one]
      exact Nat.sub_le _ _
    exact_mod_cast hgeom
  calc ∑ s ∈ Finset.range N, |∑ t ∈ Finset.range N, stepBet X A B ω t s|
      ≤ ∑ _s ∈ Finset.range N, (2 : ℝ) ^ n := Finset.sum_le_sum hs
    _ = (N : ℝ) * (2 : ℝ) ^ n := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma conway_expected_identity {n : ℕ} (hn : 1 ≤ n) {X A B : Fin n → Bool}
    (hne : A ≠ B) (hX : X = A ∨ X = B) :
    2 * (conwayNumber A X : ℝ) * penneyAnteWinProb A B +
      2 * (conwayNumber B X : ℝ) * penneyAnteWinProb B A =
        ∫ ω, (((min (firstOccurrence ω A) (firstOccurrence ω B)).toNat + n : ℕ) : ℝ)
          ∂fairCoinMeasure := by
  let τ : (ℕ → Bool) → ℕ∞ := fun ω ↦ min (firstOccurrence ω A) (firstOccurrence ω B)
  let fA := (appearsBefore A B).indicator (fun _ : ℕ → Bool ↦ 2 * (conwayNumber A X : ℝ))
  let fB := (appearsBefore B A).indicator (fun _ : ℕ → Bool ↦ 2 * (conwayNumber B X : ℝ))
  let fT := (appearsBefore A B ∪ appearsBefore B A).indicator
    (fun ω : ℕ → Bool ↦ (((τ ω).toNat + n : ℕ) : ℝ))
  let limitFn : (ℕ → Bool) → ℝ := fA + fB - fT
  have hdisj : Disjoint (appearsBefore A B) (appearsBefore B A) := by
    rw [Set.disjoint_left]; intro ω h₁ h₂; rw [mem_appearsBefore_iff] at h₁ h₂
    exact (lt_trans h₁ h₂).false
  have hmeas_AB := measurableSet_appearsBefore A B
  have hmeas_BA := measurableSet_appearsBefore B A
  have hint_tau : Integrable (fun ω ↦ (((τ ω).toNat + n : ℕ) : ℝ)) fairCoinMeasure := by
    rw [show (fun ω ↦ (((τ ω).toNat + n : ℕ) : ℝ)) = fun ω ↦ ((τ ω).toNat : ℝ) + (n : ℝ) from
      funext fun ω ↦ by push_cast; rfl]
    exact (integrable_tau_toNat hn A B).add (integrable_const (n : ℝ))
  have hint_fA : Integrable fA fairCoinMeasure := (integrable_const _).indicator hmeas_AB
  have hint_fB : Integrable fB fairCoinMeasure := (integrable_const _).indicator hmeas_BA
  have hint_fT : Integrable fT fairCoinMeasure := hint_tau.indicator (hmeas_AB.union hmeas_BA)
  have hint_limit : Integrable limitFn fairCoinMeasure := (hint_fA.add hint_fB).sub hint_fT
  have hint_eq : ∫ ω, limitFn ω ∂fairCoinMeasure =
      2 * (conwayNumber A X : ℝ) * penneyAnteWinProb A B +
        2 * (conwayNumber B X : ℝ) * penneyAnteWinProb B A -
        ∫ ω, (((τ ω).toNat + n : ℕ) : ℝ) ∂fairCoinMeasure := by
    have h1 : ∫ ω, fA ω ∂fairCoinMeasure =
        2 * (conwayNumber A X : ℝ) * penneyAnteWinProb A B := by
      rw [integral_indicator_const _ hmeas_AB, smul_eq_mul, penneyAnteWinProb_def, mul_comm]
    have h2 : ∫ ω, fB ω ∂fairCoinMeasure =
        2 * (conwayNumber B X : ℝ) * penneyAnteWinProb B A := by
      rw [integral_indicator_const _ hmeas_BA, smul_eq_mul, penneyAnteWinProb_def, mul_comm]
    have h3 : ∫ ω, fT ω ∂fairCoinMeasure =
        ∫ ω, (((τ ω).toNat + n : ℕ) : ℝ) ∂fairCoinMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr (fairCoinMeasure_appearsBefore_union_compl hn hne)] with ω hω
      exact Set.indicator_of_mem hω _
    change ∫ ω, (fA + fB) ω - fT ω ∂fairCoinMeasure = _
    rw [integral_sub (hint_fA.add hint_fB) hint_fT]
    change (∫ ω, fA ω + fB ω ∂fairCoinMeasure) - ∫ ω, fT ω ∂fairCoinMeasure = _
    rw [integral_add hint_fA hint_fB, h1, h2, h3]
  let S : ℕ → Set (ℕ → Bool) := fun N ↦ {ω | τ ω + (n : ℕ∞) ≤ (N : ℕ∞)}
  have hmeas_S : ∀ N : ℕ, MeasurableSet (S N) := fun N ↦ by
    by_cases hN : n ≤ N
    · have heq : S N = {ω | τ ω ≤ ((N - n : ℕ) : ℕ∞)} := by
        ext ω; simp only [S, Set.mem_ofPred_eq]
        cases hτ : τ ω with | top => simp | coe m => norm_cast; omega
      rw [heq]; exact measurableSet_min_le_coe A B (N - n)
    · have heq : S N = ∅ := by
        ext ω; simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hle; cases hτ : τ ω with
        | top => rw [hτ, top_add] at hle; exact ENat.natCast_ne_top N (top_unique hle)
        | coe m => rw [hτ] at hle; norm_cast at hle; omega
      rw [heq]; exact MeasurableSet.empty
  have hS_ind_tendsto :
      Tendsto (fun N : ℕ ↦ ∫ ω, (S N).indicator limitFn ω ∂fairCoinMeasure)
        atTop (𝓝 (∫ ω, limitFn ω ∂fairCoinMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ |limitFn ω|)
      (fun N ↦ hint_limit.aestronglyMeasurable.indicator (hmeas_S N)) hint_limit.abs
      (fun N ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; by_cases hmem : ω ∈ S N
        · rw [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem, abs_zero]; exact abs_nonneg _) ?_
    filter_upwards [ae_firstOccurrence_lt_top hn A] with ω hA
    have hlt : τ ω < ⊤ := lt_of_le_of_lt (min_le_left _ _) hA
    let T := (τ ω).toNat
    have hT : τ ω = (T : ℕ∞) := (ENat.natCast_toNat (ne_of_lt hlt)).symm
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨T + n, fun N hN ↦ ?_⟩)
    symm; refine Set.indicator_of_mem (s := S N) ?_ limitFn
    change τ ω + (n : ℕ∞) ≤ (N : ℕ∞)
    rw [hT, ← Nat.cast_add]; exact Nat.cast_le.mpr hN
  have hbet_on_S : ∀ N : ℕ, ∀ ω ∈ S N, betGain X A B N ω = limitFn ω := by
    intro N ω hω; simp only [S, Set.mem_ofPred_eq] at hω
    have hne_top : τ ω ≠ ⊤ := fun ht ↦ by
      rw [ht, top_add] at hω; exact ENat.natCast_ne_top N (top_unique hω)
    let T := (τ ω).toNat
    have hT : τ ω = (T : ℕ∞) := (ENat.natCast_toNat hne_top).symm
    have hTN : T + n ≤ N := by rw [hT] at hω; exact_mod_cast hω
    rcases lt_trichotomy (firstOccurrence ω A) (firstOccurrence ω B) with hAB | hEq | hBA
    · have hminA : firstOccurrence ω A = (T : ℕ∞) := (min_eq_left hAB.le).symm.trans hT
      rw [betGain_eq_of_tau_add_le hX hT hTN (firstOccurrence_eq_coe_iff.mp hminA).1]
      have hm := (mem_appearsBefore_iff A B ω).mpr hAB
      dsimp [limitFn, fA, fB, fT]; simp [T, hm, Set.disjoint_left.mp hdisj hm]
    · exfalso
      have hminA : firstOccurrence ω A = (T : ℕ∞) :=
        (show τ ω = firstOccurrence ω A by simp [τ, hEq]).symm.trans hT
      exact firstOccurrence_ne_of_ne hne T hminA (hEq.symm.trans hminA)
    · have hminB : firstOccurrence ω B = (T : ℕ∞) := (min_eq_right hBA.le).symm.trans hT
      rw [betGain_eq_of_tau_add_le hX hT hTN (firstOccurrence_eq_coe_iff.mp hminB).1]
      have hm := (mem_appearsBefore_iff B A ω).mpr hBA
      dsimp [limitFn, fA, fB, fT]; simp [T, hm, Set.disjoint_left.mp hdisj.symm hm]
  have hS_split : ∀ N : ℕ,
      ∫ ω, (S N).indicator limitFn ω ∂fairCoinMeasure =
        - ∫ ω, (S N)ᶜ.indicator (betGain X A B N) ω ∂fairCoinMeasure := fun N ↦ by
    have hfun : betGain X A B N =
        fun ω ↦ (S N).indicator limitFn ω + (S N)ᶜ.indicator (betGain X A B N) ω := by
      ext ω; by_cases hmem : ω ∈ S N
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem),
          add_zero, hbet_on_S N ω hmem]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_mem hmem, zero_add]
    have h0 := integral_betGain_eq_zero X A B N
    rw [hfun, integral_add (hint_limit.indicator (hmeas_S N))
      ((integrable_betGain X A B N).indicator (hmeas_S N).compl)] at h0
    linarith
  have htail_tendsto :
      Tendsto (fun N : ℕ ↦ - ∫ ω, (S N)ᶜ.indicator (betGain X A B N) ω ∂fairCoinMeasure)
        atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_le : ∀ N : ℕ,
        ‖- ∫ ω, (S N)ᶜ.indicator (betGain X A B N) ω ∂fairCoinMeasure‖ ≤
          ((N : ℝ) * fairCoinMeasure.real (S N)ᶜ) * (2 : ℝ) ^ n := fun N ↦ by
      rw [norm_neg]
      have hbound : ∀ ω : ℕ → Bool, ‖(S N)ᶜ.indicator (betGain X A B N) ω‖ ≤
          (S N)ᶜ.indicator (fun _ ↦ (N : ℝ) * (2 : ℝ) ^ n) ω := fun ω ↦ by
        by_cases hmem : ω ∈ (S N)ᶜ
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Real.norm_eq_abs]
          exact abs_betGain_le X A B N ω
        · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, norm_zero]
      calc ‖∫ ω, (S N)ᶜ.indicator (betGain X A B N) ω ∂fairCoinMeasure‖
          ≤ ∫ ω, ‖(S N)ᶜ.indicator (betGain X A B N) ω‖ ∂fairCoinMeasure :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ ω, (S N)ᶜ.indicator (fun _ ↦ (N : ℝ) * (2 : ℝ) ^ n) ω ∂fairCoinMeasure :=
            integral_mono ((integrable_betGain X A B N).indicator (hmeas_S N).compl).norm
              ((integrable_const _).indicator (hmeas_S N).compl) hbound
        _ = ((N : ℝ) * fairCoinMeasure.real (S N)ᶜ) * (2 : ℝ) ^ n := by
            rw [integral_indicator_const _ (hmeas_S N).compl, smul_eq_mul]; ring
    have hS_compl_eq : ∀ N : ℕ,
        (S N)ᶜ = {ω : ℕ → Bool | (N : ℕ∞) < τ ω + (n : ℕ∞)} := fun N ↦ by ext ω; simp [S]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ ↦ norm_nonneg _) hnorm_le
    simp_rw [hS_compl_eq]; simpa using (tendsto_nat_mul_tail_zero hn A B).mul_const ((2 : ℝ) ^ n)
  have hS_tendsto' :
      Tendsto (fun N : ℕ ↦ ∫ ω, (S N).indicator limitFn ω ∂fairCoinMeasure) atTop (𝓝 0) := by
    simpa only [hS_split] using htail_tendsto
  have hzero := tendsto_nhds_unique hS_ind_tendsto hS_tendsto'
  rw [hint_eq] at hzero; dsimp only [τ] at hzero; linarith

private lemma autocorr_sub_pos {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → Bool} (hne : A ≠ B) :
    (0 : ℝ) < ((autocorrelation A - conwayNumber A B : ℕ) : ℝ) := by
  exact_mod_cast Nat.sub_pos_of_lt (conwayNumber_lt_autocorrelation hn hne)

/-- Conway's algorithm (``, Proposition 2.3): winning probability of
`A` against `B` in terms of Conway numbers. -/
theorem penneyAnteWinProb_eq_conway {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → Bool} (hne : A ≠ B) :
    penneyAnteWinProb A B =
      ((autocorrelation B - conwayNumber B A : ℕ) : ℝ) /
        (((autocorrelation B - conwayNumber B A : ℕ) : ℝ) +
          ((autocorrelation A - conwayNumber A B : ℕ) : ℝ)) := by
  have hA := conway_expected_identity hn hne (Or.inl rfl)
  have hB := conway_expected_identity hn hne (Or.inr rfl)
  have hdiff : 2 * ((autocorrelation A : ℝ) - (conwayNumber A B : ℝ)) * penneyAnteWinProb A B =
      2 * ((autocorrelation B : ℝ) - (conwayNumber B A : ℝ)) * penneyAnteWinProb B A := by
    rw [autocorrelation_def, autocorrelation_def]; linarith
  have hdA_pos := autocorr_sub_pos hn hne
  have hdB_pos := autocorr_sub_pos hn hne.symm
  rw [← Nat.cast_sub (conwayNumber_lt_autocorrelation hn hne).le,
    ← Nat.cast_sub (conwayNumber_lt_autocorrelation hn hne.symm).le] at hdiff
  have hdiff' : ((autocorrelation A - conwayNumber A B : ℕ) : ℝ) * penneyAnteWinProb A B =
      ((autocorrelation B - conwayNumber B A : ℕ) : ℝ) * penneyAnteWinProb B A := by linarith
  have hsum := penneyAnteWinProb_add_symm hn hne
  rw [eq_div_iff (by linarith : ((autocorrelation B - conwayNumber B A : ℕ) : ℝ) +
      ((autocorrelation A - conwayNumber A B : ℕ) : ℝ) ≠ 0)]
  calc penneyAnteWinProb A B * (((autocorrelation B - conwayNumber B A : ℕ) : ℝ) +
          ((autocorrelation A - conwayNumber A B : ℕ) : ℝ))
      = ((autocorrelation B - conwayNumber B A : ℕ) : ℝ) * penneyAnteWinProb A B +
          ((autocorrelation A - conwayNumber A B : ℕ) : ℝ) * penneyAnteWinProb A B := by ring
    _ = ((autocorrelation B - conwayNumber B A : ℕ) : ℝ) *
          (penneyAnteWinProb A B + penneyAnteWinProb B A) := by rw [hdiff']; ring
    _ = ((autocorrelation B - conwayNumber B A : ℕ) : ℝ) := by rw [hsum, mul_one]

/-- Every string `A` has strictly positive probability of appearing before any distinct
string `B`. -/
theorem penneyAnteWinProb_pos {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → Bool} (hne : A ≠ B) :
    0 < penneyAnteWinProb A B := by
  rw [penneyAnteWinProb_eq_conway hn hne]
  exact div_pos (autocorr_sub_pos hn hne.symm)
    (add_pos (autocorr_sub_pos hn hne.symm) (autocorr_sub_pos hn hne))

/-- Conway's algorithm winning probability formula written with real subtraction. -/
theorem penneyAnteWinProb_eq_conway_sub {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → Bool} (hne : A ≠ B) :
    penneyAnteWinProb A B =
      ((autocorrelation B : ℝ) - (conwayNumber B A : ℝ)) /
        (((autocorrelation B : ℝ) - (conwayNumber B A : ℝ)) +
          ((autocorrelation A : ℝ) - (conwayNumber A B : ℝ))) := by
  rw [penneyAnteWinProb_eq_conway hn hne,
    Nat.cast_sub (conwayNumber_lt_autocorrelation hn hne).le,
    Nat.cast_sub (conwayNumber_lt_autocorrelation hn hne.symm).le]

/-- Conway's algorithm (``, Proposition 2.3): winning odds of `A`
against `B`. -/
theorem penneyAnteOdds_eq_conway {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → Bool} (hne : A ≠ B) :
    penneyAnteOdds A B =
      ((autocorrelation B - conwayNumber B A : ℕ) : ℝ) /
        ((autocorrelation A - conwayNumber A B : ℕ) : ℝ) := by
  rw [penneyAnteOdds_def, penneyAnteWinProb_eq_conway hn hne,
    penneyAnteWinProb_eq_conway hn hne.symm]
  have hdA_pos := autocorr_sub_pos hn hne
  have hdB_pos := autocorr_sub_pos hn hne.symm
  field_simp; ring

/-- Conway's algorithm odds formula written with real subtraction. -/
theorem penneyAnteOdds_eq_conway_sub {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → Bool} (hne : A ≠ B) :
    penneyAnteOdds A B =
      ((autocorrelation B : ℝ) - (conwayNumber B A : ℝ)) /
        ((autocorrelation A : ℝ) - (conwayNumber A B : ℝ)) := by
  rw [penneyAnteOdds_eq_conway hn hne,
    Nat.cast_sub (conwayNumber_lt_autocorrelation hn hne).le,
    Nat.cast_sub (conwayNumber_lt_autocorrelation hn hne.symm).le]

/-- Reciprocal symmetry of Penney-Ante odds for distinct strings `A ≠ B`. -/
theorem penneyAnteOdds_symm {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → Bool} (hne : A ≠ B) :
    penneyAnteOdds A B = (penneyAnteOdds B A)⁻¹ := by
  rw [penneyAnteOdds_eq_conway hn hne, penneyAnteOdds_eq_conway hn hne.symm, inv_div]

/-- Combined statement of Conway's algorithm (``, Proposition 2.3). -/
theorem conway_algorithm {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → Bool} (hne : A ≠ B) :
    penneyAnteWinProb A B + penneyAnteWinProb B A = 1 ∧
      0 < penneyAnteWinProb A B ∧
      penneyAnteWinProb A B =
        ((autocorrelation B - conwayNumber B A : ℕ) : ℝ) /
          (((autocorrelation B - conwayNumber B A : ℕ) : ℝ) +
            ((autocorrelation A - conwayNumber A B : ℕ) : ℝ)) ∧
      penneyAnteOdds A B =
        ((autocorrelation B - conwayNumber B A : ℕ) : ℝ) /
          ((autocorrelation A - conwayNumber A B : ℕ) : ℝ) ∧
      penneyAnteOdds A B = (penneyAnteOdds B A)⁻¹ :=
  ⟨penneyAnteWinProb_add_symm hn hne, penneyAnteWinProb_pos hn hne,
    penneyAnteWinProb_eq_conway hn hne, penneyAnteOdds_eq_conway hn hne,
    penneyAnteOdds_symm hn hne⟩

end LiGamblerTelescoping

section SmallLengthExact

/-- Computable rational expression for Conway's winning probability of `A` against `B`. -/
def conwayWinProbRat {n : ℕ} (A B : Fin n → Bool) : ℚ :=
  ((autocorrelation B - conwayNumber B A : ℕ) : ℚ) /
    (((autocorrelation B - conwayNumber B A : ℕ) : ℚ) +
      ((autocorrelation A - conwayNumber A B : ℕ) : ℚ))

/-- Definitional expansion of `conwayWinProbRat`. -/
lemma conwayWinProbRat_def {n : ℕ} (A B : Fin n → Bool) :
    conwayWinProbRat A B =
      ((autocorrelation B - conwayNumber B A : ℕ) : ℚ) /
        (((autocorrelation B - conwayNumber B A : ℕ) : ℚ) +
          ((autocorrelation A - conwayNumber A B : ℕ) : ℚ)) := by rfl

/-- Exact rational evaluation of `penneyAnteWinProb A B` for distinct strings `A ≠ B`. -/
theorem penneyAnteWinProb_eq_rat {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → Bool} (hne : A ≠ B) :
    penneyAnteWinProb A B = (conwayWinProbRat A B : ℝ) := by
  rw [penneyAnteWinProb_eq_conway hn hne, conwayWinProbRat_def]; push_cast; rfl

/-- Player I's worst-case winning probability and Player II's best-response winning probability
against any string `A` of length `n ≥ 1` sum to `1`. -/
theorem playerIWorstWinProb_add_playerIIBestWinProb {n : ℕ} (hn : 1 ≤ n) (A : Fin n → Bool) :
    playerIWorstWinProb hn A + playerIIBestWinProb hn A = 1 := by
  obtain ⟨B₁, hB₁_ne, hB₁⟩ := exists_eq_playerIWorstWinProb hn A
  obtain ⟨B₂, hB₂_ne, hB₂⟩ := exists_eq_playerIIBestWinProb hn A
  have hle₁ : penneyAnteWinProb A B₁ ≤ penneyAnteWinProb A B₂ := by
    rw [← hB₁]; exact playerIWorstWinProb_le hn hB₂_ne
  have hle₂ : penneyAnteWinProb B₁ A ≤ penneyAnteWinProb B₂ A := by
    rw [← hB₂]; exact le_playerIIBestWinProb hn hB₁_ne
  have hs₁ := penneyAnteWinProb_add_symm hn hB₁_ne.symm
  have hs₂ := penneyAnteWinProb_add_symm hn hB₂_ne.symm
  linarith

private def cMatchNat {n : ℕ} (A B : Fin n → Bool) (i : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    if h : i + k < n then (A ⟨i + k, h⟩ == B ⟨k, by omega⟩) && cMatchNat A B i k
    else false

private lemma cMatchNat_eq_true {n : ℕ} (A B : Fin n → Bool) (i : Fin n) (k : ℕ)
    (hk : k ≤ n - i.1) :
    cMatchNat A B i.1 k = true ↔
      ∀ j : Fin n, (hj : j.1 < k) → A ⟨i.1 + j.1, by omega⟩ = B j := by
  induction k with
  | zero => simp [cMatchNat]
  | succ k ih =>
    have hik : i.1 + k < n := by omega
    simp only [cMatchNat, hik, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq, ih (by omega)]
    constructor
    · rintro ⟨hlast, hprev⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact hprev j hlt
      · exact (congrArg A (Fin.ext (by dsimp; omega))).trans
          (hlast.trans (congrArg B (Fin.ext heq.symm)))
    · intro hall
      exact ⟨hall ⟨k, by omega⟩ (Nat.lt_succ_self k), fun j hj ↦ hall j (Nat.lt_succ_of_lt hj)⟩

private def cNumNat {n : ℕ} (A B : Fin n → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    cNumNat A B k +
      if k < n then if cMatchNat A B k (n - k) then 2 ^ (n - 1 - k) else 0 else 0

private lemma cNumNat_eq {n : ℕ} (A B : Fin n → Bool) :
    cNumNat A B n = conwayNumber A B := by
  have hrec : ∀ m ≤ n, cNumNat A B m =
      ∑ k ∈ Finset.range m,
        if hk : k < n then conwayDelta A B ⟨k, hk⟩ * 2 ^ (n - 1 - k) else 0 := by
    intro m hm
    induction m with
    | zero => simp [cNumNat]
    | succ m ih =>
      have hmn : m < n := by omega
      rw [cNumNat, ih (by omega), Finset.sum_range_succ]
      simp only [hmn, ↓reduceIte, ↓reduceDIte]
      congr 1
      have hiff : cMatchNat A B m (n - m) = true ↔ conwayMatch A B ⟨m, hmn⟩ := by
        rw [cMatchNat_eq_true A B ⟨m, hmn⟩ (n - m) le_rfl, conwayMatch_iff]
        exact ⟨fun h j ↦ h ⟨j.1, by omega⟩ j.isLt, fun h j hj ↦ h ⟨j.1, hj⟩⟩
      rw [conwayDelta_def]
      split_ifs with h₁ h₂ h₃
      · simp
      · exact absurd (hiff.mp h₁) h₂
      · exact absurd (hiff.mpr h₃) h₁
      · simp
  rw [hrec n le_rfl, conwayNumber_def, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [i.isLt]

private def cDiff {n : ℕ} (A B : Fin n → Bool) : ℕ :=
  cNumNat B B n - cNumNat B A n

private def cDen {n : ℕ} (A B : Fin n → Bool) : ℕ :=
  cDiff A B + cDiff B A

private lemma cDiff_eq {n : ℕ} (A B : Fin n → Bool) :
    cDiff A B = autocorrelation B - conwayNumber B A := by
  rw [cDiff, autocorrelation_def, cNumNat_eq, cNumNat_eq]

private lemma cDen_pos {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → Bool} (hne : A ≠ B) :
    0 < cDen A B := by
  rw [cDen, cDiff_eq, cDiff_eq]
  have h1 := Nat.sub_pos_of_lt (conwayNumber_lt_autocorrelation hn hne.symm)
  omega

private lemma penneyAnteWinProb_eq_cDiff_div {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → Bool}
    (hne : A ≠ B) : penneyAnteWinProb A B = (cDiff A B : ℝ) / (cDen A B : ℝ) := by
  rw [penneyAnteWinProb_eq_conway hn hne, cDen, cDiff_eq, cDiff_eq]; push_cast; rfl

private def forallWordBool : (n : ℕ) → ((Fin n → Bool) → Bool) → Bool
  | 0, P => P (fun i ↦ absurd i.isLt (Nat.not_lt_zero i.1))
  | n + 1, P =>
    forallWordBool n (fun w ↦ P (Fin.cons true w)) &&
      forallWordBool n (fun w ↦ P (Fin.cons false w))

private lemma forallWordBool_eq_true {n : ℕ} (P : (Fin n → Bool) → Bool)
    (h : forallWordBool n P = true) (w : Fin n → Bool) : P w = true := by
  induction n with
  | zero =>
    have heq : w = fun i ↦ absurd i.isLt (Nat.not_lt_zero i.1) := by
      funext i; exact absurd i.isLt (Nat.not_lt_zero i.1)
    simpa [forallWordBool, heq] using h
  | succ n ih =>
    simp only [forallWordBool, Bool.and_eq_true] at h
    rw [← Fin.cons_self_tail w]
    cases hw0 : w 0
    · exact ih _ h.2 (Fin.tail w)
    · exact ih _ h.1 (Fin.tail w)

private lemma wp3 {B A : Fin 3 → Bool} (p q : ℕ) {r : ℝ}
    (hne : B ≠ A := by decide) (hq : 0 < q := by omega)
    (hpq : cDiff B A * q = p * cDen B A := by decide)
    (hr : (p : ℝ) / q = r := by norm_num) : penneyAnteWinProb B A = r := by
  rw [penneyAnteWinProb_eq_cDiff_div (by omega) hne, ← hr, div_eq_div_iff]
  · exact_mod_cast hpq
  · exact_mod_cast (cDen_pos (by omega) hne).ne'
  · exact_mod_cast hq.ne'

private lemma bestResp {n : ℕ} (hn : 1 ≤ n) {A B₀ : Fin n → Bool} (p q : ℕ) {r : ℝ}
    (hne₀ : B₀ ≠ A := by decide) (hq : 0 < q := by omega)
    (hit : cDiff B₀ A * q = p * cDen B₀ A := by decide)
    (hle : forallWordBool n (fun B ↦
      decide (B = A ∨ cDiff B A * q ≤ p * cDen B A)) = true := by decide)
    (huniq : forallWordBool n (fun B ↦
      decide (B = A ∨ cDiff B A * q ≠ p * cDen B A ∨ B = B₀)) = true := by decide)
    (hr : (p : ℝ) / q = r := by norm_num) :
    playerIIBestWinProb hn A = r ∧ ∀ B : Fin n → Bool, IsBestResponseII A B ↔ B = B₀ := by
  have hle_B : ∀ B : Fin n → Bool, B ≠ A → penneyAnteWinProb B A ≤ r := by
    intro B hne
    have hm := of_decide_eq_true (forallWordBool_eq_true _ hle B)
    rcases hm with rfl | hmul
    · exact absurd rfl hne
    · rw [penneyAnteWinProb_eq_cDiff_div hn hne, ← hr, div_le_div_iff₀]
      · exact_mod_cast hmul
      · exact_mod_cast cDen_pos hn hne
      · exact_mod_cast hq
  have hit_B₀ : penneyAnteWinProb B₀ A = r := by
    rw [penneyAnteWinProb_eq_cDiff_div hn hne₀, ← hr, div_eq_div_iff]
    · exact_mod_cast hit
    · exact_mod_cast (cDen_pos hn hne₀).ne'
    · exact_mod_cast hq.ne'
  refine ⟨le_antisymm ((playerIIBestWinProb_le_iff hn A r).mpr hle_B)
      (hit_B₀.symm.trans_le (le_playerIIBestWinProb hn hne₀)), fun B ↦ ?_⟩
  rw [isBestResponseII_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨hne, hmax⟩
    have heq : penneyAnteWinProb B A = r :=
      le_antisymm (hle_B B hne) (hit_B₀.symm.trans_le (hmax B₀ hne₀))
    rw [penneyAnteWinProb_eq_cDiff_div hn hne, ← hr, div_eq_div_iff] at heq
    · have hmul : cDiff B A * q = p * cDen B A := by exact_mod_cast heq
      rcases of_decide_eq_true (forallWordBool_eq_true _ huniq B) with rfl | hneq | rfl
      · exact absurd rfl hne
      · exact absurd hmul hneq
      · rfl
    · exact_mod_cast (cDen_pos hn hne).ne'
    · exact_mod_cast hq.ne'
  · rintro rfl; exact ⟨hne₀, fun B' hne' ↦ (hle_B B' hne').trans_eq hit_B₀.symm⟩

/-- Complete pairwise winning probability matrix for strings of length `3`
(``, Table 1). -/
theorem table_prob_matrix_three :
    (penneyAnteWinProb ![true, true, true] ![true, true, false] = 1 / 2 ∧
     penneyAnteWinProb ![true, true, true] ![true, false, true] = 2 / 5 ∧
     penneyAnteWinProb ![true, true, true] ![true, false, false] = 2 / 5 ∧
     penneyAnteWinProb ![true, true, true] ![false, true, true] = 1 / 8 ∧
     penneyAnteWinProb ![true, true, true] ![false, true, false] = 5 / 12 ∧
     penneyAnteWinProb ![true, true, true] ![false, false, true] = 3 / 10 ∧
     penneyAnteWinProb ![true, true, true] ![false, false, false] = 1 / 2) ∧
    (penneyAnteWinProb ![true, true, false] ![true, true, true] = 1 / 2 ∧
     penneyAnteWinProb ![true, true, false] ![true, false, true] = 2 / 3 ∧
     penneyAnteWinProb ![true, true, false] ![true, false, false] = 2 / 3 ∧
     penneyAnteWinProb ![true, true, false] ![false, true, true] = 1 / 4 ∧
     penneyAnteWinProb ![true, true, false] ![false, true, false] = 5 / 8 ∧
     penneyAnteWinProb ![true, true, false] ![false, false, true] = 1 / 2 ∧
     penneyAnteWinProb ![true, true, false] ![false, false, false] = 7 / 10) ∧
    (penneyAnteWinProb ![true, false, true] ![true, true, true] = 3 / 5 ∧
     penneyAnteWinProb ![true, false, true] ![true, true, false] = 1 / 3 ∧
     penneyAnteWinProb ![true, false, true] ![true, false, false] = 1 / 2 ∧
     penneyAnteWinProb ![true, false, true] ![false, true, true] = 1 / 2 ∧
     penneyAnteWinProb ![true, false, true] ![false, true, false] = 1 / 2 ∧
     penneyAnteWinProb ![true, false, true] ![false, false, true] = 3 / 8 ∧
     penneyAnteWinProb ![true, false, true] ![false, false, false] = 7 / 12) ∧
    (penneyAnteWinProb ![true, false, false] ![true, true, true] = 3 / 5 ∧
     penneyAnteWinProb ![true, false, false] ![true, true, false] = 1 / 3 ∧
     penneyAnteWinProb ![true, false, false] ![true, false, true] = 1 / 2 ∧
     penneyAnteWinProb ![true, false, false] ![false, true, true] = 1 / 2 ∧
     penneyAnteWinProb ![true, false, false] ![false, true, false] = 1 / 2 ∧
     penneyAnteWinProb ![true, false, false] ![false, false, true] = 3 / 4 ∧
     penneyAnteWinProb ![true, false, false] ![false, false, false] = 7 / 8) ∧
    (penneyAnteWinProb ![false, true, true] ![true, true, true] = 7 / 8 ∧
     penneyAnteWinProb ![false, true, true] ![true, true, false] = 3 / 4 ∧
     penneyAnteWinProb ![false, true, true] ![true, false, true] = 1 / 2 ∧
     penneyAnteWinProb ![false, true, true] ![true, false, false] = 1 / 2 ∧
     penneyAnteWinProb ![false, true, true] ![false, true, false] = 1 / 2 ∧
     penneyAnteWinProb ![false, true, true] ![false, false, true] = 1 / 3 ∧
     penneyAnteWinProb ![false, true, true] ![false, false, false] = 3 / 5) ∧
    (penneyAnteWinProb ![false, true, false] ![true, true, true] = 7 / 12 ∧
     penneyAnteWinProb ![false, true, false] ![true, true, false] = 3 / 8 ∧
     penneyAnteWinProb ![false, true, false] ![true, false, true] = 1 / 2 ∧
     penneyAnteWinProb ![false, true, false] ![true, false, false] = 1 / 2 ∧
     penneyAnteWinProb ![false, true, false] ![false, true, true] = 1 / 2 ∧
     penneyAnteWinProb ![false, true, false] ![false, false, true] = 1 / 3 ∧
     penneyAnteWinProb ![false, true, false] ![false, false, false] = 3 / 5) ∧
    (penneyAnteWinProb ![false, false, true] ![true, true, true] = 7 / 10 ∧
     penneyAnteWinProb ![false, false, true] ![true, true, false] = 1 / 2 ∧
     penneyAnteWinProb ![false, false, true] ![true, false, true] = 5 / 8 ∧
     penneyAnteWinProb ![false, false, true] ![true, false, false] = 1 / 4 ∧
     penneyAnteWinProb ![false, false, true] ![false, true, true] = 2 / 3 ∧
     penneyAnteWinProb ![false, false, true] ![false, true, false] = 2 / 3 ∧
     penneyAnteWinProb ![false, false, true] ![false, false, false] = 1 / 2) ∧
    (penneyAnteWinProb ![false, false, false] ![true, true, true] = 1 / 2 ∧
     penneyAnteWinProb ![false, false, false] ![true, true, false] = 3 / 10 ∧
     penneyAnteWinProb ![false, false, false] ![true, false, true] = 5 / 12 ∧
     penneyAnteWinProb ![false, false, false] ![true, false, false] = 1 / 8 ∧
     penneyAnteWinProb ![false, false, false] ![false, true, true] = 2 / 5 ∧
     penneyAnteWinProb ![false, false, false] ![false, true, false] = 2 / 5 ∧
     penneyAnteWinProb ![false, false, false] ![false, false, true] = 1 / 2) := by
  refine ⟨⟨wp3 1 2, wp3 2 5, wp3 2 5, wp3 1 8, wp3 5 12, wp3 3 10, wp3 1 2⟩,
    ⟨wp3 1 2, wp3 2 3, wp3 2 3, wp3 1 4, wp3 5 8, wp3 1 2, wp3 7 10⟩,
    ⟨wp3 3 5, wp3 1 3, wp3 1 2, wp3 1 2, wp3 1 2, wp3 3 8, wp3 7 12⟩,
    ⟨wp3 3 5, wp3 1 3, wp3 1 2, wp3 1 2, wp3 1 2, wp3 3 4, wp3 7 8⟩,
    ⟨wp3 7 8, wp3 3 4, wp3 1 2, wp3 1 2, wp3 1 2, wp3 1 3, wp3 3 5⟩,
    ⟨wp3 7 12, wp3 3 8, wp3 1 2, wp3 1 2, wp3 1 2, wp3 1 3, wp3 3 5⟩,
    ⟨wp3 7 10, wp3 1 2, wp3 5 8, wp3 1 4, wp3 2 3, wp3 2 3, wp3 1 2⟩,
    ⟨wp3 1 2, wp3 3 10, wp3 5 12, wp3 1 8, wp3 2 5, wp3 2 5, wp3 1 2⟩⟩

/-- Unique best-response strings and maximal Player II winning probabilities for all strings of
length `3` (``, Table 2). -/
theorem table_optimal_responses_three :
    (playerIIBestWinProb (by omega) ![true, true, true] = 7 / 8 ∧
      ∀ B, IsBestResponseII ![true, true, true] B ↔ B = ![false, true, true]) ∧
    (playerIIBestWinProb (by omega) ![true, true, false] = 3 / 4 ∧
      ∀ B, IsBestResponseII ![true, true, false] B ↔ B = ![false, true, true]) ∧
    (playerIIBestWinProb (by omega) ![true, false, true] = 2 / 3 ∧
      ∀ B, IsBestResponseII ![true, false, true] B ↔ B = ![true, true, false]) ∧
    (playerIIBestWinProb (by omega) ![true, false, false] = 2 / 3 ∧
      ∀ B, IsBestResponseII ![true, false, false] B ↔ B = ![true, true, false]) ∧
    (playerIIBestWinProb (by omega) ![false, true, true] = 2 / 3 ∧
      ∀ B, IsBestResponseII ![false, true, true] B ↔ B = ![false, false, true]) ∧
    (playerIIBestWinProb (by omega) ![false, true, false] = 2 / 3 ∧
      ∀ B, IsBestResponseII ![false, true, false] B ↔ B = ![false, false, true]) ∧
    (playerIIBestWinProb (by omega) ![false, false, true] = 3 / 4 ∧
      ∀ B, IsBestResponseII ![false, false, true] B ↔ B = ![true, false, false]) ∧
    (playerIIBestWinProb (by omega) ![false, false, false] = 7 / 8 ∧
      ∀ B, IsBestResponseII ![false, false, false] B ↔ B = ![true, false, false]) :=
  ⟨bestResp (by omega) 7 8, bestResp (by omega) 3 4, bestResp (by omega) 2 3,
   bestResp (by omega) 2 3, bestResp (by omega) 2 3, bestResp (by omega) 2 3,
   bestResp (by omega) 3 4, bestResp (by omega) 7 8⟩

/-- Unique best-response strings and maximal Player II winning probabilities for all strings of
length `4` (``, Table 3). -/
theorem table_optimal_responses_four :
    (playerIIBestWinProb (by omega) ![true, true, true, true] = 15 / 16 ∧
      ∀ B, IsBestResponseII ![true, true, true, true] B ↔ B = ![false, true, true, true]) ∧
    (playerIIBestWinProb (by omega) ![true, true, true, false] = 7 / 8 ∧
      ∀ B, IsBestResponseII ![true, true, true, false] B ↔ B = ![false, true, true, true]) ∧
    (playerIIBestWinProb (by omega) ![true, true, false, true] = 2 / 3 ∧
      ∀ B, IsBestResponseII ![true, true, false, true] B ↔ B = ![true, true, true, false]) ∧
    (playerIIBestWinProb (by omega) ![true, true, false, false] = 2 / 3 ∧
      ∀ B, IsBestResponseII ![true, true, false, false] B ↔ B = ![true, true, true, false]) ∧
    (playerIIBestWinProb (by omega) ![true, false, true, true] = 9 / 14 ∧
      ∀ B, IsBestResponseII ![true, false, true, true] B ↔ B = ![false, true, false, true]) ∧
    (playerIIBestWinProb (by omega) ![true, false, true, false] = 5 / 7 ∧
      ∀ B, IsBestResponseII ![true, false, true, false] B ↔ B = ![true, true, false, true]) ∧
    (playerIIBestWinProb (by omega) ![true, false, false, true] = 2 / 3 ∧
      ∀ B, IsBestResponseII ![true, false, false, true] B ↔ B = ![true, true, false, false]) ∧
    (playerIIBestWinProb (by omega) ![true, false, false, false] = 2 / 3 ∧
      ∀ B, IsBestResponseII ![true, false, false, false] B ↔ B = ![true, true, false, false]) ∧
    (playerIIBestWinProb (by omega) ![false, true, true, true] = 2 / 3 ∧
      ∀ B, IsBestResponseII ![false, true, true, true] B ↔ B = ![false, false, true, true]) ∧
    (playerIIBestWinProb (by omega) ![false, true, true, false] = 2 / 3 ∧
      ∀ B, IsBestResponseII ![false, true, true, false] B ↔ B = ![false, false, true, true]) ∧
    (playerIIBestWinProb (by omega) ![false, true, false, true] = 5 / 7 ∧
      ∀ B, IsBestResponseII ![false, true, false, true] B ↔ B = ![false, false, true, false]) ∧
    (playerIIBestWinProb (by omega) ![false, true, false, false] = 9 / 14 ∧
      ∀ B, IsBestResponseII ![false, true, false, false] B ↔ B = ![true, false, true, false]) ∧
    (playerIIBestWinProb (by omega) ![false, false, true, true] = 2 / 3 ∧
      ∀ B, IsBestResponseII ![false, false, true, true] B ↔ B = ![false, false, false, true]) ∧
    (playerIIBestWinProb (by omega) ![false, false, true, false] = 2 / 3 ∧
      ∀ B, IsBestResponseII ![false, false, true, false] B ↔ B = ![false, false, false, true]) ∧
    (playerIIBestWinProb (by omega) ![false, false, false, true] = 7 / 8 ∧
      ∀ B, IsBestResponseII ![false, false, false, true] B ↔ B = ![true, false, false, false]) ∧
    (playerIIBestWinProb (by omega) ![false, false, false, false] = 15 / 16 ∧
      ∀ B, IsBestResponseII ![false, false, false, false] B ↔
        B = ![true, false, false, false]) :=
  ⟨bestResp (by omega) 15 16, bestResp (by omega) 7 8, bestResp (by omega) 2 3,
   bestResp (by omega) 2 3, bestResp (by omega) 9 14, bestResp (by omega) 5 7,
   bestResp (by omega) 2 3, bestResp (by omega) 2 3, bestResp (by omega) 2 3,
   bestResp (by omega) 2 3, bestResp (by omega) 5 7, bestResp (by omega) 9 14,
   bestResp (by omega) 2 3, bestResp (by omega) 2 3, bestResp (by omega) 7 8,
   bestResp (by omega) 15 16⟩

private lemma fin3_exhaust {P : (Fin 3 → Bool) → Prop}
    (h1 : P ![true, true, true]) (h2 : P ![true, true, false])
    (h3 : P ![true, false, true]) (h4 : P ![true, false, false])
    (h5 : P ![false, true, true]) (h6 : P ![false, true, false])
    (h7 : P ![false, false, true]) (h8 : P ![false, false, false])
    (A : Fin 3 → Bool) : P A := by
  have eqA : A = ![A 0, A 1, A 2] := by funext i; fin_cases i <;> rfl
  rw [eqA]
  cases A 0 <;> cases A 1 <;> cases A 2 <;>
    [exact h8; exact h7; exact h6; exact h5; exact h4; exact h3; exact h2; exact h1]

private lemma fin4_exhaust {P : (Fin 4 → Bool) → Prop}
    (h1 : P ![true, true, true, true]) (h2 : P ![true, true, true, false])
    (h3 : P ![true, true, false, true]) (h4 : P ![true, true, false, false])
    (h5 : P ![true, false, true, true]) (h6 : P ![true, false, true, false])
    (h7 : P ![true, false, false, true]) (h8 : P ![true, false, false, false])
    (h9 : P ![false, true, true, true]) (h10 : P ![false, true, true, false])
    (h11 : P ![false, true, false, true]) (h12 : P ![false, true, false, false])
    (h13 : P ![false, false, true, true]) (h14 : P ![false, false, true, false])
    (h15 : P ![false, false, false, true]) (h16 : P ![false, false, false, false])
    (A : Fin 4 → Bool) : P A := by
  have eqA : A = ![A 0, A 1, A 2, A 3] := by funext i; fin_cases i <;> rfl
  rw [eqA]
  cases A 0 <;> cases A 1 <;> cases A 2 <;> cases A 3 <;>
    [exact h16; exact h15; exact h14; exact h13; exact h12; exact h11; exact h10; exact h9;
     exact h8; exact h7; exact h6; exact h5; exact h4; exact h3; exact h2; exact h1]

private lemma playerIWorst_eq_of_best {n : ℕ} (hn : 1 ≤ n) {A : Fin n → Bool} {p q : ℝ}
    (hbest : playerIIBestWinProb hn A = p) (hq : 1 - p = q) : playerIWorstWinProb hn A = q := by
  linarith [playerIWorstWinProb_add_playerIIBestWinProb hn A]

private lemma playerIWorst_lt_of_best {n : ℕ} (hn : 1 ≤ n) {A : Fin n → Bool} {p q : ℝ}
    (hbest : playerIIBestWinProb hn A = p) (hlt : 1 - p < q := by norm_num) :
    playerIWorstWinProb hn A < q := by linarith [playerIWorstWinProb_add_playerIIBestWinProb hn A]

private lemma optimal_strategy_of_cases {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n → Bool))
    (q : ℝ) (W₀ : Fin n → Bool) (hW₀ : W₀ ∈ S)
    (hcases : ∀ W : Fin n → Bool, (W ∈ S ∧ playerIWorstWinProb hn W = q) ∨
      (W ∉ S ∧ playerIWorstWinProb hn W < q))
    (A : Fin n → Bool) : IsOptimalPlayerIStrategy n A ↔ A ∈ S := by
  have hle : ∀ W, playerIWorstWinProb hn W ≤ q := fun W ↦ by
    rcases hcases W with ⟨_, he⟩ | ⟨_, hl⟩ <;> linarith
  have hq : playerIWorstWinProb hn W₀ = q :=
    (hcases W₀).elim And.right fun h ↦ absurd hW₀ h.1
  rw [isOptimalPlayerIStrategy_iff hn A]
  refine ⟨fun h ↦ ?_, fun h A' ↦ ?_⟩
  · exact (hcases A).elim And.left fun h' ↦ absurd (hq.symm.trans_le (h W₀)) (not_le_of_gt h'.2)
  · exact (hcases A).elim (fun h' ↦ (hle A').trans_eq h'.2.symm) fun h' ↦ absurd h h'.1

/-- Player I's worst-case winning probability for an optimal string of length `3` (`HTH`) is
`1 / 3`. -/
theorem playerIWorstWinProb_optimal_three :
    playerIWorstWinProb (by omega) ![true, false, true] = 1 / 3 :=
  playerIWorst_eq_of_best (by omega) table_optimal_responses_three.2.2.1.1 (by norm_num)

/-- Characterization of optimal Player I strategies of length `3`: `HTH`, `HTT`, `THH`, `THT`. -/
theorem isOptimalPlayerIStrategy_three_iff (A : Fin 3 → Bool) :
    IsOptimalPlayerIStrategy 3 A ↔
      A = ![true, false, true] ∨ A = ![true, false, false] ∨
        A = ![false, true, true] ∨ A = ![false, true, false] := by
  have t := table_optimal_responses_three
  let S : Finset (Fin 3 → Bool) :=
    {![true, false, true], ![true, false, false], ![false, true, true], ![false, true, false]}
  have hcases : ∀ W : Fin 3 → Bool, (W ∈ S ∧ playerIWorstWinProb (by omega) W = 1 / 3) ∨
      (W ∉ S ∧ playerIWorstWinProb (by omega) W < 1 / 3) := by
    refine fin3_exhaust ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · right; exact ⟨by decide, playerIWorst_lt_of_best _ t.1.1⟩
    · right; exact ⟨by decide, playerIWorst_lt_of_best _ t.2.1.1⟩
    · left; exact ⟨by decide, playerIWorst_eq_of_best _ t.2.2.1.1 (by norm_num)⟩
    · left; exact ⟨by decide, playerIWorst_eq_of_best _ t.2.2.2.1.1 (by norm_num)⟩
    · left; exact ⟨by decide, playerIWorst_eq_of_best _ t.2.2.2.2.1.1 (by norm_num)⟩
    · left; exact ⟨by decide, playerIWorst_eq_of_best _ t.2.2.2.2.2.1.1 (by norm_num)⟩
    · right; exact ⟨by decide, playerIWorst_lt_of_best _ t.2.2.2.2.2.2.1.1⟩
    · right; exact ⟨by decide, playerIWorst_lt_of_best _ t.2.2.2.2.2.2.2.1⟩
  rw [optimal_strategy_of_cases (by omega) S (1 / 3) ![true, false, true] (by decide) hcases A]
  simp only [S, Finset.mem_insert, Finset.mem_singleton]

/-- Exact optimal strategy count $c_3 = 4$ (``). -/
theorem optStratCount_three : optStratCount 3 = 4 := by
  rw [optStratCount_def]
  have hfilter : optimalStrategiesI 3 =
      {![true, false, true], ![true, false, false],
        ![false, true, true], ![false, true, false]} := by
    ext A; simp only [mem_optimalStrategiesI_iff, isOptimalPlayerIStrategy_three_iff,
      Finset.mem_insert, Finset.mem_singleton]
  rw [hfilter, Finset.card_insert_of_notMem (by decide), Finset.card_insert_of_notMem (by decide),
    Finset.card_insert_of_notMem (by decide), Finset.card_singleton]

/-- Player I's worst-case winning probability for an optimal string of length `4` (`HTHH`) is
`5 / 14`. -/
theorem playerIWorstWinProb_optimal_four :
    playerIWorstWinProb (by omega) ![true, false, true, true] = 5 / 14 :=
  playerIWorst_eq_of_best (by omega) table_optimal_responses_four.2.2.2.2.1.1 (by norm_num)

/-- Characterization of optimal Player I strategies of length `4`: `HTHH` and `THTT`. -/
theorem isOptimalPlayerIStrategy_four_iff (A : Fin 4 → Bool) :
    IsOptimalPlayerIStrategy 4 A ↔
      A = ![true, false, true, true] ∨ A = ![false, true, false, false] := by
  have t := table_optimal_responses_four
  let S : Finset (Fin 4 → Bool) := {![true, false, true, true], ![false, true, false, false]}
  have hcases : ∀ W : Fin 4 → Bool, (W ∈ S ∧ playerIWorstWinProb (by omega) W = 5 / 14) ∨
      (W ∉ S ∧ playerIWorstWinProb (by omega) W < 5 / 14) := by
    refine fin4_exhaust ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · right; exact ⟨by decide, playerIWorst_lt_of_best _ t.1.1⟩
    · right; exact ⟨by decide, playerIWorst_lt_of_best _ t.2.1.1⟩
    · right; exact ⟨by decide, playerIWorst_lt_of_best _ t.2.2.1.1⟩
    · right; exact ⟨by decide, playerIWorst_lt_of_best _ t.2.2.2.1.1⟩
    · left; exact ⟨by decide, playerIWorst_eq_of_best _ t.2.2.2.2.1.1 (by norm_num)⟩
    · right; exact ⟨by decide, playerIWorst_lt_of_best _ t.2.2.2.2.2.1.1⟩
    · right; exact ⟨by decide, playerIWorst_lt_of_best _ t.2.2.2.2.2.2.1.1⟩
    · right; exact ⟨by decide, playerIWorst_lt_of_best _ t.2.2.2.2.2.2.2.1.1⟩
    · right; exact ⟨by decide, playerIWorst_lt_of_best _ t.2.2.2.2.2.2.2.2.1.1⟩
    · right; exact ⟨by decide, playerIWorst_lt_of_best _ t.2.2.2.2.2.2.2.2.2.1.1⟩
    · right; exact ⟨by decide, playerIWorst_lt_of_best _ t.2.2.2.2.2.2.2.2.2.2.1.1⟩
    · left; exact ⟨by decide, playerIWorst_eq_of_best _ t.2.2.2.2.2.2.2.2.2.2.2.1.1 (by norm_num)⟩
    · right; exact ⟨by decide, playerIWorst_lt_of_best _ t.2.2.2.2.2.2.2.2.2.2.2.2.1.1⟩
    · right; exact ⟨by decide, playerIWorst_lt_of_best _ t.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1⟩
    · right; exact ⟨by decide, playerIWorst_lt_of_best _ t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1⟩
    · right; exact ⟨by decide, playerIWorst_lt_of_best _ t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  rw [optimal_strategy_of_cases (by omega) S (5 / 14) ![true, false, true, true]
    (by decide) hcases A]
  simp only [S, Finset.mem_insert, Finset.mem_singleton]

/-- Exact optimal strategy count $c_4 = 2$ (``). -/
theorem optStratCount_four : optStratCount 4 = 2 := by
  rw [optStratCount_def]
  have hfilter : optimalStrategiesI 4 =
      {![true, false, true, true], ![false, true, false, false]} := by
    ext A; simp only [mem_optimalStrategiesI_iff, isOptimalPlayerIStrategy_four_iff,
      Finset.mem_insert, Finset.mem_singleton]
  rw [hfilter, Finset.card_pair (by decide)]

end SmallLengthExact

end Papers.arxiv_2107_06952
