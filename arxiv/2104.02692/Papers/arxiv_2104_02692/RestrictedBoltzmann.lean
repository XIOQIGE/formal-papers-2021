module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Cohen Antonir, Asaf Shapira, "Exact
   Limit Theorems for Restricted Integer Partitions", arXiv:2104.02692,
   https://arxiv.org/abs/2104.02692. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_02692.AbelComparison

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Restricted Boltzmann Partition Functions, Moments, and Chebyshev Windows

This module develops the restricted Boltzmann generating function
$Z_A(t) = \sum_{m = 0}^\infty p_A(m) e^{-t m}$, its complementary factorization
$Z(t) = Z_A(t) Z_{A^c}(t)$, Euler log-series expansion, $L^2$ moment and variance bounds,
continuity of the restricted Boltzmann mean, and the Chebyshev concentration window lower bound
for *Exact Limit Theorems for Restricted Integer Partitions* (`arXiv:2104.02692v1`) by Asaf Cohen
and Asaf Shapira.

## Main declarations

- **Restricted partition size, generating function, and mean**:
  `Papers.arxiv_2104_02692.restrictedSize`,
  `Papers.arxiv_2104_02692.restrictedBoltzmannZ`,
  `Papers.arxiv_2104_02692.boltzmannMeanTerm`,
  `Papers.arxiv_2104_02692.restrictedBoltzmannMean`, and their API lemmas.
- **Complementary factorization and Euler log-series**:
  `Papers.arxiv_2104_02692.boltzmannZ_eq_mul_restrictedBoltzmannZ`,
  `Papers.arxiv_2104_02692.boltzmannMeasure_restrictedSize_toReal`,
  `Papers.arxiv_2104_02692.sum_neg_log_le_log_restrictedBoltzmannZ`,
  `Papers.arxiv_2104_02692.log_restrictedBoltzmannZ_eq_tsum`.
- **Moments, continuity, Chebyshev window, and non-vacuity**:
  `Papers.arxiv_2104_02692.restrictedSize_eq_sum_multiplicity`,
  `Papers.arxiv_2104_02692.integral_and_variance_restrictedSize`,
  `Papers.arxiv_2104_02692.continuousOn_restrictedBoltzmannMean`,
  `Papers.arxiv_2104_02692.exists_mem_Icc_log_restrictedCount_ge`,
  `Papers.arxiv_2104_02692.restrictedBoltzmann_nonvacuity_witness`.

## Source correspondence

- `main.tex` (``):
  Restricted Boltzmann saddle-point moments and Chebyshev window concentration underlying the
  asymptotic density bounds in Section 1.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_02692

open Nat.Partition Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators Topology ENNReal

section RestrictedBoltzmann

/-- Sum of the parts belonging to $A$ inside an integer partition $p$. -/
noncomputable def restrictedSize (A : Set ℕ) (p : Σ n : ℕ, Nat.Partition n) : ℕ := by
  classical exact (p.2.parts.filter (· ∈ A)).sum

/-- Definitional formula for `restrictedSize` given decidable membership in $A$. -/
theorem restrictedSize_def (A : Set ℕ) [DecidablePred (· ∈ A)] (p : Σ n : ℕ, Nat.Partition n) :
    restrictedSize A p = (p.2.parts.filter (· ∈ A)).sum := by rw [restrictedSize]; congr

/-- For the empty allowed-part set, `restrictedSize ∅ p = 0`. -/
@[simp, grind =]
theorem restrictedSize_empty (p : Σ n : ℕ, Nat.Partition n) : restrictedSize ∅ p = 0 := by
  rw [restrictedSize_def]; simp

/-- Allowing all natural numbers recovers the total partition size `p.1`. -/
@[simp, grind =]
theorem restrictedSize_univ (p : Σ n : ℕ, Nat.Partition n) : restrictedSize Set.univ p = p.1 := by
  rw [restrictedSize_def]; simp [p.2.parts_sum]

/-- For every $A \subseteq \mathbb{N}$ and partition $p$, `restrictedSize A p ≤ p.1`. -/
theorem restrictedSize_le_size (A : Set ℕ) (p : Σ n : ℕ, Nat.Partition n) :
    restrictedSize A p ≤ p.1 := by
  classical
  have htot : (p.2.parts.filter (· ∈ A)).sum + (p.2.parts.filter (· ∉ A)).sum = p.1 := by
    rw [← Multiset.sum_add, Multiset.filter_add_not (· ∈ A) p.2.parts, p.2.parts_sum]
  rw [restrictedSize_def]; omega

/-- Restricted Boltzmann generating function $Z_A(t) = \sum_{m = 0}^\infty p_A(m) e^{-t m}$. -/
noncomputable def restrictedBoltzmannZ (A : Set ℕ) (t : ℝ) : ℝ :=
  ∑' m : ℕ, (restrictedCount A m : ℝ) * Real.exp (-t * m)

/-- Definitional series expansion of `restrictedBoltzmannZ`. -/
theorem restrictedBoltzmannZ_def (A : Set ℕ) (t : ℝ) :
    restrictedBoltzmannZ A t = ∑' m : ℕ, (restrictedCount A m : ℝ) * Real.exp (-t * m) := by
  rw [restrictedBoltzmannZ]

/-- For the empty set of parts, $Z_\emptyset(t) = 1$ for every $t \in \mathbb{R}$. -/
@[simp, grind =]
theorem restrictedBoltzmannZ_empty (t : ℝ) : restrictedBoltzmannZ ∅ t = 1 := by
  rw [restrictedBoltzmannZ_def, tsum_eq_single 0] <;> simp +contextual

/-- Summand $(k + 1) / (e^{t(k + 1)} - 1) \cdot \mathbf{1}_{k + 1 \in A}$ of the restricted mean. -/
noncomputable def boltzmannMeanTerm (A : Set ℕ) (t : ℝ) (k : ℕ) : ℝ := by
  classical exact if k + 1 ∈ A then ((k + 1 : ℝ)) / (Real.exp (t * (k + 1)) - 1) else 0

/-- Definitional formula for `boltzmannMeanTerm` given decidable membership in $A$. -/
theorem boltzmannMeanTerm_def (A : Set ℕ) [DecidablePred (· ∈ A)] (t : ℝ) (k : ℕ) :
    boltzmannMeanTerm A t k =
      if k + 1 ∈ A then ((k + 1 : ℝ)) / (Real.exp (t * (k + 1)) - 1) else 0 := by
  rw [boltzmannMeanTerm]; split_ifs <;> rfl

/-- Evaluation of `boltzmannMeanTerm` when $k + 1 \in A$. -/
@[simp, grind =]
theorem boltzmannMeanTerm_of_mem {A : Set ℕ} (t : ℝ) {k : ℕ} (hk : k + 1 ∈ A) :
    boltzmannMeanTerm A t k = ((k + 1 : ℝ)) / (Real.exp (t * (k + 1)) - 1) := by
  rw [boltzmannMeanTerm]; simp [hk]

/-- Evaluation of `boltzmannMeanTerm` when $k + 1 \notin A$. -/
@[simp, grind =]
theorem boltzmannMeanTerm_of_notMem {A : Set ℕ} (t : ℝ) {k : ℕ} (hk : k + 1 ∉ A) :
    boltzmannMeanTerm A t k = 0 := by rw [boltzmannMeanTerm]; simp [hk]

/-- Expected $A$-restricted partition size under `boltzmannMeasure t`. -/
noncomputable def restrictedBoltzmannMean (A : Set ℕ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, boltzmannMeanTerm A t k

/-- Definitional series expansion of `restrictedBoltzmannMean`. -/
theorem restrictedBoltzmannMean_def (A : Set ℕ) (t : ℝ) :
    restrictedBoltzmannMean A t = ∑' k : ℕ, boltzmannMeanTerm A t k := by
  rw [restrictedBoltzmannMean]

/-- For the empty set of parts, `restrictedBoltzmannMean ∅ t = 0`. -/
@[simp, grind =]
theorem restrictedBoltzmannMean_empty (t : ℝ) : restrictedBoltzmannMean ∅ t = 0 := by
  rw [restrictedBoltzmannMean_def]; simp

/-- Allowing all natural numbers recovers `Nat.Partition.boltzmannMean`. -/
@[simp, grind =]
theorem restrictedBoltzmannMean_univ (t : ℝ) :
    restrictedBoltzmannMean Set.univ t = boltzmannMean t := by
  rw [restrictedBoltzmannMean_def, boltzmannMean_def]
  exact tsum_congr fun k ↦ boltzmannMeanTerm_of_mem t (Set.mem_univ (k + 1))

/-- For $t > 0$, every term `boltzmannMeanTerm A t k` is nonnegative. -/
theorem boltzmannMeanTerm_nonneg (A : Set ℕ) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    0 ≤ boltzmannMeanTerm A t k := by
  by_cases hk : k + 1 ∈ A
  · rw [boltzmannMeanTerm_of_mem t hk]
    exact div_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
  · rw [boltzmannMeanTerm_of_notMem t hk]

/-- For $t > 0$, `boltzmannMeanTerm A t k ≤ (k + 1) / (e^{t(k + 1)} - 1)`. -/
theorem boltzmannMeanTerm_le (A : Set ℕ) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    boltzmannMeanTerm A t k ≤ ((k + 1 : ℝ)) / (Real.exp (t * (k + 1)) - 1) := by
  by_cases hk : k + 1 ∈ A
  · rw [boltzmannMeanTerm_of_mem t hk]
  · rw [boltzmannMeanTerm_of_notMem t hk]
    exact div_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp (by positivity)))

/-- For $t > 0$, the restricted mean series `boltzmannMeanTerm A t` is summable. -/
theorem summable_boltzmannMeanTerm (A : Set ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (boltzmannMeanTerm A t) :=
  (summable_boltzmannMean ht).of_nonneg_of_le (boltzmannMeanTerm_nonneg A ht)
    (boltzmannMeanTerm_le A ht)

/-- For $t > 0$, `restrictedBoltzmannMean A t ≤ boltzmannMean t`. -/
theorem restrictedBoltzmannMean_le_boltzmannMean (A : Set ℕ) {t : ℝ} (ht : 0 < t) :
    restrictedBoltzmannMean A t ≤ boltzmannMean t := by
  rw [restrictedBoltzmannMean_def, boltzmannMean_def]
  exact (summable_boltzmannMeanTerm A ht).tsum_le_tsum (boltzmannMeanTerm_le A ht)
    (summable_boltzmannMean ht)

/-- Partial sums of `boltzmannMeanTerm` are bounded above by `restrictedBoltzmannMean A t`
for $t > 0$. -/
theorem sum_range_ite_le_restrictedBoltzmannMean (A : Set ℕ) [DecidablePred (· ∈ A)]
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (∑ j ∈ Finset.range n,
        if j + 1 ∈ A then ((j + 1 : ℝ)) / (Real.exp (t * (j + 1)) - 1) else 0) ≤
      restrictedBoltzmannMean A t := by
  rw [Finset.sum_congr rfl fun j _ ↦ (boltzmannMeanTerm_def A t j).symm,
    restrictedBoltzmannMean_def]
  exact (summable_boltzmannMeanTerm A ht).sum_le_tsum _ fun j _ ↦ boltzmannMeanTerm_nonneg A ht j

/-- For $t > 0$, the restricted Boltzmann series $m \mapsto p_B(m) e^{-t m}$ is summable. -/
theorem summable_restrictedBoltzmannZ (B : Set ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun m : ℕ ↦ (restrictedCount B m : ℝ) * Real.exp (-t * m)) := by
  have hcard_sum :
      Summable (fun m : ℕ ↦ (Fintype.card (Nat.Partition m) : ℝ) * Real.exp (-t * m)) := by
    by_contra hns; exact (boltzmannZ_pos ht).ne'
      ((tsum_card_partition_mul_exp ht).symm.trans (tsum_eq_zero_of_not_summable hns))
  exact hcard_sum.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦
    _root_.mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (restrictedCount_le_card_partition B m)) (Real.exp_nonneg _)

/-- For $t > 0$ and every $B \subseteq \mathbb{N}$, $0 < Z_B(t)$. -/
theorem restrictedBoltzmannZ_pos (B : Set ℕ) {t : ℝ} (ht : 0 < t) :
    0 < restrictedBoltzmannZ B t := by
  have hs := summable_restrictedBoltzmannZ B ht
  have h0 : (1 : ℝ) = (restrictedCount B 0 : ℝ) * Real.exp (-t * (0 : ℕ)) := by simp
  have h1 : (1 : ℝ) ≤ restrictedBoltzmannZ B t := by
    rw [h0, restrictedBoltzmannZ_def]; exact hs.le_tsum 0 fun _ _ ↦ by positivity
  linarith

private def restrictedFiberSplitEquiv (A : Set ℕ) [DecidablePred (· ∈ A)] (m r : ℕ) :
    {p : Nat.Partition (m + r) // (p.parts.filter (· ∈ A)).sum = m} ≃
      {q : Nat.Partition m // ∀ a ∈ q.parts, a ∈ A} ×
        {q : Nat.Partition r // ∀ a ∈ q.parts, a ∉ A} where
  toFun p :=
    let s₁ := p.1.parts.filter (· ∈ A); let s₂ := p.1.parts.filter (· ∉ A)
    have hs₂ : s₂.sum = r := by
      have htot : (s₁ + s₂).sum = m + r := by
        rw [Multiset.filter_add_not (· ∈ A) p.1.parts, p.1.parts_sum]
      rw [Multiset.sum_add, p.2] at htot; omega
    (⟨⟨s₁, fun ha ↦ p.1.parts_pos (Multiset.mem_of_mem_filter ha), p.2⟩,
        fun _ ha ↦ (Multiset.mem_filter.mp ha).2⟩,
     ⟨⟨s₂, fun ha ↦ p.1.parts_pos (Multiset.mem_of_mem_filter ha), hs₂⟩,
        fun _ ha ↦ (Multiset.mem_filter.mp ha).2⟩)
  invFun xy :=
    ⟨⟨xy.1.1.parts + xy.2.1.parts,
        fun ha ↦ (Multiset.mem_add.mp ha).elim xy.1.1.parts_pos xy.2.1.parts_pos,
        by rw [Multiset.sum_add, xy.1.1.parts_sum, xy.2.1.parts_sum]⟩,
      by dsimp only; rw [Multiset.filter_add, Multiset.filter_eq_self.mpr xy.1.2,
          Multiset.filter_eq_nil.mpr xy.2.2, add_zero, xy.1.1.parts_sum]⟩
  left_inv p := Subtype.ext (Nat.Partition.ext (Multiset.filter_add_not (· ∈ A) p.1.parts))
  right_inv := fun ⟨q₁, q₂⟩ ↦ Prod.ext
    (Subtype.ext <| Nat.Partition.ext <| by
      dsimp only; rw [Multiset.filter_add, Multiset.filter_eq_self.mpr q₁.2,
        Multiset.filter_eq_nil.mpr q₂.2, add_zero])
    (Subtype.ext <| Nat.Partition.ext <| by
      dsimp only; rw [Multiset.filter_add,
        Multiset.filter_eq_nil.mpr fun a ha hna ↦ hna (q₁.2 a ha),
        Multiset.filter_eq_self.mpr q₂.2, zero_add])

private lemma boltzmannMeasure_size_and_restrictedSize_eq (A : Set ℕ) {t : ℝ} (ht : 0 < t)
    (m r : ℕ) :
    boltzmannMeasure t {p : Σ k : ℕ, Nat.Partition k | p.1 = m + r ∧ restrictedSize A p = m} =
      ENNReal.ofReal ((restrictedCount A m : ℝ) * Real.exp (-t * m) *
        ((restrictedCount Aᶜ r : ℝ) * Real.exp (-t * r)) / boltzmannZ t) := by
  classical
  let P : Finset (Nat.Partition (m + r)) :=
    Finset.univ.filter fun p ↦ (p.parts.filter (· ∈ A)).sum = m
  have hP_card : P.card = restrictedCount A m * restrictedCount Aᶜ r := by
    have hcA :
        Fintype.card {q : Nat.Partition m // ∀ a ∈ q.parts, a ∈ A} = restrictedCount A m := by
      rw [restrictedCount_eq_card_restricted A m, Fintype.card_coe]; exact Fintype.card_subtype _
    have hcAc :
        Fintype.card {q : Nat.Partition r // ∀ a ∈ q.parts, a ∉ A} = restrictedCount Aᶜ r := by
      rw [restrictedCount_eq_card_restricted Aᶜ r, Fintype.card_coe]; exact Fintype.card_subtype _
    rw [← Fintype.card_subtype, Fintype.card_congr (restrictedFiberSplitEquiv A m r),
      Fintype.card_prod, hcA, hcAc]
  let emb : Nat.Partition (m + r) ↪ Σ k : ℕ, Nat.Partition k :=
    ⟨Sigma.mk (m + r), sigma_mk_injective⟩
  have hset : {p : Σ k : ℕ, Nat.Partition k | p.1 = m + r ∧ restrictedSize A p = m} =
      (P.map emb : Set (Σ k : ℕ, Nat.Partition k)) := by
    ext ⟨k, q⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_map, Set.mem_image, Finset.mem_coe, P,
      Finset.mem_filter, Finset.mem_univ, true_and, emb, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨hk, hsz⟩ ↦ hk ▸ ⟨q, by rwa [restrictedSize_def] at hsz, rfl⟩,
      fun ⟨_, hq', heq⟩ ↦ by cases heq; exact ⟨rfl, by rwa [restrictedSize_def]⟩⟩
  rw [hset, ← sum_measure_singleton, Finset.sum_map]
  simp only [emb, Function.Embedding.coeFn_mk, boltzmannMeasure_singleton ht]
  rw [Finset.sum_const, hP_card, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1; rw [Nat.cast_mul, Nat.cast_add, mul_add, Real.exp_add]; ring

private lemma boltzmannMeasure_restrictedSize_eq_ofReal (A : Set ℕ) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    boltzmannMeasure t {p : Σ k : ℕ, Nat.Partition k | restrictedSize A p = m} =
      ENNReal.ofReal ((restrictedCount A m : ℝ) * Real.exp (-t * m) *
        restrictedBoltzmannZ Aᶜ t / boltzmannZ t) := by
  have hZpos := boltzmannZ_pos ht
  let E : ℕ → Set (Σ k : ℕ, Nat.Partition k) := fun r ↦ {p | p.1 = m + r ∧ restrictedSize A p = m}
  have hunion : {p : Σ k : ℕ, Nat.Partition k | restrictedSize A p = m} = ⋃ r : ℕ, E r := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
    exact ⟨fun hm ↦ ⟨p.1 - m, by have := restrictedSize_le_size A p; omega, hm⟩,
      fun ⟨_, _, hm⟩ ↦ hm⟩
  have hdisj : Pairwise fun r₁ r₂ : ℕ ↦ Disjoint (E r₁) (E r₂) := fun r₁ r₂ hne ↦
    Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne (Nat.add_left_cancel (hp₁.1.symm.trans hp₂.1))
  rw [hunion, measure_iUnion hdisj fun _ ↦ MeasurableSet.of_discrete]
  dsimp only [E]; simp_rw [boltzmannMeasure_size_and_restrictedSize_eq A ht m]
  have hs := ((summable_restrictedBoltzmannZ Aᶜ ht).mul_left
    ((restrictedCount A m : ℝ) * Real.exp (-t * m))).div_const (boltzmannZ t)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ div_nonneg (by positivity) hZpos.le) hs,
    tsum_div_const, tsum_mul_left, ← restrictedBoltzmannZ_def]

/-- Complementary factorization $Z(t) = Z_A(t) Z_{A^c}(t)$ for $t > 0$. -/
theorem boltzmannZ_eq_mul_restrictedBoltzmannZ (A : Set ℕ) {t : ℝ} (ht : 0 < t) :
    boltzmannZ t = restrictedBoltzmannZ A t * restrictedBoltzmannZ Aᶜ t := by
  let _ : IsProbabilityMeasure (boltzmannMeasure t) := isProbabilityMeasure_boltzmannMeasure ht
  have hZpos := boltzmannZ_pos ht
  let F : ℕ → Set (Σ k : ℕ, Nat.Partition k) := fun m ↦ {p | restrictedSize A p = m}
  have hunion : (Set.univ : Set (Σ k : ℕ, Nat.Partition k)) = ⋃ m : ℕ, F m := by
    ext p; exact ⟨fun _ ↦ Set.mem_iUnion.mpr ⟨restrictedSize A p, rfl⟩, fun _ ↦ trivial⟩
  have hdisj : Pairwise fun m₁ m₂ : ℕ ↦ Disjoint (F m₁) (F m₂) := fun m₁ m₂ hne ↦
    Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne (hp₁.symm.trans hp₂)
  have h1 : (1 : ℝ≥0∞) = boltzmannMeasure t Set.univ := measure_univ.symm
  rw [hunion, measure_iUnion hdisj fun _ ↦ MeasurableSet.of_discrete] at h1
  simp_rw [F, boltzmannMeasure_restrictedSize_eq_ofReal A ht] at h1
  have hs := ((summable_restrictedBoltzmannZ A ht).mul_right
    (restrictedBoltzmannZ Aᶜ t)).div_const (boltzmannZ t)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ div_nonneg
      (mul_nonneg (by positivity) (restrictedBoltzmannZ_pos Aᶜ ht).le) hZpos.le) hs,
    tsum_div_const, tsum_mul_right, ← restrictedBoltzmannZ_def] at h1
  have htr := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (div_nonneg
    (mul_nonneg (restrictedBoltzmannZ_pos A ht).le (restrictedBoltzmannZ_pos Aᶜ ht).le)
    hZpos.le)] at htr
  exact (eq_div_iff hZpos.ne').mp htr ▸ (one_mul _).symm

/-- Exact Boltzmann probability mass function of `restrictedSize A` for $t > 0$. -/
theorem boltzmannMeasure_restrictedSize_toReal (A : Set ℕ) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    (boltzmannMeasure t {p : Σ n : ℕ, Nat.Partition n | restrictedSize A p = m}).toReal =
      (restrictedCount A m : ℝ) * Real.exp (-t * m) / restrictedBoltzmannZ A t := by
  have hZA_pos := restrictedBoltzmannZ_pos A ht; have hZAc_pos := restrictedBoltzmannZ_pos Aᶜ ht
  rw [boltzmannMeasure_restrictedSize_eq_ofReal A ht m, boltzmannZ_eq_mul_restrictedBoltzmannZ A ht,
    ENNReal.toReal_ofReal (div_nonneg (by positivity) (by positivity))]
  field_simp [hZA_pos.ne', hZAc_pos.ne']

/-- Finite-truncation lower bound on $\log Z_A(t)$ via independent multiplicities ($t > 0$). -/
theorem sum_neg_log_le_log_restrictedBoltzmannZ (A : Set ℕ) [DecidablePred (· ∈ A)]
    {t : ℝ} (ht : 0 < t) (N : ℕ) :
    (∑ j ∈ Finset.range N, if j + 1 ∈ A then -Real.log (1 - Real.exp (-t * (j + 1))) else 0) ≤
      Real.log (restrictedBoltzmannZ A t) := by
  let μ := boltzmannMeasure t
  let emb : ℕ ↪ ℕ+ := ⟨fun j ↦ ⟨j + 1, Nat.succ_pos j⟩,
    fun _ _ h ↦ Nat.succ.inj (congrArg Subtype.val h)⟩
  have hsingle : ∀ j : ℕ, μ (multiplicity (j + 1) ⁻¹' ({0} : Set ℕ)) =
      ENNReal.ofReal (1 - Real.exp (-t * (j + 1))) := fun j ↦ by
    rw [← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      (hasLaw_multiplicity_boltzmannMeasure ht (Nat.succ_le_succ (Nat.zero_le j))).map_eq,
      geometricMeasure_singleton (one_sub_exp_succ_ne_zero ht j) 0]
    simp [Nat.cast_add, Nat.cast_one]
  let JA : Finset ℕ := (Finset.range N).filter (fun j ↦ j + 1 ∈ A)
  let SA : Finset ℕ+ := JA.map emb
  have hsubA : {p : Σ k : ℕ, Nat.Partition k | restrictedSize A p = 0} ⊆
      ⋂ k ∈ SA, multiplicity (k : ℕ) ⁻¹' ({0} : Set ℕ) := fun p hp ↦ by
    rw [Set.mem_ofPred_eq] at hp
    refine Set.mem_iInter₂.mpr fun k hk ↦ Set.mem_singleton_iff.mpr ?_
    obtain ⟨j, hjJ, rfl⟩ := Finset.mem_map.mp hk
    have hjA : j + 1 ∈ A := (Finset.mem_filter.mp hjJ).2
    by_contra hne
    change multiplicity (j + 1) p ≠ 0 at hne; rw [multiplicity_def] at hne
    have hmem : j + 1 ∈ p.2.parts := Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)
    rw [restrictedSize_def] at hp
    have hle : j + 1 ≤ (p.2.parts.filter (· ∈ A)).sum :=
      Multiset.le_sum_of_mem (Multiset.mem_filter.mpr ⟨hmem, hjA⟩)
    omega
  have hindA := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
    (iIndepFun_multiplicity_boltzmannMeasure ht)) SA (sets := fun _ ↦ {0})
    (fun _ _ ↦ MeasurableSet.of_discrete)
  have hprodA : (∏ k ∈ SA, μ (multiplicity (k : ℕ) ⁻¹' ({0} : Set ℕ))) =
      ENNReal.ofReal (∏ j ∈ JA, (1 - Real.exp (-t * (j + 1)))) := by
    rw [show (∏ k ∈ SA, μ (multiplicity (k : ℕ) ⁻¹' ({0} : Set ℕ))) =
        ∏ j ∈ JA, μ (multiplicity (j + 1) ⁻¹' ({0} : Set ℕ)) from Finset.prod_map JA emb _]
    simp_rw [hsingle]; rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦
      sub_nonneg.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)).le]
  have hleA := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((measure_mono hsubA).trans_eq (hindA.trans hprodA))
  have hfac_pos : ∀ j : ℕ, 0 < 1 - Real.exp (-t * (j + 1)) := fun j ↦
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  rw [boltzmannMeasure_restrictedSize_toReal A ht 0, restrictedCount_zero, Nat.cast_one,
    Nat.cast_zero, mul_zero, Real.exp_zero, mul_one,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦ (hfac_pos j).le)] at hleA
  have hlog := Real.log_le_log (_root_.div_pos zero_lt_one (restrictedBoltzmannZ_pos A ht)) hleA
  rw [one_div, Real.log_inv, Real.log_prod fun j _ ↦ (hfac_pos j).ne'] at hlog
  have hsum_eq : (∑ j ∈ Finset.range N,
      if j + 1 ∈ A then -Real.log (1 - Real.exp (-t * (j + 1))) else 0) =
        -∑ j ∈ JA, Real.log (1 - Real.exp (-t * (j + 1))) := by
    dsimp only [JA]; rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  linarith

/-- Euler log-series identity for `restrictedBoltzmannZ B t` ($t > 0$). -/
theorem log_restrictedBoltzmannZ_eq_tsum (B : Set ℕ) [DecidablePred (· ∈ B)] {t : ℝ} (ht : 0 < t) :
    Real.log (restrictedBoltzmannZ B t) =
      ∑' j : ℕ, if j + 1 ∈ B then -Real.log (1 - Real.exp (-t * (j + 1))) else 0 := by
  let gB : ℕ → ℝ := fun j ↦ if j + 1 ∈ B then -Real.log (1 - Real.exp (-t * (j + 1))) else 0
  let gBc : ℕ → ℝ := fun j ↦ if j + 1 ∈ Bᶜ then -Real.log (1 - Real.exp (-t * (j + 1))) else 0
  have hgB : Summable gB := (summable_neg_log_boltzmann ht).of_nonneg_of_le
    (fun j ↦ by
      dsimp only [gB]; split_ifs <;> [exact neg_log_boltzmann_nonneg ht j; exact le_rfl])
    (fun j ↦ by
      dsimp only [gB]; split_ifs <;> [exact le_rfl; exact neg_log_boltzmann_nonneg ht j])
  have hgBc : Summable gBc := (summable_neg_log_boltzmann ht).of_nonneg_of_le
    (fun j ↦ by
      dsimp only [gBc]; split_ifs <;> [exact neg_log_boltzmann_nonneg ht j; exact le_rfl])
    (fun j ↦ by
      dsimp only [gBc]; split_ifs <;> [exact le_rfl; exact neg_log_boltzmann_nonneg ht j])
  have hle_B := le_of_tendsto hgB.hasSum.tendsto_sum_nat
    (Eventually.of_forall (sum_neg_log_le_log_restrictedBoltzmannZ B ht))
  have hle_Bc := le_of_tendsto hgBc.hasSum.tendsto_sum_nat
    (Eventually.of_forall (sum_neg_log_le_log_restrictedBoltzmannZ Bᶜ ht))
  have hsum_tot : (∑' j : ℕ, gB j) + (∑' j : ℕ, gBc j) =
      Real.log (restrictedBoltzmannZ B t) + Real.log (restrictedBoltzmannZ Bᶜ t) := by
    rw [← hgB.tsum_add hgBc, ← Real.log_mul (restrictedBoltzmannZ_pos B ht).ne'
      (restrictedBoltzmannZ_pos Bᶜ ht).ne', ← boltzmannZ_eq_mul_restrictedBoltzmannZ B ht,
      (log_boltzmannZ ht).1]
    exact tsum_congr fun j ↦ by dsimp only [gB, gBc]; by_cases hj : j + 1 ∈ B <;> simp [hj]
  linarith

/-- Whenever `p.1 < N`, `restrictedSize A p` equals the weighted multiplicity sum over `range N`. -/
theorem restrictedSize_eq_sum_multiplicity (A : Set ℕ) [DecidablePred (· ∈ A)]
    {p : Σ n : ℕ, Nat.Partition n} {N : ℕ} (hN : p.1 < N) :
    (restrictedSize A p : ℝ) = ∑ k ∈ Finset.range N,
      if k + 1 ∈ A then ((k + 1 : ℝ) * (multiplicity (k + 1) p : ℝ)) else 0 := by
  rw [restrictedSize_def]
  let s := p.2.parts.filter (· ∈ A)
  have hsub : s.toFinset ⊆ (Finset.range N).image (fun k ↦ k + 1) := fun m hm ↦ by
    have hmp := Multiset.mem_of_mem_filter (Multiset.mem_toFinset.mp hm)
    have := p.2.parts_pos hmp; have := p.2.le_of_mem_parts hmp
    exact Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
  have hnat : s.sum =
      ∑ k ∈ Finset.range N, if k + 1 ∈ A then (k + 1) * multiplicity (k + 1) p else 0 := by
    calc s.sum = ∑ m ∈ s.toFinset, s.count m * m := by
            simpa only [smul_eq_mul] using Finset.sum_multiset_count s
      _ = ∑ m ∈ (Finset.range N).image (fun k ↦ k + 1), s.count m * m :=
            Finset.sum_subset hsub fun m _ hm ↦ by
              rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hm), zero_mul]
      _ = ∑ k ∈ Finset.range N, s.count (k + 1) * (k + 1) :=
            Finset.sum_image fun _ _ _ _ h ↦ Nat.succ.inj h
      _ = ∑ k ∈ Finset.range N, if k + 1 ∈ A then (k + 1) * multiplicity (k + 1) p else 0 :=
            Finset.sum_congr rfl fun k _ ↦ by
              by_cases hkA : k + 1 ∈ A
              · simp [s, hkA, Multiset.count_filter_of_pos hkA, multiplicity_def, mul_comm]
              · simp [s, hkA]
  rw [hnat, Nat.cast_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs
  · push_cast; rfl
  · simp

private lemma hasLaw_cast_multiplicity_restricted {t : ℝ} (ht : 0 < t) (k : ℕ) :
    HasLaw (fun p : Σ n : ℕ, Nat.Partition n ↦ (multiplicity (k + 1) p : ℝ))
      ((geometricMeasure ⟨1 - Real.exp (-t * ((k + 1 : ℕ) : ℝ)),
        one_sub_exp_neg_mul_mem_unitInterval ht (Nat.succ_le_succ (Nat.zero_le k))⟩).map
        (Nat.cast : ℕ → ℝ)) (boltzmannMeasure t) where
  aemeasurable := Measurable.of_discrete.aemeasurable
  map_eq := by
    rw [← (hasLaw_multiplicity_boltzmannMeasure ht (Nat.succ_le_succ (Nat.zero_le k))).map_eq,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl

private lemma memLp_cast_multiplicity_two_restricted {t : ℝ} (ht : 0 < t) (k : ℕ) :
    MemLp (fun p : Σ n : ℕ, Nat.Partition n ↦ (multiplicity (k + 1) p : ℝ)) 2
      (boltzmannMeasure t) := by
  have hlaw := hasLaw_multiplicity_boltzmannMeasure ht (Nat.succ_le_succ (Nat.zero_le k))
  have hlt : ‖Real.exp (-t * ((k + 1 : ℕ) : ℝ))‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; push_cast
    exact Real.exp_lt_one_iff.mpr (by nlinarith)
  have hsq : Integrable (fun n : ℕ ↦ ((n : ℝ) ^ 2))
      (geometricMeasure ⟨1 - Real.exp (-t * ((k + 1 : ℕ) : ℝ)),
        one_sub_exp_neg_mul_mem_unitInterval ht (Nat.succ_le_succ (Nat.zero_le k))⟩) := by
    rw [integrable_geometricMeasure_iff (one_sub_exp_succ_ne_zero ht k)]
    exact ((summable_pow_mul_geometric_of_norm_lt_one 2 hlt).mul_left
      (1 - Real.exp (-t * ((k + 1 : ℕ) : ℝ)))).congr fun n ↦ by
        simp only [Real.norm_of_nonneg (sq_nonneg (n : ℝ)), sub_sub_cancel]; ring
  rw [← hlaw.map_eq] at hsq
  exact (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr <|
    (integrable_map_measure hsq.aestronglyMeasurable Measurable.of_discrete.aemeasurable).mp hsq

private lemma integral_mul_multiplicity_restricted {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ∫ p, ((k + 1 : ℝ) * (multiplicity (k + 1) p : ℝ)) ∂boltzmannMeasure t =
      ((k + 1 : ℝ)) / (Real.exp (t * (k + 1)) - 1) := by
  rw [integral_const_mul, TauCeti.Probability.integral_of_hasLaw_map_cast_geometricMeasure
    (hasLaw_cast_multiplicity_restricted ht k)]
  simp only [Nat.cast_add, Nat.cast_one, sub_sub_cancel]
  have hpos : 0 < Real.exp (t * (k + 1)) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have h1 : 0 < 1 - Real.exp (-t * (k + 1)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  rw [show -t * ((k : ℝ) + 1) = -(t * ((k : ℝ) + 1)) by ring, Real.exp_neg]
  field_simp [hpos.ne', h1.ne', (Real.exp_pos (t * (k + 1))).ne']

/-- Under `boltzmannMeasure t` ($t > 0$), `restrictedSize A` lies in $L^2$, has expectation
`restrictedBoltzmannMean A t`, and has variance bounded above by `boltzmannVar t`. -/
theorem integral_and_variance_restrictedSize (A : Set ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ p, (restrictedSize A p : ℝ) ∂boltzmannMeasure t = restrictedBoltzmannMean A t ∧
      MemLp (fun p ↦ (restrictedSize A p : ℝ)) 2 (boltzmannMeasure t) ∧
      variance (fun p ↦ (restrictedSize A p : ℝ)) (boltzmannMeasure t) ≤ boltzmannVar t := by
  classical
  let μ := boltzmannMeasure t
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_boltzmannMeasure ht
  let X : ℕ → (Σ n : ℕ, Nat.Partition n) → ℝ := fun k p ↦
    if k + 1 ∈ A then ((k + 1 : ℝ) * (multiplicity (k + 1) p : ℝ)) else 0
  have hX_nn : ∀ k p, 0 ≤ X k p := fun k p ↦ by dsimp only [X]; split_ifs <;> positivity
  have hX_memLp : ∀ k : ℕ, MemLp (X k) 2 μ := fun k ↦ by
    by_cases hkA : k + 1 ∈ A
    · rw [show X k = fun p ↦ (k + 1 : ℝ) * (Nat.Partition.multiplicity (k + 1) p : ℝ) by
        funext p; simp [X, hkA]]
      exact (memLp_cast_multiplicity_two_restricted ht k).const_mul (k + 1 : ℝ)
    · rw [show X k = 0 by funext p; simp [X, hkA]]; exact MemLp.zero
  have hX_int_eq : ∀ k : ℕ, ∫ p, X k p ∂μ = boltzmannMeanTerm A t k := fun k ↦ by
    by_cases hkA : k + 1 ∈ A
    · simp only [X, hkA, ↓reduceIte, boltzmannMeanTerm_of_mem t hkA]
      exact integral_mul_multiplicity_restricted ht k
    · simp [X, hkA]
  have hX_var_le : ∀ k : ℕ, variance (X k) μ ≤
      ((k + 1 : ℝ) ^ 2 * Real.exp (-t * (k + 1))) / (1 - Real.exp (-t * (k + 1))) ^ 2 := fun k ↦ by
    by_cases hkA : k + 1 ∈ A
    · rw [show X k = fun p ↦ (k + 1 : ℝ) * (Nat.Partition.multiplicity (k + 1) p : ℝ) by
          funext p; simp [X, hkA],
        variance_const_mul, TauCeti.Probability.variance_of_hasLaw_map_cast_geometricMeasure
          (hasLaw_cast_multiplicity_restricted ht k)]
      simp only [Nat.cast_add, Nat.cast_one, sub_sub_cancel]; exact le_of_eq (by ring)
    · rw [show X k = 0 by funext p; simp [X, hkA], variance_zero]; positivity
  have hX_indep : Pairwise fun i j : ℕ ↦ IndepFun (X i) (X j) μ := fun i j hij ↦
    ((iIndepFun_multiplicity_boltzmannMeasure ht).indepFun
      (i := ⟨i + 1, Nat.succ_pos i⟩) (j := ⟨j + 1, Nat.succ_pos j⟩)
      (fun h ↦ hij (by have : i + 1 = j + 1 := congrArg Subtype.val h; omega))).comp
      (Measurable.of_discrete
        (f := fun n : ℕ ↦ if i + 1 ∈ A then (i + 1 : ℝ) * (n : ℝ) else 0))
      (Measurable.of_discrete
        (f := fun n : ℕ ↦ if j + 1 ∈ A then (j + 1 : ℝ) * (n : ℝ) else 0))
  have hpt_lim : ∀ p : Σ n : ℕ, Nat.Partition n,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, X k p) atTop (nhds (restrictedSize A p : ℝ)) :=
    fun p ↦ tendsto_const_nhds.congr' <| eventually_atTop.mpr
      ⟨p.1 + 1, fun _ hN ↦ restrictedSize_eq_sum_multiplicity A hN⟩
  have hmean_eq : ∫ p, (restrictedSize A p : ℝ) ∂μ = restrictedBoltzmannMean A t := by
    have hpt_enn : ∀ p : Σ n : ℕ, Nat.Partition n,
        ENNReal.ofReal (restrictedSize A p : ℝ) = ∑' k : ℕ, ENNReal.ofReal (X k p) := fun p ↦ by
      rw [restrictedSize_eq_sum_multiplicity A (Nat.lt_succ_self p.1),
        ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hX_nn k p),
        ← tsum_eq_sum (L := .unconditional _) (f := fun k : ℕ ↦ ENNReal.ofReal (X k p))
          fun k hk ↦ by
            rw [Finset.mem_range, not_lt] at hk
            simp [X, multiplicity_eq_zero_of_lt (by omega : p.1 < k + 1)]]
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
      Measurable.of_discrete.aestronglyMeasurable]; simp_rw [hpt_enn]
    rw [lintegral_tsum fun _ ↦ Measurable.of_discrete.aemeasurable, tsum_congr fun k ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal ((hX_memLp k).integrable one_le_two)
          (Eventually.of_forall fun p ↦ hX_nn k p), hX_int_eq k],
      ← ENNReal.ofReal_tsum_of_nonneg (boltzmannMeanTerm_nonneg A ht)
        (summable_boltzmannMeanTerm A ht),
      ENNReal.toReal_ofReal (tsum_nonneg (boltzmannMeanTerm_nonneg A ht)),
      restrictedBoltzmannMean_def]
  let S : ℕ → (Σ n : ℕ, Nat.Partition n) → ℝ := fun N p ↦ ∑ k ∈ Finset.range N, X k p
  have hS_eq : ∀ N, S N = ∑ k ∈ Finset.range N, X k := fun _ ↦ by
    ext p; simp [S, Finset.sum_apply]
  have hSN_memLp : ∀ N : ℕ, MemLp (S N) 2 μ := fun N ↦
    hS_eq N ▸ memLp_finsetSum' _ fun k _ ↦ hX_memLp k
  have hSN_var_le : ∀ N : ℕ, variance (S N) μ ≤ boltzmannVar t := fun N ↦ by
    rw [hS_eq N, IndepFun.variance_sum (fun k _ ↦ hX_memLp k) (fun i _ j _ hij ↦ hX_indep hij)]
    exact (Finset.sum_le_sum fun k _ ↦ hX_var_le k).trans <| by
      rw [boltzmannVar_def]; exact (summable_boltzmannVar ht).sum_le_tsum _ fun _ _ ↦ by positivity
  have hSN_sq_bound : ∀ N : ℕ, ∫ p, (S N p) ^ 2 ∂μ ≤
      boltzmannVar t + (restrictedBoltzmannMean A t) ^ 2 := fun N ↦ by
    have hv : variance (S N) μ = (∫ p, (S N p) ^ 2 ∂μ) - (∫ p, S N p ∂μ) ^ 2 :=
      variance_eq_sub (hSN_memLp N)
    have hmean_le : ∫ p, S N p ∂μ ≤ restrictedBoltzmannMean A t := by
      rw [integral_finsetSum _ fun k _ ↦ (hX_memLp k).integrable one_le_two]; simp_rw [hX_int_eq]
      rw [restrictedBoltzmannMean_def]; exact (summable_boltzmannMeanTerm A ht).sum_le_tsum _
        fun k _ ↦ boltzmannMeanTerm_nonneg A ht k
    have hsq_le : (∫ p, S N p ∂μ) ^ 2 ≤ (restrictedBoltzmannMean A t) ^ 2 :=
      pow_le_pow_left₀ (integral_nonneg fun p ↦ Finset.sum_nonneg fun k _ ↦ hX_nn k p) hmean_le 2
    linarith [hSN_var_le N]
  have hmono_sq : Monotone (fun (N : ℕ) (p : Σ n : ℕ, Nat.Partition n) ↦
      ENNReal.ofReal ((S N p) ^ 2)) := fun _ _ hij p ↦ ENNReal.ofReal_le_ofReal <|
    pow_le_pow_left₀ (Finset.sum_nonneg fun k _ ↦ hX_nn k p)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) fun k _ _ ↦ hX_nn k p) 2
  have hsup_eq : ∀ p : Σ n : ℕ, Nat.Partition n, (⨆ N : ℕ, ENNReal.ofReal ((S N p) ^ 2)) =
      ENNReal.ofReal ((restrictedSize A p : ℝ) ^ 2) := fun p ↦
    tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ hij ↦ hmono_sq hij p)
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hpt_lim p).pow 2))
  have hlint_le : ∫⁻ p, ENNReal.ofReal ((restrictedSize A p : ℝ) ^ 2) ∂μ ≤
      ENNReal.ofReal (boltzmannVar t + (restrictedBoltzmannMean A t) ^ 2) := by
    simp_rw [← hsup_eq]; rw [lintegral_iSup (fun _ ↦ Measurable.of_discrete) hmono_sq]
    exact iSup_le fun N ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((memLp_two_iff_integrable_sq (hSN_memLp N).aestronglyMeasurable).mp (hSN_memLp N))
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hSN_sq_bound N)
  have hmemLp : MemLp (fun p ↦ (restrictedSize A p : ℝ)) 2 μ :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
      ⟨Measurable.of_discrete.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)).mpr
          (lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top)⟩
  have hint_sq_le : ∫ p, (restrictedSize A p : ℝ) ^ 2 ∂μ ≤
      boltzmannVar t + (restrictedBoltzmannMean A t) ^ 2 := by
    have heq := ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq hmemLp.aestronglyMeasurable).mp hmemLp)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hnn : 0 ≤ boltzmannVar t + (restrictedBoltzmannMean A t) ^ 2 :=
      add_nonneg (by rw [boltzmannVar_def]; exact tsum_nonneg fun _ ↦ by positivity) (sq_nonneg _)
    exact (ENNReal.ofReal_le_ofReal_iff hnn).mp (heq.trans_le hlint_le)
  have hv : variance (fun p ↦ (restrictedSize A p : ℝ)) μ =
      (∫ p, (restrictedSize A p : ℝ) ^ 2 ∂μ) - (∫ p, (restrictedSize A p : ℝ) ∂μ) ^ 2 :=
    variance_eq_sub hmemLp
  exact ⟨hmean_eq, hmemLp, by rw [hv, hmean_eq]; linarith⟩

/-- For all $A \subseteq \mathbb{N}$, `restrictedBoltzmannMean A` is continuous on $(0, \infty)$. -/
theorem continuousOn_restrictedBoltzmannMean (A : Set ℕ) :
    ContinuousOn (restrictedBoltzmannMean A) (Set.Ioi 0) := fun t₀ ht₀ ↦ by
  have hcont_ici : ContinuousOn (restrictedBoltzmannMean A) (Set.Ici (t₀ / 2)) := by
    rw [funext (restrictedBoltzmannMean_def A)]
    refine continuousOn_tsum
      (u := fun k : ℕ ↦ ((k + 1 : ℝ)) / (Real.exp ((t₀ / 2) * (k + 1)) - 1))
      (fun k ↦ ?_) (summable_boltzmannMean (half_pos ht₀)) (fun k t ht ↦ ?_)
    · by_cases hkA : k + 1 ∈ A
      · rw [show (fun t ↦ boltzmannMeanTerm A t k) =
            fun t ↦ ((k + 1 : ℝ)) / (Real.exp (t * (k + 1)) - 1) by
          funext t; exact boltzmannMeanTerm_of_mem t hkA]
        exact ContinuousOn.div continuousOn_const (by fun_prop) fun t ht ↦
          (sub_pos.mpr (Real.one_lt_exp_iff.mpr
            (by nlinarith [Set.mem_Ici.mp ht, Set.mem_Ioi.mp ht₀]))).ne'
      · rw [show (fun t ↦ boltzmannMeanTerm A t k) = 0 by
          funext t; exact boltzmannMeanTerm_of_notMem t hkA]; exact continuousOn_const
    · have htpos : 0 < t := by linarith [Set.mem_Ici.mp ht, Set.mem_Ioi.mp ht₀]
      rw [Real.norm_of_nonneg (boltzmannMeanTerm_nonneg A htpos k)]
      exact (boltzmannMeanTerm_le A htpos k).trans <| div_le_div_of_nonneg_left (by positivity)
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by nlinarith [Set.mem_Ioi.mp ht₀])))
        (sub_le_sub_right (Real.exp_le_exp.mpr (by nlinarith [Set.mem_Ici.mp ht])) 1)
  exact (hcont_ici.continuousAt (mem_of_superset
    (Icc_mem_nhds (by linarith [Set.mem_Ioi.mp ht₀]) (lt_add_one t₀))
    fun _ hx ↦ hx.1)).continuousWithinAt

/-- Chebyshev window lower bound for $\log p_A(k)$ when `restrictedBoltzmannMean A t = m`. -/
theorem exists_mem_Icc_log_restrictedCount_ge (A : Set ℕ) {t : ℝ} {m : ℕ}
    (ht : 0 < t) (hmean : restrictedBoltzmannMean A t = (m : ℝ)) :
    let M : ℕ := ⌈2 * Real.sqrt (boltzmannVar t)⌉₊
    ∃ k ∈ Finset.Icc (m - M) (m + M),
      t * ((m : ℝ) - (M : ℝ)) + Real.log (restrictedBoltzmannZ A t) -
          Real.log (2 * (M : ℝ) + 1) - Real.log 2 ≤
        Real.log (restrictedCount A k : ℝ) := by
  intro M
  let μ := boltzmannMeasure t
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_boltzmannMeasure ht
  obtain ⟨hint, hmemLp, hvar_le⟩ := integral_and_variance_restrictedSize A ht
  have hvar_pos : 0 < boltzmannVar t := by
    rw [boltzmannVar_def]
    have h1 : 0 < 1 - Real.exp (-t * ((0 : ℕ) + 1)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr
        (by simp only [Nat.cast_zero, zero_add, mul_one]; linarith))
    exact (summable_boltzmannVar ht).tsum_pos (fun _ ↦ by positivity) 0 <|
      _root_.div_pos (by positivity) (pow_pos h1 2)
  let R : ℝ := 2 * Real.sqrt (boltzmannVar t)
  let W : Set (Σ k : ℕ, Nat.Partition k) := {p | |(restrictedSize A p : ℝ) - (m : ℝ)| ≤ R}
  have hcheb : μ Wᶜ ≤ ENNReal.ofReal (1 / 4) := by
    have hsub : Wᶜ ⊆ {p | R ≤ |(restrictedSize A p : ℝ) - ∫ q, (restrictedSize A q : ℝ) ∂μ|} :=
      fun p hp ↦ by
        rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hp
        rw [Set.mem_ofPred_eq, hint, hmean]; exact hp.le
    calc μ Wᶜ ≤ μ {p | R ≤ |(restrictedSize A p : ℝ) - ∫ q, (restrictedSize A q : ℝ) ∂μ|} :=
            measure_mono hsub
      _ ≤ ENNReal.ofReal (variance (fun p ↦ (restrictedSize A p : ℝ)) μ / R ^ 2) :=
            meas_ge_le_variance_div_sq hmemLp (by positivity)
      _ ≤ ENNReal.ofReal (boltzmannVar t / R ^ 2) :=
            ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hvar_le (sq_nonneg R))
      _ = ENNReal.ofReal (1 / 4) := by
            congr 1; dsimp only [R]; rw [mul_pow, Real.sq_sqrt hvar_pos.le]
            field_simp [hvar_pos.ne']; norm_num
  have hW_ge : (1 : ℝ) / 2 ≤ (μ W).toReal := by
    have hle_toReal : (μ Wᶜ).toReal ≤ 1 / 4 := by
      simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    have hc_eq := prob_compl_eq_one_sub (μ := μ) (s := W) MeasurableSet.of_discrete
    have h1 := ENNReal.toReal_sub_of_le (prob_le_one (μ := μ) (s := W)) ENNReal.one_ne_top
    rw [ENNReal.toReal_one] at h1; linarith [congrArg ENNReal.toReal hc_eq]
  let S : Finset ℕ := Finset.Icc (m - M) (m + M)
  have hW_sub : W ⊆ ⋃ k ∈ S, {p : Σ n : ℕ, Nat.Partition n | restrictedSize A p = k} :=
    fun p hp ↦ by
      have habs := abs_le.mp (Set.mem_ofPred_eq.mp hp)
      have hR_le : R ≤ (M : ℝ) := Nat.le_ceil R
      refine Set.mem_iUnion₂.mpr ⟨restrictedSize A p, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_cases hMm : M ≤ m
        · exact Nat.cast_le (α := ℝ).mp (by rw [Nat.cast_sub hMm]; linarith)
        · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hMm)]; exact Nat.zero_le _
      · exact Nat.cast_le (α := ℝ).mp (by push_cast; linarith)
  have hsum_ge : (1 : ℝ) / 2 ≤
      ∑ k ∈ S, (μ {p : Σ n : ℕ, Nat.Partition n | restrictedSize A p = k}).toReal := by
    have hfin := measure_biUnion_finset_le (μ := μ) S
      (fun k ↦ {p : Σ n : ℕ, Nat.Partition n | restrictedSize A p = k})
    calc (1 : ℝ) / 2 ≤ (μ W).toReal := hW_ge
      _ ≤ (μ (⋃ k ∈ S, {p : Σ n : ℕ, Nat.Partition n | restrictedSize A p = k})).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hW_sub)
      _ ≤ (∑ k ∈ S, μ {p : Σ n : ℕ, Nat.Partition n | restrictedSize A p = k}).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _) hfin
      _ = ∑ k ∈ S, (μ {p : Σ n : ℕ, Nat.Partition n | restrictedSize A p = k}).toReal :=
          ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _
  have hS_card : (S.card : ℝ) ≤ 2 * (M : ℝ) + 1 := by
    exact_mod_cast (by dsimp only [S]; rw [Nat.card_Icc]; omega : S.card ≤ 2 * M + 1)
  have h2M1_pos : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
  have hex_k : ∃ k ∈ S, 1 / (2 * (2 * (M : ℝ) + 1)) ≤
      (μ {p : Σ n : ℕ, Nat.Partition n | restrictedSize A p = k}).toReal := by
    by_contra! hlt
    have hS_ne : S.Nonempty := ⟨m, Finset.mem_Icc.mpr ⟨Nat.sub_le m M, Nat.le_add_right m M⟩⟩
    have hsum_lt : (∑ k ∈ S, (μ {p | restrictedSize A p = k}).toReal) <
        (S.card : ℝ) * (1 / (2 * (2 * (M : ℝ) + 1))) := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_lt_sum_of_nonempty hS_ne hlt
    have hpos_inv : (0 : ℝ) < 1 / (2 * (2 * (M : ℝ) + 1)) :=
      _root_.div_pos zero_lt_one (by positivity)
    have h1 : (S.card : ℝ) * (1 / (2 * (2 * (M : ℝ) + 1))) ≤ 1 / 2 :=
      (by nlinarith : (S.card : ℝ) * (1 / (2 * (2 * (M : ℝ) + 1))) ≤
        (2 * (M : ℝ) + 1) * (1 / (2 * (2 * (M : ℝ) + 1)))).trans_eq
        (by field_simp [h2M1_pos.ne'])
    linarith
  obtain ⟨k, hkS, hk_ge⟩ := hex_k
  refine ⟨k, hkS, ?_⟩
  rw [boltzmannMeasure_restrictedSize_toReal A ht k] at hk_ge
  have hk_ge_sub : (m : ℝ) - (M : ℝ) ≤ (k : ℝ) := by
    have hk1 : ((m - M : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hkS).1
    by_cases hMm : M ≤ m
    · rwa [Nat.cast_sub hMm] at hk1
    · linarith [Nat.cast_lt (α := ℝ).mpr (Nat.lt_of_not_ge hMm), Nat.cast_nonneg (α := ℝ) k]
  have hexp_le : Real.exp (-t * (k : ℝ)) ≤ Real.exp (-t * ((m : ℝ) - (M : ℝ))) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hZA_pos : 0 < restrictedBoltzmannZ A t := restrictedBoltzmannZ_pos A ht
  have hk_ge' : 1 / (2 * (2 * (M : ℝ) + 1)) ≤
      (restrictedCount A k : ℝ) * Real.exp (-t * ((m : ℝ) - (M : ℝ))) /
        restrictedBoltzmannZ A t :=
    hk_ge.trans (div_le_div_of_nonneg_right
      (_root_.mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg _)) hZA_pos.le)
  have hcount_ge : restrictedBoltzmannZ A t * Real.exp (t * ((m : ℝ) - (M : ℝ))) /
      (2 * (2 * (M : ℝ) + 1)) ≤ (restrictedCount A k : ℝ) := by
    rw [le_div_iff₀ hZA_pos] at hk_ge'; rw [div_le_iff₀ (by positivity)]
    have hm1 := _root_.mul_le_mul_of_nonneg_left hk_ge'
      (by positivity : (0 : ℝ) ≤ 2 * (2 * (M : ℝ) + 1))
    field_simp [h2M1_pos.ne'] at hm1
    rw [show -(t * ((m : ℝ) - (M : ℝ))) = -t * ((m : ℝ) - (M : ℝ)) by ring] at hm1
    have hprod_le : restrictedBoltzmannZ A t * Real.exp (t * ((m : ℝ) - (M : ℝ))) ≤
        2 * (2 * (M : ℝ) + 1) * (restrictedCount A k : ℝ) *
          (Real.exp (-t * ((m : ℝ) - (M : ℝ))) * Real.exp (t * ((m : ℝ) - (M : ℝ)))) := by
      nlinarith [Real.exp_nonneg (t * ((m : ℝ) - (M : ℝ)))]
    rw [← Real.exp_add,
      show -t * ((m : ℝ) - (M : ℝ)) + t * ((m : ℝ) - (M : ℝ)) = 0 by ring,
      Real.exp_zero, mul_one] at hprod_le
    linarith
  have hlog := Real.log_le_log
    (_root_.div_pos (mul_pos hZA_pos (Real.exp_pos _)) (by positivity)) hcount_ge
  rw [Real.log_div (mul_pos hZA_pos (Real.exp_pos _)).ne' (by positivity),
    Real.log_mul hZA_pos.ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul two_ne_zero h2M1_pos.ne'] at hlog
  linarith

/-- Non-vacuity and separation witness on $A = \{k \in \mathbb{N} \mid k \text{ odd}\}$ at $t = 1$:
$A$ is nontrivial and proper, $0 < Z_A(1)$, $0 < \mu_A(1) < \mu(1)$, $Z(1) = Z_A(1) Z_{A^c}(1)$,
and $1 \le p_A(n)$ eventually along `Filter.atTop`. -/
theorem restrictedBoltzmann_nonvacuity_witness :
    let A : Set ℕ := {k : ℕ | Odd k}
    Nontrivial A ∧ A ≠ Set.univ ∧ 0 < restrictedBoltzmannZ A 1 ∧
      0 < restrictedBoltzmannMean A 1 ∧ restrictedBoltzmannMean A 1 < boltzmannMean 1 ∧
      boltzmannZ 1 = restrictedBoltzmannZ A 1 * restrictedBoltzmannZ Aᶜ 1 ∧
      (∀ᶠ n : ℕ in Filter.atTop, 1 ≤ restrictedCount A n) := by
  intro A
  have hnt : Nontrivial A := ⟨⟨1, by decide⟩, ⟨3, by decide⟩, fun h ↦ by cases h⟩
  have hne_univ : A ≠ Set.univ := fun h ↦
    absurd (h ▸ Set.mem_univ 2 : (2 : ℕ) ∈ A) (by decide : ¬ Odd 2)
  have hMpos : 0 < restrictedBoltzmannMean A 1 := by
    rw [restrictedBoltzmannMean_def]
    refine (summable_boltzmannMeanTerm A zero_lt_one).tsum_pos
      (boltzmannMeanTerm_nonneg A zero_lt_one) 0 ?_
    rw [boltzmannMeanTerm_of_mem 1 (by decide : (0 : ℕ) + 1 ∈ A)]
    exact _root_.div_pos (by positivity) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
  have hMlt : restrictedBoltzmannMean A 1 < boltzmannMean 1 := by
    rw [restrictedBoltzmannMean_def, boltzmannMean_def]
    refine (summable_boltzmannMeanTerm A zero_lt_one).tsum_lt_tsum (i := 1)
      (boltzmannMeanTerm_le A zero_lt_one) ?_ (summable_boltzmannMean zero_lt_one)
    rw [boltzmannMeanTerm_of_notMem 1 (by decide : (1 : ℕ) + 1 ∉ A)]
    exact _root_.div_pos (by positivity) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
  exact ⟨hnt, hne_univ, restrictedBoltzmannZ_pos A zero_lt_one, hMpos, hMlt,
    boltzmannZ_eq_mul_restrictedBoltzmannZ A zero_lt_one,
    eventually_one_le_restrictedCount_of_setGcd_eq_one
      (setGcd_eq_one_of_one_mem (A := A) (by decide : Odd 1))⟩

end RestrictedBoltzmann

end Papers.arxiv_2104_02692
