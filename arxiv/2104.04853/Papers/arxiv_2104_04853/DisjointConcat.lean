module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Tang, "Beyond Pointwise
   Submodularity: Non-Monotone Adaptive Submodular Maximization subject to Knapsack and
   $k$-System Constraints", arXiv:2104.04853, https://arxiv.org/abs/2104.04853. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.AdaptiveSubmodular.Policy

import PaperLib.Optimization.AdaptiveSubmodular.Telescoping

/-!
# Disjoint-Range Policy Concatenation and Complementary Bernoulli Sampling

This module formalizes the disjoint-range adaptive policy concatenation inequality and its
complementary Bernoulli subset-sampling consequences from Shaojie Tang, *Beyond Pointwise
Submodularity: Non-Monotone Adaptive Submodular Maximization subject to Knapsack and $k$-System
Constraints* (`monotoneandnonmonotone-knapsack-k-system.tex`),
without assuming adaptive monotonicity or pointwise submodularity:

* **Three-policy concatenation decomposition (`expectedUtility_concat_three_le`,
  `expectedUtility_excess_sum_nonneg`)**: for any adaptive submodular objective `(f, p)` and
  policies `πa, πb, πc` whose active ranges `πb.policyRange p` and `πc.policyRange p` are disjoint,
  the expected utility of `(πa.concat πb).concat πc` is bounded above by
  `πa.expectedUtility f p + ((πa.concat πb).expectedUtility f p - πa.expectedUtility f p) +
  ((πa.concat πc).expectedUtility f p - πa.expectedUtility f p)`, which is nonnegative whenever `f`
  is nonnegative.
* **Disjoint-range concatenation lower bound (`expectedUtility_le_concat_add_concat`)**: for a
  nonnegative adaptive submodular objective `(f, p)` and disjoint-range policies `πb, πc`,
  `πa.expectedUtility f p ≤ (πa.concat πb).expectedUtility f p +
  (πa.concat πc).expectedUtility f p`.
* **Complementary subset-partition and Bernoulli-sampling bounds
  (`expectedUtility_le_concat_ofDet_add_compl`,
  `expectedUtility_le_concat_bernoulliSample_add_one_sub`,
  `expectedUtility_le_two_mul_concat_bernoulliSample_half`)**: for any subset-restricted policy
  builder `build : Finset E → DetPolicy E O`, pairing `S` with its complement and averaging over
  `bernoulliSubsetPMF δ₀` yields the sampling concatenation bound for `δ₀ ∈ [0, 1]` and its
  symmetric specialization at `δ₀ = 1 / 2`.
* **Hypothesis sharpness (`exists_not_le_concat_add_concat_of_overlapping_range`)**: on `Fin 1`
  with `Bool` states, the disjoint-range hypothesis cannot be omitted for non-monotone nonnegative
  adaptive submodular objectives.

## Main declarations

* `Papers.arxiv_2104_04853.expectedUtility_concat_three_le`
* `Papers.arxiv_2104_04853.expectedUtility_excess_sum_nonneg`
* `Papers.arxiv_2104_04853.expectedUtility_le_concat_add_concat`
* `Papers.arxiv_2104_04853.expectedUtility_le_concat_ofDet_add_compl`
* `Papers.arxiv_2104_04853.expectedUtility_le_concat_bernoulliSample_add_one_sub`
* `Papers.arxiv_2104_04853.expectedUtility_le_two_mul_concat_bernoulliSample_half`
* `Papers.arxiv_2104_04853.exists_not_le_concat_add_concat_of_overlapping_range`

## Source correspondence

* `monotoneandnonmonotone-knapsack-k-system.tex`:
  * Equation (4) (``):
    `Papers.arxiv_2104_04853.expectedUtility_concat_three_le`.
  * Equation (5) (``):
    `Papers.arxiv_2104_04853.expectedUtility_excess_sum_nonneg`.
  * Lemma 1 (``):
    `Papers.arxiv_2104_04853.expectedUtility_le_concat_add_concat`,
    `Papers.arxiv_2104_04853.exists_not_le_concat_add_concat_of_overlapping_range`.
  * Equation (6) / conditional partition step (``):
    `Papers.arxiv_2104_04853.expectedUtility_le_concat_ofDet_add_compl`.
  * Equations (``) and (``):
    `Papers.arxiv_2104_04853.expectedUtility_le_concat_bernoulliSample_add_one_sub`,
    `Papers.arxiv_2104_04853.expectedUtility_le_two_mul_concat_bernoulliSample_half`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_04853

open AdaptiveSubmodular
open scoped BigOperators

/-! ### Three-policy concatenation bound and disjoint-range lower bound -/

section DisjointRangeConcat
variable {E O : Type*} [Fintype E] [Fintype O]

/-- For an adaptive submodular objective `(f, p)` and policies `πa, πb, πc` such that
`πb.policyRange p` and `πc.policyRange p` are disjoint, the expected utility of the three-stage
concatenation `(πa.concat πb).concat πc` is at most `πa.expectedUtility f p` plus the individual
concatenation increments of `πb` and `πc` over `πa`. -/
theorem expectedUtility_concat_three_le {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf_sub : IsAdaptiveSubmodular f p) {πa πb πc : AdaptivePolicy E O}
    (hdisj : Disjoint (πb.policyRange p) (πc.policyRange p)) :
    ((πa.concat πb).concat πc).expectedUtility f p ≤
      πa.expectedUtility f p + ((πa.concat πb).expectedUtility f p - πa.expectedUtility f p) +
        ((πa.concat πc).expectedUtility f p - πa.expectedUtility f p) := by
  have h := hf_sub.expectedUtility_concat_three_sub_le (πa := πa) hdisj
  linarith

/-- For a nonnegative adaptive submodular objective `(f, p)` and policies `πa, πb, πc` with
disjoint `πb` and `πc` ranges under `p`, the base expected utility `πa.expectedUtility f p` plus
the two concatenation increments of `πb` and `πc` over `πa` is nonnegative. -/
theorem expectedUtility_excess_sum_nonneg {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf_nonneg : ∀ S φ, 0 ≤ f S φ) (hf_sub : IsAdaptiveSubmodular f p)
    {πa πb πc : AdaptivePolicy E O}
    (hdisj : Disjoint (πb.policyRange p) (πc.policyRange p)) :
    0 ≤ πa.expectedUtility f p + ((πa.concat πb).expectedUtility f p - πa.expectedUtility f p) +
      ((πa.concat πc).expectedUtility f p - πa.expectedUtility f p) :=
  (AdaptivePolicy.expectedUtility_nonneg hf_nonneg p ((πa.concat πb).concat πc)).trans
    (expectedUtility_concat_three_le hf_sub hdisj)

/-- **Disjoint-Range Policy Concatenation Inequality**: if `f` is nonnegative and adaptive
submodular with respect to `p`, then for any policy `πa` and any two policies `πb, πc` with
`Disjoint (πb.policyRange p) (πc.policyRange p)`, the sum of the expected utilities of
`πa.concat πb` and `πa.concat πc` is at least `πa.expectedUtility f p`. -/
theorem expectedUtility_le_concat_add_concat {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf_nonneg : ∀ S φ, 0 ≤ f S φ) (hf_sub : IsAdaptiveSubmodular f p)
    (πa : AdaptivePolicy E O) {πb πc : AdaptivePolicy E O}
    (hdisj : Disjoint (πb.policyRange p) (πc.policyRange p)) :
    πa.expectedUtility f p ≤
      (πa.concat πb).expectedUtility f p + (πa.concat πc).expectedUtility f p := by
  have hexcess := expectedUtility_excess_sum_nonneg hf_nonneg hf_sub (πa := πa) hdisj
  linarith

end DisjointRangeConcat

/-! ### Complementary subset-partition and Bernoulli-sampling concatenation bounds -/

section BernoulliPartition
variable {E O : Type*} [Fintype E] [Fintype O]

/-- Pointwise complementary-partition concatenation bound: if `build T` selects only items inside
`T` on `p.support`, then for any `S : Finset E` and nonnegative adaptive submodular `(f, p)`,
`πa.expectedUtility f p` is bounded above by the sum of expected utilities of concatenating `πa`
with `build S` and with `build` on the complement of `S`. -/
theorem expectedUtility_le_concat_ofDet_add_compl {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf_nonneg : ∀ S φ, 0 ≤ f S φ) (hf_sub : IsAdaptiveSubmodular f p)
    (πa : AdaptivePolicy E O) {build : Finset E → DetPolicy E O}
    (hbuild : ∀ T : Finset E, ∀ φ ∈ p.support, (build T).selectedSet φ ⊆ T) (S : Finset E) :
    πa.expectedUtility f p ≤
      (πa.concat (AdaptivePolicy.ofDet (build S))).expectedUtility f p +
        (πa.concat (AdaptivePolicy.ofDet
          (build (by classical exact Finset.univ \ S)))).expectedUtility f p := by
  set Sc : Finset E := (by classical exact Finset.univ \ S)
  have hmem_Sc : ∀ {x : E}, x ∈ Sc → x ∉ S := by
    classical
    intro x hx
    change x ∈ Finset.univ \ S at hx
    exact (Finset.mem_sdiff.mp hx).2
  have hdisj_S : Disjoint S Sc := Finset.disjoint_right.mpr fun _ hxSc ↦ hmem_Sc hxSc
  have hdisj_pol : Disjoint ((AdaptivePolicy.ofDet (build S)).policyRange p)
      ((AdaptivePolicy.ofDet (build Sc)).policyRange p) :=
    hdisj_S.mono (AdaptivePolicy.policyRange_ofDet_subset (hbuild S))
      (AdaptivePolicy.policyRange_ofDet_subset (hbuild Sc))
  exact expectedUtility_le_concat_add_concat hf_nonneg hf_sub πa hdisj_pol

/-- Complementary Bernoulli-sampling concatenation inequality: for `0 ≤ δ₀ ≤ 1`, a nonnegative
adaptive submodular objective `(f, p)`, any policy `πa`, and any subset-confined deterministic
policy builder `build`, the sum of expected utilities of `πa` concatenated with
`AdaptivePolicy.bernoulliSample δ₀ build` and `AdaptivePolicy.bernoulliSample (1 - δ₀) build` is at
least `πa.expectedUtility f p`. -/
theorem expectedUtility_le_concat_bernoulliSample_add_one_sub {δ₀ : ℝ} (h0 : 0 ≤ δ₀)
    (h1 : δ₀ ≤ 1) {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf_nonneg : ∀ S φ, 0 ≤ f S φ) (hf_sub : IsAdaptiveSubmodular f p)
    (πa : AdaptivePolicy E O) {build : Finset E → DetPolicy E O}
    (hbuild : ∀ T : Finset E, ∀ φ ∈ p.support, (build T).selectedSet φ ⊆ T) :
    πa.expectedUtility f p ≤
      (πa.concat (AdaptivePolicy.bernoulliSample δ₀ build)).expectedUtility f p +
        (πa.concat (AdaptivePolicy.bernoulliSample (1 - δ₀) build)).expectedUtility f p := by
  rw [AdaptivePolicy.expectedUtility_concat_bernoulliSample_add_one_sub h0 h1 πa build f p]
  have hsum : ∑ S : Finset E, (bernoulliSubsetPMF δ₀ S).toReal = 1 :=
    PMF.sum_toReal_eq_one (bernoulliSubsetPMF δ₀)
  rw [← one_mul (πa.expectedUtility f p), ← hsum, Finset.sum_mul]
  refine Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  exact expectedUtility_le_concat_ofDet_add_compl (build := build) hf_nonneg hf_sub πa hbuild S

/-- Symmetric `δ₀ = 1 / 2` Bernoulli-sampling concatenation bound: under the hypotheses of
`expectedUtility_le_concat_bernoulliSample_add_one_sub`, twice the expected utility of
`πa.concat (AdaptivePolicy.bernoulliSample (1 / 2) build)` is at least `πa.expectedUtility f p`. -/
theorem expectedUtility_le_two_mul_concat_bernoulliSample_half
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf_nonneg : ∀ S φ, 0 ≤ f S φ) (hf_sub : IsAdaptiveSubmodular f p)
    (πa : AdaptivePolicy E O) {build : Finset E → DetPolicy E O}
    (hbuild : ∀ T : Finset E, ∀ φ ∈ p.support, (build T).selectedSet φ ⊆ T) :
    πa.expectedUtility f p ≤
      2 * (πa.concat (AdaptivePolicy.bernoulliSample (1 / 2) build)).expectedUtility f p := by
  have h := expectedUtility_le_concat_bernoulliSample_add_one_sub
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    hf_nonneg hf_sub πa hbuild
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf] at h
  linarith

end BernoulliPartition

/-! ### Sharpness of the disjoint-range hypothesis -/

section Sharpness

private lemma sum_pure_toReal_mul {α : Type*} [Fintype α] (a₀ : α) (g : α → ℝ) :
    ∑ a : α, (PMF.pure a₀ a).toReal * g a = g a₀ := by
  classical
  have hterm : ∀ a : α, (PMF.pure a₀ a).toReal * g a = if a = a₀ then g a₀ else 0 := fun a ↦ by
    by_cases ha : a = a₀
    · subst ha; simp
    · simp [PMF.pure_apply, ha]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Sharpness of Disjoint Policy Ranges**: on `E = Fin 1` with `O = Bool`, there exist a
nonnegative adaptive submodular objective `f`, a prior `p`, and adaptive policies `πa, πb, πc`
(with overlapping `πb, πc` ranges) such that
`(πa.concat πb).expectedUtility f p + (πa.concat πc).expectedUtility f p <
πa.expectedUtility f p`. -/
theorem exists_not_le_concat_add_concat_of_overlapping_range :
    ∃ (f : Finset (Fin 1) → (Fin 1 → Bool) → ℝ) (p : PMF (Fin 1 → Bool))
      (πa πb πc : AdaptivePolicy (Fin 1) Bool),
      (∀ S φ, 0 ≤ f S φ) ∧
      IsAdaptiveSubmodular f p ∧
      ¬ Disjoint (πb.policyRange p) (πc.policyRange p) ∧
      (πa.concat πb).expectedUtility f p + (πa.concat πc).expectedUtility f p <
        πa.expectedUtility f p := by
  classical
  let f : Finset (Fin 1) → (Fin 1 → Bool) → ℝ := fun S _ ↦ 1 - (S.card : ℝ)
  let φ₀ : Fin 1 → Bool := fun _ ↦ false
  let p : PMF (Fin 1 → Bool) := PMF.pure φ₀
  let πa : AdaptivePolicy (Fin 1) Bool := AdaptivePolicy.ofDet DetPolicy.done
  let πb : AdaptivePolicy (Fin 1) Bool := AdaptivePolicy.ofDet (DetPolicy.singleton 0)
  refine ⟨f, p, πa, πb, πb, ?_, ?_, ?_, ?_⟩
  · intro S _
    have hle : S.card ≤ 1 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin 1)
    have hcast : (S.card : ℝ) ≤ 1 := by exact_mod_cast hle
    dsimp only [f]
    linarith
  · rw [isAdaptiveSubmodular_pure_iff, TauCeti.isSubmodular_def]
    intro A B
    have hcard : ((A ⊔ B).card : ℝ) + ((A ⊓ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
      exact_mod_cast Finset.card_union_add_card_inter A B
    dsimp only [f]
    linarith
  · have hmem : (0 : Fin 1) ∈ πb.policyRange p := by
      rw [AdaptivePolicy.mem_policyRange_iff]
      refine ⟨DetPolicy.singleton 0, ?_, φ₀, by simp [p], ?_⟩
      · rw [AdaptivePolicy.law_ofDet]
        simp
      · rw [DetPolicy.selectedSet_singleton]
        exact Finset.mem_singleton_self 0
    exact Finset.not_disjoint_iff.mpr ⟨0, hmem, hmem⟩
  · have hπa : πa.expectedUtility f p = 1 := by
      rw [AdaptivePolicy.expectedUtility_ofDet, sum_pure_toReal_mul]
      simp [f, DetPolicy.selectedSet_done]
    have hπab : (πa.concat πb).expectedUtility f p = 0 := by
      rw [AdaptivePolicy.expectedUtility_concat]
      simp only [πa, πb, AdaptivePolicy.law_ofDet]
      have h1 : (∑ d₁ : DetPolicy (Fin 1) Bool, ∑ d₂ : DetPolicy (Fin 1) Bool,
          (PMF.pure DetPolicy.done d₁).toReal *
            (PMF.pure (DetPolicy.singleton 0) d₂).toReal *
            (AdaptivePolicy.ofDet (d₁.concat d₂)).expectedUtility f p) =
          (AdaptivePolicy.ofDet
            (DetPolicy.done.concat (DetPolicy.singleton 0))).expectedUtility f p := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [sum_pure_toReal_mul, sum_pure_toReal_mul]
      rw [h1, AdaptivePolicy.expectedUtility_ofDet, sum_pure_toReal_mul]
      simp [f, DetPolicy.selectedSet_concat, DetPolicy.selectedSet_done,
        DetPolicy.selectedSet_singleton]
    linarith

end Sharpness

end Papers.arxiv_2104_04853
