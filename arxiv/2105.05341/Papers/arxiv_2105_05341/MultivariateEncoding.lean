module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Wang, Fushing Hsieh, "An Encoding
   Approach for Stable Change Point Detection", arXiv:2105.05341 (v1),
   https://arxiv.org/abs/2105.05341. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity

/-!
# Multivariate Encoding and Within-Group Variance Aggregation

Formalization of the multivariate encoding framework and within-group variance aggregation
statistic (Sections 3.1–3.3) from Wang and Hsieh (2021),
*An Encoding Approach for Stable Change Point Detection* (`arXiv:2105.05341v1`), in Lean with
standard Lean axioms.

## Main declarations

- **Section 3.1**: `excursionEncode`, `subareaEncode`, `sum_subareaEncode_le_one`,
  `sum_subareaEncode_eq_one`, `segmentSubareaProb`, `segmentSubareaProb_eq_integral`,
  `sum_segmentSubareaProb_eq_one`.
- **Section 3.2**: `singleCutLeftEst`, `singleCutRightEst`, `multinomialChiSqStat`,
  `multinomialChiSqStat_nonneg`, `multinomialChiSqStat_eq_weighted_prop`.
- **Section 3.3**: `canonicalCuts`, `segmentIntervals`, `segmentIntervals_not_straddle`,
  `segmentEmpiricalMean`, `piecewiseSegmentMean`, `piecewiseSegmentMean_eq_of_mem`,
  `piecewiseSegmentMean_single_cut_left`, `piecewiseSegmentMean_single_cut_right`,
  `reconstructedParamVec`, `segmentMeanVec`, `withinGroupVariance`, `withinGroupVariance_nonneg`,
  `withinGroupVariance_singleton`, `withinGroupVariance_eq_sum_coord`,
  `withinGroupVariance_reconstructedParamVec_eq_zero`, `designMatrix`.

## Source correspondence

From `main.tex` (`arXiv:2105.05341v1`):
- Section 3.1 (Eq. (2), Eq. (3), Eq. (4)): `excursionEncode`,
  `subareaEncode`, `segmentSubareaProb`, and partition sum/integral identities.
- Section 3.2 (Eq. (5), Eq. (6), line 188): `singleCutLeftEst`,
  `singleCutRightEst`, `multinomialChiSqStat`.
- Section 3.3 (lines 214–232, Eq. (7), Eq. (8)): `canonicalCuts`,
  `segmentIntervals`, `piecewiseSegmentMean`, `reconstructedParamVec`, `segmentMeanVec`,
  `withinGroupVariance`, `designMatrix`.

## Formalization Notes

None in the formalized definitions; note that the unnumbered display formula for `\chi_\tau^2`
in Section 3.2 (line 188 of `arXiv:2105.05341v1`) prints segment proportions
`\hat{p}_{1,\tau}^{(j)}` and `\hat{p}_{2,\tau}^{(j)}` in place of the pooled expected counts
`\tau \hat{p}_\tau^{(j)}` and `(N - \tau)\hat{p}_\tau^{(j)}`. We formalize the exact printed
formula as `multinomialChiSqStat` and establish `multinomialChiSqStat_eq_weighted_prop`.
-/

public section

open Filter Finset Function MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2105_05341

/-! ### Section 3.1: Excursion and Subarea Partition Encoding -/

/-- Excursion indicator encoding of `X : ℕ → ℝ` with thresholds `α` and `β`: returns `1` if
`X t ≤ α` or `β ≤ X t`, and `0` otherwise. -/
@[nolint defsWithUnderscore, expose]
noncomputable def excursionEncode (α β : ℝ) (X : ℕ → ℝ) (t : ℕ) : ℕ :=
  if X t ≤ α ∨ β ≤ X t then 1 else 0
lemma excursionEncode_def (α β : ℝ) (X : ℕ → ℝ) (t : ℕ) :
    excursionEncode α β X t = if X t ≤ α ∨ β ≤ X t then 1 else 0 := rfl
@[simp, grind =] lemma excursionEncode_eq_one_iff (α β : ℝ) (X : ℕ → ℝ) (t : ℕ) :
    excursionEncode α β X t = 1 ↔ X t ≤ α ∨ β ≤ X t := by
  rw [excursionEncode_def]; split_ifs with h <;> simp [h]
@[simp, grind =] lemma excursionEncode_eq_zero_iff (α β : ℝ) (X : ℕ → ℝ) (t : ℕ) :
    excursionEncode α β X t = 0 ↔ α < X t ∧ X t < β := by
  rw [excursionEncode_def]; split_ifs with h
  · simp only [false_iff, not_and, not_lt]
    intro hα; rcases h with h1 | h2 <;> [exact absurd h1 (not_le.mpr hα); exact h2]
  · push Not at h; simp [h]
lemma excursionEncode_le_one (α β : ℝ) (X : ℕ → ℝ) (t : ℕ) : excursionEncode α β X t ≤ 1 := by
  rw [excursionEncode_def]; split_ifs <;> omega

/-- Subarea indicator encoding of `X : ℕ → 𝒳` against `B : Fin V → Set 𝒳`: returns `1` if
`X t ∈ B j`, and `0` otherwise. -/
@[nolint defsWithUnderscore, expose]
def subareaEncode {𝒳 : Type*} {V : ℕ} (B : Fin V → Set 𝒳) [∀ j, DecidablePred (· ∈ B j)]
    (X : ℕ → 𝒳) (j : Fin V) (t : ℕ) : ℕ := if X t ∈ B j then 1 else 0
lemma subareaEncode_def {𝒳 : Type*} {V : ℕ} (B : Fin V → Set 𝒳)
    [∀ j, DecidablePred (· ∈ B j)] (X : ℕ → 𝒳) (j : Fin V) (t : ℕ) :
    subareaEncode B X j t = if X t ∈ B j then 1 else 0 := rfl
@[simp, grind =] lemma subareaEncode_eq_one_iff {𝒳 : Type*} {V : ℕ} (B : Fin V → Set 𝒳)
    [∀ j, DecidablePred (· ∈ B j)] (X : ℕ → 𝒳) (j : Fin V) (t : ℕ) :
    subareaEncode B X j t = 1 ↔ X t ∈ B j := by
  rw [subareaEncode_def]; split_ifs with h <;> simp [h]
@[simp, grind =] lemma subareaEncode_eq_zero_iff {𝒳 : Type*} {V : ℕ} (B : Fin V → Set 𝒳)
    [∀ j, DecidablePred (· ∈ B j)] (X : ℕ → 𝒳) (j : Fin V) (t : ℕ) :
    subareaEncode B X j t = 0 ↔ X t ∉ B j := by
  rw [subareaEncode_def]; split_ifs with h <;> simp [h]
lemma subareaEncode_le_one {𝒳 : Type*} {V : ℕ} (B : Fin V → Set 𝒳)
    [∀ j, DecidablePred (· ∈ B j)] (X : ℕ → 𝒳) (j : Fin V) (t : ℕ) :
    subareaEncode B X j t ≤ 1 := by rw [subareaEncode_def]; split_ifs <;> omega

/-- When `B : Fin V → Set 𝒳` is pairwise disjoint, at most one subarea indicator equals `1`
at any time `t`, so their sum across `j : Fin V` is at most `1`. -/
theorem sum_subareaEncode_le_one {𝒳 : Type*} {V : ℕ} (B : Fin V → Set 𝒳)
    [∀ j, DecidablePred (· ∈ B j)] (hdisj : Pairwise (Disjoint on B))
    (X : ℕ → 𝒳) (t : ℕ) : ∑ j : Fin V, subareaEncode B X j t ≤ 1 := by
  by_cases hex : ∃ j₀ : Fin V, X t ∈ B j₀
  · obtain ⟨j₀, hj₀⟩ := hex; rw [Finset.sum_eq_single j₀]
    · exact subareaEncode_le_one B X j₀ t
    · intro j _ hne; rw [subareaEncode_eq_zero_iff]; exact Set.disjoint_left.mp (hdisj hne.symm) hj₀
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  · push Not at hex
    rw [Finset.sum_eq_zero fun j _ ↦ (subareaEncode_eq_zero_iff B X j t).mpr (hex j)]; omega

/-- When `B : Fin V → Set 𝒳` is a pairwise disjoint cover of `Set.univ`, the subarea indicators
sum to `1` at every time `t`. -/
theorem sum_subareaEncode_eq_one {𝒳 : Type*} {V : ℕ} (B : Fin V → Set 𝒳)
    [∀ j, DecidablePred (· ∈ B j)] (hdisj : Pairwise (Disjoint on B))
    (huniv : (⋃ j, B j) = Set.univ) (X : ℕ → 𝒳) (t : ℕ) :
    ∑ j : Fin V, subareaEncode B X j t = 1 := by
  obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp (huniv ▸ Set.mem_univ (X t))
  rw [Finset.sum_eq_single j₀]
  · exact (subareaEncode_eq_one_iff B X j₀ t).mpr hj₀
  · intro j _ hne; rw [subareaEncode_eq_zero_iff]; exact Set.disjoint_left.mp (hdisj hne.symm) hj₀
  · intro hmem; exact absurd (Finset.mem_univ j₀) hmem

/-- True segment Bernoulli probability `p_i^{(j)} = μ.real (B j)` associated with subarea `B j`
under probability distribution `μ`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def segmentSubareaProb {𝒳 : Type*} [MeasurableSpace 𝒳] {V : ℕ}
    (μ : Measure 𝒳) (B : Fin V → Set 𝒳) (j : Fin V) : ℝ := μ.real (B j)
lemma segmentSubareaProb_def {𝒳 : Type*} [MeasurableSpace 𝒳] {V : ℕ}
    (μ : Measure 𝒳) (B : Fin V → Set 𝒳) (j : Fin V) :
    segmentSubareaProb μ B j = μ.real (B j) := rfl
lemma segmentSubareaProb_nonneg {𝒳 : Type*} [MeasurableSpace 𝒳] {V : ℕ}
    (μ : Measure 𝒳) (B : Fin V → Set 𝒳) (j : Fin V) :
    0 ≤ segmentSubareaProb μ B j := MeasureTheory.measureReal_nonneg
lemma segmentSubareaProb_le_one {𝒳 : Type*} [MeasurableSpace 𝒳] {V : ℕ}
    (μ : Measure 𝒳) [IsProbabilityMeasure μ] (B : Fin V → Set 𝒳) (j : Fin V) :
    segmentSubareaProb μ B j ≤ 1 := MeasureTheory.measureReal_le_one

/-- Integral identity `p_i^{(j)} = ∫_{B^{(j)}} 1 dμ` for measurable subareas. -/
theorem segmentSubareaProb_eq_integral {𝒳 : Type*} [MeasurableSpace 𝒳] {V : ℕ}
    (μ : Measure 𝒳) (B : Fin V → Set 𝒳) (j : Fin V) (hB : MeasurableSet (B j)) :
    segmentSubareaProb μ B j = ∫ x, (B j).indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
  rw [segmentSubareaProb_def]; exact (MeasureTheory.integral_indicator_one hB).symm

/-- Under a probability measure `μ`, the subarea probabilities of any measurable partition of
`Set.univ` sum to `1`. -/
theorem sum_segmentSubareaProb_eq_one {𝒳 : Type*} [MeasurableSpace 𝒳] {V : ℕ}
    (μ : Measure 𝒳) [IsProbabilityMeasure μ] (B : Fin V → Set 𝒳)
    (hmeas : ∀ j, MeasurableSet (B j)) (hdisj : Pairwise (Disjoint on B))
    (huniv : (⋃ j, B j) = Set.univ) : ∑ j : Fin V, segmentSubareaProb μ B j = 1 := by
  simp only [segmentSubareaProb_def]
  rw [← MeasureTheory.measureReal_iUnion_fintype hdisj hmeas, huniv]; simp

/-! ### Section 3.2: Single-Cut Estimators and Chi-Square Statistic -/

private lemma sum_indicator_Ioc_le (E : ℕ → ℕ) (a b : ℕ) :
    (∑ t ∈ Finset.Ioc a b, if E t = 1 then (1 : ℝ) else 0) ≤ ((b - a : ℕ) : ℝ) := by
  calc (∑ t ∈ Finset.Ioc a b, if E t = 1 then (1 : ℝ) else 0)
      ≤ ∑ _t ∈ Finset.Ioc a b, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ by split_ifs <;> norm_num
    _ = ((b - a : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]

/-- Pre-cut empirical Bernoulli parameter estimator `\hat{p}_{1,\tau}` over `t ∈ (0, τ]`. -/
@[nolint defsWithUnderscore, expose] noncomputable def singleCutLeftEst (E : ℕ → ℕ) (τ : ℕ) : ℝ :=
  (∑ t ∈ Finset.Ioc 0 τ, if E t = 1 then (1 : ℝ) else 0) / τ
lemma singleCutLeftEst_def (E : ℕ → ℕ) (τ : ℕ) :
    singleCutLeftEst E τ = (∑ t ∈ Finset.Ioc 0 τ, if E t = 1 then (1 : ℝ) else 0) / τ := rfl

/-- Post-cut empirical Bernoulli parameter estimator `\hat{p}_{2,\tau}` over `t ∈ (τ, N]`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def singleCutRightEst (E : ℕ → ℕ) (τ N : ℕ) : ℝ :=
  (∑ t ∈ Finset.Ioc τ N, if E t = 1 then (1 : ℝ) else 0) / ((N - τ : ℕ) : ℝ)
lemma singleCutRightEst_def (E : ℕ → ℕ) (τ N : ℕ) :
    singleCutRightEst E τ N =
      (∑ t ∈ Finset.Ioc τ N, if E t = 1 then (1 : ℝ) else 0) / ((N - τ : ℕ) : ℝ) := rfl
lemma singleCutLeftEst_mem_Icc (E : ℕ → ℕ) (τ : ℕ) : singleCutLeftEst E τ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by rw [singleCutLeftEst_def]; positivity, by
    rw [singleCutLeftEst_def]
    exact div_le_one_of_le₀ (by simpa using sum_indicator_Ioc_le E 0 τ) (Nat.cast_nonneg τ)⟩
lemma singleCutRightEst_mem_Icc (E : ℕ → ℕ) (τ N : ℕ) :
    singleCutRightEst E τ N ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by rw [singleCutRightEst_def]; positivity, by
    rw [singleCutRightEst_def]
    exact div_le_one_of_le₀ (sum_indicator_Ioc_le E τ N) (Nat.cast_nonneg _)⟩

/-- Two-sample chi-square test statistic `\chi_\tau^2` at candidate cut `τ` over `V` encoded
Bernoulli sequences `E : Fin V → ℕ → ℕ`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def multinomialChiSqStat {V : ℕ} (E : Fin V → ℕ → ℕ) (τ N : ℕ) : ℝ :=
  ∑ j : Fin V,
    (((∑ t ∈ Finset.Ioc 0 τ, if E j t = 1 then (1 : ℝ) else 0) -
        singleCutLeftEst (E j) τ) ^ 2 / singleCutLeftEst (E j) τ +
      ((∑ t ∈ Finset.Ioc τ N, if E j t = 1 then (1 : ℝ) else 0) -
        singleCutRightEst (E j) τ N) ^ 2 / singleCutRightEst (E j) τ N)
lemma multinomialChiSqStat_def {V : ℕ} (E : Fin V → ℕ → ℕ) (τ N : ℕ) :
    multinomialChiSqStat E τ N =
      ∑ j : Fin V,
        (((∑ t ∈ Finset.Ioc 0 τ, if E j t = 1 then (1 : ℝ) else 0) -
            singleCutLeftEst (E j) τ) ^ 2 / singleCutLeftEst (E j) τ +
          ((∑ t ∈ Finset.Ioc τ N, if E j t = 1 then (1 : ℝ) else 0) -
            singleCutRightEst (E j) τ N) ^ 2 / singleCutRightEst (E j) τ N) := rfl

/-- `multinomialChiSqStat` is everywhere nonnegative. -/
theorem multinomialChiSqStat_nonneg {V : ℕ} (E : Fin V → ℕ → ℕ) (τ N : ℕ) :
    0 ≤ multinomialChiSqStat E τ N := by
  rw [multinomialChiSqStat_def]
  exact Finset.sum_nonneg fun j _ ↦
    add_nonneg (div_nonneg (sq_nonneg _) (singleCutLeftEst_mem_Icc (E j) τ).1)
      (div_nonneg (sq_nonneg _) (singleCutRightEst_mem_Icc (E j) τ N).1)

private lemma sub_div_sq_div_self {c n : ℝ} (hn : n ≠ 0) :
    (c - c / n) ^ 2 / (c / n) = (n - 1) ^ 2 * (c / n) := by
  by_cases hc : c = 0
  · simp [hc]
  · have hcn : c / n ≠ 0 := div_ne_zero hc hn; field_simp

/-- For an interior cut `0 < τ < N`, `multinomialChiSqStat` simplifies algebraically to the
segment-length-weighted sum of `singleCutLeftEst` and `singleCutRightEst`. -/
theorem multinomialChiSqStat_eq_weighted_prop {V : ℕ} (E : Fin V → ℕ → ℕ) {τ N : ℕ}
    (hτ₀ : 0 < τ) (hτN : τ < N) :
    multinomialChiSqStat E τ N =
      ∑ j : Fin V,
        (((τ : ℝ) - 1) ^ 2 * singleCutLeftEst (E j) τ +
          (((N - τ : ℕ) : ℝ) - 1) ^ 2 * singleCutRightEst (E j) τ N) := by
  rw [multinomialChiSqStat_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [singleCutLeftEst_def, singleCutRightEst_def,
    sub_div_sq_div_self (Nat.cast_ne_zero.mpr (by omega)),
    sub_div_sq_div_self (Nat.cast_ne_zero.mpr (by omega))]

/-! ### Section 3.3: Piecewise Parameter Reconstruction, Within-Group Variance, and Design Matrix -/

/-- Canonical strictly ascending list of interior change-point locations in `(0, N)` extracted
from `cuts`. -/
@[nolint defsWithUnderscore, expose] def canonicalCuts (N : ℕ) (cuts : List ℕ) : List ℕ :=
  (cuts.toFinset.filter fun τ ↦ 0 < τ ∧ τ < N).sort (· ≤ ·)
lemma canonicalCuts_def (N : ℕ) (cuts : List ℕ) :
    canonicalCuts N cuts = (cuts.toFinset.filter fun τ ↦ 0 < τ ∧ τ < N).sort (· ≤ ·) := rfl
@[simp, grind =] lemma mem_canonicalCuts {N τ : ℕ} {cuts : List ℕ} :
    τ ∈ canonicalCuts N cuts ↔ τ ∈ cuts ∧ 0 < τ ∧ τ < N := by
  rw [canonicalCuts_def, Finset.mem_sort, Finset.mem_filter, List.mem_toFinset]

private lemma pairwise_lt_of_le_nodup :
    ∀ {l : List ℕ}, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | _ :: _, hle, hnd => by
      rw [List.pairwise_cons] at hle ⊢; rw [List.nodup_cons] at hnd
      exact ⟨fun b hb ↦ lt_of_le_of_ne (hle.1 b hb) (fun hab ↦ hnd.1 (hab ▸ hb)),
        pairwise_lt_of_le_nodup hle.2 hnd.2⟩

lemma canonicalCuts_pairwise_lt (N : ℕ) (cuts : List ℕ) :
    (canonicalCuts N cuts).Pairwise (· < ·) := by
  rw [canonicalCuts_def]; set s := cuts.toFinset.filter fun τ ↦ 0 < τ ∧ τ < N
  exact pairwise_lt_of_le_nodup (Finset.pairwise_sort s (· ≤ ·)) (Finset.sort_nodup s (· ≤ ·))

lemma canonicalCuts_eq_self {N : ℕ} {cuts : List ℕ} (hsort : cuts.Pairwise (· < ·))
    (hbnd : ∀ τ ∈ cuts, 0 < τ ∧ τ < N) : canonicalCuts N cuts = cuts := by
  rw [canonicalCuts_def]
  have hfilt : cuts.toFinset.filter (fun τ ↦ 0 < τ ∧ τ < N) = cuts.toFinset := by
    ext τ; simp only [Finset.mem_filter, List.mem_toFinset, and_iff_left_iff_imp]; exact hbnd τ
  rw [hfilt, List.toFinset_sort (· ≤ ·) hsort.nodup]; exact hsort.imp le_of_lt

/-- Consecutive half-open segment intervals `(a, b]` partitioning `(0, N]` induced by `cuts`. -/
@[nolint defsWithUnderscore, expose] def segmentIntervals (N : ℕ) (cuts : List ℕ) : List (ℕ × ℕ) :=
  if N = 0 then [] else let pts := 0 :: canonicalCuts N cuts ++ [N]; pts.zip pts.tail
lemma segmentIntervals_def (N : ℕ) (cuts : List ℕ) :
    segmentIntervals N cuts =
      if N = 0 then [] else let pts := 0 :: canonicalCuts N cuts ++ [N]; pts.zip pts.tail := rfl
@[simp] lemma segmentIntervals_zero (cuts : List ℕ) : segmentIntervals 0 cuts = [] := rfl
lemma segmentIntervals_nil {N : ℕ} (hN : 0 < N) : segmentIntervals N [] = [(0, N)] := by
  have hne : N ≠ 0 := by omega
  have hcan : canonicalCuts N [] = [] := by rw [canonicalCuts_def]; simp
  simp [segmentIntervals_def, hne, hcan]
lemma segmentIntervals_singleton {N τ : ℕ} (hτ₀ : 0 < τ) (hτN : τ < N) :
    segmentIntervals N [τ] = [(0, τ), (τ, N)] := by
  have hne : N ≠ 0 := by omega
  have hcan : canonicalCuts N [τ] = [τ] :=
    canonicalCuts_eq_self (List.pairwise_singleton _ _) (by simp [hτ₀, hτN])
  simp [segmentIntervals_def, hne, hcan]

private lemma chain_lt_zip_tail :
    ∀ (rest : List ℕ) (a : ℕ), (a :: rest).Pairwise (· < ·) →
      (∀ ab ∈ (a :: rest).zip (a :: rest).tail, ab.1 < ab.2) ∧
      ((a :: rest).zip (a :: rest).tail).Pairwise
        (fun s₁ s₂ ↦ Disjoint (Finset.Ioc s₁.1 s₁.2) (Finset.Ioc s₂.1 s₂.2))
  | [], a, _ => by simp
  | b :: rest, a, hp => by
      have hab : a < b := (List.pairwise_cons.mp hp).1 b List.mem_cons_self
      have htail : (b :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hp).2
      obtain ⟨ih_lt, ih_disj⟩ := chain_lt_zip_tail rest b htail
      rw [show (a :: b :: rest).zip (a :: b :: rest).tail =
        (a, b) :: (b :: rest).zip (b :: rest).tail from rfl]
      refine ⟨fun ab h ↦ (List.mem_cons.mp h).elim (fun e ↦ e ▸ hab) (ih_lt ab),
        List.pairwise_cons.mpr ⟨fun cd hcd ↦ ?_, ih_disj⟩⟩
      have hbc : b ≤ cd.1 := (List.mem_cons.mp (List.of_mem_zip hcd).1).elim
        (fun e ↦ e ▸ le_rfl) (fun hc ↦ le_of_lt ((List.pairwise_cons.mp htail).1 cd.1 hc))
      rw [Finset.disjoint_left]; intro t ht1 ht2; rw [Finset.mem_Ioc] at ht1 ht2; omega

private lemma pts_pairwise_lt {N : ℕ} (hN : 0 < N) (cuts : List ℕ) :
    (0 :: canonicalCuts N cuts ++ [N]).Pairwise (· < ·) := by
  have happ : (canonicalCuts N cuts ++ [N]).Pairwise (· < ·) :=
    List.pairwise_append.mpr ⟨canonicalCuts_pairwise_lt N cuts, List.pairwise_singleton _ _,
      fun x hx y hy ↦ by
        rw [List.mem_singleton] at hy; subst hy; exact (mem_canonicalCuts.mp hx).2.2⟩
  rw [List.cons_append, List.pairwise_cons]
  refine ⟨fun y hy ↦ ?_, happ⟩
  rcases List.mem_append.mp hy with hy_cs | hy_N
  · exact (mem_canonicalCuts.mp hy_cs).2.1
  · rw [List.mem_singleton] at hy_N; subst hy_N; exact hN

lemma segmentIntervals_lt {N a b : ℕ} {cuts : List ℕ} (hab : (a, b) ∈ segmentIntervals N cuts) :
    a < b := by
  rw [segmentIntervals_def] at hab; split_ifs at hab with hN
  · simp at hab
  · exact (chain_lt_zip_tail _ 0 (pts_pairwise_lt (Nat.pos_of_ne_zero hN) cuts)).1 (a, b) hab

lemma segmentIntervals_pairwise_disjoint (N : ℕ) (cuts : List ℕ) :
    (segmentIntervals N cuts).Pairwise
      (fun s₁ s₂ ↦ Disjoint (Finset.Ioc s₁.1 s₁.2) (Finset.Ioc s₂.1 s₂.2)) := by
  rw [segmentIntervals_def]; split_ifs with hN
  · exact List.Pairwise.nil
  · exact (chain_lt_zip_tail _ 0 (pts_pairwise_lt (Nat.pos_of_ne_zero hN) cuts)).2

private lemma mem_zip_tail_exists :
    ∀ (rest : List ℕ) (a t : ℕ), (a :: rest).Pairwise (· < ·) →
      a < t → t ≤ (a :: rest).getLast (List.cons_ne_nil a rest) →
      ∃ ab ∈ (a :: rest).zip (a :: rest).tail, t ∈ Finset.Ioc ab.1 ab.2
  | [], a, t, _, hat, hta => by simp at hta; omega
  | b :: rest, a, t, hp, hat, htlast => by
      rw [show (a :: b :: rest).zip (a :: b :: rest).tail =
        (a, b) :: (b :: rest).zip (b :: rest).tail from rfl]
      by_cases htb : t ≤ b
      · exact ⟨(a, b), List.mem_cons_self, Finset.mem_Ioc.mpr ⟨hat, htb⟩⟩
      · push Not at htb
        rw [List.getLast_cons (List.cons_ne_nil b rest)] at htlast
        obtain ⟨ab, hm, ht⟩ := mem_zip_tail_exists rest b t (List.pairwise_cons.mp hp).2 htb htlast
        exact ⟨ab, List.mem_cons_of_mem (a, b) hm, ht⟩

lemma exists_mem_segmentIntervals_of_mem_Ioc {N t : ℕ} (cuts : List ℕ)
    (ht : t ∈ Finset.Ioc 0 N) : ∃ ab ∈ segmentIntervals N cuts, t ∈ Finset.Ioc ab.1 ab.2 := by
  rw [Finset.mem_Ioc] at ht; have hne : N ≠ 0 := by omega
  rw [segmentIntervals_def]; split_ifs with hN
  · exact absurd hN hne
  · have hlast : t ≤ (0 :: (canonicalCuts N cuts ++ [N])).getLast
        (List.cons_ne_nil 0 (canonicalCuts N cuts ++ [N])) := by
      rw [List.getLast_cons (List.append_ne_nil_of_right_ne_nil (canonicalCuts N cuts)
        (List.cons_ne_nil N [])), List.getLast_append_singleton]; exact ht.2
    exact mem_zip_tail_exists (canonicalCuts N cuts ++ [N]) 0 t
      (pts_pairwise_lt (Nat.pos_of_ne_zero hne) cuts) ht.1 hlast

/-- Empirical Bernoulli parameter `(∑ s ∈ Finset.Ioc a b, 1_{E s = 1}) / (b - a)` on `(a, b]`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def segmentEmpiricalMean (E : ℕ → ℕ) (a b : ℕ) : ℝ :=
  (∑ s ∈ Finset.Ioc a b, if E s = 1 then (1 : ℝ) else 0) / ((b - a : ℕ) : ℝ)
lemma segmentEmpiricalMean_def (E : ℕ → ℕ) (a b : ℕ) :
    segmentEmpiricalMean E a b =
      (∑ s ∈ Finset.Ioc a b, if E s = 1 then (1 : ℝ) else 0) / ((b - a : ℕ) : ℝ) := rfl
lemma segmentEmpiricalMean_mem_Icc (E : ℕ → ℕ) (a b : ℕ) :
    segmentEmpiricalMean E a b ∈ Set.Icc (0 : ℝ) 1 := by
  rw [segmentEmpiricalMean_def]
  exact ⟨by positivity, div_le_one_of_le₀ (sum_indicator_Ioc_le E a b) (Nat.cast_nonneg _)⟩

/-- Piecewise-constant empirical Bernoulli parameter `\hat{r}_t^{(j)}` at time `t` over the
partition of `(0, N]` by `cuts`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def piecewiseSegmentMean (E : ℕ → ℕ) (cuts : List ℕ) (N t : ℕ) : ℝ :=
  match (segmentIntervals N cuts).find? fun ab ↦ ab.1 < t ∧ t ≤ ab.2 with
  | some (a, b) => segmentEmpiricalMean E a b
  | none => 0
lemma piecewiseSegmentMean_def (E : ℕ → ℕ) (cuts : List ℕ) (N t : ℕ) :
    piecewiseSegmentMean E cuts N t =
      match (segmentIntervals N cuts).find? fun ab ↦ ab.1 < t ∧ t ≤ ab.2 with
      | some (a, b) => segmentEmpiricalMean E a b
      | none => 0 := rfl

/-- On any segment `(a, b) ∈ segmentIntervals N cuts` containing `t`, `piecewiseSegmentMean`
equals `segmentEmpiricalMean E a b`. -/
theorem piecewiseSegmentMean_eq_of_mem {E : ℕ → ℕ} {cuts : List ℕ} {N a b t : ℕ}
    (hab : (a, b) ∈ segmentIntervals N cuts) (ht : t ∈ Finset.Ioc a b) :
    piecewiseSegmentMean E cuts N t = segmentEmpiricalMean E a b := by
  rw [piecewiseSegmentMean_def]
  obtain ⟨l₁, l₂, hl⟩ := List.mem_iff_append.mp hab
  have hdisj := segmentIntervals_pairwise_disjoint N cuts
  rw [hl, List.pairwise_append] at hdisj
  have hfind : ((segmentIntervals N cuts).find? fun x ↦ x.1 < t ∧ t ≤ x.2) = some (a, b) := by
    rw [List.find?_eq_some_iff_append]
    refine ⟨by simpa [Finset.mem_Ioc] using ht, l₁, l₂, hl, fun y hy ↦ ?_⟩
    have hd := hdisj.2.2 y hy (a, b) List.mem_cons_self
    by_cases hyt : y.1 < t ∧ t ≤ y.2
    · exact absurd (Finset.mem_Ioc.mpr hyt) (Finset.disjoint_right.mp hd ht)
    · simp [hyt]
  rw [hfind]

/-- For a single interior cut `0 < τ < N` and `t ∈ (0, τ]`, `piecewiseSegmentMean E [τ] N t`
equals `singleCutLeftEst E τ`. -/
theorem piecewiseSegmentMean_single_cut_left (E : ℕ → ℕ) {τ N t : ℕ}
    (hτ₀ : 0 < τ) (hτN : τ < N) (ht₀ : 0 < t) (htτ : t ≤ τ) :
    piecewiseSegmentMean E [τ] N t = singleCutLeftEst E τ := by
  rw [piecewiseSegmentMean_eq_of_mem (by rw [segmentIntervals_singleton hτ₀ hτN]; simp)
    (Finset.mem_Ioc.mpr ⟨ht₀, htτ⟩)]; rfl

/-- For a single interior cut `0 < τ < N` and `t ∈ (τ, N]`, `piecewiseSegmentMean E [τ] N t`
equals `singleCutRightEst E τ N`. -/
theorem piecewiseSegmentMean_single_cut_right (E : ℕ → ℕ) {τ N t : ℕ}
    (hτ₀ : 0 < τ) (hτN : τ < N) (htτ : τ < t) (htN : t ≤ N) :
    piecewiseSegmentMean E [τ] N t = singleCutRightEst E τ N := by
  rw [piecewiseSegmentMean_eq_of_mem (by rw [segmentIntervals_singleton hτ₀ hτN]; simp)
    (Finset.mem_Ioc.mpr ⟨htτ, htN⟩)]; rfl

/-- Reconstructed `V`-dimensional parameter vector `\hat{r}_t` at time `t` from encoded Bernoulli
processes `E : Fin V → ℕ → ℕ` and per-sequence change-point cuts `cuts : Fin V → List ℕ`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def reconstructedParamVec {V : ℕ} (E : Fin V → ℕ → ℕ)
    (cuts : Fin V → List ℕ) (N t : ℕ) : EuclideanSpace ℝ (Fin V) :=
  WithLp.toLp 2 fun j : Fin V ↦ piecewiseSegmentMean (E j) (cuts j) N t
lemma reconstructedParamVec_def {V : ℕ} (E : Fin V → ℕ → ℕ) (cuts : Fin V → List ℕ) (N t : ℕ) :
    reconstructedParamVec E cuts N t =
      WithLp.toLp 2 fun j : Fin V ↦ piecewiseSegmentMean (E j) (cuts j) N t := rfl
@[simp, grind =] lemma reconstructedParamVec_apply {V : ℕ} (E : Fin V → ℕ → ℕ)
    (cuts : Fin V → List ℕ) (N t : ℕ) (j : Fin V) :
    reconstructedParamVec E cuts N t j = piecewiseSegmentMean (E j) (cuts j) N t := rfl

/-- Sample mean vector `\bar{r}_i = ((b - a) : ℝ)⁻¹ • ∑ t ∈ Finset.Ioc a b, r t` over `(a, b]`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def segmentMeanVec {V : ℕ} (r : ℕ → EuclideanSpace ℝ (Fin V)) (a b : ℕ) :
    EuclideanSpace ℝ (Fin V) := ((b - a : ℕ) : ℝ)⁻¹ • ∑ t ∈ Finset.Ioc a b, r t
lemma segmentMeanVec_def {V : ℕ} (r : ℕ → EuclideanSpace ℝ (Fin V)) (a b : ℕ) :
    segmentMeanVec r a b = ((b - a : ℕ) : ℝ)⁻¹ • ∑ t ∈ Finset.Ioc a b, r t := rfl
@[simp, grind =] lemma segmentMeanVec_apply {V : ℕ} (r : ℕ → EuclideanSpace ℝ (Fin V))
    (a b : ℕ) (j : Fin V) :
    segmentMeanVec r a b j = ((b - a : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Ioc a b, r t j := by
  rw [segmentMeanVec_def, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]

/-- Within-group variance aggregation statistic `\hat{G}(τ)` summing normalized within-segment
squared Euclidean deviations over consecutive segments `(a, b]` of `(0, N]` cut by `τ`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def withinGroupVariance {V : ℕ} (r : ℕ → EuclideanSpace ℝ (Fin V))
    (N : ℕ) (τ : List ℕ) : ℝ :=
  ((segmentIntervals N τ).map fun ab ↦
    (∑ t ∈ Finset.Ioc ab.1 ab.2, ‖r t - segmentMeanVec r ab.1 ab.2‖ ^ 2) /
      ((ab.2 - ab.1 : ℕ) : ℝ)).sum
lemma withinGroupVariance_def {V : ℕ} (r : ℕ → EuclideanSpace ℝ (Fin V)) (N : ℕ) (τ : List ℕ) :
    withinGroupVariance r N τ =
      ((segmentIntervals N τ).map fun ab ↦
        (∑ t ∈ Finset.Ioc ab.1 ab.2, ‖r t - segmentMeanVec r ab.1 ab.2‖ ^ 2) /
          ((ab.2 - ab.1 : ℕ) : ℝ)).sum := rfl

/-- `withinGroupVariance` is everywhere nonnegative. -/
theorem withinGroupVariance_nonneg {V : ℕ} (r : ℕ → EuclideanSpace ℝ (Fin V)) (N : ℕ)
    (τ : List ℕ) : 0 ≤ withinGroupVariance r N τ := by
  rw [withinGroupVariance_def]
  refine List.sum_nonneg fun x hx ↦ ?_; obtain ⟨ab, _, rfl⟩ := List.mem_map.mp hx
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- For a single interior cut `0 < τ < N`, `withinGroupVariance r N [τ]` splits into the sum of
the normalized pre-cut and post-cut within-segment squared deviations. -/
theorem withinGroupVariance_singleton {V : ℕ} (r : ℕ → EuclideanSpace ℝ (Fin V))
    {τ N : ℕ} (hτ₀ : 0 < τ) (hτN : τ < N) :
    withinGroupVariance r N [τ] =
      (∑ t ∈ Finset.Ioc 0 τ, ‖r t - segmentMeanVec r 0 τ‖ ^ 2) / (τ : ℝ) +
        (∑ t ∈ Finset.Ioc τ N, ‖r t - segmentMeanVec r τ N‖ ^ 2) / ((N - τ : ℕ) : ℝ) := by
  simp [withinGroupVariance_def, segmentIntervals_singleton hτ₀ hτN]

private lemma sum_list_map_comm {α β : Type*} (l : List α) (s : Finset β) (f : α → β → ℝ) :
    (l.map fun x ↦ ∑ j ∈ s, f x j).sum = ∑ j ∈ s, (l.map fun x ↦ f x j).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

private lemma single_sq_dev_eq {V : ℕ} (r : ℕ → EuclideanSpace ℝ (Fin V)) (a b t : ℕ) (j : Fin V) :
    ‖EuclideanSpace.single j (r t j) -
        segmentMeanVec (fun s ↦ EuclideanSpace.single j (r s j)) a b‖ ^ 2 =
      (r t j - segmentMeanVec r a b j) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single j]
  · simp [PiLp.sub_apply, EuclideanSpace.single]
  · intro k _ hkj; simp [PiLp.sub_apply, EuclideanSpace.single, hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Orthogonal coordinatewise decomposition of `withinGroupVariance`: the `V`-dimensional
within-group variance equals the sum of the 1-dimensional coordinate within-group variances. -/
theorem withinGroupVariance_eq_sum_coord {V : ℕ} (r : ℕ → EuclideanSpace ℝ (Fin V)) (N : ℕ)
    (τ : List ℕ) :
    withinGroupVariance r N τ =
      ∑ j : Fin V, withinGroupVariance (fun t ↦ EuclideanSpace.single j (r t j)) N τ := by
  simp only [withinGroupVariance_def]; rw [← sum_list_map_comm]; congr 1
  refine List.map_congr_left fun ab _ ↦ ?_; simp_rw [← Finset.sum_div]; rw [← Finset.sum_comm]
  congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ (single_sq_dev_eq r ab.1 ab.2 t j).symm

/-- When `r` is piecewise constant on every segment of `segmentIntervals N τ`, its within-group
variance vanishes identically. -/
theorem withinGroupVariance_eq_zero_of_piecewise_const {V : ℕ}
    (r : ℕ → EuclideanSpace ℝ (Fin V)) (N : ℕ) (τ : List ℕ)
    (hconst : ∀ ab ∈ segmentIntervals N τ, ∃ c, ∀ t ∈ Finset.Ioc ab.1 ab.2, r t = c) :
    withinGroupVariance r N τ = 0 := by
  rw [withinGroupVariance_def]; refine List.sum_eq_zero fun x hx ↦ ?_
  obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hx; obtain ⟨c, hc⟩ := hconst ab hab
  have hlt : ab.1 < ab.2 := segmentIntervals_lt hab
  have hcard : ((ab.2 - ab.1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmean : segmentMeanVec r ab.1 ab.2 = c := by
    rw [segmentMeanVec_def, Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Ioc,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  rw [Finset.sum_eq_zero fun t ht ↦ by rw [hc t ht, hmean, sub_self, norm_zero, sq, mul_zero],
    zero_div]

private lemma not_straddle_zip_tail :
    ∀ (l : List ℕ), l.Pairwise (· < ·) →
      ∀ ab ∈ l.zip l.tail, ∀ x ∈ l, ¬ (ab.1 < x ∧ x < ab.2)
  | [], _, _, hab, _, _ => by simp at hab
  | [_], _, _, hab, _, _ => by simp at hab
  | p :: q :: rest, hp, ab, hab, x, hx => by
      have htail : (q :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hp).2
      rw [show (p :: q :: rest).zip (p :: q :: rest).tail =
        (p, q) :: (q :: rest).zip (q :: rest).tail from rfl] at hab
      rcases List.mem_cons.mp hab with rfl | hab_tail
      · rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · omega
          · have hqx : q < x := (List.pairwise_cons.mp htail).1 x hx''; omega
      · rcases List.mem_cons.mp hx with rfl | hx'
        · have hxa : x < ab.1 := (List.pairwise_cons.mp hp).1 ab.1 (List.of_mem_zip hab_tail).1
          omega
        · exact not_straddle_zip_tail (q :: rest) htail ab hab_tail x hx'

/-- No interior cut point `x ∈ canonicalCuts N τ` strictly straddles any segment `(a, b)` of
`segmentIntervals N τ`. -/
theorem segmentIntervals_not_straddle {N a b x : ℕ} {τ : List ℕ}
    (hab : (a, b) ∈ segmentIntervals N τ) (hx : x ∈ canonicalCuts N τ) :
    ¬ (a < x ∧ x < b) := by
  rw [segmentIntervals_def] at hab; split_ifs at hab with hN
  · simp at hab
  · exact not_straddle_zip_tail _ (pts_pairwise_lt (Nat.pos_of_ne_zero hN) τ)
      (a, b) hab x (List.mem_cons_of_mem 0 (List.mem_append_left [N] hx))

private lemma segmentIntervals_bounds {N a b : ℕ} {cuts : List ℕ}
    (hab : (a, b) ∈ segmentIntervals N cuts) : (a = 0 ∨ a ∈ canonicalCuts N cuts) ∧ b ≤ N := by
  have hlt := segmentIntervals_lt hab
  rw [segmentIntervals_def] at hab; split_ifs at hab with hN
  · simp at hab
  · dsimp only at hab
    have hb : b ≤ N := by
      rcases List.mem_cons.mp (List.mem_of_mem_tail (List.of_mem_zip hab).2) with h0 | hmem'
      · exact h0 ▸ Nat.zero_le N
      · rcases List.mem_append.mp hmem' with hcs | hN'
        · exact le_of_lt (mem_canonicalCuts.mp hcs).2.2
        · rw [List.mem_singleton] at hN'; exact hN' ▸ le_rfl
    refine ⟨?_, hb⟩
    rcases List.mem_cons.mp (List.of_mem_zip hab).1 with h0 | hmem'
    · exact Or.inl h0
    · rcases List.mem_append.mp hmem' with hcs | hN'
      · exact Or.inr hcs
      · rw [List.mem_singleton] at hN'; omega

/-- If every sequence's interior cut points in `(0, N)` are included in `τ`, then `τ` achieves
zero within-group variance on `reconstructedParamVec E cuts N`. -/
theorem withinGroupVariance_reconstructedParamVec_eq_zero {V : ℕ} (E : Fin V → ℕ → ℕ)
    (cuts : Fin V → List ℕ) (N : ℕ) (τ : List ℕ)
    (hsub : ∀ j x, x ∈ canonicalCuts N (cuts j) → x ∈ τ) :
    withinGroupVariance (reconstructedParamVec E cuts N) N τ = 0 := by
  refine withinGroupVariance_eq_zero_of_piecewise_const _ N τ fun ab hab ↦ ?_
  have hlt : ab.1 < ab.2 := segmentIntervals_lt hab
  refine ⟨reconstructedParamVec E cuts N ab.2, fun t ht ↦ ?_⟩
  rw [Finset.mem_Ioc] at ht; ext j; simp only [reconstructedParamVec_apply]
  obtain ⟨cd, hcd_mem, hcd_b⟩ := exists_mem_segmentIntervals_of_mem_Ioc (cuts j)
    (Finset.mem_Ioc.mpr ⟨by omega, (segmentIntervals_bounds hab).2⟩)
  rw [Finset.mem_Ioc] at hcd_b
  have hc_le_a : cd.1 ≤ ab.1 := by
    by_contra hlt_ac; push Not at hlt_ac
    rcases (segmentIntervals_bounds hcd_mem).1 with hzero | hcs
    · omega
    · exact segmentIntervals_not_straddle hab (mem_canonicalCuts.mpr ⟨hsub j cd.1 hcs,
        (mem_canonicalCuts.mp hcs).2.1, (mem_canonicalCuts.mp hcs).2.2⟩) ⟨hlt_ac, by omega⟩
  rw [piecewiseSegmentMean_eq_of_mem hcd_mem (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩),
    piecewiseSegmentMean_eq_of_mem hcd_mem (Finset.mem_Ioc.mpr hcd_b)]

/-- `N × V` reconstructed parameter design matrix `ℳ` with `(t, j)` entry `r (t + 1) j`. -/
@[nolint defsWithUnderscore, expose]
def designMatrix {V : ℕ} (r : ℕ → EuclideanSpace ℝ (Fin V)) (N : ℕ) :
    Matrix (Fin N) (Fin V) ℝ := Matrix.of fun t j ↦ r (t.1 + 1) j
lemma designMatrix_def {V : ℕ} (r : ℕ → EuclideanSpace ℝ (Fin V)) (N : ℕ) :
    designMatrix r N = Matrix.of fun t j ↦ r (t.1 + 1) j := rfl
@[simp, grind =] lemma designMatrix_apply {V : ℕ} (r : ℕ → EuclideanSpace ℝ (Fin V)) (N : ℕ)
    (t : Fin N) (j : Fin V) : designMatrix r N t j = r (t.1 + 1) j := rfl

end Papers.arxiv_2105_05341

end
