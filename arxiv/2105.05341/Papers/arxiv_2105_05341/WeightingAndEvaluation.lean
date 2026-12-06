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

public import Papers.arxiv_2105_05341.MultivariateEncoding
public import PaperLib.InformationTheory.Coding.DNACode.Basic
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

import Mathlib.Data.Matrix.Mul

/-!
# Subsampling Weighting Strategy, Adjusted Rand Index, and Genomic Encoding

Formalization of the subsampling weighting schemes (Section 5), Adjusted Rand Index evaluation
criterion (Section 6), and CpG dinucleotide encoding (Section 7.1) from Wang and Hsieh (2021),
*An Encoding Approach for Stable Change Point Detection* (`arXiv:2105.05341v1`), in Lean with
standard Lean axioms.

## Main declarations

- **Section 5**: `minMaxScale`, `minMaxScale_mem_Icc`, `one_le_sum_minMaxScale`,
  `simpleLossWeights`, `sum_simpleLossWeights_eq_one`, `weightedDesignMatrix`,
  `weightedDesignMatrix_eq_mul_diagonal`, `segmentPartitionEntropy`,
  `segmentPartitionEntropy_nonneg`, `segmentPartitionPMF`,
  `segmentPartitionEntropy_eq_pmfShannonEntropyReal`, `segmentPartitionEntropy_le_log`,
  `iterativeEntropyWeightStep`, `iterativeEntropyWeightStep_nonneg`,
  `iterativeEntropyWeightStep_sum_eq_one`, `iterativeEntropyWeights`,
  `iterativeEntropyWeights_nonneg`, `sum_iterativeEntropyWeights_eq_one`.
- **Sections 6 & 7.1**: `adjustedRandIndex`, `adjustedRandIndex_symm`, `adjustedRandIndex_le_one`,
  `adjustedRandIndex_self_eq_one`, `example_adjustedRandIndex_self`, `segmentLabel`,
  `segmentLabel_eq_of_mem_segmentIntervals`, `cpgDinucleotideEncode`,
  `cpgDinucleotideEncode_eq_subareaEncode`, `sum_cpgDinucleotideEncode_le`,
  `example_cpg_withinGroupVariance`.

## Source correspondence

From `main.tex` (`arXiv:2105.05341v1`):
- Section 5 (Eq. (16), Eq. (17), Eq. (18)): `minMaxScale`,
  `simpleLossWeights`, `weightedDesignMatrix`, `segmentPartitionEntropy`,
  `iterativeEntropyWeightStep`, `iterativeEntropyWeights`.
- Section 6 (line 497) & Section 7.1 (line 741): `adjustedRandIndex`, `segmentLabel`,
  `cpgDinucleotideEncode` (over `InformationTheory.Coding.Nucleotide`).

## Formalization Notes

None.
-/

public section

open Finset Function Set
open scoped BigOperators

namespace Papers.arxiv_2105_05341

open InformationTheory.Coding (Nucleotide)

/-! ### Section 5: Min-Max Scaling and Subsampling Weighting Strategy -/

/-- Min-max scaling transformation `ℱ(x_j) = 1 - (x_j - min x) / (max x - min x)` over a
nonempty finite vector `vals : Fin V → ℝ`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def minMaxScale {V : ℕ} (vals : Fin V → ℝ) (j : Fin V) : ℝ :=
  let S := Finset.univ.image vals
  let hS : S.Nonempty := ⟨vals j, Finset.mem_image_of_mem vals (Finset.mem_univ j)⟩
  1 - (vals j - S.min' hS) / (S.max' hS - S.min' hS)
lemma minMaxScale_def {V : ℕ} (vals : Fin V → ℝ) (j : Fin V) :
    minMaxScale vals j =
      let S := Finset.univ.image vals
      let hS : S.Nonempty := ⟨vals j, Finset.mem_image_of_mem vals (Finset.mem_univ j)⟩
      1 - (vals j - S.min' hS) / (S.max' hS - S.min' hS) := rfl

/-- `minMaxScale vals j` always lies in `[0, 1]`. -/
theorem minMaxScale_mem_Icc {V : ℕ} (vals : Fin V → ℝ) (j : Fin V) :
    minMaxScale vals j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [minMaxScale_def]; dsimp only; set S := Finset.univ.image vals
  have hjS : vals j ∈ S := Finset.mem_image_of_mem vals (Finset.mem_univ j)
  have hS : S.Nonempty := ⟨vals j, hjS⟩
  have hmin : S.min' hS ≤ vals j := Finset.min'_le S (vals j) hjS
  have hmax : vals j ≤ S.max' hS := Finset.le_max' S (vals j) hjS
  have h0_den : 0 ≤ S.max' hS - S.min' hS := sub_nonneg.mpr (le_trans hmin hmax)
  exact ⟨by linarith [div_le_one_of_le₀ (sub_le_sub_right hmax (S.min' hS)) h0_den],
    by linarith [div_nonneg (sub_nonneg.mpr hmin) h0_den]⟩

lemma minMaxScale_nonneg {V : ℕ} (vals : Fin V → ℝ) (j : Fin V) :
    0 ≤ minMaxScale vals j := (minMaxScale_mem_Icc vals j).1

/-- When `0 < V`, at least one index achieves the minimum of `vals` and receives scaled value
`1`, so `∑ j, minMaxScale vals j ≥ 1`. -/
theorem one_le_sum_minMaxScale {V : ℕ} (vals : Fin V → ℝ) (hV : 0 < V) :
    1 ≤ ∑ j : Fin V, minMaxScale vals j := by
  set S := Finset.univ.image vals
  have hS : S.Nonempty := ⟨vals ⟨0, hV⟩, Finset.mem_image_of_mem vals (Finset.mem_univ _)⟩
  obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
  have hj₀_eq : minMaxScale vals j₀ = 1 := by
    rw [minMaxScale_def]; dsimp only; set S' := Finset.univ.image vals
    have hS' : S'.Nonempty := ⟨vals j₀, Finset.mem_image_of_mem vals (Finset.mem_univ j₀)⟩
    have hmin : S'.min' hS' = vals j₀ := by
      refine le_antisymm (Finset.min'_le S' (vals j₀)
        (Finset.mem_image_of_mem vals (Finset.mem_univ j₀))) (Finset.le_min' S' hS' _ fun y hy ↦ ?_)
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
      exact hj₀.symm ▸ Finset.min'_le S (vals k) (Finset.mem_image_of_mem vals (Finset.mem_univ k))
    rw [hmin, sub_self, zero_div, sub_zero]
  exact hj₀_eq ▸ Finset.single_le_sum (fun j _ ↦ minMaxScale_nonneg vals j) (Finset.mem_univ j₀)

/-- Simple loss-based relevance weights `w^{(j)} = ℱ(L^{(j)}) / ∑ k, ℱ(L^{(k)})`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def simpleLossWeights {V : ℕ} (L : Fin V → ℝ) : Fin V → ℝ :=
  fun j ↦ minMaxScale L j / ∑ k : Fin V, minMaxScale L k
lemma simpleLossWeights_def {V : ℕ} (L : Fin V → ℝ) (j : Fin V) :
    simpleLossWeights L j = minMaxScale L j / ∑ k : Fin V, minMaxScale L k := rfl
lemma simpleLossWeights_nonneg {V : ℕ} (L : Fin V → ℝ) (j : Fin V) : 0 ≤ simpleLossWeights L j :=
  div_nonneg (minMaxScale_nonneg L j) (Finset.sum_nonneg fun k _ ↦ minMaxScale_nonneg L k)

/-- For `0 < V`, the simple loss weights `simpleLossWeights L` sum to `1`. -/
theorem sum_simpleLossWeights_eq_one {V : ℕ} (L : Fin V → ℝ) (hV : 0 < V) :
    ∑ j : Fin V, simpleLossWeights L j = 1 := by
  simp only [simpleLossWeights_def, ← Finset.sum_div]
  exact div_self (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_sum_minMaxScale L hV)))

/-- Column-weighted design matrix `ℳ^{weighted}` scaling each column `j` of `M` by `w j`. -/
@[nolint defsWithUnderscore, expose]
def weightedDesignMatrix {N V : ℕ} (M : Matrix (Fin N) (Fin V) ℝ) (w : Fin V → ℝ) :
    Matrix (Fin N) (Fin V) ℝ := Matrix.of fun t j ↦ M t j * w j
lemma weightedDesignMatrix_def {N V : ℕ} (M : Matrix (Fin N) (Fin V) ℝ) (w : Fin V → ℝ) :
    weightedDesignMatrix M w = Matrix.of fun t j ↦ M t j * w j := rfl
@[simp, grind =] lemma weightedDesignMatrix_apply {N V : ℕ} (M : Matrix (Fin N) (Fin V) ℝ)
    (w : Fin V → ℝ) (t : Fin N) (j : Fin V) : weightedDesignMatrix M w t j = M t j * w j := rfl

/-- `weightedDesignMatrix M w` equals the right matrix product `M * Matrix.diagonal w`. -/
theorem weightedDesignMatrix_eq_mul_diagonal {N V : ℕ} (M : Matrix (Fin N) (Fin V) ℝ)
    (w : Fin V → ℝ) : weightedDesignMatrix M w = M * Matrix.diagonal w := by
  ext t j; simp [Matrix.mul_diagonal]

/-- Shannon entropy `H(B) = -∑ i, (|B ∩ S_i| / |B|) log (|B ∩ S_i| / |B|)` of a sample subset
`B : Finset ℕ` across the segments `S_i` of `segmentIntervals N τ`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def segmentPartitionEntropy (B : Finset ℕ) (N : ℕ) (τ : List ℕ) : ℝ :=
  ((segmentIntervals N τ).map fun ab ↦
    Real.negMulLog (((B ∩ Finset.Ioc ab.1 ab.2).card : ℝ) / (B.card : ℝ))).sum
lemma segmentPartitionEntropy_def (B : Finset ℕ) (N : ℕ) (τ : List ℕ) :
    segmentPartitionEntropy B N τ =
      ((segmentIntervals N τ).map fun ab ↦
        Real.negMulLog (((B ∩ Finset.Ioc ab.1 ab.2).card : ℝ) / (B.card : ℝ))).sum := rfl

/-- `segmentPartitionEntropy` is everywhere nonnegative. -/
theorem segmentPartitionEntropy_nonneg (B : Finset ℕ) (N : ℕ) (τ : List ℕ) :
    0 ≤ segmentPartitionEntropy B N τ := by
  rw [segmentPartitionEntropy_def]
  refine List.sum_nonneg fun x hx ↦ ?_; obtain ⟨ab, _, rfl⟩ := List.mem_map.mp hx
  exact Real.negMulLog_nonneg (by positivity)
    (div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left))
      (Nat.cast_nonneg _))

private lemma sum_segmentPartitionProb_eq_one (B : Finset ℕ) (N : ℕ) (τ : List ℕ)
    (hB : B.Nonempty) (hBN : B ⊆ Finset.Icc 1 N) :
    ∑ i : Fin (segmentIntervals N τ).length,
      (((B ∩ Finset.Ioc (segmentIntervals N τ)[i].1 (segmentIntervals N τ)[i].2).card : ℝ) /
        (B.card : ℝ)) = 1 := by
  have hB_pos : (0 : ℝ) < B.card := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hB)
  rw [← Finset.sum_div, ← Nat.cast_sum, div_eq_one_iff_eq (ne_of_gt hB_pos)]
  norm_cast
  have hdisj : ((Finset.univ : Finset (Fin (segmentIntervals N τ).length)) :
      Set (Fin (segmentIntervals N τ).length)).PairwiseDisjoint
      (fun i ↦ B ∩ Finset.Ioc (segmentIntervals N τ)[i].1 (segmentIntervals N τ)[i].2) := by
    intro i _ j _ hij
    have hp := List.pairwise_iff_getElem.mp (segmentIntervals_pairwise_disjoint N τ)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact (hp i.1 j.1 i.2 j.2 hlt).mono inter_subset_right inter_subset_right
    · exact (hp j.1 i.1 j.2 i.2 hgt).symm.mono inter_subset_right inter_subset_right
  have huniv : Finset.univ.biUnion
      (fun i : Fin (segmentIntervals N τ).length ↦
        B ∩ Finset.Ioc (segmentIntervals N τ)[i].1 (segmentIntervals N τ)[i].2) = B := by
    ext t; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    refine ⟨fun ⟨_, htB, _⟩ ↦ htB, fun htB ↦ ?_⟩
    have htIcc := Finset.mem_Icc.mp (hBN htB)
    obtain ⟨ab, hab, htab⟩ :=
      exists_mem_segmentIntervals_of_mem_Ioc τ (Finset.mem_Ioc.mpr ⟨by omega, htIcc.2⟩)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hab
    exact ⟨⟨i, hi⟩, htB, htab⟩
  rw [← Finset.card_biUnion hdisj, huniv]

/-- Empirical probability mass function induced by intersecting a nonempty subset
`B ⊆ {1, ..., N}` with the segments of `segmentIntervals N τ`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def segmentPartitionPMF (B : Finset ℕ) (N : ℕ) (τ : List ℕ)
    (hB : B.Nonempty) (hBN : B ⊆ Finset.Icc 1 N) :
    PMF (Fin (segmentIntervals N τ).length) :=
  PMF.ofFintype
    (fun i ↦ ENNReal.ofReal
      (((B ∩ Finset.Ioc (segmentIntervals N τ)[i].1 (segmentIntervals N τ)[i].2).card : ℝ) /
        (B.card : ℝ)))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by positivity),
        sum_segmentPartitionProb_eq_one B N τ hB hBN, ENNReal.ofReal_one])

@[simp] lemma segmentPartitionPMF_apply (B : Finset ℕ) (N : ℕ) (τ : List ℕ)
    (hB : B.Nonempty) (hBN : B ⊆ Finset.Icc 1 N) (i : Fin (segmentIntervals N τ).length) :
    segmentPartitionPMF B N τ hB hBN i =
      ENNReal.ofReal
        (((B ∩ Finset.Ioc (segmentIntervals N τ)[i].1 (segmentIntervals N τ)[i].2).card : ℝ) /
          (B.card : ℝ)) := by
  simp [segmentPartitionPMF]

private lemma list_map_sum_eq_fin_sum {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i] := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ, ih]; rfl

/-- For a nonempty subset `B ⊆ {1, ..., N}`, `segmentPartitionEntropy B N τ` coincides with the
Shannon entropy `InformationTheory.pmfShannonEntropyReal` of `segmentPartitionPMF B N τ hB hBN`. -/
theorem segmentPartitionEntropy_eq_pmfShannonEntropyReal (B : Finset ℕ) (N : ℕ) (τ : List ℕ)
    (hB : B.Nonempty) (hBN : B ⊆ Finset.Icc 1 N) :
    segmentPartitionEntropy B N τ =
      InformationTheory.pmfShannonEntropyReal (segmentPartitionPMF B N τ hB hBN) := by
  rw [segmentPartitionEntropy_def, InformationTheory.pmfShannonEntropyReal_def]
  simp only [segmentPartitionPMF_apply,
    ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  exact list_map_sum_eq_fin_sum (segmentIntervals N τ) _

/-- For a nonempty subset `B ⊆ {1, ..., N}`, `segmentPartitionEntropy B N τ` is bounded above by
`Real.log (segmentIntervals N τ).length`. -/
theorem segmentPartitionEntropy_le_log (B : Finset ℕ) (N : ℕ) (τ : List ℕ)
    (hB : B.Nonempty) (hBN : B ⊆ Finset.Icc 1 N) :
    segmentPartitionEntropy B N τ ≤ Real.log (segmentIntervals N τ).length := by
  rw [segmentPartitionEntropy_eq_pmfShannonEntropyReal B N τ hB hBN]
  simpa using InformationTheory.pmfShannonEntropyReal_le_log_card
    (segmentPartitionPMF B N τ hB hBN)

/-- One iterative entropy weight update step
`w_{c+1}^{(j)} = 0.5 * w_c^{(j)} + 0.5 * ℱ(H_c^{(j)}) / ∑ k, ℱ(H_c^{(k)})`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def iterativeEntropyWeightStep {V : ℕ} (w H : Fin V → ℝ) : Fin V → ℝ :=
  fun j ↦ (1 / 2 : ℝ) * w j + (1 / 2 : ℝ) * (minMaxScale H j / ∑ k : Fin V, minMaxScale H k)
lemma iterativeEntropyWeightStep_def {V : ℕ} (w H : Fin V → ℝ) (j : Fin V) :
    iterativeEntropyWeightStep w H j =
      (1 / 2 : ℝ) * w j + (1 / 2 : ℝ) * (minMaxScale H j / ∑ k : Fin V, minMaxScale H k) := rfl

/-- If `w` has nonnegative entries, then `iterativeEntropyWeightStep w H` has nonnegative
entries. -/
theorem iterativeEntropyWeightStep_nonneg {V : ℕ} (w H : Fin V → ℝ)
    (hw : ∀ j, 0 ≤ w j) (j : Fin V) : 0 ≤ iterativeEntropyWeightStep w H j := by
  rw [iterativeEntropyWeightStep_def]
  exact add_nonneg (mul_nonneg (by norm_num) (hw j)) (mul_nonneg (by norm_num)
    (div_nonneg (minMaxScale_nonneg H j) (Finset.sum_nonneg fun k _ ↦ minMaxScale_nonneg H k)))

/-- If `w` sums to `1` and `∑ j, minMaxScale H j > 0`, then `iterativeEntropyWeightStep w H`
sums to `1`. -/
theorem iterativeEntropyWeightStep_sum_eq_one {V : ℕ} (w H : Fin V → ℝ)
    (hw_sum : ∑ j : Fin V, w j = 1) (hH_pos : 0 < ∑ j : Fin V, minMaxScale H j) :
    ∑ j : Fin V, iterativeEntropyWeightStep w H j = 1 := by
  simp only [iterativeEntropyWeightStep_def, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_div]
  rw [hw_sum, div_self (ne_of_gt hH_pos)]; norm_num

/-- Full iterative entropy weight sequence `{w_c}_{c ≥ 0}` starting from initial weights `w₀`
and updated at each step `c` using entropies `H c` via `iterativeEntropyWeightStep` (Eq. 18):
`w_{c+1}^{(j)} = 0.5 * w_c^{(j)} + 0.5 * ℱ(H_c^{(j)}) / ∑ k, ℱ(H_c^{(k)})`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def iterativeEntropyWeights {V : ℕ} (w₀ : Fin V → ℝ)
    (H : ℕ → Fin V → ℝ) : ℕ → Fin V → ℝ
  | 0 => w₀
  | c + 1 => iterativeEntropyWeightStep (iterativeEntropyWeights w₀ H c) (H c)

@[simp] lemma iterativeEntropyWeights_zero {V : ℕ} (w₀ : Fin V → ℝ) (H : ℕ → Fin V → ℝ) :
    iterativeEntropyWeights w₀ H 0 = w₀ := rfl
@[simp] lemma iterativeEntropyWeights_succ {V : ℕ} (w₀ : Fin V → ℝ) (H : ℕ → Fin V → ℝ)
    (c : ℕ) :
    iterativeEntropyWeights w₀ H (c + 1) =
      iterativeEntropyWeightStep (iterativeEntropyWeights w₀ H c) (H c) := rfl

/-- If `w₀` is componentwise nonnegative, then `iterativeEntropyWeights w₀ H c j` is nonnegative
for every iteration `c` and coordinate `j`. -/
theorem iterativeEntropyWeights_nonneg {V : ℕ} (w₀ : Fin V → ℝ) (H : ℕ → Fin V → ℝ)
    (hw₀ : ∀ j, 0 ≤ w₀ j) (c : ℕ) (j : Fin V) :
    0 ≤ iterativeEntropyWeights w₀ H c j := by
  induction c generalizing j with
  | zero => exact hw₀ j
  | succ c ih => exact iterativeEntropyWeightStep_nonneg _ (H c) ih j

/-- For `0 < V`, if `w₀` sums to `1`, then `iterativeEntropyWeights w₀ H c` sums to `1` at every
iteration `c`. -/
theorem sum_iterativeEntropyWeights_eq_one {V : ℕ} (w₀ : Fin V → ℝ) (H : ℕ → Fin V → ℝ)
    (hw₀_sum : ∑ j : Fin V, w₀ j = 1) (hV : 0 < V) (c : ℕ) :
    ∑ j : Fin V, iterativeEntropyWeights w₀ H c j = 1 := by
  induction c with
  | zero => exact hw₀_sum
  | succ c ih =>
      exact iterativeEntropyWeightStep_sum_eq_one _ (H c) ih
        (lt_of_lt_of_le zero_lt_one (one_le_sum_minMaxScale (H c) hV))

/-! ### Section 6 & Section 7.1: Adjusted Rand Index and CpG Dinucleotide Encoding -/

/-- Hubert–Arabie Adjusted Rand Index (ARI) comparing two clusterings `u : α → β` and `v : α → γ`
on a finite set `S : Finset α`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def adjustedRandIndex {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (u : α → β) (v : α → γ) : ℝ :=
  let U := S.image u; let V := S.image v
  let idx : ℝ :=
    ∑ b ∈ U, ∑ c ∈ V, ((Nat.choose (S.filter fun x ↦ u x = b ∧ v x = c).card 2 : ℕ) : ℝ)
  let sumA : ℝ := ∑ b ∈ U, ((Nat.choose (S.filter fun x ↦ u x = b).card 2 : ℕ) : ℝ)
  let sumB : ℝ := ∑ c ∈ V, ((Nat.choose (S.filter fun x ↦ v x = c).card 2 : ℕ) : ℝ)
  let tot : ℝ := ((Nat.choose S.card 2 : ℕ) : ℝ)
  (idx - (sumA * sumB) / tot) / ((sumA + sumB) / 2 - (sumA * sumB) / tot)
lemma adjustedRandIndex_def {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (u : α → β) (v : α → γ) :
    adjustedRandIndex S u v =
      let U := S.image u; let V := S.image v
      let idx : ℝ :=
        ∑ b ∈ U, ∑ c ∈ V,
          ((Nat.choose (S.filter fun x ↦ u x = b ∧ v x = c).card 2 : ℕ) : ℝ)
      let sumA : ℝ := ∑ b ∈ U, ((Nat.choose (S.filter fun x ↦ u x = b).card 2 : ℕ) : ℝ)
      let sumB : ℝ := ∑ c ∈ V, ((Nat.choose (S.filter fun x ↦ v x = c).card 2 : ℕ) : ℝ)
      let tot : ℝ := ((Nat.choose S.card 2 : ℕ) : ℝ)
      (idx - (sumA * sumB) / tot) / ((sumA + sumB) / 2 - (sumA * sumB) / tot) := rfl

private lemma choose_two_add (a b : ℕ) :
    Nat.choose (a + b) 2 = Nat.choose a 2 + Nat.choose b 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
      rw [← Nat.add_assoc, Nat.choose_succ_succ, Nat.choose_one_right, ih,
        Nat.choose_succ_succ b 1, Nat.choose_one_right]; ring

private lemma sum_choose_two_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ k ∈ s, Nat.choose (f k) 2 ≤ Nat.choose (∑ k ∈ s, f k) 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, choose_two_add]; omega

private lemma sum_choose_inter_le {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (u : α → β) (v : α → γ) :
    ∑ b ∈ S.image u, ∑ c ∈ S.image v, Nat.choose (S.filter fun x ↦ u x = b ∧ v x = c).card 2 ≤
      ∑ b ∈ S.image u, Nat.choose (S.filter fun x ↦ u x = b).card 2 := by
  classical
  refine Finset.sum_le_sum fun b _ ↦ ?_
  have hpart : S.filter (fun x ↦ u x = b) =
      (S.image v).biUnion fun c ↦ S.filter (fun x ↦ u x = b ∧ v x = c) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
    exact ⟨fun ⟨hx, hux⟩ ↦ ⟨v x, ⟨x, hx, rfl⟩, hx, hux, rfl⟩, fun ⟨_, _, hx, hux, _⟩ ↦ ⟨hx, hux⟩⟩
  have hdisj : ((S.image v : Finset γ) : Set γ).PairwiseDisjoint
      fun c ↦ S.filter (fun x ↦ u x = b ∧ v x = c) := by
    intro c₁ _ c₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro x hx₁ hx₂; simp only [Finset.mem_filter] at hx₁ hx₂
    exact hne (hx₁.2.2.symm.trans hx₂.2.2)
  rw [hpart, Finset.card_biUnion hdisj]; exact sum_choose_two_le (S.image v) _

private lemma sum_choose_filter_le {α β : Type*} [DecidableEq β] (S : Finset α) (u : α → β) :
    ∑ b ∈ S.image u, Nat.choose (S.filter fun x ↦ u x = b).card 2 ≤ Nat.choose S.card 2 := by
  classical
  have hpart : S = (S.image u).biUnion fun b ↦ S.filter (fun x ↦ u x = b) := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun hx ↦ ⟨u x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
  have hdisj : ((S.image u : Finset β) : Set β).PairwiseDisjoint
      fun b ↦ S.filter (fun x ↦ u x = b) := by
    intro b₁ _ b₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro x hx₁ hx₂; simp only [Finset.mem_filter] at hx₁ hx₂; exact hne (hx₁.2.symm.trans hx₂.2)
  conv_rhs => rw [hpart, Finset.card_biUnion hdisj]
  exact sum_choose_two_le (S.image u) _

/-- The Adjusted Rand Index is symmetric in the two clusterings `u` and `v`. -/
theorem adjustedRandIndex_symm {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (u : α → β) (v : α → γ) :
    adjustedRandIndex S u v = adjustedRandIndex S v u := by
  simp only [adjustedRandIndex_def]
  have hidx : (∑ b ∈ S.image u, ∑ c ∈ S.image v,
      ((Nat.choose (S.filter fun x ↦ u x = b ∧ v x = c).card 2 : ℕ) : ℝ)) =
      ∑ c ∈ S.image v, ∑ b ∈ S.image u,
        ((Nat.choose (S.filter fun x ↦ v x = c ∧ u x = b).card 2 : ℕ) : ℝ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ by simp_rw [and_comm]
  rw [hidx, mul_comm, add_comm]

/-- The Adjusted Rand Index never exceeds `1`. -/
theorem adjustedRandIndex_le_one {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (u : α → β) (v : α → γ) : adjustedRandIndex S u v ≤ 1 := by
  rw [adjustedRandIndex_def]; dsimp only; set U := S.image u; set V := S.image v
  set idx : ℝ :=
    ∑ b ∈ U, ∑ c ∈ V, ((Nat.choose (S.filter fun x ↦ u x = b ∧ v x = c).card 2 : ℕ) : ℝ)
  set sumA : ℝ := ∑ b ∈ U, ((Nat.choose (S.filter fun x ↦ u x = b).card 2 : ℕ) : ℝ)
  set sumB : ℝ := ∑ c ∈ V, ((Nat.choose (S.filter fun x ↦ v x = c).card 2 : ℕ) : ℝ)
  set tot : ℝ := ((Nat.choose S.card 2 : ℕ) : ℝ)
  have hidx_le_A : idx ≤ sumA := by
    simpa only [idx, sumA, Nat.cast_sum] using
      (Nat.cast_le (α := ℝ).mpr (sum_choose_inter_le S u v))
  have hidx_le_B : idx ≤ sumB := by
    have hswap : idx = ∑ c ∈ V, ∑ b ∈ U,
        ((Nat.choose (S.filter fun x ↦ v x = c ∧ u x = b).card 2 : ℕ) : ℝ) := by
      simp only [idx]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ by simp_rw [and_comm]
    rw [hswap]
    simpa only [sumB, Nat.cast_sum] using (Nat.cast_le (α := ℝ).mpr (sum_choose_inter_le S v u))
  have hA_le : sumA ≤ tot := by
    simpa only [sumA, tot, Nat.cast_sum] using
      (Nat.cast_le (α := ℝ).mpr (sum_choose_filter_le S u))
  have hB_le : sumB ≤ tot := by
    simpa only [sumB, tot, Nat.cast_sum] using
      (Nat.cast_le (α := ℝ).mpr (sum_choose_filter_le S v))
  have hA0 : 0 ≤ sumA := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hB0 : 0 ≤ sumB := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hden_nonneg : 0 ≤ (sumA + sumB) / 2 - sumA * sumB / tot := by
    by_cases htot : tot = 0
    · simp [htot, le_antisymm (htot ▸ hA_le) hA0, le_antisymm (htot ▸ hB_le) hB0]
    · have htot_pos : 0 < tot := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm htot)
      have hnum : 0 ≤ sumA * (tot - sumB) + sumB * (tot - sumA) :=
        add_nonneg (mul_nonneg hA0 (sub_nonneg.mpr hB_le)) (mul_nonneg hB0 (sub_nonneg.mpr hA_le))
      rw [show (sumA + sumB) / 2 - sumA * sumB / tot =
        (sumA * (tot - sumB) + sumB * (tot - sumA)) / (2 * tot) by field_simp; ring]
      exact div_nonneg hnum (by positivity)
  refine div_le_one_of_le₀ ?_ hden_nonneg; linarith

/-- When two clusterings `u` and `v` induce the exact same equivalence relation on `S` and form a
non-trivial partition (`0 < sumA < tot`), their Adjusted Rand Index equals `1`. -/
theorem adjustedRandIndex_self_eq_one {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (u : α → β) (v : α → γ)
    (hpart : ∀ x ∈ S, ∀ y ∈ S, (u x = u y ↔ v x = v y))
    (hpos : 0 < ∑ b ∈ S.image u, ((Nat.choose (S.filter fun x ↦ u x = b).card 2 : ℕ) : ℝ))
    (hlt : (∑ b ∈ S.image u, ((Nat.choose (S.filter fun x ↦ u x = b).card 2 : ℕ) : ℝ)) <
      ((Nat.choose S.card 2 : ℕ) : ℝ)) : adjustedRandIndex S u v = 1 := by
  classical
  rw [adjustedRandIndex_def]; dsimp only; set U := S.image u; set V := S.image v
  set sumA : ℝ := ∑ b ∈ U, ((Nat.choose (S.filter fun x ↦ u x = b).card 2 : ℕ) : ℝ)
  set sumB : ℝ := ∑ c ∈ V, ((Nat.choose (S.filter fun x ↦ v x = c).card 2 : ℕ) : ℝ)
  set tot : ℝ := ((Nat.choose S.card 2 : ℕ) : ℝ)
  have hAB : sumA = sumB := by
    have hnat : (∑ b ∈ U, Nat.choose (S.filter fun x ↦ u x = b).card 2) =
        ∑ c ∈ V, Nat.choose (S.filter fun x ↦ v x = c).card 2 := by
      refine Finset.sum_bij' (fun b hb ↦ v (Finset.mem_image.mp hb).choose)
        (fun c hc ↦ u (Finset.mem_image.mp hc).choose)
        (fun b hb ↦ Finset.mem_image_of_mem v (Finset.mem_image.mp hb).choose_spec.1)
        (fun c hc ↦ Finset.mem_image_of_mem u (Finset.mem_image.mp hc).choose_spec.1)
        (fun b hb ↦ ?_) (fun c hc ↦ ?_) (fun b hb ↦ ?_)
      · have hxb := (Finset.mem_image.mp hb).choose_spec
        have hy := (Finset.mem_image.mp (Finset.mem_image_of_mem v hxb.1 : v _ ∈ V)).choose_spec
        exact ((hpart _ hy.1 _ hxb.1).mpr hy.2).trans hxb.2
      · have hyc := (Finset.mem_image.mp hc).choose_spec
        have hx := (Finset.mem_image.mp (Finset.mem_image_of_mem u hyc.1 : u _ ∈ U)).choose_spec
        exact ((hpart _ hx.1 _ hyc.1).mp hx.2).trans hyc.2
      · set xb := (Finset.mem_image.mp hb).choose
        have hxb := (Finset.mem_image.mp hb).choose_spec
        have hf : S.filter (fun x ↦ u x = b) = S.filter (fun x ↦ v x = v xb) := by
          ext x; simp only [Finset.mem_filter]
          exact ⟨fun ⟨hx, hux⟩ ↦ ⟨hx, (hpart x hx xb hxb.1).mp (hux.trans hxb.2.symm)⟩,
            fun ⟨hx, hvx⟩ ↦ ⟨hx, ((hpart x hx xb hxb.1).mpr hvx).trans hxb.2⟩⟩
        rw [hf]
    simpa only [sumA, sumB, Nat.cast_sum] using congrArg (Nat.cast (R := ℝ)) hnat
  have hidx : (∑ b ∈ U, ∑ c ∈ V,
      ((Nat.choose (S.filter fun x ↦ u x = b ∧ v x = c).card 2 : ℕ) : ℝ)) = sumA := by
    have hnat : (∑ b ∈ U, ∑ c ∈ V, Nat.choose (S.filter fun x ↦ u x = b ∧ v x = c).card 2) =
        ∑ b ∈ U, Nat.choose (S.filter fun x ↦ u x = b).card 2 := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      obtain ⟨xb, hxbS, hxb⟩ := Finset.mem_image.mp hb
      rw [Finset.sum_eq_single (v xb)]
      · have hf : S.filter (fun x ↦ u x = b ∧ v x = v xb) = S.filter (fun x ↦ u x = b) := by
          ext x; simp only [Finset.mem_filter]
          exact ⟨fun ⟨hx, hux, _⟩ ↦ ⟨hx, hux⟩,
            fun ⟨hx, hux⟩ ↦ ⟨hx, hux, (hpart x hx xb hxbS).mp (hux.trans hxb.symm)⟩⟩
        rw [hf]
      · intro c _ hne
        have hempty : S.filter (fun x ↦ u x = b ∧ v x = c) = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hx hux hvx
          exact hne (hvx.symm.trans ((hpart x hx xb hxbS).mp (hux.trans hxb.symm)))
        rw [hempty, Finset.card_empty]; rfl
      · intro hmem; exact absurd (Finset.mem_image_of_mem v hxbS) hmem
    simpa only [sumA, Nat.cast_sum] using congrArg (Nat.cast (R := ℝ)) hnat
  rw [hidx, ← hAB, show (sumA + sumA) / 2 = sumA by ring]
  have hden_ne : sumA - sumA * sumA / tot ≠ 0 := by
    have htot_ne : tot ≠ 0 := ne_of_gt (lt_trans hpos hlt)
    rw [show sumA - sumA * sumA / tot = sumA * (tot - sumA) / tot by field_simp]
    exact div_ne_zero (mul_ne_zero (ne_of_gt hpos) (sub_ne_zero.mpr (ne_of_gt hlt))) htot_ne
  exact div_self hden_ne

/-- Non-vacuity check: on `{0, 1, 2}` with nontrivial partition `{{0, 1}, {2}}`, the Adjusted Rand
Index of a clustering with itself equals `1`. -/
theorem example_adjustedRandIndex_self :
    adjustedRandIndex ({0, 1, 2} : Finset ℕ) (fun x ↦ if x < 2 then 0 else 1)
      (fun x ↦ if x < 2 then (0 : ℕ) else 1) = 1 := by
  refine adjustedRandIndex_self_eq_one _ _ _ (fun _ _ _ _ ↦ Iff.rfl) ?_ ?_
  · rw [← Nat.cast_sum, Nat.cast_pos]; decide
  · rw [← Nat.cast_sum, Nat.cast_lt]; decide

/-- Segment cluster label `(cuts.filter (· < t)).length` assigning each time `t` to its segment
index in the partition induced by `cuts`. -/
@[nolint defsWithUnderscore, expose]
def segmentLabel (cuts : List ℕ) (t : ℕ) : ℕ := (cuts.filter (· < t)).length
lemma segmentLabel_def (cuts : List ℕ) (t : ℕ) :
    segmentLabel cuts t = (cuts.filter (· < t)).length := rfl

/-- When all cut points in `cuts` lie in `(0, N)`, any two time indices `t₁, t₂` in the same
segment `(a, b] ∈ segmentIntervals N cuts` receive the same `segmentLabel`. -/
theorem segmentLabel_eq_of_mem_segmentIntervals {N a b t₁ t₂ : ℕ} {cuts : List ℕ}
    (hbnd : ∀ τ ∈ cuts, 0 < τ ∧ τ < N) (hab : (a, b) ∈ segmentIntervals N cuts)
    (ht₁ : t₁ ∈ Finset.Ioc a b) (ht₂ : t₂ ∈ Finset.Ioc a b) :
    segmentLabel cuts t₁ = segmentLabel cuts t₂ := by
  rw [segmentLabel_def, segmentLabel_def]; congr 1
  refine List.filter_congr fun τ hτ ↦ ?_
  have hns := segmentIntervals_not_straddle hab (mem_canonicalCuts.mpr ⟨hτ, hbnd τ hτ⟩)
  rw [Finset.mem_Ioc] at ht₁ ht₂; simp only [decide_eq_decide]; omega

/-- CpG dinucleotide binary encoding of a nucleotide sequence `X : ℕ → Nucleotide`: returns `1`
if `X t = Nucleotide.C` and `X (t + 1) = Nucleotide.G`, and `0` otherwise. -/
@[nolint defsWithUnderscore, expose] def cpgDinucleotideEncode (X : ℕ → Nucleotide) (t : ℕ) : ℕ :=
  if X t = Nucleotide.C ∧ X (t + 1) = Nucleotide.G then 1 else 0
lemma cpgDinucleotideEncode_def (X : ℕ → Nucleotide) (t : ℕ) :
    cpgDinucleotideEncode X t =
      if X t = Nucleotide.C ∧ X (t + 1) = Nucleotide.G then 1 else 0 := rfl
@[simp, grind =] lemma cpgDinucleotideEncode_eq_one_iff (X : ℕ → Nucleotide) (t : ℕ) :
    cpgDinucleotideEncode X t = 1 ↔ X t = Nucleotide.C ∧ X (t + 1) = Nucleotide.G := by
  rw [cpgDinucleotideEncode_def]; split_ifs with h <;> simp [h]
@[simp, grind =] lemma cpgDinucleotideEncode_eq_zero_iff (X : ℕ → Nucleotide) (t : ℕ) :
    cpgDinucleotideEncode X t = 0 ↔ ¬ (X t = Nucleotide.C ∧ X (t + 1) = Nucleotide.G) := by
  rw [cpgDinucleotideEncode_def]; split_ifs with h <;> simp [h]
lemma cpgDinucleotideEncode_le_one (X : ℕ → Nucleotide) (t : ℕ) :
    cpgDinucleotideEncode X t ≤ 1 := by rw [cpgDinucleotideEncode_def]; split_ifs <;> omega

/-- `cpgDinucleotideEncode` is a special case of `subareaEncode` applied to adjacent dinucleotide
pairs `(X t, X (t + 1))` with singleton subarea `{(Nucleotide.C, Nucleotide.G)}`. -/
theorem cpgDinucleotideEncode_eq_subareaEncode (X : ℕ → Nucleotide) (t : ℕ) :
    cpgDinucleotideEncode X t =
      subareaEncode (fun (_ : Fin 1) ↦ {(Nucleotide.C, Nucleotide.G)})
        (fun s ↦ (X s, X (s + 1))) 0 t := by
  rw [cpgDinucleotideEncode_def, subareaEncode_def]; simp [Prod.ext_iff]

lemma cpgDinucleotideEncode_adj_sum_le_one (X : ℕ → Nucleotide) (t : ℕ) :
    cpgDinucleotideEncode X t + cpgDinucleotideEncode X (t + 1) ≤ 1 := by
  by_cases h1 : X t = Nucleotide.C ∧ X (t + 1) = Nucleotide.G
  · have h2 : ¬ (X (t + 1) = Nucleotide.C ∧ X (t + 2) = Nucleotide.G) := by
      intro ⟨hC, _⟩; rw [h1.2] at hC; cases hC
    rw [(cpgDinucleotideEncode_eq_one_iff X t).mpr h1,
      (cpgDinucleotideEncode_eq_zero_iff X (t + 1)).mpr h2]
  · have h0 : cpgDinucleotideEncode X t = 0 := (cpgDinucleotideEncode_eq_zero_iff X t).mpr h1
    have hle : cpgDinucleotideEncode X (t + 1) ≤ 1 := cpgDinucleotideEncode_le_one X (t + 1)
    omega

/-- Over any interval `(a, b]`, the number of `CG` dinucleotides is at most `((b - a) + 1) / 2`. -/
theorem sum_cpgDinucleotideEncode_le (X : ℕ → Nucleotide) (a b : ℕ) :
    2 * ∑ t ∈ Finset.Ioc a b, cpgDinucleotideEncode X t ≤ (b - a) + 1 := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
      by_cases hab : b ≤ a
      · simp [Finset.Ioc_eq_empty_of_le hab]
      · push Not at hab
        obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, (Nat.sub_add_cancel (by omega)).symm⟩
        by_cases ham : a = m
        · subst ham
          have h1 : cpgDinucleotideEncode X (a + 1) ≤ 1 := cpgDinucleotideEncode_le_one X (a + 1)
          simp only [Nat.Ioc_succ_singleton, Finset.sum_singleton, add_tsub_cancel_left]; omega
        · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel (by omega)).symm⟩
          have hih := ih k (by omega)
          have hadj : cpgDinucleotideEncode X (k + 1) + cpgDinucleotideEncode X (k + 2) ≤ 1 :=
            cpgDinucleotideEncode_adj_sum_le_one X (k + 1)
          have hdecomp : Finset.Ioc a (k + 2) =
              insert (k + 2) (insert (k + 1) (Finset.Ioc a k)) := by
            ext t; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          rw [hdecomp, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; omega

/-- Sanity check on a 4-base genomic sequence `C-G-A-T` with cut `[2]`: `cpgDinucleotideEncode`
marks position `1` and `reconstructedParamVec` achieves zero within-group variance. -/
theorem example_cpg_withinGroupVariance :
    let X : ℕ → Nucleotide := fun t ↦ match t with
      | 1 => Nucleotide.C | 2 => Nucleotide.G | 3 => Nucleotide.A | _ => Nucleotide.T
    cpgDinucleotideEncode X 1 = 1 ∧ cpgDinucleotideEncode X 2 = 0 ∧
      withinGroupVariance (reconstructedParamVec (fun (_ : Fin 1) ↦ cpgDinucleotideEncode X)
        (fun _ ↦ [2]) 4) 4 [2] = 0 := by
  refine ⟨by decide, by decide, withinGroupVariance_reconstructedParamVec_eq_zero _ _ 4 [2] ?_⟩
  intro _ x hx; simp at hx; simp [hx.1]

end Papers.arxiv_2105_05341

end
