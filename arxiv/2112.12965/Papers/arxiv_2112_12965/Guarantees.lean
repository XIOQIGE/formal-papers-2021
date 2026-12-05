module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin-Chia Michael Yeh, Yan Zheng, Junpeng
   Wang, Huiyuan Chen, Zhongfang Zhuang, Wei Zhang, Eamonn Keogh, "Error-bounded Approximate
   Time Series Joins Using Compact Dictionary Representations of Time Series", arXiv:2112.12965,
   https://arxiv.org/abs/2112.12965. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_12965.Defs
public import Papers.arxiv_2112_12965.Metrics

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Performance Guarantees and Exact Discord Discovery

This module proves the theoretical guarantees of Sections 2.1 and 3.3 of Yeh et al.
(`arXiv:2112.12965`):
* **Lemma 1 (`lem:false`, `main.tex:555-558`) & Guarantee 1 (`gua:false`, `main.tex:256-259`)**:
  the No False Negative Guarantee for distance measures and its similarity-measure dual
  (`main.tex:261`).
* **Lemma 2 (`lem:error`, `main.tex:590-593`) & Guarantee 2 (`gua:error`, `main.tex:268-271`)**:
  the Max Error Guarantee `|P̂_{AB}[i] - P_{AB}[i]| ≤ e_max` for any distance satisfying the
  triangle inequality, specialized to Euclidean distance and `$z$-normalized` Euclidean distance.
* **Problem Statement vector-norm bound (`main.tex:247-249`)**:
  `‖P̂_{AB} - P_{AB}‖ ≤ √(n_A - m + 1) · e_max`.
* **Exact time series discord recovery (`main.tex:274-302`, Eqs. (1)–(2))**:
  if the gap between the largest and second-largest approximate matrix profile entries exceeds
  `e_max`, then the approximate discord is guaranteed to be the exact unique discord of `P_{AB}`.

## Main results

* `lemma_no_false_negative`, `no_false_negative_guarantee`: Lemma 1 and Guarantee 1.
* `lemma_no_false_negative_similarity`, `lemma_no_false_negative_pearson`: similarity dual.
* `lemma_max_error`, `abs_approxMatrixProfile_sub_matrixProfile_le`, `max_error_guarantee`:
  Lemma 2 and Guarantee 2.
* `lemma_max_error_euclidean`, `lemma_max_error_zNorm`: Euclidean and `$z$-normalized`
  specializations of Lemma 2.
* `norm_approxMatrixProfile_sub_matrixProfile_le`: Euclidean norm bound on `P̂_{AB} - P_{AB}`.
* `exact_discord_of_approx_gap_gt`, `exact_discord_of_second_largest_gap_gt`,
  `exact_discord_of_dictionary_gap_gt`: exact time series discord certification.
-/

public section

namespace Papers.arxiv_2112_12965

/-! ### Lemma 1 and Guarantee 1: No False Negative Guarantee (`lem:false`, `gua:false`) -/

/-- **Lemma 1 (`lem:false`, `main.tex:555-558`)**: for any distance function `d`, any query
time series `T_A`, and any dictionary `D` whose all-subsequences set `𝐃_{B,m}` is a nonempty
subset of `𝐁_m`, the approximate matrix profile never underestimates the exact matrix profile:
`P̂_{AB}[i] ≥ P_{AB}[i]` for every `i`. -/
theorem lemma_no_false_negative {nA nB m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_A : TimeSeries nA) (T_B : TimeSeries nB) (D : Dictionary)
    (hA : m ≤ nA) (hB : m ≤ nB)
    (hD : (dictAllSubsequences D m).Nonempty)
    (hsub : dictAllSubsequences D m ⊆ allSubsequencesSet T_B m hB)
    (i : Fin (nA - m + 1)) :
    matrixProfile d T_A T_B hA hB i ≤ approxMatrixProfile d T_A D hA hD i := by
  simp only [matrixProfile_apply, approxMatrixProfile_apply]
  exact nnDist_anti d (subsequence T_A m hA i) hD hsub

/-- **Guarantee 1 (`gua:false`, `main.tex:256-259`)**: any dictionary satisfying
`𝐃_{B,m} ⊆ 𝐁_m` with `𝐃_{B,m}` nonempty achieves the No False Negative Guarantee for every
query time series `T_A`. -/
theorem no_false_negative_guarantee {nB m : ℕ} (d : TimeSeries m → TimeSeries m → ℝ)
    (T_B : TimeSeries nB) (D : Dictionary) (hB : m ≤ nB)
    (hD : (dictAllSubsequences D m).Nonempty)
    (hsub : dictAllSubsequences D m ⊆ allSubsequencesSet T_B m hB) :
    NoFalseNegativeGuarantee d T_B D hB hD :=
  (noFalseNegativeGuarantee_iff d T_B D hB hD).2 fun _ hA T_A i ↦
    lemma_no_false_negative d T_A T_B D hA hB hD hsub i

/-- **Similarity-measure No False Negative Guarantee (`main.tex:261`)**: when the matrix profile
is defined using a similarity measure `s`, the inequality reverses to `P̂_{AB}[i] ≤ P_{AB}[i]`. -/
theorem lemma_no_false_negative_similarity {nA nB m : ℕ}
    (s : TimeSeries m → TimeSeries m → ℝ)
    (T_A : TimeSeries nA) (T_B : TimeSeries nB) (D : Dictionary)
    (hA : m ≤ nA) (hB : m ≤ nB)
    (hD : (dictAllSubsequences D m).Nonempty)
    (hsub : dictAllSubsequences D m ⊆ allSubsequencesSet T_B m hB)
    (i : Fin (nA - m + 1)) :
    approxMatrixProfileSim s T_A D hA hD i ≤ matrixProfileSim s T_A T_B hA hB i := by
  simp only [approxMatrixProfileSim_apply, matrixProfileSim_apply]
  exact nnSim_mono s (subsequence T_A m hA i) hD hsub

/-- Specialization of the similarity-measure No False Negative Guarantee to Pearson correlation
(`main.tex:261`). -/
theorem lemma_no_false_negative_pearson {nA nB m : ℕ}
    (T_A : TimeSeries nA) (T_B : TimeSeries nB) (D : Dictionary)
    (hA : m ≤ nA) (hB : m ≤ nB)
    (hD : (dictAllSubsequences D m).Nonempty)
    (hsub : dictAllSubsequences D m ⊆ allSubsequencesSet T_B m hB)
    (i : Fin (nA - m + 1)) :
    approxMatrixProfileSim pearsonCorr T_A D hA hD i ≤
      matrixProfileSim pearsonCorr T_A T_B hA hB i :=
  lemma_no_false_negative_similarity pearsonCorr T_A T_B D hA hB hD hsub i

/-! ### Lemma 2 and Guarantee 2: Max Error Guarantee (`lem:error`, `gua:error`) -/

/-- **Lemma 2 (`lem:error`, `main.tex:590-593`)**: for any distance function `d` satisfying the
triangle inequality, any `T_B`, any dictionary `D` with nonempty `𝐃_{B,m}`, and any query time
series `T_A`, every subsequence `i` satisfies `D_{AD}[i] - D_{AB}[i] ≤ e_max`. -/
theorem lemma_max_error {nA nB m : ℕ} {d : TimeSeries m → TimeSeries m → ℝ}
    (htri : ∀ x y z : TimeSeries m, d x z ≤ d x y + d y z)
    (T_A : TimeSeries nA) (T_B : TimeSeries nB) (D : Dictionary)
    (hA : m ≤ nA) (hB : m ≤ nB)
    (hD : (dictAllSubsequences D m).Nonempty)
    (i : Fin (nA - m + 1)) :
    approxMatrixProfile d T_A D hA hD i - matrixProfile d T_A T_B hA hB i ≤
      maxError d T_B D hB hD := by
  set a := subsequence T_A m hA i
  -- Step 1: Pick a nearest neighbor `b ∈ 𝐁_m` of `a`.
  obtain ⟨b, hbB, hab⟩ :=
    exists_mem_nnDist_eq d a (allSubsequencesSet_nonempty T_B m hB)
  -- Step 2: Pick a nearest neighbor `c' ∈ 𝐃_{B,m}` of `b`.
  obtain ⟨c', hc'D, hbc'⟩ := exists_mem_nnDist_eq d b hD
  -- Step 3: Chain `NNDist(a, 𝐃_{B,m}) ≤ d(a, c') ≤ d(a, b) + d(b, c') ≤ NNDist(a, 𝐁_m) + e_max`.
  have hac' : approxMatrixProfile d T_A D hA hD i ≤ d a c' := by
    simpa only [approxMatrixProfile_apply] using nnDist_le d a hD hc'D
  have hbc'_le : d b c' ≤ maxError d T_B D hB hD := by
    rw [hbc']
    exact nnDist_le_maxError d T_B D hB hD hbB
  have htri_abc' : d a c' ≤ d a b + d b c' := htri a b c'
  have hab_eq : d a b = matrixProfile d T_A T_B hA hB i := by
    rw [matrixProfile_apply]
    exact hab
  linarith

/-- Two-sided error bound combining Lemma 1 and Lemma 2:
`|P̂_{AB}[i] - P_{AB}[i]| ≤ e_max`. -/
theorem abs_approxMatrixProfile_sub_matrixProfile_le {nA nB m : ℕ}
    {d : TimeSeries m → TimeSeries m → ℝ}
    (htri : ∀ x y z : TimeSeries m, d x z ≤ d x y + d y z)
    (T_A : TimeSeries nA) (T_B : TimeSeries nB) (D : Dictionary)
    (hA : m ≤ nA) (hB : m ≤ nB)
    (hD : (dictAllSubsequences D m).Nonempty)
    (hsub : dictAllSubsequences D m ⊆ allSubsequencesSet T_B m hB)
    (i : Fin (nA - m + 1)) :
    |approxMatrixProfile d T_A D hA hD i - matrixProfile d T_A T_B hA hB i| ≤
      maxError d T_B D hB hD := by
  have hge : matrixProfile d T_A T_B hA hB i ≤ approxMatrixProfile d T_A D hA hD i :=
    lemma_no_false_negative d T_A T_B D hA hB hD hsub i
  rw [abs_of_nonneg (sub_nonneg.2 hge)]
  exact lemma_max_error htri T_A T_B D hA hB hD i

/-- **Guarantee 2 (`gua:error`, `main.tex:268-271`)**: any dictionary satisfying `𝐃_{B,m} ⊆ 𝐁_m`
with `𝐃_{B,m}` nonempty satisfies the Max Error Guarantee with witness `e_max = maxError`. -/
theorem max_error_guarantee {nB m : ℕ} {d : TimeSeries m → TimeSeries m → ℝ}
    (htri : ∀ x y z : TimeSeries m, d x z ≤ d x y + d y z)
    (T_B : TimeSeries nB) (D : Dictionary) (hB : m ≤ nB)
    (hD : (dictAllSubsequences D m).Nonempty)
    (hsub : dictAllSubsequences D m ⊆ allSubsequencesSet T_B m hB) :
    MaxErrorGuarantee d T_B D hB hD :=
  (maxErrorGuarantee_iff d T_B D hB hD).2
    ⟨maxError d T_B D hB hD,
      fun _ hA T_A i ↦ abs_approxMatrixProfile_sub_matrixProfile_le htri T_A T_B D hA hB hD hsub i⟩

/-- Specialization of Lemma 2 to standard Euclidean distance on `EuclideanSpace ℝ (Fin m)`. -/
theorem lemma_max_error_euclidean {nA nB m : ℕ}
    (T_A : TimeSeries nA) (T_B : TimeSeries nB) (D : Dictionary)
    (hA : m ≤ nA) (hB : m ≤ nB)
    (hD : (dictAllSubsequences D m).Nonempty)
    (i : Fin (nA - m + 1)) :
    approxMatrixProfile dist T_A D hA hD i - matrixProfile dist T_A T_B hA hB i ≤
      maxError dist T_B D hB hD :=
  lemma_max_error dist_triangle T_A T_B D hA hB hD i

/-- Specialization of Guarantee 2 to standard Euclidean distance on `EuclideanSpace ℝ (Fin m)`. -/
theorem max_error_guarantee_euclidean {nB m : ℕ}
    (T_B : TimeSeries nB) (D : Dictionary) (hB : m ≤ nB)
    (hD : (dictAllSubsequences D m).Nonempty)
    (hsub : dictAllSubsequences D m ⊆ allSubsequencesSet T_B m hB) :
    MaxErrorGuarantee dist T_B D hB hD :=
  max_error_guarantee dist_triangle T_B D hB hD hsub

/-- Specialization of Lemma 2 to `$z$-normalized` Euclidean distance (`main.tex:177`). -/
theorem lemma_max_error_zNorm {nA nB m : ℕ}
    (T_A : TimeSeries nA) (T_B : TimeSeries nB) (D : Dictionary)
    (hA : m ≤ nA) (hB : m ≤ nB)
    (hD : (dictAllSubsequences D m).Nonempty)
    (i : Fin (nA - m + 1)) :
    approxMatrixProfile zNormDist T_A D hA hD i - matrixProfile zNormDist T_A T_B hA hB i ≤
      maxError zNormDist T_B D hB hD :=
  lemma_max_error zNormDist_triangle T_A T_B D hA hB hD i

/-- Specialization of Guarantee 2 to `$z$-normalized` Euclidean distance (`main.tex:177`). -/
theorem max_error_guarantee_zNorm {nB m : ℕ}
    (T_B : TimeSeries nB) (D : Dictionary) (hB : m ≤ nB)
    (hD : (dictAllSubsequences D m).Nonempty)
    (hsub : dictAllSubsequences D m ⊆ allSubsequencesSet T_B m hB) :
    MaxErrorGuarantee zNormDist T_B D hB hD :=
  max_error_guarantee zNormDist_triangle T_B D hB hD hsub

/-! ### Vector-norm error bound for the Problem Statement (`main.tex:247-249`) -/

/-- Global Euclidean vector-norm error bound corresponding to the Problem Statement
(`main.tex:247-249`): `‖P̂_{AB} - P_{AB}‖ ≤ √(n_A - m + 1) · e_max`. -/
theorem norm_approxMatrixProfile_sub_matrixProfile_le {nA nB m : ℕ}
    {d : TimeSeries m → TimeSeries m → ℝ}
    (htri : ∀ x y z : TimeSeries m, d x z ≤ d x y + d y z)
    (T_A : TimeSeries nA) (T_B : TimeSeries nB) (D : Dictionary)
    (hA : m ≤ nA) (hB : m ≤ nB)
    (hD : (dictAllSubsequences D m).Nonempty)
    (hsub : dictAllSubsequences D m ⊆ allSubsequencesSet T_B m hB) :
    ‖approxMatrixProfile d T_A D hA hD - matrixProfile d T_A T_B hA hB‖ ≤
      Real.sqrt (nA - m + 1 : ℕ) * maxError d T_B D hB hD := by
  set e := maxError d T_B D hB hD
  have he_nonneg : 0 ≤ e := by
    have h0 := abs_approxMatrixProfile_sub_matrixProfile_le htri T_A T_B D hA hB hD hsub
      ⟨0, Nat.succ_pos _⟩
    exact (abs_nonneg _).trans h0
  have hsq : ‖approxMatrixProfile d T_A D hA hD - matrixProfile d T_A T_B hA hB‖ ^ 2 ≤
      (Real.sqrt (nA - m + 1 : ℕ) * e) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      ∑ i : Fin (nA - m + 1),
          ‖(approxMatrixProfile d T_A D hA hD - matrixProfile d T_A T_B hA hB) i‖ ^ 2
        ≤ ∑ _i : Fin (nA - m + 1), e ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi := abs_approxMatrixProfile_sub_matrixProfile_le htri T_A T_B D hA hB hD hsub i
            rw [PiLp.sub_apply, Real.norm_eq_abs]
            nlinarith [abs_nonneg (approxMatrixProfile d T_A D hA hD i -
              matrixProfile d T_A T_B hA hB i)]
      _ = ((nA - m + 1 : ℕ) : ℝ) * e ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hrhs_nonneg : 0 ≤ Real.sqrt (nA - m + 1 : ℕ) * e :=
    mul_nonneg (Real.sqrt_nonneg _) he_nonneg
  have hsqrt := Real.sqrt_le_sqrt hsq
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hrhs_nonneg] using hsqrt

/-! ### Exact Time Series Discord Discovery (`main.tex:274-302`, Eqs. (1)–(2)) -/

/-- Approximation error `e_i ≜ P̂_{AB}[i] - P_{AB}[i]` at position `i` (Eq. (1),
`main.tex:279-285`). -/
def approxError {N : ℕ} (P P_hat : TimeSeries N) (i : Fin N) : ℝ :=
  P_hat i - P i

/-- Algebraic rearrangement `P_{AB}[i] = P̂_{AB}[i] - e_i` (Eq. (2), `main.tex:291-297`). -/
theorem exact_eq_approx_sub_error {N : ℕ} (P P_hat : TimeSeries N) (i : Fin N) :
    P i = P_hat i - approxError P P_hat i := by
  simp only [approxError]
  ring

/-- Under Guarantees 1 and 2, every approximation error satisfies `0 ≤ e_i ≤ e_max`
(`main.tex:300`). -/
theorem approxError_bounds {N : ℕ} {P P_hat : TimeSeries N} {e_max : ℝ}
    (hNFN : ∀ k : Fin N, P k ≤ P_hat k)
    (hErr : ∀ k : Fin N, |P_hat k - P k| ≤ e_max)
    (i : Fin N) :
    0 ≤ approxError P P_hat i ∧ approxError P P_hat i ≤ e_max := by
  have hnn : 0 ≤ P_hat i - P i := sub_nonneg.2 (hNFN i)
  refine ⟨hnn, ?_⟩
  simpa only [approxError, abs_of_nonneg hnn] using hErr i

/-- **Exact Time Series Discord Discovery (`main.tex:275-302`)**: under Guarantees 1 and 2
with error bound `e_max`, if `P̂[i] - P̂[j] > e_max` for every `j ≠ i`, then `i` is guaranteed
to be the unique (strict) time series discord of the exact matrix profile `P`. -/
theorem exact_discord_of_approx_gap_gt {N : ℕ} {P P_hat : TimeSeries N} {e_max : ℝ}
    {i : Fin N}
    (hNFN : ∀ k : Fin N, P k ≤ P_hat k)
    (hErr : ∀ k : Fin N, |P_hat k - P k| ≤ e_max)
    (hgap : ∀ j : Fin N, j ≠ i → e_max < P_hat i - P_hat j) :
    IsStrictDiscord P i := by
  rw [isStrictDiscord_iff]
  intro j hji
  have hi := approxError_bounds hNFN hErr i
  have hj := approxError_bounds hNFN hErr j
  have heqi := exact_eq_approx_sub_error P P_hat i
  have heqj := exact_eq_approx_sub_error P P_hat j
  have hdiff := hgap j hji
  linarith

/-- Non-strict exact discord certification: if `P̂[i] - P̂[j] ≥ e_max` for every `j ≠ i`,
then `i` is a time series discord of `P`. -/
theorem exact_discord_of_approx_gap_ge {N : ℕ} {P P_hat : TimeSeries N} {e_max : ℝ}
    {i : Fin N}
    (hNFN : ∀ k : Fin N, P k ≤ P_hat k)
    (hErr : ∀ k : Fin N, |P_hat k - P k| ≤ e_max)
    (hgap : ∀ j : Fin N, j ≠ i → e_max ≤ P_hat i - P_hat j) :
    IsDiscord P i := by
  rw [isDiscord_iff]
  intro j
  by_cases hji : j = i
  · subst hji; exact le_rfl
  · have hi := approxError_bounds hNFN hErr i
    have hj := approxError_bounds hNFN hErr j
    have heqi := exact_eq_approx_sub_error P P_hat i
    have heqj := exact_eq_approx_sub_error P P_hat j
    have hdiff := hgap j hji
    linarith

/-- Formulation directly in terms of the largest approximate value `P̂[i]` and second-largest
approximate value `P̂[j]` (`main.tex:275`): if `P̂[k] ≤ P̂[j]` for all `k ≠ i` and
`P̂[i] - P̂[j] > e_max`, then `i` is the exact strict discord of `P`. -/
theorem exact_discord_of_second_largest_gap_gt {N : ℕ} {P P_hat : TimeSeries N} {e_max : ℝ}
    {i j : Fin N}
    (hNFN : ∀ k : Fin N, P k ≤ P_hat k)
    (hErr : ∀ k : Fin N, |P_hat k - P k| ≤ e_max)
    (hsecond : ∀ k : Fin N, k ≠ i → P_hat k ≤ P_hat j)
    (hgap : e_max < P_hat i - P_hat j) :
    IsStrictDiscord P i :=
  exact_discord_of_approx_gap_gt hNFN hErr fun k hki ↦ by
    have hk := hsecond k hki
    linarith

/-- End-to-end exact discord certification for any dictionary `D` with `𝐃_{B,m} ⊆ 𝐁_m` under
any distance `d` satisfying the triangle inequality. -/
theorem exact_discord_of_dictionary_gap_gt {nA nB m : ℕ}
    {d : TimeSeries m → TimeSeries m → ℝ}
    (htri : ∀ x y z : TimeSeries m, d x z ≤ d x y + d y z)
    (T_A : TimeSeries nA) (T_B : TimeSeries nB) (D : Dictionary)
    (hA : m ≤ nA) (hB : m ≤ nB)
    (hD : (dictAllSubsequences D m).Nonempty)
    (hsub : dictAllSubsequences D m ⊆ allSubsequencesSet T_B m hB)
    {i : Fin (nA - m + 1)}
    (hgap : ∀ j : Fin (nA - m + 1), j ≠ i →
      maxError d T_B D hB hD <
        approxMatrixProfile d T_A D hA hD i - approxMatrixProfile d T_A D hA hD j) :
    IsStrictDiscord (matrixProfile d T_A T_B hA hB) i :=
  exact_discord_of_approx_gap_gt
    (fun k ↦ lemma_no_false_negative d T_A T_B D hA hB hD hsub k)
    (fun k ↦ abs_approxMatrixProfile_sub_matrixProfile_le htri T_A T_B D hA hB hD hsub k)
    hgap

end Papers.arxiv_2112_12965
