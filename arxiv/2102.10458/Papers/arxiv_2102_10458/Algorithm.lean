module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, "Efficient
   Tomography of Non-Interacting Fermion States", arXiv:2102.10458,
   https://arxiv.org/abs/2102.10458. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import Papers.arxiv_2102_10458.AlgorithmSetup

import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2102_10458.Concentration
import Papers.arxiv_2102_10458.ErrorAnalysis

/-!
# Probabilistic Theorem 3.7 and Headline Theorem 1.1 (Main Result)

This module proves the probabilistic form of Theorem 3.7 (`main.tex:717, 942–951`) and the
headline Main Result Theorem 1.1 (`main.tex:405–409`) of Scott Aaronson and Sabee Grewal,
*"Efficient Learning of Non-Interacting Fermion Distributions"* (`arXiv:2102.10458`).

## Main results

* `theorem_3_7_probabilistic`: with `N = copiesPerBasisForGamma γ δ` copies per basis,
  `learnedKernel` achieves `d_TV(𝒟_{K̂}, 𝒟_K) ≤ 2 n √m γ` with probability at least `1 - δ`.
* `main_result` and `main_result_log_inv` (Theorem 1.1): setting `γ = ε / (2 n √m)` learns `𝒟_K`
  to total variation distance `ε` with probability at least `1 - δ` using `≤ 2 m + 1` (`O(m)`)
  measurement bases, `O(m² n² log(1/δ) / ε²)` copies, and `O(m³ n² log(1/δ) / ε²)` operations.
-/

public section

namespace Papers.arxiv_2102_10458

open Matrix Finset
open scoped BigOperators NNReal ENNReal Cslib.Probability.PMF

/-! ### Helper: three-way decomposition of `rawKernelEstimate - K` -/

private noncomputable def errDiagMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (N : ℕ)
    (ω : BasisIdx m × Fin N → FermionConfig m n) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.diagonal fun i : Fin m => ((empOcc m n N ω .std i - ((A * Aᴴ) i i).re : ℝ) : ℂ)

private theorem toEuclideanLin_ofLp {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (i : Fin m) :
    (Matrix.toEuclideanLin M x).ofLp i = ∑ j : Fin n, M i j * x.ofLp j := by
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

private noncomputable def errRealMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (N : ℕ)
    (ω : BasisIdx m × Fin N → FermionConfig m n) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j =>
    if hij : i = j then 0
    else if i < j then
      let ℓ := pairRound m i j hij
      (((empOcc m n N ω (.realPair ℓ) i - empOcc m n N ω (.realPair ℓ) j) / 2 -
        ((A * Aᴴ) i j).re : ℝ) : ℂ)
    else
      let ℓ := pairRound m j i (Ne.symm hij)
      (((empOcc m n N ω (.realPair ℓ) j - empOcc m n N ω (.realPair ℓ) i) / 2 -
        ((A * Aᴴ) j i).re : ℝ) : ℂ)

private noncomputable def errImagMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (N : ℕ)
    (ω : BasisIdx m × Fin N → FermionConfig m n) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j =>
    if hij : i = j then 0
    else if i < j then
      let ℓ := pairRound m i j hij
      (((empOcc m n N ω (.imagPair ℓ) i - empOcc m n N ω (.imagPair ℓ) j) / 2 -
        ((A * Aᴴ) i j).im : ℝ) : ℂ) * Complex.I
    else
      let ℓ := pairRound m j i (Ne.symm hij);
      -((((empOcc m n N ω (.imagPair ℓ) j - empOcc m n N ω (.imagPair ℓ) i) / 2 -
        ((A * Aᴴ) j i).im : ℝ) : ℂ) * Complex.I)

private def localBasisIdxEquiv (m : ℕ) :
    BasisIdx m ≃ Unit ⊕ Fin (matchingCount m) ⊕ Fin (matchingCount m) where
  toFun
    | .std => Sum.inl ()
    | .realPair ℓ => Sum.inr (Sum.inl ℓ)
    | .imagPair ℓ => Sum.inr (Sum.inr ℓ)
  invFun
    | Sum.inl () => .std
    | Sum.inr (Sum.inl ℓ) => .realPair ℓ
    | Sum.inr (Sum.inr ℓ) => .imagPair ℓ
  left_inv b := by cases b <;> rfl
  right_inv x := by rcases x with ⟨⟩ | (ℓ | ℓ) <;> rfl

private theorem rawKernelEstimate_sub_eq_sum {m n N : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) (ω : BasisIdx m × Fin N → FermionConfig m n) :
    rawKernelEstimate m n N ω - A * Aᴴ =
      errDiagMat A N ω + errRealMat A N ω + errImagMat A N ω := by
  have hHerm : (A * Aᴴ).IsHermitian := hA.kernel_properties.1
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, rawKernelEstimate_apply, errDiagMat, errRealMat,
    errImagMat, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceDIte, Matrix.diagonal_apply_eq, add_zero]
    apply Complex.ext
    · simp
    · simp [(hA.kernel_diag_mem_Icc i).1]
  · rw [Matrix.diagonal_apply_ne _ hij]
    by_cases hlt : i < j
    · simp only [hij, hlt, ↓reduceDIte, ↓reduceIte, zero_add]
      apply Complex.ext <;> simp
    · simp only [hij, hlt, ↓reduceDIte, ↓reduceIte, zero_add]
      have hsym : (A * Aᴴ) i j = star ((A * Aᴴ) j i) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hHerm.eq i) j).symm
      rw [hsym]
      apply Complex.ext <;> simp ; ring

private theorem errRealMat_isHermitian {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (ω : BasisIdx m × Fin N → FermionConfig m n) : (errRealMat A N ω).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, errRealMat, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    by_cases hlt : i < j
    · have hnot : ¬ j < i := not_lt.mpr hlt.le
      simp [hij, hji, hlt, hnot]
    · have hlt' : j < i := lt_of_le_of_ne (not_lt.mp hlt) hji
      simp [hij, hji, hlt, hlt']

private theorem errImagMat_isHermitian {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (ω : BasisIdx m × Fin N → FermionConfig m n) : (errImagMat A N ω).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, errImagMat, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    by_cases hlt : i < j
    · have hnot : ¬ j < i := not_lt.mpr hlt.le
      simp [hij, hji, hlt, hnot]
    · have hlt' : j < i := lt_of_le_of_ne (not_lt.mp hlt) hji
      simp [hij, hji, hlt, hlt']

private theorem errRealMat_eq_avg_roundRealMat {m n N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin m) (Fin n) ℂ} (hA : IsColOrthonormal A)
    (ω : BasisIdx m × Fin N → FermionConfig m n) :
    ((N : ℝ) : ℂ) • errRealMat A N ω =
      ∑ t : Fin N, ∑ ℓ : Fin (matchingCount m),
        (roundRealMat m n ℓ (ω (.realPair ℓ, t)) -
          ∑ S : FermionConfig m n,
            ((basisDist A hA (.realPair ℓ) S).toReal : ℂ) • roundRealMat m n ℓ S) := by
  have hHerm : (A * Aᴴ).IsHermitian := hA.kernel_properties.1
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.sub_apply]
  by_cases hij : i = j
  · subst hij
    have h0 : ∀ ℓ S, roundRealMat m n ℓ S i i = 0 := fun ℓ S => by
      simp [roundRealMat_apply]
    simp [errRealMat, h0]
  · have hpair_term : ∀ ℓ (S : FermionConfig m n),
        roundRealMat m n ℓ S i j =
          if ℓ = pairRound m i j hij then
            if i < j then
              ((((if i ∈ S.val then (1 : ℝ) else 0) -
                  (if j ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ)
            else
              ((((if j ∈ S.val then (1 : ℝ) else 0) -
                  (if i ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ)
          else 0 := by
      intro ℓ S
      by_cases hℓ : ℓ = pairRound m i j hij
      · subst hℓ
        have hmi : matchingPartner m (pairRound m i j hij) i = j :=
          matchingPartner_pairRound m i j hij
        have hmj : matchingPartner m (pairRound m i j hij) j = i :=
          calc matchingPartner m (pairRound m i j hij) j
              = matchingPartner m (pairRound m i j hij)
                  (matchingPartner m (pairRound m i j hij) i) := by rw [hmi]
            _ = i := matchingPartner_involutive _ _ _
        by_cases hlt : i < j
        · simp [roundRealMat_apply, hmi, hlt]
        · have hlt' : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)
          simp [roundRealMat_apply, hmj, hlt, hlt']
      · simp only [hℓ, ↓reduceIte, roundRealMat_apply]
        have h1 : ¬ (matchingPartner m ℓ i = j ∧ i < j) := fun h =>
          hℓ (pairRound_unique m i j hij ℓ h.1)
        have h2 : ¬ (matchingPartner m ℓ j = i ∧ j < i) := fun h =>
          hℓ ((pairRound_unique m j i (Ne.symm hij) ℓ h.1).trans (pairRound_symm m i j hij))
        simp [h1, h2]
    set ℓ0 := pairRound m i j hij
    have hcollapse : ∀ t : Fin N,
        ∑ ℓ : Fin (matchingCount m),
          (roundRealMat m n ℓ (ω (.realPair ℓ, t)) i j -
            ∑ S : FermionConfig m n,
              ((basisDist A hA (.realPair ℓ) S).toReal : ℂ) * roundRealMat m n ℓ S i j) =
          roundRealMat m n ℓ0 (ω (.realPair ℓ0, t)) i j -
            ∑ S : FermionConfig m n,
              ((basisDist A hA (.realPair ℓ0) S).toReal : ℂ) * roundRealMat m n ℓ0 S i j := by
      intro t
      refine Finset.sum_eq_single ℓ0 (fun ℓ _ hℓ => ?_) (fun h => (h (Finset.mem_univ _)).elim)
      simp [hpair_term ℓ, hℓ]
    simp_rw [hcollapse]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases hlt : i < j
    · have hmatch : matchingPartner m ℓ0 i = j := matchingPartner_pairRound m i j hij
      have hS_val : ∀ S : FermionConfig m n,
          roundRealMat m n ℓ0 S i j =
            ((((if i ∈ S.val then (1 : ℝ) else 0) -
                (if j ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ) := fun S => by
        simp [hpair_term ℓ0 S, ℓ0, hlt]
      simp_rw [hS_val]
      have hexp :
          ∑ S : FermionConfig m n, ((basisDist A hA (.realPair ℓ0) S).toReal : ℂ) *
            ((((if i ∈ S.val then (1 : ℝ) else 0) -
                (if j ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ) =
            (((A * Aᴴ) i j).re : ℂ) := by
        have hcast : ∀ S : FermionConfig m n,
            ((basisDist A hA (.realPair ℓ0) S).toReal : ℂ) *
              ((((if i ∈ S.val then (1 : ℝ) else 0) -
                  (if j ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ) =
              (((basisDist A hA (.realPair ℓ0) S).toReal *
                ((if i ∈ S.val then (1 : ℝ) else 0) -
                  (if j ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ) := fun S => by
          push_cast; ring
        simp_rw [hcast]
        rw [← Complex.ofReal_sum]
        congr 1
        have hlin : ∀ S : FermionConfig m n,
            (basisDist A hA (.realPair ℓ0) S).toReal *
              ((if i ∈ S.val then (1 : ℝ) else 0) - (if j ∈ S.val then (1 : ℝ) else 0)) / 2 =
            ((basisDist A hA (.realPair ℓ0) S).toReal * (if i ∈ S.val then (1 : ℝ) else 0) -
             (basisDist A hA (.realPair ℓ0) S).toReal * (if j ∈ S.val then (1 : ℝ) else 0)) / 2 :=
          fun _ => by ring
        simp_rw [hlin, ← Finset.sum_div, Finset.sum_sub_distrib,
          basisDist_one_mode_marginal hA (.realPair ℓ0),
          basisUnitary_realPair, realBeamsplitterUnitary_coe]
        exact realBeamsplitter_paired_diff hHerm ℓ0 hlt hmatch
      rw [hexp]
      simp only [errRealMat, Matrix.of_apply, hij, hlt, ↓reduceDIte, ↓reduceIte, empOcc_eq]
      rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_sub]
      congr 1
      rw [← Finset.sum_div, Finset.sum_sub_distrib]
      field_simp [hN0]
      rfl
    · have hlt' : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)
      have hℓ_eq : ℓ0 = pairRound m j i (Ne.symm hij) := (pairRound_symm m i j hij).symm
      have hmatch : matchingPartner m ℓ0 j = i := by
        rw [hℓ_eq]; exact matchingPartner_pairRound m j i (Ne.symm hij)
      have hS_val : ∀ S : FermionConfig m n,
          roundRealMat m n ℓ0 S i j =
            ((((if j ∈ S.val then (1 : ℝ) else 0) -
                (if i ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ) := fun S => by
        simp [hpair_term ℓ0 S, ℓ0, hlt]
      simp_rw [hS_val]
      have hexp :
          ∑ S : FermionConfig m n, ((basisDist A hA (.realPair ℓ0) S).toReal : ℂ) *
            ((((if j ∈ S.val then (1 : ℝ) else 0) -
                (if i ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ) =
            (((A * Aᴴ) j i).re : ℂ) := by
        have hcast : ∀ S : FermionConfig m n,
            ((basisDist A hA (.realPair ℓ0) S).toReal : ℂ) *
              ((((if j ∈ S.val then (1 : ℝ) else 0) -
                  (if i ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ) =
              (((basisDist A hA (.realPair ℓ0) S).toReal *
                ((if j ∈ S.val then (1 : ℝ) else 0) -
                  (if i ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ) := fun S => by
          push_cast; ring
        simp_rw [hcast]
        rw [← Complex.ofReal_sum]
        congr 1
        have hlin : ∀ S : FermionConfig m n,
            (basisDist A hA (.realPair ℓ0) S).toReal *
              ((if j ∈ S.val then (1 : ℝ) else 0) - (if i ∈ S.val then (1 : ℝ) else 0)) / 2 =
            ((basisDist A hA (.realPair ℓ0) S).toReal * (if j ∈ S.val then (1 : ℝ) else 0) -
             (basisDist A hA (.realPair ℓ0) S).toReal * (if i ∈ S.val then (1 : ℝ) else 0)) / 2 :=
          fun _ => by ring
        simp_rw [hlin, ← Finset.sum_div, Finset.sum_sub_distrib,
          basisDist_one_mode_marginal hA (.realPair ℓ0),
          basisUnitary_realPair, realBeamsplitterUnitary_coe]
        exact realBeamsplitter_paired_diff hHerm ℓ0 hlt' hmatch
      rw [hexp]
      simp only [errRealMat, Matrix.of_apply, hij, hlt, ↓reduceDIte, ↓reduceIte, empOcc_eq, ← hℓ_eq]
      rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_sub]
      congr 1
      rw [← Finset.sum_div, Finset.sum_sub_distrib]
      field_simp [hN0]

private theorem errImagMat_eq_avg_roundImagMat {m n N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin m) (Fin n) ℂ} (hA : IsColOrthonormal A)
    (ω : BasisIdx m × Fin N → FermionConfig m n) :
    ((N : ℝ) : ℂ) • errImagMat A N ω =
      ∑ t : Fin N, ∑ ℓ : Fin (matchingCount m),
        (roundImagMat m n ℓ (ω (.imagPair ℓ, t)) -
          ∑ S : FermionConfig m n,
            ((basisDist A hA (.imagPair ℓ) S).toReal : ℂ) • roundImagMat m n ℓ S) := by
  have hHerm : (A * Aᴴ).IsHermitian := hA.kernel_properties.1
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.sub_apply]
  by_cases hij : i = j
  · subst hij
    have h0 : ∀ ℓ S, roundImagMat m n ℓ S i i = 0 := fun ℓ S => by
      simp [roundImagMat_apply]
    simp [errImagMat, h0]
  · have hpair_term : ∀ ℓ (S : FermionConfig m n),
        roundImagMat m n ℓ S i j =
          if ℓ = pairRound m i j hij then
            if i < j then
              ((((if i ∈ S.val then (1 : ℝ) else 0) -
                  (if j ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ) * Complex.I
            else
              -((((if j ∈ S.val then (1 : ℝ) else 0) -
                  (if i ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ) * Complex.I
          else 0 := by
      intro ℓ S
      by_cases hℓ : ℓ = pairRound m i j hij
      · subst hℓ
        have hmi : matchingPartner m (pairRound m i j hij) i = j :=
          matchingPartner_pairRound m i j hij
        have hmj : matchingPartner m (pairRound m i j hij) j = i :=
          calc matchingPartner m (pairRound m i j hij) j
              = matchingPartner m (pairRound m i j hij)
                  (matchingPartner m (pairRound m i j hij) i) := by rw [hmi]
            _ = i := matchingPartner_involutive _ _ _
        by_cases hlt : i < j
        · simp [roundImagMat_apply, hmi, hlt]
        · have hlt' : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)
          simp [roundImagMat_apply, hmj, hlt, hlt']
      · simp only [hℓ, ↓reduceIte, roundImagMat_apply]
        have h1 : ¬ (matchingPartner m ℓ i = j ∧ i < j) := fun h =>
          hℓ (pairRound_unique m i j hij ℓ h.1)
        have h2 : ¬ (matchingPartner m ℓ j = i ∧ j < i) := fun h =>
          hℓ ((pairRound_unique m j i (Ne.symm hij) ℓ h.1).trans (pairRound_symm m i j hij))
        simp [h1, h2]
    set ℓ0 := pairRound m i j hij
    have hcollapse : ∀ t : Fin N,
        ∑ ℓ : Fin (matchingCount m),
          (roundImagMat m n ℓ (ω (.imagPair ℓ, t)) i j -
            ∑ S : FermionConfig m n,
              ((basisDist A hA (.imagPair ℓ) S).toReal : ℂ) * roundImagMat m n ℓ S i j) =
          roundImagMat m n ℓ0 (ω (.imagPair ℓ0, t)) i j -
            ∑ S : FermionConfig m n,
              ((basisDist A hA (.imagPair ℓ0) S).toReal : ℂ) * roundImagMat m n ℓ0 S i j := by
      intro t
      refine Finset.sum_eq_single ℓ0 (fun ℓ _ hℓ => ?_) (fun h => (h (Finset.mem_univ _)).elim)
      simp [hpair_term ℓ, hℓ]
    simp_rw [hcollapse]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases hlt : i < j
    · have hmatch : matchingPartner m ℓ0 i = j := matchingPartner_pairRound m i j hij
      have hS_val : ∀ S : FermionConfig m n,
          roundImagMat m n ℓ0 S i j =
            ((((if i ∈ S.val then (1 : ℝ) else 0) -
                (if j ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ) * Complex.I := fun S => by
        simp [hpair_term ℓ0 S, ℓ0, hlt]
      simp_rw [hS_val]
      have hexp :
          ∑ S : FermionConfig m n, ((basisDist A hA (.imagPair ℓ0) S).toReal : ℂ) *
            (((((if i ∈ S.val then (1 : ℝ) else 0) -
                (if j ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ) * Complex.I) =
            (((A * Aᴴ) i j).im : ℂ) * Complex.I := by
        have hcast : ∀ S : FermionConfig m n,
            ((basisDist A hA (.imagPair ℓ0) S).toReal : ℂ) *
              (((((if i ∈ S.val then (1 : ℝ) else 0) -
                  (if j ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ) * Complex.I) =
              (((basisDist A hA (.imagPair ℓ0) S).toReal *
                ((if i ∈ S.val then (1 : ℝ) else 0) -
                  (if j ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ) * Complex.I := fun S => by
          push_cast; ring
        simp_rw [hcast, ← Finset.sum_mul]
        congr 1
        rw [← Complex.ofReal_sum]
        congr 1
        have hlin : ∀ S : FermionConfig m n,
            (basisDist A hA (.imagPair ℓ0) S).toReal *
              ((if i ∈ S.val then (1 : ℝ) else 0) - (if j ∈ S.val then (1 : ℝ) else 0)) / 2 =
            ((basisDist A hA (.imagPair ℓ0) S).toReal * (if i ∈ S.val then (1 : ℝ) else 0) -
             (basisDist A hA (.imagPair ℓ0) S).toReal * (if j ∈ S.val then (1 : ℝ) else 0)) / 2 :=
          fun _ => by ring
        simp_rw [hlin, ← Finset.sum_div, Finset.sum_sub_distrib,
          basisDist_one_mode_marginal hA (.imagPair ℓ0),
          basisUnitary_imagPair, imagBeamsplitterUnitary_coe]
        exact imagBeamsplitter_paired_diff hHerm ℓ0 hlt hmatch
      rw [hexp]
      simp only [errImagMat, Matrix.of_apply, hij, hlt, ↓reduceDIte, ↓reduceIte, empOcc_eq,
        ← Finset.sum_mul, ← Complex.ofReal_sum]
      have hreal :
          (N : ℝ) * (((∑ t : Fin N, if i ∈ (ω (.imagPair ℓ0, t)).val then (1 : ℝ) else 0) / ↑N -
            (∑ t : Fin N, if j ∈ (ω (.imagPair ℓ0, t)).val then (1 : ℝ) else 0) / ↑N) / 2 -
            ((A * Aᴴ) i j).im) =
          (∑ t : Fin N, ((if i ∈ (ω (.imagPair ℓ0, t)).val then (1 : ℝ) else 0) -
            (if j ∈ (ω (.imagPair ℓ0, t)).val then (1 : ℝ) else 0)) / 2) -
            (N : ℝ) * ((A * Aᴴ) i j).im := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib]
        field_simp [hN0]
      calc ((N : ℝ) : ℂ) * (_ * Complex.I)
          = ((((N : ℝ) * (((∑ t : Fin N,
              if i ∈ (ω (.imagPair ℓ0, t)).val then (1 : ℝ) else 0) / ↑N -
              (∑ t : Fin N, if j ∈ (ω (.imagPair ℓ0, t)).val then (1 : ℝ) else 0) / ↑N) / 2 -
              ((A * Aᴴ) i j).im) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
        _ = _ := by rw [hreal]; push_cast; ring
    · have hlt' : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)
      have hℓ_eq : ℓ0 = pairRound m j i (Ne.symm hij) := (pairRound_symm m i j hij).symm
      have hmatch : matchingPartner m ℓ0 j = i := by
        rw [hℓ_eq]; exact matchingPartner_pairRound m j i (Ne.symm hij)
      have hS_val : ∀ S : FermionConfig m n,
          roundImagMat m n ℓ0 S i j =
            -(((((if j ∈ S.val then (1 : ℝ) else 0) -
                (if i ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ) * Complex.I) := fun S => by
        simp [hpair_term ℓ0 S, ℓ0, hlt]
      simp_rw [hS_val]
      have hexp :
          ∑ S : FermionConfig m n, ((basisDist A hA (.imagPair ℓ0) S).toReal : ℂ) *
            (-(((((if j ∈ S.val then (1 : ℝ) else 0) -
                (if i ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ) * Complex.I)) =
            -((((A * Aᴴ) j i).im : ℂ) * Complex.I) := by
        have hcast : ∀ S : FermionConfig m n,
            ((basisDist A hA (.imagPair ℓ0) S).toReal : ℂ) *
              (-(((((if j ∈ S.val then (1 : ℝ) else 0) -
                  (if i ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ) * Complex.I)) =
              -((((basisDist A hA (.imagPair ℓ0) S).toReal *
                ((if j ∈ S.val then (1 : ℝ) else 0) -
                  (if i ∈ S.val then (1 : ℝ) else 0)) / 2 : ℝ) : ℂ) * Complex.I) := fun S => by
          push_cast; ring
        simp_rw [hcast, Finset.sum_neg_distrib, ← Finset.sum_mul]
        congr 2
        rw [← Complex.ofReal_sum]
        congr 1
        have hlin : ∀ S : FermionConfig m n,
            (basisDist A hA (.imagPair ℓ0) S).toReal *
              ((if j ∈ S.val then (1 : ℝ) else 0) - (if i ∈ S.val then (1 : ℝ) else 0)) / 2 =
            ((basisDist A hA (.imagPair ℓ0) S).toReal * (if j ∈ S.val then (1 : ℝ) else 0) -
             (basisDist A hA (.imagPair ℓ0) S).toReal * (if i ∈ S.val then (1 : ℝ) else 0)) / 2 :=
          fun _ => by ring
        simp_rw [hlin, ← Finset.sum_div, Finset.sum_sub_distrib,
          basisDist_one_mode_marginal hA (.imagPair ℓ0),
          basisUnitary_imagPair, imagBeamsplitterUnitary_coe]
        exact imagBeamsplitter_paired_diff hHerm ℓ0 hlt' hmatch
      rw [hexp]
      simp only [errImagMat, Matrix.of_apply, hij, hlt, ↓reduceDIte, ↓reduceIte, empOcc_eq,
        ← hℓ_eq, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum]
      have hreal :
          (N : ℝ) * (((∑ t : Fin N, if j ∈ (ω (.imagPair ℓ0, t)).val then (1 : ℝ) else 0) / ↑N -
            (∑ t : Fin N, if i ∈ (ω (.imagPair ℓ0, t)).val then (1 : ℝ) else 0) / ↑N) / 2 -
            ((A * Aᴴ) j i).im) =
          (∑ t : Fin N, ((if j ∈ (ω (.imagPair ℓ0, t)).val then (1 : ℝ) else 0) -
            (if i ∈ (ω (.imagPair ℓ0, t)).val then (1 : ℝ) else 0)) / 2) -
            (N : ℝ) * ((A * Aᴴ) j i).im := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib]
        field_simp [hN0]
      calc ((N : ℝ) : ℂ) * -(_ * Complex.I)
          = -((((N : ℝ) * (((∑ t : Fin N,
              if j ∈ (ω (.imagPair ℓ0, t)).val then (1 : ℝ) else 0) / ↑N -
              (∑ t : Fin N, if i ∈ (ω (.imagPair ℓ0, t)).val then (1 : ℝ) else 0) / ↑N) / 2 -
              ((A * Aᴴ) j i).im) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        _ = _ := by rw [hreal]; push_cast; ring

/-! ### Concentration bounds for diagonal, real off-diagonal, and imaginary off-diagonal errors -/

private theorem errDiagMat_tail_bound {m n N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin m) (Fin n) ℂ} (hA : IsColOrthonormal A) {t0 : ℝ} (ht0 : 0 ≤ t0) :
    ((fermionExperimentPMF A hA N).toOuterMeasure
      {ω | t0 < Matrix.OrderedSVD.spectralOpNorm (errDiagMat A N ω)}).toReal ≤
      2 * (m : ℝ) * Real.exp (-2 * (N : ℝ) * t0 ^ 2) := by
  have hsub :
      {ω | t0 < Matrix.OrderedSVD.spectralOpNorm (errDiagMat A N ω)} ⊆
        ⋃ i : Fin m, {ω | (N : ℝ) * t0 ≤
          |(∑ t : Fin N, if i ∈ (ω (.std, t)).val then (1 : ℝ) else 0) -
            (N : ℝ) * ((A * Aᴴ) i i).re|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    by_contra hnot
    push Not at hnot
    have hdiag_le : Matrix.OrderedSVD.spectralOpNorm (errDiagMat A N ω) ≤ t0 := by
      rw [Matrix.OrderedSVD.spectralOpNorm_eq_opNorm_toEuclideanLin]
      refine ContinuousLinearMap.opNorm_le_bound _ ht0 fun x => ?_
      have hsq : ‖Matrix.toEuclideanLin (errDiagMat A N ω) x‖ ^ 2 ≤ (t0 * ‖x‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hxi : (Matrix.toEuclideanLin (errDiagMat A N ω) x).ofLp i =
            ((empOcc m n N ω .std i - ((A * Aᴴ) i i).re : ℝ) : ℂ) * x.ofLp i := by
          rw [toEuclideanLin_ofLp]
          simp [errDiagMat, Matrix.diagonal_apply]
        rw [hxi, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
        have hi_lt : |empOcc m n N ω .std i - ((A * Aᴴ) i i).re| ≤ t0 := by
          have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
          have hi := hnot i
          rw [empOcc_eq]
          have hdiv :
              |(∑ t : Fin N, if i ∈ (ω (.std, t)).val then (1 : ℝ) else 0) / (N : ℝ) -
                  ((A * Aᴴ) i i).re| =
                |(∑ t : Fin N, if i ∈ (ω (.std, t)).val then (1 : ℝ) else 0) -
                  (N : ℝ) * ((A * Aᴴ) i i).re| / (N : ℝ) := by
            rw [show (∑ t : Fin N, if i ∈ (ω (.std, t)).val then (1 : ℝ) else 0) / (N : ℝ) -
                ((A * Aᴴ) i i).re =
              ((∑ t : Fin N, if i ∈ (ω (.std, t)).val then (1 : ℝ) else 0) -
                (N : ℝ) * ((A * Aᴴ) i i).re) / (N : ℝ) by field_simp [hN_pos.ne'],
              abs_div, abs_of_pos hN_pos]
          rw [hdiv, div_le_iff₀ hN_pos]
          linarith
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) hi_lt 2) (sq_nonneg _)
      have hrhs_nn : 0 ≤ t0 * ‖x‖ := mul_nonneg ht0 (norm_nonneg x)
      change ‖Matrix.toEuclideanLin (errDiagMat A N ω) x‖ ≤ _
      nlinarith [norm_nonneg (Matrix.toEuclideanLin (errDiagMat A N ω) x)]
    linarith
  have hunion :
      ((fermionExperimentPMF A hA N).toOuterMeasure
        {ω | t0 < Matrix.OrderedSVD.spectralOpNorm (errDiagMat A N ω)}).toReal ≤
        ∑ i : Fin m, ((fermionExperimentPMF A hA N).toOuterMeasure
          {ω | (N : ℝ) * t0 ≤
            |(∑ t : Fin N, if i ∈ (ω (.std, t)).val then (1 : ℝ) else 0) -
              (N : ℝ) * ((A * Aᴴ) i i).re|}).toReal := by
    have h1 :
        (fermionExperimentPMF A hA N).toOuterMeasure
          {ω | t0 < Matrix.OrderedSVD.spectralOpNorm (errDiagMat A N ω)} ≤
          ∑ i : Fin m, (fermionExperimentPMF A hA N).toOuterMeasure
            {ω | (N : ℝ) * t0 ≤
              |(∑ t : Fin N, if i ∈ (ω (.std, t)).val then (1 : ℝ) else 0) -
                (N : ℝ) * ((A * Aᴴ) i i).re|} :=
      (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_iUnion_fintype_le _ _)
    have hfin : ∀ i : Fin m, (fermionExperimentPMF A hA N).toOuterMeasure
        {ω | (N : ℝ) * t0 ≤
          |(∑ t : Fin N, if i ∈ (ω (.std, t)).val then (1 : ℝ) else 0) -
            (N : ℝ) * ((A * Aᴴ) i i).re|} ≠ ⊤ := fun _ =>
      Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
    have h2 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ => hfin i) h1
    rwa [ENNReal.toReal_sum (fun i _ => hfin i)] at h2
  have hcoord : ∀ i : Fin m,
      ((fermionExperimentPMF A hA N).toOuterMeasure
        {ω | (N : ℝ) * t0 ≤
          |(∑ t : Fin N, if i ∈ (ω (.std, t)).val then (1 : ℝ) else 0) -
            (N : ℝ) * ((A * Aᴴ) i i).re|}).toReal ≤
        2 * Real.exp (-2 * (N : ℝ) * t0 ^ 2) := by
    intro i
    let f : (BasisIdx m × Fin N → FermionConfig m n) → ℝ :=
      fun ω => ∑ t : Fin N, if i ∈ (ω (.std, t)).val then (1 : ℝ) else 0
    let c : BasisIdx m × Fin N → ℝ := fun idx => if idx.1 = .std then 1 else 0
    have hbd : Cslib.Probability.HasBoundedDifferences f c := by
      intro ω ⟨b', t'⟩ S
      by_cases hb : b' = .std
      · subst hb
        have hdiff : f (Function.update ω (.std, t') S) - f ω =
            (if i ∈ S.val then (1 : ℝ) else 0) - (if i ∈ (ω (.std, t')).val then 1 else 0) := by
          dsimp only [f]
          rw [← Finset.sum_sub_distrib]
          refine (Finset.sum_eq_single t' (fun t _ ht => ?_)
            (fun h => (h (Finset.mem_univ _)).elim)).trans ?_
          · have hne : (@BasisIdx.std m, t) ≠ (@BasisIdx.std m, t') :=
              fun h => ht (Prod.mk.inj h).2
            simp [Function.update_of_ne hne]
          · simp
        rw [hdiff]
        dsimp only [c]
        simp only [↓reduceIte]
        split_ifs <;> norm_num
      · have hsame : f (Function.update ω (b', t') S) = f ω := by
          dsimp only [f]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hne : (@BasisIdx.std m, t) ≠ (b', t') := fun h => hb (Prod.mk.inj h).1.symm
          simp [Function.update_of_ne hne]
        rw [hsame, sub_self, abs_zero]
        dsimp only [c]
        simp [hb]
    have hmean :
        ∑ ω, (fermionExperimentPMF A hA N ω).toReal * f ω =
          (N : ℝ) * ((A * Aᴴ) i i).re := by
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have h1 := expect_empOcc_std hN hA i
      have h2 : ∑ ω, (fermionExperimentPMF A hA N ω).toReal * f ω =
          (N : ℝ) * ∑ ω, (fermionExperimentPMF A hA N ω).toReal * empOcc m n N ω .std i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        simp only [f, empOcc_eq]
        field_simp [ne_of_gt hN_pos]
      rw [h2, h1]
    have hcsq : ∑ idx : BasisIdx m × Fin N, c idx ^ 2 = (N : ℝ) := by
      rw [Fintype.sum_prod_type]
      simp [c]
    have hmc := hbd.pi_abs_sub_mean_ge
      (fun idx : BasisIdx m × Fin N => basisDist A hA idx.1) (ε := (N : ℝ) * t0)
      (mul_nonneg (Nat.cast_nonneg N) ht0)
    rw [← fermionExperimentPMF_eq] at hmc
    rw [hmean, hcsq] at hmc
    refine hmc.trans_eq (congrArg (fun x => 2 * Real.exp x) ?_)
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
    field_simp [hN0]
  calc _ ≤ ∑ _i : Fin m, (2 * Real.exp (-2 * (N : ℝ) * t0 ^ 2)) :=
        hunion.trans (Finset.sum_le_sum fun i _ => hcoord i)
    _ = 2 * (m : ℝ) * Real.exp (-2 * (N : ℝ) * t0 ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private theorem errRealMat_point_tail {m n N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin m) (Fin n) ℂ} (hA : IsColOrthonormal A)
    {u : EuclideanSpace ℂ (Fin m)} (hu : ‖u‖ ≤ 1)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ2 : τ ≤ 2) :
    ((fermionExperimentPMF A hA N).toOuterMeasure
      {ω | τ ≤ |(inner ℂ u (Matrix.toEuclideanLin (errRealMat A N ω) u)).re|}).toReal ≤
      2 * Real.exp (-(N : ℝ) * τ ^ 2 / 4) := by
  let q (ℓ : Fin (matchingCount m)) (S : FermionConfig m n) : ℝ :=
    ∑ a : Fin m, roundRealWeight m ℓ u a * (if a ∈ S.val then (1 : ℝ) else 0)
  let μ (ℓ : Fin (matchingCount m)) : ℝ :=
    ∑ S : FermionConfig m n, (basisDist A hA (.realPair ℓ) S).toReal * q ℓ S
  let Y : BasisIdx m × Fin N → FermionConfig m n → ℝ := fun idx S =>
    match idx.1 with
    | .realPair ℓ => q ℓ S - μ ℓ
    | _ => 0
  have hsum1 : ∀ ℓ, ∑ S : FermionConfig m n, (basisDist A hA (.realPair ℓ) S).toReal = 1 := by
    intro ℓ
    have hts := (basisDist A hA (.realPair ℓ)).tsum_coe
    rw [tsum_fintype] at hts
    have h1 := congrArg ENNReal.toReal hts
    rwa [ENNReal.toReal_sum (fun a _ => (basisDist A hA (.realPair ℓ)).apply_ne_top a),
      ENNReal.toReal_one] at h1
  have hmean : ∀ idx, ∑ S, (basisDist A hA idx.1 S).toReal * Y idx S = 0 := by
    intro ⟨b, t⟩
    cases b with
    | std => simp [Y]
    | imagPair _ => simp [Y]
    | realPair ℓ =>
        simp only [Y, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1 ℓ, one_mul]
        exact sub_self _
  have hbdd : ∀ idx S, |Y idx S| ≤ 1 := by
    intro ⟨b, t⟩ S
    cases b with
    | std => simp [Y]
    | imagPair _ => simp [Y]
    | realPair ℓ =>
        simp only [Y]
        have hq := abs_roundRealQuad_le_half ℓ hu S
        have hμ : |μ ℓ| ≤ 1 / 2 := by
          calc |μ ℓ|
              ≤ ∑ S', |(basisDist A hA (.realPair ℓ) S').toReal * q ℓ S'| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ S', (basisDist A hA (.realPair ℓ) S').toReal * (1 / 2) := by
                refine Finset.sum_le_sum fun S' _ => ?_
                rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                exact mul_le_mul_of_nonneg_left (abs_roundRealQuad_le_half ℓ hu S')
                  ENNReal.toReal_nonneg
            _ = 1 / 2 := by rw [← Finset.sum_mul, hsum1 ℓ, one_mul]
        calc |q ℓ S - μ ℓ| ≤ |q ℓ S| + |μ ℓ| := abs_sub _ _
          _ ≤ 1 / 2 + 1 / 2 := add_le_add hq hμ
          _ = 1 := by norm_num
  have hvar_round : ∀ ℓ : Fin (matchingCount m),
      ∑ S : FermionConfig m n, (basisDist A hA (.realPair ℓ) S).toReal * (q ℓ S - μ ℓ) ^ 2 ≤
        ∑ a : Fin m, roundRealWeight m ℓ u a ^ 2 := by
    intro ℓ
    let Aℓ := (basisUnitary m (.realPair ℓ) : Matrix (Fin m) (Fin m) ℂ) * A
    have hAℓ : IsColOrthonormal Aℓ := hA.unitary_mul (basisUnitary m (.realPair ℓ))
    have hμ_eq : μ ℓ = ∑ a : Fin m, roundRealWeight m ℓ u a * ((Aℓ * Aℓᴴ) a a).re := by
      dsimp only [μ, q]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 := fermionDist_one_mode_marginal hAℓ a
      calc ∑ S, (basisDist A hA (.realPair ℓ) S).toReal *
            (roundRealWeight m ℓ u a * if a ∈ S.val then (1 : ℝ) else 0)
          = roundRealWeight m ℓ u a * ∑ S, (fermionDist Aℓ hAℓ S).toReal *
              (if a ∈ S.val then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => by rw [basisDist_eq]; ring
        _ = roundRealWeight m ℓ u a * ((Aℓ * Aℓᴴ) a a).re := by rw [h1]
    have hv := fermionDist_linear_var_le hAℓ (roundRealWeight m ℓ u)
    dsimp only at hv
    rw [← hμ_eq] at hv
    simp_rw [basisDist_eq]
    refine hv.trans (Finset.sum_le_sum fun a _ => ?_)
    have hdiag := (hAℓ.kernel_diag_mem_Icc a).2.2
    nlinarith [sq_nonneg (roundRealWeight m ℓ u a)]
  have hvar : ∑ idx : BasisIdx m × Fin N,
      ∑ S : FermionConfig m n, (basisDist A hA idx.1 S).toReal * Y idx S ^ 2 ≤ (N : ℝ) := by
    rw [Fintype.sum_prod_type_right]
    calc ∑ t : Fin N, ∑ b : BasisIdx m, ∑ S, (basisDist A hA b S).toReal * Y (b, t) S ^ 2
        = ∑ _t : Fin N, ∑ ℓ : Fin (matchingCount m),
            ∑ S, (basisDist A hA (.realPair ℓ) S).toReal * (q ℓ S - μ ℓ) ^ 2 := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Fintype.sum_equiv (localBasisIdxEquiv m) _
            (fun x => ∑ S, (basisDist A hA ((localBasisIdxEquiv m).symm x) S).toReal *
              Y ((localBasisIdxEquiv m).symm x, t) S ^ 2)
            (fun b => by simp)]
          simp [localBasisIdxEquiv, Y]
      _ ≤ ∑ _t : Fin N, ∑ ℓ : Fin (matchingCount m), ∑ a : Fin m, roundRealWeight m ℓ u a ^ 2 :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun ℓ _ => hvar_round ℓ
      _ ≤ ∑ _t : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => sum_roundRealWeight_sq_le hu
      _ = (N : ℝ) := by simp
  have hevent_eq :
      {ω | τ ≤ |(inner ℂ u (Matrix.toEuclideanLin (errRealMat A N ω) u)).re|} =
        {ω | (N : ℝ) * τ ≤ |∑ idx : BasisIdx m × Fin N, Y idx (ω idx)|} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsum_eq :
        ∑ idx : BasisIdx m × Fin N, Y idx (ω idx) =
          (N : ℝ) * (inner ℂ u (Matrix.toEuclideanLin (errRealMat A N ω) u)).re := by
      have hL := congrArg (fun M => (inner ℂ u (Matrix.toEuclideanLin M u)).re)
        (errRealMat_eq_avg_roundRealMat hN hA ω)
      have hlhs :
          (inner ℂ u (Matrix.toEuclideanLin (((N : ℝ) : ℂ) • errRealMat A N ω) u)).re =
            (N : ℝ) * (inner ℂ u (Matrix.toEuclideanLin (errRealMat A N ω) u)).re := by
        rw [map_smul, LinearMap.smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      rw [hlhs] at hL
      have hrhs :
          (inner ℂ u (Matrix.toEuclideanLin (∑ t : Fin N, ∑ ℓ : Fin (matchingCount m),
            (roundRealMat m n ℓ (ω (.realPair ℓ, t)) -
              ∑ S : FermionConfig m n,
                ((basisDist A hA (.realPair ℓ) S).toReal : ℂ) • roundRealMat m n ℓ S)) u)).re =
            ∑ t : Fin N, ∑ ℓ : Fin (matchingCount m), (q ℓ (ω (.realPair ℓ, t)) - μ ℓ) := by
        simp only [map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum,
          map_sub, LinearMap.sub_apply, inner_sub_right, Complex.sub_re]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun ℓ _ => ?_
        rw [inner_roundRealMat_re]
        congr 1
        refine Finset.sum_congr rfl fun S _ => ?_
        simp only [map_smul, LinearMap.smul_apply, inner_smul_right, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, inner_roundRealMat_re]
        rfl
      rw [hrhs] at hL
      rw [Fintype.sum_prod_type_right]
      calc ∑ t : Fin N, ∑ b : BasisIdx m, Y (b, t) (ω (b, t))
          = ∑ t : Fin N, ∑ ℓ : Fin (matchingCount m), (q ℓ (ω (.realPair ℓ, t)) - μ ℓ) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Fintype.sum_equiv (localBasisIdxEquiv m) _
              (fun x => Y ((localBasisIdxEquiv m).symm x, t) (ω ((localBasisIdxEquiv m).symm x, t)))
              (fun b => by simp)]
            simp [localBasisIdxEquiv, Y]
        _ = (N : ℝ) * (inner ℂ u (Matrix.toEuclideanLin (errRealMat A N ω) u)).re := hL.symm
    rw [hsum_eq, abs_mul, abs_of_pos hN_pos, mul_le_mul_iff_right₀ hN_pos]
  rw [hevent_eq, fermionExperimentPMF_eq]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hbern := pmf_pi_bernstein (fun idx : BasisIdx m × Fin N => basisDist A hA idx.1) Y
    hmean hbdd hN_pos hvar (mul_nonneg hN_pos.le hτ0) (by nlinarith)
  refine hbern.trans_eq (congrArg (fun x => 2 * Real.exp x) ?_)
  field_simp [ne_of_gt hN_pos]

private theorem errImagMat_point_tail {m n N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin m) (Fin n) ℂ} (hA : IsColOrthonormal A)
    {u : EuclideanSpace ℂ (Fin m)} (hu : ‖u‖ ≤ 1)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ2 : τ ≤ 2) :
    ((fermionExperimentPMF A hA N).toOuterMeasure
      {ω | τ ≤ |(inner ℂ u (Matrix.toEuclideanLin (errImagMat A N ω) u)).re|}).toReal ≤
      2 * Real.exp (-(N : ℝ) * τ ^ 2 / 4) := by
  let q (ℓ : Fin (matchingCount m)) (S : FermionConfig m n) : ℝ :=
    ∑ a : Fin m, roundImagWeight m ℓ u a * (if a ∈ S.val then (1 : ℝ) else 0)
  let μ (ℓ : Fin (matchingCount m)) : ℝ :=
    ∑ S : FermionConfig m n, (basisDist A hA (.imagPair ℓ) S).toReal * q ℓ S
  let Y : BasisIdx m × Fin N → FermionConfig m n → ℝ := fun idx S =>
    match idx.1 with
    | .imagPair ℓ => q ℓ S - μ ℓ
    | _ => 0
  have hsum1 : ∀ ℓ, ∑ S : FermionConfig m n, (basisDist A hA (.imagPair ℓ) S).toReal = 1 := by
    intro ℓ
    have hts := (basisDist A hA (.imagPair ℓ)).tsum_coe
    rw [tsum_fintype] at hts
    have h1 := congrArg ENNReal.toReal hts
    rwa [ENNReal.toReal_sum (fun a _ => (basisDist A hA (.imagPair ℓ)).apply_ne_top a),
      ENNReal.toReal_one] at h1
  have hmean : ∀ idx, ∑ S, (basisDist A hA idx.1 S).toReal * Y idx S = 0 := by
    intro ⟨b, t⟩
    cases b with
    | std => simp [Y]
    | realPair _ => simp [Y]
    | imagPair ℓ =>
        simp only [Y, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1 ℓ, one_mul]
        exact sub_self _
  have hbdd : ∀ idx S, |Y idx S| ≤ 1 := by
    intro ⟨b, t⟩ S
    cases b with
    | std => simp [Y]
    | realPair _ => simp [Y]
    | imagPair ℓ =>
        simp only [Y]
        have hq := abs_roundImagQuad_le_half ℓ hu S
        have hμ : |μ ℓ| ≤ 1 / 2 := by
          calc |μ ℓ|
              ≤ ∑ S', |(basisDist A hA (.imagPair ℓ) S').toReal * q ℓ S'| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ S', (basisDist A hA (.imagPair ℓ) S').toReal * (1 / 2) := by
                refine Finset.sum_le_sum fun S' _ => ?_
                rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                exact mul_le_mul_of_nonneg_left (abs_roundImagQuad_le_half ℓ hu S')
                  ENNReal.toReal_nonneg
            _ = 1 / 2 := by rw [← Finset.sum_mul, hsum1 ℓ, one_mul]
        calc |q ℓ S - μ ℓ| ≤ |q ℓ S| + |μ ℓ| := abs_sub _ _
          _ ≤ 1 / 2 + 1 / 2 := add_le_add hq hμ
          _ = 1 := by norm_num
  have hvar_round : ∀ ℓ : Fin (matchingCount m),
      ∑ S : FermionConfig m n, (basisDist A hA (.imagPair ℓ) S).toReal * (q ℓ S - μ ℓ) ^ 2 ≤
        ∑ a : Fin m, roundImagWeight m ℓ u a ^ 2 := by
    intro ℓ
    let Aℓ := (basisUnitary m (.imagPair ℓ) : Matrix (Fin m) (Fin m) ℂ) * A
    have hAℓ : IsColOrthonormal Aℓ := hA.unitary_mul (basisUnitary m (.imagPair ℓ))
    have hμ_eq : μ ℓ = ∑ a : Fin m, roundImagWeight m ℓ u a * ((Aℓ * Aℓᴴ) a a).re := by
      dsimp only [μ, q]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 := fermionDist_one_mode_marginal hAℓ a
      calc ∑ S, (basisDist A hA (.imagPair ℓ) S).toReal *
            (roundImagWeight m ℓ u a * if a ∈ S.val then (1 : ℝ) else 0)
          = roundImagWeight m ℓ u a * ∑ S, (fermionDist Aℓ hAℓ S).toReal *
              (if a ∈ S.val then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => by rw [basisDist_eq]; ring
        _ = roundImagWeight m ℓ u a * ((Aℓ * Aℓᴴ) a a).re := by rw [h1]
    have hv := fermionDist_linear_var_le hAℓ (roundImagWeight m ℓ u)
    dsimp only at hv
    rw [← hμ_eq] at hv
    simp_rw [basisDist_eq]
    refine hv.trans (Finset.sum_le_sum fun a _ => ?_)
    have hdiag := (hAℓ.kernel_diag_mem_Icc a).2.2
    nlinarith [sq_nonneg (roundImagWeight m ℓ u a)]
  have hvar : ∑ idx : BasisIdx m × Fin N,
      ∑ S : FermionConfig m n, (basisDist A hA idx.1 S).toReal * Y idx S ^ 2 ≤ (N : ℝ) := by
    rw [Fintype.sum_prod_type_right]
    calc ∑ t : Fin N, ∑ b : BasisIdx m, ∑ S, (basisDist A hA b S).toReal * Y (b, t) S ^ 2
        = ∑ _t : Fin N, ∑ ℓ : Fin (matchingCount m),
            ∑ S, (basisDist A hA (.imagPair ℓ) S).toReal * (q ℓ S - μ ℓ) ^ 2 := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Fintype.sum_equiv (localBasisIdxEquiv m) _
            (fun x => ∑ S, (basisDist A hA ((localBasisIdxEquiv m).symm x) S).toReal *
              Y ((localBasisIdxEquiv m).symm x, t) S ^ 2)
            (fun b => by simp)]
          simp [localBasisIdxEquiv, Y]
      _ ≤ ∑ _t : Fin N, ∑ ℓ : Fin (matchingCount m), ∑ a : Fin m, roundImagWeight m ℓ u a ^ 2 :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun ℓ _ => hvar_round ℓ
      _ ≤ ∑ _t : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => sum_roundImagWeight_sq_le hu
      _ = (N : ℝ) := by simp
  have hevent_eq :
      {ω | τ ≤ |(inner ℂ u (Matrix.toEuclideanLin (errImagMat A N ω) u)).re|} =
        {ω | (N : ℝ) * τ ≤ |∑ idx : BasisIdx m × Fin N, Y idx (ω idx)|} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsum_eq :
        ∑ idx : BasisIdx m × Fin N, Y idx (ω idx) =
          (N : ℝ) * (inner ℂ u (Matrix.toEuclideanLin (errImagMat A N ω) u)).re := by
      have hL := congrArg (fun M => (inner ℂ u (Matrix.toEuclideanLin M u)).re)
        (errImagMat_eq_avg_roundImagMat hN hA ω)
      have hlhs :
          (inner ℂ u (Matrix.toEuclideanLin (((N : ℝ) : ℂ) • errImagMat A N ω) u)).re =
            (N : ℝ) * (inner ℂ u (Matrix.toEuclideanLin (errImagMat A N ω) u)).re := by
        rw [map_smul, LinearMap.smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      rw [hlhs] at hL
      have hrhs :
          (inner ℂ u (Matrix.toEuclideanLin (∑ t : Fin N, ∑ ℓ : Fin (matchingCount m),
            (roundImagMat m n ℓ (ω (.imagPair ℓ, t)) -
              ∑ S : FermionConfig m n,
                ((basisDist A hA (.imagPair ℓ) S).toReal : ℂ) • roundImagMat m n ℓ S)) u)).re =
            ∑ t : Fin N, ∑ ℓ : Fin (matchingCount m), (q ℓ (ω (.imagPair ℓ, t)) - μ ℓ) := by
        simp only [map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum,
          map_sub, LinearMap.sub_apply, inner_sub_right, Complex.sub_re]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun ℓ _ => ?_
        rw [inner_roundImagMat_re]
        congr 1
        refine Finset.sum_congr rfl fun S _ => ?_
        simp only [map_smul, LinearMap.smul_apply, inner_smul_right, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, inner_roundImagMat_re]
        rfl
      rw [hrhs] at hL
      rw [Fintype.sum_prod_type_right]
      calc ∑ t : Fin N, ∑ b : BasisIdx m, Y (b, t) (ω (b, t))
          = ∑ t : Fin N, ∑ ℓ : Fin (matchingCount m), (q ℓ (ω (.imagPair ℓ, t)) - μ ℓ) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Fintype.sum_equiv (localBasisIdxEquiv m) _
              (fun x => Y ((localBasisIdxEquiv m).symm x, t) (ω ((localBasisIdxEquiv m).symm x, t)))
              (fun b => by simp)]
            simp [localBasisIdxEquiv, Y]
        _ = (N : ℝ) * (inner ℂ u (Matrix.toEuclideanLin (errImagMat A N ω) u)).re := hL.symm
    rw [hsum_eq, abs_mul, abs_of_pos hN_pos, mul_le_mul_iff_right₀ hN_pos]
  rw [hevent_eq, fermionExperimentPMF_eq]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hbern := pmf_pi_bernstein (fun idx : BasisIdx m × Fin N => basisDist A hA idx.1) Y
    hmean hbdd hN_pos hvar (mul_nonneg hN_pos.le hτ0) (by nlinarith)
  refine hbern.trans_eq (congrArg (fun x => 2 * Real.exp x) ?_)
  field_simp [ne_of_gt hN_pos]

private theorem errRealMat_tail_bound {m n N : ℕ} (hm : 0 < m) (hN : 0 < N)
    {A : Matrix (Fin m) (Fin n) ℂ} (hA : IsColOrthonormal A)
    {t0 : ℝ} (ht0 : 0 ≤ t0) (ht0_le : t0 ≤ 4) :
    ((fermionExperimentPMF A hA N).toOuterMeasure
      {ω | t0 < Matrix.OrderedSVD.spectralOpNorm (errRealMat A N ω)}).toReal ≤
      2 * (81 : ℝ) ^ m * Real.exp (-(N : ℝ) * t0 ^ 2 / 16) := by
  obtain ⟨T, hT_card, hT_ball, hT_cov⟩ := exists_quarter_net_complex_ball m
  have hsub :
      {ω | t0 < Matrix.OrderedSVD.spectralOpNorm (errRealMat A N ω)} ⊆
        ⋃ y ∈ T, {ω | t0 / 2 ≤ |(inner ℂ y (Matrix.toEuclideanLin (errRealMat A N ω) y)).re|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    obtain ⟨y, hyT, hle⟩ := hermitian_spectralOpNorm_le_two_mul_net hm
      (errRealMat_isHermitian A ω) hT_ball hT_cov
    exact ⟨y, hyT, by linarith⟩
  have hunion :
      ((fermionExperimentPMF A hA N).toOuterMeasure
        {ω | t0 < Matrix.OrderedSVD.spectralOpNorm (errRealMat A N ω)}).toReal ≤
        ∑ y ∈ T, ((fermionExperimentPMF A hA N).toOuterMeasure
          {ω | t0 / 2 ≤ |(inner ℂ y (Matrix.toEuclideanLin (errRealMat A N ω) y)).re|}).toReal := by
    have h1 :
        (fermionExperimentPMF A hA N).toOuterMeasure
          {ω | t0 < Matrix.OrderedSVD.spectralOpNorm (errRealMat A N ω)} ≤
          ∑ y ∈ T, (fermionExperimentPMF A hA N).toOuterMeasure
            {ω | t0 / 2 ≤ |(inner ℂ y (Matrix.toEuclideanLin (errRealMat A N ω) y)).re|} :=
      (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_biUnion_finset_le _ _)
    have hfin : ∀ y ∈ T, (fermionExperimentPMF A hA N).toOuterMeasure
        {ω | t0 / 2 ≤ |(inner ℂ y (Matrix.toEuclideanLin (errRealMat A N ω) y)).re|} ≠ ⊤ :=
      fun _ _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
    have h2 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) h1
    rwa [ENNReal.toReal_sum hfin] at h2
  calc _ ≤ ∑ y ∈ T, (2 * Real.exp (-(N : ℝ) * (t0 / 2) ^ 2 / 4)) :=
        hunion.trans (Finset.sum_le_sum fun y hy =>
          errRealMat_point_tail hN hA (hT_ball y hy) (by linarith) (by linarith))
    _ = (T.card : ℝ) * (2 * Real.exp (-(N : ℝ) * t0 ^ 2 / 16)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        congr 3; ring
    _ ≤ (81 : ℝ) ^ m * (2 * Real.exp (-(N : ℝ) * t0 ^ 2 / 16)) :=
        mul_le_mul_of_nonneg_right hT_card (by positivity)
    _ = 2 * (81 : ℝ) ^ m * Real.exp (-(N : ℝ) * t0 ^ 2 / 16) := by ring

private theorem errImagMat_tail_bound {m n N : ℕ} (hm : 0 < m) (hN : 0 < N)
    {A : Matrix (Fin m) (Fin n) ℂ} (hA : IsColOrthonormal A)
    {t0 : ℝ} (ht0 : 0 ≤ t0) (ht0_le : t0 ≤ 4) :
    ((fermionExperimentPMF A hA N).toOuterMeasure
      {ω | t0 < Matrix.OrderedSVD.spectralOpNorm (errImagMat A N ω)}).toReal ≤
      2 * (81 : ℝ) ^ m * Real.exp (-(N : ℝ) * t0 ^ 2 / 16) := by
  obtain ⟨T, hT_card, hT_ball, hT_cov⟩ := exists_quarter_net_complex_ball m
  have hsub :
      {ω | t0 < Matrix.OrderedSVD.spectralOpNorm (errImagMat A N ω)} ⊆
        ⋃ y ∈ T, {ω | t0 / 2 ≤ |(inner ℂ y (Matrix.toEuclideanLin (errImagMat A N ω) y)).re|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    obtain ⟨y, hyT, hle⟩ := hermitian_spectralOpNorm_le_two_mul_net hm
      (errImagMat_isHermitian A ω) hT_ball hT_cov
    exact ⟨y, hyT, by linarith⟩
  have hunion :
      ((fermionExperimentPMF A hA N).toOuterMeasure
        {ω | t0 < Matrix.OrderedSVD.spectralOpNorm (errImagMat A N ω)}).toReal ≤
        ∑ y ∈ T, ((fermionExperimentPMF A hA N).toOuterMeasure
          {ω | t0 / 2 ≤ |(inner ℂ y (Matrix.toEuclideanLin (errImagMat A N ω) y)).re|}).toReal := by
    have h1 :
        (fermionExperimentPMF A hA N).toOuterMeasure
          {ω | t0 < Matrix.OrderedSVD.spectralOpNorm (errImagMat A N ω)} ≤
          ∑ y ∈ T, (fermionExperimentPMF A hA N).toOuterMeasure
            {ω | t0 / 2 ≤ |(inner ℂ y (Matrix.toEuclideanLin (errImagMat A N ω) y)).re|} :=
      (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_biUnion_finset_le _ _)
    have hfin : ∀ y ∈ T, (fermionExperimentPMF A hA N).toOuterMeasure
        {ω | t0 / 2 ≤ |(inner ℂ y (Matrix.toEuclideanLin (errImagMat A N ω) y)).re|} ≠ ⊤ :=
      fun _ _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
    have h2 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) h1
    rwa [ENNReal.toReal_sum hfin] at h2
  calc _ ≤ ∑ y ∈ T, (2 * Real.exp (-(N : ℝ) * (t0 / 2) ^ 2 / 4)) :=
        hunion.trans (Finset.sum_le_sum fun y hy =>
          errImagMat_point_tail hN hA (hT_ball y hy) (by linarith) (by linarith))
    _ = (T.card : ℝ) * (2 * Real.exp (-(N : ℝ) * t0 ^ 2 / 16)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        congr 3; ring
    _ ≤ (81 : ℝ) ^ m * (2 * Real.exp (-(N : ℝ) * t0 ^ 2 / 16)) :=
        mul_le_mul_of_nonneg_right hT_card (by positivity)
    _ = 2 * (81 : ℝ) ^ m * Real.exp (-(N : ℝ) * t0 ^ 2 / 16) := by ring

/-! ### Probabilistic Theorem 3.7 and Headline Theorem 1.1 (`main_result`) -/

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
    have hinv : (Real.exp (1 / 2))⁻¹ = Real.exp (-1 / 2) := by
      rw [← Real.exp_neg]; ring_nf
    rw [← hinv] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h2

private theorem dist_fermionDistOfKernel_le_two_mul_spectralOpNorm {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℂ} (hA : IsColOrthonormal A)
    {Khat : Matrix (Fin m) (Fin m) ℂ} (hKhat : IsFermionKernel m n Khat) :
    dist (fermionDistOfKernel Khat hKhat) (fermionDist A hA) ≤
      2 * (n : ℝ) * Matrix.OrderedSVD.spectralOpNorm (Khat - A * Aᴴ) := by
  obtain ⟨Ahat, hAhat, hEq⟩ := hKhat.exists_factorization
  rw [fermionDistOfKernel_eq hKhat hAhat hEq, hEq]
  exact dist_fermionDist_le_two_mul_spectralOpNorm hA hAhat

/-- Probabilistic Theorem 3.7 (`main.tex:717, 942–951`): with `N = copiesPerBasisForGamma γ δ`
copies per measurement basis (`O(m log(1/δ) / γ²)` total copies across `≤ 2 m + 1` bases), the
spectrally projected kernel estimate `learnedKernel m n N ω` satisfies
`d_TV(𝒟_{K̂}, 𝒟_K) ≤ 2 n √m γ` with probability at least `1 - δ`. -/
theorem theorem_3_7_probabilistic {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) {γ δ : ℝ} (hγ : 0 < γ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let N := copiesPerBasisForGamma γ δ
    (fermionExperimentPMF A hA N).toOuterMeasure
      {ω | 2 * (n : ℝ) * Real.sqrt (m : ℝ) * γ <
        dist (fermionDistOfKernel (learnedKernel m n N ω)
          (isFermionKernel_learnedKernel hA.le_rows N ω)) (fermionDist A hA)} ≤
      ENNReal.ofReal δ := by
  intro N
  by_cases hn0 : n = 0
  · subst hn0
    have hempty :
        {ω | 2 * ((0 : ℕ) : ℝ) * Real.sqrt (m : ℝ) * γ <
          dist (fermionDistOfKernel (learnedKernel m 0 N ω)
            (isFermionKernel_learnedKernel hA.le_rows N ω)) (fermionDist A hA)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hcard : Fintype.card (FermionConfig m 0) = 1 := by
        rw [card_fermionConfig, Nat.choose_zero_right]
      have : Subsingleton (FermionConfig m 0) := Fintype.card_le_one_iff_subsingleton.mp hcard.le
      have heq : fermionDistOfKernel (learnedKernel m 0 N ω)
          (isFermionKernel_learnedKernel hA.le_rows N ω) = fermionDist A hA := by
        ext S
        have h1 := (fermionDistOfKernel (learnedKernel m 0 N ω)
          (isFermionKernel_learnedKernel hA.le_rows N ω)).tsum_coe
        have h2 := (fermionDist A hA).tsum_coe
        rw [tsum_fintype, Fintype.sum_subsingleton _ S] at h1 h2
        exact h1.trans h2.symm
      rw [heq, dist_self]
      norm_num
    rw [hempty, MeasureTheory.measure_empty]
    exact bot_le
  by_cases htriv : 1 ≤ 2 * (n : ℝ) * Real.sqrt (m : ℝ) * γ
  · have hempty :
        {ω | 2 * (n : ℝ) * Real.sqrt (m : ℝ) * γ <
          dist (fermionDistOfKernel (learnedKernel m n N ω)
            (isFermionKernel_learnedKernel hA.le_rows N ω)) (fermionDist A hA)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (Cslib.Probability.PMF.dist_le_one _ _).trans htriv
    rw [hempty, MeasureTheory.measure_empty]
    exact bot_le
  push Not at htriv
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hm_pos : 0 < m := lt_of_lt_of_le hn_pos hA.le_rows
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 / δ) := by
    have h2lt : (2 : ℝ) < 2 / δ := by
      rw [lt_div_iff₀ hδ0]; linarith
    exact half_le_log_two.trans (Real.log_le_log (by norm_num) h2lt.le)
  have hN_ge : 12500 * Real.log (2 / δ) / γ ^ 2 ≤ (N : ℝ) := by
    dsimp only [N]; rw [copiesPerBasisForGamma_eq]; exact Nat.le_ceil _
  have hN_pos_real : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN_ge
  have hN_pos : 0 < N := Nat.cast_pos.mp hN_pos_real
  set t0 : ℝ := Real.sqrt (m : ℝ) * γ / 6
  have ht0_pos : 0 < t0 := by positivity
  have ht0_le4 : t0 ≤ 4 := by
    have hsqrt_γ : Real.sqrt (m : ℝ) * γ < 1 / 2 := by nlinarith [Real.sqrt_nonneg (m : ℝ)]
    dsimp only [t0]; linarith
  have hbad_sub :
      {ω | 2 * (n : ℝ) * Real.sqrt (m : ℝ) * γ <
        dist (fermionDistOfKernel (learnedKernel m n N ω)
          (isFermionKernel_learnedKernel hA.le_rows N ω)) (fermionDist A hA)} ⊆
      {ω | t0 < Matrix.OrderedSVD.spectralOpNorm (errDiagMat A N ω)} ∪
      {ω | t0 < Matrix.OrderedSVD.spectralOpNorm (errRealMat A N ω)} ∪
      {ω | t0 < Matrix.OrderedSVD.spectralOpNorm (errImagMat A N ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hnot
    push Not at hnot
    have h1 : Matrix.OrderedSVD.spectralOpNorm (errDiagMat A N ω) ≤ t0 := hnot.1.1
    have h2 : Matrix.OrderedSVD.spectralOpNorm (errRealMat A N ω) ≤ t0 := hnot.1.2
    have h3 : Matrix.OrderedSVD.spectralOpNorm (errImagMat A N ω) ≤ t0 := hnot.2
    have hraw : Matrix.OrderedSVD.spectralOpNorm (rawKernelEstimate m n N ω - A * Aᴴ) ≤
        Real.sqrt (m : ℝ) * γ / 2 := by
      rw [rawKernelEstimate_sub_eq_sum hA ω]
      have htri1 := Matrix.OrderedSVD.spectralOpNorm_add_le
        (errDiagMat A N ω + errRealMat A N ω) (errImagMat A N ω)
      have htri2 := Matrix.OrderedSVD.spectralOpNorm_add_le
        (errDiagMat A N ω) (errRealMat A N ω)
      dsimp only [t0] at h1 h2 h3
      linarith
    have hproj : Matrix.OrderedSVD.spectralOpNorm (learnedKernel m n N ω - A * Aᴴ) ≤
        Real.sqrt (m : ℝ) * γ := by
      have hp := spectralOpNorm_spectralProject_sub_le
        (rawKernelEstimate_isHermitian m n N ω) hA.isFermionKernel
      rw [learnedKernel_eq]
      linarith
    have hdtv := dist_fermionDistOfKernel_le_two_mul_spectralOpNorm hA
      (isFermionKernel_learnedKernel hA.le_rows N ω)
    have hbound : dist (fermionDistOfKernel (learnedKernel m n N ω)
        (isFermionKernel_learnedKernel hA.le_rows N ω)) (fermionDist A hA) ≤
        2 * (n : ℝ) * Real.sqrt (m : ℝ) * γ := by
      nlinarith
    linarith
  have hsum_real :
      ((fermionExperimentPMF A hA N).toOuterMeasure
        {ω | 2 * (n : ℝ) * Real.sqrt (m : ℝ) * γ <
          dist (fermionDistOfKernel (learnedKernel m n N ω)
            (isFermionKernel_learnedKernel hA.le_rows N ω)) (fermionDist A hA)}).toReal ≤
        ((fermionExperimentPMF A hA N).toOuterMeasure
          {ω | t0 < Matrix.OrderedSVD.spectralOpNorm (errDiagMat A N ω)}).toReal +
        ((fermionExperimentPMF A hA N).toOuterMeasure
          {ω | t0 < Matrix.OrderedSVD.spectralOpNorm (errRealMat A N ω)}).toReal +
        ((fermionExperimentPMF A hA N).toOuterMeasure
          {ω | t0 < Matrix.OrderedSVD.spectralOpNorm (errImagMat A N ω)}).toReal := by
    have h1 := MeasureTheory.measure_mono
      (μ := (fermionExperimentPMF A hA N).toOuterMeasure) hbad_sub
    have h2 := MeasureTheory.measure_union_le
      (μ := (fermionExperimentPMF A hA N).toOuterMeasure)
      ({ω | t0 < Matrix.OrderedSVD.spectralOpNorm (errDiagMat A N ω)} ∪
        {ω | t0 < Matrix.OrderedSVD.spectralOpNorm (errRealMat A N ω)})
      {ω | t0 < Matrix.OrderedSVD.spectralOpNorm (errImagMat A N ω)}
    have h3 := MeasureTheory.measure_union_le
      (μ := (fermionExperimentPMF A hA N).toOuterMeasure)
      {ω | t0 < Matrix.OrderedSVD.spectralOpNorm (errDiagMat A N ω)}
      {ω | t0 < Matrix.OrderedSVD.spectralOpNorm (errRealMat A N ω)}
    have hcomb := h1.trans (h2.trans (add_le_add h3 le_rfl))
    have hf1 := Cslib.Probability.PMF.toOuterMeasure_ne_top (fermionExperimentPMF A hA N)
      {ω | t0 < Matrix.OrderedSVD.spectralOpNorm (errDiagMat A N ω)}
    have hf2 := Cslib.Probability.PMF.toOuterMeasure_ne_top (fermionExperimentPMF A hA N)
      {ω | t0 < Matrix.OrderedSVD.spectralOpNorm (errRealMat A N ω)}
    have hf3 := Cslib.Probability.PMF.toOuterMeasure_ne_top (fermionExperimentPMF A hA N)
      {ω | t0 < Matrix.OrderedSVD.spectralOpNorm (errImagMat A N ω)}
    have htr := ENNReal.toReal_mono (by finiteness) hcomb
    rwa [ENNReal.toReal_add (by finiteness) hf3, ENNReal.toReal_add hf1 hf2] at htr
  -- Bound each of the three tail probabilities by `δ / 3`
  have h3_le_exp2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have h81_pow : (81 : ℝ) ^ m ≤ Real.exp (8 * (m : ℝ)) := by
    have h81_le : (81 : ℝ) ≤ Real.exp 8 := by
      calc (81 : ℝ) = 3 ^ 4 := by norm_num
        _ ≤ (Real.exp 2) ^ 4 := pow_le_pow_left₀ (by norm_num) h3_le_exp2 4
        _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
    calc (81 : ℝ) ^ m ≤ (Real.exp 8) ^ m := pow_le_pow_left₀ (by norm_num) h81_le m
      _ = Real.exp (8 * (m : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  have ht0_sq : t0 ^ 2 = (m : ℝ) * γ ^ 2 / 36 := by
    dsimp only [t0]
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    ring
  have hN_m_γ : 12500 * (m : ℝ) * Real.log (2 / δ) ≤ (N : ℝ) * (m : ℝ) * γ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hN_ge (mul_nonneg (Nat.cast_nonneg m) (sq_nonneg γ))
    have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ.ne'
    have hlhs : 12500 * Real.log (2 / δ) / γ ^ 2 * ((m : ℝ) * γ ^ 2) =
        12500 * (m : ℝ) * Real.log (2 / δ) := by field_simp [hγ2]
    linarith
  have htail_diag : 2 * (m : ℝ) * Real.exp (-2 * (N : ℝ) * t0 ^ 2) ≤ δ / 3 := by
    have hm_exp : (m : ℝ) ≤ Real.exp (m : ℝ) := by linarith [Real.add_one_le_exp (m : ℝ)]
    have hexp_ge : 6 * (m : ℝ) / δ ≤ Real.exp (2 * (N : ℝ) * t0 ^ 2) := by
      have harg : 2 + (m : ℝ) + Real.log (2 / δ) ≤ 2 * (N : ℝ) * t0 ^ 2 := by
        rw [ht0_sq]
        have : 2 + (m : ℝ) + Real.log (2 / δ) ≤ 7 * (m : ℝ) * Real.log (2 / δ) := by
          nlinarith
        linarith
      calc 6 * (m : ℝ) / δ
          = 3 * (m : ℝ) * (2 / δ) := by ring
        _ ≤ Real.exp 2 * Real.exp (m : ℝ) * Real.exp (Real.log (2 / δ)) := by
            rw [Real.exp_log (by positivity)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul h3_le_exp2 hm_exp (Nat.cast_nonneg m) (Real.exp_pos _).le)
              (by positivity)
        _ = Real.exp (2 + (m : ℝ) + Real.log (2 / δ)) := by rw [← Real.exp_add, ← Real.exp_add]
        _ ≤ Real.exp (2 * (N : ℝ) * t0 ^ 2) := Real.exp_le_exp.mpr harg
    rw [show -2 * (N : ℝ) * t0 ^ 2 = -(2 * (N : ℝ) * t0 ^ 2) by ring, Real.exp_neg,
      ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have := mul_le_mul_of_nonneg_right hexp_ge (by positivity : (0 : ℝ) ≤ δ / 3)
    have hsimp : 6 * (m : ℝ) / δ * (δ / 3) = 2 * (m : ℝ) := by field_simp [hδ0.ne']; ring
    linarith
  have htail_off : 2 * (81 : ℝ) ^ m * Real.exp (-(N : ℝ) * t0 ^ 2 / 16) ≤ δ / 3 := by
    have hexp_ge : 6 * (81 : ℝ) ^ m / δ ≤ Real.exp ((N : ℝ) * t0 ^ 2 / 16) := by
      have harg : 2 + 8 * (m : ℝ) + Real.log (2 / δ) ≤ (N : ℝ) * t0 ^ 2 / 16 := by
        rw [ht0_sq]
        have : 2 + 8 * (m : ℝ) + Real.log (2 / δ) ≤ 21 * (m : ℝ) * Real.log (2 / δ) := by
          nlinarith
        linarith
      calc 6 * (81 : ℝ) ^ m / δ
          = 3 * (81 : ℝ) ^ m * (2 / δ) := by ring
        _ ≤ Real.exp 2 * Real.exp (8 * (m : ℝ)) * Real.exp (Real.log (2 / δ)) := by
            rw [Real.exp_log (by positivity)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul h3_le_exp2 h81_pow (by positivity) (Real.exp_pos _).le)
              (by positivity)
        _ = Real.exp (2 + 8 * (m : ℝ) + Real.log (2 / δ)) := by rw [← Real.exp_add, ← Real.exp_add]
        _ ≤ Real.exp ((N : ℝ) * t0 ^ 2 / 16) := Real.exp_le_exp.mpr harg
    rw [show -(N : ℝ) * t0 ^ 2 / 16 = -((N : ℝ) * t0 ^ 2 / 16) by ring, Real.exp_neg,
      ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have := mul_le_mul_of_nonneg_right hexp_ge (by positivity : (0 : ℝ) ≤ δ / 3)
    have hsimp : 6 * (81 : ℝ) ^ m / δ * (δ / 3) = 2 * (81 : ℝ) ^ m := by
      field_simp [hδ0.ne']; ring
    linarith
  have hreal_le :
      ((fermionExperimentPMF A hA N).toOuterMeasure
        {ω | 2 * (n : ℝ) * Real.sqrt (m : ℝ) * γ <
          dist (fermionDistOfKernel (learnedKernel m n N ω)
            (isFermionKernel_learnedKernel hA.le_rows N ω)) (fermionDist A hA)}).toReal ≤ δ := by
    have hd := (errDiagMat_tail_bound hN_pos hA ht0_pos.le).trans htail_diag
    have hr := (errRealMat_tail_bound hm_pos hN_pos hA ht0_pos.le ht0_le4).trans htail_off
    have hi := (errImagMat_tail_bound hm_pos hN_pos hA ht0_pos.le ht0_le4).trans htail_off
    linarith
  have hne_top := Cslib.Probability.PMF.toOuterMeasure_ne_top (fermionExperimentPMF A hA N)
    {ω | 2 * (n : ℝ) * Real.sqrt (m : ℝ) * γ <
      dist (fermionDistOfKernel (learnedKernel m n N ω)
        (isFermionKernel_learnedKernel hA.le_rows N ω)) (fermionDist A hA)}
  rw [← ENNReal.ofReal_toReal hne_top]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- **Theorem 1.1 (Main Result, `main.tex:405–409`)**: Given copies of an unknown `n`-fermion,
`m`-mode non-interacting fermion state with column-orthonormal matrix `A` (`K = A Aᴴ`), accuracy
`ε > 0`, and failure probability `δ ∈ (0, 1)`, Algorithm 1 with top-`n` spectral projection uses
`≤ 2 m + 1` (`O(m)`) measurement bases, `O(m² n² log(2/δ) / ε²)` copies, and
`O(m³ n² log(2/δ) / ε²)` classical operations, and outputs a valid fermionic kernel `K̂` whose
distribution `𝒟_{K̂}` is within total variation distance `ε` of `𝒟_K` with probability `≥ 1 - δ`. -/
theorem main_result {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} (hA : IsColOrthonormal A)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let N := copiesPerBasis m n ε δ
    Fintype.card (BasisIdx m) ≤ 2 * m + 1 ∧
    (totalCopies m N : ℝ) ≤
      (2 * (m : ℝ) + 1) * (50000 * (m : ℝ) * (n : ℝ) ^ 2 * Real.log (2 / δ) / ε ^ 2 + 1) ∧
    (classicalOps m N : ℝ) ≤
      (2 * (m : ℝ) + 1) * (m : ℝ) *
        (50000 * (m : ℝ) * (n : ℝ) ^ 2 * Real.log (2 / δ) / ε ^ 2 + 1) +
        (m : ℝ) ^ 2 + (m : ℝ) ^ 3 ∧
    (fermionExperimentPMF A hA N).toOuterMeasure
      {ω | ε < dist (fermionDistOfKernel (learnedKernel m n N ω)
        (isFermionKernel_learnedKernel hA.le_rows N ω)) (fermionDist A hA)} ≤
      ENNReal.ofReal δ := by
  intro N
  have hlog_pos : 0 < Real.log (2 / δ) :=
    lt_of_lt_of_le (by norm_num) (half_le_log_two.trans
      (Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)))
  have hbasis : Fintype.card (BasisIdx m) ≤ 2 * m + 1 := card_basisIdx_le m
  have hN_le : (N : ℝ) ≤ 50000 * (m : ℝ) * (n : ℝ) ^ 2 * Real.log (2 / δ) / ε ^ 2 + 1 := by
    dsimp only [N]
    rw [copiesPerBasis_eq]
    split_ifs with hzero
    · push_cast
      have hterm : 0 ≤ 50000 * (m : ℝ) * (n : ℝ) ^ 2 * Real.log (2 / δ) / ε ^ 2 := by positivity
      linarith
    · push Not at hzero
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hzero.1
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hzero.2
      rw [copiesPerBasisForGamma_eq]
      have hval :
          12500 * Real.log (2 / δ) / (ε / (2 * (n : ℝ) * Real.sqrt (m : ℝ))) ^ 2 =
            50000 * (m : ℝ) * (n : ℝ) ^ 2 * Real.log (2 / δ) / ε ^ 2 := by
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hm0]
        have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
        have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hzero.1
        have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hzero.2
        field_simp [hε2, hmne, hnne]
        ring
      rw [hval]
      exact (Nat.ceil_lt_add_one (by positivity)).le
  have hcopies :
      (totalCopies m N : ℝ) ≤
        (2 * (m : ℝ) + 1) * (50000 * (m : ℝ) * (n : ℝ) ^ 2 * Real.log (2 / δ) / ε ^ 2 + 1) := by
    have hcard_r : (Fintype.card (BasisIdx m) : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast hbasis
    rw [totalCopies_eq]
    push_cast
    exact mul_le_mul hcard_r hN_le (Nat.cast_nonneg N) (by positivity)
  have hops :
      (classicalOps m N : ℝ) ≤
        (2 * (m : ℝ) + 1) * (m : ℝ) *
          (50000 * (m : ℝ) * (n : ℝ) ^ 2 * Real.log (2 / δ) / ε ^ 2 + 1) +
          (m : ℝ) ^ 2 + (m : ℝ) ^ 3 := by
    rw [classicalOps_eq]
    push_cast
    have hmul := mul_le_mul_of_nonneg_right hcopies (Nat.cast_nonneg m)
    linarith
  refine ⟨hbasis, hcopies, hops, ?_⟩
  by_cases hzero : m = 0 ∨ n = 0
  · have hn0 : n = 0 := by
      rcases hzero with hm0 | hn0
      · have := hA.le_rows; omega
      · exact hn0
    subst hn0
    have hempty :
        {ω | ε < dist (fermionDistOfKernel (learnedKernel m 0 N ω)
          (isFermionKernel_learnedKernel hA.le_rows N ω)) (fermionDist A hA)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hcard : Fintype.card (FermionConfig m 0) = 1 := by
        rw [card_fermionConfig, Nat.choose_zero_right]
      have : Subsingleton (FermionConfig m 0) := Fintype.card_le_one_iff_subsingleton.mp hcard.le
      have heq : fermionDistOfKernel (learnedKernel m 0 N ω)
          (isFermionKernel_learnedKernel hA.le_rows N ω) = fermionDist A hA := by
        ext S
        have h1 := (fermionDistOfKernel (learnedKernel m 0 N ω)
          (isFermionKernel_learnedKernel hA.le_rows N ω)).tsum_coe
        have h2 := (fermionDist A hA).tsum_coe
        rw [tsum_fintype, Fintype.sum_subsingleton _ S] at h1 h2
        exact h1.trans h2.symm
      rw [heq, dist_self]
      exact hε.le
    rw [hempty, MeasureTheory.measure_empty]
    exact bot_le
  · have hN_eq : N = copiesPerBasisForGamma (ε / (2 * (n : ℝ) * Real.sqrt (m : ℝ))) δ := by
      dsimp only [N]
      rw [copiesPerBasis_eq, ite_eq_right hzero]
    push Not at hzero
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero.1)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero.2)
    have hγ_pos : 0 < ε / (2 * (n : ℝ) * Real.sqrt (m : ℝ)) := by positivity
    have h37 := theorem_3_7_probabilistic hA hγ_pos hδ0 hδ1
    have hprod_eq :
        2 * (n : ℝ) * Real.sqrt (m : ℝ) * (ε / (2 * (n : ℝ) * Real.sqrt (m : ℝ))) = ε := by
      have hne : 2 * (n : ℝ) * Real.sqrt (m : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    rw [hprod_eq, ← hN_eq] at h37
    exact h37

/-- **Theorem 1.1 (`log(1/δ)` form)**: for `δ ∈ (0, 1/2]`, `log(2/δ) ≤ 2 log(1/δ)`, yielding
explicit `O(m² n² log(1/δ) / ε²)` copy complexity and `O(m³ n² log(1/δ) / ε²)` classical operation
complexity. -/
theorem main_result_log_inv {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} (hA : IsColOrthonormal A)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) :
    let N := copiesPerBasis m n ε δ
    Fintype.card (BasisIdx m) ≤ 2 * m + 1 ∧
    (totalCopies m N : ℝ) ≤
      (2 * (m : ℝ) + 1) * (100000 * (m : ℝ) * (n : ℝ) ^ 2 * Real.log (1 / δ) / ε ^ 2 + 1) ∧
    (classicalOps m N : ℝ) ≤
      (2 * (m : ℝ) + 1) * (m : ℝ) *
        (100000 * (m : ℝ) * (n : ℝ) ^ 2 * Real.log (1 / δ) / ε ^ 2 + 1) +
        (m : ℝ) ^ 2 + (m : ℝ) ^ 3 ∧
    (fermionExperimentPMF A hA N).toOuterMeasure
      {ω | ε < dist (fermionDistOfKernel (learnedKernel m n N ω)
        (isFermionKernel_learnedKernel hA.le_rows N ω)) (fermionDist A hA)} ≤
      ENNReal.ofReal δ := by
  have hδ1 : δ < 1 := by linarith
  have hlog : Real.log (2 / δ) ≤ 2 * Real.log (1 / δ) := by
    have h2le : (2 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
    have hlog2 : Real.log 2 ≤ Real.log (1 / δ) := Real.log_le_log (by norm_num) h2le
    have hsplit : Real.log (2 / δ) = Real.log 2 + Real.log (1 / δ) := by
      rw [show (2 : ℝ) / δ = 2 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
    linarith
  obtain ⟨h1, h2, h3, h4⟩ := main_result hA hε hδ0 hδ1
  have hmul_le :
      50000 * (m : ℝ) * (n : ℝ) ^ 2 * Real.log (2 / δ) / ε ^ 2 ≤
        100000 * (m : ℝ) * (n : ℝ) ^ 2 * Real.log (1 / δ) / ε ^ 2 := by
    have hnn : 0 ≤ 50000 * (m : ℝ) * (n : ℝ) ^ 2 / ε ^ 2 := by positivity
    calc 50000 * (m : ℝ) * (n : ℝ) ^ 2 * Real.log (2 / δ) / ε ^ 2
        = (50000 * (m : ℝ) * (n : ℝ) ^ 2 / ε ^ 2) * Real.log (2 / δ) := by ring
      _ ≤ (50000 * (m : ℝ) * (n : ℝ) ^ 2 / ε ^ 2) * (2 * Real.log (1 / δ)) :=
          mul_le_mul_of_nonneg_left hlog hnn
      _ = 100000 * (m : ℝ) * (n : ℝ) ^ 2 * Real.log (1 / δ) / ε ^ 2 := by ring
  refine ⟨h1, ?_, ?_, h4⟩
  · exact h2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · have hstep := mul_le_mul_of_nonneg_left (show
        50000 * (m : ℝ) * (n : ℝ) ^ 2 * Real.log (2 / δ) / ε ^ 2 + 1 ≤
          100000 * (m : ℝ) * (n : ℝ) ^ 2 * Real.log (1 / δ) / ε ^ 2 + 1 by linarith)
      (by positivity : (0 : ℝ) ≤ (2 * (m : ℝ) + 1) * (m : ℝ))
    linarith


end Papers.arxiv_2102_10458
