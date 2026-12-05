module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Andolfo, Luigi Coppolino, Salvatore
   D'Antonio, Giovanni Mazzeo, Luigi Romano, Matthew Ficke, Arne Hollum, Darshan Vaydia,
   "Privacy-preserving Credit Scoring via Functional Encryption", arXiv:2109.10606,
   https://arxiv.org/abs/2109.10606, DOI: https://doi.org/10.1007/978-3-030-87010-2_3. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10606.CreditScoringProtocol
public import Papers.arxiv_2109_10606.NeuralNetwork
public import Papers.arxiv_2109_10606.SGPScheme
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Witnesses for FE-Based Credit Scoring

This module provides unconditional, non-degenerate intended-domain witnesses verifying that all
definitions, scheme instantiations, algebraic identities, integer recovery bounds, softmax
classification properties, and projection-kernel collisions of `Papers.arxiv_2109_10606` are
jointly inhabited.

## Main definitions

* `Papers.arxiv_2109_10606.witnessPrime`: prime modulus `101` for the concrete pairing group.
* `Papers.arxiv_2109_10606.witnessPairing`: `ZMod 101`-bilinear multiplication pairing on
  `ZMod 101` with non-trivial generators `g₀ = 2`, `g₁ = 3`, and `gT = 6`.
* `Papers.arxiv_2109_10606.witnessGL2`: explicit non-identity blinding matrix in
  `GL₂(ZMod 101)`.

## Main results

* `Papers.arxiv_2109_10606.witness_credit_scoring_end_to_end`: joint witness on a non-degenerate
  `(n = 3, d = 2, l = 2)` instance over `ZMod 101` simultaneously inhabiting `sgpFE.Correct`,
  `creditScoringFE.Correct`, computable `boundedDlog` integer recovery (`11` vs. `15`),
  `softMax` probability normalization, and distinct-borrower ciphertext collision.
* `Papers.arxiv_2109_10606.witness_xMargin_dimensions`: concrete non-degenerate witness at the
  exact X-Margin network dimensions `(n = 130, d = 20, l = 2)` (`main.tex:153`).
-/

public section

namespace Papers.arxiv_2109_10606

open scoped Matrix BigOperators
open Cslib Cslib.Crypto

/-- Concrete prime modulus `q = 101` used in the finite-group witnesses. -/
def witnessPrime : ℕ := 101

/-- Primality of `witnessPrime = 101`. -/
theorem witnessPrime_prime : Nat.Prime witnessPrime := by
  decide

/-- Concrete `ZMod 101`-bilinear pairing `e(u, v) = u * v` on `ZMod 101`. -/
def witnessPairing : ZMod 101 →ₗ[ZMod 101] ZMod 101 →ₗ[ZMod 101] ZMod 101 :=
  LinearMap.mul (ZMod 101) (ZMod 101)

/-- Non-degenerate pairing check on asymmetric generators `g₀ = 2`, `g₁ = 3`, `gT = 6` in
`ZMod 101`. -/
theorem witnessPairing_generators : witnessPairing (2 : ZMod 101) (3 : ZMod 101) = (6 : ZMod 101) :=
  by decide

/-- Scalar multiplication by the target generator `6 : ZMod 101` is bijective (inverse `17`, since
`6 * 17 ≡ 1 (mod 101)`). -/
theorem witnessTargetGen_bijective :
    Function.Bijective fun α : ZMod 101 => α • (6 : ZMod 101) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun β => β * 17, ?_, ?_⟩
  · intro α
    change (α * 6) * 17 = α
    rw [mul_assoc]
    have h : (6 : ZMod 101) * 17 = 1 := by decide
    rw [h, mul_one]
  · intro β
    change (β * 17) * 6 = β
    rw [mul_assoc]
    have h : (17 : ZMod 101) * 6 = 1 := by decide
    rw [h, mul_one]

/-- Non-identity invertible blinding matrix `[[2, 1], [1, 1]] ∈ GL₂(ZMod 101)`. -/
def witnessGL2 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 101) :=
  ⟨Matrix.of fun i j => if i = 0 then (if j = 0 then 2 else 1) else 1,
   Matrix.of fun i j => if i = 0 then (if j = 0 then 1 else -1) else (if j = 0 then -1 else 2),
   by decide, by decide⟩

/-- Unconditional, non-degenerate joint witness on a `(n = 3, d = 2, l = 2)` instance over
`ZMod 101` with non-trivial generators `(2, 3, 6)`, non-identity `W ∈ GL₂(ZMod 101)`, non-zero
master key `msk`, and integer borrower/weight data. Simultaneously verifies `sgpFE.Correct`,
`creditScoringFE.Correct`, computable `boundedDlog` exact recovery (`11` vs. `15`), `softMax`
probability normalization (`p 0 + p 1 = 1`, `0 < p 0 < p 1 < 1`), and distinct-borrower collision
under `projectEncryption`. -/
theorem witness_credit_scoring_end_to_end :
    let X : Matrix (Fin 1) (Fin 3) ℤ :=
      Matrix.of fun _ j => if j = 0 then 2 else if j = 1 then -1 else 3
    let Pr : Matrix (Fin 3) (Fin 2) ℤ :=
      Matrix.of fun i j =>
        if i = 0 then (if j = 0 then 1 else 0)
        else if i = 1 then 1
        else (if j = 0 then 0 else 1)
    let D : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of fun i j =>
        if i = 0 then (if j = 0 then 3 else -1) else (if j = 0 then 2 else 4)
    let Xq := X.map (Int.castRingHom (ZMod 101))
    let Prq := Pr.map (Int.castRingHom (ZMod 101))
    let Dq := D.map (Int.castRingHom (ZMod 101))
    let msk : SGPMasterKey 101 3 3 :=
      ⟨fun i => if i = 0 then 5 else if i = 1 then 11 else 17,
       fun j => if j = 0 then 13 else if j = 1 then 19 else 23⟩
    let c := sgpEncryptDet (2 : ZMod 101) (3 : ZMod 101) msk
      (fun r => Xq 0 r) (fun r => Xq 0 r) (7 : ZMod 101) witnessGL2
    let projC := projectEncryption c Prq
    let projMsk := projectSecKey msk Prq
    let probs := defaultProbabilities (X.map (Int.castRingHom ℝ)) (Pr.map (Int.castRingHom ℝ))
      (D.map (Int.castRingHom ℝ))
    (sgpFE (m := 3) (n := 3) witnessPairing (2 : ZMod 101) (3 : ZMod 101) (6 : ZMod 101)
      witnessTargetGen_bijective).Correct (sgpFunctionality 101 3 3) ∧
    (creditScoringFE witnessPairing (2 : ZMod 101) (3 : ZMod 101) (6 : ZMod 101)
      witnessTargetGen_bijective Prq).Correct (creditScoringFunctionality Prq) ∧
    boundedDlog (q := 101) 40 (6 : ZMod 101)
      (sgpDecryptGroup witnessPairing projC (sgpDeriveKey (3 : ZMod 101) projMsk (labelDiag Dq 0))
        (labelDiag Dq 0)) = some 11 ∧
    boundedDlog (q := 101) 40 (6 : ZMod 101)
      (sgpDecryptGroup witnessPairing projC (sgpDeriveKey (3 : ZMod 101) projMsk (labelDiag Dq 1))
        (labelDiag Dq 1)) = some 15 ∧
    (0 < probs 0 ∧ probs 0 < probs 1 ∧ probs 1 < 1 ∧ probs 0 + probs 1 = 1) ∧
    ∃ x₁ : Fin 3 → ZMod 101, x₁ ≠ (fun r => Xq 0 r) ∧
      projectEncryption (sgpEncryptDet (2 : ZMod 101) (3 : ZMod 101) msk x₁ x₁ (7 : ZMod 101)
        witnessGL2) Prq = projC := by
  intro X Pr D Xq Prq Dq msk c projC projMsk probs
  have hscore0 : nnPrediction X Pr D 0 0 = 11 := by
    rw [nnPrediction_apply]
    simp [X, Pr, D, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.mul_apply]
  have hscore1 : nnPrediction X Pr D 0 1 = 15 := by
    rw [nnPrediction_apply]
    simp [X, Pr, D, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.mul_apply]
  have hrec0 :
      boundedDlog (q := 101) 40 (6 : ZMod 101)
        (sgpDecryptGroup witnessPairing projC
          (sgpDeriveKey (3 : ZMod 101) projMsk (labelDiag Dq 0)) (labelDiag Dq 0)) = some 11 := by
    have h := protocol_int_boundedDlog_eq_nnPrediction witnessPairing witnessPairing_generators
      witnessTargetGen_bijective.injective (B := 40) (by omega) msk (7 : ZMod 101) witnessGL2
      X Pr D 0 (by rw [hscore0]; norm_num)
    rw [protocolEvalGroup_eq, hscore0] at h
    exact h
  have hrec1 :
      boundedDlog (q := 101) 40 (6 : ZMod 101)
        (sgpDecryptGroup witnessPairing projC
          (sgpDeriveKey (3 : ZMod 101) projMsk (labelDiag Dq 1)) (labelDiag Dq 1)) = some 15 := by
    have h := protocol_int_boundedDlog_eq_nnPrediction witnessPairing witnessPairing_generators
      witnessTargetGen_bijective.injective (B := 40) (by omega) msk (7 : ZMod 101) witnessGL2
      X Pr D 1 (by rw [hscore1]; norm_num)
    rw [protocolEvalGroup_eq, hscore1] at h
    exact h
  have hreal0 :
      nnPrediction (X.map (Int.castRingHom ℝ)) (Pr.map (Int.castRingHom ℝ))
        (D.map (Int.castRingHom ℝ)) 0 0 = 11 := by
    have hmap := nnPrediction_map (Int.castRingHom ℝ) X Pr D
    have h0 := congrFun (congrFun hmap 0) 0
    simpa [hscore0, Matrix.map_apply] using h0.symm
  have hreal1 :
      nnPrediction (X.map (Int.castRingHom ℝ)) (Pr.map (Int.castRingHom ℝ))
        (D.map (Int.castRingHom ℝ)) 0 1 = 15 := by
    have hmap := nnPrediction_map (Int.castRingHom ℝ) X Pr D
    have h1 := congrFun (congrFun hmap 0) 1
    simpa [hscore1, Matrix.map_apply] using h1.symm
  have hprobs_eq :
      probs = softMax fun i =>
        nnPrediction (X.map (Int.castRingHom ℝ)) (Pr.map (Int.castRingHom ℝ))
          (D.map (Int.castRingHom ℝ)) 0 i :=
    defaultProbabilities_eq_softMax _ _ _
  have hprobs : 0 < probs 0 ∧ probs 0 < probs 1 ∧ probs 1 < 1 ∧ probs 0 + probs 1 = 1 := by
    rw [hprobs_eq]
    refine ⟨softMax_pos _ 0, ?_, softMax_lt_one (by omega) _ 1, softMax_fin2_add _⟩
    rw [softMax_lt_iff, hreal0, hreal1]
    norm_num
  have hcoll :
      ∃ x₁ : Fin 3 → ZMod 101, x₁ ≠ (fun r => Xq 0 r) ∧
        projectEncryption (sgpEncryptDet (2 : ZMod 101) (3 : ZMod 101) msk x₁ x₁ (7 : ZMod 101)
          witnessGL2) Prq = projC := by
    have : Fact (Nat.Prime 101) := ⟨witnessPrime_prime⟩
    rcases exists_distinct_borrower_same_projection (q := 101) (n := 3) (d := 2) (by omega) Prq
        (fun r => Xq 0 r) with ⟨x₁, hne, hproj⟩
    exact ⟨x₁, hne, projectEncryption_eq_of_proj_eq (2 : ZMod 101) (3 : ZMod 101) msk Prq hproj
      (7 : ZMod 101) witnessGL2⟩
  refine ⟨sgpFE_correct witnessPairing witnessPairing_generators witnessTargetGen_bijective,
    creditScoringFE_correct witnessPairing witnessPairing_generators witnessTargetGen_bijective Prq,
    hrec0, hrec1, hprobs, hcoll⟩

/-- Concrete non-degenerate witness at the exact X-Margin architecture dimensions
`n = 130`, `d = 20`, `l = 2` (`main.tex:153`), verifying Equation (7), binary default
classification (`p 0 > 1/2`), and existence of a distinct borrower record colliding under the
`130 → 20` hidden-layer projection over `ZMod 101`. -/
theorem witness_xMargin_dimensions :
    let X : Matrix (Fin 1) (Fin xMarginInputDim) ℤ :=
      Matrix.of fun _ r => if r.1 = 0 then 2 else if r.1 = 1 then 3 else 0
    let Pr : Matrix (Fin xMarginInputDim) (Fin xMarginHiddenDim) ℤ :=
      Matrix.of fun r j => if r.1 = j.1 then 1 else 0
    let D : Matrix (Fin xMarginHiddenDim) (Fin xMarginLabelDim) ℤ :=
      Matrix.of fun j i =>
        if j.1 = 0 then (if i = 0 then 1 else -1)
        else if j.1 = 1 then (if i = 0 then 1 else 1)
        else 0
    let probs := defaultProbabilities (X.map (Int.castRingHom ℝ)) (Pr.map (Int.castRingHom ℝ))
      (D.map (Int.castRingHom ℝ))
    nnPrediction X Pr D 0 0 = 13 ∧
    nnPrediction X Pr D 0 1 = 5 ∧
    (∀ i : Fin xMarginLabelDim,
      defaultScore X Pr D i = singleVarQuadMatrixEval (labelDiag D i) (projectedVector X Pr)) ∧
    ((1 : ℝ) / 2 < probs 0 ∧ probs 0 + probs 1 = 1) ∧
    ∃ x₁ : Fin xMarginInputDim → ZMod 101,
      x₁ ≠ (fun r => (X.map (Int.castRingHom (ZMod 101))) 0 r) ∧
      (Pr.map (Int.castRingHom (ZMod 101)))ᵀ *ᵥ x₁ =
        (Pr.map (Int.castRingHom (ZMod 101)))ᵀ *ᵥ
          (fun r => (X.map (Int.castRingHom (ZMod 101))) 0 r) := by
  intro X Pr D probs
  have hXP : ∀ j : Fin xMarginHiddenDim, (X * Pr) 0 j = if j.1 = 0 then 2 else if j.1 = 1 then 3
      else 0 := by
    intro j
    rw [Matrix.mul_apply]
    have hj_lt : j.1 < xMarginInputDim := lt_trans j.2 (by decide)
    have hmem : (⟨j.1, hj_lt⟩ : Fin xMarginInputDim) ∈ (Finset.univ : Finset (Fin 130)) :=
      Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨j.1, hj_lt⟩]
    · simp [X, Pr]
    · intro r _ hr
      have hne : r.1 ≠ j.1 := fun h => hr (Fin.ext h)
      simp [Pr, hne]
    · intro h
      exact absurd hmem h
  have hscore0 : nnPrediction X Pr D 0 0 = 13 := by
    rw [nnPrediction_apply]
    have hsplit :
        ∑ j : Fin 20, ((X * Pr) 0 j) ^ 2 * D j 0 =
          ∑ j ∈ ({(0 : Fin 20), (1 : Fin 20)} : Finset (Fin 20)),
            ((X * Pr) 0 j) ^ 2 * D j 0 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have h0 : j ≠ 0 := hj.1
      have h1 : j.1 ≠ 1 := fun h => hj.2 (Fin.ext h)
      simp [D, h0, h1]
    rw [hsplit, Finset.sum_pair (by decide)]
    rw [hXP (0 : Fin 20), hXP (1 : Fin 20)]
    simp [D]
  have hscore1 : nnPrediction X Pr D 0 1 = 5 := by
    rw [nnPrediction_apply]
    have hsplit :
        ∑ j : Fin 20, ((X * Pr) 0 j) ^ 2 * D j 1 =
          ∑ j ∈ ({(0 : Fin 20), (1 : Fin 20)} : Finset (Fin 20)),
            ((X * Pr) 0 j) ^ 2 * D j 1 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have h0 : j ≠ 0 := hj.1
      have h1 : j.1 ≠ 1 := fun h => hj.2 (Fin.ext h)
      simp [D, h0, h1]
    rw [hsplit, Finset.sum_pair (by decide)]
    rw [hXP (0 : Fin 20), hXP (1 : Fin 20)]
    simp [D]
  have hreal0 :
      nnPrediction (X.map (Int.castRingHom ℝ)) (Pr.map (Int.castRingHom ℝ))
        (D.map (Int.castRingHom ℝ)) 0 0 = 13 := by
    have hmap := nnPrediction_map (Int.castRingHom ℝ) X Pr D
    simpa [hscore0, Matrix.map_apply] using (congrFun (congrFun hmap 0) 0).symm
  have hreal1 :
      nnPrediction (X.map (Int.castRingHom ℝ)) (Pr.map (Int.castRingHom ℝ))
        (D.map (Int.castRingHom ℝ)) 0 1 = 5 := by
    have hmap := nnPrediction_map (Int.castRingHom ℝ) X Pr D
    simpa [hscore1, Matrix.map_apply] using (congrFun (congrFun hmap 0) 1).symm
  have hprobs_eq :
      probs = softMax fun i =>
        nnPrediction (X.map (Int.castRingHom ℝ)) (Pr.map (Int.castRingHom ℝ))
          (D.map (Int.castRingHom ℝ)) 0 i :=
    defaultProbabilities_eq_softMax _ _ _
  have hhalf : (1 : ℝ) / 2 < probs 0 ∧ probs 0 + probs 1 = 1 := by
    rw [hprobs_eq]
    refine ⟨?_, softMax_fin2_add _⟩
    rw [softMax_fin2_gt_half_iff, hreal0, hreal1]
    norm_num
  have : Fact (Nat.Prime 101) := ⟨witnessPrime_prime⟩
  refine ⟨hscore0, hscore1, fun i => defaultScore_eq_singleVarQuad X Pr D i, hhalf,
    exists_distinct_borrower_same_projection (q := 101) (n := xMarginInputDim)
      (d := xMarginHiddenDim) (by decide) (Pr.map (Int.castRingHom (ZMod 101))) _⟩

end Papers.arxiv_2109_10606
