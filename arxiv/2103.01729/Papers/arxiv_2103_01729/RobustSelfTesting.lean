module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Mančinska, Jitendra Prakash,
   Christopher Schafhauser, "Constant-sized robust self-tests for states and measurements of
   unbounded dimension", arXiv:2103.01729 (v1), https://arxiv.org/abs/2103.01729. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01729.AlgebraicGowersHatami
public import Papers.arxiv_2103_01729.RobustnessEstimates

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic

/-!
# Robust Self-Testing of Canonical Projection-Sum Strategies (`§6.10`)

This module formalizes the main robust self-testing theorem from Section 6 of Laura Mančinska,
Jitendra Prakash, and Christopher Schafhauser, *"Constant-sized robust self-tests for states and
measurements of unbounded dimension"* (`arXiv:2103.01729v1`), showing that for `3 ≤ n` and
`x ∈ Λ_n`, the canonical synchronous correlation `canonicalProjSumCorrelation hn hx` robustly
self-tests the canonical projection-sum strategy `canonicalProjSumStrategy hn hx` under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.01729».robustlySelfTests_canonicalProjSum`: for `n ≥ 3` and `x ∈ Λ_n`,
  `RobustlySelfTests (canonicalProjSumCorrelation hn hx) (canonicalProjSumStrategy hn hx)`.

## Source correspondence

Corresponds to `Self-testing_v17_arxiv_v1.tex`
(`arXiv:2103.01729v1`), Section 6, Theorem 6.10 (L730–852).
-/

public noncomputable section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix TensorProduct

namespace Papers.arxiv_2103_01729

open InnerProductSpace CStarAlgebra

local notation "ℂ^[" d "]" => EuclideanSpace ℂ (Fin d)
local notation "idCLM[" d "]" => (1 : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
local notation "Mat[" d₁ ", " d₂ "]" => Matrix (Fin d₁) (Fin d₂) ℂ
local notation "tpL" => TensorProduct.mapL
local notation "tpIso" => TensorProduct.mapIsometry
local notation "swapMid[" dA ", " kA ", " dB ", " kB "]" =>
  tensorSwapMid ℂ^[dA] ℂ^[kA] ℂ^[dB] ℂ^[kB]
local notation "eFun[" d "]" => EuclideanSpace.basisFun (Fin d) ℂ

section OperatorAndTensorHelpers

private lemma isStarProjection_matrixToCLM_iff {d : ℕ} {M : Mat[d, d]} :
    IsStarProjection (matrixToCLM M) ↔ IsStarProjection M := by
  rw [isStarProjection_iff', isStarProjection_iff']
  refine ⟨fun ⟨hm, hs⟩ ↦ ⟨?_, ?_⟩, fun ⟨hm, hs⟩ ↦ ⟨?_, ?_⟩⟩
  · have h := congrArg clmToMatrix hm
    rwa [ContinuousLinearMap.mul_def, clmToMatrix_comp, clmToMatrix_matrixToCLM] at h
  · have h := congrArg clmToMatrix hs
    rwa [ContinuousLinearMap.star_eq_adjoint, clmToMatrix_adjoint, clmToMatrix_matrixToCLM,
      ← Matrix.star_eq_conjTranspose] at h
  · rw [ContinuousLinearMap.mul_def, ← matrixToCLM_mul, hm]
  · change (matrixToCLM M).adjoint = matrixToCLM M
    rw [← matrixToCLM_conjTranspose, ← Matrix.star_eq_conjTranspose, hs]

private lemma isStarProjection_rankOne_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {u : H} (hu : ‖u‖ = 1) :
    IsStarProjection (rankOne ℂ u u) := by
  rw [isStarProjection_clm_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [rankOne_apply, inner_smul_left, inner_smul_right, starRingEnd_apply]
    rw [← inner_conj_symm x u, mul_comm ⟪u, y⟫_ℂ, ← inner_conj_symm u y]; simp [mul_comm]
  · have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K u, hu]; norm_num
    rw [rankOne_apply, rankOne_apply, inner_smul_right, huu, mul_one]

private lemma isStarProjection_tpL_one {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [CompleteSpace (H ⊗[ℂ] K)] {P : H →L[ℂ] H} (hP : IsStarProjection P) :
    IsStarProjection (tpL P (1 : K →L[ℂ] K)) := by
  rw [isStarProjection_iff']
  exact ⟨by rw [ContinuousLinearMap.mul_def, ← TensorProduct.mapL_comp,
      ← ContinuousLinearMap.mul_def, hP.isIdempotentElem.eq, ← ContinuousLinearMap.mul_def,
      one_mul],
    by rw [ContinuousLinearMap.star_eq_adjoint, TensorProduct.adjoint_mapL,
      ← ContinuousLinearMap.star_eq_adjoint, hP.isSelfAdjoint.star_eq,
      ContinuousLinearMap.adjoint_one]⟩

private lemma norm_sq_eq_proj_add_one_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {P : H →L[ℂ] H} (hP : IsStarProjection P)
    (η : H) : ‖η‖ ^ 2 = ‖P η‖ ^ 2 + ‖(1 - P) η‖ ^ 2 := by
  have horth : ⟪P η, (1 - P) η⟫_ℂ = 0 := calc
    ⟪P η, (1 - P) η⟫_ℂ = ⟪P.adjoint η, (1 - P) η⟫_ℂ := by
        rw [← ContinuousLinearMap.star_eq_adjoint, hP.isSelfAdjoint.star_eq]
    _ = ⟪η, (P * (1 - P)) η⟫_ℂ := by rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_left]
    _ = 0 := by rw [hP.isIdempotentElem.mul_one_sub_self, zero_apply, inner_zero_right]
  have hsum : P η + (1 - P) η = η := by rw [sub_apply, one_apply_eq_self, add_sub_cancel]
  simpa only [sq, hsum] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P η) ((1 - P) η) horth

private lemma linearIsometry_adjoint_comp_self {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂] (V : H₁ →ₗᵢ[ℂ] H₂) :
    V.toContinuousLinearMap.adjoint ∘L V.toContinuousLinearMap = 1 := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, one_apply_eq_self]
  exact V.inner_map_map x y

private def isometryProj {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (V : H₁ →ₗᵢ[ℂ] H₂) : H₂ →L[ℂ] H₂ :=
  V.toContinuousLinearMap ∘L V.toContinuousLinearMap.adjoint

private lemma isStarProjection_isometryProj {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂] (V : H₁ →ₗᵢ[ℂ] H₂) :
    IsStarProjection (isometryProj V) := by
  rw [isStarProjection_iff', isometryProj]
  refine ⟨ContinuousLinearMap.ext fun x ↦ ?_, by rw [ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]⟩
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have h := congrArg (fun T : H₁ →L[ℂ] H₁ ↦ T (V.toContinuousLinearMap.adjoint x))
    (linearIsometry_adjoint_comp_self V)
  rw [ContinuousLinearMap.comp_apply, one_apply_eq_self] at h
  exact congrArg V.toContinuousLinearMap h

private lemma linearIsometry_opNorm_le_one {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (V : H₁ →ₗᵢ[ℂ] H₂) : ‖V.toContinuousLinearMap‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, LinearIsometry.coe_toContinuousLinearMap, V.norm_map]

private lemma isometryProj_opNorm_le_one {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂] (V : H₁ →ₗᵢ[ℂ] H₂) : ‖isometryProj V‖ ≤ 1 := by
  have h2 : ‖V.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map V.toContinuousLinearMap]
    exact linearIsometry_opNorm_le_one V
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul (linearIsometry_opNorm_le_one V) h2 (norm_nonneg _) zero_le_one).trans_eq
      (mul_one 1)

private lemma opNorm_tpL_le_one {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {A : H₁ →L[ℂ] H₁} {B : H₂ →L[ℂ] H₂} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) : ‖tpL A B‖ ≤ 1 :=
  (TensorProduct.norm_mapL_le A B).trans <|
    (mul_le_mul hA hB (norm_nonneg B) zero_le_one).trans_eq (mul_one 1)

private lemma norm_tpL_state_le_one {nA nB kA kB : ℕ} (S : QuantumStrategy nA nB kA kB)
    (v : Fin nA) (w : Fin nB) (i : Fin kA) (j : Fin kB) :
    ‖tpL (S.measA v i) (S.measB w j) S.state‖ ≤ 1 :=
  (ContinuousLinearMap.le_opNorm (tpL (S.measA v i) (S.measB w j)) S.state).trans <|
    (mul_le_mul (opNorm_tpL_le_one (S.norm_measA_le_one v i) (S.norm_measB_le_one w j))
      S.norm_state.le (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

private lemma norm_matrixToCLM_list_prod_le_one {n r : ℕ} (M : Fin n → Mat[r, r])
    (hM : ∀ v : Fin n, ‖matrixToCLM (M v)‖ ≤ 1) (w : List (Fin n)) :
    ‖matrixToCLM (w.map M).prod‖ ≤ 1 := by
  induction w with
  | nil =>
    rw [List.map_nil, List.prod_nil, matrixToCLM_one]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  | cons v w' ih =>
    rw [List.map_cons, List.prod_cons, matrixToCLM_mul]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul (hM v) ih (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

private lemma tpL_sub_left {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (A₁ A₂ : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) :
    tpL (A₁ - A₂) B = tpL A₁ B - tpL A₂ B := by
  rw [sub_eq_add_neg, TensorProduct.mapL_add_left, ← neg_one_smul ℂ A₂,
    TensorProduct.mapL_smul_left, neg_one_smul, sub_eq_add_neg]

private lemma tpL_sub_right {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (A : H₁ →L[ℂ] H₁) (B₁ B₂ : H₂ →L[ℂ] H₂) :
    tpL A (B₁ - B₂) = tpL A B₁ - tpL A B₂ := by
  rw [sub_eq_add_neg, TensorProduct.mapL_add_right, ← neg_one_smul ℂ B₂,
    TensorProduct.mapL_smul_right, neg_one_smul, sub_eq_add_neg]

private lemma tpL_sum_left {ι H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (s : Finset ι) (A : ι → H₁ →L[ℂ] H₁)
    (B : H₂ →L[ℂ] H₂) : tpL (∑ i ∈ s, A i) B = ∑ i ∈ s, tpL (A i) B := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert i s hi ih => simp [Finset.sum_insert hi, TensorProduct.mapL_add_left, ih]

private lemma re_inner_tpL_sum_left {n d : ℕ} {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (A : Fin n → (ℂ^[d] ⊗[ℂ] ℂ^[d]) →L[ℂ] (ℂ^[d] ⊗[ℂ] ℂ^[d]))
    (ψ' : (ℂ^[d] ⊗[ℂ] ℂ^[d]) ⊗[ℂ] K) :
    (⟪ψ', tpL (∑ v : Fin n, A v) (1 : K →L[ℂ] K) ψ'⟫_ℂ).re =
      ∑ v : Fin n, (⟪ψ', tpL (A v) (1 : K →L[ℂ] K) ψ'⟫_ℂ).re := by
  rw [tpL_sum_left, sum_apply, inner_sum, Complex.re_sum]

private lemma compression_one_sub {H₁ H₂ K : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace (H₂ ⊗[ℂ] K)]
    (V : H₁ →ₗᵢ[ℂ] H₂ ⊗[ℂ] K) (P : H₂ →L[ℂ] H₂) :
    V.toContinuousLinearMap.adjoint ∘L tpL (1 - P) (1 : K →L[ℂ] K) ∘L
        V.toContinuousLinearMap =
      1 - V.toContinuousLinearMap.adjoint ∘L tpL P (1 : K →L[ℂ] K) ∘L
        V.toContinuousLinearMap := by
  have hid : tpL (1 : H₂ →L[ℂ] H₂) (1 : K →L[ℂ] K) = 1 := TensorProduct.mapL_id_id
  rw [tpL_sub_left, hid, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
  change V.toContinuousLinearMap.adjoint ∘L V.toContinuousLinearMap - _ = _
  rw [linearIsometry_adjoint_comp_self V]

private lemma stateSeminorm_compression_fin2 {r d s : ℕ} {ρ : Mat[r, r]}
    (V : ℂ^[r] →ₗᵢ[ℂ] ℂ^[d] ⊗[ℂ] ℂ^[s]) {M : Fin 2 → ℂ^[r] →L[ℂ] ℂ^[r]}
    (hsum : ∑ i : Fin 2, M i = 1) (P : ℂ^[d] →L[ℂ] ℂ^[d]) {ε' : ℝ}
    (hV : stateSeminorm ρ (clmToMatrix (M 0) -
      clmToMatrix (V.toContinuousLinearMap.adjoint ∘L tpL P idCLM[s] ∘L
        V.toContinuousLinearMap)) ≤ ε') (i : Fin 2) :
    stateSeminorm ρ (clmToMatrix (M i -
      V.toContinuousLinearMap.adjoint ∘L tpL (if i = 0 then P else 1 - P) idCLM[s] ∘L
        V.toContinuousLinearMap)) ≤ ε' := by
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · simpa [clmToMatrix_sub] using hV
  · have hM1 : M 1 = 1 - M 0 := eq_sub_of_add_eq' (by simpa [Fin.sum_univ_two] using hsum)
    have hneg : M 1 - V.toContinuousLinearMap.adjoint ∘L tpL (1 - P) idCLM[s] ∘L
          V.toContinuousLinearMap =
        -(M 0 - V.toContinuousLinearMap.adjoint ∘L tpL P idCLM[s] ∘L
          V.toContinuousLinearMap) := by
      rw [hM1, compression_one_sub V P]; abel
    rw [ite_eq_right (by decide), hneg,
      show ∀ T : ℂ^[r] →L[ℂ] ℂ^[r], clmToMatrix (-T) = -clmToMatrix T from
        fun T ↦ by simp [clmToMatrix_def], stateSeminorm_neg]
    simpa [clmToMatrix_sub] using hV

private lemma comp_tpL_one_opNorm_le_one {H₁ H₂ K : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace (H₂ ⊗[ℂ] K)]
    (V : H₁ →ₗᵢ[ℂ] H₂ ⊗[ℂ] K) {P : H₂ →L[ℂ] H₂} (hP : ‖P‖ ≤ 1) :
    ‖V.toContinuousLinearMap.adjoint ∘L tpL P (1 : K →L[ℂ] K) ∘L
        V.toContinuousLinearMap‖ ≤ 1 := by
  have hadj : ‖V.toContinuousLinearMap.adjoint‖ ≤ 1 :=
    (ContinuousLinearMap.adjoint.norm_map V.toContinuousLinearMap).trans_le
      (linearIsometry_opNorm_le_one V)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul hadj ((ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul ((norm_tensorL_one_right_le P).trans hP) (linearIsometry_opNorm_le_one V)
        (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
      (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

private lemma swapMid_comp_tpL {dA dB d sA sB : ℕ}
    (VA : ℂ^[dA] →ₗᵢ[ℂ] ℂ^[d] ⊗[ℂ] ℂ^[sA]) (VB : ℂ^[dB] →ₗᵢ[ℂ] ℂ^[d] ⊗[ℂ] ℂ^[sB])
    (A B : ℂ^[d] →L[ℂ] ℂ^[d]) :
    let V : ℂ^[dA] ⊗[ℂ] ℂ^[dB] →ₗᵢ[ℂ] (ℂ^[d] ⊗[ℂ] ℂ^[d]) ⊗[ℂ] (ℂ^[sA] ⊗[ℂ] ℂ^[sB]) :=
      (swapMid[d, sA, d, sB].toLinearIsometry).comp (tpIso VA VB)
    let cA := VA.toContinuousLinearMap.adjoint ∘L tpL A idCLM[sA] ∘L VA.toContinuousLinearMap
    let cB := VB.toContinuousLinearMap.adjoint ∘L tpL B idCLM[sB] ∘L VB.toContinuousLinearMap
    V.toContinuousLinearMap.adjoint ∘L
        tpL (tpL A B) (1 : (ℂ^[sA] ⊗[ℂ] ℂ^[sB]) →L[ℂ] (ℂ^[sA] ⊗[ℂ] ℂ^[sB])) ∘L
        V.toContinuousLinearMap = tpL cA cB := by
  intro V cA cB
  refine ContinuousLinearMap.ext fun z₂ ↦ ext_inner_left ℂ fun z₁ ↦ ?_
  induction z₁ using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [inner_add_left, h₁, h₂]
  | tmul a₁ b₁ =>
    induction z₂ using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, inner_add_right, h₁, h₂]
    | tmul a₂ b₂ =>
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
      have hV : ∀ (a : ℂ^[dA]) (b : ℂ^[dB]), V.toContinuousLinearMap (a ⊗ₜ[ℂ] b) =
          swapMid[d, sA, d, sB] (VA a ⊗ₜ[ℂ] VB b) := fun a b ↦ by
        simp [V, TensorProduct.mapIsometry_apply]
      have hid1 : (1 : (ℂ^[sA] ⊗[ℂ] ℂ^[sB]) →L[ℂ] (ℂ^[sA] ⊗[ℂ] ℂ^[sB])) =
          tpL idCLM[sA] idCLM[sB] := TensorProduct.mapL_id_id.symm
      have hswap : tpL (tpL A B) (1 : (ℂ^[sA] ⊗[ℂ] ℂ^[sB]) →L[ℂ] (ℂ^[sA] ⊗[ℂ] ℂ^[sB]))
            (swapMid[d, sA, d, sB] (VA a₂ ⊗ₜ[ℂ] VB b₂)) = swapMid[d, sA, d, sB]
            (tpL A idCLM[sA] (VA a₂) ⊗ₜ[ℂ] tpL B idCLM[sB] (VB b₂)) := by
        rw [hid1, ← tensorSwapMid_mapL A idCLM[sA] B idCLM[sB], TensorProduct.mapL_tmul]
      rw [hV a₁ b₁, hV a₂ b₂, hswap, LinearIsometryEquiv.inner_map_map, TensorProduct.inner_tmul,
        TensorProduct.mapL_tmul, TensorProduct.inner_tmul]
      simp only [cA, cB, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        LinearIsometry.coe_toContinuousLinearMap]

private lemma norm_sq_tpL_selfAdjoint {HA HB : Type*} [NormedAddCommGroup HA]
    [InnerProductSpace ℂ HA] [CompleteSpace HA] [NormedAddCommGroup HB]
    [InnerProductSpace ℂ HB] [CompleteSpace HB] [CompleteSpace (HA ⊗[ℂ] HB)]
    {A : HA →L[ℂ] HA} {B : HB →L[ℂ] HB} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (ψ : HA ⊗[ℂ] HB) : ‖tpL A B ψ‖ ^ 2 = (⟪ψ, tpL (A ^ 2) (B ^ 2) ψ⟫_ℂ).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
    TensorProduct.adjoint_mapL, ← ContinuousLinearMap.star_eq_adjoint, hA.star_eq,
    ← ContinuousLinearMap.star_eq_adjoint, hB.star_eq, ← ContinuousLinearMap.comp_apply,
    ← TensorProduct.mapL_comp, ← ContinuousLinearMap.mul_def, ← sq,
    ← ContinuousLinearMap.mul_def, ← sq]
  rfl

private lemma norm_sq_tpL_starProjection {HA HB : Type*} [NormedAddCommGroup HA]
    [InnerProductSpace ℂ HA] [CompleteSpace HA] [NormedAddCommGroup HB]
    [InnerProductSpace ℂ HB] [CompleteSpace HB] [CompleteSpace (HA ⊗[ℂ] HB)]
    {P : HA →L[ℂ] HA} {Q : HB →L[ℂ] HB} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (ψ : HA ⊗[ℂ] HB) : ‖tpL P Q ψ‖ ^ 2 = (⟪ψ, tpL P Q ψ⟫_ℂ).re := by
  rw [norm_sq_tpL_selfAdjoint hP.isSelfAdjoint hQ.isSelfAdjoint, sq, sq,
    hP.isIdempotentElem.eq, hQ.isIdempotentElem.eq]

private def tensorLeftIsometry {d r : ℕ} (e₀ : ℂ^[d]) (he₀ : ‖e₀‖ = 1) :
    ℂ^[r] →ₗᵢ[ℂ] ℂ^[d] ⊗[ℂ] ℂ^[r] where
  toLinearMap :=
    { toFun := fun u ↦ e₀ ⊗ₜ[ℂ] u
      map_add' := fun u₁ u₂ ↦ TensorProduct.tmul_add e₀ u₁ u₂
      map_smul' := fun c u ↦ TensorProduct.tmul_smul c e₀ u }
  norm_map' := fun u ↦ by
    rw [LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.norm_tmul, he₀, one_mul]

private lemma isLocalEpsDilation_canonicalProjSumStrategy {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) {ε₀ : ℝ} {sA sB : ℕ} (S : QuantumStrategy n n 2 2)
    (VA : ℂ^[S.dimA] →ₗᵢ[ℂ] ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[sA])
    (VB : ℂ^[S.dimB] →ₗᵢ[ℂ] ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[sB])
    (ψ_junk : ℂ^[sA] ⊗[ℂ] ℂ^[sB]) (hjunk : ‖ψ_junk‖ = 1)
    (hst : ‖swapMid[krsDen n (krsIndex hn hx), sA, krsDen n (krsIndex hn hx), sB]
        (tpIso VA VB S.state) -
      maxEntangledState (krsDen n (krsIndex hn hx)) ⊗ₜ[ℂ] ψ_junk‖ ≤ ε₀)
    (hmeas : ∀ (v w : Fin n) (i j : Fin 2),
      ‖swapMid[krsDen n (krsIndex hn hx), sA, krsDen n (krsIndex hn hx), sB]
          (tpIso VA VB (tpL (S.measA v i) (S.measB w j) S.state)) -
        (tpL (if i = 0 then matrixToCLM (canonicalProjSumMatrices hn hx v)
              else 1 - matrixToCLM (canonicalProjSumMatrices hn hx v))
            (if j = 0 then matrixToCLM (canonicalProjSumMatrices hn hx w)ᵀ
              else 1 - matrixToCLM (canonicalProjSumMatrices hn hx w)ᵀ)
            (maxEntangledState (krsDen n (krsIndex hn hx)))) ⊗ₜ[ℂ] ψ_junk‖ ≤ ε₀) :
    IsLocalEpsDilation ε₀ (canonicalProjSumStrategy hn hx) S := by
  refine isLocalEpsDilation_of_hilbertSpaces (S_tilde := canonicalProjSumStrategy hn hx)
    VA VB ψ_junk hjunk ?_ (fun v w i j ↦ ?_)
  · rw [canonicalProjSumStrategy_state]; exact hst
  · rw [canonicalProjSumStrategy_state, canonicalProjSumStrategy_measA_def,
      canonicalProjSumStrategy_measB_def]
    simp_rw [← matrixToCLM_canonicalProjSumMatrices hn hx v]
    exact hmeas v w i j

end OperatorAndTensorHelpers

section CaseZeroRobust

private lemma krs_zero_properties {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n)
    (hx0 : x = 0) :
    krsIndex hn hx = 0 ∧ krsDen n (krsIndex hn hx) = 1 ∧
      ∀ v : Fin n, canonicalProjSumMatrices hn hx v = 0 := by
  have hspec := krsIndex_spec hn hx
  have hl0 : krsIndex hn hx = 0 := by
    rcases eq_or_lt_of_le hn with rfl | hn4
    · exfalso; have hx' := hspec.2.1; rw [hspec.1 rfl, krsScalar_three_one, hx0] at hx'; linarith
    · exact (strictMono_krsScalar_of_four_le hn4).injective
        (by rw [← hspec.2.1, hx0, krsScalar_zero])
  refine ⟨hl0, by rw [hl0, krsDen_zero], fun v ↦ ?_⟩
  rw [canonicalProjSumMatrices_def, hl0, krsCanonicalProjections_zero, clmToMatrix_zero]

private lemma robustlySelfTests_case_zero {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n)
    (hx0 : x = 0) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ S : QuantumStrategy n n 2 2,
        correlationL1Dist S.correlation (canonicalProjSumCorrelation hn hx) ≤ δ →
        IsLocalEpsDilation ε₀ (canonicalProjSumStrategy hn hx) S := by
  let p_tilde := canonicalProjSumCorrelation hn hx
  let d := krsDen n (krsIndex hn hx)
  obtain ⟨_, hd1, hP0⟩ := krs_zero_properties hn hx hx0
  have hd_pos : 0 < d := (krsIndex_spec hn hx).2.2.1
  let i₀ : Fin d := ⟨0, hd_pos⟩
  let e₀ : ℂ^[d] := eFun[d] i₀
  have he₀ : ‖e₀‖ = 1 := (eFun[d]).orthonormal.1 i₀
  have hmax_eq : maxEntangledState d = e₀ ⊗ₜ[ℂ] e₀ := by
    rw [maxEntangledState_def, show (Real.sqrt d : ℂ) = 1 by rw [show d = 1 from hd1]; simp,
      div_one, one_smul]
    exact Finset.sum_eq_single i₀ (fun i _ hi ↦ False.elim (hi (Fin.ext (by omega))))
      (fun h ↦ (h (Finset.mem_univ i₀)).elim)
  have hP0_clm : ∀ v : Fin n, matrixToCLM (canonicalProjSumMatrices hn hx v) = 0 := fun v ↦ by
    rw [hP0 v, matrixToCLM_zero]
  have hQ0_clm : ∀ w : Fin n, matrixToCLM (canonicalProjSumMatrices hn hx w)ᵀ = 0 := fun w ↦ by
    rw [hP0 w, Matrix.transpose_zero, matrixToCLM_zero]
  refine ⟨ε₀ ^ 2 / 9, by positivity, fun S hdist ↦ ?_⟩
  let VA := tensorLeftIsometry (r := S.dimA) e₀ he₀
  let VB := tensorLeftIsometry (r := S.dimB) e₀ he₀
  have hswap : ∀ z : ℂ^[S.dimA] ⊗[ℂ] ℂ^[S.dimB],
      swapMid[d, S.dimA, d, S.dimB] (tpIso VA VB z) = maxEntangledState d ⊗ₜ[ℂ] z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      rw [TensorProduct.mapIsometry_apply, TensorProduct.map_tmul]
      change swapMid[d, S.dimA, d, S.dimB] ((e₀ ⊗ₜ[ℂ] a) ⊗ₜ[ℂ] (e₀ ⊗ₜ[ℂ] b)) = _
      rw [tensorSwapMid_tmul, ← hmax_eq]
    | add _ _ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂, TensorProduct.tmul_add]
  have hsqrt_δ : Real.sqrt (ε₀ ^ 2 / 9) = ε₀ / 3 := by
    rw [show ε₀ ^ 2 / 9 = (ε₀ / 3) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> simp
  have hp_zero : ∀ v w : Fin n, ∀ i j : Fin 2, ¬(i = 1 ∧ j = 1) → p_tilde v w i j = 0 := by
    intro v w i j hij
    obtain ⟨h_eq, h_ne⟩ := canonicalProjSumCorrelation_table hn hx v w
    by_cases hvw : v = w
    · obtain ⟨h00, h01, h10, _⟩ := h_eq hvw
      rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
      · change canonicalProjSumCorrelation hn hx v w 0 0 = 0; rw [h00, hx0, zero_div]
      · exact h01
      · exact h10
      · exact absurd ⟨rfl, rfl⟩ hij
    · obtain ⟨h00, h01, h10, _⟩ := h_ne hvw
      have h00' : canonicalProjSumCorrelation hn hx v w 0 0 = 0 := by rw [h00, hx0]; ring
      rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
      · exact h00'
      · change canonicalProjSumCorrelation hn hx v w 0 1 = 0; rw [h01, h00', hx0]; ring
      · change canonicalProjSumCorrelation hn hx v w 1 0 = 0; rw [h10, h00', hx0]; ring
      · exact absurd ⟨rfl, rfl⟩ hij
  have hcorr_le : ∀ v w : Fin n, ∀ i j : Fin 2, ¬(i = 1 ∧ j = 1) →
      S.correlation v w i j ≤ ε₀ ^ 2 / 9 := fun v w i j hij ↦ by
    have h0 := (abs_sub_le_correlationL1Dist S.correlation p_tilde v w i j).trans hdist
    rwa [hp_zero v w i j hij, sub_zero, abs_of_nonneg (S.correlation_nonneg v w i j)] at h0
  have hnorm_meas_le : ∀ v w : Fin n, ∀ i j : Fin 2, ¬(i = 1 ∧ j = 1) →
      ‖tpL (S.measA v i) (S.measB w j) S.state‖ ≤ ε₀ / 3 := fun v w i j hij ↦ by
    rw [← hsqrt_δ]
    exact Real.le_sqrt_of_sq_le ((S.norm_sq_tensor_meas_le v w i j).trans (hcorr_le v w i j hij))
  refine isLocalEpsDilation_canonicalProjSumStrategy hn hx S VA VB S.state S.norm_state
    (by rw [hswap S.state, sub_self, norm_zero]; exact hε₀.le) (fun v w i j ↦ ?_)
  rw [hswap]
  by_cases hij : i = 1 ∧ j = 1
  · rcases hij with ⟨rfl, rfl⟩
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte, hP0_clm, hQ0_clm, sub_zero]
    dsimp only [d]
    have hid : tpL idCLM[krsDen n (krsIndex hn hx)] idCLM[krsDen n (krsIndex hn hx)] = 1 :=
      TensorProduct.mapL_id_id
    rw [hid, one_apply_eq_self, ← TensorProduct.tmul_sub, TensorProduct.norm_tmul,
      norm_maxEntangledState hd_pos, one_mul]
    have hA1 : S.measA v 1 = 1 - S.measA v 0 :=
      eq_sub_of_add_eq' (by simpa [Fin.sum_univ_two] using S.sum_measA v)
    have hB1 : S.measB w 1 = 1 - S.measB w 0 :=
      eq_sub_of_add_eq' (by simpa [Fin.sum_univ_two] using S.sum_measB w)
    have hsplit : tpL (S.measA v 1) (S.measB w 1) S.state - S.state =
        -(tpL (S.measA v 0) idCLM[S.dimB] S.state) -
          tpL (S.measA v 1) (S.measB w 0) S.state := by
      have hidS : tpL idCLM[S.dimA] idCLM[S.dimB] = 1 := TensorProduct.mapL_id_id
      rw [hB1, tpL_sub_right, sub_apply, hA1, tpL_sub_left, sub_apply, hidS, one_apply_eq_self]
      abel
    have hmA_le : S.marginalA v 0 ≤ ε₀ ^ 2 / 9 := by
      rw [S.marginalA_eq_sum v w 0, Fin.sum_univ_two]
      have hsum_row : S.correlation v w 0 0 + S.correlation v w 0 1 ≤
          ∑ i : Fin 2, ∑ j : Fin 2, |S.correlation v w i j - p_tilde v w i j| := by
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [hp_zero v w 0 0 (by decide), hp_zero v w 0 1 (by decide), sub_zero,
          abs_of_nonneg (S.correlation_nonneg v w _ _)]
        linarith [abs_nonneg (S.correlation v w 1 0 - p_tilde v w 1 0),
          abs_nonneg (S.correlation v w 1 1 - p_tilde v w 1 1)]
      exact hsum_row.trans ((sum_double_le_correlationL1Dist S.correlation p_tilde v w).trans hdist)
    have hterm1 : ‖tpL (S.measA v 0) idCLM[S.dimB] S.state‖ ≤ ε₀ / 3 := by
      rw [← hsqrt_δ]
      exact Real.le_sqrt_of_sq_le ((S.norm_sq_tensor_measA_le v 0).trans hmA_le)
    rw [hsplit]
    exact (norm_sub_le _ _).trans (by rw [norm_neg]; linarith [hnorm_meas_le v w 1 0 (by decide)])
  · have hzero : tpL (if i = 0 then matrixToCLM (canonicalProjSumMatrices hn hx v)
          else 1 - matrixToCLM (canonicalProjSumMatrices hn hx v))
        (if j = 0 then matrixToCLM (canonicalProjSumMatrices hn hx w)ᵀ
          else 1 - matrixToCLM (canonicalProjSumMatrices hn hx w)ᵀ)
        (maxEntangledState d) = 0 := by
      rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl <;>
        first | exact absurd ⟨rfl, rfl⟩ hij | simp [hP0_clm v, hQ0_clm w]
    rw [hzero, TensorProduct.zero_tmul, sub_zero, TensorProduct.norm_tmul,
      norm_maxEntangledState hd_pos, one_mul]
    exact (hnorm_meas_le v w i j hij).trans (by linarith)

end CaseZeroRobust

section CasePosRobust

private lemma krs_pos_properties {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n)
    (hx_pos : 0 < x) : 1 < x ∧ x ≤ (n : ℝ) ∧ 2 ≤ krsDen n (krsIndex hn hx) := by
  have hspec := krsIndex_spec hn hx
  rcases eq_or_lt_of_le hn with rfl | hn4
  · have hl1 : krsIndex hn hx = 1 := hspec.1 rfl
    have hx_eq : x = 3 / 2 := by rw [hspec.2.1, hl1, krsScalar_three_one]
    have hd_eq : krsDen 3 (krsIndex hn hx) = 2 := by rw [hl1, krsDen_three_one]
    refine ⟨?_, ?_, by omega⟩ <;> [norm_num [hx_eq]; norm_num [hx_eq]]
  · have hl_ne : krsIndex hn hx ≠ 0 := fun hl0 ↦ by
      have hx0 : x = 0 := by rw [hspec.2.1, hl0, krsScalar_zero]
      linarith
    have hx1 : 1 < krsScalar n 1 := by
      rw [krsScalar_succ_of_four_le hn4 0, krsScalar_zero, sub_zero]
      have hn4' : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      have : (0 : ℝ) < 1 / ((n : ℝ) - 1) := one_div_pos.mpr (by linarith)
      linarith
    have hx_gt : 1 < x := hx1.trans_le
      (hspec.2.1 ▸ (strictMono_krsScalar_of_four_le hn4).monotone (Nat.pos_of_ne_zero hl_ne))
    have hx_le : x ≤ (n : ℝ) := by
      have hlt := krsScalar_lt_sub_one_of_four_le hn4 (krsIndex hn hx)
      rw [← hspec.2.1] at hlt; linarith
    have hd2 : 2 ≤ krsDen n (krsIndex hn hx) := by
      by_contra hd1
      have hd_eq : krsDen n (krsIndex hn hx) = 1 := by have hd_pos := hspec.2.2.1; omega
      have hb_lt := krsNum_lt_two_mul_krsDen_of_four_le hn4 (krsIndex hn hx)
      rw [hd_eq] at hb_lt
      have hx_le1 : x ≤ 1 := by
        rw [hspec.2.1, krsScalar_def, hd_eq, Nat.cast_one, div_one]
        exact_mod_cast (by omega : krsNum n (krsIndex hn hx) ≤ 1)
      linarith
    exact ⟨hx_gt, hx_le, hd2⟩

private lemma exists_spectral_gap_projSum {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) (hx_pos : 0 < x) :
    let d := krsDen n (krsIndex hn hx)
    let N_tilde := canonicalTensorOp (canonicalProjSumMatrices hn hx)
    let N_dim := Module.finrank ℂ (ℂ^[d] ⊗[ℂ] ℂ^[d])
    ∃ (bN : OrthonormalBasis (Fin N_dim) ℂ (ℂ^[d] ⊗[ℂ] ℂ^[d])) (μ : Fin N_dim → ℝ)
      (lam2 : ℝ),
      lam2 < x ∧ (∀ k, N_tilde (bN k) = (μ k : ℂ) • bN k) ∧ (∀ k, μ k = x ∨ μ k ≤ lam2) ∧
      ∀ k, rankOne ℂ (maxEntangledState d) (maxEntangledState d) (bN k) =
        if μ k = x then bN k else 0 := by
  intro d N_tilde N_dim
  obtain ⟨_, _, hd2⟩ := krs_pos_properties hn hx hx_pos
  have hd_pos : 0 < d := (krsIndex_spec hn hx).2.2.1
  obtain ⟨hN_phi, hN_pos, hN_le, _, hN_eig⟩ := max_eigenvalue_projSum_tensor hn hx
    (canonicalProjSumMatrices_isStarProjection hn hx) (canonicalProjSumMatrices_sum hn hx)
  let bN : OrthonormalBasis (Fin N_dim) ℂ (ℂ^[d] ⊗[ℂ] ℂ^[d]) :=
    hN_pos.isSymmetric.eigenvectorBasis rfl
  let μ : Fin N_dim → ℝ := hN_pos.isSymmetric.eigenvalues rfl
  have hbN : ∀ k, N_tilde (bN k) = (μ k : ℂ) • bN k := hN_pos.isSymmetric.apply_eigenvectorBasis rfl
  have hμ_le : ∀ k, μ k ≤ x := fun k ↦ by
    have h1 := hN_le.re_inner_nonneg_right (bN k)
    have hbk : ⟪bN k, bN k⟫_ℂ = 1 := (orthonormal_iff_ite.mp bN.orthonormal k k).trans (by simp)
    rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, hbN k, inner_smul_right,
      inner_smul_right, hbk, mul_one, mul_one, RCLike.re_to_complex, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_re] at h1
    linarith
  have hN_dim : N_dim = d * d := by
    dsimp only [N_dim]; rw [Module.finrank_tensorProduct, finrank_euclideanSpace_fin]
  have h4_le : 4 ≤ N_dim := by rw [hN_dim]; nlinarith
  let sBot : Finset (Fin N_dim) := Finset.univ.filter (fun k ↦ μ k ≠ x)
  have hsBot : sBot.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall : ∀ k : Fin N_dim, μ k = x := fun k ↦ by
      by_contra hne
      have hmem : k ∈ sBot := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩
      rw [hempty] at hmem; exact Finset.notMem_empty k hmem
    let k₀ : Fin N_dim := ⟨0, by omega⟩; let k₁ : Fin N_dim := ⟨1, by omega⟩
    have hk_ne : k₀ ≠ k₁ := by simp [k₀, k₁, Fin.ext_iff]
    obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp (show bN k₀ ∈ Submodule.span ℂ
      {maxEntangledState d} by rw [← SetLike.mem_coe, ← hN_eig, Set.mem_ofPred_eq, hbN k₀, hall k₀])
    obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp (show bN k₁ ∈ Submodule.span ℂ
      {maxEntangledState d} by rw [← SetLike.mem_coe, ← hN_eig, Set.mem_ofPred_eq, hbN k₁, hall k₁])
    have hne0 : ∀ (k : Fin N_dim) (c : ℂ), bN k = c • maxEntangledState d → c ≠ 0 :=
      fun k c hc hz ↦ by
        have h1 := bN.orthonormal.1 k; rw [hc, hz, zero_smul, norm_zero] at h1; exact zero_ne_one h1
    have horth : ⟪bN k₀, bN k₁⟫_ℂ = 0 := by
      rw [orthonormal_iff_ite.mp bN.orthonormal k₀ k₁,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk_ne)]
    rw [← hc₀, ← hc₁, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K (maxEntangledState d), norm_maxEntangledState hd_pos] at horth
    simp only [one_pow, RCLike.ofReal_one, mul_one, mul_eq_zero, map_eq_zero] at horth
    rcases horth with h0 | h1
    · exact hne0 k₀ c₀ hc₀.symm h0
    · exact hne0 k₁ c₁ hc₁.symm h1
  let lam2 : ℝ := sBot.sup' hsBot μ
  have hlam2_lt : lam2 < x :=
    (Finset.sup'_lt_iff hsBot).mpr fun k hk ↦ lt_of_le_of_ne (hμ_le k) (Finset.mem_filter.mp hk).2
  have hμ_dich : ∀ k, μ k = x ∨ μ k ≤ lam2 := fun k ↦ by
    by_cases hk : μ k = x <;> [exact Or.inl hk;
      exact Or.inr (Finset.le_sup' μ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩))]
  have hrank : ∀ k, rankOne ℂ (maxEntangledState d) (maxEntangledState d) (bN k) =
      if μ k = x then bN k else 0 := fun k ↦ by
    by_cases hk : μ k = x
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hk).elim]
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (show bN k ∈ Submodule.span ℂ
        {maxEntangledState d} by rw [← SetLike.mem_coe, ← hN_eig, Set.mem_ofPred_eq, hbN k, hk])
      have hφφ : ⟪maxEntangledState d, maxEntangledState d⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K (maxEntangledState d), norm_maxEntangledState hd_pos]
        norm_num
      rw [← hc, rankOne_apply, inner_smul_right, hφφ, mul_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
      have hsymm : ⟪N_tilde (maxEntangledState d), bN k⟫_ℂ =
          ⟪maxEntangledState d, N_tilde (bN k)⟫_ℂ :=
        hN_pos.isSymmetric (maxEntangledState d) (bN k)
      change ⟪N_tilde (maxEntangledState (krsDen n (krsIndex hn hx))), bN k⟫_ℂ =
          ⟪maxEntangledState (krsDen n (krsIndex hn hx)), N_tilde (bN k)⟫_ℂ at hsymm
      rw [hN_phi, hbN k, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hsymm
      have hdiff : ((x : ℂ) - (μ k : ℂ)) * ⟪maxEntangledState d, bN k⟫_ℂ = 0 := by
        linear_combination hsymm
      have hne : (x : ℂ) - (μ k : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (Complex.ofReal_injective.ne (Ne.symm hk))
      rw [rankOne_apply, (mul_eq_zero.mp hdiff).resolve_left hne, zero_smul]
  exact ⟨bN, μ, lam2, hlam2_lt, hbN, hμ_dich, hrank⟩

private lemma exists_epsPrime {ε₀ g M : ℝ} (hε₀ : 0 < ε₀) (hε₀1 : ε₀ ≤ 1)
    (hg : 0 < g) (hM : 0 < M) :
    ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ 1 ∧ M * ε' / g < 1 ∧ Real.sqrt (2 * M * ε' / g) ≤ ε₀ ∧
      2 * ε' + Real.sqrt (2 * M * ε' / g) +
        Real.sqrt (5 * ε' + 4 * Real.sqrt ε' + 2 * Real.sqrt (2 * M * ε' / g)) ≤ ε₀ := by
  let ε' := min (ε₀ ^ 2 / 135) (min (ε₀ ^ 4 / 11664) (g * ε₀ ^ 4 / (5832 * M)))
  have hε'_pos : 0 < ε' := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε'_1 : ε' ≤ ε₀ ^ 2 / 135 := min_le_left _ _
  have hε'_2 : ε' ≤ ε₀ ^ 4 / 11664 := (min_le_right _ _).trans (min_le_left _ _)
  have hε'_3 : ε' ≤ g * ε₀ ^ 4 / (5832 * M) := (min_le_right _ _).trans (min_le_right _ _)
  have hε₀_sq_le : ε₀ ^ 2 ≤ ε₀ := by nlinarith
  have hsqrt_ε' : Real.sqrt ε' ≤ ε₀ ^ 2 / 108 := by
    rw [Real.sqrt_le_left (by positivity)]
    linarith [show (ε₀ ^ 2 / 108) ^ 2 = ε₀ ^ 4 / 11664 by ring]
  let β := Real.sqrt (2 * M * ε' / g)
  have hβ_sq : 2 * M * ε' / g ≤ (ε₀ ^ 2 / 54) ^ 2 := by
    rw [div_le_iff₀ hg]
    calc 2 * M * ε' ≤ 2 * M * (g * ε₀ ^ 4 / (5832 * M)) :=
          mul_le_mul_of_nonneg_left hε'_3 (by positivity)
      _ = (ε₀ ^ 2 / 54) ^ 2 * g := by field_simp [hM.ne']; ring
  have hβ_le : β ≤ ε₀ ^ 2 / 54 := (Real.sqrt_le_left (by positivity)).mpr hβ_sq
  have hMε'_lt : M * ε' / g < 1 := by
    have h1 : (ε₀ ^ 2 / 54) ^ 2 ≤ (1 / 54 : ℝ) ^ 2 :=
      (sq_le_sq₀ (by positivity) (by norm_num)).mpr (by linarith)
    linarith [show 2 * (M * ε' / g) = 2 * M * ε' / g by ring]
  have hrad_le : Real.sqrt (5 * ε' + 4 * Real.sqrt ε' + 2 * β) ≤ ε₀ / 3 := by
    rw [Real.sqrt_le_left (by positivity)]
    linarith [show (ε₀ / 3) ^ 2 = ε₀ ^ 2 / 9 by ring]
  exact ⟨ε', hε'_pos, hε'_1.trans (by nlinarith), hMε'_lt, hβ_le.trans (by linarith),
    by linarith [hβ_le.trans (by linarith : ε₀ ^ 2 / 54 ≤ ε₀ / 3)]⟩

private lemma extract_junk_state {d : ℕ} {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] (hd : 0 < d) {N_dim : ℕ}
    (bN : OrthonormalBasis (Fin N_dim) ℂ (ℂ^[d] ⊗[ℂ] ℂ^[d])) (μ : Fin N_dim → ℝ)
    {T : (ℂ^[d] ⊗[ℂ] ℂ^[d]) →L[ℂ] (ℂ^[d] ⊗[ℂ] ℂ^[d])}
    {lam1 lam2 : ℝ} (hgap : lam2 < lam1)
    (hT : ∀ k, T (bN k) = (μ k : ℂ) • bN k) (hμ : ∀ k, μ k = lam1 ∨ μ k ≤ lam2)
    (hrank : ∀ k, rankOne ℂ (maxEntangledState d) (maxEntangledState d) (bN k) =
      if μ k = lam1 then bN k else 0)
    {ψ' : (ℂ^[d] ⊗[ℂ] ℂ^[d]) ⊗[ℂ] K} (hψ' : ‖ψ'‖ = 1)
    {ε' M : ℝ} (hε' : 0 ≤ ε') (hM : 0 ≤ M) (hgap_lt : M * ε' / (lam1 - lam2) < 1)
    (hT_exp : lam1 - M * ε' ≤ (⟪ψ', tpL T (1 : K →L[ℂ] K) ψ'⟫_ℂ).re) :
    ∃ ψ_junk : K, ‖ψ_junk‖ = 1 ∧
      ‖ψ' - maxEntangledState d ⊗ₜ[ℂ] ψ_junk‖ ≤ Real.sqrt (2 * M * ε' / (lam1 - lam2)) := by
  have : CompleteSpace K := FiniteDimensional.completeSpace ℂ K
  have : CompleteSpace ((ℂ^[d] ⊗[ℂ] ℂ^[d]) ⊗[ℂ] K) := FiniteDimensional.completeSpace ℂ _
  let b := bN.tensorProduct (stdOrthonormalBasis ℂ K)
  let φ_d := maxEntangledState d
  let P_d : (ℂ^[d] ⊗[ℂ] ℂ^[d]) →L[ℂ] (ℂ^[d] ⊗[ℂ] ℂ^[d]) := rankOne ℂ φ_d φ_d
  let Q : ((ℂ^[d] ⊗[ℂ] ℂ^[d]) ⊗[ℂ] K) →L[ℂ] ((ℂ^[d] ⊗[ℂ] ℂ^[d]) ⊗[ℂ] K) :=
    tpL P_d (1 : K →L[ℂ] K)
  have hQ_proj : IsStarProjection Q :=
    isStarProjection_tpL_one (isStarProjection_rankOne_self (norm_maxEntangledState hd))
  have hTK : ∀ p : Fin N_dim × Fin (Module.finrank ℂ K),
      tpL T (1 : K →L[ℂ] K) (b p) = (μ p.1 : ℂ) • b p := fun ⟨k, l⟩ ↦ by
    simp only [b, OrthonormalBasis.tensorProduct_apply, TensorProduct.mapL_tmul, hT k,
      one_apply_eq_self, TensorProduct.smul_tmul']
  have hQK : ∀ p : Fin N_dim × Fin (Module.finrank ℂ K),
      Q (b p) = if μ p.1 = lam1 then b p else 0 := fun ⟨k, l⟩ ↦ by
    dsimp only [Q, P_d, φ_d, b]
    rw [OrthonormalBasis.tensorProduct_apply, TensorProduct.mapL_tmul, one_apply_eq_self, hrank k]
    split_ifs <;> simp
  have hα_sq := approx_eigenspace_proj_norm_sq b (fun p ↦ μ p.1) hTK hgap
    (fun p ↦ hμ p.1) hQK hψ' (mul_nonneg hM hε') hT_exp
  let α := ‖Q ψ'‖
  have hα_pos : 0 < α :=
    lt_of_le_of_ne (norm_nonneg _) (sq_pos_iff.mp (lt_of_lt_of_le (sub_pos.mpr hgap_lt) hα_sq)).symm
  have hpyth : 1 = α ^ 2 + ‖(1 - Q) ψ'‖ ^ 2 := by
    have hp := norm_sq_eq_proj_add_one_sub hQ_proj ψ'; rwa [hψ', one_pow] at hp
  have hα_le : α ≤ 1 := by
    have hsq : α ^ 2 ≤ 1 := by linarith [sq_nonneg ‖(1 - Q) ψ'‖]
    nlinarith [norm_nonneg (Q ψ')]
  have hQ_span_all : ∀ z : (ℂ^[d] ⊗[ℂ] ℂ^[d]) ⊗[ℂ] K, ∃ w : K, Q z = φ_d ⊗ₜ[ℂ] w := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      refine ⟨⟪φ_d, u⟫_ℂ • v, ?_⟩
      simp only [Q, P_d, TensorProduct.mapL_tmul, one_apply_eq_self, rankOne_apply,
        TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    | add _ _ hz₁ hz₂ =>
      obtain ⟨w₁, hw₁⟩ := hz₁; obtain ⟨w₂, hw₂⟩ := hz₂
      exact ⟨w₁ + w₂, by rw [map_add, hw₁, hw₂, TensorProduct.tmul_add]⟩
  obtain ⟨w, hw⟩ := hQ_span_all ψ'
  let ψ_junk : K := ((α⁻¹ : ℝ) : ℂ) • w
  have hw_norm : ‖w‖ = α := by
    have h1 : α = ‖φ_d ⊗ₜ[ℂ] w‖ := congrArg norm hw
    rw [TensorProduct.norm_tmul, norm_maxEntangledState hd, one_mul] at h1; exact h1.symm
  have hjunk_norm : ‖ψ_junk‖ = 1 := by
    dsimp only [ψ_junk]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le),
      hw_norm, inv_mul_cancel₀ hα_pos.ne']
  have htar_eq : φ_d ⊗ₜ[ℂ] ψ_junk = ((α⁻¹ : ℝ) : ℂ) • Q ψ' := by
    dsimp only [ψ_junk]; rw [TensorProduct.tmul_smul, hw]
  have horth : ⟪(1 - Q) ψ', (1 - ((α⁻¹ : ℝ) : ℂ)) • Q ψ'⟫_ℂ = 0 := by
    rw [inner_smul_right (𝕜 := ℂ)]
    have h0 : ⟪(1 - Q) ψ', Q ψ'⟫_ℂ = 0 := calc
      ⟪(1 - Q) ψ', Q ψ'⟫_ℂ = ⟪(1 - Q) ψ', Q.adjoint ψ'⟫_ℂ := by
          rw [← ContinuousLinearMap.star_eq_adjoint, hQ_proj.isSelfAdjoint.star_eq]
      _ = ⟪(Q * (1 - Q)) ψ', ψ'⟫_ℂ := by
          rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
      _ = 0 := by rw [hQ_proj.isIdempotentElem.mul_one_sub_self, zero_apply, inner_zero_left]
    rw [h0, mul_zero]
  have hdiff_eq : ψ' - φ_d ⊗ₜ[ℂ] ψ_junk = (1 - Q) ψ' + (1 - ((α⁻¹ : ℝ) : ℂ)) • Q ψ' := by
    rw [htar_eq, sub_apply, one_apply_eq_self]; module
  have hdiff_sq : ‖ψ' - φ_d ⊗ₜ[ℂ] ψ_junk‖ ^ 2 = 2 * (1 - α) := by
    rw [hdiff_eq, norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero, norm_smul, mul_pow]
    have hnorm_c : ‖1 - ((α⁻¹ : ℝ) : ℂ)‖ = ‖(1 - α⁻¹ : ℝ)‖ := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
    rw [hnorm_c, Real.norm_eq_abs, sq_abs]
    have h1mQ : ‖(1 - Q) ψ'‖ ^ 2 = 1 - α ^ 2 := by linarith
    have h2nd : (1 - α⁻¹) ^ 2 * α ^ 2 = (α - 1) ^ 2 := by field_simp [hα_pos.ne']
    change ‖(1 - Q) ψ'‖ ^ 2 + (1 - α⁻¹) ^ 2 * α ^ 2 = 2 * (1 - α)
    rw [h1mQ, h2nd]; ring
  have hdiff_le_sq : ‖ψ' - φ_d ⊗ₜ[ℂ] ψ_junk‖ ^ 2 ≤ 2 * M * ε' / (lam1 - lam2) := by
    rw [hdiff_sq]
    have h1_sub : 1 - α ≤ 1 - α ^ 2 := by nlinarith [sub_nonneg.mpr hα_le]
    linarith [show 2 * (M * ε' / (lam1 - lam2)) = 2 * M * ε' / (lam1 - lam2) by ring]
  exact ⟨ψ_junk, hjunk_norm, Real.le_sqrt_of_sq_le hdiff_le_sq⟩

private lemma approx_meas_sq_norm_diff {n d sA sB : ℕ} (S : QuantumStrategy n n 2 2)
    (V : ℂ^[S.dimA] ⊗[ℂ] ℂ^[S.dimB] →ₗᵢ[ℂ] (ℂ^[d] ⊗[ℂ] ℂ^[d]) ⊗[ℂ] (ℂ^[sA] ⊗[ℂ] ℂ^[sB]))
    {ε' : ℝ}
    (hsqA : ∀ (v : Fin n) (i : Fin 2), stateSeminorm (reducedDensityLeft S.state)
      (clmToMatrix (S.measA v i) - clmToMatrix (S.measA v i) ^ 2) ≤ 2 * Real.sqrt ε')
    (hsqB : ∀ (w : Fin n) (j : Fin 2), stateSeminorm (reducedDensityRight S.state)
      (clmToMatrix (S.measB w j) - clmToMatrix (S.measB w j) ^ 2) ≤ 2 * Real.sqrt ε')
    (v w : Fin n) (i j : Fin 2) :
    |‖V (tpL (S.measA v i) (S.measB w j) S.state)‖ ^ 2 - S.correlation v w i j| ≤
      4 * Real.sqrt ε' := by
  have hnorm_sq : ‖V (tpL (S.measA v i) (S.measB w j) S.state)‖ ^ 2 =
      (⟪S.state, tpL (S.measA v i ^ 2) (S.measB w j ^ 2) S.state⟫_ℂ).re := by
    rw [V.norm_map]
    exact norm_sq_tpL_selfAdjoint (S.isPositive_measA v i).isSelfAdjoint
      (S.isPositive_measB w j).isSelfAdjoint S.state
  rw [hnorm_sq, S.correlation_apply, ← Complex.sub_re, ← inner_sub_right]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hle := expectation_tensor_sub_le_clm S.state (S.measA v i ^ 2) (S.measA v i)
    (S.measB w j ^ 2) (S.measB w j)
  have hA_diff : stateSeminorm (reducedDensityLeft S.state)
      (clmToMatrix (S.measA v i ^ 2 - S.measA v i)) ≤ 2 * Real.sqrt ε' := by
    rw [clmToMatrix_sub, clmToMatrix_pow, stateSeminorm_sub_comm]; exact hsqA v i
  have hB_diff : stateSeminorm (reducedDensityRight S.state)
      (clmToMatrix (S.measB w j ^ 2 - S.measB w j)) ≤ 2 * Real.sqrt ε' := by
    rw [clmToMatrix_sub, clmToMatrix_pow, stateSeminorm_sub_comm]; exact hsqB w j
  have hB_adj : stateSeminorm (reducedDensityRight S.state)
      (clmToMatrix (S.measB w j).adjoint) ≤ 1 := by
    refine (stateSeminorm_le_opNorm (isDensityMatrix_reducedDensityRight S.norm_state) _).trans ?_
    rw [matrixToCLM_clmToMatrix, ContinuousLinearMap.adjoint.norm_map]
    exact S.norm_measB_le_one w j
  have hA2_adj : stateSeminorm (reducedDensityLeft S.state)
      (clmToMatrix (S.measA v i ^ 2).adjoint) ≤ 1 := by
    refine (stateSeminorm_le_opNorm (isDensityMatrix_reducedDensityLeft S.norm_state) _).trans ?_
    rw [matrixToCLM_clmToMatrix, ContinuousLinearMap.adjoint.norm_map, sq,
      ContinuousLinearMap.mul_def]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (S.norm_measA_le_one v i) (S.norm_measA_le_one v i)
        (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
  exact hle.trans <| (add_le_add
    (mul_le_mul hA_diff hB_adj (stateSeminorm_nonneg _ _) (by positivity))
    (mul_le_mul hB_diff hA2_adj (stateSeminorm_nonneg _ _) (by positivity))).trans_eq (by ring)

private lemma approx_meas_pair_of_compression {n d sA sB : ℕ} (hd : 0 < d)
    (P0 Q0 : Fin n → ℂ^[d] →L[ℂ] ℂ^[d]) (hP0 : ∀ v, IsStarProjection (P0 v))
    (hQ0 : ∀ w, IsStarProjection (Q0 w))
    (hP0_norm : ∀ (v : Fin n) (i : Fin 2), ‖if i = 0 then P0 v else 1 - P0 v‖ ≤ 1)
    (hQ0_norm : ∀ (w : Fin n) (j : Fin 2), ‖if j = 0 then Q0 w else 1 - Q0 w‖ ≤ 1)
    (S : QuantumStrategy n n 2 2)
    (VA : ℂ^[S.dimA] →ₗᵢ[ℂ] ℂ^[d] ⊗[ℂ] ℂ^[sA]) (VB : ℂ^[S.dimB] →ₗᵢ[ℂ] ℂ^[d] ⊗[ℂ] ℂ^[sB])
    (ψ_junk : ℂ^[sA] ⊗[ℂ] ℂ^[sB]) (hjunk_norm : ‖ψ_junk‖ = 1)
    {ε' β ε₀ : ℝ} (hε' : 0 ≤ ε') (hβ : 0 ≤ β)
    (hψ_close : ‖swapMid[d, sA, d, sB] (tpIso VA VB S.state) -
      maxEntangledState d ⊗ₜ[ℂ] ψ_junk‖ ≤ β)
    (hVA : ∀ v : Fin n, stateSeminorm (reducedDensityLeft S.state) (clmToMatrix (S.measA v 0) -
      clmToMatrix (VA.toContinuousLinearMap.adjoint ∘L tpL (P0 v) idCLM[sA] ∘L
        VA.toContinuousLinearMap)) ≤ ε')
    (hVB : ∀ w : Fin n, stateSeminorm (reducedDensityRight S.state) (clmToMatrix (S.measB w 0) -
      clmToMatrix (VB.toContinuousLinearMap.adjoint ∘L tpL (Q0 w) idCLM[sB] ∘L
        VB.toContinuousLinearMap)) ≤ ε')
    (hcorr_diff : ∀ (v w : Fin n) (i j : Fin 2),
      |S.correlation v w i j - (⟪maxEntangledState d,
        tpL (if i = 0 then P0 v else 1 - P0 v) (if j = 0 then Q0 w else 1 - Q0 w)
          (maxEntangledState d)⟫_ℂ).re| ≤ ε')
    (hsqA : ∀ (v : Fin n) (i : Fin 2), stateSeminorm (reducedDensityLeft S.state)
      (clmToMatrix (S.measA v i) - clmToMatrix (S.measA v i) ^ 2) ≤ 2 * Real.sqrt ε')
    (hsqB : ∀ (w : Fin n) (j : Fin 2), stateSeminorm (reducedDensityRight S.state)
      (clmToMatrix (S.measB w j) - clmToMatrix (S.measB w j) ^ 2) ≤ 2 * Real.sqrt ε')
    (hbound : 2 * ε' + β + Real.sqrt (5 * ε' + 4 * Real.sqrt ε' + 2 * β) ≤ ε₀)
    (v w : Fin n) (i j : Fin 2) :
    ‖swapMid[d, sA, d, sB] (tpIso VA VB (tpL (S.measA v i) (S.measB w j) S.state)) -
      (tpL (if i = 0 then P0 v else 1 - P0 v) (if j = 0 then Q0 w else 1 - Q0 w)
        (maxEntangledState d)) ⊗ₜ[ℂ] ψ_junk‖ ≤ ε₀ := by
  let P_i := if i = 0 then P0 v else 1 - P0 v
  let Q_j := if j = 0 then Q0 w else 1 - Q0 w
  let φ_d := maxEntangledState d
  let V : ℂ^[S.dimA] ⊗[ℂ] ℂ^[S.dimB] →ₗᵢ[ℂ] (ℂ^[d] ⊗[ℂ] ℂ^[d]) ⊗[ℂ] (ℂ^[sA] ⊗[ℂ] ℂ^[sB]) :=
    (swapMid[d, sA, d, sB].toLinearIsometry).comp (tpIso VA VB)
  let cA : (ℂ^[d] →L[ℂ] ℂ^[d]) → (ℂ^[S.dimA] →L[ℂ] ℂ^[S.dimA]) := fun A ↦
    VA.toContinuousLinearMap.adjoint ∘L tpL A idCLM[sA] ∘L VA.toContinuousLinearMap
  let cB : (ℂ^[d] →L[ℂ] ℂ^[d]) → (ℂ^[S.dimB] →L[ℂ] ℂ^[S.dimB]) := fun B ↦
    VB.toContinuousLinearMap.adjoint ∘L tpL B idCLM[sB] ∘L VB.toContinuousLinearMap
  have hVA_all := stateSeminorm_compression_fin2 VA (S.sum_measA v) (P0 v) (hVA v) i
  have hVB_all := stateSeminorm_compression_fin2 VB (S.sum_measB w) (Q0 w) (hVB w) j
  have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> simp
  have hPi_proj : IsStarProjection P_i := by
    rcases hfin2 i with rfl | rfl <;> [simpa [P_i] using hP0 v; simpa [P_i] using (hP0 v).one_sub]
  have hQj_proj : IsStarProjection Q_j := by
    rcases hfin2 j with rfl | rfl <;> [simpa [Q_j] using hQ0 w; simpa [Q_j] using (hQ0 w).one_sub]
  let P_vw := tpL (tpL P_i Q_j) (1 : (ℂ^[sA] ⊗[ℂ] ℂ^[sB]) →L[ℂ] (ℂ^[sA] ⊗[ℂ] ℂ^[sB]))
  let Proj_V := isometryProj V
  have hProj_V : IsStarProjection Proj_V := isStarProjection_isometryProj V
  let ξ := V (tpL (S.measA v i) (S.measB w j) S.state)
  let η := (tpL P_i Q_j φ_d) ⊗ₜ[ℂ] ψ_junk
  change ‖ξ - η‖ ≤ ε₀
  have hη_eq : η = P_vw (φ_d ⊗ₜ[ℂ] ψ_junk) := by simp [η, P_vw]
  have hP_vw_norm : ‖P_vw‖ ≤ 1 :=
    (norm_tensorL_one_right_le _).trans (opNorm_tpL_le_one (hP0_norm v i) (hQ0_norm w j))
  have hV_comp : V.toContinuousLinearMap.adjoint ∘L P_vw ∘L V.toContinuousLinearMap =
      tpL (cA P_i) (cB Q_j) := swapMid_comp_tpL VA VB P_i Q_j
  have hdiff_V : ‖tpL (S.measA v i) (S.measB w j) S.state - tpL (cA P_i) (cB Q_j) S.state‖ ≤
      2 * ε' := by
    have hle := norm_tensor_sub_le_clm S.state (S.measA v i) (cA P_i) (S.measB w j) (cB Q_j)
    have hcB_norm : ‖cB Q_j‖ ≤ 1 := comp_tpL_one_opNorm_le_one VB (hQ0_norm w j)
    exact hle.trans <| (add_le_add (mul_le_mul hVA_all hcB_norm (norm_nonneg _) hε')
      (mul_le_mul hVB_all (S.norm_measA_le_one v i) (norm_nonneg _) hε')).trans_eq (by ring)
  have hproj_est : ‖ξ - Proj_V η‖ ≤ 2 * ε' + β := by
    have h1 : ‖ξ - Proj_V (P_vw (V.toContinuousLinearMap S.state))‖ ≤ 2 * ε' := by
      have heq : Proj_V (P_vw (V.toContinuousLinearMap S.state)) =
          V (tpL (cA P_i) (cB Q_j) S.state) := by
        dsimp only [Proj_V, isometryProj]; rw [← hV_comp]; rfl
      rw [heq]
      change ‖V (tpL (S.measA v i) (S.measB w j) S.state) - V (tpL (cA P_i) (cB Q_j) S.state)‖ ≤ _
      rw [← V.map_sub, V.norm_map]; exact hdiff_V
    have h2 : ‖Proj_V (P_vw (V.toContinuousLinearMap S.state)) - Proj_V η‖ ≤ β := by
      rw [hη_eq, ← map_sub, ← map_sub]
      refine ((ContinuousLinearMap.le_opNorm Proj_V _).trans (mul_le_mul
        (isometryProj_opNorm_le_one V) ((ContinuousLinearMap.le_opNorm P_vw _).trans
          (mul_le_mul_of_nonneg_left hψ_close (norm_nonneg _)))
        (norm_nonneg _) zero_le_one)).trans ?_
      rw [one_mul]; exact mul_le_of_le_one_left hβ hP_vw_norm
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)
  have hη_sq_eq : ‖η‖ ^ 2 = (⟪φ_d, tpL P_i Q_j φ_d⟫_ℂ).re := by
    dsimp only [η]
    rw [TensorProduct.norm_tmul, hjunk_norm, mul_one,
      norm_sq_tpL_starProjection hPi_proj hQj_proj φ_d]
  have hnorm_est : |‖ξ‖ ^ 2 - ‖η‖ ^ 2| ≤ ε' + 4 * Real.sqrt ε' := by
    rw [hη_sq_eq]
    calc |‖ξ‖ ^ 2 - (⟪φ_d, tpL P_i Q_j φ_d⟫_ℂ).re|
        ≤ |‖ξ‖ ^ 2 - S.correlation v w i j| +
            |S.correlation v w i j - (⟪φ_d, tpL P_i Q_j φ_d⟫_ℂ).re| := abs_sub_le _ _ _
      _ ≤ 4 * Real.sqrt ε' + ε' :=
            add_le_add (approx_meas_sq_norm_diff S V hsqA hsqB v w i j) (hcorr_diff v w i j)
      _ = ε' + 4 * Real.sqrt ε' := by ring
  have hξ_le_1 : ‖ξ‖ ≤ 1 := by
    simpa only [ξ, V.norm_map] using norm_tpL_state_le_one S v w i j
  have hη_le_1 : ‖η‖ ≤ 1 := by
    dsimp only [η]; rw [TensorProduct.norm_tmul, hjunk_norm, mul_one]
    refine (ContinuousLinearMap.le_opNorm _ φ_d).trans ?_
    rw [norm_maxEntangledState hd, mul_one]
    exact opNorm_tpL_le_one (hP0_norm v i) (hQ0_norm w j)
  have hnear := near_vectors_of_proj hProj_V (by positivity) (by positivity) hnorm_est hproj_est
  have hinside : ε' + 4 * Real.sqrt ε' + (‖ξ‖ + ‖η‖) * (2 * ε' + β) ≤
      5 * ε' + 4 * Real.sqrt ε' + 2 * β := by
    have hmul : (‖ξ‖ + ‖η‖) * (2 * ε' + β) ≤ 2 * (2 * ε' + β) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  exact hnear.trans ((add_le_add le_rfl (Real.sqrt_le_sqrt hinside)).trans hbound)

private lemma delta_scaling_bounds {n m : ℕ} {x ε' δ' δ : ℝ} (hx_pos : 0 < x)
    (hx_le_n : x ≤ (n : ℝ)) (hε'_1 : ε' ≤ 1) (hm_pos : 0 < m) (hδ'_pos : 0 < δ')
    (hδ_pos : 0 < δ) (hδ_le_ε' : δ ≤ ε') (hδ_le_pow4 : δ ≤ (δ' / ((n : ℝ) + 1)) ^ 4)
    (hδ_le_sq : δ ≤ (δ' / (2 * (m : ℝ))) ^ 2) :
    Real.sqrt ((n : ℝ) ^ 2 + (1 + 2 * x) * Real.sqrt δ) * δ ^ (1 / 4 : ℝ) ≤ δ' ∧
      2 * (m : ℝ) * Real.sqrt δ ≤ δ' := by
  have hm_cast_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hC_bound : Real.sqrt ((n : ℝ) ^ 2 + (1 + 2 * x) * Real.sqrt δ) ≤ (n : ℝ) + 1 := by
    have hsqrt_le : Real.sqrt δ ≤ 1 := Real.sqrt_le_one.mpr (hδ_le_ε'.trans hε'_1)
    rw [Real.sqrt_le_left (by positivity)]
    have h12x : 0 ≤ 1 + 2 * x := by linarith
    nlinarith
  have hpow_bound : δ ^ (1 / 4 : ℝ) ≤ δ' / ((n : ℝ) + 1) := by
    have h1 := Real.rpow_le_rpow hδ_pos.le hδ_le_pow4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul (by positivity),
      show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at h1
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨(mul_le_mul hC_bound hpow_bound (Real.rpow_nonneg hδ_pos.le _) hn1_pos.le).trans_eq
      (mul_div_cancel₀ δ' hn1_pos.ne'), ?_⟩
  have hsqrt_le : Real.sqrt δ ≤ δ' / (2 * (m : ℝ)) :=
    (Real.sqrt_le_left (by positivity)).mpr hδ_le_sq
  exact (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)).trans_eq
    (mul_div_cancel₀ δ' (by positivity))

private lemma robustlySelfTests_case_pos {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n)
    (hx_pos : 0 < x) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ S : QuantumStrategy n n 2 2,
        correlationL1Dist S.correlation (canonicalProjSumCorrelation hn hx) ≤ δ →
        IsLocalEpsDilation ε₀ (canonicalProjSumStrategy hn hx) S := by
  let p_tilde := canonicalProjSumCorrelation hn hx
  let d := krsDen n (krsIndex hn hx)
  have hd_pos : 0 < d := (krsIndex_spec hn hx).2.2.1
  obtain ⟨_, hx_le_n, _⟩ := krs_pos_properties hn hx hx_pos
  let N_tilde := canonicalTensorOp (canonicalProjSumMatrices hn hx)
  obtain ⟨bN, μ, lam2, hgap, hbN, hμ_dich, hrank⟩ := exists_spectral_gap_projSum hn hx hx_pos
  have hM_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  obtain ⟨ε', hε'_pos, hε'_1, hMε'_lt, hβ_le_ε₀, hbound⟩ :=
    exists_epsPrime hε₀ hε₀1 (sub_pos.mpr hgap) hM_pos
  obtain ⟨δ_A, m_A, hδ_A, hm_A, hGH_A⟩ := gowers_hatami_projSum hn hx
    (canonicalProjSumMatrices_isStarProjection hn hx) (canonicalProjSumMatrices_sum hn hx) hε'_pos
  obtain ⟨δ_B, m_B, hδ_B, hm_B, hGH_B⟩ := gowers_hatami_projSum hn hx
    (canonicalProjSumMatrices_transpose_isStarProjection hn hx)
    (canonicalProjSumMatrices_transpose_sum hn hx) hε'_pos
  let δ' := min δ_A δ_B
  let m := max m_A m_B
  have hm_pos : 0 < m := lt_of_lt_of_le hm_A (le_max_left m_A m_B)
  let δ := min ε' (min ((δ' / ((n : ℝ) + 1)) ^ 4) ((δ' / (2 * (m : ℝ))) ^ 2))
  have hδ'_pos : 0 < δ' := lt_min hδ_A hδ_B
  have hδ_pos : 0 < δ := lt_min hε'_pos (lt_min (by positivity) (by positivity))
  refine ⟨δ, hδ_pos, fun S hdist ↦ ?_⟩
  have hδ_le_ε' : δ ≤ ε' := min_le_left _ _
  obtain ⟨hC_le, hcomm_bound⟩ := delta_scaling_bounds hx_pos hx_le_n hε'_1 hm_pos hδ'_pos hδ_pos
    hδ_le_ε' ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _))
  let E : Fin n → Mat[S.dimA, S.dimA] := fun v ↦ clmToMatrix (S.measA v 0)
  let F : Fin n → Mat[S.dimB, S.dimB] := fun w ↦ clmToMatrix (S.measB w 0)
  let ρ_A := reducedDensityLeft S.state
  let ρ_B := reducedDensityRight S.state
  have happrox := almost_corr_implies_approx_rep hn hx hδ_pos.le S hdist
  dsimp only at happrox
  have hq := mem_synchronousQuantumCorrelations_canonicalProjSumCorrelation hn hx
  have hE_norm : ∀ v : Fin n, ‖matrixToCLM (E v)‖ ≤ 1 := fun v ↦ by
    dsimp only [E]; rw [matrixToCLM_clmToMatrix]; exact S.norm_measA_le_one v 0
  have hF_norm : ∀ w : Fin n, ‖matrixToCLM (F w)‖ ≤ 1 := fun w ↦ by
    dsimp only [F]; rw [matrixToCLM_clmToMatrix]; exact S.norm_measB_le_one w 0
  obtain ⟨sA, _, VA, hVA_comp⟩ := hGH_A S.dimA ρ_A E
    (isDensityMatrix_reducedDensityLeft S.norm_state)
    (fun v ↦ by dsimp only [E]; rw [matrixToCLM_clmToMatrix]; exact S.isPositive_measA v 0)
    (fun v ↦ by dsimp only [E]; rw [matrixToCLM_clmToMatrix]; exact S.isPositive_one_sub_measA v 0)
    (fun v ↦ (happrox.2.2.1 v).trans (hC_le.trans (min_le_left δ_A δ_B)))
    (happrox.2.1.trans (hC_le.trans (min_le_left δ_A δ_B)))
    (fun w₁ w₂ hw₁ _ ↦ by
      let W₁ : List (Fin n × Fin 2) := w₁.map (fun v ↦ (v, (0 : Fin 2)))
      have hst := stateTrace_comm_sub_le hq hδ_pos.le hdist W₁
        (norm_matrixToCLM_list_prod_le_one E hE_norm w₂)
      dsimp only at hst
      rw [show (W₁.map fun p ↦ clmToMatrix (S.measA p.1 p.2)).prod = (w₁.map E).prod by
          simp [W₁, List.map_map, Function.comp_def, E],
        show (W₁.length : ℝ) = (w₁.length : ℝ) by simp [W₁]] at hst
      have hlen : (w₁.length : ℝ) ≤ (m : ℝ) := by exact_mod_cast hw₁.trans (le_max_left m_A m_B)
      exact hst.trans <| (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen zero_le_two)
        (Real.sqrt_nonneg δ)).trans (hcomm_bound.trans (min_le_left δ_A δ_B)))
  obtain ⟨sB, _, VB, hVB_comp⟩ := hGH_B S.dimB ρ_B F
    (isDensityMatrix_reducedDensityRight S.norm_state)
    (fun w ↦ by dsimp only [F]; rw [matrixToCLM_clmToMatrix]; exact S.isPositive_measB w 0)
    (fun w ↦ by dsimp only [F]; rw [matrixToCLM_clmToMatrix]; exact S.isPositive_one_sub_measB w 0)
    (fun w ↦ (happrox.2.2.2.2.2.2.1 w).trans (hC_le.trans (min_le_right δ_A δ_B)))
    (happrox.2.2.2.2.2.1.trans (hC_le.trans (min_le_right δ_A δ_B)))
    (fun w₁ w₂ hw₁ _ ↦ by
      let W₁ : List (Fin n × Fin 2) := w₁.map (fun v ↦ (v, (0 : Fin 2)))
      have hst := stateTrace_comm_sub_le_right hq hδ_pos.le hdist W₁
        (norm_matrixToCLM_list_prod_le_one F hF_norm w₂)
      dsimp only at hst
      rw [show (W₁.map fun p ↦ clmToMatrix (S.measB p.1 p.2)).prod = (w₁.map F).prod by
          simp [W₁, List.map_map, Function.comp_def, F],
        show (W₁.length : ℝ) = (w₁.length : ℝ) by simp [W₁]] at hst
      have hlen : (w₁.length : ℝ) ≤ (m : ℝ) := by exact_mod_cast hw₁.trans (le_max_right m_A m_B)
      exact hst.trans <| (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen zero_le_two)
        (Real.sqrt_nonneg δ)).trans (hcomm_bound.trans (min_le_right δ_A δ_B)))
  let P0 : Fin n → ℂ^[d] →L[ℂ] ℂ^[d] := fun v ↦ matrixToCLM (canonicalProjSumMatrices hn hx v)
  let Q0 : Fin n → ℂ^[d] →L[ℂ] ℂ^[d] := fun w ↦ matrixToCLM (canonicalProjSumMatrices hn hx w)ᵀ
  have hP0_proj : ∀ v, IsStarProjection (P0 v) := fun v ↦
    isStarProjection_matrixToCLM_iff.mpr (canonicalProjSumMatrices_isStarProjection hn hx v)
  have hQ0_proj : ∀ w, IsStarProjection (Q0 w) := fun w ↦
    isStarProjection_matrixToCLM_iff.mpr
      (canonicalProjSumMatrices_transpose_isStarProjection hn hx w)
  have hP0_norm : ∀ (v : Fin n) (i : Fin 2), ‖if i = 0 then P0 v else 1 - P0 v‖ ≤ 1 := fun v i ↦ by
    have h := (canonicalProjSumStrategy hn hx).norm_measA_le_one v i
    rwa [canonicalProjSumStrategy_measA_def, ← matrixToCLM_canonicalProjSumMatrices hn hx v] at h
  have hQ0_norm : ∀ (w : Fin n) (j : Fin 2), ‖if j = 0 then Q0 w else 1 - Q0 w‖ ≤ 1 := fun w j ↦ by
    have h := (canonicalProjSumStrategy hn hx).norm_measB_le_one w j
    rwa [canonicalProjSumStrategy_measB_def] at h
  let ψ' := swapMid[d, sA, d, sB] (tpIso VA VB S.state)
  have hψ'_norm : ‖ψ'‖ = 1 := by
    dsimp only [ψ']; rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map, S.norm_state]
  let cA : (ℂ^[d] →L[ℂ] ℂ^[d]) → (ℂ^[S.dimA] →L[ℂ] ℂ^[S.dimA]) := fun A ↦
    VA.toContinuousLinearMap.adjoint ∘L tpL A idCLM[sA] ∘L VA.toContinuousLinearMap
  let cB : (ℂ^[d] →L[ℂ] ℂ^[d]) → (ℂ^[S.dimB] →L[ℂ] ℂ^[S.dimB]) := fun B ↦
    VB.toContinuousLinearMap.adjoint ∘L tpL B idCLM[sB] ∘L VB.toContinuousLinearMap
  have hVA_S : ∀ v : Fin n, stateSeminorm ρ_A (clmToMatrix (S.measA v 0) -
      clmToMatrix (cA (P0 v))) ≤ ε' := fun v ↦ hVA_comp v
  have hVB_S : ∀ w : Fin n, stateSeminorm ρ_B (clmToMatrix (S.measB w 0) -
      clmToMatrix (cB (Q0 w))) ≤ ε' := fun w ↦ hVB_comp w
  have hterm_diff : ∀ v : Fin n,
      ‖⟪S.state, tpL (S.measA v 0) (S.measB v 0) S.state⟫_ℂ -
        ⟪ψ', tpL (tpL (P0 v) (Q0 v))
          (1 : (ℂ^[sA] ⊗[ℂ] ℂ^[sB]) →L[ℂ] (ℂ^[sA] ⊗[ℂ] ℂ^[sB])) ψ'⟫_ℂ‖ ≤ 2 * ε' := fun v ↦ by
    have heq_V : ⟪ψ', tpL (tpL (P0 v) (Q0 v))
        (1 : (ℂ^[sA] ⊗[ℂ] ℂ^[sB]) →L[ℂ] (ℂ^[sA] ⊗[ℂ] ℂ^[sB])) ψ'⟫_ℂ =
        ⟪S.state, tpL (cA (P0 v)) (cB (Q0 v)) S.state⟫_ℂ := by
      rw [← swapMid_comp_tpL VA VB (P0 v) (Q0 v)]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]; rfl
    have hsub : ⟪S.state, tpL (S.measA v 0) (S.measB v 0) S.state⟫_ℂ -
          ⟪S.state, tpL (cA (P0 v)) (cB (Q0 v)) S.state⟫_ℂ =
        ⟪S.state, tpL (S.measA v 0) (S.measB v 0) S.state -
          tpL (cA (P0 v)) (cB (Q0 v)) S.state⟫_ℂ := (inner_sub_right _ _ _).symm
    rw [heq_V, hsub]
    have hle := expectation_tensor_sub_le_clm S.state (S.measA v 0) (cA (P0 v))
      (S.measB v 0) (cB (Q0 v))
    have hcB_adj : stateSeminorm ρ_B (clmToMatrix (cB (Q0 v)).adjoint) ≤ 1 :=
      (stateSeminorm_le_opNorm (isDensityMatrix_reducedDensityRight S.norm_state) _).trans <| by
        rw [matrixToCLM_clmToMatrix, ContinuousLinearMap.adjoint.norm_map]
        exact comp_tpL_one_opNorm_le_one VB (by simpa using hQ0_norm v 0)
    have hA_adj : stateSeminorm ρ_A (clmToMatrix (S.measA v 0).adjoint) ≤ 1 :=
      (stateSeminorm_le_opNorm (isDensityMatrix_reducedDensityLeft S.norm_state) _).trans <| by
        rw [matrixToCLM_clmToMatrix, ContinuousLinearMap.adjoint.norm_map]
        exact S.norm_measA_le_one v 0
    have hA_d : stateSeminorm ρ_A (clmToMatrix (S.measA v 0 - cA (P0 v))) ≤ ε' := by
      rw [clmToMatrix_sub]; exact hVA_S v
    have hB_d : stateSeminorm ρ_B (clmToMatrix (S.measB v 0 - cB (Q0 v))) ≤ ε' := by
      rw [clmToMatrix_sub]; exact hVB_S v
    exact hle.trans <| (add_le_add
      (mul_le_mul hA_d hcB_adj (stateSeminorm_nonneg _ _) hε'_pos.le)
      (mul_le_mul hB_d hA_adj (stateSeminorm_nonneg _ _) hε'_pos.le)).trans_eq (by ring)
  have hN_exp_eq : (⟪ψ', tpL N_tilde (1 : (ℂ^[sA] ⊗[ℂ] ℂ^[sB]) →L[ℂ] (ℂ^[sA] ⊗[ℂ] ℂ^[sB]))
        ψ'⟫_ℂ).re =
      ∑ v : Fin n, (⟪ψ', tpL (tpL (P0 v) (Q0 v))
        (1 : (ℂ^[sA] ⊗[ℂ] ℂ^[sB]) →L[ℂ] (ℂ^[sA] ⊗[ℂ] ℂ^[sB])) ψ'⟫_ℂ).re := by
    have hN_eq : N_tilde = ∑ v : Fin n, tpL (P0 v) (Q0 v) := canonicalTensorOp_def _
    rw [hN_eq]; exact re_inner_tpL_sum_left (fun v ↦ tpL (P0 v) (Q0 v)) ψ'
  have hS_diag : x - ε' ≤ ∑ v : Fin n, S.correlation v v 0 0 := by
    have hsub : |∑ v : Fin n, S.correlation v v 0 0 - x| ≤ ε' := by
      rw [← sum_canonicalProjSumCorrelation_diag hn hx, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun v _ ↦ ?_).trans
        ((correlationL1Dist_def _ _ ▸ hdist).trans hδ_le_ε')
      refine (Finset.single_le_sum (f := fun j ↦ |S.correlation v v 0 j - p_tilde v v 0 j|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ 0)).trans <|
        (Finset.single_le_sum (f := fun i ↦ ∑ j, |S.correlation v v i j - p_tilde v v i j|)
          (fun _ _ ↦ by positivity) (Finset.mem_univ 0)).trans ?_
      exact Finset.single_le_sum (f := fun w ↦ ∑ i, ∑ j, |S.correlation v w i j - p_tilde v w i j|)
        (fun _ _ ↦ by positivity) (Finset.mem_univ v)
    linarith [(abs_le.mp hsub).1]
  have hN_exp_ge : x - (2 * (n : ℝ) + 1) * ε' ≤
      (⟪ψ', tpL N_tilde (1 : (ℂ^[sA] ⊗[ℂ] ℂ^[sB]) →L[ℂ] (ℂ^[sA] ⊗[ℂ] ℂ^[sB])) ψ'⟫_ℂ).re := by
    rw [hN_exp_eq]
    have hdiff_sum : (∑ v : Fin n, S.correlation v v 0 0) - ∑ v : Fin n, (⟪ψ', tpL (tpL (P0 v)
        (Q0 v)) (1 : (ℂ^[sA] ⊗[ℂ] ℂ^[sB]) →L[ℂ] (ℂ^[sA] ⊗[ℂ] ℂ^[sB])) ψ'⟫_ℂ).re ≤
        2 * (n : ℝ) * ε' := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.sum_le_sum (g := fun _ ↦ 2 * ε') fun v _ ↦ by
        rw [S.correlation_apply, ← Complex.sub_re]
        exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hterm_diff v))).trans_eq
        (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring)
    linarith
  obtain ⟨ψ_junk, hjunk_norm, hψ_close⟩ :=
    extract_junk_state hd_pos bN μ hgap hbN hμ_dich hrank hψ'_norm hε'_pos.le hM_pos.le
      hMε'_lt hN_exp_ge
  have hcorr_diff : ∀ (v w : Fin n) (i j : Fin 2),
      |S.correlation v w i j - (⟪maxEntangledState d,
        tpL (if i = 0 then P0 v else 1 - P0 v) (if j = 0 then Q0 w else 1 - Q0 w)
          (maxEntangledState d)⟫_ℂ).re| ≤ ε' := fun v w i j ↦ by
    have htilde : (⟪maxEntangledState d,
        tpL (if i = 0 then P0 v else 1 - P0 v) (if j = 0 then Q0 w else 1 - Q0 w)
          (maxEntangledState d)⟫_ℂ).re = p_tilde v w i j := by
      dsimp only [p_tilde]
      rw [canonicalProjSumCorrelation_def, QuantumStrategy.correlation_apply,
        canonicalProjSumStrategy_state, canonicalProjSumStrategy_measA_def,
        canonicalProjSumStrategy_measB_def]
      simp_rw [← matrixToCLM_canonicalProjSumMatrices hn hx v]
      rfl
    rw [htilde]
    exact (abs_sub_le_correlationL1Dist S.correlation p_tilde v w i j).trans (hdist.trans hδ_le_ε')
  have hsqA : ∀ (v : Fin n) (i : Fin 2), stateSeminorm ρ_A
      (clmToMatrix (S.measA v i) - clmToMatrix (S.measA v i) ^ 2) ≤ 2 * Real.sqrt ε' :=
    fun v i ↦ (stateSeminorm_measA_sub_sq_le hq hδ_pos.le hdist v i).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδ_le_ε') zero_le_two)
  have hsqB : ∀ (w : Fin n) (j : Fin 2), stateSeminorm ρ_B
      (clmToMatrix (S.measB w j) - clmToMatrix (S.measB w j) ^ 2) ≤ 2 * Real.sqrt ε' :=
    fun w j ↦ (stateSeminorm_measB_sub_sq_le hq hδ_pos.le hdist w j).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδ_le_ε') zero_le_two)
  exact isLocalEpsDilation_canonicalProjSumStrategy hn hx S VA VB ψ_junk hjunk_norm
    (hψ_close.trans hβ_le_ε₀)
    (approx_meas_pair_of_compression hd_pos P0 Q0 hP0_proj hQ0_proj hP0_norm hQ0_norm S VA VB
      ψ_junk hjunk_norm hε'_pos.le (Real.sqrt_nonneg _) hψ_close hVA_S hVB_S hcorr_diff hsqA hsqB
      hbound)

end CasePosRobust

/-- For `3 ≤ n` and `x ∈ krsSpectrumSet n`, the canonical synchronous quantum correlation
`canonicalProjSumCorrelation hn hx` robustly self-tests the canonical strategy
`canonicalProjSumStrategy hn hx`: it exactly self-tests `canonicalProjSumStrategy hn hx`, and for
every `ε > 0` there exists `δ > 0` such that any bipartite quantum strategy whose induced
correlation lies within `ℓ¹`-distance `δ` admits `canonicalProjSumStrategy hn hx` as a local
`ε`-dilation. -/
theorem robustlySelfTests_canonicalProjSum {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) :
    RobustlySelfTests (canonicalProjSumCorrelation hn hx) (canonicalProjSumStrategy hn hx) := by
  rw [robustlySelfTests_iff]
  refine ⟨selfTests_canonicalProjSum hn hx, fun ε hε ↦ ?_⟩
  set ε₀ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le_one : ε₀ ≤ 1 := min_le_right ε 1
  rcases eq_or_lt_of_le (krsSpectrumSet_nonneg hn hx) with hx0 | hx_pos
  · obtain ⟨δ, hδ, hS⟩ := robustlySelfTests_case_zero hn hx hx0.symm hε₀_pos
    exact ⟨δ, hδ, fun S hdist ↦ isLocalEpsDilation_mono (min_le_left ε 1) (hS S hdist)⟩
  · obtain ⟨δ, hδ, hS⟩ := robustlySelfTests_case_pos hn hx hx_pos hε₀_pos hε₀_le_one
    exact ⟨δ, hδ, fun S hdist ↦ isLocalEpsDilation_mono (min_le_left ε 1) (hS S hdist)⟩

end Papers.arxiv_2103_01729
