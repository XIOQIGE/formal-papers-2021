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

public import Papers.arxiv_2103_01729.SynchronousCorrelations
public import Papers.arxiv_2103_01729.ProjectionCorrelations
public import PaperLib.Analysis.CStarAlgebra.FreeStarAlgebra

import PaperLib.Analysis.CStarAlgebra.UniversalCStar
import PaperLib.Analysis.CStarAlgebra.MatrixQuotientLift
import PaperLib.Analysis.OperatorSpace.Choi
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Topology.Sequences
import TauCeti.Analysis.CStarAlgebra.Quotient
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic

/-!
# Exact Self-Testing, Approximate Representations, and Algebraic Gowers–Hatami (`§6.1–§6.5`)

Formalizes Section 6 (L530–675) of Laura Mančinska, Jitendra Prakash, and Christopher Schafhauser,
*"Constant-sized robust self-tests for states and measurements of unbounded dimension"*
(`arXiv:2103.01729v1`).

## Main declarations

- `Papers.«arxiv-2103.01729».selfTests_canonicalProjSum`: exact self-testing of
  `canonicalProjSumStrategy hn hx` (`§6`, Theorem 6.1).
- `Papers.«arxiv-2103.01729».IsApproxPolyRep`, `Papers.«arxiv-2103.01729».krsApproxRelations`:
  `(δ, σ)`-approximate representations of `r_v^* - r_v`, `r_v^2 - r_v`, `(∑_v r_v) - x · 1`
  (`§6`, Definition 6.2).
- `Papers.«arxiv-2103.01729».almost_corr_implies_approx_rep`: `ℓ¹`-near strategies yield
  `(C δ^{1/4}, ρ_A/ρ_B)`-approximate representations (`§6`, Lemma 6.3).
- `Papers.«arxiv-2103.01729».tracialNullIdeal`,
  `Papers.«arxiv-2103.01729».mem_tracialNullIdeal_iff`,
  `Papers.«arxiv-2103.01729».isClosed_tracialNullIdeal`: null ideal `𝔑_τ` (`§6`, Lemma 6.4).
- `Papers.«arxiv-2103.01729».gowers_hatami_projSum`: non-constructive Gowers–Hatami stability for
  `ProjectionSumAlgebra n x` (`§6`, Theorem 6.5).

## Source correspondence

`Self-testing_v17_arxiv_v1.tex` (`arXiv:2103.01729v1`), Section 6 (L530–675).
-/

public noncomputable section

open Filter Topology
open scoped ComplexConjugate ComplexOrder CStarAlgebra InnerProductSpace Matrix
open scoped Matrix.Norms.Frobenius TensorProduct

namespace Papers.arxiv_2103_01729
open InnerProductSpace CStarAlgebra

local notation "ℂ^[" d "]" => EuclideanSpace ℂ (Fin d)
local notation "idCLM[" d "]" => (1 : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
local notation "Mat[" d₁ ", " d₂ "]" => Matrix (Fin d₁) (Fin d₂) ℂ
local notation "tpL" => TensorProduct.mapL
local notation "tpIso" => TensorProduct.mapIsometry
local notation "eFun[" d "]" => EuclideanSpace.basisFun (Fin d) ℂ

section MatrixCLMHelpers

variable {HA HB : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
  [NormedAddCommGroup HB] [InnerProductSpace ℂ HB]

private lemma matrixToCLM_add {d₁ d₂ : ℕ} (A B : Mat[d₁, d₂]) :
    matrixToCLM (A + B) = matrixToCLM A + matrixToCLM B := by ext x i; simp [matrixToCLM_def]

private lemma clmToMatrix_add {d₁ d₂ : ℕ} (S T : ℂ^[d₂] →L[ℂ] ℂ^[d₁]) :
    clmToMatrix (S + T) = clmToMatrix S + clmToMatrix T := by simp [clmToMatrix_def]

private lemma matrixToCLM_smul {d₁ d₂ : ℕ} (c : ℂ) (A : Mat[d₁, d₂]) :
    matrixToCLM (c • A) = c • matrixToCLM A := by ext x i; simp [matrixToCLM_def]

private lemma matrixToCLM_sum {ι : Type*} {d₁ d₂ : ℕ} (s : Finset ι) (f : ι → Mat[d₁, d₂]) :
    matrixToCLM (∑ i ∈ s, f i) = ∑ i ∈ s, matrixToCLM (f i) := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert i s hi ih => simp [Finset.sum_insert hi, matrixToCLM_add, ih]

private def clmToMatrixStarAlgEquiv (d : ℕ) : (ℂ^[d] →L[ℂ] ℂ^[d]) ≃⋆ₐ[ℂ] Mat[d, d] where
  toFun := clmToMatrix; invFun := matrixToCLM
  left_inv := matrixToCLM_clmToMatrix; right_inv := clmToMatrix_matrixToCLM
  map_mul' := clmToMatrix_mul; map_add' := clmToMatrix_add
  map_smul' c T := by simp [clmToMatrix_def]
  map_star' T := by
    rw [ContinuousLinearMap.star_eq_adjoint, clmToMatrix_adjoint, Matrix.star_eq_conjTranspose]

private def cstarMatrixEquivCLM (d : ℕ) :
    CStarMatrix (Fin d) (Fin d) ℂ ≃⋆ₐ[ℂ] (ℂ^[d] →L[ℂ] ℂ^[d]) :=
  CStarMatrix.ofMatrixStarAlgEquiv.symm.trans (clmToMatrixStarAlgEquiv d).symm

private lemma norm_cstarMatrix_eq_opNorm {d : ℕ} (A : Mat[d, d]) :
    ‖CStarMatrix.ofMatrix A‖ = ‖matrixToCLM A‖ := by
  have h := (StarAlgEquiv.norm_map (cstarMatrixEquivCLM d) (CStarMatrix.ofMatrix A)).symm
  rwa [cstarMatrixEquivCLM, StarAlgEquiv.trans_apply, CStarMatrix.ofMatrix_eq_ofMatrixStarAlgEquiv,
    StarAlgEquiv.symm_apply_apply] at h

private lemma norm_matrixToCLM_ofMatrix_symm {d : ℕ} (A : CStarMatrix (Fin d) (Fin d) ℂ) :
    ‖matrixToCLM (CStarMatrix.ofMatrix.symm A)‖ = ‖A‖ := by
  rw [← norm_cstarMatrix_eq_opNorm, Equiv.apply_symm_apply]

private lemma ofMatrix_symm_eq {n : ℕ} (A : CStarMatrix (Fin n) (Fin n) ℂ) :
    CStarMatrix.ofMatrix.symm A = CStarMatrix.ofMatrixStarAlgEquiv.symm A := by
  apply CStarMatrix.ofMatrix.injective
  rw [Equiv.apply_symm_apply, CStarMatrix.ofMatrix_eq_ofMatrixStarAlgEquiv,
    StarAlgEquiv.apply_symm_apply]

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

private lemma opNorm_le_one_of_isPositive_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {T : H →L[ℂ] H}
    (hT0 : T.IsPositive) (hT1 : (1 - T).IsPositive) : ‖T‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]; let b := hT0.isSymmetric.eigenvectorBasis rfl
  let μ := hT0.isSymmetric.eigenvalues rfl
  have hTb : ∀ k, T (b k) = (μ k : ℂ) • b k := hT0.isSymmetric.apply_eigenvectorBasis rfl
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [(orthonormalBasis_diagonal_re_and_norm_sq b μ T hTb x).2, ← b.repr.norm_map x,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_left (sq_nonneg _) ?_
  have hbk : ⟪b k, b k⟫_ℂ = 1 := (orthonormal_iff_ite.mp b.orthonormal k k).trans (by simp)
  have h0 := hT0.re_inner_nonneg_right (b k); have h1 := hT1.re_inner_nonneg_right (b k)
  rw [hTb k, inner_smul_right, hbk, mul_one] at h0
  rw [sub_apply, one_apply_eq_self, inner_sub_right, hTb k, inner_smul_right, hbk, mul_one] at h1
  have hk0 : 0 ≤ μ k := by simpa using h0
  have hk1 : μ k ≤ 1 := by simpa [sub_nonneg] using h1
  nlinarith

private lemma tpL_sub_left (A₁ A₂ : HA →L[ℂ] HA) (B : HB →L[ℂ] HB) :
    tpL (A₁ - A₂) B = tpL A₁ B - tpL A₂ B := ContinuousLinearMap.ext fun z ↦ by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp [TensorProduct.sub_tmul]
  | add _ _ h₁ h₂ => simp only [map_add, sub_apply, h₁, h₂]

private lemma tpL_sub_right (A : HA →L[ℂ] HA) (B₁ B₂ : HB →L[ℂ] HB) :
    tpL A (B₁ - B₂) = tpL A B₁ - tpL A B₂ := ContinuousLinearMap.ext fun z ↦ by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp [TensorProduct.tmul_sub]
  | add _ _ h₁ h₂ => simp only [map_add, sub_apply, h₁, h₂]

private lemma tpL_sum_left {ι : Type*} (s : Finset ι) (A : ι → HA →L[ℂ] HA) (B : HB →L[ℂ] HB) :
    tpL (∑ i ∈ s, A i) B = ∑ i ∈ s, tpL (A i) B := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert i s hi ih => simp [Finset.sum_insert hi, TensorProduct.mapL_add_left, ih]

private lemma tpL_sum_right {ι : Type*} (s : Finset ι) (A : HA →L[ℂ] HA) (B : ι → HB →L[ℂ] HB) :
    tpL A (∑ j ∈ s, B j) = ∑ j ∈ s, tpL A (B j) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp [Finset.sum_insert hj, TensorProduct.mapL_add_right, ih]

private lemma inner_tensorL_left [CompleteSpace HA] {A : HA →L[ℂ] HA} (hA : IsSelfAdjoint A)
    (ψ φ : HA ⊗[ℂ] HB) : ⟪tpL A (1 : HB →L[ℂ] HB) ψ, φ⟫_ℂ = ⟪ψ, tpL A (1 : HB →L[ℂ] HB) φ⟫_ℂ := by
  induction ψ using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add, inner_add_left, h₁, h₂]
  | tmul _ _ => induction φ using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, inner_add_right, h₁, h₂]
    | tmul _ _ =>
      simp only [TensorProduct.mapL_tmul, one_apply_eq_self, TensorProduct.inner_tmul]
      rw [← hA.adjoint_eq, ContinuousLinearMap.adjoint_inner_right, hA.adjoint_eq]

private lemma inner_tensorL_right [CompleteSpace HB] {B : HB →L[ℂ] HB} (hB : IsSelfAdjoint B)
    (ψ φ : HA ⊗[ℂ] HB) : ⟪tpL (1 : HA →L[ℂ] HA) B ψ, φ⟫_ℂ = ⟪ψ, tpL (1 : HA →L[ℂ] HA) B φ⟫_ℂ := by
  induction ψ using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add, inner_add_left, h₁, h₂]
  | tmul _ _ => induction φ using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, inner_add_right, h₁, h₂]
    | tmul _ _ =>
      simp only [TensorProduct.mapL_tmul, one_apply_eq_self, TensorProduct.inner_tmul]
      rw [← hB.adjoint_eq, ContinuousLinearMap.adjoint_inner_right, hB.adjoint_eq]

private lemma tensorL_left_comp_right (A : HA →L[ℂ] HA) (B : HB →L[ℂ] HB) (ψ : HA ⊗[ℂ] HB) :
    tpL A (1 : HB →L[ℂ] HB) (tpL (1 : HA →L[ℂ] HA) B ψ) = tpL A B ψ := by
  rw [← ContinuousLinearMap.comp_apply, ← TensorProduct.mapL_comp,
    ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, mul_one, one_mul]

private lemma tpL_comp_left (A₁ A₂ : HA →L[ℂ] HA) (ψ : HA ⊗[ℂ] HB) : tpL (A₁.comp A₂)
    (1 : HB →L[ℂ] HB) ψ = tpL A₁ (1 : HB →L[ℂ] HB) (tpL A₂ (1 : HB →L[ℂ] HB) ψ) := by
  nth_rw 1 [← one_mul (1 : HB →L[ℂ] HB), ContinuousLinearMap.mul_def]
  rw [TensorProduct.mapL_comp, ContinuousLinearMap.comp_apply]

private lemma tpL_comp_right (B₁ B₂ : HB →L[ℂ] HB) (ψ : HA ⊗[ℂ] HB) : tpL (1 : HA →L[ℂ] HA)
    (B₁.comp B₂) ψ = tpL (1 : HA →L[ℂ] HA) B₁ (tpL (1 : HA →L[ℂ] HA) B₂ ψ) := by
  nth_rw 1 [← one_mul (1 : HA →L[ℂ] HA), ContinuousLinearMap.mul_def]
  rw [TensorProduct.mapL_comp, ContinuousLinearMap.comp_apply]

private lemma tpL_one_one : tpL (1 : HA →L[ℂ] HA) (1 : HB →L[ℂ] HB) = 1 := TensorProduct.mapL_id_id

end MatrixCLMHelpers

section ExactSelfTest

private lemma conjTranspose_sum_eq_self {d : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → Mat[d, d]) (hP : ∀ i ∈ s, (P i)ᴴ = P i) : (∑ i ∈ s, P i)ᴴ = ∑ i ∈ s, P i := by
  rw [Matrix.conjTranspose_sum]; exact Finset.sum_congr rfl hP

private lemma stateSeminorm_sum_sub_smul_one_sq {d : ℕ} {ρ : Mat[d, d]} (hρ : IsDensityMatrix ρ)
    {P : Mat[d, d]} (hPH : Pᴴ = P) (x : ℝ) : stateSeminorm ρ (P - (x : ℂ) • 1) ^ 2 =
      ((Pᴴ * P * ρ).trace).re - 2 * x * ((P * ρ).trace).re + x ^ 2 := by
  obtain ⟨hρ_psd, hρ_tr⟩ := isDensityMatrix_iff.mp hρ; rw [stateSeminorm_sq hρ_psd]
  have h1 : (P - (x : ℂ) • 1)ᴴ * (P - (x : ℂ) • 1) * ρ =
      Pᴴ * P * ρ - (x : ℂ) • (Pᴴ * ρ) - (x : ℂ) • (P * ρ) + ((x : ℂ) ^ 2) • ρ := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul, sq]; abel
  rw [h1, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_smul, hPH, hρ_tr]
  simp only [smul_eq_mul, mul_one, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul,
    ← Complex.ofReal_pow, Complex.ofReal_re]; ring

private lemma finiteDimensional_of_tensorProduct_left {d : ℕ} (hd : 0 < d) {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (U : H ≃ₗᵢ[ℂ] ℂ^[d] ⊗[ℂ] K) :
    FiniteDimensional ℂ K := by
  let e₀ : ℂ^[d] := eFun[d] ⟨0, hd⟩
  have he₀ : ‖e₀‖ ≠ 0 := by rw [(eFun[d]).orthonormal.1 ⟨0, hd⟩]; exact one_ne_zero
  have _ : FiniteDimensional ℂ (ℂ^[d] ⊗[ℂ] K) := U.toLinearEquiv.finiteDimensional
  let emb : K →ₗ[ℂ] ℂ^[d] ⊗[ℂ] K :=
    { toFun := fun k ↦ e₀ ⊗ₜ[ℂ] k, map_add' := TensorProduct.tmul_add e₀,
      map_smul' := fun c k ↦ TensorProduct.tmul_smul c e₀ k }
  exact FiniteDimensional.of_injective emb ((injective_iff_map_eq_zero emb).2 fun k hk ↦ by
    have hn0 : ‖e₀ ⊗ₜ[ℂ] k‖ = 0 := by rw [show e₀ ⊗ₜ[ℂ] k = 0 from hk, norm_zero]
    rwa [TensorProduct.norm_tmul, mul_eq_zero, or_iff_right he₀, norm_eq_zero] at hn0)

private lemma swapMid_tpIso_tensorL {HA₁ HA₂ HB₁ HB₂ KA KB : Type*}
    [NormedAddCommGroup HA₁] [InnerProductSpace ℂ HA₁] [NormedAddCommGroup HA₂]
    [InnerProductSpace ℂ HA₂] [NormedAddCommGroup HB₁] [InnerProductSpace ℂ HB₁]
    [NormedAddCommGroup HB₂] [InnerProductSpace ℂ HB₂] [NormedAddCommGroup KA]
    [InnerProductSpace ℂ KA] [NormedAddCommGroup KB] [InnerProductSpace ℂ KB]
    (UA : HA₁ →ₗᵢ[ℂ] HA₂ ⊗[ℂ] KA) (UB : HB₁ →ₗᵢ[ℂ] HB₂ ⊗[ℂ] KB)
    {A₁ : HA₁ →L[ℂ] HA₁} {A₂ : HA₂ →L[ℂ] HA₂} {B₁ : HB₁ →L[ℂ] HB₁} {B₂ : HB₂ →L[ℂ] HB₂}
    (hA : ∀ x : HA₁, UA (A₁ x) = tpL A₂ (1 : KA →L[ℂ] KA) (UA x))
    (hB : ∀ y : HB₁, UB (B₁ y) = tpL B₂ (1 : KB →L[ℂ] KB) (UB y)) (ψ : HA₁ ⊗[ℂ] HB₁) :
    tensorSwapMid HA₂ KA HB₂ KB (tpIso UA UB (tpL A₁ B₁ ψ)) = tpL (tpL A₂ B₂)
      (1 : (KA ⊗[ℂ] KB) →L[ℂ] (KA ⊗[ℂ] KB)) (tensorSwapMid HA₂ KA HB₂ KB (tpIso UA UB ψ)) := by
  induction ψ using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    rw [TensorProduct.mapL_tmul, TensorProduct.mapIsometry_apply, TensorProduct.map_tmul,
      LinearIsometry.coe_toLinearMap, LinearIsometry.coe_toLinearMap, hA a, hB b]
    have hswap : ∀ (x : HA₂ ⊗[ℂ] KA) (y : HB₂ ⊗[ℂ] KB), tensorSwapMid HA₂ KA HB₂ KB
          ((tpL A₂ (1 : KA →L[ℂ] KA) x) ⊗ₜ[ℂ] (tpL B₂ (1 : KB →L[ℂ] KB) y)) = tpL (tpL A₂ B₂)
        (1 : (KA ⊗[ℂ] KB) →L[ℂ] (KA ⊗[ℂ] KB)) (tensorSwapMid HA₂ KA HB₂ KB (x ⊗ₜ[ℂ] y)) := by
      intro x y; induction x using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [map_add, TensorProduct.add_tmul, h₁, h₂]
      | tmul _ _ => induction y using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
        | tmul _ _ => simp only [TensorProduct.mapL_tmul, one_apply_eq_self, tensorSwapMid_tmul]
    exact hswap (UA a) (UB b)

private lemma factor_maxEigenvalue_tensor {d : ℕ} {x : ℝ}
    (N : (ℂ^[d] ⊗[ℂ] ℂ^[d]) →L[ℂ] (ℂ^[d] ⊗[ℂ] ℂ^[d])) (hN_pos : N.IsPositive)
    (hN_le : ((x : ℂ) • (1 : _ →L[ℂ] _) - N).IsPositive)
    (heig : {φ : ℂ^[d] ⊗[ℂ] ℂ^[d] | N φ = (x : ℂ) • φ} =
      (Submodule.span ℂ {maxEntangledState d} : Set (ℂ^[d] ⊗[ℂ] ℂ^[d])))
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (z : (ℂ^[d] ⊗[ℂ] ℂ^[d]) ⊗[ℂ] K) (hz_norm : ‖z‖ = 1)
    (hz_exp : (⟪z, tpL N (1 : K →L[ℂ] K) z⟫_ℂ).re = x) (hd : 0 < d) :
    ∃ ψ_junk : K, ‖ψ_junk‖ = 1 ∧ z = maxEntangledState d ⊗ₜ[ℂ] ψ_junk := by
  have : CompleteSpace K := FiniteDimensional.completeSpace ℂ K
  let bN := hN_pos.isSymmetric.eigenvectorBasis rfl; let μ := hN_pos.isSymmetric.eigenvalues rfl
  have hbN : ∀ k, N (bN k) = (μ k : ℂ) • bN k := hN_pos.isSymmetric.apply_eigenvectorBasis rfl
  let bK := stdOrthonormalBasis ℂ K; let b := bN.tensorProduct bK
  have hTN : ∀ p, tpL N (1 : K →L[ℂ] K) (b p) = (μ p.1 : ℂ) • b p := fun ⟨k, l⟩ ↦ by
    simp only [b, OrthonormalBasis.tensorProduct_apply, TensorProduct.mapL_tmul, hbN,
      one_apply_eq_self, TensorProduct.smul_tmul']
  have hdiag := (orthonormalBasis_diagonal_re_and_norm_sq b (fun p ↦ μ p.1)
    (tpL N (1 : K →L[ℂ] K)) hTN z).1
  have hnorm_sq : ∑ p, ‖b.repr z p‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, b.repr.norm_map z, hz_norm, one_pow]
  have hμ_le : ∀ k, μ k ≤ x := fun k ↦ by
    have h1 := hN_le.re_inner_nonneg_right (bN k)
    have hbk : ⟪bN k, bN k⟫_ℂ = 1 := (orthonormal_iff_ite.mp bN.orthonormal k k).trans (by simp)
    have h2 : (⟪bN k, N (bN k)⟫_ℂ).re = μ k := by
      have h' : ⟪bN k, (μ k : ℂ) • bN k⟫_ℂ = (μ k : ℂ) * ⟪bN k, bN k⟫_ℂ := by
        convert inner_smul_right (bN k) (bN k) (μ k : ℂ)
      rw [hbN k, h', hbk, mul_one, Complex.ofReal_re]
    rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right] at h1
    simp only [inner_smul_right, hbk, mul_one, RCLike.re_to_complex, Complex.sub_re,
      Complex.ofReal_re, h2] at h1; linarith
  have hsum_zero : ∑ p, (x - μ p.1) * ‖b.repr z p‖ ^ 2 = 0 := by
    have hx_sum : ∑ p, x * ‖b.repr z p‖ ^ 2 = x := by rw [← Finset.mul_sum, hnorm_sq, mul_one]
    simp_rw [sub_mul, Finset.sum_sub_distrib, hx_sum, ← hdiag, hz_exp, sub_self]
  have hsurv : ∀ p, b.repr z p ≠ 0 → μ p.1 = x := fun p hp ↦ by
    have hnonneg : ∀ q ∈ Finset.univ, 0 ≤ (x - μ q.1) * ‖b.repr z q‖ ^ 2 := fun q _ ↦
      mul_nonneg (sub_nonneg.mpr (hμ_le q.1)) (sq_nonneg _)
    rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero p
        (Finset.mem_univ p)) with hxm | hrz
    · linarith
    · exact absurd (norm_eq_zero.mp (sq_eq_zero_iff.mp hrz)) hp
  have hcoeff : ∀ k, (∃ l, b.repr z (k, l) ≠ 0) → ∃ c : ℂ, bN k = c • maxEntangledState d := by
    rintro k ⟨l, hl⟩
    have hmem : bN k ∈ Submodule.span ℂ {maxEntangledState d} := by
      rw [← SetLike.mem_coe, ← heig, Set.mem_ofPred_eq, hbN k, hsurv (k, l) hl]
    simpa [Submodule.mem_span_singleton, eq_comm] using hmem
  let c : _ → ℂ := fun k ↦ if h : ∃ l, b.repr z (k, l) ≠ 0 then (hcoeff k h).choose else 0
  have hc_spec : ∀ p, b.repr z p ≠ 0 → bN p.1 = c p.1 • maxEntangledState d := fun ⟨k, l⟩ h ↦ by
    dsimp only [c]; split_ifs with h'
    · exact (hcoeff k h').choose_spec
    · exact absurd ⟨l, h⟩ h'
  let ψ_junk : K := ∑ p, (b.repr z p * c p.1) • bK p.2
  have hz_eq : z = maxEntangledState d ⊗ₜ[ℂ] ψ_junk := by
    rw [← b.sum_repr z]; dsimp only [ψ_junk]
    simp_rw [TensorProduct.tmul_sum, TensorProduct.tmul_smul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : b.repr z p = 0
    · simp [hp]
    · rw [OrthonormalBasis.tensorProduct_apply, hc_spec p hp, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul', smul_smul]
  have hψ_norm : ‖ψ_junk‖ = 1 := by
    have h1 := hz_norm
    rw [hz_eq, TensorProduct.norm_tmul, norm_maxEntangledState hd, one_mul] at h1; exact h1
  exact ⟨ψ_junk, hψ_norm, hz_eq⟩

private lemma sum_mat_eq_smul_one_of_tr {n r : ℕ} {ρ : Mat[r, r]} (hρ : IsDensityMatrix ρ)
    (hdef : ∀ A : Mat[r, r], stateSeminorm ρ A = 0 → A = 0)
    (M : Fin n → ℂ^[r] →L[ℂ] ℂ^[r]) (hMH : ∀ v, (clmToMatrix (M v))ᴴ = clmToMatrix (M v))
    (x : ℝ) (h1 : (((∑ v, clmToMatrix (M v)) * ρ).trace).re = x)
    (h2 : (((∑ v, clmToMatrix (M v))ᴴ * (∑ v, clmToMatrix (M v)) * ρ).trace).re = x ^ 2) :
    ∑ v : Fin n, M v = (x : ℂ) • idCLM[r] := by
  have h0 : stateSeminorm ρ ((∑ v, clmToMatrix (M v)) - (x : ℂ) • 1) = 0 := sq_eq_zero_iff.mp <| by
    rw [stateSeminorm_sum_sub_smul_one_sq hρ
      (conjTranspose_sum_eq_self Finset.univ _ fun v _ ↦ hMH v) x, h2, h1]; ring
  have hclm := congrArg matrixToCLM (sub_eq_zero.mp (hdef _ h0))
  rw [matrixToCLM_sum, matrixToCLM_smul, matrixToCLM_one] at hclm; simpa using hclm

private lemma selfTests_step {n r d : ℕ} {KA KB : Type*}
    [NormedAddCommGroup KA] [InnerProductSpace ℂ KA]
    [NormedAddCommGroup KB] [InnerProductSpace ℂ KB]
    (VA : ℂ^[r] →ₗᵢ[ℂ] ℂ^[d] ⊗[ℂ] KA) (VB : ℂ^[r] →ₗᵢ[ℂ] ℂ^[d] ⊗[ℂ] KB)
    (ψ : ℂ^[r] ⊗[ℂ] ℂ^[r]) (measA measB : Fin n → Fin 2 → ℂ^[r] →L[ℂ] ℂ^[r])
    (hsA : ∀ v, ∑ i, measA v i = 1) (hsB : ∀ w, ∑ j, measB w j = 1)
    (P0 Q0 : Fin n → ℂ^[d] →L[ℂ] ℂ^[d])
    (hUA : ∀ v ξ, VA (measA v 0 ξ) = tpL (P0 v) (1 : KA →L[ℂ] KA) (VA ξ))
    (hUB : ∀ w ξ, VB (measB w 0 ξ) = tpL (Q0 w) (1 : KB →L[ℂ] KB) (VB ξ))
    (v w : Fin n) (i j : Fin 2) :
    tensorSwapMid ℂ^[d] KA ℂ^[d] KB (tpIso VA VB (tpL (measA v i) (measB w j) ψ)) =
      tpL (tpL (if i = 0 then P0 v else 1 - P0 v) (if j = 0 then Q0 w else 1 - Q0 w))
        (1 : (KA ⊗[ℂ] KB) →L[ℂ] (KA ⊗[ℂ] KB))
        (tensorSwapMid ℂ^[d] KA ℂ^[d] KB (tpIso VA VB ψ)) := by
  let swap := tensorSwapMid ℂ^[d] KA ℂ^[d] KB; let z := swap (tpIso VA VB ψ)
  have h00 : swap (tpIso VA VB (tpL (measA v 0) (measB w 0) ψ)) = tpL (tpL (P0 v) (Q0 w))
      (1 : (KA ⊗[ℂ] KB) →L[ℂ] (KA ⊗[ℂ] KB)) z := swapMid_tpIso_tensorL VA VB (hUA v) (hUB w) ψ
  have h01 : swap (tpIso VA VB (tpL (measA v 0) idCLM[r] ψ)) =
      tpL (tpL (P0 v) idCLM[d]) (1 : (KA ⊗[ℂ] KB) →L[ℂ] (KA ⊗[ℂ] KB)) z :=
    swapMid_tpIso_tensorL VA VB (hUA v)
      (fun y ↦ by rw [one_apply_eq_self, tpL_one_one, one_apply_eq_self]) ψ
  have h10 : swap (tpIso VA VB (tpL idCLM[r] (measB w 0) ψ)) =
      tpL (tpL idCLM[d] (Q0 w)) (1 : (KA ⊗[ℂ] KB) →L[ℂ] (KA ⊗[ℂ] KB)) z :=
    swapMid_tpIso_tensorL VA VB
      (fun y ↦ by rw [one_apply_eq_self, tpL_one_one, one_apply_eq_self]) (hUB w) ψ
  have hmA1 : measA v 1 = 1 - measA v 0 :=
    eq_sub_of_add_eq' (by simpa [Fin.sum_univ_two] using hsA v)
  have hmB1 : measB w 1 = 1 - measB w 0 :=
    eq_sub_of_add_eq' (by simpa [Fin.sum_univ_two] using hsB w)
  have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> simp
  rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]; exact h00
  · rw [ite_eq_left rfl, ite_eq_right (by decide), hmB1, tpL_sub_right, sub_apply,
      LinearIsometry.map_sub, LinearIsometryEquiv.map_sub]
    change swap _ - swap _ = _; rw [h01, h00, tpL_sub_right, tpL_sub_left, sub_apply]
  · rw [ite_eq_right (by decide), ite_eq_left rfl, hmA1, tpL_sub_left, sub_apply,
      LinearIsometry.map_sub, LinearIsometryEquiv.map_sub]
    change swap _ - swap _ = _; rw [h10, h00, tpL_sub_left, tpL_sub_left, sub_apply]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), hmA1, hmB1]
    dsimp only [swap, z] at h00 h01 h10
    simp only [tpL_sub_left, tpL_sub_right, sub_apply, LinearIsometry.map_sub,
      LinearIsometryEquiv.map_sub, tpL_one_one, one_apply_eq_self, h01, h10, h00]

private lemma selfTests_canonicalProjSum_of_sums {n r : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) (ψ : ℂ^[r] ⊗[ℂ] ℂ^[r]) (hψ_norm : ‖ψ‖ = 1)
    (measA measB : Fin n → Fin 2 → ℂ^[r] →L[ℂ] ℂ^[r])
    (hmA : ∀ v i, (measA v i).IsPositive) (hmB : ∀ w j, (measB w j).IsPositive)
    (hsA : ∀ v, ∑ i, measA v i = 1) (hsB : ∀ w, ∑ j, measB w j = 1)
    (hS₀_corr : (⟨r, r, ψ, hψ_norm, measA, measB, hmA, hmB, hsA, hsB⟩ :
      QuantumStrategy n n 2 2).correlation = canonicalProjSumCorrelation hn hx)
    (hPA : ∀ v i, IsStarProjection (measA v i)) (hPB : ∀ w j, IsStarProjection (measB w j))
    (hP_sum : ∑ v : Fin n, measA v 0 = (x : ℂ) • idCLM[r])
    (hQ_sum : ∑ w : Fin n, measB w 0 = (x : ℂ) • idCLM[r]) :
    IsLocalDilation (canonicalProjSumStrategy hn hx)
      ⟨r, r, ψ, hψ_norm, measA, measB, hmA, hmB, hsA, hsB⟩ := by
  let S₀ : QuantumStrategy n n 2 2 := ⟨r, r, ψ, hψ_norm, measA, measB, hmA, hmB, hsA, hsB⟩
  let d := krsDen n (krsIndex hn hx); have hd : 0 < d := (krsIndex_spec hn hx).2.2.1
  obtain ⟨KA, _, _, _, UA, hUA⟩ := krs_decomp_arbitrary_canonical hn hx
    (canonicalProjSumMatrices hn hx) (canonicalProjSumMatrices_isStarProjection hn hx)
    (canonicalProjSumMatrices_sum hn hx) (fun v ↦ measA v 0) ⟨fun v ↦ hPA v 0, hP_sum⟩
  obtain ⟨KB, _, _, _, UB, hUB⟩ := krs_decomp_arbitrary_canonical hn hx
    (fun w ↦ (canonicalProjSumMatrices hn hx w)ᵀ)
    (canonicalProjSumMatrices_transpose_isStarProjection hn hx)
    (canonicalProjSumMatrices_transpose_sum hn hx) (fun w ↦ measB w 0) ⟨fun w ↦ hPB w 0, hQ_sum⟩
  have _ : FiniteDimensional ℂ KA := finiteDimensional_of_tensorProduct_left hd UA
  have _ : FiniteDimensional ℂ KB := finiteDimensional_of_tensorProduct_left hd UB
  let VA := UA.toLinearIsometry; let VB := UB.toLinearIsometry
  let swap := tensorSwapMid ℂ^[d] KA ℂ^[d] KB; let z := swap (tpIso VA VB ψ)
  have hz_norm : ‖z‖ = 1 := by
    dsimp only [z, swap]; rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map, hψ_norm]
  let P0 : Fin n → ℂ^[d] →L[ℂ] ℂ^[d] := fun v ↦ matrixToCLM (canonicalProjSumMatrices hn hx v)
  let Q0 : Fin n → ℂ^[d] →L[ℂ] ℂ^[d] := fun w ↦ matrixToCLM (canonicalProjSumMatrices hn hx w)ᵀ
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i <;> simp
  have h00 : ∀ v w : Fin n, swap (tpIso VA VB (tpL (measA v 0) (measB w 0) ψ)) =
      tpL (tpL (P0 v) (Q0 w)) (1 : (KA ⊗[ℂ] KB) →L[ℂ] (KA ⊗[ℂ] KB)) z :=
    fun v w ↦ swapMid_tpIso_tensorL VA VB (hUA v) (hUB w) ψ
  have hstep := selfTests_step VA VB ψ measA measB hsA hsB P0 Q0
    (fun v ξ ↦ hUA v ξ) (fun w ξ ↦ hUB w ξ)
  let N_tilde := canonicalTensorOp (canonicalProjSumMatrices hn hx)
  have hN_def : N_tilde = ∑ v : Fin n, tpL (P0 v) (Q0 v) := canonicalTensorOp_def _
  have hN_act : tpL N_tilde (1 : (KA ⊗[ℂ] KB) →L[ℂ] (KA ⊗[ℂ] KB)) z =
      swap (tpIso VA VB (∑ v : Fin n, tpL (measA v 0) (measB v 0) ψ)) := by
    rw [hN_def, tpL_sum_left, sum_apply]
    change _ = swap.toLinearEquiv
      ((tpIso VA VB).toLinearMap (∑ v : Fin n, tpL (measA v 0) (measB v 0) ψ))
    rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun v _ ↦ (h00 v v).symm
  have hz_exp : (⟪z, tpL N_tilde (1 : (KA ⊗[ℂ] KB) →L[ℂ] (KA ⊗[ℂ] KB)) z⟫_ℂ).re = x := by
    rw [hN_act]; dsimp only [z, swap]
    rw [LinearIsometryEquiv.inner_map_map, LinearIsometry.inner_map_map, inner_sum, Complex.re_sum]
    have hterm : ∀ v : Fin n, (⟪ψ, tpL (measA v 0) (measB v 0) ψ⟫_ℂ).re =
        canonicalProjSumCorrelation hn hx v v 0 0 := fun v ↦ by
      rw [← S₀.correlation_apply v v 0 0, hS₀_corr]
    simp_rw [hterm]; exact sum_canonicalProjSumCorrelation_diag hn hx
  obtain ⟨_, hN_pos, hN_le, _, hN_eig⟩ := max_eigenvalue_projSum_tensor hn hx
    (canonicalProjSumMatrices_isStarProjection hn hx) (canonicalProjSumMatrices_sum hn hx)
  obtain ⟨ψ_junk, hjunk_norm, hz_eq⟩ :=
    factor_maxEigenvalue_tensor N_tilde hN_pos hN_le hN_eig z hz_norm hz_exp hd
  have hst_goal : ‖swap (tpIso VA VB ψ) -
      maxEntangledState (krsDen n (krsIndex hn hx)) ⊗ₜ[ℂ] ψ_junk‖ ≤ 0 := by
    dsimp only [z, swap] at hz_eq; rw [hz_eq, sub_self, norm_zero]
  have hmeas_goal : ∀ v w i j,
      ‖swap (tpIso VA VB (tpL (measA v i) (measB w j) ψ)) -
        (tpL (if i = 0 then krsCanonicalProjections n (krsIndex hn hx) v
          else 1 - krsCanonicalProjections n (krsIndex hn hx) v)
          (if j = 0 then matrixToCLM (canonicalProjSumMatrices hn hx w)ᵀ
          else 1 - matrixToCLM (canonicalProjSumMatrices hn hx w)ᵀ))
          (maxEntangledState (krsDen n (krsIndex hn hx))) ⊗ₜ[ℂ] ψ_junk‖ ≤ 0 := by
    intro v w i j
    rw [hstep v w i j]; dsimp only [z, swap] at hz_eq
    rw [hz_eq, TensorProduct.mapL_tmul, one_apply_eq_self]
    simp_rw [← matrixToCLM_canonicalProjSumMatrices hn hx v]
    dsimp only [P0, Q0, d]; rw [sub_self, norm_zero]
  rw [isLocalDilation_def]
  refine isLocalEpsDilation_of_hilbertSpaces (S_tilde := canonicalProjSumStrategy hn hx) (S := S₀)
    VA VB ψ_junk hjunk_norm ?_ (fun v w i j ↦ ?_)
  · rw [canonicalProjSumStrategy_state]; dsimp only [S₀]; exact hst_goal
  · rw [canonicalProjSumStrategy_state, canonicalProjSumStrategy_measA_def,
      canonicalProjSumStrategy_measB_def]; dsimp only [S₀]; exact hmeas_goal v w i j

/-- **Theorem 6.1 (L537–539)**: for `n ≥ 3` and `x ∈ Λ_n`, the canonical
synchronous correlation `canonicalProjSumCorrelation hn hx` self-tests the canonical strategy
`canonicalProjSumStrategy hn hx`. -/
theorem selfTests_canonicalProjSum {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n) :
    SelfTests (canonicalProjSumCorrelation hn hx) (canonicalProjSumStrategy hn hx) := by
  rw [selfTests_iff]; refine ⟨canonicalProjSumStrategy_correlation hn hx, fun S hS ↦ ?_⟩
  obtain ⟨S', hdim', hfull', hdil', hcorr'⟩ := exists_fullSchmidtRank_localDilation
    (hS ▸ isSynchronousCorrelation_canonicalProjSumCorrelation hn hx)
  have hS' : S'.correlation = canonicalProjSumCorrelation hn hx := hcorr'.trans hS
  suffices hdil_tilde : IsLocalDilation (canonicalProjSumStrategy hn hx) S' from
    isLocalDilation_trans hdil_tilde hdil'
  rcases S' with ⟨r, dB, ψ, hψ_norm, measA, measB, hmA, hmB, hsA, hsB⟩
  dsimp only at hdim' hfull' hS'; subst hdim'
  let S₀ : QuantumStrategy n n 2 2 := ⟨r, r, ψ, hψ_norm, measA, measB, hmA, hmB, hsA, hsB⟩
  have hS₀_corr : S₀.correlation = canonicalProjSumCorrelation hn hx := hS'
  obtain ⟨hsync_swap, _, _, hfull_res⟩ :=
    synchronous_proj_strat (hS₀_corr ▸ isSynchronousCorrelation_canonicalProjSumCorrelation hn hx)
  obtain ⟨_, hPA, hPB, _⟩ := hfull_res hfull'
  let P_mat : Fin n → Mat[r, r] := fun v ↦ clmToMatrix (measA v 0)
  let Q_mat : Fin n → Mat[r, r] := fun w ↦ clmToMatrix (measB w 0)
  let P := ∑ v : Fin n, P_mat v; let Q := ∑ w : Fin n, Q_mat w
  let ρ_A := reducedDensityLeft ψ; let ρ_B := reducedDensityRight ψ
  have hPH : ∀ v, (P_mat v)ᴴ = P_mat v := fun v ↦ by
    dsimp only [P_mat]; rw [← clmToMatrix_adjoint, (hmA v 0).isSelfAdjoint.adjoint_eq]
  have hQH : ∀ w, (Q_mat w)ᴴ = Q_mat w := fun w ↦ by
    dsimp only [Q_mat]; rw [← clmToMatrix_adjoint, (hmB w 0).isSelfAdjoint.adjoint_eq]
  have hAB_re : ∀ v w : Fin n, (⟪tpL (measA v 0) idCLM[r] ψ, tpL (measA w 0) idCLM[r] ψ⟫_ℂ).re =
      canonicalProjSumCorrelation hn hx v w 0 0 := fun v w ↦ by
    rw [hsync_swap w 0, inner_tensorL_left (hmA v 0).isSelfAdjoint, tensorL_left_comp_right,
      ← S₀.correlation_apply v w 0 0, hS₀_corr]
  have hA_diag : ∀ v : Fin n, (⟪ψ, tpL (measA v 0) idCLM[r] ψ⟫_ℂ).re =
      canonicalProjSumCorrelation hn hx v v 0 0 := fun v ↦ by
    rw [show tpL (measA v 0) idCLM[r] ψ = tpL (measA v 0) idCLM[r] (tpL (measA v 0) idCLM[r] ψ)
      from by rw [← tpL_comp_left, ← ContinuousLinearMap.mul_def, (hPA v 0).isIdempotentElem.eq],
      ← inner_tensorL_left (hmA v 0).isSelfAdjoint]; exact hAB_re v v
  have hB_diag : ∀ w : Fin n, (⟪ψ, tpL idCLM[r] (measB w 0) ψ⟫_ℂ).re =
      canonicalProjSumCorrelation hn hx w w 0 0 := fun w ↦ by
    rw [← hsync_swap w 0]; exact hA_diag w
  have hP_tr : ((P * ρ_A).trace).re = x := by
    rw [← stateTrace_def, stateTrace_reducedDensityLeft, matrixToCLM_sum, tpL_sum_left, sum_apply]
    simp_rw [P_mat, matrixToCLM_clmToMatrix]; rw [inner_sum, Complex.re_sum]; simp_rw [hA_diag]
    exact sum_canonicalProjSumCorrelation_diag hn hx
  have hPP_tr : ((Pᴴ * P * ρ_A).trace).re = x ^ 2 := by
    rw [conjTranspose_sum_eq_self Finset.univ P_mat (fun v _ ↦ hPH v)]; dsimp only [P]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine (Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_).trans
      (sum_canonicalProjSumCorrelation_all hn hx)
    rw [← stateTrace_def, stateTrace_reducedDensityLeft, matrixToCLM_mul, tpL_comp_left]
    simp only [P_mat, matrixToCLM_clmToMatrix]; rw [← inner_tensorL_left (hmA v 0).isSelfAdjoint]
    exact hAB_re v w
  have hQ_tr : ((Q * ρ_B).trace).re = x := by
    rw [← stateTrace_def, stateTrace_reducedDensityRight, matrixToCLM_sum, tpL_sum_right, sum_apply]
    simp_rw [Q_mat, matrixToCLM_clmToMatrix]; rw [inner_sum, Complex.re_sum]; simp_rw [hB_diag]
    exact sum_canonicalProjSumCorrelation_diag hn hx
  have hQQ_tr : ((Qᴴ * Q * ρ_B).trace).re = x ^ 2 := by
    rw [conjTranspose_sum_eq_self Finset.univ Q_mat (fun w _ ↦ hQH w)]; dsimp only [Q]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine (Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_).trans
      (sum_canonicalProjSumCorrelation_all hn hx)
    rw [← stateTrace_def, stateTrace_reducedDensityRight, matrixToCLM_mul, tpL_comp_right]
    simp only [Q_mat, matrixToCLM_clmToMatrix]; rw [← inner_tensorL_right (hmB v 0).isSelfAdjoint,
      ← hsync_swap v 0, ← hsync_swap w 0]; exact hAB_re v w
  have hdef := (stateSeminorm_reducedDensity_definiteness_iff_isFullSchmidtRank ψ).mpr hfull'
  exact selfTests_canonicalProjSum_of_sums hn hx ψ hψ_norm measA measB hmA hmB hsA hsB hS₀_corr
    hPA hPB (sum_mat_eq_smul_one_of_tr (isDensityMatrix_reducedDensityLeft hψ_norm) hdef.1
      (fun v ↦ measA v 0) hPH x hP_tr hPP_tr)
    (sum_mat_eq_smul_one_of_tr (isDensityMatrix_reducedDensityRight hψ_norm) hdef.2
      (fun w ↦ measB w 0) hQH x hQ_tr hQQ_tr)

end ExactSelfTest

section ApproxRepresentation

/-- **Definition 6.2 (L566–573)**: an `n`-tuple of matrices `X` in
`M_r(ℂ)` is a `(δ, σ)`-**approximate polynomial representation** of a finite set `s` of
noncommutative `⋆`-polynomial relations `rels` if `‖rels_i(X, X^*)‖_σ ≤ δ` for every `i ∈ s`. -/
def IsApproxPolyRep {n r : ℕ} (δ : ℝ) (σ : Mat[r, r]) {ι : Type*} (s : Finset ι)
    (rels : ι → FreeStarAlgebra (Fin n)) (X : Fin n → Mat[r, r]) : Prop :=
  ∀ i ∈ s, stateSeminorm σ (CStarMatrix.ofMatrix.symm
    (FreeStarAlgebra.lift (fun v ↦ CStarMatrix.ofMatrix (X v)) (rels i))) ≤ δ

theorem isApproxPolyRep_def {n r : ℕ} (δ : ℝ) (σ : Mat[r, r]) {ι : Type*} (s : Finset ι)
    (rels : ι → FreeStarAlgebra (Fin n)) (X : Fin n → Mat[r, r]) :
    IsApproxPolyRep δ σ s rels X = ∀ i ∈ s, stateSeminorm σ (CStarMatrix.ofMatrix.symm
      (FreeStarAlgebra.lift (fun v ↦ CStarMatrix.ofMatrix (X v)) (rels i))) ≤ δ := by rfl

@[simp, grind =] theorem isApproxPolyRep_iff {n r : ℕ} {δ : ℝ} {σ : Mat[r, r]} {ι : Type*}
    {s : Finset ι} {rels : ι → FreeStarAlgebra (Fin n)} {X : Fin n → Mat[r, r]} :
    IsApproxPolyRep δ σ s rels X ↔ ∀ i ∈ s, stateSeminorm σ (CStarMatrix.ofMatrix.symm
      (FreeStarAlgebra.lift (fun v ↦ CStarMatrix.ofMatrix (X v)) (rels i))) ≤ δ := by
  exact Iff.rfl

/-- The defining `2n + 1` noncommutative `⋆`-polynomial relations for the projection-sum algebra
`\mathcal{P}_{n, x}` (`(5.2)`): `x_v^* - x_v`, `x_v^2 - x_v`, and
`(∑_v x_v) - x · 1`. -/
def krsApproxRelations (n : ℕ) (x : ℝ) :
    (Fin n ⊕ Fin n) ⊕ Unit → FreeStarAlgebra (Fin n)
  | Sum.inl (Sum.inl v) => star (FreeStarAlgebra.of v) - FreeStarAlgebra.of v
  | Sum.inl (Sum.inr v) => FreeStarAlgebra.of v * FreeStarAlgebra.of v - FreeStarAlgebra.of v
  | Sum.inr () => (∑ v : Fin n, FreeStarAlgebra.of v) - (x : ℂ) • (1 : FreeStarAlgebra (Fin n))

@[simp] theorem krsApproxRelations_inl_inl (n : ℕ) (x : ℝ) (v : Fin n) : krsApproxRelations n x
    (Sum.inl (Sum.inl v)) = star (FreeStarAlgebra.of v) - FreeStarAlgebra.of v := by rfl

@[simp] theorem krsApproxRelations_inl_inr (n : ℕ) (x : ℝ) (v : Fin n) :
    krsApproxRelations n x (Sum.inl (Sum.inr v)) =
      FreeStarAlgebra.of v * FreeStarAlgebra.of v - FreeStarAlgebra.of v := by rfl

@[simp] theorem krsApproxRelations_inr (n : ℕ) (x : ℝ) : krsApproxRelations n x (Sum.inr ()) =
    (∑ v : Fin n, FreeStarAlgebra.of v) - (x : ℂ) • (1 : FreeStarAlgebra (Fin n)) := by rfl

theorem isApproxPolyRep_krsApproxRelations_iff {n r : ℕ} {δ : ℝ} {σ : Mat[r, r]}
    {x : ℝ} {X : Fin n → Mat[r, r]} :
    IsApproxPolyRep δ σ Finset.univ (krsApproxRelations n x) X ↔
      (∀ v : Fin n, stateSeminorm σ ((X v)ᴴ - X v) ≤ δ) ∧
      (∀ v : Fin n, stateSeminorm σ (X v ^ 2 - X v) ≤ δ) ∧
      stateSeminorm σ ((∑ v : Fin n, X v) - (x : ℂ) • 1) ≤ δ := by
  have h1 : ∀ v, CStarMatrix.ofMatrix.symm (FreeStarAlgebra.lift
      (fun w ↦ CStarMatrix.ofMatrix (X w)) (krsApproxRelations n x (Sum.inl (Sum.inl v)))) =
      (X v)ᴴ - X v := fun v ↦ by
    rw [ofMatrix_symm_eq]; simp only [krsApproxRelations_inl_inl, map_sub, map_star,
      FreeStarAlgebra.lift_of, CStarMatrix.ofMatrix_eq_ofMatrixStarAlgEquiv,
      StarAlgEquiv.symm_apply_apply, Matrix.star_eq_conjTranspose]
  have h2 : ∀ v, CStarMatrix.ofMatrix.symm (FreeStarAlgebra.lift
      (fun w ↦ CStarMatrix.ofMatrix (X w)) (krsApproxRelations n x (Sum.inl (Sum.inr v)))) =
      X v ^ 2 - X v := fun v ↦ by
    rw [ofMatrix_symm_eq]; simp only [krsApproxRelations_inl_inr, map_sub, map_mul,
      FreeStarAlgebra.lift_of, CStarMatrix.ofMatrix_eq_ofMatrixStarAlgEquiv,
      StarAlgEquiv.symm_apply_apply, sq]
  have h3 : CStarMatrix.ofMatrix.symm (FreeStarAlgebra.lift
      (fun w ↦ CStarMatrix.ofMatrix (X w)) (krsApproxRelations n x (Sum.inr ()))) =
      (∑ v : Fin n, X v) - (x : ℂ) • 1 := by
    rw [ofMatrix_symm_eq]; simp only [krsApproxRelations_inr, map_sub, map_sum, map_smul, map_one,
      FreeStarAlgebra.lift_of, CStarMatrix.ofMatrix_eq_ofMatrixStarAlgEquiv,
      StarAlgEquiv.symm_apply_apply]
  rw [isApproxPolyRep_iff]
  refine ⟨fun h ↦ ⟨fun v ↦ h1 v ▸ h _ (Finset.mem_univ _), fun v ↦ h2 v ▸ h _ (Finset.mem_univ _),
      h3 ▸ h _ (Finset.mem_univ _)⟩, fun ⟨ha, hb, hc⟩ i _ ↦ ?_⟩
  rcases i with (v | v) | ⟨⟩
  · exact (h1 v).symm ▸ ha v
  · exact (h2 v).symm ▸ hb v
  · exact h3.symm ▸ hc

end ApproxRepresentation

section AlmostCorrelation

private lemma sum_canonicalProjSumStrategy_marginalB_zero {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) :
    ∑ w : Fin n, (canonicalProjSumStrategy hn hx).marginalB w 0 = x := by
  have hterm : ∀ w : Fin n, (canonicalProjSumStrategy hn hx).marginalB w 0 = x / n := fun w ↦ by
    rw [(canonicalProjSumStrategy hn hx).marginalB_eq_sum w w 0, Fin.sum_univ_two,
      canonicalProjSumStrategy_correlation]
    obtain ⟨h00, _, h10, _⟩ := (canonicalProjSumCorrelation_table hn hx w w).1 rfl
    rw [h00, h10, add_zero]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [(Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)]

private lemma c_mul_rpow_sq (n : ℕ) {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) :
    (Real.sqrt ((n : ℝ) ^ 2 + (1 + 2 * x) * Real.sqrt δ) * δ ^ (1 / 4 : ℝ)) ^ 2 =
      (n : ℝ) ^ 2 * Real.sqrt δ + (1 + 2 * x) * δ := by
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · simp
  · have hpow : (δ ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt δ := by
      rw [sq, ← Real.rpow_add hδ_pos, show (1 / 4 : ℝ) + (1 / 4 : ℝ) = 1 / 2 by norm_num,
        Real.sqrt_eq_rpow]
    rw [mul_pow, Real.sq_sqrt (by positivity), hpow, add_mul, mul_assoc, Real.mul_self_sqrt hδ]

private lemma two_sqrt_le_c_rpow {n : ℕ} (hn : 3 ≤ n) {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1) :
    2 * Real.sqrt δ ≤ Real.sqrt ((n : ℝ) ^ 2 + (1 + 2 * x) * Real.sqrt δ) * δ ^ (1 / 4 : ℝ) := by
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [c_mul_rpow_sq n hx hδ, mul_pow, Real.sq_sqrt hδ]
  have hsqrt_ge : δ ≤ Real.sqrt δ :=
    (Real.sqrt_sq hδ).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
  have hn9 : (9 : ℝ) ≤ (n : ℝ) ^ 2 := by have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; nlinarith
  have h4 : 4 * δ ≤ (n : ℝ) ^ 2 * Real.sqrt δ := by nlinarith [Real.sqrt_nonneg δ]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 2 * x) hδ]

private lemma approx_sum_seminorm_le {n r : ℕ} {x δ : ℝ} (hx0 : 0 ≤ x) (hδ : 0 ≤ δ)
    {ρ P : Mat[r, r]} (hρ : IsDensityMatrix ρ) (hPH : Pᴴ = P)
    (hP_tr : x - δ ≤ ((P * ρ).trace).re)
    (hPP_tr : ((Pᴴ * P * ρ).trace).re ≤ x ^ 2 + δ + (n : ℝ) ^ 2 * Real.sqrt δ) :
    stateSeminorm ρ (P - (x : ℂ) • 1) ≤
      Real.sqrt ((n : ℝ) ^ 2 + (1 + 2 * x) * Real.sqrt δ) * δ ^ (1 / 4 : ℝ) := by
  refine (sq_le_sq₀ (stateSeminorm_nonneg _ _) (by positivity)).mp ?_
  rw [stateSeminorm_sum_sub_smul_one_sq hρ hPH x, c_mul_rpow_sq n hx0 hδ]; nlinarith

private lemma approx_proj_seminorm_le {n r : ℕ} (hn : 3 ≤ n) {x δ : ℝ} (hx0 : 0 ≤ x) (hδ : 0 ≤ δ)
    {ρ M : Mat[r, r]} (hρ : IsDensityMatrix ρ) (hM1 : ‖matrixToCLM M‖ ≤ 1)
    (hsmall : stateSeminorm ρ (M - M ^ 2) ≤ 2 * Real.sqrt δ) :
    stateSeminorm ρ (M ^ 2 - M) ≤
      Real.sqrt ((n : ℝ) ^ 2 + (1 + 2 * x) * Real.sqrt δ) * δ ^ (1 / 4 : ℝ) := by
  by_cases hδ1 : δ ≤ 1
  · rw [stateSeminorm_sub_comm]; exact hsmall.trans (two_sqrt_le_c_rpow hn hx0 hδ hδ1)
  · push Not at hδ1
    have hnorm : stateSeminorm ρ (M ^ 2 - M) ≤ 2 := by
      refine (stateSeminorm_le_opNorm hρ _).trans ?_
      rw [matrixToCLM_sub, show M ^ 2 = M * M from sq _, matrixToCLM_mul]
      exact (norm_sub_le _ _).trans (by
        nlinarith [norm_nonneg (matrixToCLM M),
          ContinuousLinearMap.opNorm_comp_le (matrixToCLM M) (matrixToCLM M)])
    have hn_le_C : (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2 + (1 + 2 * x) * Real.sqrt δ) :=
      Real.le_sqrt_of_sq_le
        (by linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 2 * x) (Real.sqrt_nonneg δ)])
    exact hnorm.trans (((Nat.cast_le.mpr (show 2 ≤ n by omega) : (2 : ℝ) ≤ n).trans
      hn_le_C).trans (le_mul_of_one_le_right (Real.sqrt_nonneg _)
        (Real.one_le_rpow hδ1.le (by norm_num))))

/-- **Lemma 6.3 (L575–581)**: if `S` induces a correlation within
`ℓ¹`-distance `δ` of `canonicalProjSumCorrelation hn hx`, then both Alice's measurements `E` and
Bob's measurements `F` form `(C δ^{1/4}, ρ_A)`- and `(C δ^{1/4}, ρ_B)`-approximate representations
of `krsApproxRelations n x`, where `C = √(n² + (1 + 2x) √δ)`. -/
theorem almost_corr_implies_approx_rep {n : ℕ} {x δ : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n)
    (hδ : 0 ≤ δ) (S : QuantumStrategy n n 2 2)
    (hdist : correlationL1Dist S.correlation (canonicalProjSumCorrelation hn hx) ≤ δ) :
    let E : Fin n → Mat[S.dimA, S.dimA] := fun v ↦ clmToMatrix (S.measA v 0)
    let F : Fin n → Mat[S.dimB, S.dimB] := fun w ↦ clmToMatrix (S.measB w 0)
    let C : ℝ := Real.sqrt ((n : ℝ) ^ 2 + (1 + 2 * x) * Real.sqrt δ)
    stateSeminorm (reducedDensityLeft S.state) ((∑ v : Fin n, E v) - (x : ℂ) • 1) ≤
        C * δ ^ (1 / 4 : ℝ) ∧
      stateSeminorm (reducedDensityLeft S.state) ((x : ℂ) • 1 - ∑ v : Fin n, E v) ≤
        C * δ ^ (1 / 4 : ℝ) ∧
      (∀ v : Fin n, stateSeminorm (reducedDensityLeft S.state) (E v ^ 2 - E v) ≤
        C * δ ^ (1 / 4 : ℝ)) ∧
      IsApproxPolyRep (C * δ ^ (1 / 4 : ℝ)) (reducedDensityLeft S.state) Finset.univ
        (krsApproxRelations n x) E ∧
      stateSeminorm (reducedDensityRight S.state) ((∑ w : Fin n, F w) - (x : ℂ) • 1) ≤
        C * δ ^ (1 / 4 : ℝ) ∧
      stateSeminorm (reducedDensityRight S.state) ((x : ℂ) • 1 - ∑ w : Fin n, F w) ≤
        C * δ ^ (1 / 4 : ℝ) ∧
      (∀ w : Fin n, stateSeminorm (reducedDensityRight S.state) (F w ^ 2 - F w) ≤
        C * δ ^ (1 / 4 : ℝ)) ∧
      IsApproxPolyRep (C * δ ^ (1 / 4 : ℝ)) (reducedDensityRight S.state) Finset.univ
        (krsApproxRelations n x) F := by
  intro E F C; have hx0 : 0 ≤ x := krsSpectrumSet_nonneg hn hx
  have hC_nn : 0 ≤ C * δ ^ (1 / 4 : ℝ) := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hδ _)
  have hq := mem_synchronousQuantumCorrelations_canonicalProjSumCorrelation hn hx
  let p_tilde := canonicalProjSumCorrelation hn hx; let S_tilde := canonicalProjSumStrategy hn hx
  have hdist' : ∑ v : Fin n, ∑ w : Fin n, ∑ i : Fin 2, ∑ j : Fin 2,
      |S.correlation v w i j - p_tilde v w i j| ≤ δ := by rwa [← correlationL1Dist_def]
  have hmA_ge : x - δ ≤ ∑ v : Fin n, S.marginalA v 0 := by
    have hsub : |∑ v : Fin n, S.marginalA v 0 - x| ≤ δ := by
      rw [← sum_canonicalProjSumStrategy_marginalA_zero hn hx, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun v _ ↦ ?_).trans hdist')
      rw [S.marginalA_eq_sum v v 0, S_tilde.marginalA_eq_sum v v 0,
        canonicalProjSumStrategy_correlation, ← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.single_le_sum (f := fun i ↦ ∑ j,
        |S.correlation v v i j - p_tilde v v i j|) (fun _ _ ↦ by positivity)
        (Finset.mem_univ 0)).trans (Finset.single_le_sum (f := fun w ↦ ∑ i, ∑ j,
        |S.correlation v w i j - p_tilde v w i j|) (fun _ _ ↦ by positivity) (Finset.mem_univ v))
    linarith [(abs_le.mp hsub).1]
  have hmB_ge : x - δ ≤ ∑ w : Fin n, S.marginalB w 0 := by
    have hsub : |∑ w : Fin n, S.marginalB w 0 - x| ≤ δ := by
      rw [← sum_canonicalProjSumStrategy_marginalB_zero hn hx, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun w _ ↦ ?_).trans hdist')
      rw [S.marginalB_eq_sum w w 0, S_tilde.marginalB_eq_sum w w 0,
        canonicalProjSumStrategy_correlation, ← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦
        Finset.single_le_sum (f := fun j ↦ |S.correlation w w i j - p_tilde w w i j|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ 0)).trans (Finset.single_le_sum (f := fun v ↦
        ∑ i, ∑ j, |S.correlation w v i j - p_tilde w v i j|) (fun _ _ ↦ by positivity)
        (Finset.mem_univ w))
    linarith [(abs_le.mp hsub).1]
  have hsum_corr_le : ∑ v : Fin n, ∑ w : Fin n, S.correlation v w 0 0 ≤ x ^ 2 + δ := by
    have hsub : |∑ v : Fin n, ∑ w : Fin n, S.correlation v w 0 0 - x ^ 2| ≤ δ := by
      rw [← sum_canonicalProjSumCorrelation_all hn hx]; simp_rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun v _ ↦
        Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum
        fun w _ ↦ ?_).trans hdist'
      exact (Finset.single_le_sum (f := fun j ↦ |S.correlation v w 0 j - p_tilde v w 0 j|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ 0)).trans (Finset.single_le_sum (f := fun i ↦
        ∑ j, |S.correlation v w i j - p_tilde v w i j|) (fun _ _ ↦ by positivity)
        (Finset.mem_univ 0))
    linarith [(abs_le.mp hsub).2]
  let E_sum := ∑ v : Fin n, E v; let F_sum := ∑ w : Fin n, F w
  have hEH : ∀ v : Fin n, (E v)ᴴ = E v := fun v ↦ by
    dsimp only [E]; rw [← clmToMatrix_adjoint, (S.isPositive_measA v 0).isSelfAdjoint.adjoint_eq]
  have hFH : ∀ w : Fin n, (F w)ᴴ = F w := fun w ↦ by
    dsimp only [F]; rw [← clmToMatrix_adjoint, (S.isPositive_measB w 0).isSelfAdjoint.adjoint_eq]
  have hA_op_norm : ∀ v : Fin n, ‖tpL (S.measA v 0) idCLM[S.dimB] S.state‖ ≤ 1 := fun v ↦
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (norm_tensorL_one_right_le _)
      S.norm_state.le (norm_nonneg _) (norm_nonneg _))).trans
      (by simpa [S.norm_state] using S.norm_measA_le_one v 0)
  have hB_op_norm : ∀ w : Fin n, ‖tpL idCLM[S.dimA] (S.measB w 0) S.state‖ ≤ 1 := fun w ↦
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (norm_tensorL_one_left_le _)
      S.norm_state.le (norm_nonneg _) (norm_nonneg _))).trans
      (by simpa [S.norm_state] using S.norm_measB_le_one w 0)
  have hcorr_in : ∀ v w : Fin n, S.correlation v w 0 0 =
      (⟪tpL (S.measA v 0) idCLM[S.dimB] S.state, tpL idCLM[S.dimA] (S.measB w 0) S.state⟫_ℂ).re :=
    fun v w ↦ by rw [S.correlation_apply v w 0 0, ← tensorL_left_comp_right,
      ← inner_tensorL_left (S.isPositive_measA v 0).isSelfAdjoint]
  have hEE_tr : ((E_sumᴴ * E_sum * reducedDensityLeft S.state).trace).re ≤
      x ^ 2 + δ + (n : ℝ) ^ 2 * Real.sqrt δ := by
    rw [conjTranspose_sum_eq_self Finset.univ E (fun v _ ↦ hEH v)]; dsimp only [E_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    have hdiff : ∀ v w : Fin n, ((E v * E w * reducedDensityLeft S.state).trace).re -
        S.correlation v w 0 0 ≤ Real.sqrt δ := fun v w ↦ by
      have hlhs : ((E v * E w * reducedDensityLeft S.state).trace).re =
          (⟪tpL (S.measA v 0) idCLM[S.dimB] S.state,
            tpL (S.measA w 0) idCLM[S.dimB] S.state⟫_ℂ).re := by
        rw [← stateTrace_def, stateTrace_reducedDensityLeft, matrixToCLM_mul, tpL_comp_left]
        simp only [E, matrixToCLM_clmToMatrix]
        rw [← inner_tensorL_left (S.isPositive_measA v 0).isSelfAdjoint]
      rw [hlhs, hcorr_in v w, ← Complex.sub_re, ← inner_sub_right]
      exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans <| (mul_le_mul
        (hA_op_norm v) (approx_vectors_sync_le hq hδ hdist w 0) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _))
    have hsum_diff : ∑ v : Fin n, ∑ w : Fin n,
        (((E v * E w * reducedDensityLeft S.state).trace).re - S.correlation v w 0 0) ≤
        (n : ℝ) ^ 2 * Real.sqrt δ := (Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum
      fun w _ ↦ hdiff v w).trans_eq (by simp [Finset.sum_const]; ring)
    simp_rw [Finset.sum_sub_distrib] at hsum_diff; linarith
  have hFF_tr : ((F_sumᴴ * F_sum * reducedDensityRight S.state).trace).re ≤
      x ^ 2 + δ + (n : ℝ) ^ 2 * Real.sqrt δ := by
    rw [conjTranspose_sum_eq_self Finset.univ F (fun w _ ↦ hFH w)]; dsimp only [F_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    have hdiff : ∀ v w : Fin n, ((F v * F w * reducedDensityRight S.state).trace).re -
        S.correlation v w 0 0 ≤ Real.sqrt δ := fun v w ↦ by
      have hlhs : ((F v * F w * reducedDensityRight S.state).trace).re =
          (⟪tpL idCLM[S.dimA] (S.measB v 0) S.state,
            tpL idCLM[S.dimA] (S.measB w 0) S.state⟫_ℂ).re := by
        rw [← stateTrace_def, stateTrace_reducedDensityRight, matrixToCLM_mul, tpL_comp_right]
        simp only [F, matrixToCLM_clmToMatrix]
        rw [← inner_tensorL_right (S.isPositive_measB v 0).isSelfAdjoint]
      rw [hlhs, hcorr_in v w, ← Complex.sub_re, ← inner_sub_left]
      refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_); rw [norm_sub_rev]
      exact (mul_le_mul (approx_vectors_sync_le hq hδ hdist v 0) (hB_op_norm w) (norm_nonneg _)
        (Real.sqrt_nonneg _)).trans_eq (mul_one _)
    have hsum_diff : ∑ v : Fin n, ∑ w : Fin n,
        (((F v * F w * reducedDensityRight S.state).trace).re - S.correlation v w 0 0) ≤
        (n : ℝ) ^ 2 * Real.sqrt δ := (Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum
      fun w _ ↦ hdiff v w).trans_eq (by simp [Finset.sum_const]; ring)
    simp_rw [Finset.sum_sub_distrib] at hsum_diff; linarith
  have hE_tr : ((E_sum * reducedDensityLeft S.state).trace).re = ∑ v : Fin n, S.marginalA v 0 := by
    rw [← stateTrace_def, stateTrace_reducedDensityLeft, matrixToCLM_sum, tpL_sum_left, sum_apply]
    simp_rw [E, matrixToCLM_clmToMatrix]; rw [inner_sum, Complex.re_sum]
    simp_rw [← S.marginalA_def]
  have hF_tr : ((F_sum * reducedDensityRight S.state).trace).re = ∑ w : Fin n, S.marginalB w 0 := by
    rw [← stateTrace_def, stateTrace_reducedDensityRight, matrixToCLM_sum, tpL_sum_right, sum_apply]
    simp_rw [F, matrixToCLM_clmToMatrix]; rw [inner_sum, Complex.re_sum]
    simp_rw [← S.marginalB_def]
  have hE_sum_le := approx_sum_seminorm_le hx0 hδ (isDensityMatrix_reducedDensityLeft S.norm_state)
    (conjTranspose_sum_eq_self Finset.univ E (fun v _ ↦ hEH v)) (hE_tr ▸ hmA_ge) hEE_tr
  have hF_sum_le := approx_sum_seminorm_le hx0 hδ (isDensityMatrix_reducedDensityRight S.norm_state)
    (conjTranspose_sum_eq_self Finset.univ F (fun w _ ↦ hFH w)) (hF_tr ▸ hmB_ge) hFF_tr
  have hEv_sq : ∀ v : Fin n, stateSeminorm (reducedDensityLeft S.state) (E v ^ 2 - E v) ≤
      C * δ ^ (1 / 4 : ℝ) := fun v ↦ approx_proj_seminorm_le hn hx0 hδ
    (isDensityMatrix_reducedDensityLeft S.norm_state)
    (by dsimp only [E]; rw [matrixToCLM_clmToMatrix]; exact S.norm_measA_le_one v 0)
    (stateSeminorm_measA_sub_sq_le hq hδ hdist v 0)
  have hFw_sq : ∀ w : Fin n, stateSeminorm (reducedDensityRight S.state) (F w ^ 2 - F w) ≤
      C * δ ^ (1 / 4 : ℝ) := fun w ↦ approx_proj_seminorm_le hn hx0 hδ
    (isDensityMatrix_reducedDensityRight S.norm_state)
    (by dsimp only [F]; rw [matrixToCLM_clmToMatrix]; exact S.norm_measB_le_one w 0)
    (stateSeminorm_measB_sub_sq_le hq hδ hdist w 0)
  exact ⟨hE_sum_le, by rwa [stateSeminorm_sub_comm], hEv_sq,
    isApproxPolyRep_krsApproxRelations_iff.mpr
      ⟨fun v ↦ by simpa [hEH v] using hC_nn, hEv_sq, hE_sum_le⟩,
    hF_sum_le, by rwa [stateSeminorm_sub_comm], hFw_sq,
    isApproxPolyRep_krsApproxRelations_iff.mpr
      ⟨fun w ↦ by simpa [hFH w] using hC_nn, hFw_sq, hF_sum_le⟩⟩

end AlmostCorrelation

section TracialNullIdeal

private lemma tracialNullIdeal_mul_left {A : Type*} [CStarAlgebra A] (τ : A →L[ℂ] ℂ)
    (hτ_pos : ∀ a : A, 0 ≤ (τ (star a * a)).re ∧ (τ (star a * a)).im = 0)
    (z a : A) (ha : τ (star a * a) = 0) : τ (star (z * a) * (z * a)) = 0 := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  obtain ⟨r, hr⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (sub_nonneg.mpr (CStarAlgebra.star_mul_le_algebraMap_norm_sq z))
  have halg : algebraMap ℝ A (‖z‖ ^ 2) = ((‖z‖ ^ 2 : ℝ) : ℂ) • (1 : A) := by
    rw [Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
  have hid : star (r * a) * (r * a) =
      ((‖z‖ ^ 2 : ℝ) : ℂ) • (star a * a) - star (z * a) * (z * a) := by
    rw [star_mul, mul_assoc, ← mul_assoc (star r), ← hr, halg, sub_mul, mul_sub,
      smul_mul_assoc, one_mul, mul_smul_comm, star_mul]; simp only [mul_assoc]
  have hre := congrArg (fun x ↦ (τ x).re) hid
  rw [map_sub, map_smul, ha, smul_zero, zero_sub, Complex.neg_re] at hre
  rw [Complex.ext_iff, Complex.zero_re, Complex.zero_im]
  exact ⟨by linarith [(hτ_pos (z * a)).1, (hτ_pos (r * a)).1], (hτ_pos (z * a)).2⟩

/-- **Lemma 6.4 (L614–616)**: the null ideal `𝔑_τ = {a ∈ A : τ (a^* a) = 0}` of a tracial
positive linear functional `τ : A →L[ℂ] ℂ` on a unital `C*`-algebra `A` is a closed two-sided
ideal of `A`. -/
def tracialNullIdeal {A : Type*} [CStarAlgebra A] (τ : A →L[ℂ] ℂ)
    (hτ_pos : ∀ a : A, 0 ≤ (τ (star a * a)).re ∧ (τ (star a * a)).im = 0)
    (hτ_tr : ∀ a b : A, τ (a * b) = τ (b * a)) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' {a : A | τ (star a * a) = 0} (by simp)
    (fun {a b} ha hb ↦ by
      have hpar : star (a + b) * (a + b) + star (a - b) * (a - b) =
          2 • (star a * a) + 2 • (star b * b) := by
        rw [star_add, star_sub, two_smul, two_smul]; noncomm_ring
      have hre := congrArg (fun x ↦ (τ x).re) hpar
      rw [map_add, map_add, map_nsmul, map_nsmul, Complex.add_re, Complex.add_re,
        Complex.re_nsmul, Complex.re_nsmul, ha, hb, Complex.zero_re, nsmul_zero, add_zero] at hre
      rw [Set.mem_ofPred_eq, Complex.ext_iff, Complex.zero_re, Complex.zero_im]
      exact ⟨by linarith [(hτ_pos (a + b)).1, (hτ_pos (a - b)).1], (hτ_pos (a + b)).2⟩)
    (fun {a} ha ↦ by simpa using ha) (fun {z a} ha ↦ tracialNullIdeal_mul_left τ hτ_pos z a ha)
    (fun {a z} ha ↦ by
      have hleft := tracialNullIdeal_mul_left τ hτ_pos (star z) (star a)
        (by rw [star_star, hτ_tr a (star a)]; exact ha)
      rw [← star_mul] at hleft; change τ (star (a * z) * (a * z)) = 0
      rwa [show τ (star (a * z) * (a * z)) = τ (star (star (a * z)) * star (a * z)) by
        rw [star_star, hτ_tr]])

@[simp] theorem mem_tracialNullIdeal_iff {A : Type*} [CStarAlgebra A] (τ : A →L[ℂ] ℂ)
    (hτ_pos : ∀ a : A, 0 ≤ (τ (star a * a)).re ∧ (τ (star a * a)).im = 0)
    (hτ_tr : ∀ a b : A, τ (a * b) = τ (b * a)) {a : A} :
    a ∈ tracialNullIdeal τ hτ_pos hτ_tr ↔ τ (star a * a) = 0 := by simp [tracialNullIdeal]

theorem isClosed_tracialNullIdeal {A : Type*} [CStarAlgebra A] (τ : A →L[ℂ] ℂ)
    (hτ_pos : ∀ a : A, 0 ≤ (τ (star a * a)).re ∧ (τ (star a * a)).im = 0)
    (hτ_tr : ∀ a b : A, τ (a * b) = τ (b * a)) :
    IsClosed (tracialNullIdeal τ hτ_pos hτ_tr : Set A) := by
  rw [show (tracialNullIdeal τ hτ_pos hτ_tr : Set A) = (fun a : A ↦ τ (star a * a)) ⁻¹' {(0 : ℂ)}
    from Set.ext fun a ↦ mem_tracialNullIdeal_iff τ hτ_pos hτ_tr]
  exact isClosed_singleton.preimage (τ.continuous.comp (continuous_star.mul continuous_id))

end TracialNullIdeal

section GowersHatamiAlg

private lemma complex_of_rat_approx (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q₁ q₂ : ℚ, ‖((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I - z‖ < ε := by
  obtain ⟨q₁, _, _⟩ := exists_rat_btwn (show z.re - ε / 2 < z.re by linarith)
  obtain ⟨q₂, _, _⟩ := exists_rat_btwn (show z.im - ε / 2 < z.im by linarith)
  refine ⟨q₁, q₂, ?_⟩
  have hdiff : ((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I - z = (((q₁ : ℝ) - z.re : ℝ) : ℂ) +
      (((q₂ : ℝ) - z.im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp
  rw [hdiff]; refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [(abs_lt.mpr ⟨by linarith, by linarith⟩ : |(q₁ : ℝ) - z.re| < ε / 2),
    (abs_lt.mpr ⟨by linarith, by linarith⟩ : |(q₂ : ℝ) - z.im| < ε / 2)]

private lemma denseRange_ratList_universalCStar (n : ℕ) :
    let 𝔄 := UniversalCStarAlgebra (Fin n) (fun _ ↦ 1) ∅
    let qToC : ℚ × ℚ → ℂ := fun p ↦ ((p.1 : ℝ) : ℂ) + ((p.2 : ℝ) : ℂ) * Complex.I
    let embed : List (List (Fin n ⊕ Fin n) × (ℚ × ℚ)) → 𝔄 := fun l ↦
      UniversalCStarAlgebra.toStarAlgHom (Fin n) (fun _ ↦ 1) ∅
        (l.map fun e ↦ FreeStarAlgebra.single (FreeMonoid.ofList e.1) (qToC e.2)).sum
    DenseRange embed := by
  intro 𝔄 qToC embed; rw [Metric.denseRange_iff]; intro x ε hε
  let toEmbed := UniversalCStarAlgebra.toStarAlgHom (Fin n) (fun _ ↦ 1) ∅
  obtain ⟨a, ha⟩ := (Metric.denseRange_iff.mp
    (UniversalCStarAlgebra.denseRange_toStarAlgHom (Fin n) (fun _ ↦ 1) ∅)) x (ε / 2) (by linarith)
  let N : ℝ := (a.support.card : ℝ) + 1; have hN_pos : 0 < N := by positivity
  have happrox : ∀ w : FreeMonoid (Fin n ⊕ Fin n),
      ∃ p : ℚ × ℚ, ‖qToC p - a.coeff w‖ < (ε / 2) / N := fun w ↦ by
    obtain ⟨q₁, q₂, hq⟩ := complex_of_rat_approx (a.coeff w) (ε := (ε / 2) / N) (by positivity)
    exact ⟨(q₁, q₂), by simpa [qToC] using hq⟩
  choose p hp using happrox; let l := a.support.toList.map fun w ↦ (w.toList, p w)
  have hl_sum : (l.map fun e ↦ FreeStarAlgebra.single (FreeMonoid.ofList e.1) (qToC e.2)).sum =
      ∑ w ∈ a.support, FreeStarAlgebra.single w (qToC (p w)) := by
    dsimp only [l]; rw [List.map_map]
    change (a.support.toList.map fun w ↦ FreeStarAlgebra.single w (qToC (p w))).sum = _
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList, ← Finset.sum_eq_multiset_sum]
  have hnorm_single : ∀ (w : FreeMonoid (Fin n ⊕ Fin n)) (c : ℂ),
      ‖toEmbed (FreeStarAlgebra.single w c)‖ ≤ ‖c‖ := fun w c ↦ by
    rw [UniversalCStarAlgebra.norm_toStarAlgHom]
    refine (universalSeminorm_le_normBound _ _ _ _).trans ?_; rw [FreeStarAlgebra.normBound_def]
    by_cases hc : c = 0
    · simp [hc]
    · have hsupp : (FreeStarAlgebra.single w c).support = {w} := by
        ext u; simp only [FreeStarAlgebra.mem_support_iff, Finset.mem_singleton]
        by_cases hu : u = w
        · subst hu; simp [hc]
        · simp [hu, FreeStarAlgebra.coeff_single_of_ne hu]
      have hprod : (w.toList.map (Sum.elim (fun _ : Fin n ↦ max (max (1 : ℝ) 0) 0)
          (fun _ : Fin n ↦ max (max (1 : ℝ) 0) 0))).prod = 1 := by
        induction w using FreeMonoid.inductionOn with
        | one => simp | of g => cases g <;> simp | mul _ _ => simp [FreeMonoid.toList_mul]
      rw [hsupp, Finset.sum_singleton, FreeStarAlgebra.coeff_single_self, hprod, mul_one]
  have hdiff_a : ‖embed l - toEmbed a‖ < ε / 2 := by
    dsimp only [embed]; rw [hl_sum, ← map_sub]
    have ha_sum : a = ∑ w ∈ a.support, FreeStarAlgebra.single w (a.coeff w) := by
      conv_lhs => rw [FreeStarAlgebra.eq_sum_support_smul_single_one a]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [FreeStarAlgebra.smul_single, mul_one]
    have hsub_eq : (∑ w ∈ a.support, FreeStarAlgebra.single w (qToC (p w))) - a =
        ∑ w ∈ a.support, FreeStarAlgebra.single w (qToC (p w) - a.coeff w) := by
      nth_rw 2 [ha_sum]; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      symm; rw [← mul_one (qToC (p w) - a.coeff w), ← FreeStarAlgebra.smul_single, sub_smul,
        FreeStarAlgebra.smul_single, FreeStarAlgebra.smul_single, mul_one, mul_one]
    rw [hsub_eq, map_sum]; refine (norm_sum_le _ _).trans_lt ?_
    by_cases hsupp : a.support.Nonempty
    · refine (Finset.sum_lt_sum_of_nonempty hsupp fun w _ ↦
          (hnorm_single w _).trans_lt (hp w)).trans_le ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc', ← div_mul_eq_mul_div]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one hN_pos).mpr (by dsimp [N]; linarith))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hsupp, Finset.sum_empty]; positivity
  refine ⟨l, (dist_triangle x (toEmbed a) (embed l)).trans_lt ?_⟩
  rw [dist_comm (toEmbed a), dist_eq_norm (embed l)]; linarith

private lemma exists_weakStar_tracial_limit {n : ℕ}
    (φ : ℕ → UniversalCStarAlgebra (Fin n) (fun _ ↦ 1) ∅ →L[ℂ] ℂ)
    (hφ_norm : ∀ k a, ‖φ k a‖ ≤ ‖a‖)
    (hφ_pos : ∀ k a, 0 ≤ (φ k (star a * a)).re ∧ (φ k (star a * a)).im = 0)
    (hφ_comm : ∀ w₁ w₂ : FreeMonoid (Fin n ⊕ Fin n), Tendsto (fun k ↦
      φ k (UniversalCStarAlgebra.toStarAlgHom (Fin n) (fun _ ↦ 1) ∅ (FreeStarAlgebra.single w₁ 1) *
        UniversalCStarAlgebra.toStarAlgHom (Fin n) (fun _ ↦ 1) ∅ (FreeStarAlgebra.single w₂ 1) -
        UniversalCStarAlgebra.toStarAlgHom (Fin n) (fun _ ↦ 1) ∅ (FreeStarAlgebra.single w₂ 1) *
        UniversalCStarAlgebra.toStarAlgHom (Fin n) (fun _ ↦ 1) ∅ (FreeStarAlgebra.single w₁ 1)))
      atTop (𝓝 0)) :
    ∃ (ns : ℕ → ℕ) (τ : UniversalCStarAlgebra (Fin n) (fun _ ↦ 1) ∅ →L[ℂ] ℂ),
      StrictMono ns ∧ (∀ a, Tendsto (fun m ↦ φ (ns m) a) atTop (𝓝 (τ a))) ∧
      (∀ a, 0 ≤ (τ (star a * a)).re ∧ (τ (star a * a)).im = 0) ∧
      (∀ a b, τ (a * b) = τ (b * a)) := by
  let 𝔄 := UniversalCStarAlgebra (Fin n) (fun _ ↦ 1) ∅
  let toEmbed := UniversalCStarAlgebra.toStarAlgHom (Fin n) (fun _ ↦ 1) ∅
  let D := List (List (Fin n ⊕ Fin n) × (ℚ × ℚ))
  let qToC : ℚ × ℚ → ℂ := fun p ↦ ((p.1 : ℝ) : ℂ) + ((p.2 : ℝ) : ℂ) * Complex.I
  let embed : D → 𝔄 := fun l ↦
    toEmbed (l.map fun e ↦ FreeStarAlgebra.single (FreeMonoid.ofList e.1) (qToC e.2)).sum
  have hdense : DenseRange embed := denseRange_ratList_universalCStar n
  obtain ⟨_, -, ns, hns_mono, hns_lim⟩ := (isCompact_univ_pi fun d : D ↦
      isCompact_closedBall (0 : ℂ) ‖embed d‖).tendsto_subseq (x := fun k d ↦ φ k (embed d))
    fun k d _ ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hφ_norm k (embed d)
  have hlim_all : ∀ a : 𝔄, ∃ z : ℂ, Tendsto (fun m ↦ φ (ns m) a) atTop (𝓝 z) := fun a ↦ by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨d, hd⟩ := Metric.denseRange_iff.mp hdense a (ε / 3) (by linarith)
    rw [dist_comm, dist_eq_norm] at hd
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ((tendsto_pi_nhds.mp hns_lim) d).cauchySeq
      (ε / 3) (by linarith)
    refine ⟨N, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
    have d1 : ∀ m, dist (φ (ns m) a) (φ (ns m) (embed d)) < ε / 3 := fun m ↦ by
      rw [dist_eq_norm, ← map_sub]; exact (hφ_norm (ns m) _).trans_lt (by rwa [norm_sub_rev])
    have h2 : dist (φ (ns m₁) (embed d)) (φ (ns m₂) (embed d)) < ε / 3 := hN m₁ hm₁ m₂ hm₂
    linarith [dist_triangle (φ (ns m₁) a) (φ (ns m₁) (embed d)) (φ (ns m₂) a),
      dist_triangle (φ (ns m₁) (embed d)) (φ (ns m₂) (embed d)) (φ (ns m₂) a),
      d1 m₁, (by rw [dist_comm]; exact d1 m₂ : dist (φ (ns m₂) (embed d)) (φ (ns m₂) a) < ε / 3)]
  choose τ_fun hτ_lim using hlim_all
  let τLin : 𝔄 →ₗ[ℂ] ℂ :=
    { toFun := τ_fun
      map_add' := fun a b ↦ tendsto_nhds_unique (hτ_lim (a + b)) <| by
        simpa only [map_add] using (hτ_lim a).add (hτ_lim b)
      map_smul' := fun c a ↦ tendsto_nhds_unique (hτ_lim (c • a)) <| by
        simpa only [map_smul, smul_eq_mul, RingHom.id_apply] using (hτ_lim a).const_smul c }
  let τ : 𝔄 →L[ℂ] ℂ := τLin.mkContinuous 1 fun a ↦ by
    rw [one_mul]; exact le_of_tendsto (hτ_lim a).norm (Eventually.of_forall fun m ↦ hφ_norm _ a)
  have hτ_pos : ∀ a : 𝔄, 0 ≤ (τ (star a * a)).re ∧ (τ (star a * a)).im = 0 := fun a ↦
    ⟨ge_of_tendsto' (Complex.continuous_re.continuousAt.tendsto.comp (hτ_lim (star a * a)))
        fun m ↦ (hφ_pos (ns m) a).1,
      tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp (hτ_lim (star a * a)))
        ((funext fun m ↦ (hφ_pos (ns m) a).2 :
          (Complex.im ∘ fun m ↦ φ (ns m) (star a * a)) = fun _ ↦ 0) ▸ tendsto_const_nhds)⟩
  have hτ_comm_single : ∀ w₁ w₂ : FreeMonoid (Fin n ⊕ Fin n),
      τ (toEmbed (FreeStarAlgebra.single w₁ 1) * toEmbed (FreeStarAlgebra.single w₂ 1)) =
      τ (toEmbed (FreeStarAlgebra.single w₂ 1) * toEmbed (FreeStarAlgebra.single w₁ 1)) :=
    fun w₁ w₂ ↦ sub_eq_zero.mp <| by
      rw [← map_sub]
      exact tendsto_nhds_unique (hτ_lim _) ((hφ_comm w₁ w₂).comp hns_mono.tendsto_atTop)
  have hτ_comm_free : ∀ p q : FreeStarAlgebra (Fin n),
      τ (toEmbed p * toEmbed q) = τ (toEmbed q * toEmbed p) := fun p q ↦ by
    induction p using FreeStarAlgebra.induction_linear with
    | zero => simp | add _ _ h₁ h₂ => simp only [map_add, add_mul, mul_add, h₁, h₂]
    | single_case w₁ c₁ =>
      induction q using FreeStarAlgebra.induction_linear with
      | zero => simp | add _ _ h₁ h₂ => simp only [map_add, add_mul, mul_add, h₁, h₂]
      | single_case w₂ c₂ =>
        rw [← mul_one c₁, ← FreeStarAlgebra.smul_single, ← mul_one c₂,
          ← FreeStarAlgebra.smul_single, map_smul, map_smul, smul_mul_assoc, mul_smul_comm,
          mul_smul_comm, smul_mul_assoc, map_smul, map_smul, map_smul, map_smul, hτ_comm_single]
  exact ⟨ns, τ, hns_mono, hτ_lim, hτ_pos, fun a b ↦
    UniversalCStarAlgebra.induction_on a (isClosed_eq (τ.continuous.comp (continuous_mul_const b))
      (τ.continuous.comp (continuous_const_mul b))) fun p ↦ UniversalCStarAlgebra.induction_on b
      (isClosed_eq (τ.continuous.comp (continuous_const_mul _))
        (τ.continuous.comp (continuous_mul_const _))) (fun q ↦ hτ_comm_free p q)⟩

private def matrixIsometry {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (V : Matrix α β ℂ) (hV : Vᴴ * V = 1) : EuclideanSpace ℂ β →ₗᵢ[ℂ] EuclideanSpace ℂ α where
  toLinearMap := V.toEuclideanLin
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
      norm_sq_eq_re_inner (𝕜 := ℂ)]; refine congrArg Complex.re ?_
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
    change (∑ a : α, (V *ᵥ x.ofLp) a * star ((V *ᵥ x.ofLp) a)) = ∑ b : β, x.ofLp b * star (x.ofLp b)
    simp_rw [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hmid : ∑ b₁ : β, ∑ a : α, ∑ b₂ : β,
          V a b₁ * x.ofLp b₁ * (star (x.ofLp b₂) * star (V a b₂)) =
        ∑ b₁ : β, ∑ b₂ : β, x.ofLp b₁ * (∑ a : α, (Vᴴ) b₂ a * V a b₁) * star (x.ofLp b₂) :=
      Finset.sum_congr rfl fun b₁ _ ↦ by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ by simp [Matrix.conjTranspose_apply]; ring
    rw [hmid]; refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    have hdot : ∀ b₂ : β, (∑ a : α, (Vᴴ) b₂ a * V a b₁) = if b₂ = b₁ then 1 else 0 :=
      fun b₂ ↦ by simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun₂ hV b₂ b₁
    simp_rw [hdot]; simp [eq_comm]

private lemma matrixToCLM_basisFun_apply {d : ℕ} (M : Mat[d, d]) (i j : Fin d) :
    matrixToCLM M (eFun[d] j) i = M i j := by
  simp [matrixToCLM_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply]

private def stinespringIso {d r : ℕ} (Vmat : CStarMatrix (Fin d × (Fin d × Fin r)) (Fin r) ℂ)
    (hVmat : Vmat.conjTranspose * Vmat = 1) : ℂ^[r] →ₗᵢ[ℂ] ℂ^[d] ⊗[ℂ] ℂ^[d * r] :=
  ((EuclideanSpace.basisFun (Fin d × (Fin d × Fin r)) ℂ).equiv
      ((eFun[d]).tensorProduct (eFun[d * r]))
      (Equiv.prodCongr (Equiv.refl (Fin d)) finProdFinEquiv)).toLinearIsometry.comp
    (matrixIsometry (CStarMatrix.ofMatrix.symm Vmat) (congrArg CStarMatrix.ofMatrix.symm hVmat))

private lemma stinespringDilation_clm_eq {d r : ℕ}
    (Vmat : CStarMatrix (Fin d × (Fin d × Fin r)) (Fin r) ℂ)
    (hVmat : Vmat.conjTranspose * Vmat = 1) (M : Mat[d, d]) :
    clmToMatrix ((stinespringIso Vmat hVmat).toContinuousLinearMap.adjoint ∘L
        tpL (matrixToCLM M) idCLM[d * r] ∘L (stinespringIso Vmat hVmat).toContinuousLinearMap) =
      CStarMatrix.ofMatrix.symm
        (Vmat.conjTranspose * CStarMatrix.stinespringAmplify (CStarMatrix.ofMatrix M) * Vmat) := by
  let bAmp := EuclideanSpace.basisFun (Fin d × (Fin d × Fin r)) ℂ
  let flatEquiv := bAmp.equiv ((eFun[d]).tensorProduct (eFun[d * r]))
    (Equiv.prodCongr (Equiv.refl (Fin d)) finProdFinEquiv)
  have hflat_tp : ∀ p q : Fin d × (Fin d × Fin r),
      ⟪flatEquiv (bAmp p), tpL (matrixToCLM M) idCLM[d * r] (flatEquiv (bAmp q))⟫_ℂ =
        CStarMatrix.stinespringAmplify (CStarMatrix.ofMatrix M) p q := fun ⟨i', t'⟩ ⟨i, t⟩ ↦ by
    have h12 : ∀ i t, flatEquiv (bAmp (i, t)) =
        eFun[d] i ⊗ₜ[ℂ] eFun[d * r] (finProdFinEquiv t) := fun i t ↦ by
      simp [flatEquiv, bAmp, OrthonormalBasis.equiv_apply, OrthonormalBasis.tensorProduct_apply]
    rw [h12, h12, TensorProduct.mapL_tmul, one_apply_eq_self, TensorProduct.inner_tmul,
      EuclideanSpace.basisFun_inner, matrixToCLM_basisFun_apply,
      orthonormal_iff_ite.mp (eFun[d * r]).orthonormal]
    simp only [finProdFinEquiv.apply_eq_iff_eq, CStarMatrix.stinespringAmplify_apply]
    split_ifs <;> [exact mul_one _; exact mul_zero _]
  have hev : ∀ T : ℂ^[r] →L[ℂ] ℂ^[r], ∀ a b : Fin r,
      clmToMatrix T a b = ⟪eFun[r] a, T (eFun[r] b)⟫_ℂ := fun T a b ↦ by
    rw [← congrArg (fun S : ℂ^[r] →L[ℂ] ℂ^[r] ↦ ⟪eFun[r] a, S (eFun[r] b)⟫_ℂ)
      (matrixToCLM_clmToMatrix T), EuclideanSpace.basisFun_inner, matrixToCLM_basisFun_apply]
  have hV_exp : ∀ j : Fin r, (stinespringIso Vmat hVmat).toContinuousLinearMap (eFun[r] j) =
      ∑ q : Fin d × (Fin d × Fin r), Vmat q j • flatEquiv (bAmp q) := fun j ↦ by
    change flatEquiv ((CStarMatrix.ofMatrix.symm Vmat).toEuclideanLin (eFun[r] j)) = _
    rw [show (CStarMatrix.ofMatrix.symm Vmat).toEuclideanLin (eFun[r] j) =
        ∑ q : Fin d × (Fin d × Fin r), Vmat q j • bAmp q by
      ext p; simp [bAmp, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        EuclideanSpace.basisFun_apply, Pi.single_apply], map_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [map_smul]
  ext a b; rw [hev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, hV_exp a, hV_exp b, map_sum, sum_inner]
  simp_rw [inner_sum]; simp_rw [map_smul]; simp_rw [inner_smul_left]
  simp_rw [inner_smul_right, hflat_tp]
  change ∑ p, ∑ q, (star (Vmat p a) * (Vmat q b *
      CStarMatrix.stinespringAmplify (CStarMatrix.ofMatrix M) p q)) =
    ∑ q, (∑ p, star (Vmat p a) * CStarMatrix.stinespringAmplify (CStarMatrix.ofMatrix M) p q) *
      Vmat q b
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ ↦ by ring

private lemma unitary_conj_matrixToCLM {d r : ℕ} (W : ℂ^[d] ≃ₗᵢ[ℂ] ℂ^[d])
    (P : ℂ^[d] →L[ℂ] ℂ^[d]) (V₀ : ℂ^[r] →ₗᵢ[ℂ] ℂ^[d] ⊗[ℂ] ℂ^[d * r]) :
    let V : ℂ^[r] →ₗᵢ[ℂ] ℂ^[d] ⊗[ℂ] ℂ^[d * r] :=
      (tpIso W.toLinearIsometry (LinearIsometry.id : ℂ^[d * r] →ₗᵢ[ℂ] ℂ^[d * r])).comp V₀
    V.toContinuousLinearMap.adjoint ∘L tpL P idCLM[d * r] ∘L V.toContinuousLinearMap =
      V₀.toContinuousLinearMap.adjoint ∘L
        tpL (W.symm.toLinearIsometry.toContinuousLinearMap ∘L P ∘L
          W.toLinearIsometry.toContinuousLinearMap) idCLM[d * r] ∘L
        V₀.toContinuousLinearMap := by
  intro V; apply ContinuousLinearMap.ext; intro x; apply ext_inner_left ℂ; intro y
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  let Wtp := tpIso W.toLinearIsometry (LinearIsometry.id : ℂ^[d * r] →ₗᵢ[ℂ] ℂ^[d * r])
  have hWtp_eq : ∀ u v : ℂ^[d] ⊗[ℂ] ℂ^[d * r], ⟪Wtp u, tpL P idCLM[d * r] (Wtp v)⟫_ℂ =
      ⟪u, tpL (W.symm.toLinearIsometry.toContinuousLinearMap ∘L P ∘L
        W.toLinearIsometry.toContinuousLinearMap) idCLM[d * r] v⟫_ℂ := fun u v ↦ by
    induction u using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, inner_add_left, h₁, h₂]
    | tmul a₁ b₁ => induction v using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [map_add, inner_add_right, h₁, h₂]
      | tmul a₂ b₂ =>
        simp only [Wtp, TensorProduct.mapIsometry_apply, TensorProduct.map_tmul,
          LinearIsometry.coe_toLinearMap, LinearIsometry.id_apply, TensorProduct.mapL_tmul,
          one_apply_eq_self, TensorProduct.inner_tmul, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
        congr 1; rw [← W.inner_map_map a₁ (W.symm _), W.apply_symm_apply]
  exact hWtp_eq (V₀ y) (V₀ x)

private lemma isIrreducible_lift_of_eq_scalar {n l : ℕ} {x : ℝ}
    (hvalid : (n = 3 ∧ l ≤ 1) ∨ 4 ≤ n) (hx_eq : x = krsScalar n l)
    {P : Fin n → ℂ^[krsDen n l] →L[ℂ] ℂ^[krsDen n l]}
    (h1 : ∀ v, IsStarProjection (P v)) (h2 : ∑ v, P v = (x : ℂ) • 1) :
    (ProjectionSumAlgebra.lift P h1 h2).IsIrreducible := by
  subst hx_eq; exact isIrreducible_of_isProjectionSumFamily_canonical hvalid ⟨h1, h2⟩

/-- **Theorem 6.5 (L624–636 — Algebraic Gowers–Hatami)**:
for `n ≥ 3`, `x ∈ Λ_n`, an irreducible representation `{P̃_v} ⊆ M_d(ℂ)` of `\mathcal{P}_{n, x}`,
and any `ε > 0`, there exist `δ > 0` and `m ≥ 1` such that any tuple of positive contractions
`E_1, ..., E_n ∈ M_r(ℂ)` satisfying `‖E_v^2 - E_v‖_ρ ≤ δ`, `‖x I_r - ∑_v E_v‖_ρ ≤ δ`, and
`|tr_ρ([W_1, W_2])| ≤ δ` for words of length `≤ m` dilates via an isometry
`V : ℂ^r → ℂ^d ⊗ ℂ^s` within `ε` in `‖·‖_ρ`. -/
theorem gowers_hatami_projSum {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n)
    {P_tilde : Fin n → Mat[krsDen n (krsIndex hn hx), krsDen n (krsIndex hn hx)]}
    (hP_proj : ∀ v : Fin n, IsStarProjection (P_tilde v))
    (hP_sum : ∑ v : Fin n, P_tilde v = (x : ℂ) • 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (m : ℕ), 0 < δ ∧ 0 < m ∧
      ∀ (r : ℕ) (ρ : Mat[r, r]) (E : Fin n → Mat[r, r]),
        IsDensityMatrix ρ →
        (∀ v : Fin n, (matrixToCLM (E v)).IsPositive) →
        (∀ v : Fin n, (1 - matrixToCLM (E v)).IsPositive) →
        (∀ v : Fin n, stateSeminorm ρ (E v ^ 2 - E v) ≤ δ) →
        stateSeminorm ρ ((x : ℂ) • 1 - ∑ v : Fin n, E v) ≤ δ →
        (∀ w₁ w₂ : List (Fin n), w₁.length ≤ m → w₂.length ≤ m →
          ‖stateTrace ρ ((w₁.map E).prod * (w₂.map E).prod -
            (w₂.map E).prod * (w₁.map E).prod)‖ ≤ δ) →
        ∃ (s : ℕ) (_ : 0 < s) (V : ℂ^[r] →ₗᵢ[ℂ] ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[s]),
          ∀ v : Fin n, stateSeminorm ρ (E v - clmToMatrix (V.toContinuousLinearMap.adjoint ∘L
            tpL (matrixToCLM (P_tilde v)) idCLM[s] ∘L V.toContinuousLinearMap)) ≤ ε := by
  by_contra hcontra; push Not at hcontra
  have hex : ∀ k : ℕ, ∃ (r : ℕ) (ρ : Mat[r, r]) (E : Fin n → Mat[r, r]),
      IsDensityMatrix ρ ∧ (∀ v, (matrixToCLM (E v)).IsPositive) ∧
      (∀ v, (1 - matrixToCLM (E v)).IsPositive) ∧
      (∀ v, stateSeminorm ρ (E v ^ 2 - E v) ≤ 1 / ((k : ℝ) + 1)) ∧
      stateSeminorm ρ ((x : ℂ) • 1 - ∑ v, E v) ≤ 1 / ((k : ℝ) + 1) ∧
      (∀ w₁ w₂ : List (Fin n), w₁.length ≤ k + 1 → w₂.length ≤ k + 1 →
        ‖stateTrace ρ ((w₁.map E).prod * (w₂.map E).prod -
          (w₂.map E).prod * (w₁.map E).prod)‖ ≤ 1 / ((k : ℝ) + 1)) ∧
      ∀ (s : ℕ), 0 < s → ∀ V : ℂ^[r] →ₗᵢ[ℂ] ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[s],
        ∃ v : Fin n, ε < stateSeminorm ρ (E v - clmToMatrix (V.toContinuousLinearMap.adjoint ∘L
          tpL (matrixToCLM (P_tilde v)) idCLM[s] ∘L V.toContinuousLinearMap)) := fun k ↦
    hcontra (1 / ((k : ℝ) + 1)) (k + 1) (by positivity) (Nat.succ_pos k)
  choose r ρ E hρ hpos hpos1 hproj hsum hcomm hfail using hex
  let 𝔄 := UniversalCStarAlgebra (Fin n) (fun _ ↦ 1) ∅
  let A_gen : Fin n → 𝔄 := UniversalCStarAlgebra.gen (Fin n) (fun _ ↦ 1) ∅
  let toEmbed := UniversalCStarAlgebra.toStarAlgHom (Fin n) (fun _ ↦ 1) ∅
  let π : ∀ k : ℕ, 𝔄 →⋆ₐ[ℂ] CStarMatrix (Fin (r k)) (Fin (r k)) ℂ := fun k ↦
    UniversalCStarAlgebra.lift (fun v ↦ CStarMatrix.ofMatrixStarAlgEquiv (E k v))
      (fun v ↦ by rw [← CStarMatrix.ofMatrix_eq_ofMatrixStarAlgEquiv, norm_cstarMatrix_eq_opNorm]
                  exact opNorm_le_one_of_isPositive_le_one (hpos k v) (hpos1 k v)) (by rintro _ ⟨⟩)
  have hπ_gen : ∀ k v, CStarMatrix.ofMatrixStarAlgEquiv.symm (π k (A_gen v)) = E k v := fun k v ↦ by
    dsimp only [π, A_gen]; rw [UniversalCStarAlgebra.lift_gen, StarAlgEquiv.symm_apply_apply]
  let φ_lin : ∀ k : ℕ, 𝔄 →ₗ[ℂ] ℂ := fun k ↦
    { toFun := fun a ↦ stateTrace (ρ k) (CStarMatrix.ofMatrix.symm (π k a))
      map_add' := fun a b ↦ by
        simp only [ofMatrix_symm_eq, map_add, stateTrace_def, Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun c a ↦ by
        simp only [ofMatrix_symm_eq, map_smul, stateTrace_def, Matrix.smul_mul, Matrix.trace_smul,
          smul_eq_mul, RingHom.id_apply] }
  have hφ_norm : ∀ k a, ‖φ_lin k a‖ ≤ ‖a‖ := fun k a ↦ by
    obtain ⟨hρ_psd, hρ_tr⟩ := isDensityMatrix_iff.mp (hρ k)
    let M := CStarMatrix.ofMatrix.symm (π k a)
    have h1 : ‖stateTrace (ρ k) M‖ ≤ stateSeminorm (ρ k) M * stateSeminorm (ρ k) 1 := by
      simpa [stateTrace_def, stateInner_def] using norm_stateInner_le hρ_psd M 1
    have h1_le : stateSeminorm (ρ k) 1 ≤ 1 := by
      have hs := stateSeminorm_sq hρ_psd (1 : Mat[r k, r k])
      rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_mul, hρ_tr, Complex.one_re] at hs
      exact ((sq_eq_one_iff.mp hs).resolve_right (by linarith [stateSeminorm_nonneg (ρ k) 1])).le
    exact (h1.trans (mul_le_mul_of_nonneg_left h1_le (stateSeminorm_nonneg _ _))).trans_eq
      (mul_one _) |>.trans (stateSeminorm_le_opNorm (hρ k) M) |>.trans_eq
      (norm_matrixToCLM_ofMatrix_symm (π k a)) |>.trans (NonUnitalStarAlgHom.norm_apply_le _ a)
  let φ : ℕ → 𝔄 →L[ℂ] ℂ := fun k ↦ (φ_lin k).mkContinuous 1 fun a ↦ by
    rw [one_mul]; exact hφ_norm k a
  have hφ_sq : ∀ k a, φ k (star a * a) =
      ((stateSeminorm (ρ k) (CStarMatrix.ofMatrix.symm (π k a)) ^ 2 : ℝ) : ℂ) := fun k a ↦ by
    change stateTrace (ρ k) (CStarMatrix.ofMatrix.symm (π k (star a * a))) = _
    rw [map_mul, map_star, CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star,
      stateTrace_def, ← stateInner_def, stateInner_self_eq_sq (isDensityMatrix_iff.mp (hρ k)).1,
      Complex.ofReal_pow]
  have hφ_pos : ∀ k a, 0 ≤ (φ k (star a * a)).re ∧ (φ k (star a * a)).im = 0 := fun k a ↦ by
    rw [hφ_sq k a, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨sq_nonneg _, rfl⟩
  have hE_herm : ∀ k v, (E k v)ᴴ = E k v := fun k v ↦ by
    rw [← clmToMatrix_matrixToCLM (E k v), ← clmToMatrix_adjoint,
      (hpos k v).isSelfAdjoint.adjoint_eq]
  let toWord : FreeMonoid (Fin n ⊕ Fin n) → List (Fin n) := fun w ↦ w.toList.map (Sum.elim id id)
  have hπ_word : ∀ k (w : FreeMonoid (Fin n ⊕ Fin n)),
      CStarMatrix.ofMatrix.symm (π k (toEmbed (FreeStarAlgebra.single w 1))) =
        ((toWord w).map (E k)).prod := fun k w ↦ by
    induction w using FreeMonoid.inductionOn with
    | one => rw [← FreeStarAlgebra.one_def, map_one, map_one]; simp [toWord]; rfl
    | of g =>
      cases g with
      | inl v =>
        rw [← FreeStarAlgebra.of_def, ← UniversalCStarAlgebra.gen_def, ofMatrix_symm_eq]
        change CStarMatrix.ofMatrixStarAlgEquiv.symm (π k (A_gen v)) = _
        rw [hπ_gen]; simp [toWord]
      | inr v =>
        rw [← FreeStarAlgebra.star_of, map_star, map_star, ← UniversalCStarAlgebra.gen_def,
          CStarMatrix.ofMatrix_symm_star, ofMatrix_symm_eq]
        change (CStarMatrix.ofMatrixStarAlgEquiv.symm (π k (A_gen v)))ᴴ = _
        rw [hπ_gen]; simp [toWord, hE_herm]
    | mul u₁ u₂ h₁ h₂ =>
      rw [← mul_one (1 : ℂ), ← FreeStarAlgebra.single_mul_single, map_mul, map_mul,
        CStarMatrix.ofMatrix_symm_mul, h₁, h₂, show toWord (u₁ * u₂) = toWord u₁ ++ toWord u₂ by
          simp [toWord, FreeMonoid.toList_mul], List.map_append, List.prod_append]
  have hφ_comm : ∀ w₁ w₂ : FreeMonoid (Fin n ⊕ Fin n), Tendsto (fun k ↦ φ k
      (toEmbed (FreeStarAlgebra.single w₁ 1) * toEmbed (FreeStarAlgebra.single w₂ 1) -
        toEmbed (FreeStarAlgebra.single w₂ 1) * toEmbed (FreeStarAlgebra.single w₁ 1)))
      atTop (𝓝 0) := fun w₁ w₂ ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [eventually_atTop]; refine ⟨max w₁.toList.length w₂.toList.length, fun k hk ↦ ?_⟩
    have hl1 : (toWord w₁).length ≤ k + 1 := by simp [toWord]; omega
    have hl2 : (toWord w₂).length ≤ k + 1 := by simp [toWord]; omega
    have heq : φ k (toEmbed (FreeStarAlgebra.single w₁ 1) * toEmbed (FreeStarAlgebra.single w₂ 1) -
        toEmbed (FreeStarAlgebra.single w₂ 1) * toEmbed (FreeStarAlgebra.single w₁ 1)) =
        stateTrace (ρ k) (((toWord w₁).map (E k)).prod * ((toWord w₂).map (E k)).prod -
          ((toWord w₂).map (E k)).prod * ((toWord w₁).map (E k)).prod) := by
      change stateTrace (ρ k) (CStarMatrix.ofMatrix.symm (π k _)) = _
      congr 1; simp only [ofMatrix_symm_eq, map_sub, map_mul]; simp_rw [← ofMatrix_symm_eq, hπ_word]
    rw [heq]; exact hcomm k (toWord w₁) (toWord w₂) hl1 hl2
  obtain ⟨ns, τ, hns_mono, hτ_lim, hτ_pos, hτ_tr⟩ :=
    exists_weakStar_tracial_limit φ hφ_norm hφ_pos hφ_comm
  let I := tracialNullIdeal τ hτ_pos hτ_tr
  have _ : IsClosed (I : Set 𝔄) := isClosed_tracialNullIdeal τ hτ_pos hτ_tr
  let q := TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I
  have hmem_I_of_sq_lim : ∀ a : 𝔄,
      Tendsto (fun m ↦ (stateSeminorm (ρ (ns m)) (CStarMatrix.ofMatrix.symm (π (ns m) a))) ^ 2)
        atTop (𝓝 0) → a ∈ I := fun a hlim ↦ by
    rw [mem_tracialNullIdeal_iff]
    have hre_lim : Tendsto (fun m ↦ (φ (ns m) (star a * a)).re) atTop (𝓝 0) := by
      simp_rw [hφ_sq, Complex.ofReal_re]; exact hlim
    exact Complex.ext (tendsto_nhds_unique (Complex.continuous_re.continuousAt.tendsto.comp
      (hτ_lim (star a * a))) hre_lim) (hτ_pos a).2
  have h0_lim : Tendsto (fun m ↦ (1 / ((ns m : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow two_ne_zero, Function.comp_apply] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hns_mono.tendsto_atTop).pow 2
  have hgen_proj : ∀ v : Fin n, IsStarProjection (q (A_gen v)) := fun v ↦ by
    have hsa_mem : star (A_gen v) - A_gen v ∈ I := hmem_I_of_sq_lim _ <| by
      simp_rw [show ∀ m, CStarMatrix.ofMatrix.symm (π (ns m) (star (A_gen v) - A_gen v)) = 0
          from fun m ↦ by simp only [ofMatrix_symm_eq, map_sub, map_star, hπ_gen,
            Matrix.star_eq_conjTranspose, hE_herm, sub_self],
        stateSeminorm_zero, zero_pow two_ne_zero]; exact tendsto_const_nhds
    have hidem_mem : A_gen v * A_gen v - A_gen v ∈ I := hmem_I_of_sq_lim _ <| by
      have hle : ∀ m, stateSeminorm (ρ (ns m))
          (CStarMatrix.ofMatrix.symm (π (ns m) (A_gen v * A_gen v - A_gen v))) ^ 2 ≤
          (1 / ((ns m : ℝ) + 1)) ^ 2 := fun m ↦ by
        simp only [ofMatrix_symm_eq, map_sub, map_mul, hπ_gen]; rw [← sq]
        exact pow_le_pow_left₀ (stateSeminorm_nonneg _ _) (hproj (ns m) v) 2
      exact squeeze_zero (fun _ ↦ sq_nonneg _) hle h0_lim
    rw [isStarProjection_iff']; dsimp only [q]; refine ⟨sub_eq_zero.mp ?_, sub_eq_zero.mp ?_⟩
    · rw [← map_mul, ← map_sub, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply]
      exact (TwoSidedIdeal.Quotient.eq_zero_iff_mem).mpr hidem_mem
    · rw [← map_star, ← map_sub, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply]
      exact (TwoSidedIdeal.Quotient.eq_zero_iff_mem).mpr hsa_mem
  have hgen_sum : ∑ v : Fin n, q (A_gen v) = (x : ℂ) • (1 : 𝔄 ⧸ I) := by
    have hsum_mem : (∑ v : Fin n, A_gen v) - (x : ℂ) • (1 : 𝔄) ∈ I := hmem_I_of_sq_lim _ <| by
      have hle : ∀ m, stateSeminorm (ρ (ns m))
          (CStarMatrix.ofMatrix.symm (π (ns m) ((∑ v, A_gen v) - (x : ℂ) • 1))) ^ 2 ≤
          (1 / ((ns m : ℝ) + 1)) ^ 2 := fun m ↦ by
        simp only [ofMatrix_symm_eq, map_sub, map_sum, map_smul, map_one, hπ_gen]
        rw [stateSeminorm_sub_comm]
        exact pow_le_pow_left₀ (stateSeminorm_nonneg _ _) (hsum (ns m)) 2
      exact squeeze_zero (fun _ ↦ sq_nonneg _) hle h0_lim
    rw [← map_sum, eq_comm, ← sub_eq_zero, ← neg_eq_zero, neg_sub, ← map_one q, ← map_smul,
      ← map_sub, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply]
    exact (TwoSidedIdeal.Quotient.eq_zero_iff_mem).mpr hsum_mem
  let d := krsDen n (krsIndex hn hx); have hd : 0 < d := (krsIndex_spec hn hx).2.2.1
  have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let θ_alg : ProjectionSumAlgebra n x →⋆ₐ[ℂ] 𝔄 ⧸ I :=
    ProjectionSumAlgebra.lift (fun v ↦ q (A_gen v)) hgen_proj hgen_sum
  let e : ProjectionSumAlgebra n x ≃⋆ₐ[ℂ] CStarMatrix (Fin d) (Fin d) ℂ :=
    projectionSumAlgebra_equiv_matrix hn hx
  obtain ⟨Φ, hΦ1, hΦ_lift⟩ := CStarMatrix.exists_unital_completelyPositiveMap_lift_of_quotient I
    (θ_alg.comp e.symm.toStarAlgHom)
  let φ_e : ProjectionSumAlgebra n x →⋆ₐ[ℂ] (ℂ^[d] →L[ℂ] ℂ^[d]) :=
    (cstarMatrixEquivCLM d).toStarAlgHom.comp e.toStarAlgHom
  have hφ_e_irr : φ_e.IsIrreducible := by
    let R_e : Fin n → ℂ^[d] →L[ℂ] ℂ^[d] := fun v ↦ φ_e (ProjectionSumAlgebra.gen n x v)
    have hR1 : ∀ v, IsStarProjection (R_e v) :=
      fun v ↦ (ProjectionSumAlgebra.isStarProjection_gen n x v).map φ_e
    have hR2 : ∑ v, R_e v = (x : ℂ) • (1 : ℂ^[d] →L[ℂ] ℂ^[d]) := by
      rw [← map_sum, ProjectionSumAlgebra.sum_gen_eq, map_smul, map_one]
    rw [show φ_e = ProjectionSumAlgebra.lift R_e hR1 hR2 by ext v; simp [R_e]]
    exact isIrreducible_lift_of_eq_scalar (krsIndex_valid hn hx) (krsIndex_spec hn hx).2.1 hR1 hR2
  let P_clm : Fin n → ℂ^[d] →L[ℂ] ℂ^[d] := fun v ↦ matrixToCLM (P_tilde v)
  have hP_clm1 : ∀ v, IsStarProjection (P_clm v) :=
    fun v ↦ isStarProjection_matrixToCLM_iff.mpr (hP_proj v)
  have hP_clm2 : ∑ v : Fin n, P_clm v = (x : ℂ) • idCLM[d] := by
    rw [← matrixToCLM_sum, hP_sum, matrixToCLM_smul, matrixToCLM_one]
  let π_P := ProjectionSumAlgebra.lift P_clm hP_clm1 hP_clm2
  have hπ_P_irr : π_P.IsIrreducible :=
    isIrreducible_lift_of_eq_scalar (krsIndex_valid hn hx) (krsIndex_spec hn hx).2.1 hP_clm1 hP_clm2
  obtain ⟨U₁, hU₁⟩ := exists_unitary_intertwiner_of_isIrreducible_projectionSum hn hx φ_e hφ_e_irr
  obtain ⟨U₂, hU₂⟩ := exists_unitary_intertwiner_of_isIrreducible_projectionSum hn hx π_P hπ_P_irr
  let W : ℂ^[d] ≃ₗᵢ[ℂ] ℂ^[d] := U₁.trans U₂.symm
  have hW_inter : ∀ v : Fin n, W.symm.toLinearIsometry.toContinuousLinearMap ∘L P_clm v ∘L
      W.toLinearIsometry.toContinuousLinearMap = φ_e (ProjectionSumAlgebra.gen n x v) := fun v ↦ by
    apply ContinuousLinearMap.ext; intro ξ; change U₁.symm (U₂ (P_clm v (U₂.symm (U₁ ξ)))) = _
    rw [show P_clm v = π_P (ProjectionSumAlgebra.gen n x v) from
        (ProjectionSumAlgebra.lift_gen P_clm hP_clm1 hP_clm2 v).symm,
      hU₂, U₂.apply_symm_apply, ← hU₁, U₁.symm_apply_apply]
  let a_v : Fin n → 𝔄 := fun v ↦ Φ (e (ProjectionSumAlgebra.gen n x v))
  have ha_v_lim : ∀ v : Fin n, Tendsto (fun m ↦ stateSeminorm (ρ (ns m))
        (E (ns m) v - CStarMatrix.ofMatrix.symm (π (ns m) (a_v v)))) atTop (𝓝 0) := fun v ↦ by
    have hmem_v : A_gen v - a_v v ∈ I := by
      rw [← TwoSidedIdeal.Quotient.eq_zero_iff_mem,
        ← TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply I]
      change q (A_gen v - a_v v) = 0; rw [map_sub]; dsimp only [q, a_v]; rw [hΦ_lift]
      change q (A_gen v) - θ_alg (e.symm (e (ProjectionSumAlgebra.gen n x v))) = 0
      rw [e.symm_apply_apply]; dsimp only [θ_alg]; erw [ProjectionSumAlgebra.lift_gen, sub_self]
    have hre_lim : Tendsto (fun m ↦ stateSeminorm (ρ (ns m))
        (E (ns m) v - CStarMatrix.ofMatrix.symm (π (ns m) (a_v v))) ^ 2) atTop (𝓝 0) := by
      have heq : ∀ m, stateSeminorm (ρ (ns m))
          (E (ns m) v - CStarMatrix.ofMatrix.symm (π (ns m) (a_v v))) ^ 2 =
          (φ (ns m) (star (A_gen v - a_v v) * (A_gen v - a_v v))).re := fun m ↦ by
        rw [hφ_sq (ns m) (A_gen v - a_v v), Complex.ofReal_re]; congr 2
        simp only [ofMatrix_symm_eq, map_sub, hπ_gen]
      simp_rw [heq]; rw [← Complex.zero_re, ← (mem_tracialNullIdeal_iff τ hτ_pos hτ_tr).mp hmem_v]
      exact Complex.continuous_re.continuousAt.tendsto.comp (hτ_lim _)
    simpa [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (stateSeminorm_nonneg _ _)] using
      (Real.continuous_sqrt.tendsto 0).comp hre_lim
  obtain ⟨m, hm⟩ := (Filter.eventually_all.mpr fun v ↦
    (ha_v_lim v).eventually (ge_mem_nhds hε)).exists
  let k := ns m
  let Ψ_k : CStarMatrix (Fin d) (Fin d) ℂ →CP CStarMatrix (Fin (r k)) (Fin (r k)) ℂ :=
    { toLinearMap := (π k).toLinearMap.comp Φ.toLinearMap
      map_cstarMatrix_nonneg' := fun l M hM ↦ by
        have h1 : 0 ≤ M.map Φ := Φ.map_cstarMatrix_nonneg' l M hM
        rw [show M.map ((π k).toLinearMap.comp Φ.toLinearMap) = (M.map Φ).map (π k) by ext; rfl]
        exact CompletelyPositiveMapClass.map_cstarMatrix_nonneg' (π k) l (M.map Φ) h1 }
  obtain ⟨Vmat, hVmat_eq, hVmat_isom⟩ := CompletelyPositiveMap.exists_stinespringDilation Ψ_k
  rw [show Ψ_k 1 = 1 from by change π k (Φ 1) = 1; rw [hΦ1, map_one]] at hVmat_isom
  let V₀ := stinespringIso Vmat hVmat_isom
  let V : ℂ^[r k] →ₗᵢ[ℂ] ℂ^[d] ⊗[ℂ] ℂ^[d * r k] :=
    (tpIso W.toLinearIsometry (LinearIsometry.id : ℂ^[d * r k] →ₗᵢ[ℂ] ℂ^[d * r k])).comp V₀
  obtain ⟨v, hv_fail⟩ := hfail k (d * r k) (Nat.mul_pos hd (hρ k).pos) V
  have hv_match : clmToMatrix (V.toContinuousLinearMap.adjoint ∘L
      tpL (matrixToCLM (P_tilde v)) idCLM[d * r k] ∘L V.toContinuousLinearMap) =
      CStarMatrix.ofMatrix.symm (π k (a_v v)) := by
    rw [unitary_conj_matrixToCLM W (matrixToCLM (P_tilde v)) V₀, hW_inter v,
      show φ_e (ProjectionSumAlgebra.gen n x v) = matrixToCLM (CStarMatrix.ofMatrix.symm
        (e (ProjectionSumAlgebra.gen n x v))) by rw [ofMatrix_symm_eq]; rfl,
      stinespringDilation_clm_eq Vmat hVmat_isom _, Equiv.apply_symm_apply, ← hVmat_eq]; rfl
  rw [hv_match] at hv_fail; exact absurd (hm v) (not_le_of_gt hv_fail)

end GowersHatamiAlg

end Papers.arxiv_2103_01729
