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

public import Papers.arxiv_2103_01729.DensityStrategies

import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic

/-!
# Density-Matrix Self-Testing (`§7`, Equation `(7.1)`)

Formalizes the density-matrix self-testing generalization (`§7`, Eq. `(7.1)`, L884–886) of Laura
Mančinska, Jitendra Prakash, and Christopher Schafhauser, *"Constant-sized robust self-tests for
states and measurements of unbounded dimension"* (`arXiv:2103.01729v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.01729».densityMatrix_selfTests_canonicalProjSum`: any density-matrix quantum
  strategy realizing `p̃_{n, x}` (`3 ≤ n`, `x ∈ Λ_n`) admits local isometries `V_A`, `V_B` and a
  junk density operator `ρ_junk` satisfying `(V_A ⊗ V_B)((E_{v,i} ⊗ F_{w,j}) ρ)(V_A ⊗ V_B)^* =
  ((P̃_{v,i} ⊗ P̃_{w,j}^T) ρ̃) ⊗ ρ_junk` and `(V_A ⊗ V_B) ρ (V_A ⊗ V_B)^* = ρ̃ ⊗ ρ_junk`.

## Source correspondence

`Self-testing_v17_arxiv_v1.tex` (`arXiv:2103.01729v1`),
Section 7 (Eq. `(7.1)`, L884–886).
-/

public noncomputable section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius
open scoped TensorProduct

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

section PrivateHelpers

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

private lemma matrixToCLM_smul {d₁ d₂ : ℕ} (c : ℂ) (A : Mat[d₁, d₂]) :
    matrixToCLM (c • A) = c • matrixToCLM A := by ext x i; simp [matrixToCLM_def]

private lemma matrixToCLM_sum {ι : Type*} {d₁ d₂ : ℕ} (s : Finset ι) (f : ι → Mat[d₁, d₂]) :
    matrixToCLM (∑ i ∈ s, f i) = ∑ i ∈ s, matrixToCLM (f i) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; ext x j; simp [matrixToCLM_def]

private lemma tpL_sub_left {HA HB : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] (A₁ A₂ : HA →L[ℂ] HA) (B : HB →L[ℂ] HB) :
    tpL (A₁ - A₂) B = tpL A₁ B - tpL A₂ B := ContinuousLinearMap.ext fun z ↦ by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp [TensorProduct.sub_tmul]
  | add _ _ h₁ h₂ => simp only [map_add, sub_apply, h₁, h₂]

private lemma tpL_sub_right {HA HB : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] (A : HA →L[ℂ] HA) (B₁ B₂ : HB →L[ℂ] HB) :
    tpL A (B₁ - B₂) = tpL A B₁ - tpL A B₂ := ContinuousLinearMap.ext fun z ↦ by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp [TensorProduct.tmul_sub]
  | add _ _ h₁ h₂ => simp only [map_add, sub_apply, h₁, h₂]

private lemma tpL_sum_left {ι HA HB : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] (s : Finset ι) (A : ι → HA →L[ℂ] HA)
    (B : HB →L[ℂ] HB) : tpL (∑ i ∈ s, A i) B = ∑ i ∈ s, tpL (A i) B := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert i s hi ih => simp [Finset.sum_insert hi, TensorProduct.mapL_add_left, ih]

private lemma tpL_sum_right {ι HA HB : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] (s : Finset ι) (A : HA →L[ℂ] HA)
    (B : ι → HB →L[ℂ] HB) : tpL A (∑ j ∈ s, B j) = ∑ j ∈ s, tpL A (B j) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp [Finset.sum_insert hj, TensorProduct.mapL_add_right, ih]

private lemma tpL_one_one {HA HB : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] :
    tpL (1 : HA →L[ℂ] HA) (1 : HB →L[ℂ] HB) = 1 := TensorProduct.mapL_id_id

private lemma tp_inner_smul_right {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (x y : H₁ ⊗[ℂ] H₂) (c : ℂ) : ⟪x, c • y⟫_ℂ = c * ⟪x, y⟫_ℂ := inner_smul_right x y c

private lemma tp_inner_sum {ι H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (s : Finset ι) (x : H₁ ⊗[ℂ] H₂)
    (f : ι → H₁ ⊗[ℂ] H₂) : ⟪x, ∑ i ∈ s, f i⟫_ℂ = ∑ i ∈ s, ⟪x, f i⟫_ℂ := inner_sum s f x

private lemma finiteDimensional_of_tensorProduct_left {d : ℕ} (hd : 0 < d) {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (U : H ≃ₗᵢ[ℂ] ℂ^[d] ⊗[ℂ] K) :
    FiniteDimensional ℂ K := by
  let e₀ : ℂ^[d] := eFun[d] ⟨0, hd⟩
  have he₀ : ‖e₀‖ ≠ 0 := by rw [(eFun[d]).orthonormal.1 ⟨0, hd⟩]; exact one_ne_zero
  have _ : FiniteDimensional ℂ (ℂ^[d] ⊗[ℂ] K) := U.toLinearEquiv.finiteDimensional
  let emb : K →ₗ[ℂ] ℂ^[d] ⊗[ℂ] K :=
    ⟨⟨fun k ↦ e₀ ⊗ₜ[ℂ] k, TensorProduct.tmul_add e₀⟩, fun c k ↦ TensorProduct.tmul_smul c e₀ k⟩
  exact FiniteDimensional.of_injective emb ((injective_iff_map_eq_zero emb).2 fun k hk ↦ by
    have hn0 : ‖e₀ ⊗ₜ[ℂ] k‖ = 0 := by rw [show e₀ ⊗ₜ[ℂ] k = 0 from hk, norm_zero]
    rwa [TensorProduct.norm_tmul, mul_eq_zero, or_iff_right he₀, norm_eq_zero] at hn0)

private lemma swapMid_tpIso_tmul {HA₁ HA₂ HB₁ HB₂ KA KB : Type*}
    [NormedAddCommGroup HA₁] [InnerProductSpace ℂ HA₁] [NormedAddCommGroup HA₂]
    [InnerProductSpace ℂ HA₂] [NormedAddCommGroup HB₁] [InnerProductSpace ℂ HB₁]
    [NormedAddCommGroup HB₂] [InnerProductSpace ℂ HB₂] [NormedAddCommGroup KA]
    [InnerProductSpace ℂ KA] [NormedAddCommGroup KB] [InnerProductSpace ℂ KB]
    (UA : HA₁ →ₗᵢ[ℂ] HA₂ ⊗[ℂ] KA) (UB : HB₁ →ₗᵢ[ℂ] HB₂ ⊗[ℂ] KB)
    {A₁ : HA₁ →L[ℂ] HA₁} {A₂ : HA₂ →L[ℂ] HA₂} {B₁ : HB₁ →L[ℂ] HB₁} {B₂ : HB₂ →L[ℂ] HB₂}
    {a : HA₁} {b : HB₁} (hA : UA (A₁ a) = tpL A₂ (1 : KA →L[ℂ] KA) (UA a))
    (hB : UB (B₁ b) = tpL B₂ (1 : KB →L[ℂ] KB) (UB b)) :
    tensorSwapMid HA₂ KA HB₂ KB (tpIso UA UB (tpL A₁ B₁ (a ⊗ₜ[ℂ] b))) = tpL (tpL A₂ B₂)
      (1 : (KA ⊗[ℂ] KB) →L[ℂ] (KA ⊗[ℂ] KB))
      (tensorSwapMid HA₂ KA HB₂ KB (tpIso UA UB (a ⊗ₜ[ℂ] b))) := by
  rw [TensorProduct.mapL_tmul, TensorProduct.mapIsometry_apply, TensorProduct.map_tmul,
    LinearIsometry.coe_toLinearMap, LinearIsometry.coe_toLinearMap, hA, hB]
  change tensorSwapMid HA₂ KA HB₂ KB
      ((tpL A₂ (1 : KA →L[ℂ] KA) (UA a)) ⊗ₜ[ℂ] (tpL B₂ (1 : KB →L[ℂ] KB) (UB b))) =
    tpL (tpL A₂ B₂) (1 : (KA ⊗[ℂ] KB) →L[ℂ] (KA ⊗[ℂ] KB))
      (tensorSwapMid HA₂ KA HB₂ KB ((UA a) ⊗ₜ[ℂ] (UB b)))
  induction UA a using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add, TensorProduct.add_tmul, h₁, h₂]
  | tmul _ _ => induction UB b using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
    | tmul _ _ => simp only [TensorProduct.mapL_tmul, one_apply_eq_self, tensorSwapMid_tmul]

private lemma tpIso_id_tpL {H₁ K₁ K₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [NormedAddCommGroup K₂]
    [InnerProductSpace ℂ K₂] (f : K₁ →ₗᵢ[ℂ] K₂) (P : H₁ →L[ℂ] H₁) (z : H₁ ⊗[ℂ] K₁) :
    tpIso (LinearIsometry.id : H₁ →ₗᵢ[ℂ] H₁) f (tpL P (1 : K₁ →L[ℂ] K₁) z) =
      tpL P (1 : K₂ →L[ℂ] K₂) (tpIso (LinearIsometry.id : H₁ →ₗᵢ[ℂ] H₁) f z) := by
  induction z using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul _ _ => simp only [TensorProduct.mapL_tmul, TensorProduct.mapIsometry_apply,
      TensorProduct.map_tmul, LinearIsometry.coe_toLinearMap, LinearIsometry.id_apply,
      one_apply_eq_self]

private lemma inner_map_re_of_norm_sub {E E' : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (f : E → E') (hsub : ∀ a b, f (a - b) = f a - f b) (hnorm : ∀ a, ‖f a‖ = ‖a‖)
    (x y : E) : (⟪f x, f y⟫_ℂ).re = (⟪x, y⟫_ℂ).re := by
  have h1 := norm_sub_sq (𝕜 := ℂ) x y; have h2 := norm_sub_sq (𝕜 := ℂ) (f x) (f y)
  rw [← hsub, hnorm, hnorm, hnorm, RCLike.re_to_complex] at h2
  rw [RCLike.re_to_complex] at h1; linarith

private lemma inner_map_of_sub_smul_norm {E E' : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (f : E → E') (hsub : ∀ a b, f (a - b) = f a - f b)
    (hsmul : ∀ (c : ℂ) a, f (c • a) = c • f a) (hnorm : ∀ a, ‖f a‖ = ‖a‖) (x y : E) :
    ⟪f x, f y⟫_ℂ = ⟪x, y⟫_ℂ := by
  refine Complex.ext (inner_map_re_of_norm_sub f hsub hnorm x y) ?_
  have him := inner_map_re_of_norm_sub f hsub hnorm (Complex.I • x) y
  rw [hsmul, inner_smul_left, inner_smul_left] at him
  simpa [Complex.conj_I, Complex.mul_re] using him

private lemma tensorSwapMid_inner_map {H₁ K₁ H₂ K₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [NormedAddCommGroup K₂]
    [InnerProductSpace ℂ K₂] (x y : (H₁ ⊗[ℂ] K₁) ⊗[ℂ] (H₂ ⊗[ℂ] K₂)) :
    ⟪tensorSwapMid H₁ K₁ H₂ K₂ x, tensorSwapMid H₁ K₁ H₂ K₂ y⟫_ℂ = ⟪x, y⟫_ℂ :=
  inner_map_of_sub_smul_norm _ (fun _ _ ↦ (tensorSwapMid H₁ K₁ H₂ K₂).map_sub _ _)
    (fun _ _ ↦ (tensorSwapMid H₁ K₁ H₂ K₂).map_smul _ _) (tensorSwapMid H₁ K₁ H₂ K₂).norm_map x y

private lemma tpIso_inner_map {H₁ H₂ H₁' H₂' : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H₁'] [InnerProductSpace ℂ H₁'] [NormedAddCommGroup H₂']
    [InnerProductSpace ℂ H₂'] (f : H₁ →ₗᵢ[ℂ] H₁') (g : H₂ →ₗᵢ[ℂ] H₂') (x y : H₁ ⊗[ℂ] H₂) :
    ⟪tpIso f g x, tpIso f g y⟫_ℂ = ⟪x, y⟫_ℂ :=
  inner_map_of_sub_smul_norm _ (fun _ _ ↦ (tpIso f g).map_sub _ _)
    (fun _ _ ↦ (tpIso f g).map_smul _ _) (tpIso f g).norm_map x y

private lemma mem_supportLeft_schmidt' {dA dB r : ℕ} {ψ : ℂ^[dA] ⊗[ℂ] ℂ^[dB]}
    {ξ : Fin r → ℂ^[dA]} {η : Fin r → ℂ^[dB]} {α : Fin r → ℝ} (hη : Orthonormal ℂ η)
    (hα : ∀ l, 0 < α l) (hψ : ψ = ∑ l : Fin r, (α l : ℂ) • (ξ l ⊗ₜ[ℂ] η l)) (l : Fin r) :
    ξ l ∈ supportLeft ψ := by
  rw [mem_supportLeft_iff]; let w : ℂ^[dB] := WithLp.toLp 2 (star (η l).ofLp)
  refine ⟨((α l : ℂ)⁻¹) • w, ?_⟩
  have hterm (l' : Fin r) :
      ((opVec dA dB).symm ((α l' : ℂ) • (ξ l' ⊗ₜ[ℂ] η l'))).toEuclideanLin (((α l : ℂ)⁻¹) • w) =
        ((α l' : ℂ) * (α l : ℂ)⁻¹ * if l' = l then (1 : ℂ) else 0) • ξ l' := by
    have hdot : ∑ j : Fin dB, η l' j * w j = if l' = l then (1 : ℂ) else 0 := by
      simpa [w, PiLp.inner_apply, RCLike.inner_apply, mul_comm, eq_comm] using
        orthonormal_iff_ite.mp hη l l'
    ext i; simp only [map_smul, LinearMap.smul_apply, opVec_symm_tmul, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.smul_apply,
      smul_eq_mul]
    rw [show (∑ j : Fin dB, ξ l' i * η l' j * w j) = ξ l' i * ∑ j : Fin dB, η l' j * w j from
      by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring, hdot]; ring
  rw [hψ, map_sum, map_sum, LinearMap.sum_apply, Finset.sum_eq_single l]
  · rw [hterm l]; simp [Complex.ofReal_ne_zero.mpr (hα l).ne']
  · intro l' _ hl'; rw [hterm l']; simp [hl']
  · simp

private lemma mem_supportRight_schmidt' {dA dB r : ℕ} {ψ : ℂ^[dA] ⊗[ℂ] ℂ^[dB]}
    {ξ : Fin r → ℂ^[dA]} {η : Fin r → ℂ^[dB]} {α : Fin r → ℝ} (hξ : Orthonormal ℂ ξ)
    (hα : ∀ l, 0 < α l) (hψ : ψ = ∑ l : Fin r, (α l : ℂ) • (ξ l ⊗ₜ[ℂ] η l)) (l : Fin r) :
    η l ∈ supportRight ψ := by
  rw [mem_supportRight_iff]; let v : ℂ^[dA] := WithLp.toLp 2 (star (ξ l).ofLp)
  refine ⟨((α l : ℂ)⁻¹) • v, ?_⟩
  have hterm (l' : Fin r) :
      ((opVec dA dB).symm ((α l' : ℂ) • (ξ l' ⊗ₜ[ℂ] η l')))ᵀ.toEuclideanLin (((α l : ℂ)⁻¹) • v) =
        ((α l' : ℂ) * (α l : ℂ)⁻¹ * if l' = l then (1 : ℂ) else 0) • η l' := by
    have hdot : ∑ i : Fin dA, ξ l' i * v i = if l' = l then (1 : ℂ) else 0 := by
      simpa [v, PiLp.inner_apply, RCLike.inner_apply, mul_comm, eq_comm] using
        orthonormal_iff_ite.mp hξ l l'
    ext j; simp only [map_smul, Matrix.transpose_smul, LinearMap.smul_apply, opVec_symm_tmul,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show (∑ i : Fin dA, ξ l' i * η l' j * v i) = η l' j * ∑ i : Fin dA, ξ l' i * v i from
      by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring, hdot]; ring
  rw [hψ, map_sum, Matrix.transpose_sum, map_sum, LinearMap.sum_apply, Finset.sum_eq_single l]
  · rw [hterm l]; simp [Complex.ofReal_ne_zero.mpr (hα l).ne']
  · intro l' _ hl'; rw [hterm l']; simp [hl']
  · simp

private lemma clm_apply_mem_supportLeft_eq_zero {dA dB : ℕ} {ψ : ℂ^[dA] ⊗[ℂ] ℂ^[dB]}
    {A : ℂ^[dA] →L[ℂ] ℂ^[dA]} (hA : tpL A idCLM[dB] ψ = 0)
    {ξ : ℂ^[dA]} (hξ : ξ ∈ supportLeft ψ) : A ξ = 0 := by
  obtain ⟨y, rfl⟩ := (mem_supportLeft_iff ψ ξ).mp hξ
  rw [← (opVec dA dB).apply_symm_apply ψ, ← matrixToCLM_clmToMatrix A,
    ← matrixToCLM_one dB, vec_tensor_eq, Matrix.transpose_one, Matrix.mul_one] at hA
  have hmat : clmToMatrix A * (opVec dA dB).symm ψ = 0 :=
    (opVec dA dB).injective (hA.trans (map_zero _).symm)
  change A (((opVec dA dB).symm ψ).toEuclideanLin y) = 0
  rw [← matrixToCLM_clmToMatrix A, matrixToCLM_def, LinearMap.coe_toContinuousLinearMap',
    ← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2, hmat, map_zero, LinearMap.zero_apply]

private lemma clm_apply_mem_supportRight_eq_zero {dA dB : ℕ} {ψ : ℂ^[dA] ⊗[ℂ] ℂ^[dB]}
    {B : ℂ^[dB] →L[ℂ] ℂ^[dB]} (hB : tpL idCLM[dA] B ψ = 0)
    {η : ℂ^[dB]} (hη : η ∈ supportRight ψ) : B η = 0 := by
  obtain ⟨v, rfl⟩ := (mem_supportRight_iff ψ η).mp hη
  rw [← (opVec dA dB).apply_symm_apply ψ, ← matrixToCLM_clmToMatrix B,
    ← matrixToCLM_one dA, vec_tensor_eq, Matrix.one_mul] at hB
  have hmat : clmToMatrix B * ((opVec dA dB).symm ψ)ᵀ = 0 := by
    simpa [Matrix.transpose_mul] using
      congrArg Matrix.transpose ((opVec dA dB).injective (hB.trans (map_zero _).symm))
  change B ((((opVec dA dB).symm ψ)ᵀ).toEuclideanLin v) = 0
  rw [← matrixToCLM_clmToMatrix B, matrixToCLM_def, LinearMap.coe_toContinuousLinearMap',
    ← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2, hmat, map_zero, LinearMap.zero_apply]

private lemma sync_sumB_eq_of_sumA_eq {n dA dB : ℕ} {x : ℝ} {ψ : ℂ^[dA] ⊗[ℂ] ℂ^[dB]}
    {E : Fin n → ℂ^[dA] →L[ℂ] ℂ^[dA]} {F : Fin n → ℂ^[dB] →L[ℂ] ℂ^[dB]}
    (hsync : ∀ v : Fin n, tpL (E v) idCLM[dB] ψ = tpL idCLM[dA] (F v) ψ)
    (hA : tpL ((∑ v : Fin n, E v) - (x : ℂ) • idCLM[dA]) idCLM[dB] ψ = 0) :
    tpL idCLM[dA] ((∑ w : Fin n, F w) - (x : ℂ) • idCLM[dB]) ψ = 0 := by
  rw [tpL_sub_right, sub_apply, tpL_sum_right, sum_apply,
    show (∑ w : Fin n, tpL idCLM[dA] (F w) ψ) = tpL (∑ v : Fin n, E v) idCLM[dB] ψ from by
      rw [tpL_sum_left, sum_apply]; exact Finset.sum_congr rfl fun w _ ↦ (hsync w).symm,
    TensorProduct.mapL_smul_right, smul_apply, tpL_one_one, one_apply_eq_self]
  rwa [tpL_sub_left, sub_apply, TensorProduct.mapL_smul_left, smul_apply,
    tpL_one_one, one_apply_eq_self] at hA

private def inlSubIso (m d₀ : ℕ) : ℂ^[m] →ₗᵢ[ℂ] ℂ^[m + d₀] where
  toFun x := WithLp.toLp 2 (Fin.addCases x.ofLp (0 : Fin d₀ → ℂ))
  map_add' _ _ := by ext k; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp
  map_smul' _ _ := by ext k; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp
  norm_map' _ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add])

private def inrSubIso (m d₀ : ℕ) : ℂ^[d₀] →ₗᵢ[ℂ] ℂ^[m + d₀] where
  toFun y := WithLp.toLp 2 (Fin.addCases (0 : Fin m → ℂ) y.ofLp)
  map_add' _ _ := by ext k; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp
  map_smul' _ _ := by ext k; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp
  norm_map' _ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add])

private def extendSubmoduleIso {d d₀ m : ℕ} (hd : 0 < d) (H : Submodule ℂ ℂ^[d₀])
    (U : H →ₗᵢ[ℂ] ℂ^[d] ⊗[ℂ] ℂ^[m]) : ℂ^[d₀] →ₗᵢ[ℂ] ℂ^[d] ⊗[ℂ] ℂ^[m + d₀] :=
  let e₀ : ℂ^[d] := eFun[d] ⟨0, hd⟩
  let Φ := (tpIso (LinearIsometry.id : ℂ^[d] →ₗᵢ[ℂ] ℂ^[d]) (inlSubIso m d₀)).comp U
  { toFun := fun x ↦
      Φ (H.orthogonalProjectionOnto x) + e₀ ⊗ₜ[ℂ] inrSubIso m d₀ (x - H.starProjection x)
    map_add' := fun x y ↦ by
      rw [map_add, map_add, map_add, show x + y - (H.starProjection x + H.starProjection y) =
        (x - H.starProjection x) + (y - H.starProjection y) by abel,
        map_add, TensorProduct.tmul_add, add_add_add_comm]
    map_smul' := fun c x ↦ by
      rw [map_smul, map_smul, map_smul, ← smul_sub, map_smul, TensorProduct.tmul_smul, smul_add]
      rfl
    norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      have horth_lr : ∀ (z : ℂ^[d] ⊗[ℂ] ℂ^[m]) (y : ℂ^[d₀]),
          ⟪tpIso (LinearIsometry.id : ℂ^[d] →ₗᵢ[ℂ] ℂ^[d]) (inlSubIso m d₀) z,
            e₀ ⊗ₜ[ℂ] inrSubIso m d₀ y⟫_ℂ = 0 := fun z y ↦ by
        induction z using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ => rw [map_add, inner_add_left, h₁, h₂, add_zero]
        | tmul a b =>
          rw [TensorProduct.mapIsometry_apply, TensorProduct.map_tmul, TensorProduct.inner_tmul,
            show ⟪(inlSubIso m d₀).toLinearMap b, inrSubIso m d₀ y⟫_ℂ = 0 from by
              simp [inlSubIso, inrSubIso, PiLp.inner_apply, Fin.sum_univ_add], mul_zero]
      have horth_x : ⟪H.starProjection x, x - H.starProjection x⟫_ℂ = 0 := by
        rw [← inner_conj_symm,
          H.starProjection_inner_eq_zero x (H.starProjection x) (H.starProjection_apply_mem x),
          map_zero]
      have hx_sq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_x
      rw [add_sub_cancel] at hx_sq
      have hV_mul := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (Φ (H.orthogonalProjectionOnto x)) (e₀ ⊗ₜ[ℂ] inrSubIso m d₀ (x - H.starProjection x))
        (horth_lr (U (H.orthogonalProjectionOnto x)) (x - H.starProjection x))
      rw [← sq, ← sq, ← sq, Φ.norm_map, TensorProduct.norm_tmul,
        (eFun[d]).orthonormal.1 ⟨0, hd⟩, one_mul, (inrSubIso m d₀).norm_map] at hV_mul
      have hnormP : ‖H.orthogonalProjectionOnto x‖ ^ 2 = ‖H.starProjection x‖ ^ 2 := by
        rw [H.starProjection_apply]; rfl
      change ‖Φ (H.orthogonalProjectionOnto x) +
          e₀ ⊗ₜ[ℂ] inrSubIso m d₀ (x - H.starProjection x)‖ ^ 2 = ‖x‖ ^ 2
      simp only [← sq] at hx_sq; linarith [hV_mul, hx_sq, hnormP] }

private lemma dilateSubmoduleKrs {n d₀ : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n)
    (H : Submodule ℂ ℂ^[d₀])
    (P_mat : Fin n → Mat[krsDen n (krsIndex hn hx), krsDen n (krsIndex hn hx)])
    (hP_proj : ∀ v : Fin n, IsStarProjection (P_mat v))
    (hP_sum : ∑ v : Fin n, P_mat v = (x : ℂ) • 1)
    (M : Fin n → ℂ^[d₀] →L[ℂ] ℂ^[d₀]) (hM_pos : ∀ v, (M v).IsPositive)
    (hM_inv : ∀ v (ξ : ℂ^[d₀]), ξ ∈ H → M v ξ ∈ H)
    (hM_idem : ∀ v (ξ : ℂ^[d₀]), ξ ∈ H → (M v ^ 2) ξ = M v ξ)
    (hM_sum : ∀ (ξ : ℂ^[d₀]), ξ ∈ H → (∑ v : Fin n, M v) ξ = (x : ℂ) • ξ) :
    let d := krsDen n (krsIndex hn hx)
    ∃ (dimK : ℕ) (V : ℂ^[d₀] →ₗᵢ[ℂ] ℂ^[d] ⊗[ℂ] ℂ^[dimK]),
      ∀ (v : Fin n) (ξ : ℂ^[d₀]), ξ ∈ H →
        V (M v ξ) = tpL (matrixToCLM (P_mat v)) idCLM[dimK] (V ξ) := by
  intro d; have hd : 0 < d := (krsIndex_spec hn hx).2.2.1
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  let M_res : Fin n → H →L[ℂ] H :=
    fun v ↦ H.orthogonalProjectionOnto.comp ((M v).comp H.subtypeL)
  have hM_res_val : ∀ (v : Fin n) (u : H), (M_res v u : ℂ^[d₀]) = M v u := fun v u ↦
    congrArg Subtype.val
      (H.orthogonalProjectionOnto_mem_subspace_eq_self ⟨M v u.1, hM_inv v u.1 u.2⟩)
  have hM_fam : IsProjectionSumFamily H n x M_res := by
    refine ⟨fun v ↦ ?_, ?_⟩
    · convert isStarProjection_clm_iff.mpr ⟨fun u₁ u₂ ↦ ?_, fun u ↦ ?_⟩
      · change ⟪(M_res v u₁ : ℂ^[d₀]), (u₂ : ℂ^[d₀])⟫_ℂ = ⟪(u₁ : ℂ^[d₀]), (M_res v u₂ : ℂ^[d₀])⟫_ℂ
        rw [hM_res_val, hM_res_val]; exact (hM_pos v).isSymmetric u₁ u₂
      · apply Subtype.ext; rw [hM_res_val, hM_res_val]
        have h2 := hM_idem v u.1 u.2; rw [sq, mul_apply_eq_comp] at h2; exact h2
    · apply ContinuousLinearMap.ext; intro u; apply Subtype.ext
      rw [sum_apply, smul_apply, one_apply_eq_self, Submodule.coe_sum]
      simp_rw [hM_res_val, ← sum_apply]; exact hM_sum u.1 u.2
  obtain ⟨K_sub, _, _, _, U_sub, hU_sub⟩ :=
    krs_decomp_arbitrary_canonical hn hx P_mat hP_proj hP_sum (H := ↥H) M_res hM_fam
  have _ : FiniteDimensional ℂ K_sub := finiteDimensional_of_tensorProduct_left hd U_sub
  let m := Module.finrank ℂ K_sub; let eK := (stdOrthonormalBasis ℂ K_sub).repr
  let U' : H →ₗᵢ[ℂ] ℂ^[d] ⊗[ℂ] ℂ^[m] :=
    (tpIso (LinearIsometry.id : ℂ^[d] →ₗᵢ[ℂ] ℂ^[d]) eK.toLinearIsometry).comp U_sub.toLinearIsometry
  have hU' : ∀ v u, U' (M_res v u) = tpL (matrixToCLM (P_mat v)) idCLM[m] (U' u) := fun v u ↦ by
    change tpIso _ eK.toLinearIsometry (U_sub (M_res v u)) =
      tpL (matrixToCLM (P_mat v)) idCLM[m] (tpIso _ eK.toLinearIsometry (U_sub u))
    rw [hU_sub v u]; exact tpIso_id_tpL eK.toLinearIsometry (matrixToCLM (P_mat v)) (U_sub u)
  let V := extendSubmoduleIso hd H U'
  have hV_mem : ∀ {y : ℂ^[d₀]} (hy : y ∈ H), V y =
      tpIso (LinearIsometry.id : ℂ^[d] →ₗᵢ[ℂ] ℂ^[d]) (inlSubIso m d₀) (U' ⟨y, hy⟩) :=
    fun {y} hy ↦ by
      change tpIso _ (inlSubIso m d₀) (U' (H.orthogonalProjectionOnto y)) + _ = _
      rw [H.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y, hy⟩,
        H.starProjection_eq_self_iff.mpr hy, sub_self, map_zero, TensorProduct.tmul_zero, add_zero]
  refine ⟨m + d₀, V, fun v ξ hξ ↦ ?_⟩; have hMξ : M v ξ ∈ H := hM_inv v ξ hξ
  rw [hV_mem hMξ, hV_mem hξ,
    show (⟨M v ξ, hMξ⟩ : H) = M_res v ⟨ξ, hξ⟩ from Subtype.ext (hM_res_val v ⟨ξ, hξ⟩).symm,
    hU' v ⟨ξ, hξ⟩]
  exact tpIso_id_tpL (inlSubIso m d₀) (matrixToCLM (P_mat v)) (U' ⟨ξ, hξ⟩)

private lemma rankOne_comp_conj_adjoint {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂] (W : H₁ →L[ℂ] H₂) (T : H₁ →L[ℂ] H₁) (u : H₁) :
    W ∘L T ∘L rankOne ℂ u u ∘L W.adjoint = rankOne ℂ (W (T u)) (W u) := by
  ext y; simp only [ContinuousLinearMap.comp_apply, rankOne_apply, map_smul,
    ContinuousLinearMap.adjoint_inner_right]

private lemma rankOne_tmul {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (u₁ u₂ : H₁) (v₁ v₂ : H₂) :
    rankOne ℂ (u₁ ⊗ₜ[ℂ] v₁) (u₂ ⊗ₜ[ℂ] v₂) = tpL (rankOne ℂ u₁ u₂) (rankOne ℂ v₁ v₂) := by
  ext z; induction z using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul _ _ => simp only [rankOne_apply, TensorProduct.mapL_tmul, TensorProduct.inner_tmul,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, mul_comm]

private lemma clm_comp_rankOne_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (u : H) : A ∘L rankOne ℂ u u = rankOne ℂ (A u) u := by
  ext y; simp only [ContinuousLinearMap.comp_apply, rankOne_apply, map_smul]

private lemma trace_rankOne_comp_clm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (T : H →L[ℂ] H) (ψ : H) :
    LinearMap.trace ℂ H (T.toLinearMap.comp (rankOne ℂ ψ ψ).toLinearMap) = ⟪ψ, T ψ⟫_ℂ := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  let b := stdOrthonormalBasis ℂ H; rw [LinearMap.trace_eq_sum_inner _ b]
  have hterm : ∀ k : Fin (Module.finrank ℂ H),
      ⟪b k, (T.toLinearMap.comp (rankOne ℂ ψ ψ).toLinearMap) (b k)⟫_ℂ =
        ⟪⟪b k, ψ⟫_ℂ • b k, T ψ⟫_ℂ := fun k ↦ by
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, rankOne_apply, map_smul]
    rw [inner_smul_right, inner_smul_left, ← inner_conj_symm ψ (b k)]
  simp_rw [hterm]; rw [← sum_inner, b.sum_repr' ψ]

private lemma trace_rankOne_eq_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (ψ : H) :
    LinearMap.trace ℂ H (rankOne ℂ ψ ψ).toLinearMap = (‖ψ‖ ^ 2 : ℂ) := by
  have h := trace_rankOne_comp_clm (1 : H →L[ℂ] H) ψ
  rw [show ((1 : H →L[ℂ] H).toLinearMap).comp (rankOne ℂ ψ ψ).toLinearMap =
      (rankOne ℂ ψ ψ).toLinearMap from by ext; simp, one_apply_eq_self] at h
  rw [h, inner_self_eq_norm_sq_to_K]; norm_cast

end PrivateHelpers

section DensityMatrixSelfTesting

private def eigStrat {nA nB kA kB N : ℕ} (S : DensityQuantumStrategy nA nB kA kB)
    (b : OrthonormalBasis (Fin N) ℂ (ℂ^[S.dimA] ⊗[ℂ] ℂ^[S.dimB])) (k : Fin N) :
    QuantumStrategy nA nB kA kB where
  dimA := S.dimA; dimB := S.dimB; state := b k; norm_state := b.orthonormal.1 k
  measA := S.measA; measB := S.measB
  isPositive_measA := S.isPositive_measA; isPositive_measB := S.isPositive_measB
  sum_measA := S.sum_measA; sum_measB := S.sum_measB

private lemma densityEig_corr_mix {nA nB kA kB N : ℕ} {S : DensityQuantumStrategy nA nB kA kB}
    (b : OrthonormalBasis (Fin N) ℂ (ℂ^[S.dimA] ⊗[ℂ] ℂ^[S.dimB])) (μ : Fin N → ℝ)
    (hb : ∀ k, S.density (b k) = (μ k : ℂ) • b k)
    (v : Fin nA) (w : Fin nB) (i : Fin kA) (j : Fin kB) :
    S.correlation v w i j = ∑ k : Fin N, μ k * (eigStrat S b k).correlation v w i j := by
  rw [S.correlation_apply, LinearMap.trace_eq_sum_inner _ b]
  have hterm : ∀ k : Fin N,
      ⟪b k, (((tpL (S.measA v i) (S.measB w j)).toLinearMap).comp S.density.toLinearMap)
        (b k)⟫_ℂ = (μ k : ℂ) * ⟪b k, tpL (S.measA v i) (S.measB w j) (b k)⟫_ℂ := fun k ↦ by
    change ⟪b k, tpL (S.measA v i) (S.measB w j) (S.density (b k))⟫_ℂ = _
    rw [hb k, map_smul, tp_inner_smul_right]
  simp_rw [hterm, Complex.re_sum, Complex.re_ofReal_mul]
  exact Finset.sum_congr rfl fun k _ ↦
    congrArg (μ k * ·) ((eigStrat S b k).correlation_apply v w i j).symm

private lemma densityEig_sync_act {n N : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n)
    {S : DensityQuantumStrategy n n 2 2} (hcorr : S.correlation = canonicalProjSumCorrelation hn hx)
    (b : OrthonormalBasis (Fin N) ℂ (ℂ^[S.dimA] ⊗[ℂ] ℂ^[S.dimB])) (μ : Fin N → ℝ)
    (hb : ∀ k, S.density (b k) = (μ k : ℂ) • b k) (hμ_nn : ∀ k, 0 ≤ μ k)
    (act : Finset (Fin N)) (hact_iff : ∀ k, k ∈ act ↔ 0 < μ k)
    {k : Fin N} (hk : k ∈ act) :
    IsSynchronousCorrelation (eigStrat S b k).correlation := by
  rw [isSynchronousCorrelation_iff]; intro v i j hij
  have h0 : ∑ k' : Fin N, μ k' * (eigStrat S b k').correlation v v i j = 0 := by
    rw [← densityEig_corr_mix b μ hb v v i j, hcorr]
    exact isSynchronousCorrelation_iff.mp
      (isSynchronousCorrelation_canonicalProjSumCorrelation hn hx) v i j hij
  have hmem := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
    mul_nonneg (hμ_nn k') ((eigStrat S b k').correlation_nonneg v v i j)).mp h0 k
    (Finset.mem_univ k)
  exact (mul_eq_zero.mp hmem).resolve_left ((hact_iff k).mp hk).ne'

private lemma densityEig_sumA_act {n N : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n)
    {S : DensityQuantumStrategy n n 2 2} (hcorr : S.correlation = canonicalProjSumCorrelation hn hx)
    (b : OrthonormalBasis (Fin N) ℂ (ℂ^[S.dimA] ⊗[ℂ] ℂ^[S.dimB])) (μ : Fin N → ℝ)
    (hb : ∀ k, S.density (b k) = (μ k : ℂ) • b k) (hμ_nn : ∀ k, 0 ≤ μ k)
    (htr_sum : ∑ k : Fin N, μ k = 1) (act : Finset (Fin N))
    (hact_iff : ∀ k, k ∈ act ↔ 0 < μ k) (hμ_zero : ∀ k, k ∉ act → μ k = 0)
    {k : Fin N} (hk : k ∈ act) :
    tpL ((∑ v : Fin n, S.measA v 0) - (x : ℂ) • idCLM[S.dimA]) idCLM[S.dimB] (b k) = 0 := by
  have hsum_zero : ∑ k' : Fin N, μ k' *
      ‖tpL ((∑ v : Fin n, S.measA v 0) - (x : ℂ) • idCLM[S.dimA])
        idCLM[S.dimB] (b k')‖ ^ 2 = 0 := by
    have hterm : ∀ k' : Fin N,
        μ k' * ‖tpL ((∑ v : Fin n, S.measA v 0) - (x : ℂ) • idCLM[S.dimA])
          idCLM[S.dimB] (b k')‖ ^ 2 =
        μ k' * ((∑ v : Fin n, ∑ w : Fin n, (eigStrat S b k').correlation v w 0 0) -
          2 * x * (∑ v : Fin n, (eigStrat S b k').correlation v v 0 0) + x ^ 2) := fun k' ↦ by
      by_cases hk' : k' ∈ act
      · exact congrArg (μ k' * ·) (norm_sq_sum_measA_sub_smul_one_of_sync (eigStrat S b k')
          (densityEig_sync_act hn hx hcorr b μ hb hμ_nn act hact_iff hk') x)
      · rw [hμ_zero k' hk', zero_mul, zero_mul]
    simp_rw [hterm, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum]
    have h1 : (∑ k' : Fin N, ∑ v : Fin n, ∑ w : Fin n,
        μ k' * (eigStrat S b k').correlation v w 0 0) = x ^ 2 := by
      rw [Finset.sum_comm, show (∑ v, ∑ k', ∑ w, μ k' * (eigStrat S b k').correlation v w 0 0) =
          ∑ v, ∑ w, ∑ k', μ k' * (eigStrat S b k').correlation v w 0 0 from
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
      simp_rw [← densityEig_corr_mix b μ hb _ _ 0 0, hcorr]
      exact sum_canonicalProjSumCorrelation_all hn hx
    have h2 : (∑ k' : Fin N, ∑ v : Fin n,
        μ k' * (2 * x * (eigStrat S b k').correlation v v 0 0)) = 2 * x * x := by
      rw [Finset.sum_comm]
      simp_rw [show ∀ k' v, μ k' * (2 * x * (eigStrat S b k').correlation v v 0 0) =
        2 * x * (μ k' * (eigStrat S b k').correlation v v 0 0) from fun _ _ ↦ by ring,
        ← Finset.mul_sum, ← densityEig_corr_mix b μ hb _ _ 0 0, hcorr,
        sum_canonicalProjSumCorrelation_diag hn hx]
    have h3 : (∑ k' : Fin N, μ k' * x ^ 2) = x ^ 2 := by
      rw [← Finset.sum_mul, htr_sum, one_mul]
    rw [h1, h2, h3]; ring
  have hnorm0 := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
    mul_nonneg (hμ_nn k') (sq_nonneg _)).mp hsum_zero k (Finset.mem_univ k)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hnorm0).resolve_left
    ((hact_iff k).mp hk).ne'))

private def canonP {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n)
    (v : Fin n) (i : Fin 2) :
    ℂ^[krsDen n (krsIndex hn hx)] →L[ℂ] ℂ^[krsDen n (krsIndex hn hx)] :=
  if i = 0 then matrixToCLM (canonicalProjSumMatrices hn hx v)
  else 1 - matrixToCLM (canonicalProjSumMatrices hn hx v)

private lemma canonP_def {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n)
    (v : Fin n) (i : Fin 2) :
    (if i = 0 then matrixToCLM (canonicalProjSumMatrices hn hx v)
      else 1 - matrixToCLM (canonicalProjSumMatrices hn hx v)) = canonP hn hx v i := rfl

private def canonQ {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n)
    (w : Fin n) (j : Fin 2) :
    ℂ^[krsDen n (krsIndex hn hx)] →L[ℂ] ℂ^[krsDen n (krsIndex hn hx)] :=
  if j = 0 then matrixToCLM (canonicalProjSumMatrices hn hx w)ᵀ
  else 1 - matrixToCLM (canonicalProjSumMatrices hn hx w)ᵀ

private lemma canonQ_def {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n)
    (w : Fin n) (j : Fin 2) :
    (if j = 0 then matrixToCLM (canonicalProjSumMatrices hn hx w)ᵀ
      else 1 - matrixToCLM (canonicalProjSumMatrices hn hx w)ᵀ) = canonQ hn hx w j := rfl

private lemma canonP_zero {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n) (v : Fin n) :
    canonP hn hx v 0 = matrixToCLM (canonicalProjSumMatrices hn hx v) := rfl

private lemma canonP_one {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n) (v : Fin n) :
    canonP hn hx v 1 = 1 - matrixToCLM (canonicalProjSumMatrices hn hx v) := rfl

private lemma canonQ_zero {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n) (w : Fin n) :
    canonQ hn hx w 0 = matrixToCLM (canonicalProjSumMatrices hn hx w)ᵀ := rfl

private lemma canonQ_one {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n) (w : Fin n) :
    canonQ hn hx w 1 = 1 - matrixToCLM (canonicalProjSumMatrices hn hx w)ᵀ := rfl

private def canonW {d dA dB dimKA dimKB : ℕ} (VA : ℂ^[dA] →ₗᵢ[ℂ] ℂ^[d] ⊗[ℂ] ℂ^[dimKA])
    (VB : ℂ^[dB] →ₗᵢ[ℂ] ℂ^[d] ⊗[ℂ] ℂ^[dimKB]) :
    (ℂ^[dA] ⊗[ℂ] ℂ^[dB]) →L[ℂ] (ℂ^[d] ⊗[ℂ] ℂ^[d]) ⊗[ℂ] (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]) :=
  (swapMid[d, dimKA, d, dimKB]).toLinearIsometry.toContinuousLinearMap ∘L
    (tpIso VA VB).toContinuousLinearMap

private lemma canonW_def {d dA dB dimKA dimKB : ℕ} (VA : ℂ^[dA] →ₗᵢ[ℂ] ℂ^[d] ⊗[ℂ] ℂ^[dimKA])
    (VB : ℂ^[dB] →ₗᵢ[ℂ] ℂ^[d] ⊗[ℂ] ℂ^[dimKB]) :
    (swapMid[d, dimKA, d, dimKB]).toLinearIsometry.toContinuousLinearMap ∘L
      (tpIso VA VB).toContinuousLinearMap = canonW VA VB := rfl

private lemma canonW_norm {d dA dB dimKA dimKB : ℕ} (VA : ℂ^[dA] →ₗᵢ[ℂ] ℂ^[d] ⊗[ℂ] ℂ^[dimKA])
    (VB : ℂ^[dB] →ₗᵢ[ℂ] ℂ^[d] ⊗[ℂ] ℂ^[dimKB]) (u : ℂ^[dA] ⊗[ℂ] ℂ^[dB]) :
    ‖canonW VA VB u‖ = ‖u‖ := by
  change ‖swapMid[d, dimKA, d, dimKB] (tpIso VA VB u)‖ = ‖u‖
  rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]

private lemma canonW_inner {d dA dB dimKA dimKB : ℕ} (VA : ℂ^[dA] →ₗᵢ[ℂ] ℂ^[d] ⊗[ℂ] ℂ^[dimKA])
    (VB : ℂ^[dB] →ₗᵢ[ℂ] ℂ^[d] ⊗[ℂ] ℂ^[dimKB]) (u₁ u₂ : ℂ^[dA] ⊗[ℂ] ℂ^[dB]) :
    ⟪canonW VA VB u₁, canonW VA VB u₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ :=
  (tensorSwapMid_inner_map _ _).trans (tpIso_inner_map VA VB u₁ u₂)

private lemma densityEig_dilate_meas {n N : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n)
    {S : DensityQuantumStrategy n n 2 2} (hcorr : S.correlation = canonicalProjSumCorrelation hn hx)
    (b : OrthonormalBasis (Fin N) ℂ (ℂ^[S.dimA] ⊗[ℂ] ℂ^[S.dimB])) (μ : Fin N → ℝ)
    (hb : ∀ k, S.density (b k) = (μ k : ℂ) • b k) (hμ_nn : ∀ k, 0 ≤ μ k)
    (htr_sum : ∑ k : Fin N, μ k = 1) (act : Finset (Fin N))
    (hact_iff : ∀ k, k ∈ act ↔ 0 < μ k) (hμ_zero : ∀ k, k ∉ act → μ k = 0) :
    ∃ (dimKA dimKB : ℕ)
      (VA : ℂ^[S.dimA] →ₗᵢ[ℂ] ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[dimKA])
      (VB : ℂ^[S.dimB] →ₗᵢ[ℂ] ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[dimKB]),
      ∀ k ∈ act, ∀ (v w : Fin n) (i j : Fin 2),
        canonW VA VB (tpL (S.measA v i) (S.measB w j) (b k)) =
          tpL (tpL (canonP hn hx v i) (canonQ hn hx w j))
            (1 : (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]) →L[ℂ] (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]))
            (canonW VA VB (b k)) := by
  have hsp : ∀ k ∈ act, ∀ v,
      tpL (S.measA v 0) idCLM[S.dimB] (b k) = tpL idCLM[S.dimA] (S.measB v 0) (b k) ∧
      tpL (S.measA v 0 ^ 2) idCLM[S.dimB] (b k) = tpL (S.measA v 0) idCLM[S.dimB] (b k) ∧
      tpL idCLM[S.dimA] (S.measB v 0 ^ 2) (b k) = tpL idCLM[S.dimA] (S.measB v 0) (b k) :=
    fun k hk v ↦ by
      have h := synchronous_proj_strat
        (densityEig_sync_act hn hx hcorr b μ hb hμ_nn act hact_iff hk)
      exact ⟨h.1 v 0, (h.2.1 v 0).symm, (h.2.2.1 v 0).symm⟩
  have hsumA : ∀ k ∈ act,
      tpL ((∑ v : Fin n, S.measA v 0) - (x : ℂ) • idCLM[S.dimA]) idCLM[S.dimB] (b k) = 0 :=
    fun k hk ↦ densityEig_sumA_act hn hx hcorr b μ hb hμ_nn htr_sum act hact_iff hμ_zero hk
  have hsumB : ∀ k ∈ act,
      tpL idCLM[S.dimA] ((∑ w : Fin n, S.measB w 0) - (x : ℂ) • idCLM[S.dimB]) (b k) = 0 :=
    fun k hk ↦ sync_sumB_eq_of_sumA_eq (fun v ↦ (hsp k hk v).1) (hsumA k hk)
  let HA : Submodule ℂ ℂ^[S.dimA] := ⨆ k ∈ act, supportLeft (b k)
  let HB : Submodule ℂ ℂ^[S.dimB] := ⨆ k ∈ act, supportRight (b k)
  have hHA_inv : ∀ v (ξ : ℂ^[S.dimA]), ξ ∈ HA → S.measA v 0 ξ ∈ HA := fun v _ hξ ↦
    (show HA ≤ HA.comap (S.measA v 0).toLinearMap from iSup₂_le fun k hk u hu ↦
      Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem hk
        (supportLeft_invariant_clm (hsp k hk v).1 u hu))) hξ
  have hHA_idem : ∀ v (ξ : ℂ^[S.dimA]), ξ ∈ HA → (S.measA v 0 ^ 2) ξ = S.measA v 0 ξ :=
    fun v _ hξ ↦ sub_eq_zero.mp ((show HA ≤ LinearMap.ker (S.measA v 0 ^ 2 -
        S.measA v 0).toLinearMap from iSup₂_le fun k hk u hu ↦
      clm_apply_mem_supportLeft_eq_zero (by
        rw [tpL_sub_left, sub_apply, sub_eq_zero]; exact (hsp k hk v).2.1) hu) hξ)
  have hHA_sum : ∀ (ξ : ℂ^[S.dimA]), ξ ∈ HA → (∑ v : Fin n, S.measA v 0) ξ = (x : ℂ) • ξ :=
    fun _ hξ ↦ sub_eq_zero.mp ((show HA ≤ LinearMap.ker
        ((∑ v, S.measA v 0) - (x : ℂ) • idCLM[S.dimA]).toLinearMap from
      iSup₂_le fun k hk u hu ↦ clm_apply_mem_supportLeft_eq_zero (hsumA k hk) hu) hξ)
  have hHB_inv : ∀ w (η : ℂ^[S.dimB]), η ∈ HB → S.measB w 0 η ∈ HB := fun w _ hη ↦
    (show HB ≤ HB.comap (S.measB w 0).toLinearMap from iSup₂_le fun k hk u hu ↦
      Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem hk
        (supportRight_invariant_clm (hsp k hk w).1 u hu))) hη
  have hHB_idem : ∀ w (η : ℂ^[S.dimB]), η ∈ HB → (S.measB w 0 ^ 2) η = S.measB w 0 η :=
    fun w _ hη ↦ sub_eq_zero.mp ((show HB ≤ LinearMap.ker (S.measB w 0 ^ 2 -
        S.measB w 0).toLinearMap from iSup₂_le fun k hk u hu ↦
      clm_apply_mem_supportRight_eq_zero (by
        rw [tpL_sub_right, sub_apply, sub_eq_zero]; exact (hsp k hk w).2.2) hu) hη)
  have hHB_sum : ∀ (η : ℂ^[S.dimB]), η ∈ HB → (∑ w : Fin n, S.measB w 0) η = (x : ℂ) • η :=
    fun _ hη ↦ sub_eq_zero.mp ((show HB ≤ LinearMap.ker
        ((∑ w, S.measB w 0) - (x : ℂ) • idCLM[S.dimB]).toLinearMap from
      iSup₂_le fun k hk u hu ↦ clm_apply_mem_supportRight_eq_zero (hsumB k hk) hu) hη)
  obtain ⟨dimKA, VA, hVA_mem⟩ := dilateSubmoduleKrs hn hx HA (canonicalProjSumMatrices hn hx)
    (canonicalProjSumMatrices_isStarProjection hn hx) (canonicalProjSumMatrices_sum hn hx)
    (fun v ↦ S.measA v 0) (fun v ↦ S.isPositive_measA v 0) hHA_inv hHA_idem hHA_sum
  obtain ⟨dimKB, VB, hVB_mem⟩ := dilateSubmoduleKrs hn hx HB
    (fun w ↦ (canonicalProjSumMatrices hn hx w)ᵀ)
    (canonicalProjSumMatrices_transpose_isStarProjection hn hx)
    (canonicalProjSumMatrices_transpose_sum hn hx) (fun w ↦ S.measB w 0)
    (fun w ↦ S.isPositive_measB w 0) hHB_inv hHB_idem hHB_sum
  refine ⟨dimKA, dimKB, VA, VB, fun k hk v w i j ↦ ?_⟩
  obtain ⟨r, _, ξ, η, α, hξ, hη, hα, hbk⟩ := exists_schmidt_decomposition (b k)
  have hVA_all : ∀ l : Fin r,
      VA (S.measA v i (ξ l)) = tpL (canonP hn hx v i) idCLM[dimKA] (VA (ξ l)) := fun l ↦ by
    have hmem : ξ l ∈ HA := Submodule.mem_iSup_of_mem k
      (Submodule.mem_iSup_of_mem hk (mem_supportLeft_schmidt' hη hα hbk l))
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · rw [canonP_zero]; exact hVA_mem v (ξ l) hmem
    · have hA1 : S.measA v 1 = 1 - S.measA v 0 :=
        eq_sub_of_add_eq' (by simpa [Fin.sum_univ_two] using S.sum_measA v)
      have hidA : tpL idCLM[krsDen n (krsIndex hn hx)] idCLM[dimKA] = 1 := tpL_one_one
      rw [canonP_one, hA1, sub_apply, one_apply_eq_self, map_sub, hVA_mem v (ξ l) hmem,
        tpL_sub_left, sub_apply, hidA, one_apply_eq_self]
  have hVB_all : ∀ l : Fin r,
      VB (S.measB w j (η l)) = tpL (canonQ hn hx w j) idCLM[dimKB] (VB (η l)) := fun l ↦ by
    have hmem : η l ∈ HB := Submodule.mem_iSup_of_mem k
      (Submodule.mem_iSup_of_mem hk (mem_supportRight_schmidt' hξ hα hbk l))
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · rw [canonQ_zero]; exact hVB_mem w (η l) hmem
    · have hB1 : S.measB w 1 = 1 - S.measB w 0 :=
        eq_sub_of_add_eq' (by simpa [Fin.sum_univ_two] using S.sum_measB w)
      have hidB : tpL idCLM[krsDen n (krsIndex hn hx)] idCLM[dimKB] = 1 := tpL_one_one
      rw [canonQ_one, hB1, sub_apply, one_apply_eq_self, map_sub, hVB_mem w (η l) hmem,
        tpL_sub_left, sub_apply, hidB, one_apply_eq_self]
  rw [hbk]; simp_rw [map_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, map_smul, map_smul, map_smul]
  exact congrArg ((α l : ℂ) • ·) (swapMid_tpIso_tmul VA VB (hVA_all l) (hVB_all l))

private lemma densityEig_factor {n N dimKA dimKB : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) {S : DensityQuantumStrategy n n 2 2}
    (hcorr : S.correlation = canonicalProjSumCorrelation hn hx)
    (b : OrthonormalBasis (Fin N) ℂ (ℂ^[S.dimA] ⊗[ℂ] ℂ^[S.dimB])) (μ : Fin N → ℝ)
    (hb : ∀ k, S.density (b k) = (μ k : ℂ) • b k) (hμ_nn : ∀ k, 0 ≤ μ k)
    (htr_sum : ∑ k : Fin N, μ k = 1) (act : Finset (Fin N))
    (hact_iff : ∀ k, k ∈ act ↔ 0 < μ k) (hμ_zero : ∀ k, k ∉ act → μ k = 0)
    (VA : ℂ^[S.dimA] →ₗᵢ[ℂ] ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[dimKA])
    (VB : ℂ^[S.dimB] →ₗᵢ[ℂ] ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[dimKB])
    (hW_meas : ∀ k ∈ act, ∀ (v w : Fin n) (i j : Fin 2),
      canonW VA VB (tpL (S.measA v i) (S.measB w j) (b k)) =
        tpL (tpL (canonP hn hx v i) (canonQ hn hx w j))
          (1 : (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]) →L[ℂ] (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]))
          (canonW VA VB (b k))) :
    ∃ ψ_k : Fin N → ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB], ∀ k ∈ act,
      ‖ψ_k k‖ = 1 ∧
        canonW VA VB (b k) = maxEntangledState (krsDen n (krsIndex hn hx)) ⊗ₜ[ℂ] ψ_k k := by
  have hd : 0 < krsDen n (krsIndex hn hx) := (krsIndex_spec hn hx).2.2.1
  let N_tilde := canonicalTensorOp (canonicalProjSumMatrices hn hx)
  let idK : (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]) →L[ℂ] (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]) := 1
  obtain ⟨_, hN_pos, hN_le, _, hN_eig⟩ := max_eigenvalue_projSum_tensor hn hx
    (canonicalProjSumMatrices_isStarProjection hn hx) (canonicalProjSumMatrices_sum hn hx)
  have hW_norm : ∀ k : Fin N, ‖canonW VA VB (b k)‖ = 1 := fun k ↦
    (canonW_norm VA VB (b k)).trans (b.orthonormal.1 k)
  let expN : Fin N → ℝ := fun k ↦
    (⟪canonW VA VB (b k), tpL N_tilde idK (canonW VA VB (b k))⟫_ℂ).re
  have hN_exp_sum : ∑ k : Fin N, μ k * expN k = x := by
    have hterm : ∀ k : Fin N, μ k * expN k =
        μ k * ∑ v : Fin n, (⟪b k, tpL (S.measA v 0) (S.measB v 0) (b k)⟫_ℂ).re := fun k ↦ by
      by_cases hk : k ∈ act
      · have hact : tpL N_tilde idK (canonW VA VB (b k)) =
            ∑ v : Fin n, canonW VA VB (tpL (S.measA v 0) (S.measB v 0) (b k)) := by
          dsimp only [N_tilde, idK]; rw [canonicalTensorOp_def, tpL_sum_left, sum_apply]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hm := hW_meas k hk v v 0 0; rw [canonP_zero, canonQ_zero] at hm; exact hm.symm
        dsimp only [expN]; rw [hact, tp_inner_sum, Complex.re_sum]
        exact congrArg (μ k * ·) (Finset.sum_congr rfl fun v _ ↦
          congrArg Complex.re (canonW_inner VA VB _ _))
      · rw [hμ_zero k hk, zero_mul, zero_mul]
    simp_rw [hterm, Finset.mul_sum]; rw [Finset.sum_comm]
    simp_rw [show ∀ k v, (⟪b k, tpL (S.measA v 0) (S.measB v 0) (b k)⟫_ℂ).re =
        (eigStrat S b k).correlation v v 0 0 from
        fun k v ↦ ((eigStrat S b k).correlation_apply v v 0 0).symm,
      ← densityEig_corr_mix b μ hb _ _ 0 0, hcorr]
    exact sum_canonicalProjSumCorrelation_diag hn hx
  have hN_exp_k : ∀ k ∈ act, expN k = x := fun k hk ↦ by
    have hdiff_sum : ∑ k' : Fin N, μ k' * (x - expN k') = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, htr_sum, one_mul,
        hN_exp_sum, sub_self]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦ mul_nonneg (hμ_nn k') (sub_nonneg.mpr
      (tensor_canonicalOp_exp_le_and_factor N_tilde hN_pos hN_le hN_eig
        (canonW VA VB (b k')) (hW_norm k') hd).1)).mp hdiff_sum k (Finset.mem_univ k)
    linarith [(mul_eq_zero.mp h0).resolve_left ((hact_iff k).mp hk).ne']
  have hex_junk : ∀ k : Fin N, k ∈ act → ∃ ψ_k : ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB],
      ‖ψ_k‖ = 1 ∧ canonW VA VB (b k) = maxEntangledState _ ⊗ₜ[ℂ] ψ_k := fun k hk ↦
    (tensor_canonicalOp_exp_le_and_factor N_tilde hN_pos hN_le hN_eig
      (canonW VA VB (b k)) (hW_norm k) hd).2 (hN_exp_k k hk)
  refine ⟨fun k ↦ if hk : k ∈ act then (hex_junk k hk).choose else 0, fun k hk ↦ ?_⟩
  simp only [hk, ↓reduceDIte]; exact (hex_junk k hk).choose_spec

private lemma spectral_density_decomp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {N : ℕ} (T : H →L[ℂ] H) (b : OrthonormalBasis (Fin N) ℂ H)
    (μ : Fin N → ℝ) (hb : ∀ k, T (b k) = (μ k : ℂ) • b k) (act : Finset (Fin N))
    (hμ0 : ∀ k, k ∉ act → μ k = 0) :
    T = ∑ k ∈ act, (μ k : ℂ) • rankOne ℂ (b k) (b k) := by
  apply ContinuousLinearMap.ext; intro z
  have hfull : T z = ∑ k : Fin N, (μ k : ℂ) • (rankOne ℂ (b k) (b k) z) := by
    conv_lhs => rw [← b.sum_repr' z, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, hb k, rankOne_apply, smul_smul, mul_comm, ← smul_smul]
  rw [hfull, FunLike.coe_sum, Finset.sum_apply]
  refine (Finset.sum_subset (Finset.subset_univ act) fun k _ hk ↦ ?_).symm
  rw [hμ0 k hk, Complex.ofReal_zero, zero_smul]

private lemma trace_sum_act_rankOne {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {N : ℕ} (act : Finset (Fin N)) (μ : Fin N → ℝ) (ψ : Fin N → H)
    (hψ : ∀ k ∈ act, ‖ψ k‖ = 1) (htr : ∑ k ∈ act, μ k = 1) :
    LinearMap.trace ℂ H (∑ k ∈ act, (μ k : ℂ) • rankOne ℂ (ψ k) (ψ k)).toLinearMap = 1 := by
  have hlm : (∑ k ∈ act, (μ k : ℂ) • rankOne ℂ (ψ k) (ψ k)).toLinearMap =
      ∑ k ∈ act, (μ k : ℂ) • (rankOne ℂ (ψ k) (ψ k)).toLinearMap := LinearMap.ext fun z ↦ by
    simp only [ContinuousLinearMap.coe_coe, sum_apply, smul_apply, LinearMap.sum_apply,
      LinearMap.smul_apply]
  rw [hlm, map_sum]
  have hterm : ∑ k ∈ act, LinearMap.trace ℂ H ((μ k : ℂ) • (rankOne ℂ (ψ k) (ψ k)).toLinearMap) =
      ∑ k ∈ act, (μ k : ℂ) := Finset.sum_congr rfl fun k hk ↦ by
    rw [map_smul, trace_rankOne_eq_norm_sq, hψ k hk]; simp
  rw [hterm, ← Complex.ofReal_sum, htr, Complex.ofReal_one]

private lemma clm_conj_sum_rankOne {H₁ H₂ K : Type*} {N : ℕ} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace (H₂ ⊗[ℂ] K)]
    (W : H₁ →L[ℂ] (H₂ ⊗[ℂ] K)) (ρ T : H₁ →L[ℂ] H₁)
    (T₀ : H₂ →L[ℂ] H₂) (act : Finset (Fin N)) (μ : Fin N → ℝ) (b : Fin N → H₁)
    (φ : H₂) (ψ : Fin N → K) (hρ : ρ = ∑ k ∈ act, (μ k : ℂ) • rankOne ℂ (b k) (b k))
    (hW : ∀ k ∈ act, W (b k) = φ ⊗ₜ[ℂ] ψ k)
    (hT : ∀ k ∈ act, W (T (b k)) = tpL T₀ (1 : K →L[ℂ] K) (W (b k))) :
    W ∘L T ∘L ρ ∘L W.adjoint =
      tpL (T₀ ∘L rankOne ℂ φ φ) (∑ k ∈ act, (μ k : ℂ) • rankOne ℂ (ψ k) (ψ k)) := by
  rw [hρ]
  have hL : W ∘L T ∘L (∑ k ∈ act, (μ k : ℂ) • rankOne ℂ (b k) (b k)) ∘L W.adjoint =
      ∑ k ∈ act, (μ k : ℂ) • (W ∘L T ∘L rankOne ℂ (b k) (b k) ∘L W.adjoint) := by
    apply ContinuousLinearMap.ext; intro y
    simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply, map_sum, map_smul]
  have hR : tpL (T₀ ∘L rankOne ℂ φ φ) (∑ k ∈ act, (μ k : ℂ) • rankOne ℂ (ψ k) (ψ k)) =
      ∑ k ∈ act, (μ k : ℂ) • tpL (T₀ ∘L rankOne ℂ φ φ) (rankOne ℂ (ψ k) (ψ k)) := by
    rw [tpL_sum_right]
    exact Finset.sum_congr rfl fun k _ ↦ TensorProduct.mapL_smul_right _ _ _
  rw [hL, hR]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [rankOne_comp_conj_adjoint W T (b k), hT k hk, hW k hk, TensorProduct.mapL_tmul,
    one_apply_eq_self, clm_comp_rankOne_self, rankOne_tmul]

private lemma clm_conj_sum_rankOne_id {H₁ H₂ K : Type*} {N : ℕ} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace (H₂ ⊗[ℂ] K)]
    (W : H₁ →L[ℂ] (H₂ ⊗[ℂ] K)) (ρ : H₁ →L[ℂ] H₁)
    (act : Finset (Fin N)) (μ : Fin N → ℝ) (b : Fin N → H₁) (φ : H₂) (ψ : Fin N → K)
    (hρ : ρ = ∑ k ∈ act, (μ k : ℂ) • rankOne ℂ (b k) (b k))
    (hW : ∀ k ∈ act, W (b k) = φ ⊗ₜ[ℂ] ψ k) :
    W ∘L ρ ∘L W.adjoint =
      tpL (rankOne ℂ φ φ) (∑ k ∈ act, (μ k : ℂ) • rankOne ℂ (ψ k) (ψ k)) := by
  have h1 := clm_conj_sum_rankOne W ρ 1 1 act μ b φ ψ hρ hW
    (fun _ _ ↦ by rw [one_apply_eq_self, tpL_one_one, one_apply_eq_self])
  have hL : W ∘L (1 : H₁ →L[ℂ] H₁) ∘L ρ ∘L W.adjoint = W ∘L ρ ∘L W.adjoint := by
    ext y; simp
  have hR : (1 : H₂ →L[ℂ] H₂) ∘L rankOne ℂ φ φ = rankOne ℂ φ φ := by ext y; simp
  rwa [hL, hR] at h1

private def canonRhoTilde (d : ℕ) :
    (ℂ^[d] ⊗[ℂ] ℂ^[d]) →L[ℂ] (ℂ^[d] ⊗[ℂ] ℂ^[d]) :=
  rankOne ℂ (maxEntangledState d) (maxEntangledState d)

private lemma canonRhoTilde_def (d : ℕ) :
    rankOne ℂ (maxEntangledState d) (maxEntangledState d) = canonRhoTilde d := rfl

private def junkDensityOp {N dimKA dimKB : ℕ} (act : Finset (Fin N)) (μ : Fin N → ℝ)
    (ψ_k : Fin N → ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]) :
    (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]) →L[ℂ] (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]) :=
  ∑ k ∈ act, (μ k : ℂ) • rankOne ℂ (ψ_k k) (ψ_k k)

private lemma densityMatrix_selfTests_h8 {n N dimKA dimKB : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) (S : DensityQuantumStrategy n n 2 2)
    (b : OrthonormalBasis (Fin N) ℂ (ℂ^[S.dimA] ⊗[ℂ] ℂ^[S.dimB])) (μ : Fin N → ℝ)
    (hb : ∀ k, S.density (b k) = (μ k : ℂ) • b k) (act : Finset (Fin N))
    (hμ_zero : ∀ k, k ∉ act → μ k = 0)
    (VA : ℂ^[S.dimA] →ₗᵢ[ℂ] ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[dimKA])
    (VB : ℂ^[S.dimB] →ₗᵢ[ℂ] ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[dimKB])
    (ψ_k : Fin N → ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB])
    (hψ_spec : ∀ k ∈ act,
      ‖ψ_k k‖ = 1 ∧
        canonW VA VB (b k) = maxEntangledState (krsDen n (krsIndex hn hx)) ⊗ₜ[ℂ] ψ_k k) :
    canonW VA VB ∘L S.density ∘L (canonW VA VB).adjoint =
      tpL (canonRhoTilde (krsDen n (krsIndex hn hx))) (junkDensityOp act μ ψ_k) := by
  have hS_dens : S.density = ∑ k ∈ act, (μ k : ℂ) • rankOne ℂ (b k) (b k) :=
    spectral_density_decomp S.density b μ hb act hμ_zero
  exact clm_conj_sum_rankOne_id (canonW VA VB) S.density act μ b
    (maxEntangledState (krsDen n (krsIndex hn hx))) ψ_k hS_dens (fun k hk ↦ (hψ_spec k hk).2)

private lemma densityMatrix_selfTests_h9 {n N dimKA dimKB : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) (S : DensityQuantumStrategy n n 2 2)
    (b : OrthonormalBasis (Fin N) ℂ (ℂ^[S.dimA] ⊗[ℂ] ℂ^[S.dimB])) (μ : Fin N → ℝ)
    (hb : ∀ k, S.density (b k) = (μ k : ℂ) • b k) (act : Finset (Fin N))
    (hμ_zero : ∀ k, k ∉ act → μ k = 0)
    (VA : ℂ^[S.dimA] →ₗᵢ[ℂ] ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[dimKA])
    (VB : ℂ^[S.dimB] →ₗᵢ[ℂ] ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[dimKB])
    (hW_meas : ∀ k ∈ act, ∀ (v w : Fin n) (i j : Fin 2),
      canonW VA VB (tpL (S.measA v i) (S.measB w j) (b k)) =
        tpL (tpL (canonP hn hx v i) (canonQ hn hx w j))
          (1 : (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]) →L[ℂ] (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]))
          (canonW VA VB (b k)))
    (ψ_k : Fin N → ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB])
    (hψ_spec : ∀ k ∈ act,
      ‖ψ_k k‖ = 1 ∧
        canonW VA VB (b k) = maxEntangledState (krsDen n (krsIndex hn hx)) ⊗ₜ[ℂ] ψ_k k)
    (v w : Fin n) (i j : Fin 2) :
    canonW VA VB ∘L tpL (S.measA v i) (S.measB w j) ∘L S.density ∘L (canonW VA VB).adjoint =
      tpL (tpL (canonP hn hx v i) (canonQ hn hx w j) ∘L
        canonRhoTilde (krsDen n (krsIndex hn hx))) (junkDensityOp act μ ψ_k) := by
  have hS_dens : S.density = ∑ k ∈ act, (μ k : ℂ) • rankOne ℂ (b k) (b k) :=
    spectral_density_decomp S.density b μ hb act hμ_zero
  exact clm_conj_sum_rankOne (canonW VA VB) S.density (tpL (S.measA v i) (S.measB w j))
    (tpL (canonP hn hx v i) (canonQ hn hx w j)) act μ b
    (maxEntangledState (krsDen n (krsIndex hn hx))) ψ_k hS_dens
    (fun k hk ↦ (hψ_spec k hk).2) (fun k hk ↦ hW_meas k hk v w i j)

private lemma densityMatrix_selfTests_assemble {n N dimKA dimKB : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) (S : DensityQuantumStrategy n n 2 2)
    (b : OrthonormalBasis (Fin N) ℂ (ℂ^[S.dimA] ⊗[ℂ] ℂ^[S.dimB])) (μ : Fin N → ℝ)
    (hb : ∀ k, S.density (b k) = (μ k : ℂ) • b k) (hμ_nn : ∀ k, 0 ≤ μ k)
    (htr_sum : ∑ k : Fin N, μ k = 1) (act : Finset (Fin N))
    (hμ_zero : ∀ k, k ∉ act → μ k = 0)
    (VA : ℂ^[S.dimA] →ₗᵢ[ℂ] ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[dimKA])
    (VB : ℂ^[S.dimB] →ₗᵢ[ℂ] ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[dimKB])
    (hW_meas : ∀ k ∈ act, ∀ (v w : Fin n) (i j : Fin 2),
      canonW VA VB (tpL (S.measA v i) (S.measB w j) (b k)) =
        tpL (tpL (canonP hn hx v i) (canonQ hn hx w j))
          (1 : (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]) →L[ℂ] (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]))
          (canonW VA VB (b k)))
    (ψ_k : Fin N → ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB])
    (hψ_spec : ∀ k ∈ act,
      ‖ψ_k k‖ = 1 ∧
        canonW VA VB (b k) = maxEntangledState (krsDen n (krsIndex hn hx)) ⊗ₜ[ℂ] ψ_k k) :
    ∃ rho_junk : (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]) →L[ℂ] (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]),
      rho_junk.IsPositive ∧
        LinearMap.trace ℂ (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]) rho_junk.toLinearMap = 1 ∧
        (canonW VA VB ∘L S.density ∘L (canonW VA VB).adjoint =
          tpL (canonRhoTilde (krsDen n (krsIndex hn hx))) rho_junk ∧
         ∀ (v w : Fin n) (i j : Fin 2),
           canonW VA VB ∘L tpL (S.measA v i) (S.measB w j) ∘L S.density ∘L
               (canonW VA VB).adjoint =
             tpL (tpL (canonP hn hx v i) (canonQ hn hx w j) ∘L
               canonRhoTilde (krsDen n (krsIndex hn hx))) rho_junk) := by
  have hrho_pos : (junkDensityOp act μ ψ_k).IsPositive :=
    ContinuousLinearMap.isPositive_sum act fun k _ ↦
      (isPositive_rankOne_self (ψ_k k)).smul_of_nonneg (by exact_mod_cast hμ_nn k)
  have hact_sum : ∑ k ∈ act, μ k = 1 := by
    rw [← htr_sum, ← Finset.sum_subset (Finset.subset_univ act) fun k _ hk ↦ hμ_zero k hk]
  have hrho_tr :
      LinearMap.trace ℂ (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]) (junkDensityOp act μ ψ_k).toLinearMap = 1 :=
    trace_sum_act_rankOne act μ ψ_k (fun k hk ↦ (hψ_spec k hk).1) hact_sum
  exact ⟨junkDensityOp act μ ψ_k, hrho_pos, hrho_tr,
    densityMatrix_selfTests_h8 hn hx S b μ hb act hμ_zero VA VB ψ_k hψ_spec,
    fun v w i j ↦
      densityMatrix_selfTests_h9 hn hx S b μ hb act hμ_zero VA VB hW_meas ψ_k hψ_spec v w i j⟩

private lemma densityMatrix_selfTests_canonical_form {n N : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) (S : DensityQuantumStrategy n n 2 2)
    (hcorr : S.correlation = canonicalProjSumCorrelation hn hx)
    (b : OrthonormalBasis (Fin N) ℂ (ℂ^[S.dimA] ⊗[ℂ] ℂ^[S.dimB])) (μ : Fin N → ℝ)
    (hb : ∀ k, S.density (b k) = (μ k : ℂ) • b k) (hμ_nn : ∀ k, 0 ≤ μ k)
    (htr_sum : ∑ k : Fin N, μ k = 1) (act : Finset (Fin N))
    (hact_iff : ∀ k, k ∈ act ↔ 0 < μ k) :
    ∃ (dimKA dimKB : ℕ)
      (VA : ℂ^[S.dimA] →ₗᵢ[ℂ] ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[dimKA])
      (VB : ℂ^[S.dimB] →ₗᵢ[ℂ] ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[dimKB])
      (rho_junk : (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]) →L[ℂ] (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB])),
      rho_junk.IsPositive ∧
        LinearMap.trace ℂ (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]) rho_junk.toLinearMap = 1 ∧
        (canonW VA VB ∘L S.density ∘L (canonW VA VB).adjoint =
          tpL (canonRhoTilde (krsDen n (krsIndex hn hx))) rho_junk ∧
         ∀ (v w : Fin n) (i j : Fin 2),
           canonW VA VB ∘L tpL (S.measA v i) (S.measB w j) ∘L S.density ∘L
               (canonW VA VB).adjoint =
             tpL (tpL (canonP hn hx v i) (canonQ hn hx w j) ∘L
               canonRhoTilde (krsDen n (krsIndex hn hx))) rho_junk) := by
  have hμ_zero : ∀ k, k ∉ act → μ k = 0 :=
    fun k hk ↦ le_antisymm (not_lt.mp (fun h ↦ hk ((hact_iff k).mpr h))) (hμ_nn k)
  obtain ⟨dimKA, dimKB, VA, VB, hW_meas⟩ :=
    densityEig_dilate_meas hn hx hcorr b μ hb hμ_nn htr_sum act hact_iff hμ_zero
  obtain ⟨ψ_k, hψ_spec⟩ :=
    densityEig_factor hn hx hcorr b μ hb hμ_nn htr_sum act hact_iff hμ_zero VA VB hW_meas
  obtain ⟨rho_junk, hpos, htr, h8, h9⟩ :=
    densityMatrix_selfTests_assemble hn hx S b μ hb hμ_nn htr_sum act hμ_zero
      VA VB hW_meas ψ_k hψ_spec
  exact ⟨dimKA, dimKB, VA, VB, rho_junk, hpos, htr, h8, h9⟩

private lemma densityMatrix_selfTests_body_from_can {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) (S : DensityQuantumStrategy n n 2 2) (dimKA dimKB : ℕ)
    (VA : ℂ^[S.dimA] →ₗᵢ[ℂ] ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[dimKA])
    (VB : ℂ^[S.dimB] →ₗᵢ[ℂ] ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[dimKB])
    (rho_junk : (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]) →L[ℂ] (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]))
    (h8 : canonW VA VB ∘L S.density ∘L (canonW VA VB).adjoint =
      tpL (canonRhoTilde (krsDen n (krsIndex hn hx))) rho_junk)
    (h9 : ∀ (v w : Fin n) (i j : Fin 2),
      canonW VA VB ∘L tpL (S.measA v i) (S.measB w j) ∘L S.density ∘L (canonW VA VB).adjoint =
        tpL (tpL (canonP hn hx v i) (canonQ hn hx w j) ∘L
          canonRhoTilde (krsDen n (krsIndex hn hx))) rho_junk) :
    let W : (ℂ^[S.dimA] ⊗[ℂ] ℂ^[S.dimB]) →L[ℂ]
        (ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[krsDen n (krsIndex hn hx)]) ⊗[ℂ]
          (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]) :=
      (swapMid[krsDen n (krsIndex hn hx), dimKA,
        krsDen n (krsIndex hn hx), dimKB]).toLinearIsometry.toContinuousLinearMap ∘L
          (tpIso VA VB).toContinuousLinearMap
    let rho_tilde : (ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[krsDen n (krsIndex hn hx)]) →L[ℂ]
        (ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[krsDen n (krsIndex hn hx)]) :=
      rankOne ℂ (maxEntangledState (krsDen n (krsIndex hn hx)))
        (maxEntangledState (krsDen n (krsIndex hn hx)))
    W ∘L S.density ∘L W.adjoint = tpL rho_tilde rho_junk ∧
    ∀ (v w : Fin n) (i j : Fin 2),
      W ∘L tpL (S.measA v i) (S.measB w j) ∘L S.density ∘L W.adjoint =
        tpL (tpL (if i = 0 then matrixToCLM (canonicalProjSumMatrices hn hx v)
            else 1 - matrixToCLM (canonicalProjSumMatrices hn hx v))
          (if j = 0 then matrixToCLM (canonicalProjSumMatrices hn hx w)ᵀ
            else 1 - matrixToCLM (canonicalProjSumMatrices hn hx w)ᵀ) ∘L rho_tilde)
          rho_junk := by
  exact ⟨h8, h9⟩

private lemma densityMatrix_selfTests_of_spectral {n N : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) (S : DensityQuantumStrategy n n 2 2)
    (hcorr : S.correlation = canonicalProjSumCorrelation hn hx)
    (b : OrthonormalBasis (Fin N) ℂ (ℂ^[S.dimA] ⊗[ℂ] ℂ^[S.dimB])) (μ : Fin N → ℝ)
    (hb : ∀ k, S.density (b k) = (μ k : ℂ) • b k) (hμ_nn : ∀ k, 0 ≤ μ k)
    (htr_sum : ∑ k : Fin N, μ k = 1) (act : Finset (Fin N))
    (hact_iff : ∀ k, k ∈ act ↔ 0 < μ k) :
    ∃ (dimKA dimKB : ℕ)
      (VA : ℂ^[S.dimA] →ₗᵢ[ℂ] ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[dimKA])
      (VB : ℂ^[S.dimB] →ₗᵢ[ℂ] ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[dimKB])
      (rho_junk : (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]) →L[ℂ] (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB])),
      rho_junk.IsPositive ∧
        LinearMap.trace ℂ (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]) rho_junk.toLinearMap = 1 ∧
        (let W : (ℂ^[S.dimA] ⊗[ℂ] ℂ^[S.dimB]) →L[ℂ]
            (ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[krsDen n (krsIndex hn hx)]) ⊗[ℂ]
              (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]) :=
          (swapMid[krsDen n (krsIndex hn hx), dimKA,
            krsDen n (krsIndex hn hx), dimKB]).toLinearIsometry.toContinuousLinearMap ∘L
              (tpIso VA VB).toContinuousLinearMap
         let rho_tilde : (ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[krsDen n (krsIndex hn hx)]) →L[ℂ]
            (ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[krsDen n (krsIndex hn hx)]) :=
          rankOne ℂ (maxEntangledState (krsDen n (krsIndex hn hx)))
            (maxEntangledState (krsDen n (krsIndex hn hx)))
         W ∘L S.density ∘L W.adjoint = tpL rho_tilde rho_junk ∧
         ∀ (v w : Fin n) (i j : Fin 2),
           W ∘L tpL (S.measA v i) (S.measB w j) ∘L S.density ∘L W.adjoint =
             tpL (tpL (if i = 0 then matrixToCLM (canonicalProjSumMatrices hn hx v)
                 else 1 - matrixToCLM (canonicalProjSumMatrices hn hx v))
               (if j = 0 then matrixToCLM (canonicalProjSumMatrices hn hx w)ᵀ
                 else 1 - matrixToCLM (canonicalProjSumMatrices hn hx w)ᵀ) ∘L rho_tilde)
               rho_junk) :=
  (densityMatrix_selfTests_canonical_form hn hx S hcorr b μ hb hμ_nn htr_sum act hact_iff).imp
    fun dimKA h1 ↦ h1.imp fun dimKB h2 ↦ h2.imp fun VA h3 ↦ h3.imp fun VB h4 ↦
      h4.imp fun rho_junk ⟨hpos, htr, h8, h9⟩ ↦
        ⟨hpos, htr, densityMatrix_selfTests_body_from_can hn hx S dimKA dimKB VA VB rho_junk h8 h9⟩


/-- **Density-matrix self-testing (`§7`, Eq. `(7.1)`, L884–886)**: any density-matrix quantum
strategy realizing `p̃_{n, x}` (`3 ≤ n`, `x ∈ Λ_n`) admits local isometries `VA`, `VB` and a
junk density operator `ρ_junk` satisfying `(VA ⊗ VB)((E_{v,i} ⊗ F_{w,j}) ρ)(VA ⊗ VB)^* =
((P̃_{v,i} ⊗ P̃_{w,j}^T) ρ̃) ⊗ ρ_junk` for all `v, w, i, j`, as well as
`(VA ⊗ VB) ρ (VA ⊗ VB)^* = ρ̃ ⊗ ρ_junk`. -/
theorem densityMatrix_selfTests_canonicalProjSum {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) (S : DensityQuantumStrategy n n 2 2)
    (hcorr : S.correlation = canonicalProjSumCorrelation hn hx) :
    ∃ (dimKA dimKB : ℕ)
      (VA : ℂ^[S.dimA] →ₗᵢ[ℂ] ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[dimKA])
      (VB : ℂ^[S.dimB] →ₗᵢ[ℂ] ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[dimKB])
      (rho_junk : (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]) →L[ℂ] (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB])),
      rho_junk.IsPositive ∧
        LinearMap.trace ℂ (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]) rho_junk.toLinearMap = 1 ∧
        (let W : (ℂ^[S.dimA] ⊗[ℂ] ℂ^[S.dimB]) →L[ℂ]
            (ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[krsDen n (krsIndex hn hx)]) ⊗[ℂ]
              (ℂ^[dimKA] ⊗[ℂ] ℂ^[dimKB]) :=
          (swapMid[krsDen n (krsIndex hn hx), dimKA,
            krsDen n (krsIndex hn hx), dimKB]).toLinearIsometry.toContinuousLinearMap ∘L
              (tpIso VA VB).toContinuousLinearMap
         let rho_tilde : (ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[krsDen n (krsIndex hn hx)]) →L[ℂ]
            (ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[krsDen n (krsIndex hn hx)]) :=
          rankOne ℂ (maxEntangledState (krsDen n (krsIndex hn hx)))
            (maxEntangledState (krsDen n (krsIndex hn hx)))
         W ∘L S.density ∘L W.adjoint = tpL rho_tilde rho_junk ∧
         ∀ (v w : Fin n) (i j : Fin 2),
           W ∘L tpL (S.measA v i) (S.measB w j) ∘L S.density ∘L W.adjoint =
             tpL (tpL (if i = 0 then matrixToCLM (canonicalProjSumMatrices hn hx v)
                 else 1 - matrixToCLM (canonicalProjSumMatrices hn hx v))
               (if j = 0 then matrixToCLM (canonicalProjSumMatrices hn hx w)ᵀ
                 else 1 - matrixToCLM (canonicalProjSumMatrices hn hx w)ᵀ) ∘L rho_tilde)
               rho_junk) := by
  let H_AB := ℂ^[S.dimA] ⊗[ℂ] ℂ^[S.dimB]
  let N := Module.finrank ℂ H_AB
  have hfin : Module.finrank ℂ H_AB = N := rfl
  let hs := S.isPositive_density.isSymmetric
  let b := hs.eigenvectorBasis hfin
  let μ := hs.eigenvalues hfin
  have hb : ∀ k, S.density (b k) = (μ k : ℂ) • b k := hs.apply_eigenvectorBasis hfin
  have htr_sum : ∑ k : Fin N, μ k = 1 := Complex.ofReal_injective <| by
    have ht : LinearMap.trace ℂ H_AB S.density.toLinearMap = ∑ k : Fin N, (μ k : ℂ) := by
      rw [LinearMap.trace_eq_sum_inner _ b]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ⟪b k, S.density (b k)⟫_ℂ = (μ k : ℂ)
      rw [hb k, tp_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal k k,
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, mul_one]
    rw [Complex.ofReal_sum, ← ht, S.trace_density, Complex.ofReal_one]
  exact densityMatrix_selfTests_of_spectral hn hx S hcorr b μ hb
    (S.isPositive_density.toLinearMap.nonneg_eigenvalues hfin) htr_sum
    (Finset.univ.filter fun k ↦ 0 < μ k) (fun k ↦ by simp)

end DensityMatrixSelfTesting

end Papers.arxiv_2103_01729
