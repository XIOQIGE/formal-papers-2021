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

public import PaperLib.Analysis.InnerProductSpace.SchmidtDecomposition.Basic
public import PaperLib.Analysis.OperatorAlgebraClassification.QuantumCorrelations
public import Mathlib.Analysis.InnerProductSpace.Positive

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic

/-!
# Preliminaries, Quantum Strategies, and Synchronous Correlations

This module formalizes the foundational definitions and preliminary results from Sections 2 and 3
of Laura Mančinska, Jitendra Prakash, and Christopher Schafhauser,
*"Constant-sized robust self-tests for states and measurements of unbounded dimension"*
(`arXiv:2103.01729v1`).

## Main declarations

- `Papers.«arxiv-2103.01729».matrixToCLM`, `Papers.«arxiv-2103.01729».clmToMatrix`: standard-basis
  bridge between complex matrices `Matrix (Fin d₁) (Fin d₂) ℂ` and continuous linear maps on
  `EuclideanSpace ℂ`.
- `Papers.«arxiv-2103.01729».IsDensityMatrix`, `Papers.«arxiv-2103.01729».stateTrace`,
  `Papers.«arxiv-2103.01729».stateInner`, `Papers.«arxiv-2103.01729».stateSeminorm`: density
  matrices and their associated state expectation, semi-inner product, and seminorm (`§2`).
- `Papers.«arxiv-2103.01729».schmidt_decomposition_and_uniqueness`: Schmidt decomposition and
  uniqueness of Schmidt coefficients up to permutation (`§2`, Lemma 2.1).
- `Papers.«arxiv-2103.01729».QuantumStrategy`,
  `Papers.«arxiv-2103.01729».QuantumStrategy.correlation`,
  `Papers.«arxiv-2103.01729».QuantumCorrelations`,
  `Papers.«arxiv-2103.01729».convex_quantumCorrelations`: finite-dimensional bipartite quantum
  strategies, induced correlations, marginals, non-signaling identities, and convexity (`§3`,
  Definition 3.1, Remark 3.2).
- `Papers.«arxiv-2103.01729».IsSynchronousCorrelation`,
  `Papers.«arxiv-2103.01729».SynchronousQuantumCorrelations`,
  `Papers.«arxiv-2103.01729».correlationL1Dist`: synchronous quantum correlations and the entrywise
  `ℓ¹` distance (`§3`, Definition 3.4, `(3.6)`).

## Source correspondence

Corresponds to `Self-testing_v17_arxiv_v1.tex`
(`arXiv:2103.01729v1`):
- `§2`, Lemma 2.1 (L134–136): `schmidt_decomposition_and_uniqueness`.
- `§2`, `(2.1)`–`(2.2)` (L148–151):
  `stateSeminorm_reducedDensityLeft`, `stateSeminorm_reducedDensityRight`,
  `stateSeminorm_reducedDensity_definiteness_iff_isFullSchmidtRank`.
- `§2`, `(2.3)`, `(2.4)`, `(2.5)` (L153–158):
  `vec_tensor_eq`, `tensor_maxEntangledState_eq`, `inner_maxEntangledState_tensor_eq`.
- `§3`, Definition 3.1 `(3.2)` (L167–177) & `(3.3)`–`(3.4)` (L183–189):
  `QuantumStrategy`, `QuantumStrategy.correlation`, `QuantumCorrelations`,
  `QuantumStrategy.marginalA`, `QuantumStrategy.marginalB`, `QuantumStrategy.noSignaling_left`,
  `QuantumStrategy.noSignaling_right`.
- `§3`, Remark 3.2 (L191–193): `convex_quantumCorrelations`.
- `§3`, Definition 3.4 (L205–207) & `(3.6)` (L211–213):
  `IsSynchronousCorrelation`, `SynchronousQuantumCorrelations`, `correlationL1Dist`.
-/

public noncomputable section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius
open scoped TensorProduct

namespace Papers.arxiv_2103_01729
open InnerProductSpace

local notation "ℂ^[" d "]" => EuclideanSpace ℂ (Fin d)
local notation "idCLM[" d "]" => (1 : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
local notation "Mat[" d₁ ", " d₂ "]" => Matrix (Fin d₁) (Fin d₂) ℂ
local notation "Corr[" nA ", " nB ", " kA ", " kB "]" =>
  CStarAlgebra.BipartiteCorrelation (Fin nA) (Fin nB) (Fin kA) (Fin kB)
local notation "tpL" => TensorProduct.mapL
local notation "tpIso" => TensorProduct.mapIsometry
local notation "swapMid[" dA ", " kA ", " dB ", " kB "]" =>
  tensorSwapMid ℂ^[dA] ℂ^[kA] ℂ^[dB] ℂ^[kB]

section OperatorHelpers
private theorem isPositive_one_sub_of_sum_eq_one {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype ι] {E : ι → H →L[ℂ] H} (hpos : ∀ i, (E i).IsPositive)
    (hsum : ∑ i, E i = 1) (i : ι) : (1 - E i).IsPositive := by
  classical
  have hsub : (1 : H →L[ℂ] H) - E i = ∑ j ∈ Finset.univ.erase i, E j := by
    rw [← hsum, ← Finset.add_sum_erase Finset.univ E (Finset.mem_univ i), add_sub_cancel_left]
  exact hsub ▸ ContinuousLinearMap.isPositive_sum _ fun j _ ↦ hpos j
/-- Spectral expansion of `Re ⟪x, T x⟫` and `‖T x‖²` in an eigenbasis. -/
theorem orthonormalBasis_diagonal_re_and_norm_sq {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : OrthonormalBasis ι ℂ H) (μ : ι → ℝ) (T : H →L[ℂ] H)
    (hT : ∀ k, T (b k) = (μ k : ℂ) • b k) (x : H) :
    (⟪x, T x⟫_ℂ).re = (∑ k, μ k * ‖b.repr x k‖ ^ 2) ∧
      ‖T x‖ ^ 2 = ∑ k, μ k ^ 2 * ‖b.repr x k‖ ^ 2 := by
  classical
  have hTx : T x = ∑ m, (b.repr x m * (μ m : ℂ)) • b m := by
    conv_lhs => rw [← b.sum_repr' x]
    simp only [map_sum, map_smul, hT, smul_smul, ← b.repr_apply_apply]
  have hrepr : ∀ k, b.repr (T x) k = (μ k : ℂ) * b.repr x k := fun k ↦ by
    rw [b.repr_apply_apply, hTx, inner_sum (𝕜 := ℂ)]
    simp_rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal k]; simp [mul_comm]
  refine ⟨?_, ?_⟩
  · rw [← b.repr.inner_map_map x (T x), PiLp.inner_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [hrepr k, RCLike.inner_apply, mul_assoc, mul_comm (b.repr x k), RCLike.conj_mul,
        Complex.re_ofReal_mul]; norm_cast
  · rw [← b.repr.norm_map (T x), EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [hrepr k, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
private theorem eigenvalues_mem_unit_interval {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {T : H →L[ℂ] H} (hT0 : T.IsPositive)
    (hT1 : (1 - T).IsPositive) (k : Fin (Module.finrank ℂ H)) :
    0 ≤ hT0.isSymmetric.eigenvalues rfl k ∧ hT0.isSymmetric.eigenvalues rfl k ≤ 1 := by
  let b := hT0.isSymmetric.eigenvectorBasis rfl
  have hbk : ⟪b k, b k⟫_ℂ = 1 := (orthonormal_iff_ite.mp b.orthonormal k k).trans (by simp)
  have h0 := hT0.re_inner_nonneg_right (b k); have h1 := hT1.re_inner_nonneg_right (b k)
  have ha : T (b k) = (hT0.isSymmetric.eigenvalues rfl k : ℂ) • b k :=
    hT0.isSymmetric.apply_eigenvectorBasis rfl k
  rw [ha, inner_smul_right, hbk, mul_one] at h0
  rw [sub_apply, one_apply_eq_self, inner_sub_right, ha, inner_smul_right, hbk, mul_one] at h1
  exact ⟨by simpa using h0, by simpa [sub_nonneg] using h1⟩
private theorem opNorm_le_one_of_isPositive_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {T : H →L[ℂ] H}
    (hT0 : T.IsPositive) (hT1 : (1 - T).IsPositive) : ‖T‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]; let b := hT0.isSymmetric.eigenvectorBasis rfl
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [(orthonormalBasis_diagonal_re_and_norm_sq b _ T
      (fun k ↦ hT0.isSymmetric.apply_eigenvectorBasis rfl k) x).2, ← b.repr.norm_map x,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_left (sq_nonneg _) ?_
  obtain ⟨hk0, hk1⟩ := eigenvalues_mem_unit_interval hT0 hT1 k
  change hT0.isSymmetric.eigenvalues rfl k ^ 2 ≤ 1; nlinarith
/-- Positivity and squared-norm bound for `T ⊗ U` when `0 ≤ T ≤ 1` and `0 ≤ U ≤ 1`. -/
theorem tensorL_isPositive_estimates {HA HB : Type*} [NormedAddCommGroup HA]
    [InnerProductSpace ℂ HA] [FiniteDimensional ℂ HA] [NormedAddCommGroup HB]
    [InnerProductSpace ℂ HB] [FiniteDimensional ℂ HB] {T : HA →L[ℂ] HA} {U : HB →L[ℂ] HB}
    (hT0 : T.IsPositive) (hT1 : (1 - T).IsPositive) (hU0 : U.IsPositive) (hU1 : (1 - U).IsPositive)
    (ψ : HA ⊗[ℂ] HB) :
    0 ≤ (⟪ψ, tpL T U ψ⟫_ℂ).re ∧ ‖tpL T U ψ‖ ^ 2 ≤ (⟪ψ, tpL T U ψ⟫_ℂ).re := by
  let bA := hT0.isSymmetric.eigenvectorBasis rfl; let μA := hT0.isSymmetric.eigenvalues rfl
  let bB := hU0.isSymmetric.eigenvectorBasis rfl; let μB := hU0.isSymmetric.eigenvalues rfl
  let b := bA.tensorProduct bB; let ν := fun p : _ × _ ↦ μA p.1 * μB p.2
  have hTU_b : ∀ p, tpL T U (b p) = (ν p : ℂ) • b p := fun ⟨k, l⟩ ↦ by
    have hTb : T (bA k) = (μA k : ℂ) • bA k := hT0.isSymmetric.apply_eigenvectorBasis rfl k
    have hUb : U (bB l) = (μB l : ℂ) • bB l := hU0.isSymmetric.apply_eigenvectorBasis rfl l
    rw [OrthonormalBasis.tensorProduct_apply, TensorProduct.mapL_tmul, hTb, hUb,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, mul_comm (μB l : ℂ),
      ← Complex.ofReal_mul, ← TensorProduct.smul_tmul', ← OrthonormalBasis.tensorProduct_apply]
  obtain ⟨hre, hsq⟩ := orthonormalBasis_diagonal_re_and_norm_sq b ν _ hTU_b ψ
  have hν : ∀ p, 0 ≤ ν p ∧ ν p ≤ 1 := fun p ↦ by
    obtain ⟨hA0, hA1⟩ := eigenvalues_mem_unit_interval hT0 hT1 p.1
    obtain ⟨hB0, hB1⟩ := eigenvalues_mem_unit_interval hU0 hU1 p.2
    exact ⟨mul_nonneg hA0 hB0, by nlinarith⟩
  rw [hre, hsq]; exact ⟨Finset.sum_nonneg fun p _ ↦ mul_nonneg (hν p).1 (sq_nonneg _),
    Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right
      (by nlinarith [(hν p).1, (hν p).2]) (sq_nonneg _)⟩
/-- Operator-norm bound `‖X ⊗ 1‖ ≤ ‖X‖` on Hilbert tensor products. -/
theorem norm_tensorL_one_right_le {HA HB : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] (X : HA →L[ℂ] HA) :
    ‖tpL X (1 : HB →L[ℂ] HB)‖ ≤ ‖X‖ :=
  (TensorProduct.norm_mapL_le X (1 : HB →L[ℂ] HB)).trans <| (mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp) (norm_nonneg X)).trans
    (mul_one ‖X‖).le
/-- Operator-norm bound `‖1 ⊗ Y‖ ≤ ‖Y‖` on Hilbert tensor products. -/
theorem norm_tensorL_one_left_le {HA HB : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] (Y : HB →L[ℂ] HB) :
    ‖tpL (1 : HA →L[ℂ] HA) Y‖ ≤ ‖Y‖ :=
  (TensorProduct.norm_mapL_le (1 : HA →L[ℂ] HA) Y).trans <| (mul_le_mul_of_nonneg_right
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp) (norm_nonneg Y)).trans
    (one_mul ‖Y‖).le
private theorem mapL_sum_left {ι HA HB : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] (s : Finset ι) (A : ι → HA →L[ℂ] HA)
    (B : HB →L[ℂ] HB) : tpL (∑ i ∈ s, A i) B = ∑ i ∈ s, tpL (A i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert i s hi ih => simp [Finset.sum_insert hi, TensorProduct.mapL_add_left, ih]
private theorem mapL_sum_right {ι HA HB : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] (s : Finset ι) (A : HA →L[ℂ] HA)
    (B : ι → HB →L[ℂ] HB) : tpL A (∑ j ∈ s, B j) = ∑ j ∈ s, tpL A (B j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert j s hj ih =>
    simp [Finset.sum_insert hj, TensorProduct.mapL_add_right, ih]
end OperatorHelpers

section MatrixCLMBridge
variable {d d₁ d₂ d₃ : ℕ}
/-- Continuous linear operator on `EuclideanSpace ℂ` associated with a complex matrix `M`. -/
def matrixToCLM (M : Mat[d₁, d₂]) : ℂ^[d₂] →L[ℂ] ℂ^[d₁] := M.toEuclideanLin.toContinuousLinearMap
/-- Complex matrix in the standard basis associated with a continuous linear operator `T`. -/
def clmToMatrix (T : ℂ^[d₂] →L[ℂ] ℂ^[d₁]) : Mat[d₁, d₂] := Matrix.toEuclideanLin.symm T.toLinearMap
theorem matrixToCLM_def (M : Mat[d₁, d₂]) :
    matrixToCLM M = M.toEuclideanLin.toContinuousLinearMap := by rfl
theorem clmToMatrix_def (T : ℂ^[d₂] →L[ℂ] ℂ^[d₁]) :
    clmToMatrix T = Matrix.toEuclideanLin.symm T.toLinearMap := by rfl
@[simp] theorem clmToMatrix_matrixToCLM (M : Mat[d₁, d₂]) : clmToMatrix (matrixToCLM M) = M := by
  simp [clmToMatrix_def, matrixToCLM_def]
@[simp] theorem matrixToCLM_clmToMatrix (T : ℂ^[d₂] →L[ℂ] ℂ^[d₁]) :
    matrixToCLM (clmToMatrix T) = T := by ext x i; simp [matrixToCLM_def, clmToMatrix_def]
@[simp] theorem matrixToCLM_zero : matrixToCLM (0 : Mat[d₁, d₂]) = 0 := by
  ext x i; simp [matrixToCLM_def]
@[simp] theorem clmToMatrix_zero : clmToMatrix (0 : ℂ^[d₂] →L[ℂ] ℂ^[d₁]) = 0 := by
  rw [← matrixToCLM_zero, clmToMatrix_matrixToCLM]
@[simp] theorem matrixToCLM_one (d : ℕ) : matrixToCLM (1 : Mat[d, d]) = 1 := by
  ext x i; simp [matrixToCLM_def]
@[simp] theorem clmToMatrix_one (d : ℕ) : clmToMatrix idCLM[d] = 1 := by
  rw [← matrixToCLM_one d, clmToMatrix_matrixToCLM]
@[simp] theorem matrixToCLM_sub (A B : Mat[d₁, d₂]) :
    matrixToCLM (A - B) = matrixToCLM A - matrixToCLM B := by ext x i; simp [matrixToCLM_def]
@[simp] theorem clmToMatrix_sub (S T : ℂ^[d₂] →L[ℂ] ℂ^[d₁]) :
    clmToMatrix (S - T) = clmToMatrix S - clmToMatrix T := by simp [clmToMatrix_def]
@[simp] theorem matrixToCLM_mul (A : Mat[d₁, d₂]) (B : Mat[d₂, d₃]) :
    matrixToCLM (A * B) = (matrixToCLM A).comp (matrixToCLM B) := by
  ext x i; simp [matrixToCLM_def, Matrix.toEuclideanLin]
@[simp] theorem clmToMatrix_comp (S : ℂ^[d₂] →L[ℂ] ℂ^[d₁]) (T : ℂ^[d₃] →L[ℂ] ℂ^[d₂]) :
    clmToMatrix (S.comp T) = clmToMatrix S * clmToMatrix T := by
  conv_lhs => rw [← matrixToCLM_clmToMatrix S, ← matrixToCLM_clmToMatrix T, ← matrixToCLM_mul]
  rw [clmToMatrix_matrixToCLM]
@[simp] theorem clmToMatrix_mul (S T : ℂ^[d] →L[ℂ] ℂ^[d]) :
    clmToMatrix (S * T) = clmToMatrix S * clmToMatrix T := clmToMatrix_comp S T
@[simp] theorem clmToMatrix_pow (S : ℂ^[d] →L[ℂ] ℂ^[d]) (m : ℕ) :
    clmToMatrix (S ^ m) = clmToMatrix S ^ m := by
  induction m with | zero => simp | succ m ih => rw [pow_succ, pow_succ, clmToMatrix_mul, ih]
@[simp] theorem matrixToCLM_conjTranspose (M : Mat[d₁, d₂]) :
    matrixToCLM Mᴴ = (matrixToCLM M).adjoint := by
  apply ContinuousLinearMap.ext; intro x; apply ext_inner_left ℂ; intro y
  rw [ContinuousLinearMap.adjoint_inner_right, matrixToCLM_def, matrixToCLM_def]
  simp only [LinearMap.coe_toContinuousLinearMap', PiLp.inner_apply, RCLike.inner_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, map_sum, map_mul, starRingEnd_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp] theorem clmToMatrix_adjoint (T : ℂ^[d₂] →L[ℂ] ℂ^[d₁]) :
    clmToMatrix T.adjoint = (clmToMatrix T)ᴴ := by
  conv_lhs => rw [← matrixToCLM_clmToMatrix T, ← matrixToCLM_conjTranspose]
  rw [clmToMatrix_matrixToCLM]
end MatrixCLMBridge

section Preliminaries
variable {d dA dB : ℕ}
/-- A `d × d` complex matrix `ρ` is a density matrix if `ρ.PosSemidef ∧ ρ.trace = 1`. -/
def IsDensityMatrix (ρ : Mat[d, d]) : Prop := ρ.PosSemidef ∧ ρ.trace = 1
theorem isDensityMatrix_def (ρ : Mat[d, d]) :
    IsDensityMatrix ρ = (ρ.PosSemidef ∧ ρ.trace = 1) := by rfl
@[simp, grind =] theorem isDensityMatrix_iff {ρ : Mat[d, d]} :
    IsDensityMatrix ρ ↔ ρ.PosSemidef ∧ ρ.trace = 1 := by exact Iff.rfl
theorem IsDensityMatrix.pos {ρ : Mat[d, d]} (hρ : IsDensityMatrix ρ) : 0 < d := by
  by_contra hd; rw [not_lt, Nat.le_zero] at hd; subst hd
  exact zero_ne_one ((by simp [Matrix.trace] : ρ.trace = 0).symm.trans hρ.2)
theorem isDensityMatrix_reducedDensityLeft {ψ : ℂ^[dA] ⊗[ℂ] ℂ^[dB]} (hψ : ‖ψ‖ = 1) :
    IsDensityMatrix (reducedDensityLeft ψ) :=
  ⟨posSemidef_reducedDensityLeft ψ, by rw [trace_reducedDensityLeft, hψ]; norm_num⟩
theorem isDensityMatrix_reducedDensityRight {ψ : ℂ^[dA] ⊗[ℂ] ℂ^[dB]} (hψ : ‖ψ‖ = 1) :
    IsDensityMatrix (reducedDensityRight ψ) :=
  ⟨posSemidef_reducedDensityRight ψ, by rw [trace_reducedDensityRight, hψ]; norm_num⟩
/-- State expectation `tr_ρ(X) = tr(X ρ)`. -/
def stateTrace (ρ X : Mat[d, d]) : ℂ := (X * ρ).trace
/-- State semi-inner product `⟪X, Y⟫_ρ = tr(Yᴴ X ρ)` (linear in `X`, conjugate-linear in `Y`). -/
def stateInner (ρ X Y : Mat[d, d]) : ℂ := (Yᴴ * X * ρ).trace
/-- State seminorm `‖X‖_ρ = √(Re tr(Xᴴ X ρ))` induced by `ρ`. -/
def stateSeminorm (ρ X : Mat[d, d]) : ℝ := Real.sqrt ((Xᴴ * X * ρ).trace).re
theorem stateTrace_def (ρ X : Mat[d, d]) : stateTrace ρ X = (X * ρ).trace := by rfl
theorem stateInner_def (ρ X Y : Mat[d, d]) : stateInner ρ X Y = (Yᴴ * X * ρ).trace := by rfl
theorem stateSeminorm_def (ρ X : Mat[d, d]) :
    stateSeminorm ρ X = Real.sqrt ((Xᴴ * X * ρ).trace).re := by rfl
@[simp] theorem stateTrace_zero (ρ : Mat[d, d]) : stateTrace ρ 0 = 0 := by simp [stateTrace_def]
theorem stateTrace_one {ρ : Mat[d, d]} (hρ : IsDensityMatrix ρ) : stateTrace ρ 1 = 1 := by
  simp [stateTrace_def, hρ.2]
theorem stateTrace_sub (ρ X Y : Mat[d, d]) :
    stateTrace ρ (X - Y) = stateTrace ρ X - stateTrace ρ Y := by
  simp [stateTrace_def, Matrix.sub_mul]
private theorem exists_mul_conjTranspose_of_posSemidef {ρ : Mat[d, d]} (hρ : ρ.PosSemidef) :
    ∃ C : Mat[d, d], ρ = C * Cᴴ := by
  let U : Mat[d, d] := hρ.1.eigenvectorUnitary
  let D : Mat[d, d] := Matrix.diagonal fun i ↦ (Real.sqrt (hρ.1.eigenvalues i) : ℂ)
  have hDH : Dᴴ = D := by rw [Matrix.diagonal_conjTranspose]; congr 1; ext i; simp
  have hDD : D * D = Matrix.diagonal (RCLike.ofReal ∘ hρ.1.eigenvalues) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    exact_mod_cast Real.mul_self_sqrt (hρ.eigenvalues_nonneg i)
  refine ⟨U * D, ?_⟩; rw [hρ.1.spectral_theorem, Unitary.conjStarAlgAut_apply, ← hDD,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, hDH]; simp only [U, Matrix.mul_assoc]
private def psdFactor {ρ : Mat[d, d]} (hρ : ρ.PosSemidef) : Mat[d, d] :=
  (exists_mul_conjTranspose_of_posSemidef hρ).choose
private theorem psdFactor_spec {ρ : Mat[d, d]} (hρ : ρ.PosSemidef) :
    ρ = psdFactor hρ * (psdFactor hρ)ᴴ := (exists_mul_conjTranspose_of_posSemidef hρ).choose_spec
private theorem stateInner_eq_frobenius {ρ : Mat[d, d]} (hρ : ρ.PosSemidef) (X Y : Mat[d, d]) :
    stateInner ρ X Y = ⟪Y * psdFactor hρ, X * psdFactor hρ⟫_ℂ := by
  have h1 : stateInner ρ X Y = (Yᴴ * X * (psdFactor hρ * (psdFactor hρ)ᴴ)).trace :=
    congrArg (fun M ↦ (Yᴴ * X * M).trace) (psdFactor_spec hρ)
  rw [h1, Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul]
  change (Yᴴ * X * (psdFactor hρ * (psdFactor hρ)ᴴ)).trace =
    ((psdFactor hρ)ᴴ * Yᴴ * (X * psdFactor hρ)).trace
  simp only [← Matrix.mul_assoc]; rw [Matrix.trace_mul_comm _ (psdFactor hρ)ᴴ]
  simp only [Matrix.mul_assoc]
private theorem stateSeminorm_eq_frobenius {ρ : Mat[d, d]} (hρ : ρ.PosSemidef) (X : Mat[d, d]) :
    stateSeminorm ρ X = ‖X * psdFactor hρ‖ := by
  have h := stateInner_eq_frobenius hρ X X
  rw [stateInner_def, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow] at h; rw [stateSeminorm_def, h, Complex.ofReal_re,
      Real.sqrt_sq (norm_nonneg _)]
theorem stateSeminorm_nonneg (ρ X : Mat[d, d]) : 0 ≤ stateSeminorm ρ X := Real.sqrt_nonneg _
@[simp] theorem stateSeminorm_zero (ρ : Mat[d, d]) : stateSeminorm ρ 0 = 0 := by
  simp [stateSeminorm_def]
theorem stateSeminorm_sq {ρ : Mat[d, d]} (hρ : ρ.PosSemidef) (X : Mat[d, d]) :
    stateSeminorm ρ X ^ 2 = ((Xᴴ * X * ρ).trace).re := by
  have h := stateInner_eq_frobenius hρ X X
  rw [stateInner_def, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow] at h; rw [stateSeminorm_eq_frobenius hρ, h, Complex.ofReal_re]
theorem stateInner_self_eq_sq {ρ : Mat[d, d]} (hρ : ρ.PosSemidef) (X : Mat[d, d]) :
    stateInner ρ X X = (stateSeminorm ρ X ^ 2 : ℂ) := by
  rw [stateInner_eq_frobenius hρ, stateSeminorm_eq_frobenius hρ, inner_self_eq_norm_sq_to_K]; rfl
theorem norm_stateInner_le {ρ : Mat[d, d]} (hρ : ρ.PosSemidef) (X Y : Mat[d, d]) :
    ‖stateInner ρ X Y‖ ≤ stateSeminorm ρ X * stateSeminorm ρ Y := by
  rw [stateInner_eq_frobenius hρ, stateSeminorm_eq_frobenius hρ, stateSeminorm_eq_frobenius hρ,
    mul_comm]; exact norm_inner_le_norm _ _
theorem stateSeminorm_smul {ρ : Mat[d, d]} (hρ : ρ.PosSemidef) (c : ℂ) (X : Mat[d, d]) :
    stateSeminorm ρ (c • X) = ‖c‖ * stateSeminorm ρ X := by
  rw [stateSeminorm_eq_frobenius hρ, stateSeminorm_eq_frobenius hρ, Matrix.smul_mul, norm_smul]
@[simp] theorem stateSeminorm_neg (ρ X : Mat[d, d]) : stateSeminorm ρ (-X) = stateSeminorm ρ X := by
  simp [stateSeminorm_def]
theorem stateSeminorm_sub_comm (ρ X Y : Mat[d, d]) :
    stateSeminorm ρ (X - Y) = stateSeminorm ρ (Y - X) := by rw [← stateSeminorm_neg, neg_sub]
theorem stateSeminorm_add_le {ρ : Mat[d, d]} (hρ : ρ.PosSemidef) (X Y : Mat[d, d]) :
    stateSeminorm ρ (X + Y) ≤ stateSeminorm ρ X + stateSeminorm ρ Y := by
  rw [stateSeminorm_eq_frobenius hρ, stateSeminorm_eq_frobenius hρ, stateSeminorm_eq_frobenius hρ,
    Matrix.add_mul]; exact norm_add_le _ _
theorem stateSeminorm_sub_le {ρ : Mat[d, d]} (hρ : ρ.PosSemidef) (X Y Z : Mat[d, d]) :
    stateSeminorm ρ (X - Z) ≤ stateSeminorm ρ (X - Y) + stateSeminorm ρ (Y - Z) := by
  simpa [sub_add_sub_cancel] using stateSeminorm_add_le hρ (X - Y) (Y - Z)
theorem stateSeminorm_finset_sum_le {ι : Type*} {ρ : Mat[d, d]} (hρ : ρ.PosSemidef)
    (s : Finset ι) (f : ι → Mat[d, d]) :
    stateSeminorm ρ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, stateSeminorm ρ (f i) := by
  simp_rw [stateSeminorm_eq_frobenius hρ]; rw [Matrix.sum_mul]
  exact norm_sum_le s fun i ↦ f i * psdFactor hρ
theorem stateSeminorm_unitary_mul (ρ U X : Mat[d, d]) (hU : Uᴴ * U = 1) :
    stateSeminorm ρ (U * X) = stateSeminorm ρ X := by
  rw [stateSeminorm_def, stateSeminorm_def, Matrix.conjTranspose_mul,
    show Xᴴ * Uᴴ * (U * X) = Xᴴ * X by rw [Matrix.mul_assoc Xᴴ Uᴴ, ← Matrix.mul_assoc Uᴴ U X, hU,
      Matrix.one_mul]]
theorem stateSeminorm_le_opNorm {ρ : Mat[d, d]} (hρ : IsDensityMatrix ρ) (X : Mat[d, d]) :
    stateSeminorm ρ X ≤ ‖matrixToCLM X‖ := by
  let C := psdFactor hρ.1; rw [stateSeminorm_eq_frobenius hρ.1, ← (opVec d d).norm_map (X * C)]
  have h1 : opVec d d (X * C) = tpL (matrixToCLM X) idCLM[d] (opVec d d C) := by
    rw [← matrixToCLM_one d, matrixToCLM_def, matrixToCLM_def, tensorL_opVec]; simp
  have hC_norm : ‖opVec d d C‖ = 1 := by
    have htr := (psdFactor_spec hρ.1 ▸ hρ.2 : (C * Cᴴ).trace = 1)
    rw [Matrix.trace_mul_comm, ← inner_opVec d d C C] at htr
    have hsq : ‖opVec d d C‖ ^ 2 = 1 := by rw [norm_sq_eq_re_inner (𝕜 := ℂ), htr]; rfl
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (opVec d d C)])
  rw [h1]; exact ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (norm_tensorL_one_right_le (matrixToCLM X)) hC_norm.le
      (norm_nonneg _) (norm_nonneg _))).trans (mul_one _).le
/-- The state seminorm `stateSeminorm ρ` is non-degenerate if and only if `ρ` is invertible. -/
theorem stateSeminorm_eq_zero_imp_eq_zero_iff_isUnit {ρ : Mat[d, d]} (hρ : ρ.PosSemidef) :
    (∀ X : Mat[d, d], stateSeminorm ρ X = 0 → X = 0) ↔ IsUnit ρ := by
  let C := psdFactor hρ; have hC : ρ = C * Cᴴ := psdFactor_spec hρ
  simp_rw [stateSeminorm_eq_frobenius hρ, norm_eq_zero]; refine ⟨fun hdef ↦ ?_, fun hu X hXC ↦ ?_⟩
  · have hC_unit : IsUnit C := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
      obtain ⟨v, hv_ne, hv0⟩ :=
        (Matrix.exists_mulVec_eq_zero_iff (M := Cᵀ)).mpr (by rw [Matrix.det_transpose, hdet])
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne; let X : Mat[d, d] := Matrix.of fun _ j ↦ v j
      have hXC : X * C = 0 := by
        ext i k; have hk := congrFun hv0 k
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hk
        simp only [X, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
        simp_rw [mul_comm (v _)]; exact hk
      exact hi₀ (by simpa [X] using congrArg (fun M : Mat[d, d] ↦ M i₀ i₀) (hdef X hXC))
    rw [hC]; exact hC_unit.mul <| (Matrix.isUnit_iff_isUnit_det Cᴴ).mpr <| by
      rw [Matrix.det_conjTranspose]; exact ((Matrix.isUnit_iff_isUnit_det C).mp hC_unit).star
  · have hdet : IsUnit ρ.det := (Matrix.isUnit_iff_isUnit_det ρ).mp hu
    have hXρ : X * ρ = 0 := by rw [hC, ← Matrix.mul_assoc, hXC, Matrix.zero_mul]
    rw [← Matrix.mul_one X, ← Matrix.mul_nonsing_inv ρ hdet, ← Matrix.mul_assoc, hXρ,
      Matrix.zero_mul]
theorem stateTrace_reducedDensityLeft (ψ : ℂ^[dA] ⊗[ℂ] ℂ^[dB]) (X : Mat[dA, dA]) :
    stateTrace (reducedDensityLeft ψ) X = ⟪ψ, tpL (matrixToCLM X) idCLM[dB] ψ⟫_ℂ := by
  have h := trace_mul_reducedDensityLeft (1 : Mat[dA, dA]) X ψ
  rw [Matrix.conjTranspose_one, Matrix.one_mul,
    show (1 : Mat[dA, dA]).toEuclideanLin = LinearMap.id by simp [Matrix.toEuclideanLin],
    TensorProduct.map_id, LinearMap.id_apply] at h
  rw [stateTrace_def, h, TensorProduct.mapL_apply]; rfl
theorem stateTrace_reducedDensityRight (ψ : ℂ^[dA] ⊗[ℂ] ℂ^[dB]) (Y : Mat[dB, dB]) :
    stateTrace (reducedDensityRight ψ) Y = ⟪ψ, tpL idCLM[dA] (matrixToCLM Y) ψ⟫_ℂ := by
  have h := trace_mul_reducedDensityRight (1 : Mat[dB, dB]) Y ψ
  rw [Matrix.conjTranspose_one, Matrix.one_mul,
    show (1 : Mat[dB, dB]).toEuclideanLin = LinearMap.id by simp [Matrix.toEuclideanLin],
    TensorProduct.map_id, LinearMap.id_apply] at h
  rw [stateTrace_def, h, TensorProduct.mapL_apply]; rfl
/-- Partial-trace seminorm identity `‖X‖_{ρ_A} = ‖(X ⊗ I_{dB}) ψ‖` on Alice's factor. -/
theorem stateSeminorm_reducedDensityLeft (ψ : ℂ^[dA] ⊗[ℂ] ℂ^[dB]) (X : Mat[dA, dA]) :
    stateSeminorm (reducedDensityLeft ψ) X = ‖tpL (matrixToCLM X) idCLM[dB] ψ‖ := by
  rw [stateSeminorm_def, re_trace_conjTranspose_mul_self_mul_reducedDensityLeft,
    Real.sqrt_sq (norm_nonneg _), TensorProduct.mapL_apply]; rfl
theorem stateSeminorm_reducedDensityLeft_clm (ψ : ℂ^[dA] ⊗[ℂ] ℂ^[dB]) (X : ℂ^[dA] →L[ℂ] ℂ^[dA]) :
    stateSeminorm (reducedDensityLeft ψ) (clmToMatrix X) = ‖tpL X idCLM[dB] ψ‖ := by
  rw [stateSeminorm_reducedDensityLeft, matrixToCLM_clmToMatrix]
/-- Partial-trace seminorm identity `‖Y‖_{ρ_B} = ‖(I_{dA} ⊗ Y) ψ‖` on Bob's factor. -/
theorem stateSeminorm_reducedDensityRight (ψ : ℂ^[dA] ⊗[ℂ] ℂ^[dB]) (Y : Mat[dB, dB]) :
    stateSeminorm (reducedDensityRight ψ) Y = ‖tpL idCLM[dA] (matrixToCLM Y) ψ‖ := by
  rw [stateSeminorm_def, re_trace_conjTranspose_mul_self_mul_reducedDensityRight,
    Real.sqrt_sq (norm_nonneg _), TensorProduct.mapL_apply]; rfl
theorem stateSeminorm_reducedDensityRight_clm (ψ : ℂ^[dA] ⊗[ℂ] ℂ^[dB]) (Y : ℂ^[dB] →L[ℂ] ℂ^[dB]) :
    stateSeminorm (reducedDensityRight ψ) (clmToMatrix Y) = ‖tpL idCLM[dA] Y ψ‖ := by
  rw [stateSeminorm_reducedDensityRight, matrixToCLM_clmToMatrix]
/-- Both reduced-density seminorms are norms if and only if `ψ` has full Schmidt rank. -/
theorem stateSeminorm_reducedDensity_definiteness_iff_isFullSchmidtRank (ψ : ℂ^[dA] ⊗[ℂ] ℂ^[dB]) :
    ((∀ X, stateSeminorm (reducedDensityLeft ψ) X = 0 → X = 0) ∧
      (∀ Y, stateSeminorm (reducedDensityRight ψ) Y = 0 → Y = 0)) ↔ IsFullSchmidtRank ψ := by
  rw [stateSeminorm_eq_zero_imp_eq_zero_iff_isUnit (posSemidef_reducedDensityLeft ψ),
    stateSeminorm_eq_zero_imp_eq_zero_iff_isUnit (posSemidef_reducedDensityRight ψ),
    ← isFullSchmidtRank_iff_isUnit_reducedDensityLeft_and_right]
/-- Existence of a Schmidt decomposition of any bipartite vector `ψ ∈ ℂ^{dA} ⊗ ℂ^{dB}` and
uniqueness of the strictly positive Schmidt coefficients up to permutation. -/
theorem schmidt_decomposition_and_uniqueness (ψ : ℂ^[dA] ⊗[ℂ] ℂ^[dB]) :
    (∃ (r : ℕ), r ≤ min dA dB ∧ ∃ (ξ : Fin r → ℂ^[dA]) (η : Fin r → ℂ^[dB]) (α : Fin r → ℝ),
      Orthonormal ℂ ξ ∧ Orthonormal ℂ η ∧ (∀ l, 0 < α l) ∧
      ψ = ∑ l : Fin r, (α l : ℂ) • (ξ l ⊗ₜ[ℂ] η l)) ∧
    ∀ {r₁ r₂ : ℕ} {ξ₁ : Fin r₁ → ℂ^[dA]} {η₁ : Fin r₁ → ℂ^[dB]} {α₁ : Fin r₁ → ℝ}
      {ξ₂ : Fin r₂ → ℂ^[dA]} {η₂ : Fin r₂ → ℂ^[dB]} {α₂ : Fin r₂ → ℝ},
      Orthonormal ℂ ξ₁ → Orthonormal ℂ η₁ → (∀ l, 0 < α₁ l) →
      ψ = ∑ l : Fin r₁, (α₁ l : ℂ) • (ξ₁ l ⊗ₜ[ℂ] η₁ l) →
      Orthonormal ℂ ξ₂ → Orthonormal ℂ η₂ → (∀ m, 0 < α₂ m) →
      ψ = ∑ m : Fin r₂, (α₂ m : ℂ) • (ξ₂ m ⊗ₜ[ℂ] η₂ m) →
      ∃ σ : Fin r₁ ≃ Fin r₂, ∀ l, α₂ (σ l) = α₁ l :=
  ⟨exists_schmidt_decomposition ψ, fun hξ₁ hη₁ hα₁ hψ₁ hξ₂ hη₂ hα₂ hψ₂ ↦
    schmidt_coefficients_unique hξ₁ hη₁ hα₁ hψ₁ hξ₂ hη₂ hα₂ hψ₂⟩
/-- Operator-vector identity `(X ⊗ Y) vec(D) = vec(X D Yᵀ)`. -/
theorem vec_tensor_eq {dA' dB' : ℕ} (X : Mat[dA', dA]) (Y : Mat[dB', dB]) (D : Mat[dA, dB]) :
    tpL (matrixToCLM X) (matrixToCLM Y) (opVec dA dB D) = opVec dA' dB' (X * D * Yᵀ) :=
  tensorL_opVec X Y D
/-- Action `(X ⊗ Y) φ_d = (1 / √d) vec(X Yᵀ)` on the canonical maximally entangled state. -/
theorem tensor_maxEntangledState_eq (X Y : Mat[d, d]) :
    tpL (matrixToCLM X) (matrixToCLM Y) (maxEntangledState d) =
      (1 / (Real.sqrt d : ℂ)) • opVec d d (X * Yᵀ) := tensorL_apply_maxEntangledState X Y
/-- Expectation `⟪φ_d, (X ⊗ Y) φ_d⟫ = (1 / d) tr(X Yᵀ)` on the maximally entangled state. -/
theorem inner_maxEntangledState_tensor_eq (hd : 0 < d) (X Y : Mat[d, d]) :
    ⟪maxEntangledState d, tpL (matrixToCLM X) (matrixToCLM Y) (maxEntangledState d)⟫_ℂ =
      (1 / (d : ℂ)) * (X * Yᵀ).trace := inner_maxEntangledState_tensorL hd X Y
end Preliminaries

section QuantumStrategies
/-- Finite-dimensional bipartite quantum strategy with `nA`, `nB` inputs and `kA`, `kB` outputs. -/
structure QuantumStrategy (nA nB kA kB : ℕ) where
  /-- Local Hilbert-space dimension for Alice. -/
  dimA : ℕ
  /-- Local Hilbert-space dimension for Bob. -/
  dimB : ℕ
  /-- Shared bipartite unit vector `ψ ∈ ℂ^{dimA} ⊗ ℂ^{dimB}`. -/
  state : ℂ^[dimA] ⊗[ℂ] ℂ^[dimB]
  /-- Normalization `‖ψ‖ = 1` of the shared quantum state. -/
  norm_state : ‖state‖ = 1
  /-- Alice's POVM operators `E_{v, i}` on `ℂ^{dimA}`. -/
  measA : Fin nA → Fin kA → (ℂ^[dimA] →L[ℂ] ℂ^[dimA])
  /-- Bob's POVM operators `F_{w, j}` on `ℂ^{dimB}`. -/
  measB : Fin nB → Fin kB → (ℂ^[dimB] →L[ℂ] ℂ^[dimB])
  /-- Positivity of Alice's POVM elements. -/
  isPositive_measA : ∀ v i, (measA v i).IsPositive
  /-- Positivity of Bob's POVM elements. -/
  isPositive_measB : ∀ w j, (measB w j).IsPositive
  /-- Completeness `∑_i E_{v, i} = I` of Alice's POVMs. -/
  sum_measA : ∀ v, ∑ i : Fin kA, measA v i = 1
  /-- Completeness `∑_j F_{w, j} = I` of Bob's POVMs. -/
  sum_measB : ∀ w, ∑ j : Fin kB, measB w j = 1
namespace QuantumStrategy
variable {nA nB kA kB : ℕ} (S : QuantumStrategy nA nB kA kB)
theorem isPositive_one_sub_measA (v : Fin nA) (i : Fin kA) : (1 - S.measA v i).IsPositive :=
  isPositive_one_sub_of_sum_eq_one (S.isPositive_measA v) (S.sum_measA v) i
theorem isPositive_one_sub_measB (w : Fin nB) (j : Fin kB) : (1 - S.measB w j).IsPositive :=
  isPositive_one_sub_of_sum_eq_one (S.isPositive_measB w) (S.sum_measB w) j
theorem norm_measA_le_one (v : Fin nA) (i : Fin kA) : ‖S.measA v i‖ ≤ 1 :=
  opNorm_le_one_of_isPositive_le_one (S.isPositive_measA v i) (S.isPositive_one_sub_measA v i)
theorem norm_measB_le_one (w : Fin nB) (j : Fin kB) : ‖S.measB w j‖ ≤ 1 :=
  opNorm_le_one_of_isPositive_le_one (S.isPositive_measB w j) (S.isPositive_one_sub_measB w j)
/-- Bipartite quantum correlation `p(i, j | v, w) = Re ⟪ψ, (E_{v,i} ⊗ F_{w,j}) ψ⟫` induced by
`S`. -/
def correlation : Corr[nA, nB, kA, kB] :=
  fun v w i j ↦ (⟪S.state, tpL (S.measA v i) (S.measB w j) S.state⟫_ℂ).re
theorem correlation_def : S.correlation =
    fun v w i j ↦ (⟪S.state, tpL (S.measA v i) (S.measB w j) S.state⟫_ℂ).re := by rfl
@[simp, grind =] theorem correlation_apply (v : Fin nA) (w : Fin nB) (i : Fin kA) (j : Fin kB) :
    S.correlation v w i j = (⟪S.state, tpL (S.measA v i) (S.measB w j) S.state⟫_ℂ).re := by rfl
theorem correlation_nonneg (v : Fin nA) (w : Fin nB) (i : Fin kA) (j : Fin kB) :
    0 ≤ S.correlation v w i j :=
  (tensorL_isPositive_estimates (S.isPositive_measA v i) (S.isPositive_one_sub_measA v i)
    (S.isPositive_measB w j) (S.isPositive_one_sub_measB w j) S.state).1
theorem norm_sq_tensor_meas_le (v : Fin nA) (w : Fin nB) (i : Fin kA) (j : Fin kB) :
    ‖tpL (S.measA v i) (S.measB w j) S.state‖ ^ 2 ≤ S.correlation v w i j :=
  (tensorL_isPositive_estimates (S.isPositive_measA v i) (S.isPositive_one_sub_measA v i)
    (S.isPositive_measB w j) (S.isPositive_one_sub_measB w j) S.state).2
/-- Alice's marginal distribution `p_A(i | v) = Re ⟪ψ, (E_{v,i} ⊗ 1) ψ⟫`. -/
def marginalA (v : Fin nA) (i : Fin kA) : ℝ := (⟪S.state, tpL (S.measA v i) 1 S.state⟫_ℂ).re
/-- Bob's marginal distribution `p_B(j | w) = Re ⟪ψ, (1 ⊗ F_{w,j}) ψ⟫`. -/
def marginalB (w : Fin nB) (j : Fin kB) : ℝ := (⟪S.state, tpL 1 (S.measB w j) S.state⟫_ℂ).re
theorem marginalA_def (v : Fin nA) (i : Fin kA) :
    S.marginalA v i = (⟪S.state, tpL (S.measA v i) 1 S.state⟫_ℂ).re := by rfl
theorem marginalB_def (w : Fin nB) (j : Fin kB) :
    S.marginalB w j = (⟪S.state, tpL 1 (S.measB w j) S.state⟫_ℂ).re := by rfl
theorem norm_sq_tensor_measA_le (v : Fin nA) (i : Fin kA) :
    ‖tpL (S.measA v i) idCLM[S.dimB] S.state‖ ^ 2 ≤ S.marginalA v i :=
  (tensorL_isPositive_estimates (S.isPositive_measA v i) (S.isPositive_one_sub_measA v i)
    ContinuousLinearMap.isPositive_one (by simp) S.state).2
theorem norm_sq_tensor_measB_le (w : Fin nB) (j : Fin kB) :
    ‖tpL idCLM[S.dimA] (S.measB w j) S.state‖ ^ 2 ≤ S.marginalB w j :=
  (tensorL_isPositive_estimates ContinuousLinearMap.isPositive_one (by simp)
    (S.isPositive_measB w j) (S.isPositive_one_sub_measB w j) S.state).2
theorem marginalA_eq_sum (v : Fin nA) (w : Fin nB) (i : Fin kA) :
    S.marginalA v i = ∑ j : Fin kB, S.correlation v w i j := by
  rw [marginalA_def, ← S.sum_measB w, mapL_sum_right, sum_apply, inner_sum, Complex.re_sum]; rfl
theorem marginalB_eq_sum (v : Fin nA) (w : Fin nB) (j : Fin kB) :
    S.marginalB w j = ∑ i : Fin kA, S.correlation v w i j := by
  rw [marginalB_def, ← S.sum_measA v, mapL_sum_left, sum_apply, inner_sum, Complex.re_sum]; rfl
/-- Alice's non-signaling condition: `∑_j p(i, j | v, w)` is independent of `w`. -/
theorem noSignaling_left (v : Fin nA) (w w' : Fin nB) (i : Fin kA) :
    ∑ j : Fin kB, S.correlation v w i j = ∑ j : Fin kB, S.correlation v w' i j := by
  rw [← S.marginalA_eq_sum v w i, S.marginalA_eq_sum v w' i]
/-- Bob's non-signaling condition: `∑_i p(i, j | v, w)` is independent of `v`. -/
theorem noSignaling_right (v v' : Fin nA) (w : Fin nB) (j : Fin kB) :
    ∑ i : Fin kA, S.correlation v w i j = ∑ i : Fin kA, S.correlation v' w i j := by
  rw [← S.marginalB_eq_sum v w j, S.marginalB_eq_sum v' w j]
theorem sum_correlation_eq_one (v : Fin nA) (w : Fin nB) :
    ∑ i : Fin kA, ∑ j : Fin kB, S.correlation v w i j = 1 := by
  have hid : (∑ i : Fin kA, tpL (S.measA v i) idCLM[S.dimB] S.state) = S.state := by
    rw [← sum_apply, ← mapL_sum_left, S.sum_measA v]; simp [TensorProduct.mapL_apply]
  have h1 := norm_sq_eq_re_inner (𝕜 := ℂ) S.state
  rw [S.norm_state, one_pow, RCLike.re_to_complex] at h1
  simp_rw [← S.marginalA_eq_sum v w, marginalA_def]
  change (∑ i : Fin kA, (⟪S.state, tpL (S.measA v i) idCLM[S.dimB] S.state⟫_ℂ).re) = 1
  rw [← Complex.re_sum, ← inner_sum (𝕜 := ℂ) Finset.univ _ S.state, hid, ← h1]
theorem correlation_le_one (v : Fin nA) (w : Fin nB) (i : Fin kA) (j : Fin kB) :
    S.correlation v w i j ≤ 1 :=
  ((Finset.single_le_sum (f := fun j' ↦ S.correlation v w i j')
      (fun j' _ ↦ S.correlation_nonneg v w i j') (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin kB, S.correlation v w i' j')
      (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ S.correlation_nonneg v w i' j')
      (Finset.mem_univ i))).trans (S.sum_correlation_eq_one v w).le
end QuantumStrategy
/-- The set `C_q(nA, nB, kA, kB)` of correlations induced by finite-dimensional quantum
strategies. -/
def QuantumCorrelations (nA nB kA kB : ℕ) : Set Corr[nA, nB, kA, kB] :=
  {p | ∃ S : QuantumStrategy nA nB kA kB, S.correlation = p}
theorem quantumCorrelations_def (nA nB kA kB : ℕ) : QuantumCorrelations nA nB kA kB =
    {p | ∃ S : QuantumStrategy nA nB kA kB, S.correlation = p} := by rfl
@[simp, grind =] theorem mem_quantumCorrelations_iff {nA nB kA kB : ℕ} {p : Corr[nA, nB, kA, kB]} :
    p ∈ QuantumCorrelations nA nB kA kB ↔ ∃ S : QuantumStrategy nA nB kA kB, S.correlation = p :=
  by exact Iff.rfl

private def inlIsom (d₁ d₂ : ℕ) : ℂ^[d₁] →ₗᵢ[ℂ] ℂ^[d₁ + d₂] where
  toFun x := WithLp.toLp 2 (Fin.addCases x.ofLp (0 : Fin d₂ → ℂ))
  map_add' _ _ := by ext k; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp
  map_smul' _ _ := by ext k; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp
  norm_map' _ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add])
private def inrIsom (d₁ d₂ : ℕ) : ℂ^[d₂] →ₗᵢ[ℂ] ℂ^[d₁ + d₂] where
  toFun y := WithLp.toLp 2 (Fin.addCases (0 : Fin d₁ → ℂ) y.ofLp)
  map_add' _ _ := by ext k; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp
  map_smul' _ _ := by ext k; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp
  norm_map' _ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add])
private def blockCLM {d₁ d₂ : ℕ} (A₁ : ℂ^[d₁] →L[ℂ] ℂ^[d₁]) (A₂ : ℂ^[d₂] →L[ℂ] ℂ^[d₂]) :
    ℂ^[d₁ + d₂] →L[ℂ] ℂ^[d₁ + d₂] :=
  (inlIsom d₁ d₂).toContinuousLinearMap ∘L A₁ ∘L (inlIsom d₁ d₂).toContinuousLinearMap.adjoint +
    (inrIsom d₁ d₂).toContinuousLinearMap ∘L A₂ ∘L (inrIsom d₁ d₂).toContinuousLinearMap.adjoint
/-- The set `QuantumCorrelations nA nB kA kB` of bipartite quantum correlations is convex. -/
theorem convex_quantumCorrelations (nA nB kA kB : ℕ) :
    Convex ℝ (QuantumCorrelations nA nB kA kB) := by
  rintro p₁ ⟨S₁, rfl⟩ p₂ ⟨S₂, rfl⟩ a b ha hb hab
  have hadjL : ∀ {d₁ d₂} (u : ℂ^[d₁ + d₂]), (inlIsom d₁ d₂).toContinuousLinearMap.adjoint u =
      WithLp.toLp 2 fun i ↦ u (Fin.castAdd d₂ i) := fun u ↦ ext_inner_left ℂ fun x ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right]; simp [inlIsom, PiLp.inner_apply, Fin.sum_univ_add]
  have hadjR : ∀ {d₁ d₂} (u : ℂ^[d₁ + d₂]), (inrIsom d₁ d₂).toContinuousLinearMap.adjoint u =
      WithLp.toLp 2 fun j ↦ u (Fin.natAdd d₁ j) := fun u ↦ ext_inner_left ℂ fun y ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right]; simp [inrIsom, PiLp.inner_apply, Fin.sum_univ_add]
  have hblk : ∀ {d₁ d₂} (A₁ : ℂ^[d₁] →L[ℂ] ℂ^[d₁]) (A₂ : ℂ^[d₂] →L[ℂ] ℂ^[d₂]),
      blockCLM A₁ A₂ ∘L (inlIsom d₁ d₂).toContinuousLinearMap =
        (inlIsom d₁ d₂).toContinuousLinearMap ∘L A₁ ∧
      blockCLM A₁ A₂ ∘L (inrIsom d₁ d₂).toContinuousLinearMap =
        (inrIsom d₁ d₂).toContinuousLinearMap ∘L A₂ := fun {d₁ d₂} A₁ A₂ ↦ by
    have hz₁ : (WithLp.toLp 2 fun _ : Fin d₁ ↦ (0 : ℂ)) = 0 := rfl
    have hz₂ : (WithLp.toLp 2 fun _ : Fin d₂ ↦ (0 : ℂ)) = 0 := rfl
    refine ⟨?_, ?_⟩
    · ext z k; simp only [blockCLM, add_apply, ContinuousLinearMap.comp_apply, hadjL, hadjR]
      refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp [inlIsom, inrIsom, hz₂]
    · ext z k; simp only [blockCLM, add_apply, ContinuousLinearMap.comp_apply, hadjL, hadjR]
      refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp [inlIsom, inrIsom, hz₁]
  have hblk_one : ∀ {d₁ d₂}, blockCLM idCLM[d₁] idCLM[d₂] = 1 := fun {d₁ d₂} ↦ by
    ext z k; simp only [blockCLM, add_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self,
      hadjL, hadjR]; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp [inlIsom, inrIsom]
  have hsum_blk : ∀ {d₁ d₂ ι : ℕ} (f₁ : Fin ι → ℂ^[d₁] →L[ℂ] _) (f₂ : Fin ι → ℂ^[d₂] →L[ℂ] _),
      (∑ i, blockCLM (f₁ i) (f₂ i)) = blockCLM (∑ i, f₁ i) (∑ i, f₂ i) := fun _ _ ↦ by
    ext z k; simp [blockCLM, Finset.sum_add_distrib]
  let m₁ := tpIso (inlIsom S₁.dimA S₂.dimA) (inlIsom S₁.dimB S₂.dimB)
  let m₂ := tpIso (inrIsom S₁.dimA S₂.dimA) (inrIsom S₁.dimB S₂.dimB)
  have hortho : ∀ u w, ⟪m₁ u, m₂ w⟫_ℂ = 0 := fun u w ↦ by
    induction u with
    | tmul x₁ y₁ => induction w with
      | tmul x₂ y₂ =>
        have h0 : ⟪inlIsom S₁.dimA S₂.dimA x₁, inrIsom S₁.dimA S₂.dimA x₂⟫_ℂ = 0 := by
          simp [inlIsom, inrIsom, PiLp.inner_apply, Fin.sum_univ_add]
        simp [m₁, m₂, TensorProduct.mapIsometry_apply, TensorProduct.inner_tmul, h0]
      | add _ _ h₁ h₂ => rw [map_add, inner_add_right, h₁, h₂, add_zero]
    | add _ _ h₁ h₂ => rw [map_add, inner_add_left, h₁, h₂, add_zero]
  let ca : ℂ := Real.sqrt a; let cb : ℂ := Real.sqrt b; let ψ := ca • m₁ S₁.state + cb • m₂ S₂.state
  have hψ_norm : ‖ψ‖ = 1 := by
    have hin : ⟪ca • m₁ S₁.state, cb • m₂ S₂.state⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, hortho, mul_zero, mul_zero]
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      dsimp only [ψ]; rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hin, ← sq,
        ← sq, norm_smul, norm_smul, m₁.norm_map, m₂.norm_map, S₁.norm_state, S₂.norm_state,
        mul_one, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg a), Real.norm_of_nonneg (Real.sqrt_nonneg b),
        Real.sq_sqrt ha, Real.sq_sqrt hb, hab]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg ψ])
  let S : QuantumStrategy nA nB kA kB :=
    { dimA := S₁.dimA + S₂.dimA, dimB := S₁.dimB + S₂.dimB, state := ψ, norm_state := hψ_norm
      measA := fun v i ↦ blockCLM (S₁.measA v i) (S₂.measA v i)
      measB := fun w j ↦ blockCLM (S₁.measB w j) (S₂.measB w j)
      isPositive_measA := fun v i ↦ by
        simpa [blockCLM] using ((S₁.isPositive_measA v i).adjoint_conj
          (inlIsom S₁.dimA S₂.dimA).toContinuousLinearMap.adjoint).add
          ((S₂.isPositive_measA v i).adjoint_conj
            (inrIsom S₁.dimA S₂.dimA).toContinuousLinearMap.adjoint)
      isPositive_measB := fun w j ↦ by
        simpa [blockCLM] using ((S₁.isPositive_measB w j).adjoint_conj
          (inlIsom S₁.dimB S₂.dimB).toContinuousLinearMap.adjoint).add
          ((S₂.isPositive_measB w j).adjoint_conj
            (inrIsom S₁.dimB S₂.dimB).toContinuousLinearMap.adjoint)
      sum_measA := fun v ↦ by rw [hsum_blk, S₁.sum_measA v, S₂.sum_measA v, hblk_one]
      sum_measB := fun w ↦ by rw [hsum_blk, S₁.sum_measB w, S₂.sum_measB w, hblk_one] }
  refine ⟨S, ?_⟩; ext v w i j
  have hφ₁ : tpL (S.measA v i) (S.measB w j) (m₁ S₁.state) =
      m₁ (tpL (S₁.measA v i) (S₁.measB w j) S₁.state) := by
    change tpL (S.measA v i) (S.measB w j) (m₁.toContinuousLinearMap S₁.state) =
      m₁.toContinuousLinearMap (tpL (S₁.measA v i) (S₁.measB w j) S₁.state)
    rw [TensorProduct.toContinuousLinearMap_mapIsometry, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.comp_apply, ← TensorProduct.mapL_comp, ← TensorProduct.mapL_comp,
      (hblk _ _).1, (hblk _ _).1]
  have hφ₂ : tpL (S.measA v i) (S.measB w j) (m₂ S₂.state) =
      m₂ (tpL (S₂.measA v i) (S₂.measB w j) S₂.state) := by
    change tpL (S.measA v i) (S.measB w j) (m₂.toContinuousLinearMap S₂.state) =
      m₂.toContinuousLinearMap (tpL (S₂.measA v i) (S₂.measB w j) S₂.state)
    rw [TensorProduct.toContinuousLinearMap_mapIsometry, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.comp_apply, ← TensorProduct.mapL_comp, ← TensorProduct.mapL_comp,
      (hblk _ _).2, (hblk _ _).2]
  have hortho₂₁ : ⟪m₂ S₂.state, m₁ (tpL (S₁.measA v i) (S₁.measB w j) S₁.state)⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hortho, map_zero]
  have ha_sq : ca * (starRingEnd ℂ) ca = (a : ℂ) := by
    simp only [ca, Complex.conj_ofReal]; exact_mod_cast Real.mul_self_sqrt ha
  have hb_sq : cb * (starRingEnd ℂ) cb = (b : ℂ) := by
    simp only [cb, Complex.conj_ofReal]; exact_mod_cast Real.mul_self_sqrt hb
  have hin : ⟪ψ, tpL (S.measA v i) (S.measB w j) ψ⟫_ℂ =
      (a : ℂ) * ⟪S₁.state, tpL (S₁.measA v i) (S₁.measB w j) S₁.state⟫_ℂ +
      (b : ℂ) * ⟪S₂.state, tpL (S₂.measA v i) (S₂.measB w j) S₂.state⟫_ℂ := by
    change ⟪ca • m₁ S₁.state + cb • m₂ S₂.state,
      tpL (S.measA v i) (S.measB w j) (ca • m₁ S₁.state + cb • m₂ S₂.state)⟫_ℂ = _
    rw [map_add, map_smul, map_smul, hφ₁, hφ₂, inner_add_left, inner_add_right, inner_add_right]
    simp only [inner_smul_left, inner_smul_right, hortho, hortho₂₁, m₁.inner_map_map,
      m₂.inner_map_map, mul_zero, add_zero, zero_add, ← mul_assoc, ha_sq, hb_sq]
  change (⟪ψ, tpL (S.measA v i) (S.measB w j) ψ⟫_ℂ).re = _
  rw [hin, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]; rfl
/-- Synchronous correlation condition `p(i, j | v, v) = 0` for all `v` and `i ≠ j`. -/
def IsSynchronousCorrelation {n k : ℕ} (p : Corr[n, n, k, k]) : Prop :=
  ∀ v : Fin n, ∀ i j : Fin k, i ≠ j → p v v i j = 0
theorem isSynchronousCorrelation_def {n k : ℕ} (p : Corr[n, n, k, k]) :
    IsSynchronousCorrelation p = ∀ v : Fin n, ∀ i j : Fin k, i ≠ j → p v v i j = 0 := by rfl
@[simp, grind =] theorem isSynchronousCorrelation_iff {n k : ℕ} {p : Corr[n, n, k, k]} :
    IsSynchronousCorrelation p ↔ ∀ v : Fin n, ∀ i j : Fin k, i ≠ j → p v v i j = 0 :=
  by exact Iff.rfl
/-- The subset `C_q^s(n, k)` of synchronous correlations in `QuantumCorrelations n n k k`. -/
def SynchronousQuantumCorrelations (n k : ℕ) : Set Corr[n, n, k, k] :=
  {p ∈ QuantumCorrelations n n k k | IsSynchronousCorrelation p}
theorem synchronousQuantumCorrelations_def (n k : ℕ) : SynchronousQuantumCorrelations n k =
    {p ∈ QuantumCorrelations n n k k | IsSynchronousCorrelation p} := by rfl
@[simp, grind =] theorem mem_synchronousQuantumCorrelations_iff {n k : ℕ} {p : Corr[n, n, k, k]} :
    p ∈ SynchronousQuantumCorrelations n k ↔
      p ∈ QuantumCorrelations n n k k ∧ IsSynchronousCorrelation p := by exact Iff.rfl
section CorrelationL1Dist
variable {nA nB kA kB : ℕ}
/-- Entrywise `ℓ¹` distance `∑_{v, w, i, j} |p(i, j | v, w) - q(i, j | v, w)|` on correlations. -/
def correlationL1Dist (p q : Corr[nA, nB, kA, kB]) : ℝ :=
  ∑ v : Fin nA, ∑ w : Fin nB, ∑ i : Fin kA, ∑ j : Fin kB, |p v w i j - q v w i j|
theorem correlationL1Dist_def (p q : Corr[nA, nB, kA, kB]) : correlationL1Dist p q =
    ∑ v : Fin nA, ∑ w : Fin nB, ∑ i : Fin kA, ∑ j : Fin kB, |p v w i j - q v w i j| := by rfl
theorem correlationL1Dist_nonneg (p q : Corr[nA, nB, kA, kB]) : 0 ≤ correlationL1Dist p q :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
@[simp] theorem correlationL1Dist_self (p : Corr[nA, nB, kA, kB]) : correlationL1Dist p p = 0 := by
  simp [correlationL1Dist_def]
theorem correlationL1Dist_comm (p q : Corr[nA, nB, kA, kB]) :
    correlationL1Dist p q = correlationL1Dist q p := by
  simp only [correlationL1Dist_def, abs_sub_comm]
theorem correlationL1Dist_triangle (p q r : Corr[nA, nB, kA, kB]) :
    correlationL1Dist p r ≤ correlationL1Dist p q + correlationL1Dist q r := by
  simp only [correlationL1Dist_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
    Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ abs_sub_le _ _ _
theorem sum_double_le_correlationL1Dist (p q : Corr[nA, nB, kA, kB]) (v : Fin nA) (w : Fin nB) :
    (∑ a : Fin kA, ∑ b : Fin kB, |p v w a b - q v w a b|) ≤ correlationL1Dist p q :=
  (Finset.single_le_sum (f := fun w' ↦ ∑ a, ∑ b, |p v w' a b - q v w' a b|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ w)).trans
    (Finset.single_le_sum (f := fun v' ↦ ∑ w', ∑ a, ∑ b, |p v' w' a b - q v' w' a b|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ v))
theorem abs_sub_le_correlationL1Dist (p q : Corr[nA, nB, kA, kB]) (v : Fin nA) (w : Fin nB)
    (i : Fin kA) (j : Fin kB) : |p v w i j - q v w i j| ≤ correlationL1Dist p q :=
  (Finset.single_le_sum (f := fun j' ↦ |p v w i j' - q v w i j'|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans <|
    (Finset.single_le_sum (f := fun i' ↦ ∑ j', |p v w i' j' - q v w i' j'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans
      (sum_double_le_correlationL1Dist p q v w)
@[simp] theorem correlationL1Dist_eq_zero_iff {p q : Corr[nA, nB, kA, kB]} :
    correlationL1Dist p q = 0 ↔ p = q := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ correlationL1Dist_self p⟩; ext v w i j
  exact sub_eq_zero.mp (abs_eq_zero.mp
    (le_antisymm ((abs_sub_le_correlationL1Dist p q v w i j).trans h0.le) (abs_nonneg _)))
end CorrelationL1Dist
end QuantumStrategies

end Papers.arxiv_2103_01729
