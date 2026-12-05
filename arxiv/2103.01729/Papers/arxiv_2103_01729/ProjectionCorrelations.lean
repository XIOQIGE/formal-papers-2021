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

public import Papers.arxiv_2103_01729.SelfTestingDefs
public import PaperLib.Analysis.CStarAlgebra.ProjectionSum.Irreducible

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic

/-!
# Correlations from Projections Summing to a Scalar Multiple of the Identity (`§5`)

This module formalizes Section 5 of Laura Mančinska, Jitendra Prakash, and Christopher Schafhauser,
*"Constant-sized robust self-tests for states and measurements of unbounded dimension"*
(`arXiv:2103.01729v1`), establishing the Kruglyak–Rabanovich–Samoilenko (KRS) projection-sum
results, canonical synchronous correlations `\widetilde{p}_{n,x}`, generation of `M_d(ℂ)`,
constant-trace formulas, the simplex correspondence, and the spectral gap of `∑_v R_v ⊗ R_v^T`,
all under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.01729».ProjSumSpectrum`, `Papers.«arxiv-2103.01729».krs_theorem`,
  `Papers.«arxiv-2103.01729».krs_decomp_arbitrary_canonical`: KRS scalar spectrum, irreducible
  representation uniqueness, and tensor-product decomposition (`§5`, Theorem 5.1).
- `Papers.«arxiv-2103.01729».canonicalProjSumMatrices`,
  `Papers.«arxiv-2103.01729».canonicalProjSumStrategy`,
  `Papers.«arxiv-2103.01729».canonicalProjSumCorrelation`: canonical synchronous strategies and
  correlations (`§5`, Definition 5.2, `(5.3)`).
- `Papers.«arxiv-2103.01729».projectionSumAlgebra_equiv_matrix`,
  `Papers.«arxiv-2103.01729».starAlgebra_adjoin_eq_top_of_projSum`: matrix `C*`-isomorphism
  `P_{n,x} ≃* M_d(ℂ)` and generation of `M_d(ℂ)` (`§5`, Lemma 5.3).
- `Papers.«arxiv-2103.01729».const_trace_projSum_canonical`,
  `Papers.«arxiv-2103.01729».const_trace_projSum`: constant-trace formulas (`§5`, Lemma 5.4,
  `(5.4)`).
- `Papers.«arxiv-2103.01729».canonicalProjSumCorrelation_one_one`,
  `Papers.«arxiv-2103.01729».canonicalProjSumCorrelation_table`,
  `Papers.«arxiv-2103.01729».sum_canonicalProjSumCorrelation_diag`,
  `Papers.«arxiv-2103.01729».sum_canonicalProjSumCorrelation_all`: correlation table of
  `\widetilde{p}_{n,x}` (`§5`, Remark 5.5, `(5.5)`).
- `Papers.«arxiv-2103.01729».simplex_vectors_iff_projSum`,
  `Papers.«arxiv-2103.01729».triangleVecs`, `Papers.«arxiv-2103.01729».triangleProjMat`:
  equivalence between projection sums at `x = n / (n - 1)` and equiangular unit vectors, plus the
  `n = 3` triangle example (`§5`, Corollary 5.6).
- `Papers.«arxiv-2103.01729».canonicalTensorOp`,
  `Papers.«arxiv-2103.01729».max_eigenvalue_projSum_tensor`: largest eigenvalue `x` and unique
  maximally entangled eigenspace of `∑_v R_v ⊗ R_v^T` (`§5`, Lemma 5.7).

## Source correspondence

Corresponds to `Self-testing_v17_arxiv_v1.tex`
(`arXiv:2103.01729v1`), Section 5 (L397–528).
-/

public noncomputable section

open scoped ComplexConjugate ComplexOrder CStarAlgebra InnerProductSpace Matrix
open scoped Matrix.Norms.Frobenius TensorProduct

namespace Papers.arxiv_2103_01729
open InnerProductSpace CStarAlgebra

local notation "ℂ^[" d "]" => EuclideanSpace ℂ (Fin d)
local notation "idCLM[" d "]" => (1 : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
local notation "Mat[" d₁ ", " d₂ "]" => Matrix (Fin d₁) (Fin d₂) ℂ
local notation "Corr[" nA ", " nB ", " kA ", " kB "]" =>
  CStarAlgebra.BipartiteCorrelation (Fin nA) (Fin nB) (Fin kA) (Fin kB)
local notation "tpL" => TensorProduct.mapL
local notation "eFun[" d "]" => EuclideanSpace.basisFun (Fin d) ℂ

section MatrixProjectionHelpers

private lemma matrixToCLM_add {d₁ d₂ : ℕ} (A B : Mat[d₁, d₂]) :
    matrixToCLM (A + B) = matrixToCLM A + matrixToCLM B := by ext x i; simp [matrixToCLM_def]

private lemma clmToMatrix_add {d₁ d₂ : ℕ} (S T : ℂ^[d₂] →L[ℂ] ℂ^[d₁]) :
    clmToMatrix (S + T) = clmToMatrix S + clmToMatrix T := by simp [clmToMatrix_def]

private lemma matrixToCLM_smul {d₁ d₂ : ℕ} (c : ℂ) (A : Mat[d₁, d₂]) :
    matrixToCLM (c • A) = c • matrixToCLM A := by ext x i; simp [matrixToCLM_def]

private lemma clmToMatrix_smul {d₁ d₂ : ℕ} (c : ℂ) (T : ℂ^[d₂] →L[ℂ] ℂ^[d₁]) :
    clmToMatrix (c • T) = c • clmToMatrix T := by simp [clmToMatrix_def]

private lemma matrixToCLM_sum {ι : Type*} {d₁ d₂ : ℕ} (s : Finset ι) (f : ι → Mat[d₁, d₂]) :
    matrixToCLM (∑ i ∈ s, f i) = ∑ i ∈ s, matrixToCLM (f i) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, matrixToCLM_add, ih]

private lemma clmToMatrix_sum {ι : Type*} {d₁ d₂ : ℕ} (s : Finset ι)
    (f : ι → (ℂ^[d₂] →L[ℂ] ℂ^[d₁])) :
    clmToMatrix (∑ i ∈ s, f i) = ∑ i ∈ s, clmToMatrix (f i) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, clmToMatrix_add, ih]

private def clmToMatrixStarAlgEquiv (d : ℕ) : (ℂ^[d] →L[ℂ] ℂ^[d]) ≃⋆ₐ[ℂ] Mat[d, d] where
  toFun := clmToMatrix; invFun := matrixToCLM
  left_inv := matrixToCLM_clmToMatrix; right_inv := clmToMatrix_matrixToCLM
  map_mul' := clmToMatrix_mul; map_add' := clmToMatrix_add; map_smul' := clmToMatrix_smul
  map_star' T := by
    rw [ContinuousLinearMap.star_eq_adjoint, clmToMatrix_adjoint, Matrix.star_eq_conjTranspose]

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

private lemma isStarProjection_clmToMatrix_iff {d : ℕ} {T : ℂ^[d] →L[ℂ] ℂ^[d]} :
    IsStarProjection (clmToMatrix T) ↔ IsStarProjection T := by
  rw [← isStarProjection_matrixToCLM_iff, matrixToCLM_clmToMatrix]

private lemma isStarProjection_transpose {d : ℕ} {M : Mat[d, d]} (hM : IsStarProjection M) :
    IsStarProjection Mᵀ := by
  rw [isStarProjection_iff'] at hM ⊢
  refine ⟨by rw [← Matrix.transpose_mul, hM.1], ?_⟩
  rw [Matrix.star_eq_conjTranspose]; ext i j
  simpa [Matrix.star_eq_conjTranspose] using congr_fun₂ hM.2 j i

private lemma isPositive_of_isStarProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {P : H →L[ℂ] H} (hP : IsStarProjection P) :
    P.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]; intro ξ
  have hinner : ⟪P ξ, ξ⟫_ℂ = (‖P ξ‖ ^ 2 : ℂ) := by
    calc ⟪P ξ, ξ⟫_ℂ = ⟪(P * P) ξ, ξ⟫_ℂ := by rw [hP.isIdempotentElem.eq]
      _ = ⟪P ξ, P.adjoint ξ⟫_ℂ := by
        rw [mul_apply_eq_comp]; exact (ContinuousLinearMap.adjoint_inner_right P (P ξ) ξ).symm
      _ = ⟪P ξ, P ξ⟫_ℂ := by rw [← ContinuousLinearMap.star_eq_adjoint, hP.isSelfAdjoint.star_eq]
      _ = (‖P ξ‖ ^ 2 : ℂ) := inner_self_eq_norm_sq_to_K (P ξ)
  rw [hinner]; exact ⟨by norm_cast, by exact_mod_cast sq_nonneg ‖P ξ‖⟩

private lemma matrixToCLM_basisFun_apply {d : ℕ} (M : Mat[d, d]) (i j : Fin d) :
    matrixToCLM M (eFun[d] j) i = M i j := by
  simp [matrixToCLM_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply]

private lemma matrix_trace_eq_linearMap_trace {d : ℕ} (M : Mat[d, d]) :
    M.trace = LinearMap.trace ℂ ℂ^[d] (matrixToCLM M).toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner _ eFun[d]]
  simp only [Matrix.trace, Matrix.diag_apply, ContinuousLinearMap.coe_coe]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [EuclideanSpace.basisFun_inner, matrixToCLM_basisFun_apply]

private lemma single_mul_mat_mul_single {d : ℕ} (r i₀ j₀ s : Fin d) (M : Mat[d, d]) :
    Matrix.single r i₀ (1 : ℂ) * M * Matrix.single j₀ s (1 : ℂ) =
      M i₀ j₀ • Matrix.single r s (1 : ℂ) := by
  ext a b; by_cases har : r = a <;> by_cases hbs : s = b
  · subst har hbs; simp [Matrix.mul_apply, Matrix.single_apply, ite_mul, mul_ite]
  all_goals simp [Matrix.mul_apply, Matrix.single_apply, har, hbs]

private lemma isPositive_tpL {HA HB : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [FiniteDimensional ℂ HA] [CompleteSpace HA] [NormedAddCommGroup HB] [InnerProductSpace ℂ HB]
    [FiniteDimensional ℂ HB] [CompleteSpace HB] {T : HA →L[ℂ] HA} {U : HB →L[ℂ] HB}
    (hT0 : T.IsPositive) (hT1 : (1 - T).IsPositive) (hU0 : U.IsPositive)
    (hU1 : (1 - U).IsPositive) : (tpL T U).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]; intro φ
  have hadj : (tpL T U).adjoint = tpL T U := by
    rw [TensorProduct.adjoint_mapL, ← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.star_eq_adjoint, hT0.isSelfAdjoint.star_eq, hU0.isSelfAdjoint.star_eq]
  have hre : 0 ≤ (⟪tpL T U φ, φ⟫_ℂ).re := by
    have h0 := (tensorL_isPositive_estimates hT0 hT1 hU0 hU1 φ).1
    rwa [← inner_conj_symm φ (tpL T U φ), Complex.conj_re] at h0
  refine ⟨Complex.conj_eq_iff_re.mp ?_, hre⟩
  rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left, hadj]

private lemma trace_conjTranspose_mul_self {d : ℕ} (A : Mat[d, d]) :
    (Aᴴ * A).trace = (‖A‖ ^ 2 : ℂ) := by
  rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal]

private lemma trace_conjTranspose_mul_self_re_nonneg {d : ℕ} (A : Mat[d, d]) :
    0 ≤ ((Aᴴ * A).trace).re := by
  rw [trace_conjTranspose_mul_self, ← Complex.ofReal_pow, Complex.ofReal_re]; exact sq_nonneg _

private lemma eq_zero_of_trace_conjTranspose_mul_re_eq_zero {d : ℕ} {A : Mat[d, d]}
    (h : ((Aᴴ * A).trace).re = 0) : A = 0 := by
  rwa [trace_conjTranspose_mul_self, ← Complex.ofReal_pow, Complex.ofReal_re, sq_eq_zero_iff,
    norm_eq_zero] at h

end MatrixProjectionHelpers

section KRSTheorem

/-- The set `Σ_n` of real scalars `x` realized as the sum of `n` orthogonal projections on some
nontrivial complex Hilbert space `H`. -/
def ProjSumSpectrum (n : ℕ) : Set ℝ :=
  {x : ℝ | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (R : Fin n → H →L[ℂ] H),
    Nontrivial H ∧ IsProjectionSumFamily H n x R}

theorem projSumSpectrum_def (n : ℕ) :
    ProjSumSpectrum n = {x : ℝ | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (R : Fin n → H →L[ℂ] H),
      Nontrivial H ∧ IsProjectionSumFamily H n x R} := by rfl

theorem krsSpectrumSet_three : krsSpectrumSet 3 = {3 / 2} := by simp [krsSpectrumSet_def]

theorem krsSpectrumSet_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    krsSpectrumSet n = Set.range (krsScalar n) := by
  rw [krsSpectrumSet_def, ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hn))]

theorem krsScalar_nonneg (n l : ℕ) : 0 ≤ krsScalar n l := by rw [krsScalar_def]; positivity

theorem krsSpectrumSet_nonneg {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n) :
    0 ≤ x := by rw [(krsIndex_spec hn hx).2.1]; exact krsScalar_nonneg n (krsIndex hn hx)

theorem krsSpectrumSet_subset_projSumSpectrum {n : ℕ} (hn : 3 ≤ n) :
    krsSpectrumSet n ⊆ ProjSumSpectrum n := by
  intro x hx; have hspec := krsIndex_spec hn hx
  have hfam := isProjectionSumFamily_krsCanonicalProjections (krsIndex_valid hn hx)
  rw [← hspec.2.1] at hfam
  have hnt : Nontrivial ℂ^[krsDen n (krsIndex hn hx)] := ⟨⟨eFun[_] ⟨0, hspec.2.2.1⟩, 0, fun h0 ↦ by
    simpa using congrArg (fun u : ℂ^[krsDen n (krsIndex hn hx)] ↦ u ⟨0, hspec.2.2.1⟩) h0⟩⟩
  exact ⟨ℂ^[krsDen n (krsIndex hn hx)], inferInstance, inferInstance, inferInstance,
    krsCanonicalProjections n (krsIndex hn hx), hnt, hfam⟩

private lemma isIrreducible_lift_of_eq_scalar {n l : ℕ} {x : ℝ}
    (hvalid : (n = 3 ∧ l ≤ 1) ∨ 4 ≤ n) (hx_eq : x = krsScalar n l)
    {P : Fin n → ℂ^[krsDen n l] →L[ℂ] ℂ^[krsDen n l]}
    (h1 : ∀ v, IsStarProjection (P v)) (h2 : ∑ v, P v = (x : ℂ) • 1) :
    (ProjectionSumAlgebra.lift P h1 h2).IsIrreducible := by
  subst hx_eq; exact isIrreducible_of_isProjectionSumFamily_canonical hvalid ⟨h1, h2⟩

/-- Unitary tensor-product decomposition (L417) against ANY canonical projection-sum family
`Ptilde : Fin n → Mat[d, d]` summing to `x • 1`. -/
theorem krs_decomp_arbitrary_canonical.{u} {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n)
    (Ptilde : Fin n → Mat[krsDen n (krsIndex hn hx), krsDen n (krsIndex hn hx)])
    (hP_proj : ∀ v : Fin n, IsStarProjection (Ptilde v))
    (hP_sum : ∑ v : Fin n, Ptilde v = (x : ℂ) • 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : Fin n → H →L[ℂ] H) (hR : IsProjectionSumFamily H n x R) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (U : H ≃ₗᵢ[ℂ] ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] K),
      ∀ (v : Fin n) (ξ : H), U (R v ξ) = tpL (matrixToCLM (Ptilde v)) 1 (U ξ) := by
  let l := krsIndex hn hx; let d := krsDen n l
  have hspec := krsIndex_spec hn hx; have hvalid := krsIndex_valid hn hx
  obtain ⟨K, _, _, _, W, hW⟩ := krs_decomp_of_isProjectionSumFamily hvalid R (hspec.2.1 ▸ hR)
  let P_clm : Fin n → ℂ^[d] →L[ℂ] ℂ^[d] := fun v ↦ matrixToCLM (Ptilde v)
  have hP1 : ∀ v, IsStarProjection (P_clm v) :=
    fun v ↦ isStarProjection_matrixToCLM_iff.mpr (hP_proj v)
  have hP2 : ∑ v : Fin n, P_clm v = (x : ℂ) • idCLM[d] := by
    rw [← matrixToCLM_sum, hP_sum, matrixToCLM_smul, matrixToCLM_one]
  let π := ProjectionSumAlgebra.lift P_clm hP1 hP2
  obtain ⟨V, hV⟩ := exists_unitary_intertwiner_of_isIrreducible_projectionSum hn hx π
    (isIrreducible_lift_of_eq_scalar hvalid hspec.2.1 hP1 hP2)
  let U : H ≃ₗᵢ[ℂ] ℂ^[d] ⊗[ℂ] K := W.trans (V.symm.rTensor K)
  refine ⟨K, inferInstance, inferInstance, inferInstance, U, fun v ξ ↦ ?_⟩
  have hV_inv : ∀ η : ℂ^[d],
      V.symm (krsCanonicalProjections n (krsIndex hn hx) v η) = P_clm v (V.symm η) := fun η ↦ by
    apply V.injective; have hgen := hV (ProjectionSumAlgebra.gen n x v) (V.symm η)
    rw [krsCanonicalRep_gen, ProjectionSumAlgebra.lift_gen, V.apply_symm_apply] at hgen
    rw [V.apply_symm_apply, hgen]
  suffices h : ∀ z : ℂ^[d] ⊗[ℂ] K,
      (V.symm.rTensor K) (tpL (krsCanonicalProjections n (krsIndex hn hx) v) 1 z) =
        tpL (P_clm v) 1 ((V.symm.rTensor K) z) by
    dsimp only [U]
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, hW v ξ]; exact h (W ξ)
  intro z; induction z using TensorProduct.inductionOn with
  | tmul η k =>
    change V.symm (krsCanonicalProjections n (krsIndex hn hx) v η) ⊗ₜ[ℂ] k =
      P_clm v (V.symm η) ⊗ₜ[ℂ] k; rw [hV_inv]
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]

/-- **Theorem 5.1 (L407–417)**: Kruglyak–Rabanovich–Samoilenko spectrum
classification, reduced rational form `x = b / d`, concrete `d × d` matrix models, unitary
uniqueness of irreducible representations of `ProjectionSumAlgebra n x`, and tensor-product
decomposition. -/
theorem krs_theorem.{u} {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n) :
    (krsSpectrumSet 3 = {3 / 2} ∧
      (4 ≤ n → krsSpectrumSet n = Set.range (krsScalar n) ∧ krsScalar n 0 = 0 ∧
        ∀ m : ℕ, krsScalar n (m + 1) = 1 + 1 / ((n : ℝ) - 1 - krsScalar n m))) ∧
    (0 < krsDen n (krsIndex hn hx) ∧
      Nat.Coprime (krsNum n (krsIndex hn hx)) (krsDen n (krsIndex hn hx)) ∧
      x = (krsNum n (krsIndex hn hx) : ℝ) / (krsDen n (krsIndex hn hx) : ℝ)) ∧
    (x ∈ ProjSumSpectrum n ∧
      ∃ P : Fin n → Mat[krsDen n (krsIndex hn hx), krsDen n (krsIndex hn hx)],
        (∀ v : Fin n, IsStarProjection (P v)) ∧ ∑ v : Fin n, P v = (x : ℂ) • 1) ∧
    ((krsCanonicalRep hn hx).IsIrreducible ∧
      Module.finrank ℂ ℂ^[krsDen n (krsIndex hn hx)] = krsDen n (krsIndex hn hx) ∧
      (∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : ProjectionSumAlgebra n x →⋆ₐ[ℂ] (H →L[ℂ] H)), π.IsIrreducible →
        ∃ U : H ≃ₗᵢ[ℂ] ℂ^[krsDen n (krsIndex hn hx)],
          ∀ a ξ, U (π a ξ) = krsCanonicalRep hn hx a (U ξ)) ∧
      (∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (R : Fin n → H →L[ℂ] H), IsProjectionSumFamily H n x R →
        ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
          (U : H ≃ₗᵢ[ℂ] ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] K),
          ∀ v ξ, U (R v ξ) = tpL (krsCanonicalProjections n (krsIndex hn hx) v) 1 (U ξ))) := by
  have hspec := krsIndex_spec hn hx; have hvalid := krsIndex_valid hn hx
  refine ⟨⟨krsSpectrumSet_three, fun hn4 ↦ ⟨krsSpectrumSet_of_four_le hn4, krsScalar_zero n,
    fun m ↦ krsScalar_succ_of_four_le hn4 m⟩⟩, ⟨hspec.2.2.1, hspec.2.2.2, ?_⟩,
    ⟨krsSpectrumSet_subset_projSumSpectrum hn hx, ?_⟩,
    ⟨isIrreducible_krsCanonicalRep hn hx, finrank_euclideanSpace_fin,
      fun π hπ ↦ exists_unitary_intertwiner_of_isIrreducible_projectionSum hn hx π hπ,
      fun R hR ↦ krs_decomp_of_isProjectionSumFamily hvalid R (hspec.2.1 ▸ hR)⟩⟩
  · simpa [krsScalar_def] using hspec.2.1
  · have hfam := isProjectionSumFamily_krsCanonicalProjections hvalid
    refine ⟨fun v ↦ clmToMatrix (krsCanonicalProjections n (krsIndex hn hx) v),
      fun v ↦ isStarProjection_clmToMatrix_iff.mpr (hfam.1 v), ?_⟩
    rw [← clmToMatrix_sum, hfam.2, ← hspec.2.1, clmToMatrix_smul, clmToMatrix_one]

end KRSTheorem

section CanonicalStrategy

/-- Canonical projection matrices `P̃_v ∈ M_d(ℂ)` (`d = krsDen n (krsIndex hn hx)`) for
`3 ≤ n` and `x ∈ Λ_n`. -/
def canonicalProjSumMatrices {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n)
    (v : Fin n) : Mat[krsDen n (krsIndex hn hx), krsDen n (krsIndex hn hx)] :=
  clmToMatrix (krsCanonicalProjections n (krsIndex hn hx) v)

theorem canonicalProjSumMatrices_def {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n)
    (v : Fin n) : canonicalProjSumMatrices hn hx v =
      clmToMatrix (krsCanonicalProjections n (krsIndex hn hx) v) := by rfl

@[simp] theorem matrixToCLM_canonicalProjSumMatrices {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) (v : Fin n) :
    matrixToCLM (canonicalProjSumMatrices hn hx v) =
      krsCanonicalProjections n (krsIndex hn hx) v := by
  rw [canonicalProjSumMatrices_def, matrixToCLM_clmToMatrix]

theorem canonicalProjSumMatrices_isStarProjection {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) (v : Fin n) :
    IsStarProjection (canonicalProjSumMatrices hn hx v) :=
  isStarProjection_clmToMatrix_iff.mpr
    ((isProjectionSumFamily_krsCanonicalProjections (krsIndex_valid hn hx)).1 v)

theorem canonicalProjSumMatrices_sum {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n) :
    ∑ v : Fin n, canonicalProjSumMatrices hn hx v = (x : ℂ) • 1 := by
  simp only [canonicalProjSumMatrices_def]
  rw [← clmToMatrix_sum, (isProjectionSumFamily_krsCanonicalProjections (krsIndex_valid hn hx)).2,
    ← (krsIndex_spec hn hx).2.1, clmToMatrix_smul, clmToMatrix_one]

theorem canonicalProjSumMatrices_transpose_isStarProjection {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) (v : Fin n) :
    IsStarProjection (canonicalProjSumMatrices hn hx v)ᵀ :=
  isStarProjection_transpose (canonicalProjSumMatrices_isStarProjection hn hx v)

theorem canonicalProjSumMatrices_transpose_sum {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) :
    ∑ v : Fin n, (canonicalProjSumMatrices hn hx v)ᵀ = (x : ℂ) • 1 := by
  rw [← Matrix.transpose_sum, canonicalProjSumMatrices_sum, Matrix.transpose_smul,
    Matrix.transpose_one]

/-- **Definition 5.2 (`(5.3)`, L421–426)**: the canonical
quantum strategy `S̃` realizing `p̃_{n,x}` using the maximally entangled state `φ_d` and
projections `{P̃_v, I_d - P̃_v}` / `{P̃_w^T, I_d - P̃_w^T}`. -/
@[expose] def canonicalProjSumStrategy {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) : QuantumStrategy n n 2 2 where
  dimA := krsDen n (krsIndex hn hx); dimB := krsDen n (krsIndex hn hx)
  state := maxEntangledState (krsDen n (krsIndex hn hx))
  norm_state := norm_maxEntangledState (krsIndex_spec hn hx).2.2.1
  measA v i := if i = 0 then krsCanonicalProjections n (krsIndex hn hx) v
    else 1 - krsCanonicalProjections n (krsIndex hn hx) v
  measB w j := if j = 0 then matrixToCLM (canonicalProjSumMatrices hn hx w)ᵀ
    else 1 - matrixToCLM (canonicalProjSumMatrices hn hx w)ᵀ
  isPositive_measA v i := by
    have hp := (isProjectionSumFamily_krsCanonicalProjections (krsIndex_valid hn hx)).1 v
    fin_cases i <;> [simpa using isPositive_of_isStarProjection hp;
      simpa using isPositive_of_isStarProjection hp.one_sub]
  isPositive_measB w j := by
    have hp := isStarProjection_matrixToCLM_iff.mpr
      (canonicalProjSumMatrices_transpose_isStarProjection hn hx w)
    fin_cases j <;> [simpa using isPositive_of_isStarProjection hp;
      simpa using isPositive_of_isStarProjection hp.one_sub]
  sum_measA v := by rw [Fin.sum_univ_two]; simp
  sum_measB w := by rw [Fin.sum_univ_two]; simp

@[simp] theorem canonicalProjSumStrategy_dimA {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) : (canonicalProjSumStrategy hn hx).dimA =
      krsDen n (krsIndex hn hx) := by rfl

@[simp] theorem canonicalProjSumStrategy_dimB {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) : (canonicalProjSumStrategy hn hx).dimB =
      krsDen n (krsIndex hn hx) := by rfl

theorem canonicalProjSumStrategy_state {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n) :
    (canonicalProjSumStrategy hn hx).state = maxEntangledState (krsDen n (krsIndex hn hx)) := by
  rfl

theorem canonicalProjSumStrategy_measA_def {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) (v : Fin n) (i : Fin 2) :
    (canonicalProjSumStrategy hn hx).measA v i =
      (if i = 0 then krsCanonicalProjections n (krsIndex hn hx) v
      else (1 : ℂ^[krsDen n (krsIndex hn hx)] →L[ℂ] ℂ^[krsDen n (krsIndex hn hx)]) -
        krsCanonicalProjections n (krsIndex hn hx) v) := by rfl

@[simp] theorem canonicalProjSumStrategy_measA_zero {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) (v : Fin n) :
    (canonicalProjSumStrategy hn hx).measA v 0 = krsCanonicalProjections n (krsIndex hn hx) v := by
  rw [canonicalProjSumStrategy_measA_def, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

@[simp] theorem canonicalProjSumStrategy_measA_one {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) (v : Fin n) : (canonicalProjSumStrategy hn hx).measA v 1 =
      (1 : ℂ^[krsDen n (krsIndex hn hx)] →L[ℂ] ℂ^[krsDen n (krsIndex hn hx)]) -
        krsCanonicalProjections n (krsIndex hn hx) v := by
  rw [canonicalProjSumStrategy_measA_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]

theorem canonicalProjSumStrategy_measB_def {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) (w : Fin n) (j : Fin 2) :
    (canonicalProjSumStrategy hn hx).measB w j =
      (if j = 0 then matrixToCLM (canonicalProjSumMatrices hn hx w)ᵀ
      else (1 : ℂ^[krsDen n (krsIndex hn hx)] →L[ℂ] ℂ^[krsDen n (krsIndex hn hx)]) -
        matrixToCLM (canonicalProjSumMatrices hn hx w)ᵀ) := by rfl

@[simp] theorem canonicalProjSumStrategy_measB_zero {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) (w : Fin n) : (canonicalProjSumStrategy hn hx).measB w 0 =
      matrixToCLM (canonicalProjSumMatrices hn hx w)ᵀ := by
  rw [canonicalProjSumStrategy_measB_def, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

@[simp] theorem canonicalProjSumStrategy_measB_one {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) (w : Fin n) : (canonicalProjSumStrategy hn hx).measB w 1 =
      (1 : ℂ^[krsDen n (krsIndex hn hx)] →L[ℂ] ℂ^[krsDen n (krsIndex hn hx)]) -
        matrixToCLM (canonicalProjSumMatrices hn hx w)ᵀ := by
  rw [canonicalProjSumStrategy_measB_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]

/-- **Definition 5.2 (L422)**: the canonical synchronous correlation
`p̃_{n,x} ∈ C_q^s(n, 2)` induced by `canonicalProjSumStrategy hn hx`. -/
def canonicalProjSumCorrelation {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n) :
    Corr[n, n, 2, 2] := (canonicalProjSumStrategy hn hx).correlation

theorem canonicalProjSumCorrelation_def {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) : canonicalProjSumCorrelation hn hx =
      (canonicalProjSumStrategy hn hx).correlation := by rfl

theorem canonicalProjSumStrategy_correlation {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) : (canonicalProjSumStrategy hn hx).correlation =
      canonicalProjSumCorrelation hn hx := by rfl

private lemma canonicalProjSumCorrelation_eq_re_trace {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) (v w : Fin n) (i j : Fin 2) :
    let d := krsDen n (krsIndex hn hx)
    let A : Mat[d, d] :=
      if i = 0 then canonicalProjSumMatrices hn hx v else 1 - canonicalProjSumMatrices hn hx v
    let B : Mat[d, d] :=
      if j = 0 then canonicalProjSumMatrices hn hx w else 1 - canonicalProjSumMatrices hn hx w
    canonicalProjSumCorrelation hn hx v w i j = ((1 / (d : ℂ)) * (A * B).trace).re := by
  have hd : 0 < krsDen n (krsIndex hn hx) := (krsIndex_spec hn hx).2.2.1
  rw [canonicalProjSumCorrelation_def, QuantumStrategy.correlation_apply,
    canonicalProjSumStrategy_state]
  have hA : (canonicalProjSumStrategy hn hx).measA v i = matrixToCLM
      (if i = 0 then canonicalProjSumMatrices hn hx v
        else 1 - canonicalProjSumMatrices hn hx v) := by
    rw [canonicalProjSumStrategy_measA_def, apply_ite matrixToCLM, matrixToCLM_sub,
      matrixToCLM_one, matrixToCLM_canonicalProjSumMatrices]
  have hB : (canonicalProjSumStrategy hn hx).measB w j = matrixToCLM
      (if j = 0 then canonicalProjSumMatrices hn hx w
        else 1 - canonicalProjSumMatrices hn hx w)ᵀ := by
    rw [canonicalProjSumStrategy_measB_def, apply_ite Matrix.transpose, Matrix.transpose_sub,
      Matrix.transpose_one, apply_ite matrixToCLM, matrixToCLM_sub, matrixToCLM_one]
  rw [hA, hB, matrixToCLM_def, matrixToCLM_def]
  have hpair := inner_maxEntangledState_tensorL hd
    (if i = 0 then canonicalProjSumMatrices hn hx v else 1 - canonicalProjSumMatrices hn hx v)
    (if j = 0 then canonicalProjSumMatrices hn hx w else 1 - canonicalProjSumMatrices hn hx w)ᵀ
  rw [Matrix.transpose_transpose] at hpair
  change (⟪maxEntangledState (krsDen n (krsIndex hn hx)),
    tpL _ _ (maxEntangledState (krsDen n (krsIndex hn hx)))⟫_ℂ).re = _
  rw [hpair]

theorem isSynchronousCorrelation_canonicalProjSumCorrelation {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) :
    IsSynchronousCorrelation (canonicalProjSumCorrelation hn hx) := by
  rw [isSynchronousCorrelation_iff]; intro v i j hij
  rw [canonicalProjSumCorrelation_eq_re_trace hn hx v v i j]
  have hp := (canonicalProjSumMatrices_isStarProjection hn hx v).isIdempotentElem.eq
  fin_cases i <;> fin_cases j <;> simp_all [Matrix.mul_sub, Matrix.sub_mul]

theorem mem_synchronousQuantumCorrelations_canonicalProjSumCorrelation {n : ℕ} {x : ℝ}
    (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n) :
    canonicalProjSumCorrelation hn hx ∈ SynchronousQuantumCorrelations n 2 :=
  mem_synchronousQuantumCorrelations_iff.mpr
    ⟨mem_quantumCorrelations_iff.mpr ⟨canonicalProjSumStrategy hn hx, rfl⟩,
      isSynchronousCorrelation_canonicalProjSumCorrelation hn hx⟩

end CanonicalStrategy

section MatrixGenerationAndTrace

/-- **Lemma 5.3 (part 1, L431)**:
`ProjectionSumAlgebra n x ≃* M_d(ℂ)`. -/
def projectionSumAlgebra_equiv_matrix {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) :
    ProjectionSumAlgebra n x ≃⋆ₐ[ℂ]
      CStarMatrix (Fin (krsDen n (krsIndex hn hx))) (Fin (krsDen n (krsIndex hn hx))) ℂ :=
  krsCStarEquiv hn hx

private lemma freeStarAlgebra_hom_mem_adjoin {n d : ℕ} (R : Fin n → Mat[d, d])
    (ψ : FreeStarAlgebra (Fin n) →⋆ₐ[ℂ] Mat[d, d])
    (hψ : ∀ v : Fin n, ψ (FreeStarAlgebra.of v) = R v) (a : FreeStarAlgebra (Fin n)) :
    ψ a ∈ StarAlgebra.adjoin ℂ (Set.range R) := by
  let S := StarAlgebra.adjoin ℂ (Set.range R)
  induction a using FreeStarAlgebra.induction_linear with
  | zero => rw [map_zero]; exact zero_mem S
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | single_case w c =>
    rw [← mul_one c, ← FreeStarAlgebra.smul_single, map_smul]; refine S.smul_mem ?_ c
    induction w using FreeMonoid.inductionOn with
    | one => rw [← FreeStarAlgebra.one_def, map_one]; exact one_mem S
    | of g => cases g with
      | inl v =>
        rw [← FreeStarAlgebra.of_def, hψ v]
        exact StarAlgebra.subset_adjoin ℂ (Set.range R) (Set.mem_range_self v)
      | inr v =>
        rw [← FreeStarAlgebra.star_of, map_star, hψ v]
        exact star_mem (StarAlgebra.subset_adjoin ℂ (Set.range R) (Set.mem_range_self v))
    | mul u₁ u₂ hu₁ hu₂ =>
      rw [← mul_one (1 : ℂ), ← FreeStarAlgebra.single_mul_single, map_mul]; exact mul_mem hu₁ hu₂

/-- **Lemma 5.3 (part 2, L431–436)**: any `n` orthogonal projections in
`M_d(ℂ)` (`d = krsDen n (krsIndex hn hx)`) summing to `x • 1` generate `M_d(ℂ)` as a complex
`*`-algebra. -/
theorem starAlgebra_adjoin_eq_top_of_projSum {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n)
    {R : Fin n → Mat[krsDen n (krsIndex hn hx), krsDen n (krsIndex hn hx)]}
    (hR_proj : ∀ v : Fin n, IsStarProjection (R v))
    (hR_sum : ∑ v : Fin n, R v = (x : ℂ) • 1) :
    StarAlgebra.adjoin ℂ (Set.range R) = ⊤ := by
  let d := krsDen n (krsIndex hn hx); have hd_pos : 0 < d := (krsIndex_spec hn hx).2.2.1
  let e : ProjectionSumAlgebra n x ≃⋆ₐ[ℂ] Mat[d, d] :=
    (krsCStarEquiv hn hx).trans CStarMatrix.ofMatrixStarAlgEquiv.symm
  let R_clm : Fin n → ℂ^[d] →L[ℂ] ℂ^[d] := fun v ↦ matrixToCLM (R v)
  have hR_clm_proj : ∀ v, IsStarProjection (R_clm v) :=
    fun v ↦ isStarProjection_matrixToCLM_iff.mpr (hR_proj v)
  have hR_clm_sum : ∑ v : Fin n, R_clm v = (x : ℂ) • idCLM[d] := by
    dsimp only [R_clm]; rw [← matrixToCLM_sum, hR_sum, matrixToCLM_smul, matrixToCLM_one]
  let π := ProjectionSumAlgebra.lift R_clm hR_clm_proj hR_clm_sum
  let φ : ProjectionSumAlgebra n x →⋆ₐ[ℂ] Mat[d, d] :=
    (clmToMatrixStarAlgEquiv d).toStarAlgHom.comp π
  have hφ_gen : ∀ v : Fin n, φ (ProjectionSumAlgebra.gen n x v) = R v := fun v ↦ by
    change clmToMatrix (π (ProjectionSumAlgebra.gen n x v)) = R v
    rw [ProjectionSumAlgebra.lift_gen, clmToMatrix_matrixToCLM]
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]; intro a ha; by_contra ha0
    let M : Mat[d, d] := e a
    have hM0 : M ≠ 0 := fun hM ↦ ha0 (e.injective (hM.trans (map_zero e).symm))
    obtain ⟨i₀, j₀, hMij⟩ : ∃ i₀ j₀ : Fin d, M i₀ j₀ ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hM0 (Matrix.ext fun i j ↦ hnone i j)
    let u : Fin d → Mat[d, d] := fun r ↦ (M i₀ j₀)⁻¹ • Matrix.single r i₀ (1 : ℂ)
    let w : Fin d → Mat[d, d] := fun r ↦ Matrix.single j₀ r (1 : ℂ)
    have h1_mat : ∑ r : Fin d, u r * M * w r = (1 : Mat[d, d]) := by
      have hterm : ∀ r : Fin d, u r * M * w r = Matrix.single r r (1 : ℂ) := fun r ↦ by
        simp only [u, w, Matrix.smul_mul, single_mul_mat_mul_single, smul_smul,
          inv_mul_cancel₀ hMij, one_smul]
      ext a b; simp only [hterm, Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp [Finset.sum_ite_eq']
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
        exact Finset.sum_eq_zero fun r _ ↦
          ite_eq_right_iff.mpr fun h ↦ absurd (h.1.symm.trans h.2) hab
    have h1_alg :
        (1 : ProjectionSumAlgebra n x) = ∑ r : Fin d, e.symm (u r) * a * e.symm (w r) := by
      apply e.injective; rw [map_one, map_sum, ← h1_mat]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      change u r * e a * w r = e (e.symm (u r) * a * e.symm (w r)); simp [map_mul]
    have h1_eq_0 : (1 : Mat[d, d]) = 0 := by rw [← map_one φ, h1_alg, map_sum]; simp [map_mul, ha]
    exact absurd (congr_fun₂ h1_eq_0 ⟨0, hd_pos⟩ ⟨0, hd_pos⟩) (by simp)
  let _ : FiniteDimensional ℂ (ProjectionSumAlgebra n x) :=
    e.symm.toAlgEquiv.toLinearEquiv.finiteDimensional
  have hφ_surj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.toLinearMap)
      e.toAlgEquiv.toLinearEquiv.finrank_eq).mp hφ_inj
  have hS_closed : IsClosed ((StarAlgebra.adjoin ℂ (Set.range R) : StarSubalgebra ℂ Mat[d, d]) :
      Set Mat[d, d]) := Submodule.isClosed_of_finiteDimensional
    (StarAlgebra.adjoin ℂ (Set.range R)).toSubalgebra.toSubmodule
  let ψ : FreeStarAlgebra (Fin n) →⋆ₐ[ℂ] Mat[d, d] :=
    φ.comp (UniversalCStarAlgebra.toStarAlgHom (Fin n) (fun _ ↦ 1) (projectionSumRelations n x))
  have hψ_gen : ∀ v : Fin n, ψ (FreeStarAlgebra.of v) = R v := fun v ↦ by
    change φ (UniversalCStarAlgebra.toStarAlgHom _ _ _ (FreeStarAlgebra.of v)) = R v
    rw [← UniversalCStarAlgebra.gen_def, ← ProjectionSumAlgebra.gen_def, hφ_gen v]
  rw [eq_top_iff]; rintro M -; obtain ⟨b, rfl⟩ := hφ_surj M
  exact UniversalCStarAlgebra.induction_on b
    (hS_closed.preimage φ.toLinearMap.continuous_of_finiteDimensional) fun a ↦
    freeStarAlgebra_hom_mem_adjoin R ψ hψ_gen a

private lemma exists_perm_map_two {n : ℕ} {v₁ w₁ v₂ w₂ : Fin n} (h₁ : v₁ ≠ w₁) (h₂ : v₂ ≠ w₂) :
    ∃ σ : Equiv.Perm (Fin n), σ v₁ = v₂ ∧ σ w₁ = w₂ := by
  let σ₁ := Equiv.swap v₁ v₂
  by_cases hsw : σ₁ w₁ = w₂
  · exact ⟨σ₁, Equiv.swap_apply_left v₁ v₂, hsw⟩
  · refine ⟨Equiv.swap (σ₁ w₁) w₂ * σ₁, ?_, by simp⟩
    have hne1 : v₂ ≠ σ₁ w₁ := fun h ↦ h₁ (σ₁.injective ((Equiv.swap_apply_left v₁ v₂).trans h))
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne1 h₂]

private lemma unitary_conj_of_perm_projSum {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n)
    {R : Fin n → Mat[krsDen n (krsIndex hn hx), krsDen n (krsIndex hn hx)]}
    (hR_proj : ∀ v : Fin n, IsStarProjection (R v))
    (hR_sum : ∑ v : Fin n, R v = (x : ℂ) • 1) (σ : Equiv.Perm (Fin n)) :
    ∃ M : Mat[krsDen n (krsIndex hn hx), krsDen n (krsIndex hn hx)],
      M * Mᴴ = 1 ∧ Mᴴ * M = 1 ∧ ∀ u : Fin n, R (σ u) = M * R u * Mᴴ := by
  let l := krsIndex hn hx; let d := krsDen n l
  have hspec := krsIndex_spec hn hx; have hvalid := krsIndex_valid hn hx
  let T : Fin n → ℂ^[d] →L[ℂ] ℂ^[d] := fun u ↦ matrixToCLM (R u)
  let T' : Fin n → ℂ^[d] →L[ℂ] ℂ^[d] := fun u ↦ T (σ u)
  have hT1 : ∀ u, IsStarProjection (T u) := fun u ↦ isStarProjection_matrixToCLM_iff.mpr (hR_proj u)
  have hT2 : ∑ u : Fin n, T u = (x : ℂ) • idCLM[d] := by
    rw [← matrixToCLM_sum, hR_sum, matrixToCLM_smul, matrixToCLM_one]
  have hT'2 : ∑ u : Fin n, T' u = (x : ℂ) • idCLM[d] := by
    change ∑ u : Fin n, T (σ u) = _; rw [Fintype.sum_equiv σ _ T (fun _ ↦ rfl)]; exact hT2
  let π₁ := ProjectionSumAlgebra.lift T hT1 hT2
  let π₂ := ProjectionSumAlgebra.lift T' (fun u ↦ hT1 (σ u)) hT'2
  obtain ⟨U₁, hU₁⟩ := exists_unitary_intertwiner_of_isIrreducible_projectionSum hn hx π₁
    (isIrreducible_lift_of_eq_scalar hvalid hspec.2.1 hT1 hT2)
  obtain ⟨U₂, hU₂⟩ := exists_unitary_intertwiner_of_isIrreducible_projectionSum hn hx π₂
    (isIrreducible_lift_of_eq_scalar hvalid hspec.2.1 (fun u ↦ hT1 (σ u)) hT'2)
  let W : ℂ^[d] ≃ₗᵢ[ℂ] ℂ^[d] := U₁.trans U₂.symm
  let Wclm : ℂ^[d] →L[ℂ] ℂ^[d] := W.toLinearIsometry.toContinuousLinearMap
  let M : Mat[d, d] := clmToMatrix Wclm
  have hW_adj : W.symm.toLinearIsometry.toContinuousLinearMap = Wclm.adjoint := by
    apply ContinuousLinearMap.ext; intro ξ; apply ext_inner_left ℂ; intro η
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪η, W.symm ξ⟫_ℂ = ⟪W η, ξ⟫_ℂ; rw [← W.inner_map_map η (W.symm ξ), W.apply_symm_apply]
  have hMMH : M * Mᴴ = 1 := by
    rw [← clmToMatrix_adjoint, ← hW_adj, ← clmToMatrix_comp, ← clmToMatrix_one d]
    congr 1; ext ξ; simp [Wclm, W.apply_symm_apply]
  have hMHM : Mᴴ * M = 1 := by
    rw [← clmToMatrix_adjoint, ← hW_adj, ← clmToMatrix_comp, ← clmToMatrix_one d]
    congr 1; ext ξ; simp [Wclm, W.symm_apply_apply]
  refine ⟨M, hMMH, hMHM, fun u ↦ ?_⟩
  have hW_inter : ∀ ξ : ℂ^[d], W (T u ξ) = T (σ u) (W ξ) := fun ξ ↦ by
    let a := ProjectionSumAlgebra.gen n x u
    have h1 := hU₁ a ξ; have h2 := hU₂ a (W ξ); have hW_eq : W ξ = U₂.symm (U₁ ξ) := rfl
    rw [hW_eq, U₂.apply_symm_apply] at h2
    have h12 : U₂.symm (U₁ (π₁ a ξ)) = π₂ a (W ξ) := by
      apply U₂.injective; rw [U₂.apply_symm_apply, h1, ← h2, hW_eq]
    rw [ProjectionSumAlgebra.lift_gen, ProjectionSumAlgebra.lift_gen] at h12; exact h12
  have hmat := congrArg clmToMatrix (by
    ext ξ i; exact congrArg (fun y : ℂ^[d] ↦ y i) (hW_inter ξ) :
    Wclm.comp (T u) = (T (σ u)).comp Wclm)
  rw [clmToMatrix_comp, clmToMatrix_comp] at hmat
  have hMP : M * R u = R (σ u) * M := by simpa [M, T, clmToMatrix_matrixToCLM] using hmat
  calc R (σ u) = R (σ u) * (M * Mᴴ) := by rw [hMMH, Matrix.mul_one]
    _ = (M * R u) * Mᴴ := by rw [← Matrix.mul_assoc, hMP]

/-- **Lemma 5.4 (part 1, `(5.4)`, L440–446)**:
normalized trace formula `tr_d(R_v R_w)` for projections in `M_d(ℂ)` summing to `x • 1`. -/
theorem const_trace_projSum_canonical {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n)
    {R : Fin n → Mat[krsDen n (krsIndex hn hx), krsDen n (krsIndex hn hx)]}
    (hR_proj : ∀ v : Fin n, IsStarProjection (R v))
    (hR_sum : ∑ v : Fin n, R v = (x : ℂ) • 1) (v w : Fin n) :
    (R v * R w).trace / (krsDen n (krsIndex hn hx) : ℂ) =
      if v = w then (x : ℂ) / n else (x : ℂ) * ((x : ℂ) - 1) / (n * (n - 1)) := by
  let d := krsDen n (krsIndex hn hx); have hd_pos : 0 < d := (krsIndex_spec hn hx).2.2.1
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : ((n : ℂ) - 1) ≠ 0 := by have : (3 : ℂ) ≤ n := Nat.cast_le.mpr hn; linarith
  have htr_eq : ∀ a b : Fin n, (R a).trace = (R b).trace := fun a b ↦ by
    obtain ⟨M, _, hMHM, hconj⟩ := unitary_conj_of_perm_projSum hn hx hR_proj hR_sum (Equiv.swap a b)
    have ha := hconj a; rw [Equiv.swap_apply_left] at ha
    rw [ha, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hMHM, Matrix.one_mul]
  have htr_single : ∀ a : Fin n, (R a).trace = (d : ℂ) * (x : ℂ) / n := fun a ↦ by
    have hsum_tr := congrArg Matrix.trace hR_sum
    rw [Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      at hsum_tr
    have hsum_a : ∑ u : Fin n, (R u).trace = (n : ℂ) * (R a).trace := by
      simp_rw [htr_eq _ a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_a] at hsum_tr; apply mul_left_cancel₀ hn_ne; rw [hsum_tr, mul_div_cancel₀ _ hn_ne,
      mul_comm]
  by_cases hvw : v = w
  · subst hvw
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, (hR_proj v).isIdempotentElem.eq, htr_single v]
    change ((d : ℂ) * (x : ℂ) / n) / (d : ℂ) = _; field_simp [hd_ne, hn_ne]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hvw h).elim]
    have htr_pair : ∀ v₁ w₁ v₂ w₂ : Fin n, v₁ ≠ w₁ → v₂ ≠ w₂ →
        (R v₁ * R w₁).trace = (R v₂ * R w₂).trace := fun v₁ w₁ v₂ w₂ h₁ h₂ ↦ by
      obtain ⟨σ, hσ1, hσ2⟩ := exists_perm_map_two h₁ h₂
      obtain ⟨M, _, hMHM, hconj⟩ := unitary_conj_of_perm_projSum hn hx hR_proj hR_sum σ
      rw [← hσ1, hconj v₁, ← hσ2, hconj w₁]; symm
      calc (M * R v₁ * Mᴴ * (M * R w₁ * Mᴴ)).trace
          = (M * (R v₁ * R w₁) * Mᴴ).trace := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Mᴴ M, hMHM, Matrix.one_mul]
        _ = (R v₁ * R w₁).trace := by
              rw [Matrix.trace_mul_comm _ Mᴴ, ← Matrix.mul_assoc Mᴴ M, hMHM, Matrix.one_mul]
    have hsq_tr := congrArg Matrix.trace (show (∑ a : Fin n, R a) * (∑ b : Fin n, R b) =
        ((x : ℂ) ^ 2) • (1 : Mat[d, d]) by
      rw [hR_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, sq])
    rw [Finset.sum_mul] at hsq_tr; simp_rw [Finset.mul_sum, Matrix.trace_sum] at hsq_tr
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at hsq_tr
    have hrow : ∀ a : Fin n, ∑ b : Fin n, (R a * R b).trace =
        (d : ℂ) * (x : ℂ) / n + ((n : ℂ) - 1) * (R v * R w).trace := fun a ↦ by
      rw [← Finset.add_sum_erase Finset.univ (fun b ↦ (R a * R b).trace) (Finset.mem_univ a)]
      congr 1
      · rw [(hR_proj a).isIdempotentElem.eq, htr_single a]
      · have hconst : ∀ b ∈ Finset.univ.erase a, (R a * R b).trace = (R v * R w).trace :=
          fun b hb ↦ htr_pair a b v w (Finset.ne_of_mem_erase hb).symm hvw
        rw [Finset.sum_congr rfl hconst, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsq_tr
    have hmul : (n : ℂ) * ((n : ℂ) - 1) * (R v * R w).trace =
        (d : ℂ) * (x : ℂ) * ((x : ℂ) - 1) := by
      have hcancel : (n : ℂ) * ((d : ℂ) * (x : ℂ) / n) = (d : ℂ) * (x : ℂ) := by field_simp [hn_ne]
      dsimp only [d] at hsq_tr hcancel ⊢; linear_combination hsq_tr - hcancel
    apply mul_left_cancel₀ (mul_ne_zero hn_ne hn1_ne)
    change (n : ℂ) * ((n : ℂ) - 1) * ((R v * R w).trace / (d : ℂ)) = _
    have hdiv : (n : ℂ) * ((n : ℂ) - 1) * ((R v * R w).trace / (d : ℂ)) =
        ((n : ℂ) * ((n : ℂ) - 1) * (R v * R w).trace) / (d : ℂ) := by ring
    rw [hdiv, hmul]; field_simp [hd_ne, hn_ne, hn1_ne]

/-- **Lemma 5.4 (part 2, L446 & L464)**: constant-trace formulas in
arbitrary matrix dimension `k : ℕ`. -/
theorem const_trace_projSum {n k : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n)
    {R : Fin n → Mat[k, k]} (hR_proj : ∀ v : Fin n, IsStarProjection (R v))
    (hR_sum : ∑ v : Fin n, R v = (x : ℂ) • 1) :
    (∀ v w : Fin n, (R v).trace = (R w).trace) ∧
      (∀ v₁ w₁ v₂ w₂ : Fin n, v₁ ≠ w₁ → v₂ ≠ w₂ → (R v₁ * R w₁).trace = (R v₂ * R w₂).trace) ∧
      (∀ v w : Fin n, (R v * R w).trace =
        (k : ℂ) * (if v = w then (x : ℂ) / n else (x : ℂ) * ((x : ℂ) - 1) / (n * (n - 1)))) := by
  let l := krsIndex hn hx; let d := krsDen n l; have hspec := krsIndex_spec hn hx
  have hd_pos : 0 < d := hspec.2.2.1; have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let R_clm : Fin n → ℂ^[k] →L[ℂ] ℂ^[k] := fun v ↦ matrixToCLM (R v)
  have hR_clm : IsProjectionSumFamily ℂ^[k] n (krsScalar n l) R_clm := by
    refine ⟨fun v ↦ isStarProjection_matrixToCLM_iff.mpr (hR_proj v), ?_⟩
    rw [← matrixToCLM_sum, hR_sum, matrixToCLM_smul, matrixToCLM_one, ← hspec.2.1]
  obtain ⟨K, _, _, _, U, hU⟩ :=
    krs_decomp_of_isProjectionSumFamily (krsIndex_valid hn hx) R_clm hR_clm
  let e₀ : ℂ^[d] := eFun[d] ⟨0, hd_pos⟩
  have he₀_norm : ‖e₀‖ ≠ 0 := by rw [(eFun[d]).orthonormal.1 ⟨0, hd_pos⟩]; exact one_ne_zero
  have _ : FiniteDimensional ℂ (ℂ^[d] ⊗[ℂ] K) := U.toLinearEquiv.finiteDimensional
  let emb : K →ₗ[ℂ] ℂ^[d] ⊗[ℂ] K :=
    ⟨⟨fun m ↦ e₀ ⊗ₜ[ℂ] m, TensorProduct.tmul_add e₀⟩,
      fun c m ↦ TensorProduct.tmul_smul c e₀ m⟩
  have _ : FiniteDimensional ℂ K :=
    FiniteDimensional.of_injective emb ((injective_iff_map_eq_zero emb).2 fun m hm ↦ by
      have hn0 : ‖e₀ ⊗ₜ[ℂ] m‖ = 0 := by rw [show e₀ ⊗ₜ[ℂ] m = 0 from hm, norm_zero]
      rwa [TensorProduct.norm_tmul, mul_eq_zero, or_iff_right he₀_norm, norm_eq_zero] at hn0)
  let m := Module.finrank ℂ K
  have hdim_k : k = d * m := by
    have h1 := U.toLinearEquiv.finrank_eq
    rwa [finrank_euclideanSpace_fin, Module.finrank_tensorProduct, finrank_euclideanSpace_fin] at h1
  let bK := stdOrthonormalBasis ℂ K; let bTens := (eFun[d]).tensorProduct bK
  let b : OrthonormalBasis (Fin d × Fin m) ℂ ℂ^[k] := bTens.map U.symm
  have htrace_prod : ∀ v w : Fin n, (R v * R w).trace = (m : ℂ) *
      (canonicalProjSumMatrices hn hx v * canonicalProjSumMatrices hn hx w).trace := by
    intro v w
    rw [matrix_trace_eq_linearMap_trace (R v * R w), LinearMap.trace_eq_sum_inner _ b,
      Fintype.sum_prod_type]
    have hterm : ∀ i : Fin d, ∀ j : Fin m,
        ⟪b (i, j), (matrixToCLM (R v * R w)).toLinearMap (b (i, j))⟫_ℂ =
          ⟪eFun[d] i, matrixToCLM (canonicalProjSumMatrices hn hx v *
            canonicalProjSumMatrices hn hx w) (eFun[d] i)⟫_ℂ := fun i j ↦ by
      have hLHS :
          (matrixToCLM (R v * R w)).toLinearMap (b (i, j)) = R_clm v (R_clm w (b (i, j))) := by
        rw [ContinuousLinearMap.coe_coe, matrixToCLM_mul, ContinuousLinearMap.comp_apply]
      have hU_apply : U (R_clm v (R_clm w (b (i, j)))) =
          tpL (matrixToCLM (canonicalProjSumMatrices hn hx v *
            canonicalProjSumMatrices hn hx w)) 1 (U (b (i, j))) := by
        rw [hU v (R_clm w (b (i, j))), hU w (b (i, j)), matrixToCLM_mul,
          matrixToCLM_canonicalProjSumMatrices, matrixToCLM_canonicalProjSumMatrices,
          ← ContinuousLinearMap.comp_apply, ← TensorProduct.mapL_comp,
          show (1 : K →L[ℂ] K).comp 1 = 1 from ContinuousLinearMap.ext fun _ ↦ rfl]
      rw [hLHS, ← U.inner_map_map (b (i, j)) _, hU_apply]
      have hbi : U (b (i, j)) = (eFun[d] i) ⊗ₜ[ℂ] (bK j) := by
        simp [b, bTens, OrthonormalBasis.map_apply, OrthonormalBasis.tensorProduct_apply,
          U.apply_symm_apply]
      rw [hbi, TensorProduct.mapL_tmul, one_apply_eq_self, TensorProduct.inner_tmul,
        orthonormal_iff_ite.mp bK.orthonormal j j, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]; congr 1
    exact ((matrix_trace_eq_linearMap_trace _).trans
      (LinearMap.trace_eq_sum_inner _ eFun[d])).symm
  have hcanon := fun v w ↦ const_trace_projSum_canonical hn hx
    (canonicalProjSumMatrices_isStarProjection hn hx) (canonicalProjSumMatrices_sum hn hx) v w
  have hmain : ∀ v w : Fin n, (R v * R w).trace =
      (k : ℂ) * (if v = w then (x : ℂ) / n else (x : ℂ) * ((x : ℂ) - 1) / (n * (n - 1))) := by
    intro v w; rw [htrace_prod v w, hdim_k, Nat.cast_mul, ← hcanon v w]
    change (m : ℂ) * _ = ((d : ℂ) * (m : ℂ)) * (_ / (d : ℂ)); field_simp [hd_ne]
  refine ⟨fun v w ↦ ?_, fun v₁ w₁ v₂ w₂ h₁ h₂ ↦ ?_, hmain⟩
  · rw [← (hR_proj v).isIdempotentElem.eq, ← (hR_proj w).isIdempotentElem.eq, hmain v v, hmain w w,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  · rw [hmain v₁ w₁, hmain v₂ w₂, ite_eq_right_iff.mpr fun h ↦ (h₁ h).elim,
      ite_eq_right_iff.mpr fun h ↦ (h₂ h).elim]

end MatrixGenerationAndTrace

section CorrelationTable

/-- **Remark 5.5 (`(5.5)`, L469–472)**: exact formula for `p̃_{n,x}(0, 0 | v, w)`
(paper's `p̃_{n,x}(1, 1 | v, w)`). -/
theorem canonicalProjSumCorrelation_one_one {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) (v w : Fin n) :
    canonicalProjSumCorrelation hn hx v w 0 0 =
      if v = w then x / n else x * (x - 1) / (n * (n - 1)) := by
  rw [canonicalProjSumCorrelation_eq_re_trace hn hx v w 0 0]; simp only [↓reduceIte]
  have htr := const_trace_projSum_canonical hn hx
    (canonicalProjSumMatrices_isStarProjection hn hx) (canonicalProjSumMatrices_sum hn hx) v w
  rw [one_div_mul_eq_div, htr]
  by_cases hvw : v = w <;> simp only [hvw, ↓reduceIte] <;> norm_cast

private lemma re_trace_div_canonicalProjSumMatrix {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) (v : Fin n) :
    ((1 / (krsDen n (krsIndex hn hx) : ℂ)) * (canonicalProjSumMatrices hn hx v).trace).re =
      x / n := by
  have hp := (canonicalProjSumMatrices_isStarProjection hn hx v).isIdempotentElem.eq
  have htr := const_trace_projSum_canonical hn hx
    (canonicalProjSumMatrices_isStarProjection hn hx) (canonicalProjSumMatrices_sum hn hx) v v
  rw [hp, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at htr
  rw [one_div_mul_eq_div, htr]; norm_cast

/-- **Remark 5.5 (`(5.5)`, L473–479)**: complete correlation table of `p̃_{n,x}` for
all output pairs `(i, j) : Fin 2 × Fin 2` in both cases `v = w` and `v ≠ w`. -/
theorem canonicalProjSumCorrelation_table {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) (v w : Fin n) :
    (v = w →
      canonicalProjSumCorrelation hn hx v w 0 0 = x / n ∧
      canonicalProjSumCorrelation hn hx v w 0 1 = 0 ∧
      canonicalProjSumCorrelation hn hx v w 1 0 = 0 ∧
      canonicalProjSumCorrelation hn hx v w 1 1 = 1 - canonicalProjSumCorrelation hn hx v w 0 0) ∧
    (v ≠ w →
      canonicalProjSumCorrelation hn hx v w 0 0 = x * (x - 1) / (n * (n - 1)) ∧
      canonicalProjSumCorrelation hn hx v w 0 1 =
        x / n - canonicalProjSumCorrelation hn hx v w 0 0 ∧
      canonicalProjSumCorrelation hn hx v w 1 0 =
        x / n - canonicalProjSumCorrelation hn hx v w 0 0 ∧
      canonicalProjSumCorrelation hn hx v w 1 1 =
        1 - 2 * x / n + canonicalProjSumCorrelation hn hx v w 0 0) := by
  have hd_pos : 0 < krsDen n (krsIndex hn hx) := (krsIndex_spec hn hx).2.2.1
  have hd_ne : (krsDen n (krsIndex hn hx) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have h00 := canonicalProjSumCorrelation_one_one hn hx v w
  have h1 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : canonicalProjSumCorrelation hn hx v w 0 1 =
      x / n - canonicalProjSumCorrelation hn hx v w 0 0 := by
    rw [canonicalProjSumCorrelation_eq_re_trace hn hx v w 0 1,
      canonicalProjSumCorrelation_eq_re_trace hn hx v w 0 0,
      ← re_trace_div_canonicalProjSumMatrix hn hx v]
    simp only [↓reduceIte, h1, Matrix.mul_one, Matrix.trace_sub, mul_sub, Complex.sub_re]
  have h10 : canonicalProjSumCorrelation hn hx v w 1 0 =
      x / n - canonicalProjSumCorrelation hn hx v w 0 0 := by
    rw [canonicalProjSumCorrelation_eq_re_trace hn hx v w 1 0,
      canonicalProjSumCorrelation_eq_re_trace hn hx v w 0 0,
      ← re_trace_div_canonicalProjSumMatrix hn hx w]
    simp only [↓reduceIte, h1, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, mul_sub,
      Complex.sub_re]
  have h11 : canonicalProjSumCorrelation hn hx v w 1 1 =
      1 - 2 * x / n + canonicalProjSumCorrelation hn hx v w 0 0 := by
    rw [canonicalProjSumCorrelation_eq_re_trace hn hx v w 1 1,
      canonicalProjSumCorrelation_eq_re_trace hn hx v w 0 0]
    simp only [↓reduceIte, h1, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, Matrix.trace_sub,
      Matrix.trace_one, Fintype.card_fin, mul_sub, Complex.sub_re]
    rw [show ((1 / (krsDen n (krsIndex hn hx) : ℂ)) * (krsDen n (krsIndex hn hx) : ℂ)).re = 1 by
      rw [one_div_mul_cancel hd_ne, Complex.one_re], re_trace_div_canonicalProjSumMatrix hn hx v,
      re_trace_div_canonicalProjSumMatrix hn hx w]; ring
  refine ⟨fun hvw ↦ ?_, fun hvw ↦ ?_⟩
  · subst hvw; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at h00
    exact ⟨h00, by rw [h01, h00, sub_self], by rw [h10, h00, sub_self], by rw [h11, h00]; ring⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ (hvw h).elim] at h00; exact ⟨h00, h01, h10, h11⟩

theorem sum_canonicalProjSumCorrelation_diag {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) : ∑ v : Fin n, canonicalProjSumCorrelation hn hx v v 0 0 = x := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [canonicalProjSumCorrelation_one_one hn hx, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hn_ne]

theorem sum_canonicalProjSumCorrelation_all {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) :
    ∑ v : Fin n, ∑ w : Fin n, canonicalProjSumCorrelation hn hx v w 0 0 = x ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : ((n : ℝ) - 1) ≠ 0 := by have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have hrow : ∀ v : Fin n,
      ∑ w : Fin n, canonicalProjSumCorrelation hn hx v w 0 0 = x ^ 2 / n := fun v ↦ by
    rw [← Finset.add_sum_erase Finset.univ (fun w ↦ canonicalProjSumCorrelation hn hx v w 0 0)
      (Finset.mem_univ v), (canonicalProjSumCorrelation_table hn hx v v).1 rfl |>.1]
    have hconst : ∀ w ∈ Finset.univ.erase v,
        canonicalProjSumCorrelation hn hx v w 0 0 = x * (x - 1) / (n * (n - 1)) := fun w hw ↦
      (canonicalProjSumCorrelation_table hn hx v w).2 (Finset.ne_of_mem_erase hw).symm |>.1
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp [hn_ne, hn1_ne]; ring
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_ne]

theorem canonicalProjSumStrategy_marginalA_zero {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) (v : Fin n) :
    (canonicalProjSumStrategy hn hx).marginalA v 0 = x / n := by
  rw [(canonicalProjSumStrategy hn hx).marginalA_eq_sum v v 0, Fin.sum_univ_two,
    canonicalProjSumStrategy_correlation]
  obtain ⟨h00, h01, _, _⟩ := (canonicalProjSumCorrelation_table hn hx v v).1 rfl
  rw [h00, h01, add_zero]

theorem sum_canonicalProjSumStrategy_marginalA_zero {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) :
    ∑ v : Fin n, (canonicalProjSumStrategy hn hx).marginalA v 0 = x := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [canonicalProjSumStrategy_marginalA_zero hn hx, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; field_simp [hn_ne]

end CorrelationTable

section SimplexAndTriangle

theorem div_sub_one_mem_krsSpectrumSet {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) / ((n : ℝ) - 1) ∈ krsSpectrumSet n := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · rw [krsSpectrumSet_three, Set.mem_singleton_iff]; norm_num
  · rw [krsSpectrumSet_of_four_le hn4]; refine ⟨1, ?_⟩
    rw [krsScalar_def, krsNum_succ, krsNum_zero, krsDen_succ, krsDen_zero, krsNum_zero, mul_one,
      Nat.sub_zero, mul_one, Nat.sub_zero, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]

theorem krsDen_krsIndex_div_sub_one {n : ℕ} (hn : 3 ≤ n) :
    krsDen n (krsIndex hn (div_sub_one_mem_krsSpectrumSet hn)) = n - 1 := by
  have hspec := krsIndex_spec hn (div_sub_one_mem_krsSpectrumSet hn)
  rcases eq_or_lt_of_le hn with rfl | hn4
  · rw [hspec.1 rfl, krsDen_three_one]
  · have hx_eq : krsScalar n (krsIndex hn (div_sub_one_mem_krsSpectrumSet hn)) =
        krsScalar n 1 := by
      rw [← hspec.2.1, krsScalar_def, krsNum_succ, krsNum_zero, krsDen_succ, krsDen_zero,
        krsNum_zero, mul_one, Nat.sub_zero, mul_one, Nat.sub_zero,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [(strictMono_krsScalar_of_four_le hn4).injective hx_eq,
      krsDen_succ, krsDen_zero, krsNum_zero, mul_one, Nat.sub_zero]

private lemma clmToMatrix_rankOne_apply {d : ℕ} (u : ℂ^[d]) (i j : Fin d) :
    clmToMatrix (InnerProductSpace.rankOne ℂ u u) i j = u i * star (u j) := by
  have he := congrArg (fun T : ℂ^[d] →L[ℂ] ℂ^[d] ↦ ⟪eFun[d] i, T (eFun[d] j)⟫_ℂ)
    (matrixToCLM_clmToMatrix (InnerProductSpace.rankOne ℂ u u))
  have lhs_eq : ⟪eFun[d] i, InnerProductSpace.rankOne ℂ u u (eFun[d] j)⟫_ℂ = u i * star (u j) := by
    rw [InnerProductSpace.rankOne_apply, inner_smul_right, EuclideanSpace.basisFun_inner,
      ← inner_conj_symm u (eFun[d] j), EuclideanSpace.basisFun_inner, RCLike.star_def, mul_comm]
  have rhs_eq : ⟪eFun[d] i, matrixToCLM (clmToMatrix (InnerProductSpace.rankOne ℂ u u))
      (eFun[d] j)⟫_ℂ = clmToMatrix (InnerProductSpace.rankOne ℂ u u) i j := by
    rw [EuclideanSpace.basisFun_inner, matrixToCLM_basisFun_apply]
  exact rhs_eq.symm.trans (he.trans lhs_eq)

private lemma isStarProjection_rankOne_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {u : H} (hu : ‖u‖ = 1) :
    IsStarProjection (InnerProductSpace.rankOne ℂ u u) := by
  rw [isStarProjection_clm_iff]; refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right,
      starRingEnd_apply]
    rw [← inner_conj_symm x u, mul_comm (⟪u, y⟫_ℂ), ← inner_conj_symm u y]; simp [mul_comm]
  · have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; norm_num
    rw [InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, inner_smul_right, huu,
      mul_one]

private lemma trace_rankOne_mul_rankOne {d : ℕ} (u w : ℂ^[d]) :
    (clmToMatrix (InnerProductSpace.rankOne ℂ u u) *
      clmToMatrix (InnerProductSpace.rankOne ℂ w w)).trace = (‖⟪u, w⟫_ℂ‖ ^ 2 : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, clmToMatrix_rankOne_apply]
  rw [Finset.sum_comm]
  have hsum : ∑ k : Fin d, ∑ i : Fin d, (u i * star (u k)) * (w k * star (w i)) =
      (∑ k : Fin d, star (u k) * w k) * (∑ i : Fin d, star (w i) * u i) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  have h1 : ∑ k : Fin d, star (u k) * w k = ⟪u, w⟫_ℂ := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, Complex.star_def, mul_comm]
  have h2 : ∑ i : Fin d, star (w i) * u i = star ⟪u, w⟫_ℂ := by
    rw [← h1, star_sum]; refine Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  rw [h1, h2, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- **Corollary 5.6 (forward direction, L484–486)**: any `n` projections
in `M_{n-1}(ℂ)` summing to `(n / (n - 1)) I_{n-1}` are rank-1 projections onto unit vectors
`ξ_v` satisfying `|⟪ξ_v, ξ_w⟫| = 1 / (n - 1)` for `v ≠ w`. -/
theorem exists_simplex_vectors_of_projSum {n : ℕ} (hn : 3 ≤ n)
    {R : Fin n → Mat[n - 1, n - 1]} (hR_proj : ∀ v : Fin n, IsStarProjection (R v))
    (hR_sum : ∑ v : Fin n, R v = ((n : ℂ) / ((n : ℂ) - 1)) • 1) :
    ∃ ξ : Fin n → ℂ^[n - 1],
      (∀ v : Fin n, ‖ξ v‖ = 1) ∧
      (∀ v w : Fin n, v ≠ w → ‖⟪ξ v, ξ w⟫_ℂ‖ = 1 / ((n : ℝ) - 1)) ∧
      ∀ v : Fin n, R v = clmToMatrix (InnerProductSpace.rankOne ℂ (ξ v) (ξ v)) := by
  have hx := div_sub_one_mem_krsSpectrumSet hn
  have hx_cast : (((n : ℝ) / ((n : ℝ) - 1) : ℝ) : ℂ) = (n : ℂ) / ((n : ℂ) - 1) := by push_cast; rfl
  have hct := (const_trace_projSum hn hx hR_proj (by rwa [hx_cast])).2.2
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : ((n : ℂ) - 1) ≠ 0 := by have : (3 : ℂ) ≤ n := Nat.cast_le.mpr hn; intro h; linarith
  have htr1 : ∀ v : Fin n, (R v).trace = 1 := fun v ↦ by
    have hv := hct v v
    rw [(hR_proj v).isIdempotentElem.eq, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at hv
    rw [hv, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, hx_cast]; field_simp [hn_ne, hn1_ne]
  have htr_off : ∀ v w : Fin n, v ≠ w → (R v * R w).trace = 1 / ((n : ℂ) - 1) ^ 2 := by
    intro v w hvw; have hvw' := hct v w
    rw [ite_eq_right_iff.mpr fun h ↦ (hvw h).elim, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
      hx_cast] at hvw'
    rw [hvw']; field_simp [hn_ne, hn1_ne]; ring
  have hex_vec : ∀ v : Fin n, ∃ u : ℂ^[n - 1],
      ‖u‖ = 1 ∧ R v = clmToMatrix (InnerProductSpace.rankOne ℂ u u) := fun v ↦ by
    let T := matrixToCLM (R v)
    have hT_proj : IsStarProjection T := isStarProjection_matrixToCLM_iff.mpr (hR_proj v)
    have hT_pos := isPositive_of_isStarProjection hT_proj
    have hT_symm : T.IsSymmetric := hT_pos.isSymmetric
    let b := hT_symm.eigenvectorBasis (finrank_euclideanSpace_fin (n := n - 1))
    let μ := hT_symm.eigenvalues (finrank_euclideanSpace_fin (n := n - 1))
    have hTb : ∀ k, T (b k) = (μ k : ℂ) • b k := fun k ↦ hT_symm.apply_eigenvectorBasis _ k
    have hμ_nonneg : ∀ k, 0 ≤ μ k := fun k ↦ by
      have h0 := hT_pos.re_inner_nonneg_right (b k)
      rw [hTb k, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal k k,
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, mul_one] at h0; simpa using h0
    have hμ_idem : ∀ k, μ k = 0 ∨ μ k = 1 := fun k ↦ by
      have h2 : T (T (b k)) = T (b k) := by rw [← mul_apply_eq_comp, hT_proj.isIdempotentElem.eq]
      rw [hTb k, map_smul, hTb k, smul_smul] at h2
      have hne : b k ≠ 0 := fun hz ↦ by
        have h1 := b.orthonormal.1 k; rw [hz, norm_zero] at h1; exact zero_ne_one h1
      have hsq : μ k * μ k = μ k :=
        Complex.ofReal_injective (by simpa using smul_left_injective ℂ hne h2)
      rcases mul_eq_zero.mp (by linear_combination hsq : μ k * (μ k - 1) = 0) with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    have hsum_μ : ∑ k : Fin (n - 1), μ k = 1 := Complex.ofReal_injective <| by
      have ht : (R v).trace = ∑ k, ⟪b k, T (b k)⟫_ℂ := by
        rw [matrix_trace_eq_linearMap_trace, LinearMap.trace_eq_sum_inner _ b]; rfl
      have hterm : ∀ k, ⟪b k, T (b k)⟫_ℂ = (μ k : ℂ) := fun k ↦ by
        rw [hTb k, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal k k,
          ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, mul_one]
      simp_rw [hterm] at ht; push_cast; rw [← ht, htr1 v]
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, μ k₀ = 1 := by
      by_contra hnone; push Not at hnone
      have h0 : ∀ k, μ k = 0 := fun k ↦ (hμ_idem k).resolve_right (hnone k)
      simp [h0] at hsum_μ
    have huniq : ∀ k, k ≠ k₀ → μ k = 0 := fun k hkk ↦ by
      have hrem : ∑ j ∈ Finset.univ.erase k₀, μ j = 0 := by
        linarith [Finset.add_sum_erase Finset.univ μ (Finset.mem_univ k₀)]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hμ_nonneg j).mp hrem k
        (Finset.mem_erase.mpr ⟨hkk, Finset.mem_univ k⟩)
    refine ⟨b k₀, b.orthonormal.1 k₀, ?_⟩
    apply (clmToMatrixStarAlgEquiv (n - 1)).symm.injective
    change T = matrixToCLM (clmToMatrix (InnerProductSpace.rankOne ℂ (b k₀) (b k₀)))
    rw [matrixToCLM_clmToMatrix]; apply ContinuousLinearMap.ext; intro z
    rw [← b.sum_repr' z, map_sum, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, map_smul, hTb k, InnerProductSpace.rankOne_apply,
      orthonormal_iff_ite.mp b.orthonormal k₀ k]
    by_cases hk : k = k₀
    · subst hk; simp [hk₀]
    · simp [huniq k hk, Ne.symm hk]
  choose ξ hnorm hR_eq using hex_vec
  refine ⟨ξ, hnorm, fun v w hvw ↦ ?_, hR_eq⟩
  have hsq : ‖⟪ξ v, ξ w⟫_ℂ‖ ^ 2 = (1 / ((n : ℝ) - 1)) ^ 2 := Complex.ofReal_injective <| by
    rw [Complex.ofReal_pow, ← trace_rankOne_mul_rankOne, ← hR_eq v, ← hR_eq w, htr_off v w hvw]
    push_cast; field_simp [hn1_ne]
  have hn_pos : (0 : ℝ) ≤ (n : ℝ) - 1 := by have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (one_div_nonneg.mpr hn_pos)).mp hsq

/-- **Corollary 5.6 (converse via Welch bound, L484–486)**: any `n` unit
vectors in `ℂ^{n-1}` with `|⟪ξ_v, ξ_w⟫| = 1 / (n - 1)` for `v ≠ w` induce projections summing to
`(n / (n - 1)) I_{n-1}`. -/
theorem isProjectionSum_of_simplex_vectors {n : ℕ} (hn : 3 ≤ n)
    {ξ : Fin n → ℂ^[n - 1]} (hnorm : ∀ v : Fin n, ‖ξ v‖ = 1)
    (hinner : ∀ v w : Fin n, v ≠ w → ‖⟪ξ v, ξ w⟫_ℂ‖ = 1 / ((n : ℝ) - 1)) :
    (∀ v : Fin n, IsStarProjection (clmToMatrix (InnerProductSpace.rankOne ℂ (ξ v) (ξ v)))) ∧
      ∑ v : Fin n, clmToMatrix (InnerProductSpace.rankOne ℂ (ξ v) (ξ v)) =
        ((n : ℂ) / ((n : ℂ) - 1)) • 1 := by
  let R : Fin n → Mat[n - 1, n - 1] := fun v ↦
    clmToMatrix (InnerProductSpace.rankOne ℂ (ξ v) (ξ v))
  have hR_proj : ∀ v, IsStarProjection (R v) := fun v ↦
    isStarProjection_clmToMatrix_iff.mpr (isStarProjection_rankOne_self (hnorm v))
  refine ⟨hR_proj, ?_⟩
  let S : Mat[n - 1, n - 1] := ∑ v, R v; let c : ℂ := (n : ℂ) / ((n : ℂ) - 1)
  let D : Mat[n - 1, n - 1] := S - c • 1
  have hD_herm : Dᴴ = D := by
    dsimp only [D, S]; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Matrix.conjTranspose_sum, show star c = c by dsimp only [c]; simp]
    congr 1; exact Finset.sum_congr rfl fun v _ ↦ (hR_proj v).isSelfAdjoint.star_eq
  have hn1_ne : ((n : ℂ) - 1) ≠ 0 := by have : (3 : ℂ) ≤ n := Nat.cast_le.mpr hn; intro h; linarith
  have hR_tr : ∀ v, (R v).trace = 1 := fun v ↦ by
    rw [← (hR_proj v).isIdempotentElem.eq, trace_rankOne_mul_rankOne, inner_self_eq_norm_sq_to_K,
      hnorm v]; norm_num
  have hS_tr : S.trace = (n : ℂ) := by dsimp only [S]; rw [Matrix.trace_sum]; simp [hR_tr]
  have hSS_tr : (S * S).trace = (n : ℂ) ^ 2 / ((n : ℂ) - 1) := by
    dsimp only [S]; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, Matrix.trace_sum]
    have hrow : ∀ v : Fin n, ∑ w : Fin n, (R v * R w).trace =
        1 + ((n : ℂ) - 1) * (1 / ((n : ℂ) - 1) ^ 2) := fun v ↦ by
      rw [← Finset.add_sum_erase Finset.univ (fun w ↦ (R v * R w).trace) (Finset.mem_univ v)]
      congr 1
      · rw [(hR_proj v).isIdempotentElem.eq, hR_tr v]
      · have hconst : ∀ w ∈ Finset.univ.erase v, (R v * R w).trace = 1 / ((n : ℂ) - 1) ^ 2 :=
          fun w hw ↦ by
            rw [trace_rankOne_mul_rankOne, hinner v w (Finset.ne_of_mem_erase hw).symm]
            push_cast; field_simp [hn1_ne]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem
          (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn1_ne]; ring
  have hD_tr : (Dᴴ * D).trace = 0 := by
    rw [hD_herm]; dsimp only [D]
    have h1_tr : ((1 : Mat[n - 1, n - 1])).trace = (n : ℂ) - 1 := by
      rw [Matrix.trace_one, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, hSS_tr, hS_tr, h1_tr]
    dsimp only [c]; field_simp [hn1_ne]; ring
  exact sub_eq_zero.mp
    (eq_zero_of_trace_conjTranspose_mul_re_eq_zero (by rw [hD_tr, Complex.zero_re]))

/-- **Corollary 5.6 (L484–486)**: projections in `M_{n-1}(ℂ)` summing to
`(n / (n - 1)) I_{n-1}` correspond bijectively to rank-1 projections onto `n` unit vectors in
`ℂ^{n-1}` with constant pairwise overlap `|⟪ξ_v, ξ_w⟫| = 1 / (n - 1)` for `v ≠ w`. -/
theorem simplex_vectors_iff_projSum {n : ℕ} (hn : 3 ≤ n) (R : Fin n → Mat[n - 1, n - 1]) :
    ((∀ v : Fin n, IsStarProjection (R v)) ∧
      ∑ v : Fin n, R v = ((n : ℂ) / ((n : ℂ) - 1)) • 1) ↔
      ∃ ξ : Fin n → ℂ^[n - 1],
        (∀ v : Fin n, ‖ξ v‖ = 1) ∧
        (∀ v w : Fin n, v ≠ w → ‖⟪ξ v, ξ w⟫_ℂ‖ = 1 / ((n : ℝ) - 1)) ∧
        ∀ v : Fin n, R v = clmToMatrix (InnerProductSpace.rankOne ℂ (ξ v) (ξ v)) := by
  refine ⟨fun ⟨hR_proj, hR_sum⟩ ↦ exists_simplex_vectors_of_projSum hn hR_proj hR_sum, ?_⟩
  rintro ⟨ξ, hnorm, hinner, hR_eq⟩
  obtain ⟨hproj, hsum⟩ := isProjectionSum_of_simplex_vectors hn hnorm hinner
  exact ⟨fun v ↦ (hR_eq v) ▸ hproj v, by simp_rw [hR_eq]; exact hsum⟩

private def vec2 {α : Type*} (a₀ a₁ : α) : Fin 2 → α | 0 => a₀ | 1 => a₁

/-- The three regular-triangle unit vectors `ξ₁, ξ₂, ξ₃ ∈ ℂ²` from Section 5 (L488–495). -/
def triangleVecs : Fin 3 → ℂ^[2]
  | 0 => WithLp.toLp 2 (vec2 1 0)
  | 1 => WithLp.toLp 2 (vec2 (1 / 2) (-(Real.sqrt 3 : ℂ) / 2))
  | 2 => WithLp.toLp 2 (vec2 (-1 / 2) (-(Real.sqrt 3 : ℂ) / 2))

@[simp] theorem triangleVecs_apply (v : Fin 3) (i : Fin 2) :
    triangleVecs v i = match v with
      | 0 => match i with | 0 => 1 | 1 => 0
      | 1 => match i with | 0 => 1 / 2 | 1 => -(Real.sqrt 3 : ℂ) / 2
      | 2 => match i with | 0 => -1 / 2 | 1 => -(Real.sqrt 3 : ℂ) / 2 := by
  fin_cases v <;> fin_cases i <;> rfl

theorem triangleVecs_norm_inner (v w : Fin 3) :
    ‖⟪triangleVecs v, triangleVecs w⟫_ℂ‖ = if v = w then 1 else 1 / 2 := by
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hinner : ∀ a b : Fin 3, ⟪triangleVecs a, triangleVecs b⟫_ℂ =
      if a = b then 1 else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then -1 / 2 else 1 / 2 := by
    intro a b; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply,
      starRingEnd_apply]
    fin_cases a <;> fin_cases b <;>
      simp only [triangleVecs_apply, star_div₀, star_neg, star_one, star_ofNat, Complex.star_def,
        Complex.conj_ofReal] <;> ring_nf <;> (try simp only [h3]) <;> norm_num
  rw [hinner v w]; fin_cases v <;> fin_cases w <;> norm_num

theorem triangleVecs_norm (v : Fin 3) : ‖triangleVecs v‖ = 1 := by
  have h1 := triangleVecs_norm_inner v v
  simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h1
  exact (sq_eq_one_iff.mp h1).resolve_right (by linarith [norm_nonneg (triangleVecs v)])

/-- The three explicit `2 × 2` rank-1 projections `R₁, R₂, R₃` from Section 5 (L497–504). -/
def triangleProjMat : Fin 3 → Mat[2, 2]
  | 0 => Matrix.of (vec2 (vec2 1 0) (vec2 0 0))
  | 1 => (1 / 4 : ℂ) • Matrix.of
      (vec2 (vec2 1 (-(Real.sqrt 3 : ℂ))) (vec2 (-(Real.sqrt 3 : ℂ)) 3))
  | 2 => (1 / 4 : ℂ) • Matrix.of
      (vec2 (vec2 1 (Real.sqrt 3 : ℂ)) (vec2 (Real.sqrt 3 : ℂ) 3))

theorem triangleProjMat_eq_rankOne (v : Fin 3) : triangleProjMat v =
      clmToMatrix (InnerProductSpace.rankOne ℂ (triangleVecs v) (triangleVecs v)) := by
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  ext i j; rw [clmToMatrix_rankOne_apply]
  fin_cases v <;> fin_cases i <;> fin_cases j <;>
    simp only [triangleProjMat, triangleVecs_apply, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, vec2, star_div₀, star_neg, star_one, star_ofNat, Complex.star_def,
      Complex.conj_ofReal] <;> ring_nf <;> (try simp only [h3]) <;> norm_num

theorem triangleProjMat_isStarProjection (v : Fin 3) : IsStarProjection (triangleProjMat v) := by
  rw [triangleProjMat_eq_rankOne v, isStarProjection_clmToMatrix_iff]
  exact isStarProjection_rankOne_self (triangleVecs_norm v)

theorem triangleProjMat_sum : ∑ v : Fin 3, triangleProjMat v = (3 / 2 : ℂ) • 1 := by
  ext i j; rw [Matrix.sum_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> (dsimp [triangleProjMat, vec2]; norm_num)

theorem isProjectionSumFamily_triangleProjMat :
    IsProjectionSumFamily ℂ^[2] 3 (3 / 2) (fun v ↦ matrixToCLM (triangleProjMat v)) := by
  refine ⟨fun v ↦ isStarProjection_matrixToCLM_iff.mpr (triangleProjMat_isStarProjection v), ?_⟩
  rw [← matrixToCLM_sum, triangleProjMat_sum, matrixToCLM_smul, matrixToCLM_one]; norm_num

end SimplexAndTriangle

section MaxEigenvalue

/-- The bipartite operator `N = ∑ v, R v ⊗ (R v)ᵀ` on `ℂ^[d] ⊗[ℂ] ℂ^[d]`. -/
def canonicalTensorOp {n d : ℕ} (R : Fin n → Mat[d, d]) :
    (ℂ^[d] ⊗[ℂ] ℂ^[d]) →L[ℂ] (ℂ^[d] ⊗[ℂ] ℂ^[d]) :=
  ∑ v : Fin n, tpL (matrixToCLM (R v)) (matrixToCLM (R v)ᵀ)

theorem canonicalTensorOp_def {n d : ℕ} (R : Fin n → Mat[d, d]) : canonicalTensorOp R =
    ∑ v : Fin n, tpL (matrixToCLM (R v)) (matrixToCLM (R v)ᵀ) := by rfl

theorem canonicalTensorOp_apply {n d : ℕ} (R : Fin n → Mat[d, d]) (φ : ℂ^[d] ⊗[ℂ] ℂ^[d]) :
    canonicalTensorOp R φ = ∑ v : Fin n, tpL (matrixToCLM (R v)) (matrixToCLM (R v)ᵀ) φ := by
  rw [canonicalTensorOp_def, sum_apply]

theorem canonicalTensorOp_opVec {n d : ℕ} (R : Fin n → Mat[d, d]) (B : Mat[d, d]) :
    canonicalTensorOp R (opVec d d B) = opVec d d (∑ v : Fin n, R v * B * R v) := by
  rw [canonicalTensorOp_apply]; have hterm : ∀ v : Fin n,
      tpL (matrixToCLM (R v)) (matrixToCLM (R v)ᵀ) (opVec d d B) = opVec d d (R v * B * R v) :=
    fun v ↦ by rw [matrixToCLM_def, matrixToCLM_def, tensorL_opVec, Matrix.transpose_transpose]
  simp_rw [hterm, ← map_sum]

/-- **Lemma 5.7 (L510–528)**: for `3 ≤ n`, `x ∈ Λ_n`,
`d = krsDen n (krsIndex hn hx)`, and projections `R : Fin n → Mat[d, d]` summing to `x • 1`, the
operator `N = ∑_v R_v ⊗ R_v^T` is positive with `0 ≤ N ≤ x • 1`, operator norm `‖N‖ = x`, and
`x`-eigenspace equal to `ℂ · φ_d` (handled for both `x = 0` (`d = 1`) and `x > 0` (`d ≥ 2`)). -/
theorem max_eigenvalue_projSum_tensor {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n)
    {R : Fin n → Mat[krsDen n (krsIndex hn hx), krsDen n (krsIndex hn hx)]}
    (hR_proj : ∀ v : Fin n, IsStarProjection (R v))
    (hR_sum : ∑ v : Fin n, R v = (x : ℂ) • 1) :
    canonicalTensorOp R (maxEntangledState (krsDen n (krsIndex hn hx))) =
        (x : ℂ) • maxEntangledState (krsDen n (krsIndex hn hx)) ∧
      (canonicalTensorOp R).IsPositive ∧
      ((x : ℂ) • (1 : (ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[krsDen n (krsIndex hn hx)]) →L[ℂ]
          (ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[krsDen n (krsIndex hn hx)])) -
        canonicalTensorOp R).IsPositive ∧
      ‖canonicalTensorOp R‖ = x ∧
      {φ : ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[krsDen n (krsIndex hn hx)] |
          canonicalTensorOp R φ = (x : ℂ) • φ} =
        (Submodule.span ℂ {maxEntangledState (krsDen n (krsIndex hn hx))} :
          Set (ℂ^[krsDen n (krsIndex hn hx)] ⊗[ℂ] ℂ^[krsDen n (krsIndex hn hx)])) := by
  let l := krsIndex hn hx; let d := krsDen n l
  have hd_pos : 0 < d := (krsIndex_spec hn hx).2.2.1
  have hx_nonneg : 0 ≤ x := krsSpectrumSet_nonneg hn hx
  let N := canonicalTensorOp R
  have heig : N (maxEntangledState d) = (x : ℂ) • maxEntangledState d := by
    dsimp only [N]; rw [maxEntangledState_eq_opVec, canonicalTensorOp_opVec]
    have hterm : ∀ v : Fin n, R v * ((1 / (Real.sqrt d : ℂ)) • (1 : Mat[d, d])) * R v =
        (1 / (Real.sqrt d : ℂ)) • R v := fun v ↦ by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, (hR_proj v).isIdempotentElem.eq]
    simp_rw [hterm]; rw [← Finset.smul_sum, hR_sum, smul_comm, map_smul]
  have hN_pos : N.IsPositive := by
    dsimp only [N, canonicalTensorOp]
    refine ContinuousLinearMap.isPositive_sum Finset.univ fun v _ ↦ ?_
    have hRv := isStarProjection_matrixToCLM_iff.mpr (hR_proj v)
    have hRvT := isStarProjection_matrixToCLM_iff.mpr (isStarProjection_transpose (hR_proj v))
    exact isPositive_tpL (isPositive_of_isStarProjection hRv)
      (isPositive_of_isStarProjection hRv.one_sub) (isPositive_of_isStarProjection hRvT)
      (isPositive_of_isStarProjection hRvT.one_sub)
  have hN_le : ((x : ℂ) • (1 : (ℂ^[d] ⊗[ℂ] ℂ^[d]) →L[ℂ] (ℂ^[d] ⊗[ℂ] ℂ^[d])) - N).IsPositive := by
    have hx1 : (x : ℂ) • (1 : (ℂ^[d] ⊗[ℂ] ℂ^[d]) →L[ℂ] (ℂ^[d] ⊗[ℂ] ℂ^[d])) =
        ∑ v : Fin n, tpL (matrixToCLM (R v)) idCLM[d] := by
      have hsum_clm : ∑ v : Fin n, matrixToCLM (R v) = (x : ℂ) • idCLM[d] := by
        rw [← matrixToCLM_sum, hR_sum, matrixToCLM_smul, matrixToCLM_one]
      have hmap_sum : ∀ s : Finset (Fin n), tpL (∑ v ∈ s, matrixToCLM (R v)) idCLM[d] =
          ∑ v ∈ s, tpL (matrixToCLM (R v)) idCLM[d] := fun s ↦ by
        classical induction s using Finset.induction_on with
        | empty => rw [Finset.sum_empty, Finset.sum_empty, TensorProduct.mapL_zero_left]
        | insert v s hv ih =>
          rw [Finset.sum_insert hv, Finset.sum_insert hv, TensorProduct.mapL_add_left, ih]
      rw [show (1 : (ℂ^[d] ⊗[ℂ] ℂ^[d]) →L[ℂ] (ℂ^[d] ⊗[ℂ] ℂ^[d])) = tpL idCLM[d] idCLM[d] from
        TensorProduct.mapL_id_id.symm, ← TensorProduct.mapL_smul_left, ← hsum_clm, hmap_sum]
    have hdiff : (x : ℂ) • (1 : (ℂ^[d] ⊗[ℂ] ℂ^[d]) →L[ℂ] (ℂ^[d] ⊗[ℂ] ℂ^[d])) - N =
        ∑ v : Fin n, tpL (matrixToCLM (R v)) (1 - matrixToCLM (R v)ᵀ) := by
      rw [hx1]; dsimp only [N, canonicalTensorOp]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ sub_eq_iff_eq_add.mpr ?_
      rw [← TensorProduct.mapL_add_right, sub_add_cancel]
    rw [hdiff]; refine ContinuousLinearMap.isPositive_sum Finset.univ fun v _ ↦ ?_
    have hRv := isStarProjection_matrixToCLM_iff.mpr (hR_proj v)
    have h1RvT :=
      (isStarProjection_matrixToCLM_iff.mpr (isStarProjection_transpose (hR_proj v))).one_sub
    exact isPositive_tpL (isPositive_of_isStarProjection hRv) (isPositive_of_isStarProjection
      hRv.one_sub) (isPositive_of_isStarProjection h1RvT)
      (isPositive_of_isStarProjection h1RvT.one_sub)
  have hN_norm : ‖N‖ = x := by
    have hle : ‖N‖ ≤ x := by
      refine ContinuousLinearMap.opNorm_le_bound N hx_nonneg fun φ ↦ ?_
      let b := hN_pos.isSymmetric.eigenvectorBasis rfl; let μ := hN_pos.isSymmetric.eigenvalues rfl
      have hμ : ∀ k, 0 ≤ μ k ∧ μ k ≤ x := fun k ↦ by
        have hbk : ⟪b k, b k⟫_ℂ = 1 := (orthonormal_iff_ite.mp b.orthonormal k k).trans (by simp)
        have h0 := hN_pos.re_inner_nonneg_right (b k); have h1 := hN_le.re_inner_nonneg_right (b k)
        have ha : N (b k) = (μ k : ℂ) • b k := hN_pos.isSymmetric.apply_eigenvectorBasis rfl k
        rw [ha, inner_smul_right, hbk, mul_one] at h0
        rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right, ha,
          inner_smul_right, hbk, mul_one, mul_one] at h1
        exact ⟨by simpa using h0, by simpa [sub_nonneg] using h1⟩
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hx_nonneg (norm_nonneg _))
        two_ne_zero).mp ?_
      rw [(orthonormalBasis_diagonal_re_and_norm_sq b μ N
        (fun k ↦ hN_pos.isSymmetric.apply_eigenvectorBasis rfl k) φ).2,
        mul_pow, ← b.repr.norm_map φ, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      obtain ⟨hk0, hkx⟩ := hμ k; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    have hge : x ≤ ‖N‖ := by
      have hn1 : ‖maxEntangledState d‖ = 1 := norm_maxEntangledState hd_pos
      calc x = ‖(x : ℂ) • maxEntangledState d‖ := by
              rw [norm_smul, hn1, mul_one, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg hx_nonneg]
        _ ≤ ‖N‖ := by rw [← heig]; simpa [hn1] using N.le_opNorm (maxEntangledState d)
    exact le_antisymm hle hge
  have heigspace : {φ : ℂ^[d] ⊗[ℂ] ℂ^[d] | N φ = (x : ℂ) • φ} =
      (Submodule.span ℂ {maxEntangledState d} : Set (ℂ^[d] ⊗[ℂ] ℂ^[d])) := by
    ext φ; rw [Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨fun hφ ↦ ?_, fun ⟨c, hc⟩ ↦ by rw [← hc, map_smul, heig, smul_comm]⟩
    let B : Mat[d, d] := (opVec d d).symm φ
    have hφ_eq : φ = opVec d d B := ((opVec d d).apply_symm_apply φ).symm
    have hB_fix : ∑ v : Fin n, R v * B * R v = (x : ℂ) • B := by
      apply (opVec d d).injective; rw [← canonicalTensorOp_opVec R B, ← hφ_eq, hφ, hφ_eq, map_smul]
    have hB_scalar : ∃ c : ℂ, B = c • 1 := by
      by_cases hx0 : x = 0
      · have hl0 : l = 0 := by
          rcases eq_or_lt_of_le hn with rfl | hn4
          · exfalso; have hsp := (krsIndex_spec (le_rfl : 3 ≤ 3) hx).2.1
            rw [(krsIndex_spec (le_rfl : 3 ≤ 3) hx).1 rfl, krsScalar_three_one] at hsp; linarith
          · exact (strictMono_krsScalar_of_four_le hn4).injective
              (by rw [← (krsIndex_spec hn hx).2.1, hx0, krsScalar_zero])
        have hd1 : d = 1 := by dsimp only [d]; rw [hl0, krsDen_zero]
        refine ⟨B ⟨0, hd_pos⟩ ⟨0, hd_pos⟩, ?_⟩; ext i j
        have hi : ∀ k : Fin d, k = ⟨0, hd_pos⟩ := fun k ↦ Fin.ext (by omega)
        rw [hi i, hi j]; simp
      · have hcomm : ∀ v : Fin n, R v * B = B * R v := by
          have hB_conj_fix : ∑ v : Fin n, R v * Bᴴ * R v = (x : ℂ) • Bᴴ := by
            have hstar := congrArg Matrix.conjTranspose hB_fix
            rw [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
              Complex.conj_ofReal] at hstar
            refine Eq.trans (Finset.sum_congr rfl fun v _ ↦ ?_) hstar
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
              show (R v)ᴴ = R v from (hR_proj v).isSelfAdjoint.star_eq, Matrix.mul_assoc]
          have hterm : ∀ v : Fin n, ((R v * B - B * R v)ᴴ * (R v * B - B * R v)).trace =
              (B * Bᴴ * R v).trace - (Bᴴ * (R v * B * R v)).trace -
                (B * (R v * Bᴴ * R v)).trace + (Bᴴ * B * R v).trace := fun v ↦ by
            have hRvH : (R v)ᴴ = R v := (hR_proj v).isSelfAdjoint.star_eq
            have hRv2 : R v * R v = R v := (hR_proj v).isIdempotentElem.eq
            rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
              hRvH, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub,
              Matrix.trace_sub, Matrix.trace_sub]
            have t1 : (Bᴴ * R v * (R v * B)).trace = (B * Bᴴ * R v).trace := by
              rw [Matrix.mul_assoc Bᴴ (R v), ← Matrix.mul_assoc (R v) (R v) B, hRv2,
                ← Matrix.mul_assoc Bᴴ (R v) B, Matrix.trace_mul_comm _ B, ← Matrix.mul_assoc]
            have t2 : (Bᴴ * R v * (B * R v)).trace = (Bᴴ * (R v * B * R v)).trace := by
              simp only [Matrix.mul_assoc]
            have t3 : (R v * Bᴴ * (R v * B)).trace = (B * (R v * Bᴴ * R v)).trace :=
              (congrArg Matrix.trace (Matrix.mul_assoc (R v * Bᴴ) (R v) B).symm).trans
                (Matrix.trace_mul_comm _ B)
            have t4 : (R v * Bᴴ * (B * R v)).trace = (Bᴴ * B * R v).trace := by
              rw [Matrix.mul_assoc (R v) Bᴴ, ← Matrix.mul_assoc Bᴴ B (R v),
                Matrix.trace_mul_comm (R v), Matrix.mul_assoc (Bᴴ * B) (R v) (R v), hRv2]
            rw [t1, t2, t3, t4]; ring
          have htr_R : ∀ M : Mat[d, d], ∑ v, (M * R v).trace = (x : ℂ) * M.trace := fun M ↦ by
            rw [← Matrix.trace_sum, ← Finset.mul_sum, hR_sum, Matrix.mul_smul, Matrix.mul_one,
              Matrix.trace_smul, smul_eq_mul]
          have hmul_fix : ∀ A B' : Mat[d, d], ∑ v, R v * B' * R v = (x : ℂ) • B' →
              ∑ v, (A * (R v * B' * R v)).trace = (x : ℂ) * (A * B').trace := fun A B' h ↦ by
            rw [← Matrix.trace_sum, ← Finset.mul_sum, h, Matrix.mul_smul, Matrix.trace_smul,
              smul_eq_mul]
          have hsum_tr0 : ∑ v, ((R v * B - B * R v)ᴴ * (R v * B - B * R v)).trace = 0 := by
            simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, htr_R (B * Bᴴ),
              hmul_fix Bᴴ B hB_fix, hmul_fix B Bᴴ hB_conj_fix, htr_R (Bᴴ * B),
              Matrix.trace_mul_comm Bᴴ B]; ring
          have hre0 : ∑ u, (((R u * B - B * R u)ᴴ * (R u * B - B * R u)).trace).re = 0 := by
            rw [← Complex.re_sum, hsum_tr0, Complex.zero_re]
          intro v; exact sub_eq_zero.mp (eq_zero_of_trace_conjTranspose_mul_re_eq_zero
            ((Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
              trace_conjTranspose_mul_self_re_nonneg _).mp hre0 v (Finset.mem_univ v)))
        let S_B : StarSubalgebra ℂ Mat[d, d] :=
          { carrier := {M : Mat[d, d] | M * B = B * M ∧ M * Bᴴ = Bᴴ * M}
            mul_mem' := fun h₁ h₂ ↦ ⟨by rw [Matrix.mul_assoc, h₂.1, ← Matrix.mul_assoc, h₁.1,
              Matrix.mul_assoc], by rw [Matrix.mul_assoc, h₂.2, ← Matrix.mul_assoc, h₁.2,
              Matrix.mul_assoc]⟩
            one_mem' := ⟨by simp, by simp⟩
            add_mem' := fun h₁ h₂ ↦ ⟨by simp [Matrix.add_mul, Matrix.mul_add, h₁.1, h₂.1],
              by simp [Matrix.add_mul, Matrix.mul_add, h₁.2, h₂.2]⟩
            zero_mem' := ⟨by simp, by simp⟩
            algebraMap_mem' := fun _ ↦ ⟨by simp [Algebra.algebraMap_eq_smul_one],
              by simp [Algebra.algebraMap_eq_smul_one]⟩
            star_mem' := fun {M} hM ↦ ⟨by simpa [Matrix.star_eq_conjTranspose,
              Matrix.conjTranspose_mul] using (congrArg Matrix.conjTranspose hM.2).symm, by
              simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul] using
                (congrArg Matrix.conjTranspose hM.1).symm⟩ }
        have hS_le : StarAlgebra.adjoin ℂ (Set.range R) ≤ S_B := by
          rw [StarAlgebra.adjoin_le_iff]; rintro _ ⟨v, rfl⟩; refine ⟨hcomm v, ?_⟩
          have h := congrArg Matrix.conjTranspose (hcomm v)
          rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            show (R v)ᴴ = R v from (hR_proj v).isSelfAdjoint.star_eq, eq_comm] at h
        rw [starAlgebra_adjoin_eq_top_of_projSum hn hx hR_proj hR_sum, top_le_iff] at hS_le
        have hcent : ∀ M : Mat[d, d], M * B = B * M :=
          fun M ↦ (hS_le ▸ (by simp : M ∈ (⊤ : StarSubalgebra ℂ Mat[d, d]))).1
        let i₀ : Fin d := ⟨0, hd_pos⟩; refine ⟨B i₀ i₀, ?_⟩; ext i j
        by_cases hij : i = j
        · subst hij; simpa [Matrix.mul_apply, Matrix.single_apply] using
            (congr_fun₂ (hcent (Matrix.single i i₀ (1 : ℂ))) i i₀).symm
        · simpa [Matrix.mul_apply, Matrix.single_apply, hij] using
            congr_fun₂ (hcent (Matrix.single i i (1 : ℂ))) i j
    obtain ⟨c, hc⟩ := hB_scalar; refine ⟨c * (Real.sqrt d : ℂ), ?_⟩
    have hsqrt_ne : (Real.sqrt d : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)).ne'
    rw [hφ_eq, hc, maxEntangledState_eq_opVec, ← map_smul, smul_smul]
    congr 2; field_simp [hsqrt_ne]
  exact ⟨heig, hN_pos, hN_le, hN_norm, heigspace⟩

end MaxEigenvalue

end Papers.arxiv_2103_01729
