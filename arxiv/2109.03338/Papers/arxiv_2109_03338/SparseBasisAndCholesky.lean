module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Pfeiffer, Ludovic Righetti,
   "$\mathcal{N}$IPM-MPC: An Efficient Null-Space Method Based Interior-Point Method for Model
   Predictive Control", arXiv:2109.03338, https://arxiv.org/abs/2109.03338. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.BlockTridiagonal.Sweeping
public import Papers.arxiv_2109_03338.MPCFormulation
public import Papers.arxiv_2109_03338.NullSpaceIPM

import PaperLib.Analysis.Matrix.Cholesky

/-!
# Sparse Null-Space Basis, Block-Tridiagonal Projections, and Block Cholesky

This module formalizes Section 4 (``) of Kai Pfeiffer and Ludovic Righetti
(`arXiv:2109.03338`):

1. **Sparse null-space basis `N`**: `sparseNullBasis`, the coupling matrix `nullSpaceCoupling`
   ($C = -B_{u,e}^{+} A_{x,e} B_{u,e}$), exact annihilation
   `mpcEqMat_mul_sparseNullBasis_eq_zero`, unconditional column injectivity
   `sparseNullBasis_mulVec_injective`, and exact null-space parametrization
   `ker_mpcEqMat_eq_range_sparseNullBasis` (plus `IsUnit P.bUe` specializations).
2. **Horizon reindexing and block-tridiagonal projections**: `horizonBlockEquiv`, intermediate
   matrices `mpcM1`, `mpcM2`, `mpcM3`, block-tridiagonal representations for
   $N^\top H N$ (``, for both $H_{\mathrm{MPC}}$ and $2 H_{\mathrm{MPC}}$, with the
   $(M_2)^\top$ superdiagonal form under symmetry of `P.U`),
   $(A_i N)^\top \Xi_i (A_i N)$ (``), and the combined projected barrier matrix
   $N^\top \Phi N$, together with positive definiteness `posDef_projectedMPCPhi`.
3. **Block lower-bidiagonal Cholesky factorization and solver**: `exists_blockLowerBidiagCholesky`
   for any positive-definite block-tridiagonal matrix over finite linear-ordered blocks, together
   with its direct specialization `exists_projectedMPCPhi_blockCholesky` solving
   `IsProjectedNormalStep` via `Matrix.blockTridiagSolve`.
4. **Concrete non-degenerate witness**: a `T = 2, nx = 2, nu = 2, mi = 2` witness
   `sampleSparseMPCProblem` with invertible `aXe`, invertible `bUe`, and non-diagonal `Q`,
   `qTerm`, `S` verifying null-space exactness, block-tridiagonal projections, SPD, Cholesky
   factorization, and exact linear solve.

## Main declarations

In namespace `Papers.arxiv_2109_03338`:
- `sparseNullBasis`, `nullSpaceCoupling`, `mpcEqMat_mul_sparseNullBasis_eq_zero_of_coupling`,
  `mpcEqMat_mul_sparseNullBasis_eq_zero`, `mpcEqMat_mul_sparseNullBasis_eq_zero_of_isUnit`,
  `sparseNullBasis_mulVec_injective`, `ker_mpcEqMat_eq_range_sparseNullBasis`,
  `ker_mpcEqMat_eq_range_sparseNullBasis_of_isUnit`.
- `horizonBlockEquiv`, `mpcM1`, `mpcM2`, `mpcM3`, `mpcProjectedHessianDiag`,
  `mpcIneqWeightBlock`, `mpcProjectedIneqDiag`, `mpcProjectedIneqSub`,
  `sparseNullBasis_transpose_mul_mpcHessian_mul_sparseNullBasis`,
  `sparseNullBasis_transpose_mul_mpcHessian_mul_sparseNullBasis_of_isSymm`,
  `sparseNullBasis_transpose_mul_two_smul_mpcHessian`,
  `sparseNullBasis_transpose_mul_mpcIneq_mul_sparseNullBasis`,
  `sparseNullBasis_transpose_mul_phiMatrix_mul_sparseNullBasis`,
  `sparseNullBasis_transpose_mul_phiMatrix_of_isSymm`,
  `sparseNullBasis_transpose_mul_phiMatrix_two_smul`,
  `posDef_projectedMPCPhi`, `posDef_projectedMPCPhi_two_smul`,
  `posDef_projectedMPCPhi_reindex`, `posDef_projectedMPCPhi_two_smul_reindex`.
- `exists_blockLowerBidiagCholesky`, `exists_projectedMPCPhi_blockCholesky`,
  `exists_projectedMPCPhi_two_smul_blockCholesky`.
- `sampleSparseMPCProblem`, `sampleSparseMPC_verified`.

## Source correspondence

Corresponds to `mpcIntPt.tex` (`arXiv:2109.03338`), Section 4
(``, lines 352–450):
- Sparse null-space basis `N` and `C = -B_{u,e}^{-1} A_{x,e} B_{u,e}` (lines 358–376):
  `sparseNullBasis`, `nullSpaceCoupling`, `mpcEqMat_mul_sparseNullBasis_eq_zero`,
  `sparseNullBasis_mulVec_injective`, `ker_mpcEqMat_eq_range_sparseNullBasis`. Note that `N`
  has ambient row dimension `T * (nu + nx)` matching `MPCVarIdx T nu nx` (reducing to `2 * T * nx`
  when `nu = nx`).
- Block-tridiagonal projections (``, ``, lines 377–427): `mpcM1`,
  `mpcM2`, `mpcM3` (with `P.U` denoting the source's `R`),
  `sparseNullBasis_transpose_mul_mpcHessian_mul_sparseNullBasis_of_isSymm`,
  `sparseNullBasis_transpose_mul_mpcIneq_mul_sparseNullBasis`,
  `sparseNullBasis_transpose_mul_phiMatrix_mul_sparseNullBasis`, `posDef_projectedMPCPhi`.
- Block lower-bidiagonal Cholesky decomposition and solve (lines 428–450):
  `exists_blockLowerBidiagCholesky`, `exists_projectedMPCPhi_blockCholesky`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix
open PaperLib

namespace Papers.arxiv_2109_03338

section SumHelpers

private lemma sum_fin_ite_eq {T : ℕ} {κ : Type*} [Fintype κ] (k : Fin T)
    (f g : Fin T → κ → ℝ) :
    (∑ j : Fin T, ∑ b : κ, (if j = k then f j b else 0) * g j b) = ∑ b : κ, f k b * g k b := by
  have hs : ∀ j : Fin T, (∑ b : κ, (if j = k then f j b else 0) * g j b) =
      if j = k then ∑ b : κ, f j b * g j b else 0 := fun j ↦ by split_ifs <;> simp
  simp only [hs, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_fin_eq_ite {T : ℕ} {κ : Type*} [Fintype κ] (k : Fin T)
    (f g : Fin T → κ → ℝ) :
    (∑ j : Fin T, ∑ b : κ, (if k = j then f j b else 0) * g j b) = ∑ b : κ, f k b * g k b := by
  simpa only [eq_comm] using sum_fin_ite_eq k f g

private lemma sum_fin_mul_ite_eq {T : ℕ} {κ : Type*} [Fintype κ] (j : Fin T)
    (f g : Fin T → κ → ℝ) :
    (∑ l : Fin T, ∑ b : κ, f l b * (if l = j then g l b else 0)) = ∑ b : κ, f j b * g j b := by
  have hs : ∀ l : Fin T, (∑ b : κ, f l b * (if l = j then g l b else 0)) =
      if l = j then ∑ b : κ, f l b * g l b else 0 := fun l ↦ by split_ifs <;> simp
  simp only [hs, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_fin_ite_pred {T : ℕ} {κ : Type*} [Fintype κ] (k : Fin T)
    (f : κ → ℝ) (g : Fin T → κ → ℝ) :
    (∑ j : Fin T, ∑ b : κ, (if j.1 + 1 = k.1 then f b else 0) * g j b) =
      if k.1 = 0 then 0
      else ∑ b : κ, f b * g ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ b := by
  have hs : ∀ j : Fin T, (∑ b : κ, (if j.1 + 1 = k.1 then f b else 0) * g j b) =
      if j.1 + 1 = k.1 then ∑ b : κ, f b * g j b else 0 := fun j ↦ by split_ifs <;> simp
  simp_rw [hs]
  by_cases hk : k.1 = 0
  · simp [hk]
  · let k' : Fin T := ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
    have heq : ∀ j : Fin T, j.1 + 1 = k.1 ↔ j = k' := fun j ↦ by
      simp only [k', Fin.ext_iff]; omega
    simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hk]; rfl

private lemma sum_fin_ite_succ {m : ℕ} {κ : Type*} [Fintype κ] (k : Fin (m + 1))
    (f : κ → ℝ) (g : Fin (m + 1) → κ → ℝ) :
    (∑ j : Fin (m + 1), ∑ b : κ, (if k.1 + 1 = j.1 then f b else 0) * g j b) =
      if hk : k.1 < m then ∑ b : κ, f b * g ⟨k.1 + 1, by omega⟩ b else 0 := by
  have hs : ∀ j : Fin (m + 1), (∑ b : κ, (if k.1 + 1 = j.1 then f b else 0) * g j b) =
      if k.1 + 1 = j.1 then ∑ b : κ, f b * g j b else 0 := fun j ↦ by split_ifs <;> simp
  simp_rw [hs]
  by_cases hk : k.1 < m
  · let k' : Fin (m + 1) := ⟨k.1 + 1, by omega⟩
    have heq : ∀ j : Fin (m + 1), k.1 + 1 = j.1 ↔ j = k' := fun j ↦ by
      simp only [k', Fin.ext_iff, eq_comm]
    simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hk, ↓reduceDIte]; rfl
  · simp [hk, show ∀ j : Fin (m + 1), k.1 + 1 ≠ j.1 from fun j h ↦ by omega]

end SumHelpers

/-! ### 1. Sparse Null-Space Basis -/

section SparseBasis

/-- Sparse null-space basis matrix `N : Matrix (MPCVarIdx T nu nx) (Fin T × Fin nu) ℝ`
parameterized by transfer matrix `bUe` and coupling matrix `C`. Block row `(k, inl a)` has `1`
at column `k` and `C` at column `k - 1`; block row `(k, inr a)` has `bUe` at column `k`. -/
noncomputable def sparseNullBasis {T nx nu : ℕ} (bUe : Matrix (Fin nx) (Fin nu) ℝ)
    (C : Matrix (Fin nu) (Fin nu) ℝ) : Matrix (MPCVarIdx T nu nx) (Fin T × Fin nu) ℝ :=
  Matrix.of fun ⟨k, sk⟩ ⟨j, b⟩ ↦
    match sk with
    | Sum.inl a =>
        if k = j then (if a = b then 1 else 0)
        else if j.1 + 1 = k.1 then C a b
        else 0
    | Sum.inr a => if k = j then bUe a b else 0

/-- Definitional unfolding of `sparseNullBasis`. -/
theorem sparseNullBasis_def {T nx nu : ℕ} (bUe : Matrix (Fin nx) (Fin nu) ℝ)
    (C : Matrix (Fin nu) (Fin nu) ℝ) :
    sparseNullBasis (T := T) bUe C = Matrix.of fun ⟨k, sk⟩ ⟨j, b⟩ ↦ match sk with
      | Sum.inl a => if k = j then (if a = b then 1 else 0)
          else if j.1 + 1 = k.1 then C a b else 0
      | Sum.inr a => if k = j then bUe a b else 0 := rfl

@[simp, grind =]
theorem sparseNullBasis_inl {T nx nu : ℕ} (bUe : Matrix (Fin nx) (Fin nu) ℝ)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (k j : Fin T) (a b : Fin nu) :
    sparseNullBasis (T := T) bUe C (k, Sum.inl a) (j, b) =
      if k = j then (if a = b then 1 else 0) else if j.1 + 1 = k.1 then C a b else 0 := rfl

@[simp, grind =]
theorem sparseNullBasis_inr {T nx nu : ℕ} (bUe : Matrix (Fin nx) (Fin nu) ℝ)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (k j : Fin T) (a : Fin nx) (b : Fin nu) :
    sparseNullBasis (T := T) bUe C (k, Sum.inr a) (j, b) = if k = j then bUe a b else 0 := rfl

/-- Action of `sparseNullBasis bUe C` on control-block rows `(k, Sum.inl a)`. -/
@[simp, grind =]
theorem sparseNullBasis_mulVec_inl {T nx nu : ℕ} (bUe : Matrix (Fin nx) (Fin nu) ℝ)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (z : Fin T × Fin nu → ℝ) (k : Fin T) (a : Fin nu) :
    (sparseNullBasis (T := T) bUe C *ᵥ z) (k, Sum.inl a) = z (k, a) +
      if k.1 = 0 then 0 else (C *ᵥ fun b ↦
        z (⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩, b)) a := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]; simp_rw [sparseNullBasis_inl]
  have hsplit : ∀ j : Fin T, ∀ b : Fin nu,
      (if k = j then (if a = b then (1 : ℝ) else 0)
        else if j.1 + 1 = k.1 then C a b else 0) * z (j, b) =
      (if k = j then (if a = b then (1 : ℝ) else 0) else 0) * z (j, b) +
        (if j.1 + 1 = k.1 then C a b else 0) * z (j, b) := fun j b ↦ by
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  simp_rw [hsplit, Finset.sum_add_distrib, sum_fin_eq_ite, sum_fin_ite_pred]
  split_ifs with hk <;> simp [Matrix.mulVec, dotProduct]

/-- Action of `sparseNullBasis bUe C` on state-block rows `(k, Sum.inr a)`. -/
@[simp, grind =]
theorem sparseNullBasis_mulVec_inr {T nx nu : ℕ} (bUe : Matrix (Fin nx) (Fin nu) ℝ)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (z : Fin T × Fin nu → ℝ) (k : Fin T) (a : Fin nx) :
    (sparseNullBasis (T := T) bUe C *ᵥ z) (k, Sum.inr a) = (bUe *ᵥ fun b ↦ z (k, b)) a := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [sparseNullBasis_inr, sum_fin_eq_ite]; rfl

/-- Null-space coupling matrix `C = -(bRinv * aXe * bUe)` for a right inverse `bRinv` of
`bUe` (covering both square invertible `bUe⁻¹` and rectangular right inverse `bUe⁺`). -/
noncomputable def nullSpaceCoupling {nx nu : ℕ} (aXe : Matrix (Fin nx) (Fin nx) ℝ)
    (bUe : Matrix (Fin nx) (Fin nu) ℝ) (bRinv : Matrix (Fin nu) (Fin nx) ℝ) :
    Matrix (Fin nu) (Fin nu) ℝ := -(bRinv * aXe * bUe)

/-- Definitional unfolding of `nullSpaceCoupling`. -/
theorem nullSpaceCoupling_def {nx nu : ℕ} (aXe : Matrix (Fin nx) (Fin nx) ℝ)
    (bUe : Matrix (Fin nx) (Fin nu) ℝ) (bRinv : Matrix (Fin nu) (Fin nx) ℝ) :
    nullSpaceCoupling aXe bUe bRinv = -(bRinv * aXe * bUe) := rfl

private lemma bUe_mul_nullSpaceCoupling_add {nx nu : ℕ} (aXe : Matrix (Fin nx) (Fin nx) ℝ)
    (bUe : Matrix (Fin nx) (Fin nu) ℝ) {bRinv : Matrix (Fin nu) (Fin nx) ℝ}
    (hb : bUe * bRinv = 1) : bUe * nullSpaceCoupling aXe bUe bRinv + aXe * bUe = 0 := by
  rw [nullSpaceCoupling_def, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hb,
    Matrix.one_mul, neg_add_cancel]

/-- General annihilation condition: `mpcEqMat P * sparseNullBasis P.bUe C = 0` whenever
`P.bUe * C + P.aXe * P.bUe = 0`. -/
theorem mpcEqMat_mul_sparseNullBasis_eq_zero_of_coupling {T nx nu mi : ℕ}
    (P : MPCProblem T nx nu mi) {C : Matrix (Fin nu) (Fin nu) ℝ}
    (hC : P.bUe * C + P.aXe * P.bUe = 0) :
    mpcEqMat P * sparseNullBasis (T := T) P.bUe C = 0 := by
  ext ⟨k, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type, mpcEqMat_inl, mpcEqMat_inr, sparseNullBasis_inl,
    sparseNullBasis_inr]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ l : Fin T, ∑ d : Fin nu, (if l = k then -P.bUe a d else 0) *
      (if l = j then (if d = b then (1 : ℝ) else 0)
        else if j.1 + 1 = l.1 then C d b else 0)) =
      if k = j then -P.bUe a b else if j.1 + 1 = k.1 then -(P.bUe * C) a b else 0 := by
    rw [sum_fin_ite_eq]; by_cases hkj : k = j
    · subst hkj; simp
    · by_cases hsucc : j.1 + 1 = k.1
      · simp [hkj, hsucc, Matrix.mul_apply, neg_mul, Finset.sum_neg_distrib]
      · simp [hkj, hsucc]
  have h2 : (∑ l : Fin T, ∑ d : Fin nx, (if l = k then (if a = d then (1 : ℝ) else 0)
      else if l.1 + 1 = k.1 then -P.aXe a d else 0) * (if l = j then P.bUe d b else 0)) =
      if k = j then P.bUe a b else if j.1 + 1 = k.1 then -(P.aXe * P.bUe) a b else 0 := by
    rw [sum_fin_mul_ite_eq]; by_cases hkj : k = j
    · subst hkj; simp
    · by_cases hsucc : j.1 + 1 = k.1
      · simp [hkj, Ne.symm hkj, hsucc, Matrix.mul_apply, neg_mul, Finset.sum_neg_distrib]
      · simp [hkj, Ne.symm hkj, hsucc]
  rw [h1, h2]; simp only [Matrix.zero_apply]
  split_ifs with hkj hsucc
  · ring
  · have hCentry := congrFun (congrFun hC a) b
    simp only [Matrix.add_apply, Matrix.zero_apply] at hCentry; linarith
  · ring

/-- Exact null-space annihilation: when `P.bUe * bRinv = 1`,
`mpcEqMat P * sparseNullBasis P.bUe (nullSpaceCoupling P.aXe P.bUe bRinv) = 0`. -/
theorem mpcEqMat_mul_sparseNullBasis_eq_zero {T nx nu mi : ℕ} (P : MPCProblem T nx nu mi)
    {bRinv : Matrix (Fin nu) (Fin nx) ℝ} (hb : P.bUe * bRinv = 1) :
    mpcEqMat P * sparseNullBasis (T := T) P.bUe (nullSpaceCoupling P.aXe P.bUe bRinv) = 0 :=
  mpcEqMat_mul_sparseNullBasis_eq_zero_of_coupling P (bUe_mul_nullSpaceCoupling_add P.aXe P.bUe hb)

/-- Specialization of `mpcEqMat_mul_sparseNullBasis_eq_zero` to a square invertible transfer
matrix `P.bUe`. -/
theorem mpcEqMat_mul_sparseNullBasis_eq_zero_of_isUnit {T nx mi : ℕ} (P : MPCProblem T nx nx mi)
    (hb : IsUnit P.bUe) :
    mpcEqMat P * sparseNullBasis (T := T) P.bUe (nullSpaceCoupling P.aXe P.bUe P.bUe⁻¹) = 0 :=
  mpcEqMat_mul_sparseNullBasis_eq_zero P
    (Matrix.mul_nonsing_inv P.bUe ((Matrix.isUnit_iff_isUnit_det P.bUe).mp hb))

/-- Unconditional column injectivity of `(sparseNullBasis bUe C).mulVec` for arbitrary `bUe` and
`C`. -/
theorem sparseNullBasis_mulVec_injective {T nx nu : ℕ} (bUe : Matrix (Fin nx) (Fin nu) ℝ)
    (C : Matrix (Fin nu) (Fin nu) ℝ) :
    Function.Injective (sparseNullBasis (T := T) bUe C).mulVec := by
  intro z₁ z₂ hz
  suffices h : ∀ (m : ℕ) (hm : m < T) (b : Fin nu), z₁ (⟨m, hm⟩, b) = z₂ (⟨m, hm⟩, b) by
    ext ⟨⟨m, hm⟩, b⟩; exact h m hm b
  intro m
  induction m with
  | zero =>
    intro hm b
    have hrow := congrFun hz (⟨0, hm⟩, Sum.inl b)
    simpa only [sparseNullBasis_mulVec_inl, ↓reduceIte, add_zero] using hrow
  | succ m ih =>
    intro hm b
    have hm_lt : m < T := Nat.lt_of_succ_lt hm
    have hprev : (fun d ↦ z₁ (⟨m, hm_lt⟩, d)) = (fun d ↦ z₂ (⟨m, hm_lt⟩, d)) :=
      funext fun d ↦ ih hm_lt d
    have hrow := congrFun hz (⟨m + 1, hm⟩, Sum.inl b)
    simp only [sparseNullBasis_mulVec_inl, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, Nat.add_sub_cancel] at hrow
    rw [hprev] at hrow
    exact add_right_cancel hrow

private def recoverNullCoords {T nu nx : ℕ} (C : Matrix (Fin nu) (Fin nu) ℝ)
    (y : MPCVarIdx T nu nx → ℝ) : ℕ → Fin nu → ℝ
  | 0 => if h0 : 0 < T then fun b ↦ y (⟨0, h0⟩, Sum.inl b) else 0
  | m + 1 =>
      if hm : m + 1 < T then
        fun b ↦ y (⟨m + 1, hm⟩, Sum.inl b) - (C *ᵥ recoverNullCoords C y m) b
      else 0

private lemma recoverNullCoords_zero {T nu nx : ℕ} (C : Matrix (Fin nu) (Fin nu) ℝ)
    (y : MPCVarIdx T nu nx → ℝ) (h0 : 0 < T) :
    recoverNullCoords C y 0 = fun b ↦ y (⟨0, h0⟩, Sum.inl b) := by
  simp [recoverNullCoords, h0]

private lemma recoverNullCoords_succ {T nu nx : ℕ} (C : Matrix (Fin nu) (Fin nu) ℝ)
    (y : MPCVarIdx T nu nx → ℝ) (m : ℕ) (hm : m + 1 < T) :
    recoverNullCoords C y (m + 1) =
      fun b ↦ y (⟨m + 1, hm⟩, Sum.inl b) - (C *ᵥ recoverNullCoords C y m) b := by
  simp [recoverNullCoords, hm]

private lemma mpcEqMat_mulVec_apply_eq {T nx nu mi : ℕ} (P : MPCProblem T nx nu mi)
    (y : MPCVarIdx T nu nx → ℝ) (k : Fin T) (a : Fin nx) :
    (mpcEqMat P *ᵥ y) (k, a) =
      y (k, Sum.inr a) - (P.bUe *ᵥ fun b ↦ y (k, Sum.inl b)) a -
        if k.1 = 0 then 0
        else (P.aXe *ᵥ fun b ↦
          y (⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩, Sum.inr b)) a := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type, mpcEqMat_inl, mpcEqMat_inr]
  rw [Finset.sum_add_distrib]
  have hu : (∑ j : Fin T, ∑ b : Fin nu, (if j = k then -P.bUe a b else 0) * y (j, Sum.inl b)) =
      -(P.bUe *ᵥ fun b ↦ y (k, Sum.inl b)) a := by
    rw [sum_fin_ite_eq]; simp [Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
  have hx :
      (∑ j : Fin T, ∑ b : Fin nx,
          (if j = k then (if a = b then (1 : ℝ) else 0)
            else if j.1 + 1 = k.1 then -P.aXe a b else 0) * y (j, Sum.inr b)) =
        y (k, Sum.inr a) - if k.1 = 0 then 0 else (P.aXe *ᵥ fun b ↦
          y (⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩, Sum.inr b)) a := by
    have hsplit : ∀ j : Fin T, ∀ b : Fin nx,
        (if j = k then (if a = b then (1 : ℝ) else 0)
          else if j.1 + 1 = k.1 then -P.aXe a b else 0) * y (j, Sum.inr b) =
        (if j = k then (if a = b then (1 : ℝ) else 0) else 0) * y (j, Sum.inr b) +
          (if j.1 + 1 = k.1 then -P.aXe a b else 0) * y (j, Sum.inr b) := fun j b ↦ by
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk]
    simp_rw [hsplit, Finset.sum_add_distrib, sum_fin_ite_eq, sum_fin_ite_pred]
    split_ifs with hk
    · simp
    · simp [Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib]; ring
  rw [hu, hx]; ring

/-- Exact range-kernel characterization: when `P.bUe * bRinv = 1`, the column space of
`sparseNullBasis P.bUe (nullSpaceCoupling P.aXe P.bUe bRinv)` equals the kernel of `mpcEqMat P`.
-/
theorem ker_mpcEqMat_eq_range_sparseNullBasis {T nx nu mi : ℕ} (P : MPCProblem T nx nu mi)
    {bRinv : Matrix (Fin nu) (Fin nx) ℝ} (hb : P.bUe * bRinv = 1) :
    LinearMap.range
        (sparseNullBasis (T := T) P.bUe (nullSpaceCoupling P.aXe P.bUe bRinv)).mulVecLin =
      LinearMap.ker (mpcEqMat P).mulVecLin := by
  set C := nullSpaceCoupling P.aXe P.bUe bRinv
  set N := sparseNullBasis (T := T) P.bUe C
  have hAN : mpcEqMat P * N = 0 := mpcEqMat_mul_sparseNullBasis_eq_zero P hb
  ext y
  simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨z, rfl⟩; rw [Matrix.mulVec_mulVec, hAN, Matrix.zero_mulVec]
  intro hy
  let z : Fin T × Fin nu → ℝ := fun ⟨k, b⟩ ↦ recoverNullCoords C y k.1 b
  refine ⟨z, ?_⟩
  have hinl : ∀ (k : Fin T) (a : Fin nu), (N *ᵥ z) (k, Sum.inl a) = y (k, Sum.inl a) := by
    intro k a; rw [sparseNullBasis_mulVec_inl]
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
    · simp only [hk0, ↓reduceIte, add_zero, z, recoverNullCoords_zero C y (by omega)]
      exact congrArg (fun idx ↦ y (idx, Sum.inl a)) (Fin.ext hk0.symm)
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
      have hm_lt : m + 1 < T := by omega
      simp only [hkpos.ne', ↓reduceIte, z]
      have hprev : (fun b ↦ recoverNullCoords C y (⟨k.1 - 1, by omega⟩ : Fin T).1 b) =
          recoverNullCoords C y m := funext fun b ↦ by dsimp; rw [show k.1 - 1 = m by omega]
      have hidx : (⟨m + 1, hm_lt⟩ : Fin T) = k := Fin.ext hm.symm
      rw [hprev, show recoverNullCoords C y k.1 a =
          y (⟨m + 1, hm_lt⟩, Sum.inl a) - (C *ᵥ recoverNullCoords C y m) a from by
        rw [hm]; exact congrFun (recoverNullCoords_succ C y m hm_lt) a, hidx]; ring
  have hinr : ∀ (m : ℕ) (hm : m < T) (a : Fin nx),
      (N *ᵥ z) (⟨m, hm⟩, Sum.inr a) = y (⟨m, hm⟩, Sum.inr a) := by
    intro m
    induction m with
    | zero =>
      intro hm a
      have heq := congrFun hy (⟨0, hm⟩, a); rw [mpcEqMat_mulVec_apply_eq] at heq
      simp only [↓reduceIte, sub_zero, Pi.zero_apply] at heq
      rw [sparseNullBasis_mulVec_inr,
        show (fun b ↦ z (⟨0, hm⟩, b)) = fun b ↦ y (⟨0, hm⟩, Sum.inl b) from
          funext fun b ↦ congrFun (recoverNullCoords_zero C y hm) b]
      linarith
    | succ m ih =>
      intro hm a
      have hm_lt : m < T := Nat.lt_of_succ_lt hm
      have heq := congrFun hy (⟨m + 1, hm⟩, a); rw [mpcEqMat_mulVec_apply_eq] at heq
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Pi.zero_apply] at heq
      have hih : (fun b ↦ y (⟨m, hm_lt⟩, Sum.inr b)) = P.bUe *ᵥ fun b ↦ z (⟨m, hm_lt⟩, b) := by
        ext b; rw [← ih hm_lt b, sparseNullBasis_mulVec_inr]
      have hu_split : (fun b ↦ y (⟨m + 1, hm⟩, Sum.inl b)) =
          (fun b ↦ z (⟨m + 1, hm⟩, b)) + C *ᵥ (fun b ↦ z (⟨m, hm_lt⟩, b)) := by
        ext b; have hrec := congrFun (recoverNullCoords_succ C y m hm) b
        dsimp only [z]; simp only [Pi.add_apply]; rw [hrec]; ring
      rw [hih, hu_split, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at heq
      have hcancel : ((P.bUe * C) *ᵥ fun b ↦ z (⟨m, hm_lt⟩, b)) a +
          ((P.aXe * P.bUe) *ᵥ fun b ↦ z (⟨m, hm_lt⟩, b)) a = 0 := by
        have hadd := congrFun (Matrix.add_mulVec (P.bUe * C) (P.aXe * P.bUe)
          (fun b ↦ z (⟨m, hm_lt⟩, b))) a
        rw [bUe_mul_nullSpaceCoupling_add P.aXe P.bUe hb, Matrix.zero_mulVec,
          Pi.zero_apply] at hadd
        exact hadd.symm
      rw [sparseNullBasis_mulVec_inr]
      have heq' : y (⟨m + 1, hm⟩, Sum.inr a) - ((P.bUe *ᵥ fun b ↦ z (⟨m + 1, hm⟩, b)) a +
          ((P.bUe * C) *ᵥ fun b ↦ z (⟨m, hm_lt⟩, b)) a) -
          ((P.aXe * P.bUe) *ᵥ fun b ↦ z (⟨m, hm_lt⟩, b)) a = 0 := by
        simpa only [Pi.add_apply] using heq
      linarith
  ext ⟨k, sk⟩
  rcases sk with a | a
  · exact hinl k a
  · exact hinr k.1 k.isLt a

/-- Specialization of `ker_mpcEqMat_eq_range_sparseNullBasis` to a square invertible transfer
matrix `P.bUe`. -/
theorem ker_mpcEqMat_eq_range_sparseNullBasis_of_isUnit {T nx mi : ℕ} (P : MPCProblem T nx nx mi)
    (hb : IsUnit P.bUe) :
    LinearMap.range
        (sparseNullBasis (T := T) P.bUe (nullSpaceCoupling P.aXe P.bUe P.bUe⁻¹)).mulVecLin =
      LinearMap.ker (mpcEqMat P).mulVecLin :=
  ker_mpcEqMat_eq_range_sparseNullBasis P
    (Matrix.mul_nonsing_inv P.bUe ((Matrix.isUnit_iff_isUnit_det P.bUe).mp hb))

end SparseBasis

/-! ### 2. Horizon Reindexing and Block-Tridiagonal Projections -/

section Projections

/-- Equivalence reindexing `(Fin (m + 1) × Fin nu)` into the dependent sigma type
`Σ _ : Fin (m + 1), Fin nu` expected by `Matrix.blockTridiag`. -/
def horizonBlockEquiv (m nu : ℕ) : (Fin (m + 1) × Fin nu) ≃ Σ _ : Fin (m + 1), Fin nu where
  toFun p := ⟨p.1, p.2⟩
  invFun p := (p.1, p.2)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem horizonBlockEquiv_apply (m nu : ℕ) (p : Fin (m + 1) × Fin nu) :
    horizonBlockEquiv m nu p = ⟨p.1, p.2⟩ := rfl

@[simp, grind =]
theorem horizonBlockEquiv_symm_apply (m nu : ℕ) (p : Σ _ : Fin (m + 1), Fin nu) :
    (horizonBlockEquiv m nu).symm p = (p.1, p.2) := rfl

/-- Auxiliary projection block `M_1 = Q * B_{u,e} + S * C`. -/
noncomputable def mpcM1 {T nx nu mi : ℕ} (P : MPCProblem T nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) : Matrix (Fin nx) (Fin nu) ℝ :=
  P.Q * P.bUe + P.S * C

/-- Definitional unfolding of `mpcM1`. -/
theorem mpcM1_def {T nx nu mi : ℕ} (P : MPCProblem T nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) : mpcM1 P C = P.Q * P.bUe + P.S * C := rfl

/-- Auxiliary projection block `M_2 = Sᵀ * B_{u,e} + U * C` (`U` denotes the control weight). -/
noncomputable def mpcM2 {T nx nu mi : ℕ} (P : MPCProblem T nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) : Matrix (Fin nu) (Fin nu) ℝ :=
  P.Sᵀ * P.bUe + P.U * C

/-- Definitional unfolding of `mpcM2`. -/
theorem mpcM2_def {T nx nu mi : ℕ} (P : MPCProblem T nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) : mpcM2 P C = P.Sᵀ * P.bUe + P.U * C := rfl

/-- Auxiliary inequality projection block `M_3 = A_{x,i} * B_{u,e} + B_{u,i} * C`. -/
noncomputable def mpcM3 {T nx nu mi : ℕ} (P : MPCProblem T nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) : Matrix (Fin mi) (Fin nu) ℝ :=
  P.aXi * P.bUe + P.bUi * C

/-- Definitional unfolding of `mpcM3`. -/
theorem mpcM3_def {T nx nu mi : ℕ} (P : MPCProblem T nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) : mpcM3 P C = P.aXi * P.bUe + P.bUi * C := rfl

/-- Diagonal blocks of `Nᵀ * mpcHessian P * N`. -/
noncomputable def mpcProjectedHessianDiag {m nx nu mi : ℕ} (P : MPCProblem (m + 1) nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (k : Fin (m + 1)) : Matrix (Fin nu) (Fin nu) ℝ :=
  if k.1 < m then P.U + P.bUeᵀ * mpcM1 P C + Cᵀ * mpcM2 P C
  else P.U + P.bUeᵀ * P.qTerm * P.bUe

/-- Definitional unfolding of `mpcProjectedHessianDiag`. -/
theorem mpcProjectedHessianDiag_def {m nx nu mi : ℕ} (P : MPCProblem (m + 1) nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (k : Fin (m + 1)) :
    mpcProjectedHessianDiag P C k =
      if k.1 < m then P.U + P.bUeᵀ * mpcM1 P C + Cᵀ * mpcM2 P C
      else P.U + P.bUeᵀ * P.qTerm * P.bUe := rfl

@[simp, grind =]
theorem mpcProjectedHessianDiag_castSucc {m nx nu mi : ℕ} (P : MPCProblem (m + 1) nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (k : Fin m) :
    mpcProjectedHessianDiag P C k.castSucc = P.U + P.bUeᵀ * mpcM1 P C + Cᵀ * mpcM2 P C := by
  simp [mpcProjectedHessianDiag_def, k.isLt]

@[simp, grind =]
theorem mpcProjectedHessianDiag_last {m nx nu mi : ℕ} (P : MPCProblem (m + 1) nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) :
    mpcProjectedHessianDiag P C (Fin.last m) = P.U + P.bUeᵀ * P.qTerm * P.bUe := by
  simp [mpcProjectedHessianDiag_def]

/-- Stage-`k` diagonal inequality scaling block `Ξ_i(k) = diag(lamI (k, ·) / wI (k, ·))`. -/
noncomputable def mpcIneqWeightBlock {T mi : ℕ} (wI lamI : MPCIneqIdx T mi → ℝ)
    (k : Fin (T + 1)) : Matrix (Fin mi) (Fin mi) ℝ :=
  Matrix.diagonal fun a ↦ lamI (k, a) / wI (k, a)

/-- Definitional unfolding of `mpcIneqWeightBlock`. -/
theorem mpcIneqWeightBlock_def {T mi : ℕ} (wI lamI : MPCIneqIdx T mi → ℝ) (k : Fin (T + 1)) :
    mpcIneqWeightBlock wI lamI k = Matrix.diagonal fun a ↦ lamI (k, a) / wI (k, a) := rfl

/-- Diagonal blocks of `(mpcIneqMat P * N)ᵀ * diag(lamI / wI) * (mpcIneqMat P * N)`. -/
noncomputable def mpcProjectedIneqDiag {m nx nu mi : ℕ} (P : MPCProblem (m + 1) nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (wI lamI : MPCIneqIdx (m + 1) mi → ℝ)
    (k : Fin (m + 1)) : Matrix (Fin nu) (Fin nu) ℝ :=
  P.bUiᵀ * mpcIneqWeightBlock wI lamI k.castSucc * P.bUi +
    (if k.1 < m then mpcM3 P C else P.aXi * P.bUe)ᵀ * mpcIneqWeightBlock wI lamI k.succ *
      (if k.1 < m then mpcM3 P C else P.aXi * P.bUe)

/-- Definitional unfolding of `mpcProjectedIneqDiag`. -/
theorem mpcProjectedIneqDiag_def {m nx nu mi : ℕ} (P : MPCProblem (m + 1) nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (wI lamI : MPCIneqIdx (m + 1) mi → ℝ)
    (k : Fin (m + 1)) :
    mpcProjectedIneqDiag P C wI lamI k =
      P.bUiᵀ * mpcIneqWeightBlock wI lamI k.castSucc * P.bUi +
        (if k.1 < m then mpcM3 P C else P.aXi * P.bUe)ᵀ * mpcIneqWeightBlock wI lamI k.succ *
          (if k.1 < m then mpcM3 P C else P.aXi * P.bUe) := rfl

@[simp, grind =]
theorem mpcProjectedIneqDiag_castSucc {m nx nu mi : ℕ} (P : MPCProblem (m + 1) nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (wI lamI : MPCIneqIdx (m + 1) mi → ℝ) (k : Fin m) :
    mpcProjectedIneqDiag P C wI lamI k.castSucc =
      P.bUiᵀ * mpcIneqWeightBlock wI lamI k.castSucc.castSucc * P.bUi +
        (mpcM3 P C)ᵀ * mpcIneqWeightBlock wI lamI k.castSucc.succ * mpcM3 P C := by
  simp [mpcProjectedIneqDiag_def, k.isLt]

@[simp, grind =]
theorem mpcProjectedIneqDiag_last {m nx nu mi : ℕ} (P : MPCProblem (m + 1) nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (wI lamI : MPCIneqIdx (m + 1) mi → ℝ) :
    mpcProjectedIneqDiag P C wI lamI (Fin.last m) =
      P.bUiᵀ * mpcIneqWeightBlock wI lamI (Fin.last m).castSucc * P.bUi +
        (P.aXi * P.bUe)ᵀ * mpcIneqWeightBlock wI lamI (Fin.last (m + 1)) *
          (P.aXi * P.bUe) := by
  simp [mpcProjectedIneqDiag_def]

/-- Subdiagonal blocks of `(mpcIneqMat P * N)ᵀ * diag(lamI / wI) * (mpcIneqMat P * N)`:
`B_{u,i}ᵀ * Ξ_i(k + 1) * M_3`. -/
noncomputable def mpcProjectedIneqSub {m nx nu mi : ℕ} (P : MPCProblem (m + 1) nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (wI lamI : MPCIneqIdx (m + 1) mi → ℝ) (k : Fin m) :
    Matrix (Fin nu) (Fin nu) ℝ :=
  P.bUiᵀ * mpcIneqWeightBlock wI lamI k.succ.castSucc * mpcM3 P C

/-- Definitional unfolding of `mpcProjectedIneqSub`. -/
theorem mpcProjectedIneqSub_def {m nx nu mi : ℕ} (P : MPCProblem (m + 1) nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ) (wI lamI : MPCIneqIdx (m + 1) mi → ℝ) (k : Fin m) :
    mpcProjectedIneqSub P C wI lamI k =
      P.bUiᵀ * mpcIneqWeightBlock wI lamI k.succ.castSucc * mpcM3 P C := rfl

private lemma mpcHessian_mul_sparseNullBasis_inl {m nx nu mi : ℕ}
    (P : MPCProblem (m + 1) nx nu mi) (C : Matrix (Fin nu) (Fin nu) ℝ)
    (k j : Fin (m + 1)) (a c : Fin nu) :
    (mpcHessian P * sparseNullBasis (T := m + 1) P.bUe C) (k, Sum.inl a) (j, c) =
      if k = j then P.U a c else if j.1 + 1 = k.1 then mpcM2 P C a c else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type, mpcHessian_inl_inl, mpcHessian_inl_inr, sparseNullBasis_inl,
    sparseNullBasis_inr]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ l : Fin (m + 1), ∑ b : Fin nu, (if k = l then P.U a b else 0) *
      (if l = j then (if b = c then (1 : ℝ) else 0) else if j.1 + 1 = l.1 then C b c else 0)) =
      if k = j then P.U a c else if j.1 + 1 = k.1 then (P.U * C) a c else 0 := by
    rw [sum_fin_eq_ite]; by_cases hkj : k = j
    · subst hkj; simp
    · by_cases hsucc : j.1 + 1 = k.1 <;> simp [hkj, hsucc, Matrix.mul_apply]
  have h2 : (∑ l : Fin (m + 1), ∑ b : Fin nx,
      (if l.1 + 1 = k.1 then P.Sᵀ a b else 0) * (if l = j then P.bUe b c else 0)) =
      if j.1 + 1 = k.1 then (P.Sᵀ * P.bUe) a c else 0 := by
    rw [sum_fin_mul_ite_eq]; split_ifs <;> simp [Matrix.mul_apply]
  rw [h1, h2]
  by_cases hkj : k = j
  · subst hkj; simp
  · by_cases hsucc : j.1 + 1 = k.1 <;> simp [hkj, hsucc, mpcM2_def, add_comm]

private lemma mpcHessian_mul_sparseNullBasis_inr {m nx nu mi : ℕ}
    (P : MPCProblem (m + 1) nx nu mi) (C : Matrix (Fin nu) (Fin nu) ℝ)
    (k j : Fin (m + 1)) (a : Fin nx) (c : Fin nu) :
    (mpcHessian P * sparseNullBasis (T := m + 1) P.bUe C) (k, Sum.inr a) (j, c) =
      if k = j then (if k.1 < m then mpcM1 P C a c else (P.qTerm * P.bUe) a c)
      else if k.1 + 1 = j.1 then P.S a c else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type, mpcHessian_inr_inl, mpcHessian_inr_inr, sparseNullBasis_inl,
    sparseNullBasis_inr]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ l : Fin (m + 1), ∑ b : Fin nu, (if k.1 + 1 = l.1 then P.S a b else 0) *
      (if l = j then (if b = c then (1 : ℝ) else 0) else if j.1 + 1 = l.1 then C b c else 0)) =
      if k = j then (if k.1 < m then (P.S * C) a c else 0)
      else if k.1 + 1 = j.1 then P.S a c else 0 := by
    rw [sum_fin_ite_succ]; by_cases hkm : k.1 < m
    · simp only [hkm, ↓reduceDIte]; by_cases hkj : k = j
      · subst hkj; simp [show (⟨k.1 + 1, by omega⟩ : Fin (m + 1)) ≠ k by simp [Fin.ext_iff],
          Matrix.mul_apply]
      · by_cases hsucc : k.1 + 1 = j.1
        · simp [hkj, hsucc]
        · have hne1 : (⟨k.1 + 1, by omega⟩ : Fin (m + 1)) ≠ j := fun h ↦ hsucc (congrArg Fin.val h)
          have hne2 : j.1 ≠ k.1 := fun h ↦ hkj (Fin.ext h.symm)
          simp [hkj, hsucc, hne1, hne2]
    · simp [hkm, show k.1 + 1 ≠ j.1 by omega]
  have h2 : (∑ l : Fin (m + 1), ∑ b : Fin nx,
      (if k = l then (if k.1 + 1 = m + 1 then P.qTerm a b else P.Q a b) else 0) *
        (if l = j then P.bUe b c else 0)) =
      if k = j then (if k.1 < m then (P.Q * P.bUe) a c else (P.qTerm * P.bUe) a c) else 0 := by
    rw [sum_fin_eq_ite]; by_cases hkj : k = j
    · subst hkj; by_cases hkm : k.1 < m
      · have hn : k.1 ≠ m := by omega
        simp [hkm, hn, Matrix.mul_apply]
      · have heq : k.1 = m := by omega
        simp [heq, Matrix.mul_apply]
    · simp [hkj]
  rw [h1, h2]; by_cases hkj : k = j
  · subst hkj; by_cases hkm : k.1 < m <;> simp [hkm, mpcM1_def, add_comm]
  · simp [hkj]

/-- Exact block-tridiagonal projection of `Nᵀ * mpcHessian P * N` under `horizonBlockEquiv m nu`.
-/
theorem sparseNullBasis_transpose_mul_mpcHessian_mul_sparseNullBasis {m nx nu mi : ℕ}
    (P : MPCProblem (m + 1) nx nu mi) (C : Matrix (Fin nu) (Fin nu) ℝ) :
    ((sparseNullBasis (T := m + 1) P.bUe C)ᵀ * mpcHessian P *
        sparseNullBasis (T := m + 1) P.bUe C).reindex
        (horizonBlockEquiv m nu) (horizonBlockEquiv m nu) =
      Matrix.blockTridiag (mpcProjectedHessianDiag P C) (fun _ ↦ mpcM2 P C)
        (fun _ ↦ P.bUeᵀ * P.S + Cᵀ * P.U) := by
  ext ⟨i, a⟩ ⟨j, c⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, horizonBlockEquiv_symm_apply]
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type, Matrix.transpose_apply, sparseNullBasis_inl, sparseNullBasis_inr,
    mpcHessian_mul_sparseNullBasis_inl, mpcHessian_mul_sparseNullBasis_inr]
  rw [Finset.sum_add_distrib]
  have hL :
      (∑ k : Fin (m + 1), ∑ d : Fin nu,
          (if k = i then (if d = a then (1 : ℝ) else 0)
            else if i.1 + 1 = k.1 then C d a else 0) *
            (if k = j then P.U d c else if j.1 + 1 = k.1 then mpcM2 P C d c else 0)) =
        (if i = j then P.U a c + (if i.1 < m then (Cᵀ * mpcM2 P C) a c else 0)
        else if j.1 + 1 = i.1 then mpcM2 P C a c
        else if i.1 + 1 = j.1 then (Cᵀ * P.U) a c
        else 0) := by
    have hsplit : ∀ k : Fin (m + 1), ∀ d : Fin nu,
        (if k = i then (if d = a then (1 : ℝ) else 0)
          else if i.1 + 1 = k.1 then C d a else 0) *
          (if k = j then P.U d c else if j.1 + 1 = k.1 then mpcM2 P C d c else 0) =
        (if k = i then (if d = a then (1 : ℝ) else 0) else 0) *
          (if k = j then P.U d c else if j.1 + 1 = k.1 then mpcM2 P C d c else 0) +
        (if i.1 + 1 = k.1 then C d a else 0) *
          (if k = j then P.U d c else if j.1 + 1 = k.1 then mpcM2 P C d c else 0) := fun k d ↦ by
      by_cases hki : k = i
      · subst hki; simp
      · simp [hki]
    simp_rw [hsplit, Finset.sum_add_distrib, sum_fin_ite_eq, sum_fin_ite_succ]
    by_cases hij : i = j
    · subst hij
      by_cases him : i.1 < m
      · simp [him, show (⟨i.1 + 1, by omega⟩ : Fin (m + 1)) ≠ i by simp [Fin.ext_iff],
          Matrix.mul_apply]
      · simp [him]
    · by_cases hsub : j.1 + 1 = i.1
      · by_cases him : i.1 < m <;> simp only [him, ↓reduceDIte]
        · have hne1 : (⟨i.1 + 1, by omega⟩ : Fin (m + 1)) ≠ j := by simp [Fin.ext_iff]; omega
          simp [hij, hsub, hne1]
        · simp [hij, hsub]
      · by_cases hsup : i.1 + 1 = j.1
        · have him : i.1 < m := by omega
          simp [hij, hsub, hsup, him, Matrix.mul_apply]
        · by_cases him : i.1 < m <;> simp only [him, ↓reduceDIte]
          · have hne1 : (⟨i.1 + 1, by omega⟩ : Fin (m + 1)) ≠ j := fun h ↦
              hsup (congrArg Fin.val h)
            have hne2 : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h.symm)
            simp [hij, hsub, hsup, hne1, hne2]
          · simp [hij, hsub, hsup]
  have hR :
      (∑ k : Fin (m + 1), ∑ d : Fin nx,
          (if k = i then P.bUe d a else 0) *
            (if k = j then (if k.1 < m then mpcM1 P C d c else (P.qTerm * P.bUe) d c)
            else if k.1 + 1 = j.1 then P.S d c else 0)) =
        (if i = j then (if i.1 < m then (P.bUeᵀ * mpcM1 P C) a c
          else (P.bUeᵀ * P.qTerm * P.bUe) a c)
        else if i.1 + 1 = j.1 then (P.bUeᵀ * P.S) a c else 0) := by
    rw [sum_fin_ite_eq]
    by_cases hij : i = j
    · subst hij; by_cases him : i.1 < m
      · simp [him, Matrix.mul_apply]
      · rw [Matrix.mul_assoc]; simp [him, Matrix.mul_apply]
    · by_cases hsup : i.1 + 1 = j.1
      · simp [hij, hsup, Matrix.mul_apply]
      · simp [hij, hsup]
  rw [hL, hR]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Matrix.blockTridiag_apply_same, mpcProjectedHessianDiag_def]
    split_ifs
    · simp [Matrix.add_apply]; ring
    · simp [Matrix.add_apply]
  · by_cases hsub : j.1 + 1 = i.1
    · obtain ⟨k, rfl, rfl⟩ : ∃ k : Fin m, i = k.succ ∧ j = k.castSucc :=
        ⟨⟨j.1, by omega⟩, Fin.ext hsub.symm, Fin.ext rfl⟩
      have hns : k.1 + 1 + 1 ≠ k.1 := by omega
      simp [hij, hns]
    · by_cases hsup : i.1 + 1 = j.1
      · obtain ⟨k, rfl, rfl⟩ : ∃ k : Fin m, i = k.castSucc ∧ j = k.succ :=
          ⟨⟨i.1, by omega⟩, Fin.ext rfl, Fin.ext hsup.symm⟩
        simp only [hij, hsub, hsup, ↓reduceIte, Matrix.blockTridiag_apply_castSucc_succ,
          Matrix.add_apply]; ring
      · rw [Matrix.blockTridiag_apply_eq_zero _ _ _ hij hsub hsup]; simp [hij, hsub, hsup]

/-- Block-tridiagonal projection of `Nᵀ * mpcHessian P * N` with `(mpcM2 P C)ᵀ` superdiagonal
blocks when `P.U` is symmetric. -/
theorem sparseNullBasis_transpose_mul_mpcHessian_mul_sparseNullBasis_of_isSymm {m nx nu mi : ℕ}
    (P : MPCProblem (m + 1) nx nu mi) (C : Matrix (Fin nu) (Fin nu) ℝ) (hU : P.U.IsSymm) :
    ((sparseNullBasis (T := m + 1) P.bUe C)ᵀ * mpcHessian P *
        sparseNullBasis (T := m + 1) P.bUe C).reindex
        (horizonBlockEquiv m nu) (horizonBlockEquiv m nu) =
      Matrix.blockTridiag (mpcProjectedHessianDiag P C) (fun _ ↦ mpcM2 P C)
        (fun _ ↦ (mpcM2 P C)ᵀ) := by
  rw [sparseNullBasis_transpose_mul_mpcHessian_mul_sparseNullBasis]
  have hsup : P.bUeᵀ * P.S + Cᵀ * P.U = (mpcM2 P C)ᵀ := by
    rw [mpcM2_def, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hU.eq]
  rw [hsup]

private lemma blockTridiag_add {m : ℕ} {ν : Fin (m + 1) → Type*} {R : Type*} [AddZeroClass R]
    (D₁ D₂ : ∀ k : Fin (m + 1), Matrix (ν k) (ν k) R)
    (L₁ L₂ : ∀ k : Fin m, Matrix (ν k.succ) (ν k.castSucc) R)
    (U₁ U₂ : ∀ k : Fin m, Matrix (ν k.castSucc) (ν k.succ) R) :
    Matrix.blockTridiag D₁ L₁ U₁ + Matrix.blockTridiag D₂ L₂ U₂ =
      Matrix.blockTridiag (fun k ↦ D₁ k + D₂ k) (fun k ↦ L₁ k + L₂ k)
        (fun k ↦ U₁ k + U₂ k) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  by_cases hd : a = b; · subst hd; simp
  by_cases hL : b.1 + 1 = a.1
  · obtain ⟨k, rfl, rfl⟩ : ∃ k : Fin m, a = k.succ ∧ b = k.castSucc :=
      ⟨⟨b.1, by omega⟩, Fin.ext hL.symm, Fin.ext rfl⟩; simp
  by_cases hU : a.1 + 1 = b.1
  · obtain ⟨k, rfl, rfl⟩ : ∃ k : Fin m, a = k.castSucc ∧ b = k.succ :=
      ⟨⟨a.1, by omega⟩, Fin.ext rfl, Fin.ext hU.symm⟩; simp
  rw [Matrix.add_apply,
    Matrix.blockTridiag_apply_eq_zero D₁ L₁ U₁ (i := ⟨a, x⟩) (j := ⟨b, y⟩) hd hL hU,
    Matrix.blockTridiag_apply_eq_zero D₂ L₂ U₂ (i := ⟨a, x⟩) (j := ⟨b, y⟩) hd hL hU,
    Matrix.blockTridiag_apply_eq_zero (fun k ↦ D₁ k + D₂ k) (fun k ↦ L₁ k + L₂ k)
      (fun k ↦ U₁ k + U₂ k) (i := ⟨a, x⟩) (j := ⟨b, y⟩) hd hL hU, add_zero]

private lemma smul_blockTridiag {m : ℕ} {ν : Fin (m + 1) → Type*} (c : ℝ)
    (D : ∀ k : Fin (m + 1), Matrix (ν k) (ν k) ℝ)
    (L : ∀ k : Fin m, Matrix (ν k.succ) (ν k.castSucc) ℝ)
    (U : ∀ k : Fin m, Matrix (ν k.castSucc) (ν k.succ) ℝ) :
    c • Matrix.blockTridiag D L U =
      Matrix.blockTridiag (fun k ↦ c • D k) (fun k ↦ c • L k) (fun k ↦ c • U k) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  by_cases hd : a = b; · subst hd; simp
  by_cases hL : b.1 + 1 = a.1
  · obtain ⟨k, rfl, rfl⟩ : ∃ k : Fin m, a = k.succ ∧ b = k.castSucc :=
      ⟨⟨b.1, by omega⟩, Fin.ext hL.symm, Fin.ext rfl⟩; simp
  by_cases hU : a.1 + 1 = b.1
  · obtain ⟨k, rfl, rfl⟩ : ∃ k : Fin m, a = k.castSucc ∧ b = k.succ :=
      ⟨⟨a.1, by omega⟩, Fin.ext rfl, Fin.ext hU.symm⟩; simp
  rw [Matrix.smul_apply,
    Matrix.blockTridiag_apply_eq_zero D L U (i := ⟨a, x⟩) (j := ⟨b, y⟩) hd hL hU,
    Matrix.blockTridiag_apply_eq_zero (fun k ↦ c • D k) (fun k ↦ c • L k)
      (fun k ↦ c • U k) (i := ⟨a, x⟩) (j := ⟨b, y⟩) hd hL hU, smul_zero]

/-- Block-tridiagonal projection of `Nᵀ * (2 • mpcHessian P) * N` for the scaled QP Hessian
`H = 2 • H_MPC`, assuming symmetry of `P.U`. -/
theorem sparseNullBasis_transpose_mul_two_smul_mpcHessian {m nx nu mi : ℕ}
    (P : MPCProblem (m + 1) nx nu mi) (C : Matrix (Fin nu) (Fin nu) ℝ) (hU : P.U.IsSymm) :
    ((sparseNullBasis (T := m + 1) P.bUe C)ᵀ * ((2 : ℝ) • mpcHessian P) *
        sparseNullBasis (T := m + 1) P.bUe C).reindex
        (horizonBlockEquiv m nu) (horizonBlockEquiv m nu) =
      Matrix.blockTridiag (fun k ↦ (2 : ℝ) • mpcProjectedHessianDiag P C k)
        (fun _ ↦ (2 : ℝ) • mpcM2 P C) (fun _ ↦ (2 : ℝ) • (mpcM2 P C)ᵀ) := by
  have hmul :
      ((sparseNullBasis (T := m + 1) P.bUe C)ᵀ * ((2 : ℝ) • mpcHessian P) *
          sparseNullBasis (T := m + 1) P.bUe C).reindex
          (horizonBlockEquiv m nu) (horizonBlockEquiv m nu) =
        (2 : ℝ) • (((sparseNullBasis (T := m + 1) P.bUe C)ᵀ * mpcHessian P *
          sparseNullBasis (T := m + 1) P.bUe C).reindex
          (horizonBlockEquiv m nu) (horizonBlockEquiv m nu)) := by
    ext i j; simp [Matrix.mul_smul, Matrix.smul_mul]
  rw [hmul, sparseNullBasis_transpose_mul_mpcHessian_mul_sparseNullBasis_of_isSymm P C hU,
    smul_blockTridiag]

private lemma mpcIneqMat_mul_sparseNullBasis_apply {m nx nu mi : ℕ}
    (P : MPCProblem (m + 1) nx nu mi) (C : Matrix (Fin nu) (Fin nu) ℝ)
    (k : Fin (m + 2)) (a : Fin mi) (j : Fin (m + 1)) (c : Fin nu) :
    (mpcIneqMat P * sparseNullBasis (T := m + 1) P.bUe C) (k, a) (j, c) =
      if k.1 = j.1 then P.bUi a c
      else if j.1 + 1 = k.1 then
        (if k.1 < m + 1 then mpcM3 P C a c else (P.aXi * P.bUe) a c)
      else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type, mpcIneqMat_inl, mpcIneqMat_inr, sparseNullBasis_inl,
    sparseNullBasis_inr]
  rw [Finset.sum_add_distrib]
  have h1 :
      (∑ l : Fin (m + 1), ∑ b : Fin nu,
          (if l.1 = k.1 then P.bUi a b else 0) *
            (if l = j then (if b = c then (1 : ℝ) else 0)
              else if j.1 + 1 = l.1 then C b c else 0)) =
        if k.1 = j.1 then P.bUi a c
        else if j.1 + 1 = k.1 then (if k.1 < m + 1 then (P.bUi * C) a c else 0) else 0 := by
    by_cases hk : k.1 < m + 1
    · let kl : Fin (m + 1) := ⟨k.1, hk⟩
      have heq : ∀ l : Fin (m + 1), l.1 = k.1 ↔ l = kl := fun l ↦ by simp [kl, Fin.ext_iff]
      simp_rw [heq, sum_fin_ite_eq]
      by_cases hkj : k.1 = j.1
      · simp [kl, hkj, show kl = j from Fin.ext hkj]
      · have hlj : kl ≠ j := fun h ↦ hkj (congrArg Fin.val h)
        by_cases hsucc : j.1 + 1 = k.1
        · simp [kl, hkj, hlj, hsucc, hk, Matrix.mul_apply]
        · simp [kl, hkj, hlj, hsucc]
    · simp [hk, show ∀ l : Fin (m + 1), l.1 ≠ k.1 from fun l h ↦ hk (h ▸ l.isLt),
        show k.1 ≠ j.1 from fun h ↦ hk (h ▸ j.isLt)]
  have h2 :
      (∑ l : Fin (m + 1), ∑ b : Fin nx,
          (if l.1 + 1 = k.1 then P.aXi a b else 0) * (if l = j then P.bUe b c else 0)) =
        if j.1 + 1 = k.1 then (P.aXi * P.bUe) a c else 0 := by
    rw [sum_fin_mul_ite_eq]; split_ifs <;> simp [Matrix.mul_apply]
  rw [h1, h2]
  by_cases hkj : k.1 = j.1
  · simp [hkj]
  · by_cases hsucc : j.1 + 1 = k.1
    · by_cases hklt : k.1 < m + 1 <;> simp [hkj, hsucc, hklt, mpcM3_def, add_comm]
    · simp [hkj, hsucc]

private lemma block_mul_ineqWeight_mul_apply {T mi n : ℕ} (wI lamI : MPCIneqIdx T mi → ℝ)
    (k : Fin (T + 1)) (A B : Matrix (Fin mi) (Fin n) ℝ) (a c : Fin n) :
    (Aᵀ * mpcIneqWeightBlock wI lamI k * B) a c =
      ∑ d : Fin mi, A d a * (lamI (k, d) / wI (k, d)) * B d c := by
  rw [Matrix.mul_assoc, mpcIneqWeightBlock_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Matrix.transpose_apply, Matrix.diagonal_mul]; ring

/-- Block-tridiagonal projection of `(A_i * N)ᵀ * diag(lamI / wI) * (A_i * N)`. -/
theorem sparseNullBasis_transpose_mul_mpcIneq_mul_sparseNullBasis {m nx nu mi : ℕ}
    (P : MPCProblem (m + 1) nx nu mi) (C : Matrix (Fin nu) (Fin nu) ℝ)
    (wI lamI : MPCIneqIdx (m + 1) mi → ℝ) :
    ((mpcIneqMat P * sparseNullBasis (T := m + 1) P.bUe C)ᵀ *
        Matrix.diagonal (fun r ↦ lamI r / wI r) *
        (mpcIneqMat P * sparseNullBasis (T := m + 1) P.bUe C)).reindex
        (horizonBlockEquiv m nu) (horizonBlockEquiv m nu) =
      Matrix.blockTridiag (mpcProjectedIneqDiag P C wI lamI) (mpcProjectedIneqSub P C wI lamI)
        (fun k ↦ (mpcProjectedIneqSub P C wI lamI k)ᵀ) := by
  ext ⟨i, a⟩ ⟨j, c⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, horizonBlockEquiv_symm_apply]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hright : ∀ (k : Fin (m + 2)) (d : Fin mi),
      ((mpcIneqMat P * sparseNullBasis (T := m + 1) P.bUe C)ᵀ *
          Matrix.diagonal (fun r ↦ lamI r / wI r)) (i, a) (k, d) =
        (mpcIneqMat P * sparseNullBasis (T := m + 1) P.bUe C) (k, d) (i, a) *
          (lamI (k, d) / wI (k, d)) := fun k d ↦ by rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  simp_rw [hright, mpcIneqMat_mul_sparseNullBasis_apply]
  have hterm : ∀ k : Fin (m + 2),
      (∑ d : Fin mi,
          (if k.1 = i.1 then P.bUi d a else if i.1 + 1 = k.1 then
            (if k.1 < m + 1 then mpcM3 P C d a else (P.aXi * P.bUe) d a) else 0) *
            (lamI (k, d) / wI (k, d)) *
            (if k.1 = j.1 then P.bUi d c else if j.1 + 1 = k.1 then
              (if k.1 < m + 1 then mpcM3 P C d c else (P.aXi * P.bUe) d c) else 0)) =
        (if k = i.castSucc then
          (if i = j then (P.bUiᵀ * mpcIneqWeightBlock wI lamI i.castSucc * P.bUi) a c
          else if j.1 + 1 = i.1 then
            (P.bUiᵀ * mpcIneqWeightBlock wI lamI i.castSucc * mpcM3 P C) a c else 0) else 0) +
        (if k = i.succ then
          let M := if i.1 < m then mpcM3 P C else P.aXi * P.bUe
          (if i = j then (Mᵀ * mpcIneqWeightBlock wI lamI i.succ * M) a c
          else if i.1 + 1 = j.1 then
            ((mpcM3 P C)ᵀ * mpcIneqWeightBlock wI lamI i.succ * P.bUi) a c else 0) else 0) := by
    intro k
    by_cases hki : k = i.castSucc
    · subst hki; have hk1 : (i.castSucc : Fin (m + 2)).1 = i.1 := Fin.val_castSucc i
      simp only [↓reduceIte, show i.castSucc ≠ i.succ by simp [Fin.ext_iff], add_zero, hk1]
      by_cases hij : i = j
      · subst hij; simp [block_mul_ineqWeight_mul_apply]
      · have hkj1 : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        by_cases hsub : j.1 + 1 = i.1 <;>
          simp [hij, hkj1, hsub, i.isLt, block_mul_ineqWeight_mul_apply]
    · by_cases hkis : k = i.succ
      · subst hkis; have hk1 : (i.succ : Fin (m + 2)).1 = i.1 + 1 := Fin.val_succ i
        simp only [show i.succ ≠ i.castSucc by simp [Fin.ext_iff], ↓reduceIte, zero_add, hk1,
          show i.1 + 1 ≠ i.1 by omega, show i.1 + 1 < m + 1 ↔ i.1 < m by omega]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, show i.1 + 1 ≠ i.1 by omega]
          by_cases him : i.1 < m <;>
            simp only [him, ↓reduceIte, block_mul_ineqWeight_mul_apply]
        · have hji1 : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h.symm)
          by_cases hsup : i.1 + 1 = j.1
          · simp [hij, hsup, show i.1 < m by omega, block_mul_ineqWeight_mul_apply]
          · simp [hij, hji1, hsup]
      · have h1 : k.1 ≠ i.1 := fun h ↦ hki (Fin.ext (by simpa [Fin.val_castSucc] using h))
        have h2 : i.1 + 1 ≠ k.1 := fun h ↦ hkis (Fin.ext (by simpa [Fin.val_succ] using h.symm))
        simp [hki, hkis, h1, h2]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hij : i = j; · subst hij; simp [mpcProjectedIneqDiag_def]
  by_cases hsub : j.1 + 1 = i.1
  · obtain ⟨k, rfl, rfl⟩ : ∃ k : Fin m, i = k.succ ∧ j = k.castSucc :=
      ⟨⟨j.1, by omega⟩, Fin.ext hsub.symm, Fin.ext rfl⟩
    have hns : k.1 + 1 + 1 ≠ k.1 := by omega
    simp [hij, hns, mpcProjectedIneqSub_def]
  by_cases hsup : i.1 + 1 = j.1
  · obtain ⟨k, rfl, rfl⟩ : ∃ k : Fin m, i = k.castSucc ∧ j = k.succ :=
      ⟨⟨i.1, by omega⟩, Fin.ext rfl, Fin.ext hsup.symm⟩
    simp only [hij, hsub, hsup, ↓reduceIte, Matrix.blockTridiag_apply_castSucc_succ, zero_add]
    have hsym_w : (mpcIneqWeightBlock wI lamI k.succ.castSucc)ᵀ =
        mpcIneqWeightBlock wI lamI k.succ.castSucc := by
      rw [mpcIneqWeightBlock_def, Matrix.diagonal_transpose]
    rw [mpcProjectedIneqSub_def, show k.castSucc.succ = k.succ.castSucc from rfl,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hsym_w,
      Matrix.mul_assoc]
  · rw [Matrix.blockTridiag_apply_eq_zero _ _ _ hij hsub hsup]; simp [hij, hsub, hsup]

private lemma projectedPhi_split {m nx nu mi : ℕ} (P : MPCProblem (m + 1) nx nu mi)
    (C : Matrix (Fin nu) (Fin nu) ℝ)
    (H : Matrix (MPCVarIdx (m + 1) nu nx) (MPCVarIdx (m + 1) nu nx) ℝ)
    (wI lamI : MPCIneqIdx (m + 1) mi → ℝ) :
    (sparseNullBasis (T := m + 1) P.bUe C)ᵀ * phiMatrix H (mpcIneqMat P) wI lamI *
        sparseNullBasis (T := m + 1) P.bUe C =
      (sparseNullBasis (T := m + 1) P.bUe C)ᵀ * H * sparseNullBasis (T := m + 1) P.bUe C +
        (mpcIneqMat P * sparseNullBasis (T := m + 1) P.bUe C)ᵀ *
          Matrix.diagonal (fun r ↦ lamI r / wI r) *
          (mpcIneqMat P * sparseNullBasis (T := m + 1) P.bUe C) := by
  rw [phiMatrix_def, Optimization.InteriorPoint.ipmScalingInvDiag_def, Matrix.mul_add,
    Matrix.add_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

private lemma reindex_add {α β : Type*} (e : α ≃ β) (A B : Matrix α α ℝ) :
    (A + B).reindex e e = A.reindex e e + B.reindex e e := by ext i j; rfl

/-- Block-tridiagonal projection of `Nᵀ * phiMatrix (mpcHessian P) (mpcIneqMat P) wI lamI * N`
under `horizonBlockEquiv m nu`. -/
theorem sparseNullBasis_transpose_mul_phiMatrix_mul_sparseNullBasis {m nx nu mi : ℕ}
    (P : MPCProblem (m + 1) nx nu mi) (C : Matrix (Fin nu) (Fin nu) ℝ)
    (wI lamI : MPCIneqIdx (m + 1) mi → ℝ) :
    ((sparseNullBasis (T := m + 1) P.bUe C)ᵀ *
        phiMatrix (mpcHessian P) (mpcIneqMat P) wI lamI *
        sparseNullBasis (T := m + 1) P.bUe C).reindex
        (horizonBlockEquiv m nu) (horizonBlockEquiv m nu) =
      Matrix.blockTridiag
        (fun k ↦ mpcProjectedHessianDiag P C k + mpcProjectedIneqDiag P C wI lamI k)
        (fun k ↦ mpcM2 P C + mpcProjectedIneqSub P C wI lamI k)
        (fun k ↦ (P.bUeᵀ * P.S + Cᵀ * P.U) + (mpcProjectedIneqSub P C wI lamI k)ᵀ) := by
  rw [projectedPhi_split, reindex_add,
    sparseNullBasis_transpose_mul_mpcHessian_mul_sparseNullBasis,
    sparseNullBasis_transpose_mul_mpcIneq_mul_sparseNullBasis, blockTridiag_add]

/-- Symmetric block-tridiagonal projection of
`Nᵀ * phiMatrix (mpcHessian P) (mpcIneqMat P) wI lamI * N` when `P.U.IsSymm`. -/
theorem sparseNullBasis_transpose_mul_phiMatrix_of_isSymm {m nx nu mi : ℕ}
    (P : MPCProblem (m + 1) nx nu mi) (C : Matrix (Fin nu) (Fin nu) ℝ)
    (wI lamI : MPCIneqIdx (m + 1) mi → ℝ) (hU : P.U.IsSymm) :
    ((sparseNullBasis (T := m + 1) P.bUe C)ᵀ *
        phiMatrix (mpcHessian P) (mpcIneqMat P) wI lamI *
        sparseNullBasis (T := m + 1) P.bUe C).reindex
        (horizonBlockEquiv m nu) (horizonBlockEquiv m nu) =
      Matrix.blockTridiag
        (fun k ↦ mpcProjectedHessianDiag P C k + mpcProjectedIneqDiag P C wI lamI k)
        (fun k ↦ mpcM2 P C + mpcProjectedIneqSub P C wI lamI k)
        (fun k ↦ (mpcM2 P C + mpcProjectedIneqSub P C wI lamI k)ᵀ) := by
  rw [sparseNullBasis_transpose_mul_phiMatrix_mul_sparseNullBasis]
  have hsup : P.bUeᵀ * P.S + Cᵀ * P.U = (mpcM2 P C)ᵀ := by
    rw [mpcM2_def, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hU.eq]
  simp_rw [hsup, ← Matrix.transpose_add]

/-- Symmetric block-tridiagonal projection of
`Nᵀ * phiMatrix ((2 : ℝ) • mpcHessian P) (mpcIneqMat P) wI lamI * N` corresponding to the QP
scaling `H = 2 • H_MPC`, when `P.U.IsSymm`. -/
theorem sparseNullBasis_transpose_mul_phiMatrix_two_smul {m nx nu mi : ℕ}
    (P : MPCProblem (m + 1) nx nu mi) (C : Matrix (Fin nu) (Fin nu) ℝ)
    (wI lamI : MPCIneqIdx (m + 1) mi → ℝ) (hU : P.U.IsSymm) :
    ((sparseNullBasis (T := m + 1) P.bUe C)ᵀ *
        phiMatrix ((2 : ℝ) • mpcHessian P) (mpcIneqMat P) wI lamI *
        sparseNullBasis (T := m + 1) P.bUe C).reindex
        (horizonBlockEquiv m nu) (horizonBlockEquiv m nu) =
      Matrix.blockTridiag
        (fun k ↦ (2 : ℝ) • mpcProjectedHessianDiag P C k + mpcProjectedIneqDiag P C wI lamI k)
        (fun k ↦ (2 : ℝ) • mpcM2 P C + mpcProjectedIneqSub P C wI lamI k)
        (fun k ↦ ((2 : ℝ) • mpcM2 P C + mpcProjectedIneqSub P C wI lamI k)ᵀ) := by
  rw [projectedPhi_split, reindex_add,
    sparseNullBasis_transpose_mul_two_smul_mpcHessian P C hU,
    sparseNullBasis_transpose_mul_mpcIneq_mul_sparseNullBasis, blockTridiag_add]
  simp_rw [← Matrix.transpose_smul, ← Matrix.transpose_add]

/-- Positive definiteness of the projected barrier matrix
`Nᵀ * phiMatrix (mpcHessian P) (mpcIneqMat P) wI lamI * N`. -/
theorem posDef_projectedMPCPhi {T nx nu mi : ℕ} {P : MPCProblem T nx nu mi}
    (C : Matrix (Fin nu) (Fin nu) ℝ) {wI lamI : MPCIneqIdx T mi → ℝ}
    (hW : P.stageWeightBlock.PosDef) (hQf : P.qTerm.PosDef)
    (hwlam : ∀ j, 0 < wI j ∧ 0 ≤ lamI j) :
    ((sparseNullBasis (T := T) P.bUe C)ᵀ * phiMatrix (mpcHessian P) (mpcIneqMat P) wI lamI *
      sparseNullBasis (T := T) P.bUe C).PosDef :=
  posDef_projectedPhi (posDef_projectedPhi_of_posDef (posDef_mpcHessian hW hQf)
    (sparseNullBasis_mulVec_injective P.bUe C)) hwlam

/-- Positive definiteness of the projected barrier matrix
`Nᵀ * phiMatrix ((2 : ℝ) • mpcHessian P) (mpcIneqMat P) wI lamI * N` for the QP scaling
`H = 2 • H_MPC`. -/
theorem posDef_projectedMPCPhi_two_smul {T nx nu mi : ℕ} {P : MPCProblem T nx nu mi}
    (C : Matrix (Fin nu) (Fin nu) ℝ) {wI lamI : MPCIneqIdx T mi → ℝ}
    (hW : P.stageWeightBlock.PosDef) (hQf : P.qTerm.PosDef)
    (hwlam : ∀ j, 0 < wI j ∧ 0 ≤ lamI j) :
    ((sparseNullBasis (T := T) P.bUe C)ᵀ *
      phiMatrix ((2 : ℝ) • mpcHessian P) (mpcIneqMat P) wI lamI *
      sparseNullBasis (T := T) P.bUe C).PosDef :=
  posDef_projectedPhi (posDef_projectedPhi_of_posDef
    ((posDef_mpcHessian hW hQf).smul (by norm_num))
    (sparseNullBasis_mulVec_injective P.bUe C)) hwlam

/-- Reindexed projected barrier matrix `Nᵀ * phiMatrix (mpcHessian P) ... * N` is positive
definite. -/
theorem posDef_projectedMPCPhi_reindex {m nx nu mi : ℕ} {P : MPCProblem (m + 1) nx nu mi}
    (C : Matrix (Fin nu) (Fin nu) ℝ) {wI lamI : MPCIneqIdx (m + 1) mi → ℝ}
    (hW : P.stageWeightBlock.PosDef) (hQf : P.qTerm.PosDef)
    (hwlam : ∀ j, 0 < wI j ∧ 0 ≤ lamI j) :
    (((sparseNullBasis (T := m + 1) P.bUe C)ᵀ *
        phiMatrix (mpcHessian P) (mpcIneqMat P) wI lamI *
        sparseNullBasis (T := m + 1) P.bUe C).reindex
      (horizonBlockEquiv m nu) (horizonBlockEquiv m nu)).PosDef :=
  (posDef_projectedMPCPhi C hW hQf hwlam).submatrix (horizonBlockEquiv m nu).symm.injective

/-- Reindexed projected barrier matrix `Nᵀ * phiMatrix ((2 : ℝ) • mpcHessian P) ... * N` is
positive definite. -/
theorem posDef_projectedMPCPhi_two_smul_reindex {m nx nu mi : ℕ} {P : MPCProblem (m + 1) nx nu mi}
    (C : Matrix (Fin nu) (Fin nu) ℝ) {wI lamI : MPCIneqIdx (m + 1) mi → ℝ}
    (hW : P.stageWeightBlock.PosDef) (hQf : P.qTerm.PosDef)
    (hwlam : ∀ j, 0 < wI j ∧ 0 ≤ lamI j) :
    (((sparseNullBasis (T := m + 1) P.bUe C)ᵀ *
        phiMatrix ((2 : ℝ) • mpcHessian P) (mpcIneqMat P) wI lamI *
        sparseNullBasis (T := m + 1) P.bUe C).reindex
      (horizonBlockEquiv m nu) (horizonBlockEquiv m nu)).PosDef :=
  (posDef_projectedMPCPhi_two_smul C hW hQf hwlam).submatrix (horizonBlockEquiv m nu).symm.injective

end Projections

/-! ### 3. Block Lower-Bidiagonal Cholesky Factorization and Solver -/

section BlockCholesky

private lemma lowerBidiag_off_entry {m : ℕ} {ν : Fin (m + 1) → Type*} [∀ k, Fintype (ν k)]
    (A_D : ∀ k : Fin (m + 1), Matrix (ν k) (ν k) ℝ)
    (A_L : ∀ k : Fin m, Matrix (ν k.succ) (ν k.castSucc) ℝ)
    (k₀ : Fin m) (x : ν k₀.succ) (y : ν k₀.castSucc) :
    let A := Matrix.blockTridiag A_D A_L (fun _ ↦ 0)
    (∑ k : Fin (m + 1), ∑ z : ν k, A ⟨k₀.succ, x⟩ ⟨k, z⟩ * A ⟨k₀.castSucc, y⟩ ⟨k, z⟩) =
      (A_L k₀ * (A_D k₀.castSucc)ᵀ) x y := by
  intro A
  rw [Fintype.sum_eq_single k₀.castSucc]
  · simp [A, Matrix.mul_apply]
  · intro k hk
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hks : k = k₀.succ
    · subst hks; simp [A]
    · by_cases hlt : k.1 < k₀.1
      · rw [show A ⟨k₀.succ, x⟩ ⟨k, z⟩ = 0 from Matrix.blockTridiag_apply_eq_zero A_D A_L
          (fun _ ↦ 0) (Ne.symm hks) (by simp; omega) (by simp; omega), zero_mul]
      · rw [show A ⟨k₀.castSucc, y⟩ ⟨k, z⟩ = 0 from Matrix.blockTridiag_apply_eq_zero A_D A_L
          (fun _ ↦ 0) hk.symm
          (by simp; have : k.1 ≠ k₀.1 := fun h ↦ hk (Fin.ext h); omega)
          (by simp; have : k.1 ≠ k₀.1 + 1 := fun h ↦ hks (Fin.ext h); omega), mul_zero]

private lemma blockTridiag_lowerBidiag_mul_transpose {m : ℕ} {ν : Fin (m + 1) → Type*}
    [∀ k, Fintype (ν k)]
    (A_D : ∀ k : Fin (m + 1), Matrix (ν k) (ν k) ℝ)
    (A_L : ∀ k : Fin m, Matrix (ν k.succ) (ν k.castSucc) ℝ) :
    let A := Matrix.blockTridiag A_D A_L (fun _ ↦ 0)
    A * Aᵀ = Matrix.blockTridiag
      (Fin.cases (A_D 0 * (A_D 0)ᵀ) fun k ↦ A_L k * (A_L k)ᵀ + A_D k.succ * (A_D k.succ)ᵀ)
      (fun k ↦ A_L k * (A_D k.castSucc)ᵀ) (fun k ↦ A_D k.castSucc * (A_L k)ᵀ) := by
  intro A
  have hzero : ∀ (a k : Fin (m + 1)) (x : ν a) (z : ν k),
      a ≠ k → k.1 + 1 ≠ a.1 → A ⟨a, x⟩ ⟨k, z⟩ = 0 := fun a k x z hak hL ↦ by
    by_cases hU : a.1 + 1 = k.1
    · obtain ⟨k₀, rfl⟩ : ∃ k₀ : Fin m, a = k₀.castSucc := ⟨⟨a.1, by omega⟩, Fin.ext rfl⟩
      obtain rfl : k = k₀.succ := Fin.ext hU.symm; simp [A]
    · exact Matrix.blockTridiag_apply_eq_zero _ _ _ hak hL hU
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [Matrix.mul_apply, Fintype.sum_sigma, Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; refine Fin.cases ?_ ?_ i x y
    · intro x₀ y₀; rw [Fintype.sum_eq_single (0 : Fin (m + 1))]
      · simp [A, Matrix.mul_apply]
      · intro k hk; refine Finset.sum_eq_zero fun z _ ↦ ?_
        rw [hzero 0 k x₀ z (Ne.symm hk) (by simp), zero_mul]
    · intro k₀ x₁ y₁
      have hne : k₀.castSucc ≠ k₀.succ := by simp [Fin.ext_iff]
      have hsum : (∑ k : Fin (m + 1), ∑ z : ν k, A ⟨k₀.succ, x₁⟩ ⟨k, z⟩ * A ⟨k₀.succ, y₁⟩ ⟨k, z⟩) =
          (∑ z : ν k₀.castSucc, A ⟨k₀.succ, x₁⟩ ⟨k₀.castSucc, z⟩ *
            A ⟨k₀.succ, y₁⟩ ⟨k₀.castSucc, z⟩) +
          (∑ z : ν k₀.succ, A ⟨k₀.succ, x₁⟩ ⟨k₀.succ, z⟩ * A ⟨k₀.succ, y₁⟩ ⟨k₀.succ, z⟩) := by
        rw [← Finset.sum_subset (Finset.subset_univ {k₀.castSucc, k₀.succ}), Finset.sum_pair hne]
        intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        rw [hzero k₀.succ k x₁ z (Ne.symm hk.2)
          (fun h ↦ hk.1 (Fin.ext (by simp [Fin.val_castSucc, Fin.val_succ] at h ⊢; omega))),
          zero_mul]
      rw [hsum]; simp [A, Matrix.mul_apply]
  by_cases hsub : j.1 + 1 = i.1
  · obtain ⟨k₀, rfl, rfl⟩ : ∃ k₀ : Fin m, i = k₀.succ ∧ j = k₀.castSucc :=
      ⟨⟨j.1, by omega⟩, Fin.ext hsub.symm, Fin.ext rfl⟩
    simpa [A] using lowerBidiag_off_entry A_D A_L k₀ x y
  by_cases hsup : i.1 + 1 = j.1
  · obtain ⟨k₀, rfl, rfl⟩ : ∃ k₀ : Fin m, i = k₀.castSucc ∧ j = k₀.succ :=
      ⟨⟨i.1, by omega⟩, Fin.ext rfl, Fin.ext hsup.symm⟩
    simp only [mul_comm (A ⟨k₀.castSucc, x⟩ _) (A ⟨k₀.succ, y⟩ _)]
    have h1 := lowerBidiag_off_entry A_D A_L k₀ y x
    simpa [A, Matrix.mul_apply, mul_comm] using h1
  · rw [Matrix.blockTridiag_apply_eq_zero _ _ _ hij hsub hsup]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
    have hpair : ∀ (a b : Fin (m + 1)) (xa : ν a) (yb : ν b),
        a.1 + 1 < b.1 → A ⟨a, xa⟩ ⟨k, z⟩ * A ⟨b, yb⟩ ⟨k, z⟩ = 0 := fun a b xa yb _ ↦ by
      by_cases hka : k.1 ≤ a.1
      · rw [hzero b k yb z (fun h ↦ by subst h; omega) (by omega), mul_zero]
      · rw [hzero a k xa z (fun h ↦ by subst h; omega) (by omega), zero_mul]
    rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with hlt | hgt
    · exact hpair i j x y (by omega)
    · rw [mul_comm]; exact hpair j i y x (by omega)

private lemma inv_mul_transpose_of_isUnit {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : IsUnit M) : (Mᵀ)⁻¹ * M⁻¹ = (M * Mᵀ)⁻¹ := by
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hMTdet : IsUnit Mᵀ.det := by simpa [Matrix.det_transpose] using hMdet
  symm; refine Matrix.inv_eq_right_inv ?_
  calc (M * Mᵀ) * ((Mᵀ)⁻¹ * M⁻¹) = M * ((Mᵀ * (Mᵀ)⁻¹) * M⁻¹) := by simp only [Matrix.mul_assoc]
    _ = M * (1 * M⁻¹) := by rw [Matrix.mul_nonsing_inv _ hMTdet]
    _ = 1 := by rw [Matrix.one_mul, Matrix.mul_nonsing_inv _ hMdet]

/-- **Block lower-bidiagonal Cholesky factorization and linear solver**: any positive-definite
block-tridiagonal matrix `Matrix.blockTridiag D L U` over finite linear-ordered blocks admits a
block lower-bidiagonal Cholesky factor `Lchol = Matrix.blockTridiag Ldiag Loff (fun _ ↦ 0)` where
each diagonal block `Ldiag k` is lower triangular with strictly positive diagonal entries
(`Ldiag k * (Ldiag k)ᵀ = blockTridiagSchur D L U k`), each subdiagonal block satisfies
`Loff k * (Ldiag k.castSucc)ᵀ = L k`, `Lchol * Lcholᵀ = Matrix.blockTridiag D L U`, and solving
`(Lchol * Lcholᵀ) *ᵥ z = f` is equivalent to `z = Matrix.blockTridiagSolve D L U f`. -/
theorem exists_blockLowerBidiagCholesky {m : ℕ} {ν : Fin (m + 1) → Type*}
    [∀ k, Fintype (ν k)] [∀ k, LinearOrder (ν k)]
    {D : ∀ k : Fin (m + 1), Matrix (ν k) (ν k) ℝ}
    {L : ∀ k : Fin m, Matrix (ν k.succ) (ν k.castSucc) ℝ}
    {U : ∀ k : Fin m, Matrix (ν k.castSucc) (ν k.succ) ℝ}
    (hT : (Matrix.blockTridiag D L U).PosDef) :
    ∃ (Ldiag : ∀ k : Fin (m + 1), Matrix (ν k) (ν k) ℝ)
      (Loff : ∀ k : Fin m, Matrix (ν k.succ) (ν k.castSucc) ℝ),
      (∀ k, (Ldiag k).IsLowerTriangular) ∧
      (∀ k i, 0 < Ldiag k i i) ∧
      (∀ k, Ldiag k * (Ldiag k)ᵀ = Matrix.blockTridiagSchur D L U k) ∧
      (Ldiag 0 * (Ldiag 0)ᵀ = D 0) ∧
      (∀ k, Loff k * (Ldiag k.castSucc)ᵀ = L k) ∧
      (∀ k, Ldiag k.succ * (Ldiag k.succ)ᵀ = D k.succ - Loff k * (Loff k)ᵀ) ∧
      Matrix.blockTridiag Ldiag Loff (fun _ ↦ 0) *
          (Matrix.blockTridiag Ldiag Loff (fun _ ↦ 0))ᵀ =
        Matrix.blockTridiag D L U ∧
      (∀ z f, (Matrix.blockTridiag Ldiag Loff (fun _ ↦ 0) *
          (Matrix.blockTridiag Ldiag Loff (fun _ ↦ 0))ᵀ) *ᵥ z = f ↔
        z = Matrix.blockTridiagSolve D L U f) := by
  classical
  have hS : ∀ k : Fin (m + 1), (Matrix.blockTridiagSchur D L U k).PosDef :=
    fun k ↦ Matrix.posDef_blockTridiagSchur hT k
  choose Ldiag hLdiag_tri hLdiag_nonneg hLdiag_eq using
    fun k ↦ (hS k).posSemidef.exists_isLowerTriangular_mul_transpose_self
  have hLdiag_pos : ∀ k i, 0 < Ldiag k i i := by
    intro k i
    have hdet_pos : 0 < (Matrix.blockTridiagSchur D L U k).det := (hS k).det_pos
    rw [hLdiag_eq k, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_of_isLowerTriangular (Ldiag k) (hLdiag_tri k), ← sq] at hdet_pos
    have hprod_ne : (∏ j : ν k, Ldiag k j j) ≠ 0 := fun hz ↦ by
      rw [hz] at hdet_pos; norm_num at hdet_pos
    exact lt_of_le_of_ne (hLdiag_nonneg k i)
      (Finset.prod_ne_zero_iff.mp hprod_ne i (Finset.mem_univ i)).symm
  have hLdiag_unit : ∀ k, IsUnit (Ldiag k) := fun k ↦ by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular (Ldiag k) (hLdiag_tri k),
      isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun i _ ↦ (hLdiag_pos k i).ne'
  have hLdiagT_det : ∀ k, IsUnit (Ldiag k)ᵀ.det := fun k ↦ by
    simpa [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det _).mp (hLdiag_unit k)
  let Loff : ∀ k : Fin m, Matrix (ν k.succ) (ν k.castSucc) ℝ :=
    fun k ↦ L k * ((Ldiag k.castSucc)ᵀ)⁻¹
  have hLoff_mul : ∀ k : Fin m, Loff k * (Ldiag k.castSucc)ᵀ = L k := fun k ↦ by
    dsimp only [Loff]; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hLdiagT_det k.castSucc),
      Matrix.mul_one]
  have hLU : ∀ k : Fin m, L k = (U k)ᵀ :=
    (Matrix.isSymm_blockTridiag_iff.mp (by simpa [Matrix.IsSymm] using hT.isHermitian.eq)).2
  have hLoff_gram : ∀ k : Fin m,
      Loff k * (Loff k)ᵀ = L k * (Matrix.blockTridiagSchur D L U k.castSucc)⁻¹ * U k := fun k ↦ by
    have hLT : (L k)ᵀ = U k := by rw [hLU k, Matrix.transpose_transpose]
    calc Loff k * (Loff k)ᵀ
        = (L k * ((Ldiag k.castSucc)ᵀ)⁻¹) * ((((Ldiag k.castSucc)ᵀ)⁻¹)ᵀ * (L k)ᵀ) := by
          simp only [Loff, Matrix.transpose_mul]
      _ = L k * (((Ldiag k.castSucc)ᵀ)⁻¹ * (Ldiag k.castSucc)⁻¹) * U k := by
          rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose, hLT]
          simp only [Matrix.mul_assoc]
      _ = L k * (Ldiag k.castSucc * (Ldiag k.castSucc)ᵀ)⁻¹ * U k := by
          rw [inv_mul_transpose_of_isUnit (hLdiag_unit k.castSucc)]
      _ = L k * (Matrix.blockTridiagSchur D L U k.castSucc)⁻¹ * U k := by
          rw [← hLdiag_eq k.castSucc]
  have hLdiag_succ : ∀ k : Fin m,
      Ldiag k.succ * (Ldiag k.succ)ᵀ = D k.succ - Loff k * (Loff k)ᵀ := fun k ↦ by
    rw [← hLdiag_eq k.succ, Matrix.blockTridiagSchur_succ, hLoff_gram k]
  have hLdiag_zero : Ldiag 0 * (Ldiag 0)ᵀ = D 0 := by
    rw [← hLdiag_eq 0, Matrix.blockTridiagSchur_zero]
  have hfac : Matrix.blockTridiag Ldiag Loff (fun _ ↦ 0) *
      (Matrix.blockTridiag Ldiag Loff (fun _ ↦ 0))ᵀ = Matrix.blockTridiag D L U := by
    rw [blockTridiag_lowerBidiag_mul_transpose Ldiag Loff]
    congr 1
    · funext k; refine Fin.cases hLdiag_zero (fun j ↦ by simp [hLdiag_succ j]) k
    · funext k; exact hLoff_mul k
    · funext k; dsimp only [Loff]
      rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
        ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hLdiag_unit k.castSucc)),
        Matrix.one_mul, hLU k, Matrix.transpose_transpose]
  refine ⟨Ldiag, Loff, hLdiag_tri, hLdiag_pos, fun k ↦ (hLdiag_eq k).symm, hLdiag_zero,
    hLoff_mul, hLdiag_succ, hfac, fun z f ↦ ?_⟩
  rw [hfac]; exact Matrix.blockTridiag_mulVec_eq_iff_of_posDef hT

private lemma reindex_mulVec_eq_iff {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix α α ℝ) (x r : α → ℝ) :
    M *ᵥ x = r ↔ M.reindex e e *ᵥ (x ∘ e.symm) = r ∘ e.symm := by
  have hmv : M.reindex e e *ᵥ (x ∘ e.symm) = (M *ᵥ x) ∘ e.symm := by
    ext b
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.reindex_apply]
    exact e.symm.sum_comp fun a ↦ M (e.symm b) a * x a
  rw [hmv]
  constructor
  · intro h; rw [h]
  · intro h; ext a; simpa only [Function.comp_apply, e.symm_apply_apply] using congrFun h (e a)

private lemma projectedMPCPhi_blockCholesky_solve {m nx nu mi : ℕ}
    (P : MPCProblem (m + 1) nx nu mi) (C : Matrix (Fin nu) (Fin nu) ℝ)
    (H : Matrix (MPCVarIdx (m + 1) nu nx) (MPCVarIdx (m + 1) nu nx) ℝ)
    (wI lamI : MPCIneqIdx (m + 1) mi → ℝ)
    (YDiag : Fin (m + 1) → Matrix (Fin nu) (Fin nu) ℝ)
    (YSub YSup : Fin m → Matrix (Fin nu) (Fin nu) ℝ)
    (hbt :
      ((sparseNullBasis (T := m + 1) P.bUe C)ᵀ * phiMatrix H (mpcIneqMat P) wI lamI *
          sparseNullBasis (T := m + 1) P.bUe C).reindex
          (horizonBlockEquiv m nu) (horizonBlockEquiv m nu) =
        Matrix.blockTridiag YDiag YSub YSup)
    (hPD : (Matrix.blockTridiag YDiag YSub YSup).PosDef)
    (r1 : MPCVarIdx (m + 1) nu nx → ℝ) (dZ : Fin (m + 1) × Fin nu → ℝ) :
    IsProjectedNormalStep (phiMatrix H (mpcIneqMat P) wI lamI)
        (sparseNullBasis (T := m + 1) P.bUe C) r1 dZ ↔
      dZ = Matrix.blockTridiagSolve YDiag YSub YSup
          (((sparseNullBasis (T := m + 1) P.bUe C)ᵀ *ᵥ r1) ∘ (horizonBlockEquiv m nu).symm) ∘
          horizonBlockEquiv m nu := by
  rw [isProjectedNormalStep_iff, reindex_mulVec_eq_iff (horizonBlockEquiv m nu), hbt,
    Matrix.blockTridiag_mulVec_eq_iff_of_posDef hPD]
  constructor
  · intro h; ext p
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
      congrFun h (horizonBlockEquiv m nu p)
  · intro h; rw [h]; ext ⟨k, a⟩; rfl

/-- **Projected MPC normal-equation block Cholesky factorization and solver**: under positive
definiteness of `P.stageWeightBlock` and `P.qTerm` and strict positivity `0 < wI j`, `0 ≤ lamI j`,
the reindexed projected barrier matrix `(Nᵀ * Φ * N).reindex (horizonBlockEquiv m nu) ...`
(for `Φ = phiMatrix (mpcHessian P) (mpcIneqMat P) wI lamI`) factors as `Lchol * Lcholᵀ` with
lower-bidiagonal Cholesky factor `Lchol` whose diagonal blocks are lower triangular with strictly
positive diagonal entries, and `IsProjectedNormalStep Φ N r1 dZ` is solved uniquely by
`Matrix.blockTridiagSolve`. -/
theorem exists_projectedMPCPhi_blockCholesky {m nx nu mi : ℕ}
    {P : MPCProblem (m + 1) nx nu mi} (C : Matrix (Fin nu) (Fin nu) ℝ)
    {wI lamI : MPCIneqIdx (m + 1) mi → ℝ} (hW : P.stageWeightBlock.PosDef)
    (hQf : P.qTerm.PosDef) (hwlam : ∀ j, 0 < wI j ∧ 0 ≤ lamI j) :
    (let N := sparseNullBasis (T := m + 1) P.bUe C
    let Φ := phiMatrix (mpcHessian P) (mpcIneqMat P) wI lamI
    let YDiag := fun k ↦ mpcProjectedHessianDiag P C k + mpcProjectedIneqDiag P C wI lamI k
    let YSub := fun k ↦ mpcM2 P C + mpcProjectedIneqSub P C wI lamI k
    let YSup := fun k ↦ (mpcM2 P C + mpcProjectedIneqSub P C wI lamI k)ᵀ
    ∃ (Ldiag : ∀ _ : Fin (m + 1), Matrix (Fin nu) (Fin nu) ℝ)
      (Loff : ∀ _ : Fin m, Matrix (Fin nu) (Fin nu) ℝ),
      (∀ k, (Ldiag k).IsLowerTriangular) ∧ (∀ k i, 0 < Ldiag k i i) ∧
      (∀ k, Ldiag k * (Ldiag k)ᵀ = Matrix.blockTridiagSchur YDiag YSub YSup k) ∧
      (∀ k, Loff k * (Ldiag k.castSucc)ᵀ = YSub k) ∧
      Matrix.blockTridiag Ldiag Loff (fun _ ↦ 0) *
          (Matrix.blockTridiag Ldiag Loff (fun _ ↦ 0))ᵀ =
        (Nᵀ * Φ * N).reindex (horizonBlockEquiv m nu) (horizonBlockEquiv m nu) ∧
      (∀ (r1 : MPCVarIdx (m + 1) nu nx → ℝ) (dZ : Fin (m + 1) × Fin nu → ℝ),
        IsProjectedNormalStep Φ N r1 dZ ↔ dZ = Matrix.blockTridiagSolve YDiag YSub YSup
          ((Nᵀ *ᵥ r1) ∘ (horizonBlockEquiv m nu).symm) ∘ horizonBlockEquiv m nu)) := by
  intro N Φ YDiag YSub YSup
  have hU : P.U.IsSymm := by
    simpa [Matrix.IsSymm] using (posDef_U_of_posDef_stageWeightBlock hW).isHermitian.eq
  have hbt : (Nᵀ * Φ * N).reindex (horizonBlockEquiv m nu) (horizonBlockEquiv m nu) =
      Matrix.blockTridiag YDiag YSub YSup :=
    sparseNullBasis_transpose_mul_phiMatrix_of_isSymm P C wI lamI hU
  have hPD : (Matrix.blockTridiag YDiag YSub YSup).PosDef := by
    rw [← hbt]; exact posDef_projectedMPCPhi_reindex C hW hQf hwlam
  obtain ⟨Ldiag, Loff, htri, hpos, hschur, _, hsub, _, hfac, _⟩ :=
    exists_blockLowerBidiagCholesky hPD
  exact ⟨Ldiag, Loff, htri, hpos, hschur, hsub, hfac.trans hbt.symm,
    projectedMPCPhi_blockCholesky_solve P C (mpcHessian P) wI lamI YDiag YSub YSup hbt hPD⟩

/-- Projected MPC normal-equation block Cholesky factorization and solver for the
doubled QP Hessian `H = 2 • mpcHessian P`. -/
theorem exists_projectedMPCPhi_two_smul_blockCholesky {m nx nu mi : ℕ}
    {P : MPCProblem (m + 1) nx nu mi} (C : Matrix (Fin nu) (Fin nu) ℝ)
    {wI lamI : MPCIneqIdx (m + 1) mi → ℝ} (hW : P.stageWeightBlock.PosDef)
    (hQf : P.qTerm.PosDef) (hwlam : ∀ j, 0 < wI j ∧ 0 ≤ lamI j) :
    (let N := sparseNullBasis (T := m + 1) P.bUe C
    let Φ := phiMatrix ((2 : ℝ) • mpcHessian P) (mpcIneqMat P) wI lamI
    let YDiag := fun k ↦
      (2 : ℝ) • mpcProjectedHessianDiag P C k + mpcProjectedIneqDiag P C wI lamI k
    let YSub := fun k ↦ (2 : ℝ) • mpcM2 P C + mpcProjectedIneqSub P C wI lamI k
    let YSup := fun k ↦ ((2 : ℝ) • mpcM2 P C + mpcProjectedIneqSub P C wI lamI k)ᵀ
    ∃ (Ldiag : ∀ _ : Fin (m + 1), Matrix (Fin nu) (Fin nu) ℝ)
      (Loff : ∀ _ : Fin m, Matrix (Fin nu) (Fin nu) ℝ),
      (∀ k, (Ldiag k).IsLowerTriangular) ∧ (∀ k i, 0 < Ldiag k i i) ∧
      (∀ k, Ldiag k * (Ldiag k)ᵀ = Matrix.blockTridiagSchur YDiag YSub YSup k) ∧
      (∀ k, Loff k * (Ldiag k.castSucc)ᵀ = YSub k) ∧
      Matrix.blockTridiag Ldiag Loff (fun _ ↦ 0) *
          (Matrix.blockTridiag Ldiag Loff (fun _ ↦ 0))ᵀ =
        (Nᵀ * Φ * N).reindex (horizonBlockEquiv m nu) (horizonBlockEquiv m nu) ∧
      (∀ (r1 : MPCVarIdx (m + 1) nu nx → ℝ) (dZ : Fin (m + 1) × Fin nu → ℝ),
        IsProjectedNormalStep Φ N r1 dZ ↔ dZ = Matrix.blockTridiagSolve YDiag YSub YSup
          ((Nᵀ *ᵥ r1) ∘ (horizonBlockEquiv m nu).symm) ∘ horizonBlockEquiv m nu)) := by
  intro N Φ YDiag YSub YSup
  have hU : P.U.IsSymm := by
    simpa [Matrix.IsSymm] using (posDef_U_of_posDef_stageWeightBlock hW).isHermitian.eq
  have hbt : (Nᵀ * Φ * N).reindex (horizonBlockEquiv m nu) (horizonBlockEquiv m nu) =
      Matrix.blockTridiag YDiag YSub YSup :=
    sparseNullBasis_transpose_mul_phiMatrix_two_smul P C wI lamI hU
  have hPD : (Matrix.blockTridiag YDiag YSub YSup).PosDef := by
    rw [← hbt]; exact posDef_projectedMPCPhi_two_smul_reindex C hW hQf hwlam
  obtain ⟨Ldiag, Loff, htri, hpos, hschur, _, hsub, _, hfac, _⟩ :=
    exists_blockLowerBidiagCholesky hPD
  exact ⟨Ldiag, Loff, htri, hpos, hschur, hsub, hfac.trans hbt.symm,
    projectedMPCPhi_blockCholesky_solve P C ((2 : ℝ) • mpcHessian P) wI lamI
      YDiag YSub YSup hbt hPD⟩

end BlockCholesky

/-! ### 4. Concrete Non-Degenerate Intended-Domain Witness (`T = 2, nx = 2, nu = 2, mi = 2`) -/

section Witness

/-- Non-degenerate `T = 2, nx = 2, nu = 2, mi = 2` MPC problem with invertible non-diagonal
`aXe`, invertible non-diagonal `bUe`, and non-diagonal `Q`, `qTerm`, `S`, `U`. -/
noncomputable def sampleSparseMPCProblem : MPCProblem 2 2 2 2 where
  aXe := Matrix.of ![![1, 1], ![0, 1]]
  bUe := Matrix.of ![![1, 0], ![1, 1]]
  Q := Matrix.of ![![4, 1], ![1, 4]]
  S := Matrix.of ![![1, 1], ![0, 1]]
  U := Matrix.of ![![3, 1], ![1, 4]]
  qTerm := Matrix.of ![![3, 1], ![1, 3]]
  q := ![1, 2]
  r := ![1, -1]
  qLinTerm := ![2, 1]
  c := ![ ![0, 1], ![1, 0]]
  aXi := Matrix.of ![![1, 0], ![0, 1]]
  bUi := Matrix.of ![![1, 1], ![0, -1]]
  bXui := ![-1, -1]
  bXuif := ![0, 0]

private lemma isUnit_sampleAXe : IsUnit sampleSparseMPCProblem.aXe := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]; simp [sampleSparseMPCProblem]

private lemma isUnit_sampleBUe : IsUnit sampleSparseMPCProblem.bUe := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]; simp [sampleSparseMPCProblem]

private lemma posDef_sampleSparseStageWeightBlock :
    sampleSparseMPCProblem.stageWeightBlock.PosDef := by
  have hsymm : sampleSparseMPCProblem.stageWeightBlock.IsHermitian := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [sampleSparseMPCProblem]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  have hexp : star v ⬝ᵥ sampleSparseMPCProblem.stageWeightBlock *ᵥ v =
      (v (Sum.inl 0) + v (Sum.inl 1)) ^ 2 + (v (Sum.inl 0) + v (Sum.inr 0)) ^ 2 +
        (v (Sum.inl 0) + v (Sum.inr 1)) ^ 2 + (v (Sum.inl 1) + v (Sum.inr 1)) ^ 2 +
        (v (Sum.inr 0) + v (Sum.inr 1)) ^ 2 + v (Sum.inl 0) ^ 2 + 2 * v (Sum.inl 1) ^ 2 +
        v (Sum.inr 0) ^ 2 + v (Sum.inr 1) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
      Fin.isValue, MPCProblem.stageWeightBlock_apply_inl_inl,
      MPCProblem.stageWeightBlock_apply_inl_inr, MPCProblem.stageWeightBlock_apply_inr_inl,
      MPCProblem.stageWeightBlock_apply_inr_inr, Matrix.transpose_apply, sampleSparseMPCProblem,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hexp]
  have hne : v (Sum.inl 0) ≠ 0 ∨ v (Sum.inl 1) ≠ 0 ∨ v (Sum.inr 0) ≠ 0 ∨ v (Sum.inr 1) ≠ 0 := by
    by_contra hnone; push Not at hnone; apply hv
    ext (i | i) <;> fin_cases i <;> tauto
  have hsum_pos : 0 < v (Sum.inl 0) ^ 2 + 2 * v (Sum.inl 1) ^ 2 +
      v (Sum.inr 0) ^ 2 + v (Sum.inr 1) ^ 2 := by
    rcases hne with h0 | h1 | h2 | h3
    · have := sq_pos_of_ne_zero h0; positivity
    · have := sq_pos_of_ne_zero h1; positivity
    · have := sq_pos_of_ne_zero h2; positivity
    · have := sq_pos_of_ne_zero h3; positivity
  linarith [sq_nonneg (v (Sum.inl 0) + v (Sum.inl 1)), sq_nonneg (v (Sum.inl 0) + v (Sum.inr 0)),
    sq_nonneg (v (Sum.inl 0) + v (Sum.inr 1)), sq_nonneg (v (Sum.inl 1) + v (Sum.inr 1)),
    sq_nonneg (v (Sum.inr 0) + v (Sum.inr 1))]

private lemma posDef_sampleSparseQTerm : sampleSparseMPCProblem.qTerm.PosDef := by
  have hsymm : sampleSparseMPCProblem.qTerm.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sampleSparseMPCProblem]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  have hexp : star v ⬝ᵥ sampleSparseMPCProblem.qTerm *ᵥ v =
      (v 0 + v 1) ^ 2 + 2 * v 0 ^ 2 + 2 * v 1 ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
      sampleSparseMPCProblem, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hexp]
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hnone; push Not at hnone; apply hv; ext i; fin_cases i <;> tauto
  rcases hne with h0 | h1
  · have := sq_pos_of_ne_zero h0; linarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]
  · have := sq_pos_of_ne_zero h1; linarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0)]

/-- Concrete non-degenerate `T = 2, nx = 2, nu = 2, mi = 2` intended-domain witness verifying:
invertibility of `aXe` and `bUe`, non-diagonality of `Q`, `qTerm`, `S`, `A_e * N = 0`,
`range N = ker A_e`, block-tridiagonal forms of `Nᵀ H N` and `Nᵀ Φ N`, positive definiteness,
block lower-bidiagonal Cholesky factorization `L * Lᵀ = Y`, and exact linear solve via
`Matrix.blockTridiagSolve`. -/
theorem sampleSparseMPC_verified :
    let P := sampleSparseMPCProblem
    let C := nullSpaceCoupling P.aXe P.bUe P.bUe⁻¹
    let N := sparseNullBasis (T := 2) P.bUe C
    let wI : MPCIneqIdx 2 2 → ℝ := fun _ ↦ 1
    let lamI : MPCIneqIdx 2 2 → ℝ := fun _ ↦ 1
    let Φ := phiMatrix (mpcHessian P) (mpcIneqMat P) wI lamI
    let YDiag := fun k ↦ mpcProjectedHessianDiag P C k + mpcProjectedIneqDiag P C wI lamI k
    let YSub := fun k ↦ mpcM2 P C + mpcProjectedIneqSub P C wI lamI k
    let YSup := fun k ↦ (mpcM2 P C + mpcProjectedIneqSub P C wI lamI k)ᵀ
    let Y := Matrix.blockTridiag YDiag YSub YSup
    let zTrue : (Σ _ : Fin 2, Fin 2) → ℝ :=
      fun ⟨k, i⟩ ↦ (![![(1 : ℝ), 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) k i
    let f := Y *ᵥ zTrue
    IsUnit P.aXe ∧ IsUnit P.bUe ∧ P.Q 0 1 ≠ 0 ∧ P.qTerm 0 1 ≠ 0 ∧ P.S 0 1 ≠ 0 ∧
      mpcEqMat P * N = 0 ∧
      LinearMap.range N.mulVecLin = LinearMap.ker (mpcEqMat P).mulVecLin ∧
      (Nᵀ * mpcHessian P * N).reindex (horizonBlockEquiv 1 2) (horizonBlockEquiv 1 2) =
        Matrix.blockTridiag (mpcProjectedHessianDiag P C) (fun _ ↦ mpcM2 P C)
          (fun _ ↦ (mpcM2 P C)ᵀ) ∧
      (Nᵀ * Φ * N).reindex (horizonBlockEquiv 1 2) (horizonBlockEquiv 1 2) = Y ∧
      (Nᵀ * Φ * N).PosDef ∧ Y.PosDef ∧
      (∃ (Ldiag : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℝ)
        (Loff : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℝ),
        (∀ k, (Ldiag k).IsLowerTriangular) ∧ (∀ k i, 0 < Ldiag k i i) ∧
        Matrix.blockTridiag Ldiag Loff (fun _ ↦ 0) *
          (Matrix.blockTridiag Ldiag Loff (fun _ ↦ 0))ᵀ = Y) ∧
      Matrix.blockTridiagSolve YDiag YSub YSup f = zTrue ∧
      Y *ᵥ Matrix.blockTridiagSolve YDiag YSub YSup f = f := by
  intro P C N wI lamI Φ YDiag YSub YSup Y zTrue f
  have hU : P.U.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, sampleSparseMPCProblem]
  have hY : (Nᵀ * Φ * N).reindex (horizonBlockEquiv 1 2) (horizonBlockEquiv 1 2) = Y :=
    sparseNullBasis_transpose_mul_phiMatrix_of_isSymm P C wI lamI hU
  have hwlam : ∀ j, 0 < wI j ∧ 0 ≤ lamI j := fun _ ↦ ⟨zero_lt_one, zero_le_one⟩
  have hY_pd : Y.PosDef := by
    rw [← hY]; exact posDef_projectedMPCPhi_reindex C
      posDef_sampleSparseStageWeightBlock posDef_sampleSparseQTerm hwlam
  obtain ⟨Ldiag, Loff, htri, hpos, _, _, _, _, hfac, _⟩ := exists_blockLowerBidiagCholesky hY_pd
  have hsolve : Matrix.blockTridiagSolve YDiag YSub YSup f = zTrue :=
    ((Matrix.blockTridiag_mulVec_eq_iff_of_posDef hY_pd).mp rfl).symm
  refine ⟨isUnit_sampleAXe, isUnit_sampleBUe,
    by simp [P, sampleSparseMPCProblem], by simp [P, sampleSparseMPCProblem],
    by simp [P, sampleSparseMPCProblem],
    mpcEqMat_mul_sparseNullBasis_eq_zero_of_isUnit P isUnit_sampleBUe,
    ker_mpcEqMat_eq_range_sparseNullBasis_of_isUnit P isUnit_sampleBUe,
    sparseNullBasis_transpose_mul_mpcHessian_mul_sparseNullBasis_of_isSymm P C hU,
    hY, posDef_projectedMPCPhi C posDef_sampleSparseStageWeightBlock posDef_sampleSparseQTerm hwlam,
    hY_pd, ⟨Ldiag, Loff, htri, hpos, hfac⟩, hsolve, by rw [hsolve]⟩

end Witness

end Papers.arxiv_2109_03338
