module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Gutin, "Towards a Singular Value
   Decomposition and spectral theory for all rings", arXiv:2112.10247,
   https://arxiv.org/abs/2112.10247. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.JordanNormalForm.Canonical
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2112_10247.FreeMonoids
public import Papers.arxiv_2112_10247.StarRings

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Contragredient Equivalence Generators and Chain Decomposition (`arXiv:2112.10247`)

Defines the six contragredient equivalence generator families over `ℂ ⊕ ℂ` and establishes
coordinate-free Fitting decomposition and graded Jordan chain decomposition for Theorem 3 Row 6
of Ran Gutin, *"Towards a Singular Value Decomposition and spectral theory for all rings"*
(`arXiv:2112.10247v1`, `svds_via_monoids.tex:368-369, 425`).

## Main declarations

- `Papers.arxiv_2112_10247.swapProdMat`, `Papers.arxiv_2112_10247.invGen`,
  `Papers.arxiv_2112_10247.wideGen`, `Papers.arxiv_2112_10247.tallGen`,
  `Papers.arxiv_2112_10247.nilLeftGen`, `Papers.arxiv_2112_10247.nilRightGen`
- `Papers.arxiv_2112_10247.theorem3Row6Generators`
- `Papers.arxiv_2112_10247.matA`, `Papers.arxiv_2112_10247.matC`,
  `Papers.arxiv_2112_10247.swapProdMatAdj`, `Papers.arxiv_2112_10247.swapProdBarAdj`
- `Papers.arxiv_2112_10247.gradedOp`, `Papers.arxiv_2112_10247.chainGen`,
  `Papers.arxiv_2112_10247.chainGen_mem_and_basis`,
  `Papers.arxiv_2112_10247.hasGenDecomp_of_nilpotent`

## Source correspondence

- §4, Theorem 3 Row 6 (`svds_via_monoids.tex:368-369, 425`): generator families, contragredient
  equivalence, Fitting splitting, and nilpotent chain decomposition.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2112_10247

open Matrix
open scoped MatrixGroups

/-! ### 1. Generator Families for `MatBar (SwapProd ℂ)` -/

/-- Package `(A, C)` of sizes `m × n` and `n × m` into `(A, Cᵀ)` over `SwapProd ℂ`. -/
@[expose]
def swapProdMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (C : Matrix (Fin n) (Fin m) ℂ) :
    Mat (SwapProd ℂ) :=
  ⟨m, n, Matrix.of fun i j ↦ ⟨A i j, C j i⟩⟩

/-- Invertible contragredient generator `(J_m(r e^{iθ}), J_m(r e^{iθ})ᵀ)` (`m × m`). -/
@[expose]
noncomputable def invGen (m : ℕ) (r θ : ℝ) : Mat (SwapProd ℂ) :=
  let J := Matrix.jordanFormBlock ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) m
  swapProdMat J J

/-- Wide nilpotent contragredient generator `([I_m, 0], [0; I_m]ᵀ)` (`m × (m + 1)`). -/
@[expose]
def wideGen (m : ℕ) : Mat (SwapProd ℂ) :=
  swapProdMat
    (Matrix.of fun (i : Fin m) (j : Fin (m + 1)) ↦ if (i : ℕ) = (j : ℕ) then (1 : ℂ) else 0)
    (Matrix.of fun (j : Fin (m + 1)) (i : Fin m) ↦ if (j : ℕ) = (i : ℕ) + 1 then (1 : ℂ) else 0)

/-- Tall nilpotent contragredient generator `([0; I_m], [I_m, 0]ᵀ)` (`(m + 1) × m`). -/
@[expose]
def tallGen (m : ℕ) : Mat (SwapProd ℂ) :=
  swapProdMat
    (Matrix.of fun (i : Fin (m + 1)) (j : Fin m) ↦ if (i : ℕ) = (j : ℕ) + 1 then (1 : ℂ) else 0)
    (Matrix.of fun (j : Fin m) (i : Fin (m + 1)) ↦ if (j : ℕ) = (i : ℕ) then (1 : ℂ) else 0)

/-- Left nilpotent square generator `(J_m(0), I_mᵀ)` (`m × m`). -/
@[expose]
def nilLeftGen (m : ℕ) : Mat (SwapProd ℂ) :=
  swapProdMat (Matrix.jordanFormBlock 0 m) (1 : Matrix (Fin m) (Fin m) ℂ)

/-- Right nilpotent square generator `(I_m, J_m(0)ᵀ)` (`m × m`). -/
@[expose]
def nilRightGen (m : ℕ) : Mat (SwapProd ℂ) :=
  swapProdMat (1 : Matrix (Fin m) (Fin m) ℂ) (Matrix.jordanFormBlock 0 m)

/-- Generating set of `MatBar (SwapProd ℂ)` from Theorem 3 Row 6 (`svds_via_monoids.tex:368-369`),
where `m ∈ ℕ₊` (`0 < m`; since `{0_{1,0}, 0_{0,1}}` is listed explicitly and `m = 0` would give
the empty `0 × 0` matrix `0`). -/
@[expose]
def theorem3Row6Generators : Set (MatBar (SwapProd ℂ)) :=
  {a | ∃ (m : ℕ) (_ : 0 < m) (r : ℝ) (_ : 0 < r) (θ : ℝ) (_ : 0 ≤ θ ∧ θ < Real.pi),
      a = (invGen m r θ).toBar} ∪
  {a | ∃ (m : ℕ) (_ : 0 < m), a = (wideGen m).toBar} ∪
  {a | ∃ (m : ℕ) (_ : 0 < m), a = (tallGen m).toBar} ∪
  {a | ∃ (m : ℕ) (_ : 0 < m), a = (nilLeftGen m).toBar} ∪
  {a | ∃ (m : ℕ) (_ : 0 < m), a = (nilRightGen m).toBar} ∪
  {(Mat.zeroOneZero (SwapProd ℂ)).toBar, (Mat.zeroZeroOne (SwapProd ℂ)).toBar}

/-! ### 2. Contragredient Equivalence, Linear Equivalences, and Adjoint Involution -/

private def swapFstHom : SwapProd ℂ →+* ℂ :=
  ⟨⟨⟨SwapProd.fst, rfl⟩, fun _ _ ↦ rfl⟩, rfl, fun _ _ ↦ rfl⟩

private def swapSndHom : SwapProd ℂ →+* ℂ :=
  ⟨⟨⟨SwapProd.snd, rfl⟩, fun _ _ ↦ rfl⟩, rfl, fun _ _ ↦ rfl⟩

private lemma swap_map_mul_fst {m k n : ℕ}
    (M : Matrix (Fin m) (Fin k) (SwapProd ℂ)) (N : Matrix (Fin k) (Fin n) (SwapProd ℂ)) :
    (M * N).map SwapProd.fst = M.map SwapProd.fst * N.map SwapProd.fst :=
  Matrix.map_mul (f := swapFstHom)

private lemma swap_map_mul_snd {m k n : ℕ}
    (M : Matrix (Fin m) (Fin k) (SwapProd ℂ)) (N : Matrix (Fin k) (Fin n) (SwapProd ℂ)) :
    (M * N).map SwapProd.snd = M.map SwapProd.snd * N.map SwapProd.snd :=
  Matrix.map_mul (f := swapSndHom)

private lemma swap_conjTranspose_fst {m n : ℕ} (M : Matrix (Fin m) (Fin n) (SwapProd ℂ)) :
    Mᴴ.map SwapProd.fst = (M.map SwapProd.snd)ᵀ := by ext i j; rfl

private lemma swap_conjTranspose_snd {m n : ℕ} (M : Matrix (Fin m) (Fin n) (SwapProd ℂ)) :
    Mᴴ.map SwapProd.snd = (M.map SwapProd.fst)ᵀ := by ext i j; rfl

/-- First component matrix `A` of `M : Mat (SwapProd ℂ)`. -/
@[expose]
def matA (M : Mat (SwapProd ℂ)) : Matrix (Fin M.rows) (Fin M.cols) ℂ :=
  M.matrix.map SwapProd.fst

/-- Second component matrix `C` (transposed) of `M : Mat (SwapProd ℂ)`. -/
@[expose]
def matC (M : Mat (SwapProd ℂ)) : Matrix (Fin M.cols) (Fin M.rows) ℂ :=
  (M.matrix.map SwapProd.snd)ᵀ

/-- `matA` applied to `swapProdMat A C` returns `A`. -/
@[simp]
theorem matA_swapProdMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (C : Matrix (Fin n) (Fin m) ℂ) : matA (swapProdMat A C) = A := by ext i j; rfl

/-- `matC` applied to `swapProdMat A C` returns `C`. -/
@[simp]
theorem matC_swapProdMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (C : Matrix (Fin n) (Fin m) ℂ) : matC (swapProdMat A C) = C := by ext i j; rfl

/-- `matA` distributes over direct sum as `blockDiagMat`. -/
theorem matA_add (M₁ M₂ : Mat (SwapProd ℂ)) :
    matA (M₁ + M₂) = blockDiagMat (matA M₁) (matA M₂) := by
  ext i j; rcases finSumFinEquiv.surjective i with ⟨si, rfl⟩
  rcases finSumFinEquiv.surjective j with ⟨sj, rfl⟩
  cases si <;> cases sj <;> simp [matA, blockDiagMat_def]

/-- `matC` distributes over direct sum as `blockDiagMat`. -/
theorem matC_add (M₁ M₂ : Mat (SwapProd ℂ)) :
    matC (M₁ + M₂) = blockDiagMat (matC M₁) (matC M₂) := by
  ext i j; rcases finSumFinEquiv.surjective i with ⟨si, rfl⟩
  rcases finSumFinEquiv.surjective j with ⟨sj, rfl⟩
  cases si <;> cases sj <;> simp [matC, blockDiagMat_def]

/-- Linear equivalence induced by a pair of mutually inverse matrices. -/
theorem toLin'_linEquiv {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    ∃ e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ),
      (∀ x, e x = Matrix.toLin' P x) ∧ (∀ x, e.symm x = Matrix.toLin' Q x) :=
  ⟨LinearEquiv.ofLinearMap (Matrix.toLin' P) (Matrix.toLin' Q)
    (by rw [← Matrix.toLin'_mul, hPQ, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, hQP, Matrix.toLin'_one]), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `Matrix.toLin' A` is injective when `A` is a unit. -/
theorem toLin'_injective_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) :
    Function.Injective (Matrix.toLin' A) := by
  rcases hA with ⟨u, rfl⟩; intro x y h
  have h1 := congrArg (Matrix.toLin' u.inv) h
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, u.inv_val,
    Matrix.toLin'_one] at h1; exact h1

private lemma isUnitaryMatrix_swapProd_of_inv {n : ℕ} {P Pinv : Matrix (Fin n) (Fin n) ℂ}
    (h1 : P * Pinv = 1) (h2 : Pinv * P = 1) :
    IsUnitaryMatrix (Matrix.of fun i j ↦ (⟨P i j, Pinv j i⟩ : SwapProd ℂ)) := by
  let U : Matrix (Fin n) (Fin n) (SwapProd ℂ) := Matrix.of fun i j ↦ ⟨P i j, Pinv j i⟩
  have hfst : U.map SwapProd.fst = P := by ext i j; rfl
  have hsnd : U.map SwapProd.snd = Pinvᵀ := by ext i j; rfl
  have h1f : (1 : Matrix (Fin n) (Fin n) (SwapProd ℂ)).map SwapProd.fst = 1 :=
    Matrix.map_one swapFstHom rfl rfl
  have h1s : (1 : Matrix (Fin n) (Fin n) (SwapProd ℂ)).map SwapProd.snd = 1 :=
    Matrix.map_one swapSndHom rfl rfl
  refine ⟨?_, ?_⟩ <;> ext i j
  · change ((U * Uᴴ).map SwapProd.fst) i j = ((1 : Matrix _ _ (SwapProd ℂ)).map SwapProd.fst) i j
    rw [swap_map_mul_fst, swap_conjTranspose_fst, hfst, hsnd, Matrix.transpose_transpose, h1, h1f]
  · change ((U * Uᴴ).map SwapProd.snd) i j = ((1 : Matrix _ _ (SwapProd ℂ)).map SwapProd.snd) i j
    rw [swap_map_mul_snd, swap_conjTranspose_snd, hfst, hsnd, ← Matrix.transpose_mul, h1,
      Matrix.transpose_one, h1s]
  · change ((Uᴴ * U).map SwapProd.fst) i j = ((1 : Matrix _ _ (SwapProd ℂ)).map SwapProd.fst) i j
    rw [swap_map_mul_fst, swap_conjTranspose_fst, hfst, hsnd, Matrix.transpose_transpose, h2, h1f]
  · change ((Uᴴ * U).map SwapProd.snd) i j = ((1 : Matrix _ _ (SwapProd ℂ)).map SwapProd.snd) i j
    rw [swap_map_mul_snd, swap_conjTranspose_snd, hfst, hsnd, ← Matrix.transpose_mul, h2,
      Matrix.transpose_one, h1s]

/-- Contragredient equivalence of `(matA M₁, matC M₁)` and `(matA M₂, matC M₂)` implies
`Mat.UnitaryEquiv M₁ M₂`. -/
theorem matUnitaryEquiv_of_linearEquiv {M₁ M₂ : Mat (SwapProd ℂ)}
    (eV : (Fin M₁.rows → ℂ) ≃ₗ[ℂ] (Fin M₂.rows → ℂ))
    (eW : (Fin M₁.cols → ℂ) ≃ₗ[ℂ] (Fin M₂.cols → ℂ))
    (hA : ∀ w, eV (Matrix.toLin' (matA M₁) w) = Matrix.toLin' (matA M₂) (eW w))
    (hC : ∀ v, eW (Matrix.toLin' (matC M₁) v) = Matrix.toLin' (matC M₂) (eV v)) :
    Mat.UnitaryEquiv M₁ M₂ := by
  have hr : M₁.rows = M₂.rows := by simpa [Module.finrank_fin_fun] using eV.finrank_eq
  have hc : M₁.cols = M₂.cols := by simpa [Module.finrank_fin_fun] using eW.finrank_eq
  cases M₁ with | mk r₁ c₁ mat₁ => cases M₂ with | mk r₂ c₂ mat₂ =>
  dsimp at hr hc eV eW hA hC; subst hr hc
  let P := LinearMap.toMatrix' eV.symm.toLinearMap; let Pinv := LinearMap.toMatrix' eV.toLinearMap
  let Q := LinearMap.toMatrix' eW.symm.toLinearMap; let Qinv := LinearMap.toMatrix' eW.toLinearMap
  have hmul : ∀ {k : ℕ} (e : (Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)),
      LinearMap.toMatrix' e.symm.toLinearMap * LinearMap.toMatrix' e.toLinearMap = 1 ∧
      LinearMap.toMatrix' e.toLinearMap * LinearMap.toMatrix' e.symm.toLinearMap = 1 := fun e ↦
    ⟨by rw [← LinearMap.toMatrix'_comp, show e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id
          from LinearMap.ext e.symm_apply_apply, LinearMap.toMatrix'_id],
     by rw [← LinearMap.toMatrix'_comp, show e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id
          from LinearMap.ext e.apply_symm_apply, LinearMap.toMatrix'_id]⟩
  have hA_mat : mat₁.map SwapProd.fst = P * mat₂.map SwapProd.fst * Qinv :=
    Matrix.toLin'.injective (LinearMap.ext fun w ↦ by
      have hw := congrArg eV.symm (hA w); rw [eV.symm_apply_apply] at hw
      simp only [Matrix.toLin'_mul, LinearMap.comp_apply, P, Qinv, Matrix.toLin'_toMatrix']
      exact hw)
  have hC_mat : (mat₁.map SwapProd.snd)ᵀ = Q * (mat₂.map SwapProd.snd)ᵀ * Pinv :=
    Matrix.toLin'.injective (LinearMap.ext fun v ↦ by
      have hv := congrArg eW.symm (hC v); rw [eW.symm_apply_apply] at hv
      simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Q, Pinv, Matrix.toLin'_toMatrix']
      exact hv)
  let U : Matrix (Fin r₁) (Fin r₁) (SwapProd ℂ) := Matrix.of fun i j ↦ ⟨P i j, Pinv j i⟩
  let V : Matrix (Fin c₁) (Fin c₁) (SwapProd ℂ) := Matrix.of fun i j ↦ ⟨Q i j, Qinv j i⟩
  refine ⟨rfl, rfl, U, V, isUnitaryMatrix_swapProd_of_inv (hmul eV).1 (hmul eV).2,
    isUnitaryMatrix_swapProd_of_inv (hmul eW).1 (hmul eW).2, ?_⟩
  rw [castMatrix_rfl]
  have hUf : U.map SwapProd.fst = P := by ext i j; rfl
  have hUs : U.map SwapProd.snd = Pinvᵀ := by ext i j; rfl
  have hVf : V.map SwapProd.fst = Q := by ext i j; rfl
  have hVs : V.map SwapProd.snd = Qinvᵀ := by ext i j; rfl
  ext i j
  · change (mat₁.map SwapProd.fst) i j = ((U * mat₂ * Vᴴ).map SwapProd.fst) i j
    rw [swap_map_mul_fst, swap_map_mul_fst, swap_conjTranspose_fst, hUf, hVs,
      Matrix.transpose_transpose, hA_mat]
  · change (mat₁.map SwapProd.snd) i j = ((U * mat₂ * Vᴴ).map SwapProd.snd) i j
    rw [swap_map_mul_snd, swap_map_mul_snd, swap_conjTranspose_snd, hUs, hVf]
    have hCT := congrArg Matrix.transpose hC_mat
    rw [Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, ← Matrix.mul_assoc] at hCT
    exact congrFun (congrFun hCT i) j

/-- `Mat.UnitaryEquiv M₁ M₂` induces contragredient linear equivalences between `(matA M₁, matC M₁)`
and `(matA M₂, matC M₂)`. -/
theorem linearEquiv_of_matUnitaryEquiv {M₁ M₂ : Mat (SwapProd ℂ)}
    (h : Mat.UnitaryEquiv M₁ M₂) :
    ∃ (eV : (Fin M₁.rows → ℂ) ≃ₗ[ℂ] (Fin M₂.rows → ℂ))
      (eW : (Fin M₁.cols → ℂ) ≃ₗ[ℂ] (Fin M₂.cols → ℂ)),
      (∀ w, eV (Matrix.toLin' (matA M₁) w) = Matrix.toLin' (matA M₂) (eW w)) ∧
      (∀ v, eW (Matrix.toLin' (matC M₁) v) = Matrix.toLin' (matC M₂) (eV v)) := by
  rcases h with ⟨hr, hc, U, V, hU, hV, hmat⟩
  cases M₁ with | mk r₁ c₁ mat₁ => cases M₂ with | mk r₂ c₂ mat₂ =>
  dsimp at hr hc U V hU hV hmat; subst hr hc; simp only [castMatrix_rfl] at hmat
  have hunit : ∀ {k : ℕ} (W : Matrix (Fin k) (Fin k) (SwapProd ℂ)), IsUnitaryMatrix W →
      W.map SwapProd.fst * (W.map SwapProd.snd)ᵀ = 1 ∧
      (W.map SwapProd.snd)ᵀ * W.map SwapProd.fst = 1 := fun {k} W hW ↦ by
    have h1 : (1 : Matrix (Fin k) (Fin k) (SwapProd ℂ)).map SwapProd.fst = 1 :=
      Matrix.map_one swapFstHom rfl rfl
    exact ⟨by have h := congrArg (Matrix.map · SwapProd.fst) hW.1
              rwa [swap_map_mul_fst, swap_conjTranspose_fst, h1] at h,
           by have h := congrArg (Matrix.map · SwapProd.fst) hW.2
              rwa [swap_map_mul_fst, swap_conjTranspose_fst, h1] at h⟩
  obtain ⟨eV, heV, -⟩ := toLin'_linEquiv (hunit U hU).2 (hunit U hU).1
  obtain ⟨eW, heW, -⟩ := toLin'_linEquiv (hunit V hV).2 (hunit V hV).1
  have hA : (U.map SwapProd.snd)ᵀ * mat₁.map SwapProd.fst =
      mat₂.map SwapProd.fst * (V.map SwapProd.snd)ᵀ := by
    have h1 := congrArg (Matrix.map · SwapProd.fst) hmat
    rw [swap_map_mul_fst, swap_map_mul_fst, swap_conjTranspose_fst] at h1
    rw [h1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (hunit U hU).2, Matrix.one_mul]
  have hC : (V.map SwapProd.snd)ᵀ * (mat₁.map SwapProd.snd)ᵀ =
      (mat₂.map SwapProd.snd)ᵀ * (U.map SwapProd.snd)ᵀ := by
    have h1 := congrArg (fun X ↦ (X.map SwapProd.snd)ᵀ) hmat
    rw [swap_map_mul_snd, swap_map_mul_snd, swap_conjTranspose_snd, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose] at h1
    rw [h1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (hunit V hV).2, Matrix.one_mul]
  refine ⟨eV, eW, fun w ↦ ?_, fun v ↦ ?_⟩
  · simpa [heV, heW, matA, Matrix.toLin'_mul] using
      LinearMap.congr_fun (congrArg Matrix.toLin' hA) w
  · simpa [heV, heW, matC, Matrix.toLin'_mul] using
      LinearMap.congr_fun (congrArg Matrix.toLin' hC) v

/-- Conjugate-transpose involution on `Mat (SwapProd ℂ)`, swapping the two coordinates of a pair. -/
@[expose]
def swapProdMatAdj (M : Mat (SwapProd ℂ)) : Mat (SwapProd ℂ) := ⟨M.cols, M.rows, M.matrixᴴ⟩

/-- `matA (swapProdMatAdj M) = matC M`. -/
@[simp]
theorem matA_swapProdMatAdj (M : Mat (SwapProd ℂ)) : matA (swapProdMatAdj M) = matC M := by
  ext i j; rfl

/-- `matC (swapProdMatAdj M) = matA M`. -/
@[simp]
theorem matC_swapProdMatAdj (M : Mat (SwapProd ℂ)) : matC (swapProdMatAdj M) = matA M := by
  ext i j; rfl

/-- `swapProdMatAdj` is an involution on `Mat (SwapProd ℂ)`. -/
@[simp]
theorem swapProdMatAdj_involutive (M : Mat (SwapProd ℂ)) :
    swapProdMatAdj (swapProdMatAdj M) = M :=
  Mat.ext rfl rfl (by
    change castMatrix rfl rfl M.matrixᴴᴴ = M.matrix
    rw [castMatrix_rfl, Matrix.conjTranspose_conjTranspose])

/-- Additive involution on `MatBar (SwapProd ℂ)` induced by `swapProdMatAdj`. -/
@[expose]
noncomputable def swapProdBarAdj : MatBar (SwapProd ℂ) →+ MatBar (SwapProd ℂ) where
  toFun := Quotient.map (sa := Mat.unitaryEquivSetoid (SwapProd ℂ))
    (sb := Mat.unitaryEquivSetoid (SwapProd ℂ)) swapProdMatAdj
    (fun _ _ h ↦ by
      obtain ⟨eV, eW, hA, hC⟩ := linearEquiv_of_matUnitaryEquiv h
      exact matUnitaryEquiv_of_linearEquiv eW eV hC hA)
  map_zero' := Quotient.sound (s := Mat.unitaryEquivSetoid (SwapProd ℂ))
    (by rw [show swapProdMatAdj (0 : Mat (SwapProd ℂ)) = 0 from
      Mat.ext rfl rfl (by ext i j <;> exact Fin.elim0 i)])
  map_add' x y := Quotient.inductionOn₂ x y fun M₁ M₂ ↦ by
    have hadd : swapProdMatAdj (M₁ + M₂) = swapProdMatAdj M₁ + swapProdMatAdj M₂ :=
      Mat.ext rfl rfl (by
        change castMatrix rfl rfl (blockDiagMat M₁.matrix M₂.matrix)ᴴ =
          blockDiagMat M₁.matrixᴴ M₂.matrixᴴ
        rw [castMatrix_rfl, blockDiagMat_conjTranspose])
    change (swapProdMatAdj (M₁ + M₂)).toBar = (swapProdMatAdj M₁).toBar + (swapProdMatAdj M₂).toBar
    rw [hadd, Mat.toBar_add]

/-- `swapProdBarAdj` acts on `M.toBar` by `(swapProdMatAdj M).toBar`. -/
@[simp]
theorem swapProdBarAdj_toBar (M : Mat (SwapProd ℂ)) :
    swapProdBarAdj M.toBar = (swapProdMatAdj M).toBar :=
  rfl

private lemma swapProdBarAdj_mem_closure {x : MatBar (SwapProd ℂ)}
    (hx : x ∈ AddSubmonoid.closure theorem3Row6Generators) :
    swapProdBarAdj x ∈ AddSubmonoid.closure theorem3Row6Generators := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    refine AddSubmonoid.subset_closure ?_
    rcases hy with (((((⟨m, hm, r, hr, θ, hθ, rfl⟩ | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩) |
        ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩) | (rfl | rfl))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        ⟨m, hm, r, hr, θ, hθ,
          congrArg Mat.toBar (Mat.ext rfl rfl (by ext i j <;> rfl))⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr
        ⟨m, hm, congrArg Mat.toBar (Mat.ext rfl rfl (by ext i j <;> rfl))⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨m, hm, congrArg Mat.toBar (Mat.ext rfl rfl (by ext i j <;> rfl))⟩))))
    · exact Or.inl (Or.inr ⟨m, hm, congrArg Mat.toBar (Mat.ext rfl rfl (by ext i j <;> rfl))⟩)
    · exact Or.inl (Or.inl (Or.inr
        ⟨m, hm, congrArg Mat.toBar (Mat.ext rfl rfl (by ext i j <;> rfl))⟩))
    · exact Or.inr (Or.inr
        (congrArg Mat.toBar (Mat.ext rfl rfl (by ext i j <;> exact Fin.elim0 i))))
    · exact Or.inr (Or.inl
        (congrArg Mat.toBar (Mat.ext rfl rfl (by ext i j <;> exact Fin.elim0 j))))
  | zero => rw [map_zero]; exact AddSubmonoid.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact AddSubmonoid.add_mem _ ha hb

/-! ### 3. Coordinate-Free Fitting Splitting and Nilpotent Chain Decomposition -/

/-- Existence of a generator-sum decomposition for a pair of linear maps `(f, g)`. -/
@[expose]
def HasGenDecomp {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (f : W →ₗ[ℂ] V) (g : V →ₗ[ℂ] W) : Prop :=
  ∃ M : Mat (SwapProd ℂ),
    M.toBar ∈ AddSubmonoid.closure theorem3Row6Generators ∧
    ∃ (eV : V ≃ₗ[ℂ] (Fin M.rows → ℂ)) (eW : W ≃ₗ[ℂ] (Fin M.cols → ℂ)),
      (∀ w, eV (f w) = Matrix.toLin' (matA M) (eW w)) ∧
      (∀ v, eW (g v) = Matrix.toLin' (matC M) (eV v))

/-- Transport `HasGenDecomp` backward along a pair of linear equivalences. -/
theorem hasGenDecomp_of_linearEquiv {V₁ W₁ V₂ W₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup W₁] [Module ℂ W₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    [AddCommGroup W₂] [Module ℂ W₂]
    {f₁ : W₁ →ₗ[ℂ] V₁} {g₁ : V₁ →ₗ[ℂ] W₁} {f₂ : W₂ →ₗ[ℂ] V₂} {g₂ : V₂ →ₗ[ℂ] W₂}
    (eV : V₁ ≃ₗ[ℂ] V₂) (eW : W₁ ≃ₗ[ℂ] W₂)
    (hf : ∀ w, eV (f₁ w) = f₂ (eW w)) (hg : ∀ v, eW (g₁ v) = g₂ (eV v))
    (h : HasGenDecomp f₂ g₂) : HasGenDecomp f₁ g₁ := by
  rcases h with ⟨M, hM, eV₂, eW₂, hA, hC⟩
  exact ⟨M, hM, eV.trans eV₂, eW.trans eW₂,
    fun w ↦ by simp [hf w, hA], fun v ↦ by simp [hg v, hC]⟩

private lemma hasGenDecomp_swap {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {f : W →ₗ[ℂ] V} {g : V →ₗ[ℂ] W} (h : HasGenDecomp f g) : HasGenDecomp g f := by
  rcases h with ⟨M, hM, eV, eW, hA, hC⟩
  exact ⟨swapProdMatAdj M, swapProdBarAdj_mem_closure hM, eW, eV,
    fun v ↦ by rw [matA_swapProdMatAdj]; exact hC v,
    fun w ↦ by rw [matC_swapProdMatAdj]; exact hA w⟩

/-- `HasGenDecomp` holds trivially when both spaces are subsingletons. -/
theorem hasGenDecomp_of_subsingleton {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (hV : Subsingleton V) (hW : Subsingleton W) (f : W →ₗ[ℂ] V) (g : V →ₗ[ℂ] W) :
    HasGenDecomp f g :=
  ⟨0, AddSubmonoid.zero_mem _,
    ⟨⟨⟨fun _ i ↦ Fin.elim0 i, fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩,
      fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩, fun _ ↦ 0,
      fun _ ↦ Subsingleton.elim _ _, fun _ ↦ funext fun i ↦ Fin.elim0 i⟩,
    ⟨⟨⟨fun _ i ↦ Fin.elim0 i, fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩,
      fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩, fun _ ↦ 0,
      fun _ ↦ Subsingleton.elim _ _, fun _ ↦ funext fun i ↦ Fin.elim0 i⟩,
    fun _ ↦ funext fun i ↦ Fin.elim0 i, fun _ ↦ funext fun i ↦ Fin.elim0 i⟩

/-- Coordinate equivalence `(Fin m₁ → ℂ) × (Fin m₂ → ℂ) ≃ₗ[ℂ] (Fin (m₁ + m₂) → ℂ)`. -/
@[expose]
def prodFunEquivFinAdd (m₁ m₂ : ℕ) :
    ((Fin m₁ → ℂ) × (Fin m₂ → ℂ)) ≃ₗ[ℂ] (Fin (m₁ + m₂) → ℂ) where
  toFun p i := match finSumFinEquiv.symm i with | Sum.inl a => p.1 a | Sum.inr b => p.2 b
  invFun v := (fun a ↦ v (Fin.castAdd m₂ a), fun b ↦ v (Fin.natAdd m₁ b))
  left_inv p := by ext a <;> simp [finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]
  right_inv v := by ext i; rcases finSumFinEquiv.surjective i with ⟨s, rfl⟩
                    cases s <;> simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  map_add' p q := by ext i; rcases finSumFinEquiv.surjective i with ⟨s, rfl⟩; cases s <;> simp
  map_smul' c p := by ext i; rcases finSumFinEquiv.surjective i with ⟨s, rfl⟩; cases s <;> simp

/-- `Matrix.toLin' (blockDiagMat A₁ A₂)` acts compatibly with `prodFunEquivFinAdd`. -/
theorem toLin'_blockDiagMat_apply {m₁ n₁ m₂ n₂ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n₁) ℂ) (A₂ : Matrix (Fin m₂) (Fin n₂) ℂ)
    (p : (Fin n₁ → ℂ) × (Fin n₂ → ℂ)) :
    Matrix.toLin' (blockDiagMat A₁ A₂) (prodFunEquivFinAdd n₁ n₂ p) =
      prodFunEquivFinAdd m₁ m₂ (Matrix.toLin' A₁ p.1, Matrix.toLin' A₂ p.2) := by
  ext i; rcases finSumFinEquiv.surjective i with ⟨si, rfl⟩
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  cases si <;> simp [prodFunEquivFinAdd, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    Matrix.mulVec, dotProduct]

/-- Direct sum of two pairs admitting `HasGenDecomp` admits `HasGenDecomp`. -/
theorem hasGenDecomp_prod {V₁ W₁ V₂ W₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup W₁] [Module ℂ W₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    [AddCommGroup W₂] [Module ℂ W₂]
    {f₁ : W₁ →ₗ[ℂ] V₁} {g₁ : V₁ →ₗ[ℂ] W₁} {f₂ : W₂ →ₗ[ℂ] V₂} {g₂ : V₂ →ₗ[ℂ] W₂}
    (h₁ : HasGenDecomp f₁ g₁) (h₂ : HasGenDecomp f₂ g₂) :
    HasGenDecomp (LinearMap.prodMap f₁ f₂) (LinearMap.prodMap g₁ g₂) := by
  rcases h₁ with ⟨M₁, hM₁, eV₁, eW₁, hA₁, hC₁⟩; rcases h₂ with ⟨M₂, hM₂, eV₂, eW₂, hA₂, hC₂⟩
  refine ⟨M₁ + M₂, by rw [Mat.toBar_add]; exact AddSubmonoid.add_mem _ hM₁ hM₂,
    (LinearEquiv.prodCongr eV₁ eV₂).trans (prodFunEquivFinAdd M₁.rows M₂.rows),
    (LinearEquiv.prodCongr eW₁ eW₂).trans (prodFunEquivFinAdd M₁.cols M₂.cols), ?_, ?_⟩
  · rintro ⟨w₁, w₂⟩
    change prodFunEquivFinAdd M₁.rows M₂.rows (eV₁ (f₁ w₁), eV₂ (f₂ w₂)) =
      Matrix.toLin' (matA (M₁ + M₂)) (prodFunEquivFinAdd M₁.cols M₂.cols (eW₁ w₁, eW₂ w₂))
    rw [matA_add]
    exact (congrArg (prodFunEquivFinAdd M₁.rows M₂.rows)
        (Prod.ext (hA₁ w₁) (hA₂ w₂))).trans
      (toLin'_blockDiagMat_apply (matA M₁) (matA M₂) (eW₁ w₁, eW₂ w₂)).symm
  · rintro ⟨v₁, v₂⟩
    change prodFunEquivFinAdd M₁.cols M₂.cols (eW₁ (g₁ v₁), eW₂ (g₂ v₂)) =
      Matrix.toLin' (matC (M₁ + M₂)) (prodFunEquivFinAdd M₁.rows M₂.rows (eV₁ v₁, eV₂ v₂))
    rw [matC_add]
    exact (congrArg (prodFunEquivFinAdd M₁.cols M₂.cols)
        (Prod.ext (hC₁ v₁) (hC₂ v₂))).trans
      (toLin'_blockDiagMat_apply (matC M₁) (matC M₂) (eV₁ v₁, eV₂ v₂)).symm

/-- Complementary invariant submodule pair splitting for `HasGenDecomp`. -/
theorem hasGenDecomp_of_isCompl {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {f : W →ₗ[ℂ] V} {g : V →ₗ[ℂ] W} {V₁ V₂ : Submodule ℂ V} {W₁ W₂ : Submodule ℂ W}
    (hV : IsCompl V₁ V₂) (hW : IsCompl W₁ W₂)
    (hf₁ : ∀ w ∈ W₁, f w ∈ V₁) (hf₂ : ∀ w ∈ W₂, f w ∈ V₂)
    (hg₁ : ∀ v ∈ V₁, g v ∈ W₁) (hg₂ : ∀ v ∈ V₂, g v ∈ W₂)
    (h₁ : HasGenDecomp
      (LinearMap.codRestrict V₁ (f.comp W₁.subtype) fun w ↦ hf₁ w.1 w.2)
      (LinearMap.codRestrict W₁ (g.comp V₁.subtype) fun v ↦ hg₁ v.1 v.2))
    (h₂ : HasGenDecomp
      (LinearMap.codRestrict V₂ (f.comp W₂.subtype) fun w ↦ hf₂ w.1 w.2)
      (LinearMap.codRestrict W₂ (g.comp V₂.subtype) fun v ↦ hg₂ v.1 v.2)) :
    HasGenDecomp f g := by
  let pV := Submodule.prodEquivOfIsCompl V₁ V₂ hV; let pW := Submodule.prodEquivOfIsCompl W₁ W₂ hW
  refine hasGenDecomp_of_linearEquiv pV.symm pW.symm ?_ ?_ (hasGenDecomp_prod h₁ h₂)
  · intro w; obtain ⟨⟨w₁, w₂⟩, rfl⟩ := pW.surjective w; apply pV.injective
    rw [pV.apply_symm_apply, pW.symm_apply_apply]; exact map_add f w₁.1 w₂.1
  · intro v; obtain ⟨⟨v₁, v₂⟩, rfl⟩ := pV.surjective v; apply pW.injective
    rw [pW.apply_symm_apply, pV.symm_apply_apply]; exact map_add g v₁.1 v₂.1

/-- Fitting decomposition: `ker (h ^ N)` and `range (h ^ N)` are complementary when
`finrank ℂ E ≤ N`. -/
theorem fitting_isCompl_ker_range {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (h : Module.End ℂ E) (N : ℕ) (hN : Module.finrank ℂ E ≤ N) :
    IsCompl (LinearMap.ker (h ^ N)) (LinearMap.range (h ^ N)) := by
  have hmono : ∀ k, LinearMap.ker (h ^ k) ≤ LinearMap.ker (h ^ (k + 1)) := fun k x hx ↦ by
    rw [LinearMap.mem_ker] at hx ⊢; rw [pow_succ', mul_apply_eq_comp, hx, map_zero]
  have hstep : ∃ k ≤ Module.finrank ℂ E, LinearMap.ker (h ^ (k + 1)) = LinearMap.ker (h ^ k) := by
    by_contra hall; push Not at hall
    have hgrow : ∀ k ≤ Module.finrank ℂ E + 1, k ≤ Module.finrank ℂ (LinearMap.ker (h ^ k)) := by
      intro k hk; induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have := Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_of_ne (hmono k) (Ne.symm (hall k (by omega))))
        have := ih (by omega); omega
    have := hgrow (Module.finrank ℂ E + 1) le_rfl
    have := Submodule.finrank_le (LinearMap.ker (h ^ (Module.finrank ℂ E + 1))); omega
  obtain ⟨k, hk_le, hk_eq⟩ := hstep
  have hconst : ∀ m, LinearMap.ker (h ^ (k + m)) = LinearMap.ker (h ^ k) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      refine le_antisymm (fun x hx ↦ ?_) (ih.symm.le.trans (hmono (k + m)))
      have hx' : (h ^ m) x ∈ LinearMap.ker (h ^ (k + 1)) := by
        rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_add,
          show k + 1 + m = k + (m + 1) by omega]; exact LinearMap.mem_ker.mp hx
      have hx'' : x ∈ LinearMap.ker (h ^ (k + m)) := by
        rw [LinearMap.mem_ker, pow_add, mul_apply_eq_comp]; exact LinearMap.mem_ker.mp (hk_eq ▸ hx')
      rwa [ih] at hx''
  have hstab : LinearMap.ker (h ^ (2 * N)) = LinearMap.ker (h ^ N) := by
    rw [show 2 * N = k + (2 * N - k) by omega, hconst, show N = k + (N - k) by omega, hconst]
  have hdisj : Disjoint (LinearMap.ker (h ^ N)) (LinearMap.range (h ^ N)) :=
    Submodule.disjoint_def.mpr fun x hx ⟨y, hy⟩ ↦ by
      subst hy
      have hy' : y ∈ LinearMap.ker (h ^ (2 * N)) := by
        rw [LinearMap.mem_ker, show 2 * N = N + N by omega, pow_add, mul_apply_eq_comp]
        exact LinearMap.mem_ker.mp hx
      rwa [hstab, LinearMap.mem_ker] at hy'
  refine ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (h ^ N)) (LinearMap.range (h ^ N))
  rw [hdisj.eq_bot, finrank_bot, add_zero] at h1
  have := LinearMap.finrank_range_add_finrank_ker (h ^ N); omega

/-! #### Step 3.2: Unified chain-basis generators and nilpotent decomposition -/

/-- Graded operator `T(v, w) = (f w, g v)` on `V × W`. -/
@[expose]
def gradedOp {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (f : W →ₗ[ℂ] V) (g : V →ₗ[ℂ] W) : Module.End ℂ (V × W) where
  toFun p := (f p.2, g p.1)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Pointwise evaluation of `gradedOp f g`. -/
@[simp]
theorem gradedOp_apply {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (f : W →ₗ[ℂ] V) (g : V →ₗ[ℂ] W) (p : V × W) :
    gradedOp f g p = (f p.2, g p.1) := rfl

/-- Parity vanishing of iterates `(gradedOp f g)^k` on `(v, 0)` and `(0, w)`. -/
theorem gradedOp_pow_parity {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (f : W →ₗ[ℂ] V) (g : V →ₗ[ℂ] W) (k : ℕ) :
    (Even k → (∀ v, ((gradedOp f g ^ k) (v, 0)).2 = 0) ∧
      (∀ w, ((gradedOp f g ^ k) (0, w)).1 = 0)) ∧
    (Odd k → (∀ v, ((gradedOp f g ^ k) (v, 0)).1 = 0) ∧
      (∀ w, ((gradedOp f g ^ k) (0, w)).2 = 0)) := by
  induction k with
  | zero => exact ⟨fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, fun h ↦ absurd h (by simp)⟩
  | succ k ih =>
    refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
    · rcases ih.2 (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)) with ⟨hv, hw⟩
      exact ⟨fun v ↦ by rw [pow_succ', mul_apply_eq_comp]; change g _ = 0; rw [hv v, map_zero],
             fun w ↦ by rw [pow_succ', mul_apply_eq_comp]; change f _ = 0; rw [hw w, map_zero]⟩
    · rcases ih.1 (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)) with ⟨hv, hw⟩
      exact ⟨fun v ↦ by rw [pow_succ', mul_apply_eq_comp]; change f _ = 0; rw [hv v, map_zero],
             fun w ↦ by rw [pow_succ', mul_apply_eq_comp]; change g _ = 0; rw [hw w, map_zero]⟩

private lemma exists_linearForm_apply_eq_one {E : Type*} [AddCommGroup E] [Module ℂ E]
    {x : E} (hx : x ≠ 0) : ∃ φ : E →ₗ[ℂ] ℂ, φ x = 1 := by
  let ι : ℂ →ₗ[ℂ] E := LinearMap.toSpanSingleton ℂ E x
  have hinj : Function.Injective ι := fun a b hab ↦
    sub_eq_zero.mp ((smul_eq_zero.mp
      (by simpa [ι, sub_smul] using sub_eq_zero.mpr hab)).resolve_right hx)
  obtain ⟨φ, hφ⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  exact ⟨φ, by simpa [ι] using LinearMap.congr_fun hφ 1⟩

private lemma toLin'_single {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (j : Fin n) :
    Matrix.toLin' A (Pi.single j (1 : ℂ)) = fun i ↦ A i j := by
  ext i; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma nilLeftGen_chain_basis {m : ℕ} :
    ∃ (bV : Module.Basis (Fin ((m + m + 1) / 2)) ℂ (Fin m → ℂ))
      (bW : Module.Basis (Fin ((m + m) / 2)) ℂ (Fin m → ℂ)),
      (∀ k : Fin ((m + m) / 2),
        Matrix.toLin' (Matrix.jordanFormBlock (0 : ℂ) m) (bW k) =
          if h : k.1 + 1 < (m + m + 1) / 2 then bV ⟨k.1 + 1, h⟩ else 0) ∧
      (∀ k : Fin ((m + m + 1) / 2),
        Matrix.toLin' (1 : Matrix (Fin m) (Fin m) ℂ) (bV k) =
          if h : k.1 < (m + m) / 2 then bW ⟨k.1, h⟩ else 0) := by
  have h1 : (m + m + 1) / 2 = m := by omega
  have h2 : (m + m) / 2 = m := by omega
  let eV : Fin m ≃ Fin ((m + m + 1) / 2) := Fin.revPerm.trans (finCongr h1.symm)
  let eW : Fin m ≃ Fin ((m + m) / 2) := Fin.revPerm.trans (finCongr h2.symm)
  let bV := (Pi.basisFun ℂ (Fin m)).reindex eV
  let bW := (Pi.basisFun ℂ (Fin m)).reindex eW
  have heV : ∀ k : Fin ((m + m + 1) / 2), (eV.symm k : ℕ) = m - (k.1 + 1) := fun k ↦ by
    simp [eV, Fin.val_rev]
  have heW : ∀ k : Fin ((m + m) / 2), (eW.symm k : ℕ) = m - (k.1 + 1) := fun k ↦ by
    simp [eW, Fin.val_rev]
  refine ⟨bV, bW, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [Module.Basis.reindex_apply, Pi.basisFun_apply, toLin'_single]
    split_ifs with hk
    · rw [Module.Basis.reindex_apply, Pi.basisFun_apply]
      ext i; rw [Pi.single_apply, Matrix.jordanFormBlock_apply]
      have hiff : i = eV.symm ⟨k.1 + 1, hk⟩ ↔ (eW.symm k : ℕ) = (i : ℕ) + 1 := by
        rw [Fin.ext_iff, heV, heW]; dsimp only; have := i.isLt; have := k.isLt; omega
      by_cases hi : i = eW.symm k
      · subst hi
        have hne : eW.symm k ≠ eV.symm ⟨k.1 + 1, hk⟩ := fun h ↦ by
          have := congrArg Fin.val h; rw [heV, heW] at this; have := k.isLt; omega
        simp [hne]
      · simp [hi, hiff]
    · ext i
      have h0 : (eW.symm k : ℕ) = 0 := by rw [heW]; have := k.isLt; omega
      simp [Matrix.jordanFormBlock_apply, h0]
  · split_ifs with hk
    · rw [Matrix.toLin'_one, LinearMap.id_apply, Module.Basis.reindex_apply,
        Module.Basis.reindex_apply, Pi.basisFun_apply, Pi.basisFun_apply]
      congr 1
    · exfalso; have := k.isLt; omega

private lemma tallGen_chain_basis {m : ℕ} :
    ∃ (bV : Module.Basis (Fin ((2 * m + 1 + 1) / 2)) ℂ (Fin (m + 1) → ℂ))
      (bW : Module.Basis (Fin ((2 * m + 1) / 2)) ℂ (Fin m → ℂ)),
      (∀ k : Fin ((2 * m + 1) / 2),
        Matrix.toLin' (Matrix.of fun (i : Fin (m + 1)) (j : Fin m) ↦
          if (i : ℕ) = (j : ℕ) + 1 then (1 : ℂ) else 0) (bW k) =
          if h : k.1 + 1 < (2 * m + 1 + 1) / 2 then bV ⟨k.1 + 1, h⟩ else 0) ∧
      (∀ k : Fin ((2 * m + 1 + 1) / 2),
        Matrix.toLin' (Matrix.of fun (i : Fin m) (j : Fin (m + 1)) ↦
          if (i : ℕ) = (j : ℕ) then (1 : ℂ) else 0) (bV k) =
          if h : k.1 < (2 * m + 1) / 2 then bW ⟨k.1, h⟩ else 0) := by
  have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  let eV : Fin (m + 1) ≃ Fin ((2 * m + 1 + 1) / 2) := finCongr h1.symm
  let eW : Fin m ≃ Fin ((2 * m + 1) / 2) := finCongr h2.symm
  let bV := (Pi.basisFun ℂ (Fin (m + 1))).reindex eV
  let bW := (Pi.basisFun ℂ (Fin m)).reindex eW
  have heV : ∀ k : Fin ((2 * m + 1 + 1) / 2), (eV.symm k : ℕ) = k.1 := fun k ↦ by simp [eV]
  have heW : ∀ k : Fin ((2 * m + 1) / 2), (eW.symm k : ℕ) = k.1 := fun k ↦ by simp [eW]
  refine ⟨bV, bW, fun k ↦ ?_, fun k ↦ ?_⟩
  · split_ifs with hk
    · rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply, Pi.basisFun_apply,
        Pi.basisFun_apply, toLin'_single]
      ext i; rw [Pi.single_apply, Matrix.of_apply]
      have hiff : i = eV.symm ⟨k.1 + 1, hk⟩ ↔ (i : ℕ) = (eW.symm k : ℕ) + 1 := by
        rw [Fin.ext_iff, heV, heW]
      simp [hiff]
    · exfalso; have := k.isLt; omega
  · rw [Module.Basis.reindex_apply, Pi.basisFun_apply, toLin'_single]
    split_ifs with hk
    · rw [Module.Basis.reindex_apply, Pi.basisFun_apply]
      ext i; rw [Pi.single_apply, Matrix.of_apply]
      have hiff : i = eW.symm ⟨k.1, hk⟩ ↔ (i : ℕ) = (eV.symm k : ℕ) := by
        rw [Fin.ext_iff, heW, heV]
      simp [hiff]
    · ext i; rw [Matrix.of_apply]
      have hne : (i : ℕ) ≠ (eV.symm k : ℕ) := by rw [heV]; have := i.isLt; omega
      simp [hne]

/-- Unified graded Jordan chain generator of length `L ≥ 1` starting in `V`. -/
@[expose]
def chainGen (L : ℕ) : Mat (SwapProd ℂ) :=
  if L = 1 then Mat.zeroOneZero (SwapProd ℂ)
  else if Even L then nilLeftGen (L / 2)
  else tallGen (L / 2)

/-- Unfolding equation for `chainGen`. -/
theorem chainGen_def (L : ℕ) :
    chainGen L = if L = 1 then Mat.zeroOneZero (SwapProd ℂ)
      else if Even L then nilLeftGen (L / 2) else tallGen (L / 2) := rfl

/-- For `L > 0`, `chainGen L` belongs to `theorem3Row6Generators` and admits canonical chain bases.
-/
theorem chainGen_mem_and_basis {L : ℕ} (hL : 0 < L) :
    (chainGen L).toBar ∈ theorem3Row6Generators ∧
    ∃ (bV : Module.Basis (Fin ((L + 1) / 2)) ℂ (Fin (chainGen L).rows → ℂ))
      (bW : Module.Basis (Fin (L / 2)) ℂ (Fin (chainGen L).cols → ℂ)),
      (∀ k : Fin (L / 2), Matrix.toLin' (matA (chainGen L)) (bW k) =
        if h : k.1 + 1 < (L + 1) / 2 then bV ⟨k.1 + 1, h⟩ else 0) ∧
      (∀ k : Fin ((L + 1) / 2), Matrix.toLin' (matC (chainGen L)) (bV k) =
        if h : k.1 < L / 2 then bW ⟨k.1, h⟩ else 0) := by
  by_cases hL1 : L = 1
  · subst hL1
    refine ⟨by right; left; simp [chainGen],
      (Pi.basisFun ℂ (Fin 1)).reindex (finCongr rfl),
      (Pi.basisFun ℂ (Fin 0)).reindex (finCongr rfl),
      fun k ↦ Fin.elim0 k, fun _ ↦ funext fun i ↦ Fin.elim0 i⟩
  · by_cases hev : Even L
    · rcases hev with ⟨m, rfl⟩
      have hm : 0 < m := by omega
      have hcg : chainGen (m + m) = nilLeftGen m := by
        simp [chainGen, hL1, show Even (m + m) from ⟨m, rfl⟩, show (m + m) / 2 = m by omega]
      rw [hcg]
      exact ⟨by left; left; right; exact ⟨m, hm, rfl⟩, nilLeftGen_chain_basis⟩
    · rcases Nat.not_even_iff_odd.mp hev with ⟨m, rfl⟩
      have hm : 0 < m := by omega
      have hcg : chainGen (2 * m + 1) = tallGen m := by
        simp [chainGen, hm.ne', hev, show (2 * m + 1) / 2 = m by omega]
      rw [hcg]
      exact ⟨by left; left; left; right; exact ⟨m, hm, rfl⟩, tallGen_chain_basis⟩

private lemma hasGenDecomp_of_chain_basis {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {f : W →ₗ[ℂ] V} {g : V →ₗ[ℂ] W} {L : ℕ} (hL : 0 < L)
    (bV : Module.Basis (Fin ((L + 1) / 2)) ℂ V) (bW : Module.Basis (Fin (L / 2)) ℂ W)
    (hf : ∀ k : Fin (L / 2), f (bW k) = if h : k.1 + 1 < (L + 1) / 2 then bV ⟨k.1 + 1, h⟩ else 0)
    (hg : ∀ k : Fin ((L + 1) / 2), g (bV k) = if h : k.1 < L / 2 then bW ⟨k.1, h⟩ else 0) :
    HasGenDecomp f g := by
  obtain ⟨hmem, bV₀, bW₀, hf₀, hg₀⟩ := chainGen_mem_and_basis hL
  let eV := bV.equiv bV₀ (Equiv.refl _); let eW := bW.equiv bW₀ (Equiv.refl _)
  refine ⟨chainGen L, AddSubmonoid.subset_closure hmem, eV, eW, fun w ↦ ?_, fun v ↦ ?_⟩
  · refine LinearMap.congr_fun (show (eV.toLinearMap.comp f) =
      (Matrix.toLin' (matA (chainGen L))).comp eW.toLinearMap from bW.ext fun k ↦ ?_) w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eV, eW, Module.Basis.equiv_apply,
      Equiv.refl_apply, hf, hf₀]; split_ifs <;> simp
  · refine LinearMap.congr_fun (show (eW.toLinearMap.comp g) =
      (Matrix.toLin' (matC (chainGen L))).comp eV.toLinearMap from bV.ext fun k ↦ ?_) v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eV, eW, Module.Basis.equiv_apply,
      Equiv.refl_apply, hg, hg₀]; split_ifs <;> simp

private lemma split_graded_chain_startV {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {f : W →ₗ[ℂ] V} {g : V →ₗ[ℂ] W} {L : ℕ} (hL : 0 < L)
    (hTL : gradedOp f g ^ L = 0)
    (v₀ : V) (hv₀ : (gradedOp f g ^ (L - 1)) (v₀, 0) ≠ 0) :
    ∃ (CV V' : Submodule ℂ V) (CW W' : Submodule ℂ W)
      (hfC : ∀ w ∈ CW, f w ∈ CV) (hgC : ∀ v ∈ CV, g v ∈ CW),
      (∀ w ∈ W', f w ∈ V') ∧ (∀ v ∈ V', g v ∈ W') ∧
      IsCompl CV V' ∧ IsCompl CW W' ∧
      HasGenDecomp
        (LinearMap.codRestrict CV (f.comp CW.subtype) fun w ↦ hfC w.1 w.2)
        (LinearMap.codRestrict CW (g.comp CV.subtype) fun v ↦ hgC v.1 v.2) ∧
      Module.finrank ℂ V' + Module.finrank ℂ W' < Module.finrank ℂ V + Module.finrank ℂ W := by
  let T := gradedOp f g; let u : ℕ → V × W := fun k ↦ (T ^ k) (v₀, 0)
  have hu_ge : ∀ k, L ≤ k → u k = 0 := fun k hk ↦ by
    dsimp [u]
    rw [show k = (k - L) + L by omega, pow_add, mul_apply_eq_comp, hTL, LinearMap.zero_apply,
      map_zero]
  have hu_even : ∀ k, (u (2 * k)).2 = 0 := fun k ↦
    ((gradedOp_pow_parity f g (2 * k)).1 (even_two_mul k)).1 v₀
  have hu_odd : ∀ k, (u (2 * k + 1)).1 = 0 := fun k ↦
    ((gradedOp_pow_parity f g (2 * k + 1)).2 (odd_two_mul_add_one k)).1 v₀
  have hu_step : ∀ k, T (u k) = u (k + 1) := fun k ↦ by dsimp [u]; rw [pow_succ', mul_apply_eq_comp]
  have hφ_exists : ∃ φ : (V × W) →ₗ[ℂ] ℂ, φ (u (L - 1)) = 1 ∧
      ∀ k v w, φ ((T ^ k) (v, w)) = 0 ↔ φ ((T ^ k) (v, 0)) = 0 ∧ φ ((T ^ k) (0, w)) = 0 := by
    have hvw : ∀ k v w, (T ^ k) (v, w) = (T ^ k) (v, 0) + (T ^ k) (0, w) := fun k v w ↦ by
      rw [← map_add]; congr 1; ext <;> simp
    rcases Nat.even_or_odd (L - 1) with hev | hodd
    · obtain ⟨φV, hφV⟩ := exists_linearForm_apply_eq_one
        (fun h0 ↦ hv₀ (Prod.ext h0 (((gradedOp_pow_parity f g (L - 1)).1 hev).1 v₀)))
      refine ⟨φV.comp (LinearMap.fst ℂ V W), hφV, fun k v w ↦ ?_⟩
      rw [hvw k v w, map_add]; rcases Nat.even_or_odd k with hk | hk
      · have h0 : (φV.comp (LinearMap.fst ℂ V W)) ((T ^ k) (0, w)) = 0 := by
          change φV ((T ^ k) (0, w)).1 = 0; rw [((gradedOp_pow_parity f g k).1 hk).2 w, map_zero]
        rw [h0, add_zero]; exact ⟨fun h ↦ ⟨h, rfl⟩, fun h ↦ h.1⟩
      · have h0 : (φV.comp (LinearMap.fst ℂ V W)) ((T ^ k) (v, 0)) = 0 := by
          change φV ((T ^ k) (v, 0)).1 = 0; rw [((gradedOp_pow_parity f g k).2 hk).1 v, map_zero]
        rw [h0, zero_add]; exact ⟨fun h ↦ ⟨rfl, h⟩, fun h ↦ h.2⟩
    · obtain ⟨φW, hφW⟩ := exists_linearForm_apply_eq_one
        (fun h0 ↦ hv₀ (Prod.ext (((gradedOp_pow_parity f g (L - 1)).2 hodd).1 v₀) h0))
      refine ⟨φW.comp (LinearMap.snd ℂ V W), hφW, fun k v w ↦ ?_⟩
      rw [hvw k v w, map_add]; rcases Nat.even_or_odd k with hk | hk
      · have h0 : (φW.comp (LinearMap.snd ℂ V W)) ((T ^ k) (v, 0)) = 0 := by
          change φW ((T ^ k) (v, 0)).2 = 0; rw [((gradedOp_pow_parity f g k).1 hk).1 v, map_zero]
        rw [h0, zero_add]; exact ⟨fun h ↦ ⟨rfl, h⟩, fun h ↦ h.2⟩
      · have h0 : (φW.comp (LinearMap.snd ℂ V W)) ((T ^ k) (0, w)) = 0 := by
          change φW ((T ^ k) (0, w)).2 = 0; rw [((gradedOp_pow_parity f g k).2 hk).2 w, map_zero]
        rw [h0, add_zero]; exact ⟨fun h ↦ ⟨h, rfl⟩, fun h ↦ h.1⟩
  obtain ⟨φ, hφ_one, hφ_hom⟩ := hφ_exists
  let Ψ : (V × W) →ₗ[ℂ] (Fin L → ℂ) := LinearMap.pi fun k : Fin L ↦ φ.comp (T ^ k.1)
  let K := LinearMap.ker Ψ
  let V' := K.comap (LinearMap.inl ℂ V W); let W' := K.comap (LinearMap.inr ℂ V W)
  have hK_iff : ∀ x, x ∈ K ↔ ∀ k : Fin L, φ ((T ^ k.1) x) = 0 := fun x ↦ by
    simp [K, Ψ, LinearMap.mem_ker, funext_iff]
  have hK_prod : ∀ v w, (v, w) ∈ K ↔ v ∈ V' ∧ w ∈ W' := fun v w ↦ by
    simp only [hK_iff, V', W', Submodule.mem_comap, LinearMap.inl_apply, LinearMap.inr_apply]
    exact ⟨fun h ↦ ⟨fun k ↦ ((hφ_hom k.1 v w).mp (h k)).1, fun k ↦ ((hφ_hom k.1 v w).mp (h k)).2⟩,
      fun ⟨hv, hw⟩ k ↦ (hφ_hom k.1 v w).mpr ⟨hv k, hw k⟩⟩
  have hK_T : ∀ x ∈ K, T x ∈ K := fun x hx ↦ (hK_iff _).mpr fun k ↦ by
    rw [show (T ^ k.1) (T x) = (T ^ (k.1 + 1)) x by rw [pow_succ, mul_apply_eq_comp]]
    by_cases hk : k.1 + 1 < L
    · exact (hK_iff _).mp hx ⟨k.1 + 1, hk⟩
    · rw [show k.1 + 1 = L by have := k.isLt; omega, hTL, LinearMap.zero_apply, map_zero]
  have hf' : ∀ w ∈ W', f w ∈ V' := fun w hw ↦ by simpa [V', T, gradedOp] using hK_T (0, w) hw
  have hg' : ∀ v ∈ V', g v ∈ W' := fun v hv ↦ by simpa [W', T, gradedOp] using hK_T (v, 0) hv
  let vVec : Fin ((L + 1) / 2) → V := fun k ↦ (u (2 * k.1)).1
  let wVec : Fin (L / 2) → W := fun k ↦ (u (2 * k.1 + 1)).2
  let CV := Submodule.span ℂ (Set.range vVec); let CW := Submodule.span ℂ (Set.range wVec)
  have hf_vec : ∀ k : Fin (L / 2),
      f (wVec k) = if h : k.1 + 1 < (L + 1) / 2 then vVec ⟨k.1 + 1, h⟩ else 0 := fun k ↦ by
    rw [show f (wVec k) = (u (2 * (k.1 + 1))).1 by
      simpa [wVec, T, gradedOp, show 2 * (k.1 + 1) = 2 * k.1 + 1 + 1 by omega] using
        congrArg Prod.fst (hu_step (2 * k.1 + 1))]
    split_ifs with hk
    · rfl
    · rw [hu_ge _ (by have := k.isLt; omega)]; rfl
  have hg_vec : ∀ k : Fin ((L + 1) / 2),
      g (vVec k) = if h : k.1 < L / 2 then wVec ⟨k.1, h⟩ else 0 := fun k ↦ by
    rw [show g (vVec k) = (u (2 * k.1 + 1)).2 by
      simpa [vVec, T, gradedOp] using congrArg Prod.snd (hu_step (2 * k.1))]
    split_ifs with hk
    · rfl
    · rw [hu_ge _ (by have := k.isLt; omega)]; rfl
  have hfC : ∀ w ∈ CW, f w ∈ CV := fun w hw ↦
    (show CW.map f ≤ CV by
      rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; rw [hf_vec k]
      split_ifs with hk
      · exact Submodule.subset_span ⟨⟨k.1 + 1, hk⟩, rfl⟩
      · exact CV.zero_mem) ⟨w, hw, rfl⟩
  have hgC : ∀ v ∈ CV, g v ∈ CW := fun v hv ↦
    (show CV.map g ≤ CW by
      rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; rw [hg_vec k]
      split_ifs with hk
      · exact Submodule.subset_span ⟨⟨k.1, hk⟩, rfl⟩
      · exact CW.zero_mem) ⟨v, hv, rfl⟩
  have hcoeff_zero : ∀ c : Fin L → ℂ, (∑ k : Fin L, c k • u k.1) ∈ K → ∀ k : Fin L, c k = 0 := by
    intro c hc; by_contra hne; push Not at hne
    have hex : ∃ n, ∃ hn : n < L, c ⟨n, hn⟩ ≠ 0 := by rcases hne with ⟨k, hk⟩; exact ⟨k.1, k.2, hk⟩
    classical
    let r := Nat.find hex; rcases Nat.find_spec hex with ⟨hr_lt, hcr⟩
    have hzero := (hK_iff _).mp hc ⟨L - 1 - r, by omega⟩; rw [map_sum, map_sum] at hzero
    have hterm : ∀ k : Fin L, φ ((T ^ (L - 1 - r)) (c k • u k.1)) =
        if k.1 = r then c k else 0 := fun k ↦ by
      rw [map_smul, map_smul, smul_eq_mul,
        show (T ^ (L - 1 - r)) (u k.1) = u (L - 1 - r + k.1) by
          dsimp [u]; rw [← mul_apply_eq_comp, ← pow_add]]
      rcases lt_trichotomy k.1 r with hlt | heq | hgt
      · have hck : c k = 0 := by by_contra h; exact Nat.find_min hex hlt ⟨k.2, h⟩
        rw [hck, zero_mul, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.ne)]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h),
          show L - 1 - r + k.1 = L - 1 by omega, hφ_one, mul_one]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.ne'), hu_ge _ (by omega), map_zero, mul_zero]
    simp_rw [hterm] at hzero
    rw [Finset.sum_eq_single ⟨r, hr_lt⟩] at hzero
    · simp only [↓reduceIte] at hzero; exact hcr hzero
    · intro k _ hk; simp [show k.1 ≠ r from fun h ↦ hk (Fin.ext h)]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hu_indep : LinearIndependent ℂ (fun k : Fin L ↦ u k.1) :=
    Fintype.linearIndependent_iff.mpr fun c hc ↦ hcoeff_zero c (by rw [hc]; exact K.zero_mem)
  let C := CV.prod CW
  have hC_eq_span : C = Submodule.span ℂ (Set.range fun k : Fin L ↦ u k.1) := by
    refine le_antisymm (fun p hp ↦ ?_) (Submodule.span_le.mpr ?_)
    · rcases p with ⟨v, w⟩
      rcases hp with ⟨hv, hw⟩
      have hvw : (v, w) = (v, (0 : W)) + ((0 : V), w) := by ext <;> simp
      rw [hvw]
      have hVle : CV.map (LinearMap.inl ℂ V W) ≤
          Submodule.span ℂ (Set.range fun k : Fin L ↦ u k.1) := by
        rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        rw [LinearMap.inl_apply,
          show (vVec k, (0 : W)) = u (2 * k.1) from Prod.ext rfl (hu_even k.1).symm]
        exact Submodule.subset_span ⟨⟨2 * k.1, by have := k.isLt; omega⟩, rfl⟩
      have hWle : CW.map (LinearMap.inr ℂ V W) ≤
          Submodule.span ℂ (Set.range fun k : Fin L ↦ u k.1) := by
        rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        rw [LinearMap.inr_apply,
          show ((0 : V), wVec k) = u (2 * k.1 + 1) from Prod.ext (hu_odd k.1).symm rfl]
        exact Submodule.subset_span ⟨⟨2 * k.1 + 1, by have := k.isLt; omega⟩, rfl⟩
      exact Submodule.add_mem _ (hVle ⟨v, hv, rfl⟩) (hWle ⟨w, hw, rfl⟩)
    · rintro _ ⟨k, rfl⟩; dsimp only
      rcases Nat.even_or_odd k.val with ⟨j, hj⟩ | ⟨j, hj⟩
      · have h2j : k.val = 2 * j := by omega
        rw [h2j]
        exact ⟨Submodule.subset_span ⟨⟨j, by have := k.isLt; omega⟩, rfl⟩,
          by rw [hu_even j]; exact CW.zero_mem⟩
      · rw [hj]
        exact ⟨by rw [hu_odd j]; exact CV.zero_mem,
          Submodule.subset_span ⟨⟨j, by have := k.isLt; omega⟩, rfl⟩⟩
  have hCK_disj : Disjoint C K := Submodule.disjoint_def.mpr fun x hxC hxK ↦ by
    rw [hC_eq_span, Submodule.mem_span_range_iff_exists_fun] at hxC
    rcases hxC with ⟨c, rfl⟩; simp [hcoeff_zero c hxK]
  have hC_rank : Module.finrank ℂ C = L := by
    rw [hC_eq_span, finrank_span_eq_card hu_indep, Fintype.card_fin]
  have hCK_top : C ⊔ K = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq C K
    rw [hCK_disj.eq_bot, finrank_bot, add_zero, hC_rank] at h1
    have h2 : Module.finrank ℂ (LinearMap.range Ψ) + Module.finrank ℂ K =
        Module.finrank ℂ (V × W) :=
      LinearMap.finrank_range_add_finrank_ker Ψ
    have h3 : Module.finrank ℂ (LinearMap.range Ψ) ≤ L :=
      (Submodule.finrank_le (LinearMap.range Ψ)).trans_eq (Module.finrank_fin_fun ℂ)
    have h5 := Submodule.finrank_le (C ⊔ K)
    change Module.finrank ℂ ↥(C ⊔ K) = Module.finrank ℂ (V × W)
    omega
  have hCV_compl : IsCompl CV V' :=
    ⟨Submodule.disjoint_def.mpr fun v hvC hv' ↦ by
      have hmem : (v, (0 : W)) ∈ C ⊓ K := ⟨⟨hvC, CW.zero_mem⟩, hv'⟩
      rw [hCK_disj.eq_bot, Submodule.mem_bot] at hmem
      exact congrArg Prod.fst hmem,
     codisjoint_iff.mpr (eq_top_iff.mpr fun v _ ↦ by
      have htop : (v, (0 : W)) ∈ C ⊔ K := hCK_top ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp htop with ⟨⟨v₁, _⟩, hv₁, ⟨v₂, w₂⟩, hv₂, heq⟩
      have hfst : v₁ + v₂ = v := congrArg Prod.fst heq
      rw [← hfst]
      exact Submodule.add_mem_sup hv₁.1 ((hK_prod v₂ w₂).mp hv₂).1)⟩
  have hCW_compl : IsCompl CW W' :=
    ⟨Submodule.disjoint_def.mpr fun w hwC hw' ↦ by
      have hmem : ((0 : V), w) ∈ C ⊓ K := ⟨⟨CV.zero_mem, hwC⟩, hw'⟩
      rw [hCK_disj.eq_bot, Submodule.mem_bot] at hmem
      exact congrArg Prod.snd hmem,
     codisjoint_iff.mpr (eq_top_iff.mpr fun w _ ↦ by
      have htop : ((0 : V), w) ∈ C ⊔ K := hCK_top ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp htop with ⟨⟨_, w₁⟩, hv₁, ⟨v₂, w₂⟩, hv₂, heq⟩
      have hsnd : w₁ + w₂ = w := congrArg Prod.snd heq
      rw [← hsnd]
      exact Submodule.add_mem_sup hv₁.2 ((hK_prod v₂ w₂).mp hv₂).2)⟩
  have hrank_lt :
      Module.finrank ℂ V' + Module.finrank ℂ W' < Module.finrank ℂ V + Module.finrank ℂ W := by
    have hK_dim : Module.finrank ℂ K = Module.finrank ℂ V' + Module.finrank ℂ W' := by
      rw [show K = V'.prod W' by ext ⟨v, w⟩; exact hK_prod v w]
      exact (Submodule.prodEquiv V' W').finrank_eq.trans Module.finrank_prod
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq C K
    rw [hCK_top, finrank_top, hCK_disj.eq_bot, finrank_bot, add_zero, hC_rank, hK_dim,
      Module.finrank_prod] at h1; omega
  have hv_indep : LinearIndependent ℂ vVec := LinearIndependent.of_comp (LinearMap.inl ℂ V W) (by
    convert hu_indep.comp (fun k : Fin ((L + 1) / 2) ↦
        (⟨2 * k.1, by have := k.isLt; omega⟩ : Fin L))
      (fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)) using 1
    ext k : 1; exact Prod.ext rfl (hu_even k.1).symm)
  have hw_indep : LinearIndependent ℂ wVec := LinearIndependent.of_comp (LinearMap.inr ℂ V W) (by
    convert hu_indep.comp (fun k : Fin (L / 2) ↦
        (⟨2 * k.1 + 1, by have := k.isLt; omega⟩ : Fin L))
      (fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)) using 1
    ext k : 1; exact Prod.ext (hu_odd k.1).symm rfl)
  let bV_C : Module.Basis (Fin ((L + 1) / 2)) ℂ CV := Module.Basis.span hv_indep
  let bW_C : Module.Basis (Fin (L / 2)) ℂ CW := Module.Basis.span hw_indep
  refine ⟨CV, V', CW, W', hfC, hgC, hf', hg', hCV_compl, hCW_compl,
    hasGenDecomp_of_chain_basis hL bV_C bW_C (fun k ↦ ?_) (fun k ↦ ?_), hrank_lt⟩
  · apply Subtype.ext; change f (bW_C k).1 = _
    rw [show (bW_C k : W) = wVec k from congrArg Subtype.val (Module.Basis.span_apply hw_indep k),
      hf_vec k]
    split_ifs with hk
    · exact (congrArg Subtype.val (Module.Basis.span_apply hv_indep ⟨k.1 + 1, hk⟩)).symm
    · rfl
  · apply Subtype.ext; change g (bV_C k).1 = _
    rw [show (bV_C k : V) = vVec k from congrArg Subtype.val (Module.Basis.span_apply hv_indep k),
      hg_vec k]
    split_ifs with hk
    · exact (congrArg Subtype.val (Module.Basis.span_apply hw_indep ⟨k.1, hk⟩)).symm
    · rfl

private lemma gradedOp_codRestrict_isNilpotent {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {f : W →ₗ[ℂ] V} {g : V →ₗ[ℂ] W}
    {V' : Submodule ℂ V} {W' : Submodule ℂ W}
    (hf' : ∀ w ∈ W', f w ∈ V') (hg' : ∀ v ∈ V', g v ∈ W') {L : ℕ} (hTL : gradedOp f g ^ L = 0) :
    IsNilpotent (gradedOp
      (LinearMap.codRestrict V' (f.comp W'.subtype) fun w ↦ hf' w.1 w.2)
      (LinearMap.codRestrict W' (g.comp V'.subtype) fun v ↦ hg' v.1 v.2)) := by
  let f' := LinearMap.codRestrict V' (f.comp W'.subtype) fun w ↦ hf' w.1 w.2
  let g' := LinearMap.codRestrict W' (g.comp V'.subtype) fun v ↦ hg' v.1 v.2
  refine ⟨L, LinearMap.ext fun ⟨v, w⟩ ↦ ?_⟩
  have hpow : ∀ k, ((((gradedOp f' g' ^ k) (v, w)).1 : V), (((gradedOp f' g' ^ k) (v, w)).2 : W)) =
      (gradedOp f g ^ k) (v.1, w.1) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      change (f _, g _) = _; rw [← ih]; rfl
  have h := hpow L; rw [hTL, LinearMap.zero_apply] at h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

/-- Every pair `(f, g)` whose graded operator `gradedOp f g` is nilpotent admits a generator-sum
decomposition over `theorem3Row6Generators`. -/
theorem hasGenDecomp_of_nilpotent :
    ∀ n : ℕ, ∀ {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (f : W →ₗ[ℂ] V) (g : V →ₗ[ℂ] W),
      Module.finrank ℂ V + Module.finrank ℂ W ≤ n →
      IsNilpotent (gradedOp f g) → HasGenDecomp f g := by
  intro n
  have hmain : ∀ m : ℕ, ∀ {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (f : W →ₗ[ℂ] V) (g : V →ₗ[ℂ] W),
      Module.finrank ℂ V + Module.finrank ℂ W ≤ m →
      IsNilpotent (gradedOp f g) → HasGenDecomp f g := by
    intro m; induction m with
    | zero =>
      intro V W _ _ _ _ _ _ f g hdim _
      have hV0 := Module.finrank_zero_iff.mp
        (Nat.eq_zero_of_add_eq_zero_right (Nat.eq_zero_of_le_zero hdim))
      have hW0 := Module.finrank_zero_iff.mp
        (Nat.eq_zero_of_add_eq_zero_left (Nat.eq_zero_of_le_zero hdim))
      exact hasGenDecomp_of_subsingleton hV0 hW0 f g
    | succ m ih =>
      intro V W _ _ _ _ _ _ f g hdim hnil
      by_cases h0 : Module.finrank ℂ V + Module.finrank ℂ W = 0
      · exact ih f g (by omega) hnil
      · classical
        let T := gradedOp f g; let L := Nat.find hnil
        have hTL : T ^ L = 0 := Nat.find_spec hnil
        have hL_pos : 0 < L := by
          by_contra hLe; have hL0 : L = 0 := by omega
          rw [hL0, pow_zero] at hTL
          have : Subsingleton (V × W) := ⟨fun x y ↦ (LinearMap.congr_fun hTL x).trans
            (LinearMap.congr_fun hTL y).symm⟩
          have hdim0 : Module.finrank ℂ (V × W) = 0 := Module.finrank_zero_of_subsingleton
          rw [Module.finrank_prod] at hdim0; exact h0 hdim0
        have hex_vw : ∃ x : V × W, (T ^ (L - 1)) x ≠ 0 := by
          by_contra hall; push Not at hall; exact Nat.find_min hnil (by omega) (LinearMap.ext hall)
        rcases hex_vw with ⟨⟨v₀, w₀⟩, hvw₀⟩
        have hsplit : (T ^ (L - 1)) (v₀, 0) ≠ 0 ∨ (T ^ (L - 1)) (0, w₀) ≠ 0 := by
          by_contra hb; push Not at hb; apply hvw₀
          rw [show (v₀, w₀) = (v₀, 0) + (0, w₀) by ext <;> simp, map_add, hb.1, hb.2, add_zero]
        rcases hsplit with hv₀ | hw₀
        · obtain ⟨CV, V', CW, W', hfC, hgC, hf', hg', hCV, hCW, hC, hlt⟩ :=
            split_graded_chain_startV hL_pos hTL v₀ hv₀
          exact hasGenDecomp_of_isCompl hCV hCW hfC hf' hgC hg' hC
            (ih _ _ (by omega) (gradedOp_codRestrict_isNilpotent hf' hg' hTL))
        · let sw := LinearEquiv.prodComm ℂ W V
          have hsw : ∀ k p, sw ((gradedOp g f ^ k) p) = (T ^ k) (sw p) := fun k p ↦ by
            induction k with
            | zero => rfl
            | succ k ihk =>
              rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ihk]; rfl
          have hTL' : gradedOp g f ^ L = 0 := LinearMap.ext fun p ↦
            sw.injective (by rw [hsw, hTL, LinearMap.zero_apply, LinearMap.zero_apply, map_zero])
          have hw₀' : (gradedOp g f ^ (L - 1)) (w₀, 0) ≠ 0 := fun h ↦
            hw₀ (by have h1 := hsw (L - 1) (w₀, 0); rw [h, map_zero] at h1; exact h1.symm)
          obtain ⟨CW, W', CV, V', hgC, hfC, hg', hf', hCW, hCV, hC, hlt⟩ :=
            split_graded_chain_startV hL_pos hTL' w₀ hw₀'
          exact hasGenDecomp_swap (hasGenDecomp_of_isCompl hCW hCV hgC hg' hfC hf' hC
            (ih _ _ (by omega) (gradedOp_codRestrict_isNilpotent hg' hf' hTL')))
  intro V W _ _ _ _ _ _ f g hdim hnil
  let eV : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := (Module.finBasis ℂ V).equivFun
  let eW : W ≃ₗ[ℂ] (Fin (Module.finrank ℂ W) → ℂ) := (Module.finBasis ℂ W).equivFun
  let f₀ : (Fin (Module.finrank ℂ W) → ℂ) →ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) :=
    eV.toLinearMap.comp (f.comp eW.symm.toLinearMap)
  let g₀ : (Fin (Module.finrank ℂ V) → ℂ) →ₗ[ℂ] (Fin (Module.finrank ℂ W) → ℂ) :=
    eW.toLinearMap.comp (g.comp eV.symm.toLinearMap)
  have hnil₀ : IsNilpotent (gradedOp f₀ g₀) := by
    rcases hnil with ⟨k, hk⟩
    refine ⟨k, LinearMap.ext fun p ↦ ?_⟩
    have hconj : ∀ r q, (LinearEquiv.prodCongr eV eW) ((gradedOp f g ^ r) q) =
        (gradedOp f₀ g₀ ^ r) ((LinearEquiv.prodCongr eV eW) q) := fun r q ↦ by
      induction r with
      | zero => rfl
      | succ r ihr =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ihr]
        ext <;> simp [gradedOp, f₀, g₀]
    have hq := hconj k ((LinearEquiv.prodCongr eV eW).symm p)
    rw [hk, LinearMap.zero_apply, map_zero, LinearEquiv.apply_symm_apply] at hq
    exact hq.symm
  refine hasGenDecomp_of_linearEquiv eV eW (fun w ↦ by simp [f₀]) (fun v ↦ by simp [g₀])
    (hmain n f₀ g₀ ?_ hnil₀)
  simpa [Module.finrank_fin_fun] using hdim

end Papers.arxiv_2112_10247
