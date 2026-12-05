module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, Yimin Wei, "T product
   Tensors Part I: Inequalities", arXiv:2107.06285 (arXiv:2107.06285v2),
   https://arxiv.org/abs/2107.06285. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralFunction
public import Papers.arxiv_2107_06285.FunctionalCalculus

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# T-Quadratic Forms, Eigentuples, Spectral Norm, and Hermitian Dilation

This module formalizes Section 2.3 and the Hermitian dilation construction in Section 2.4 of
Shih Yu Chang and Yimin Wei, *T-product Tensors—Part I: Inequalities* (`arXiv:2107.06285v2`,
`T-Product_I_Inequalities_0810.tex`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_06285.quadForm`, `Papers.arxiv_2107_06285.cunfold`,
  `Papers.arxiv_2107_06285.foldMat`, `Papers.arxiv_2107_06285.tprodMat`,
  `Papers.arxiv_2107_06285.circAction`, `Papers.arxiv_2107_06285.IsEigenpair`.
- `Papers.arxiv_2107_06285.TTensor.eigentuple`, `Papers.arxiv_2107_06285.TTensor.dMax`,
  `Papers.arxiv_2107_06285.TTensor.dMin`,
  `Papers.arxiv_2107_06285.isTPSD_iff_quadForm_fourierLE`,
  `Papers.arxiv_2107_06285.isTPD_iff_quadForm_fourierLT`,
  `Papers.arxiv_2107_06285.isTPSD_iff_dMin_fourierLE`,
  `Papers.arxiv_2107_06285.isTPD_iff_dMin_fourierLT`.
- `Papers.arxiv_2107_06285.TTensor.vecSpectralNorm`,
  `Papers.arxiv_2107_06285.TTensor.dilation`,
  `Papers.arxiv_2107_06285.isTHermitian_dilation`,
  `Papers.arxiv_2107_06285.dilation_sq`,
  `Papers.arxiv_2107_06285.lambdaMax_dilation_eq_norm`.

## Source correspondence

- Section 2.3 (quadratic forms, eigentuples, eigenmatrices, TPSD/TPD criteria):
  `quadForm`, `cunfold`, `foldMat`, `tprodMat`, `circAction`, `IsEigenpair`,
  `TTensor.eigentuple`, `TTensor.dMax`, `TTensor.dMin`, `TTensor.vecSpectralNorm`,
  `isTPSD_iff_quadForm_fourierLE`, `isTPD_iff_quadForm_fourierLT`,
  `isTPSD_iff_dMin_fourierLE`, `isTPD_iff_dMin_fourierLT`.
- Section 2.4 (Hermitian dilation construction and square identity):
  `TTensor.dilation`, `isTHermitian_dilation`, `dilation_sq`, `lambdaMax_dilation_eq_norm`.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator
  MatrixOrder

namespace Papers.arxiv_2107_06285

/-! ### 1. Matrix-Tube Conversion, Quadratic Form `F_C(X)`, and `C ⋆ X` Action -/

/-- Treat a matrix `X : Matrix (Fin m) (Fin p) ℂ` as a tensor `m × 1 × p` (`X_tensor`). -/
def matToTensor {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℂ) : TTensor m 1 p :=
  ⟨fun i _ k ↦ X i k⟩

/-- Definitional unfolding of `matToTensor`. -/
theorem matToTensor_def {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℂ) :
    matToTensor X = ⟨fun i _ k ↦ X i k⟩ := by rfl

@[simp, grind =] theorem matToTensor_apply {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℂ)
    (i : Fin m) (j : Fin 1) (k : Fin p) : matToTensor X i j k = X i k := by rfl

/-- Extract the tube `Fin p → ℂ` from a `1 × 1 × p` tensor. -/
def tubeToVec {p : ℕ} (T : TTensor 1 1 p) : Fin p → ℂ := fun k ↦ T 0 0 k

/-- Definitional unfolding of `tubeToVec`. -/
theorem tubeToVec_def {p : ℕ} (T : TTensor 1 1 p) : tubeToVec T = fun k ↦ T 0 0 k := by rfl

@[simp, grind =] theorem tubeToVec_apply {p : ℕ} (T : TTensor 1 1 p) (k : Fin p) :
    tubeToVec T k = T 0 0 k := by rfl

/-- T-quadratic form `F_C(X) := Xᴴ ⋆ C ⋆ X : Fin p → ℂ` for Hermitian `C` and `X : ℂ^{m×p}`
(repaired with conjugate transpose `Xᴴ` for complex scalars). -/
def quadForm {m p : ℕ} (C : TTensor m m p) (X : Matrix (Fin m) (Fin p) ℂ) : Fin p → ℂ :=
  tubeToVec (tprod (tprod (matToTensor X).conjTranspose C) (matToTensor X))

/-- Definitional unfolding of `quadForm`. -/
theorem quadForm_def {m p : ℕ} (C : TTensor m m p) (X : Matrix (Fin m) (Fin p) ℂ) :
    quadForm C X = tubeToVec (tprod (tprod (matToTensor X).conjTranspose C) (matToTensor X)) := by
  rfl

theorem fourierSlice_matToTensor {m p : ℕ}
    (X : Matrix (Fin m) (Fin p) ℂ) (k : Fin p) (i : Fin m) :
    fourierSlice (matToTensor X) k i 0 = vecDFT (fun r ↦ X i r) k := by
  simp [fourierSlice_apply]

/-- Fourier DFT modes of `quadForm C X` equal quadratic forms `star x_k ⬝ᵥ Ĉ^{(k)} *ᵥ x_k`
of the column-wise DFT slices of `X`. -/
theorem vecDFT_quadForm {m p : ℕ} [NeZero p] (C : TTensor m m p)
    (X : Matrix (Fin m) (Fin p) ℂ) (k : Fin p) :
    vecDFT (quadForm C X) k =
      star (fun i ↦ vecDFT (fun r ↦ X i r) k) ⬝ᵥ
        (fourierSlice C k) *ᵥ (fun i ↦ vecDFT (fun r ↦ X i r) k) := by
  have h00 := congrFun (congrFun
    (fourierSlice_tprod (tprod (matToTensor X).conjTranspose C) (matToTensor X) k) 0) 0
  have h1 : fourierSlice (tprod (tprod (matToTensor X).conjTranspose C) (matToTensor X)) k 0 0 =
      vecDFT (quadForm C X) k := by
    rw [fourierSlice_apply]; rfl
  rw [h1, fourierSlice_tprod, fourierSlice_conjTranspose] at h00
  rw [h00]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fourierSlice_matToTensor,
    dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Column-unfolding `cunfold(X) : Fin p × Fin m → ℂ`
stacking columns `(x^{(0)}, ..., x^{(p-1)})`. -/
def cunfold {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℂ) : Fin p × Fin m → ℂ :=
  fun ri ↦ X ri.2 ri.1

/-- Definitional unfolding of `cunfold`. -/
theorem cunfold_def {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℂ) :
    cunfold X = fun ri ↦ X ri.2 ri.1 := by rfl

@[simp, grind =] theorem cunfold_apply {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℂ)
    (k : Fin p) (i : Fin m) : cunfold X (k, i) = X i k := by rfl

/-- Fold a stacked column vector `v : Fin p × Fin m → ℂ` back into `Matrix (Fin m) (Fin p) ℂ`. -/
def foldMat {m p : ℕ} (v : Fin p × Fin m → ℂ) : Matrix (Fin m) (Fin p) ℂ :=
  Matrix.of fun i k ↦ v (k, i)

/-- Definitional unfolding of `foldMat`. -/
theorem foldMat_def {m p : ℕ} (v : Fin p × Fin m → ℂ) :
    foldMat v = Matrix.of fun i k ↦ v (k, i) := by rfl

@[simp, grind =] theorem foldMat_apply {m p : ℕ} (v : Fin p × Fin m → ℂ)
    (i : Fin m) (k : Fin p) : foldMat v i k = v (k, i) := by rfl

@[simp] theorem foldMat_cunfold {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℂ) :
    foldMat (cunfold X) = X := by ext i k; rfl

@[simp] theorem cunfold_foldMat {m p : ℕ} (v : Fin p × Fin m → ℂ) :
    cunfold (foldMat v) = v := by ext ⟨k, i⟩; rfl

/-- Tensor-matrix action `C ⋆ X := foldMat (bcirc C *ᵥ cunfold X)` (Eq. (25)). -/
def tprodMat {m p : ℕ} (C : TTensor m m p) (X : Matrix (Fin m) (Fin p) ℂ) :
    Matrix (Fin m) (Fin p) ℂ :=
  foldMat (bcirc C *ᵥ cunfold X)

/-- Definitional unfolding of `tprodMat`. -/
theorem tprodMat_def {m p : ℕ} (C : TTensor m m p) (X : Matrix (Fin m) (Fin p) ℂ) :
    tprodMat C X = foldMat (bcirc C *ᵥ cunfold X) := by rfl

/-- Agreement between `tprodMat C X` and `tprod C (matToTensor X)`. -/
theorem matToTensor_tprodMat {m p : ℕ} (C : TTensor m m p) (X : Matrix (Fin m) (Fin p) ℂ) :
    matToTensor (tprodMat C X) = tprod C (matToTensor X) := by
  apply TTensor.ext_apply; intro i _ k
  simp [tprodMat_def, tprod_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- Vector-matrix circulant product `d ∘ X := X * (circ d)ᵀ` from Eq. (26).
Note: `(circ d)ᵀ (s, k) = d (k - s)`. -/
def circAction {m p : ℕ} (d : Fin p → ℂ) (X : Matrix (Fin m) (Fin p) ℂ) :
    Matrix (Fin m) (Fin p) ℂ :=
  X * (circ d)ᵀ

/-- Definitional unfolding of `circAction`. -/
theorem circAction_def {m p : ℕ} (d : Fin p → ℂ) (X : Matrix (Fin m) (Fin p) ℂ) :
    circAction d X = X * (circ d)ᵀ := by rfl

@[simp] theorem circAction_apply {m p : ℕ} (d : Fin p → ℂ) (X : Matrix (Fin m) (Fin p) ℂ)
    (i : Fin m) (k : Fin p) : circAction d X i k = ∑ s : Fin p, X i s * d (k - s) := by
  simp [circAction_def, Matrix.mul_apply, circ_apply]

/-- Fourier slice compatibility of `tprodMat`: row-wise DFT of `tprodMat C X` at `k` equals
`fourierSlice C k *ᵥ (fun i ↦ vecDFT (fun r ↦ X i r) k)`. -/
theorem vecDFT_tprodMat {m p : ℕ} [NeZero p] (C : TTensor m m p)
    (X : Matrix (Fin m) (Fin p) ℂ) (k : Fin p) (i : Fin m) :
    vecDFT (fun r ↦ tprodMat C X i r) k =
      ((fourierSlice C k) *ᵥ (fun j ↦ vecDFT (fun r ↦ X j r) k)) i := by
  have h := congrFun (congrFun (fourierSlice_tprod C (matToTensor X) k) i) 0
  have hL : fourierSlice (tprod C (matToTensor X)) k i 0 =
      vecDFT (fun r ↦ tprodMat C X i r) k := by
    rw [← matToTensor_tprodMat, fourierSlice_matToTensor]
  rw [hL] at h
  rw [h, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  simp only [fourierSlice_matToTensor]

/-- Fourier slice compatibility of `circAction`: row-wise DFT of `circAction d X` at `k` equals
`vecDFT d k * vecDFT (fun r ↦ X i r) k`. -/
theorem vecDFT_circAction {m p : ℕ} [NeZero p] (d : Fin p → ℂ)
    (X : Matrix (Fin m) (Fin p) ℂ) (k : Fin p) (i : Fin m) :
    vecDFT (fun r ↦ circAction d X i r) k =
      vecDFT d k * vecDFT (fun r ↦ X i r) k := by
  let D : TTensor 1 1 p := ⟨fun _ _ r ↦ d r⟩
  have hact : matToTensor (circAction d X) = tprod (matToTensor X) D := by
    apply TTensor.ext_apply; intro r _ k'
    simp only [matToTensor_apply, circAction_apply, tprod_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, D]
    rw [← (Equiv.subLeft k').sum_comp]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [Equiv.subLeft_apply]
  have h0 : fourierSlice (tprod (matToTensor X) D) k i 0 =
      vecDFT (fun r ↦ X i r) k * vecDFT d k := by
    rw [fourierSlice_tprod, Matrix.mul_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      fourierSlice_matToTensor]
    rw [fourierSlice_apply]
  have h1 := congrFun (congrFun (congrArg (fun T ↦ fourierSlice T k) hact) i) 0
  rw [fourierSlice_matToTensor] at h1
  rw [h1, h0, mul_comm]

/-! ### 2. Eigentuples, Eigenmatrices, Ordered Eigentuples `d_1 ≥_F ... ≥_F d_m`,
and `vecSpectralNorm` -/

/-- Eigenpair predicate Eq. (27): `X ≠ 0 ∧ tprodMat C X = circAction d X`. -/
def IsEigenpair {m p : ℕ} (C : TTensor m m p) (d : Fin p → ℂ)
    (X : Matrix (Fin m) (Fin p) ℂ) : Prop :=
  X ≠ 0 ∧ tprodMat C X = circAction d X

/-- Definitional unfolding of `IsEigenpair`. -/
theorem isEigenpair_def {m p : ℕ} (C : TTensor m m p) (d : Fin p → ℂ)
    (X : Matrix (Fin m) (Fin p) ℂ) :
    IsEigenpair C d X ↔ X ≠ 0 ∧ tprodMat C X = circAction d X := by rfl

/-- The `i`-th canonical ordered eigentuple `d_i(C) : Fin p → ℂ` of Hermitian `C`
with DFT modes `(fourierSlice C k).eigenvalues₀ i` (sorted descending per slice). -/
noncomputable def TTensor.eigentuple {m p : ℕ} [NeZero p] (C : TTensor m m p) (hC : C.IsTHermitian)
    (i : Fin m) : Fin p → ℂ :=
  vecIDFT fun k ↦ (((isTHermitian_iff_fourierSlice C).mp hC k).eigenvalues₀
    ⟨i.1, (Fintype.card_fin m).symm ▸ i.2⟩ : ℂ)

/-- Definitional unfolding of `TTensor.eigentuple`. -/
theorem TTensor.eigentuple_def {m p : ℕ} [NeZero p] (C : TTensor m m p) (hC : C.IsTHermitian)
    (i : Fin m) :
    C.eigentuple hC i =
      vecIDFT fun k ↦ (((isTHermitian_iff_fourierSlice C).mp hC k).eigenvalues₀
        ⟨i.1, (Fintype.card_fin m).symm ▸ i.2⟩ : ℂ) := by rfl

@[simp] theorem vecDFT_eigentuple {m p : ℕ} [NeZero p] (C : TTensor m m p)
    (hC : C.IsTHermitian) (i : Fin m) (k : Fin p) :
    vecDFT (C.eigentuple hC i) k =
      (((isTHermitian_iff_fourierSlice C).mp hC k).eigenvalues₀
        ⟨i.1, (Fintype.card_fin m).symm ▸ i.2⟩ : ℂ) := by
  rw [TTensor.eigentuple_def, vecDFT_vecIDFT]

/-- Each canonical eigentuple `C.eigentuple hC i` has an explicit nonzero eigenmatrix `X`. -/
theorem exists_eigenmatrix_eigentuple {m p : ℕ} [NeZero p] (C : TTensor m m p)
    (hC : C.IsTHermitian) (i : Fin m) :
    ∃ X : Matrix (Fin m) (Fin p) ℂ, IsEigenpair C (C.eigentuple hC i) X := by
  have hk := (isTHermitian_iff_fourierSlice C).mp hC
  let j₀ : Fin (Fintype.card (Fin m)) := ⟨i.1, (Fintype.card_fin m).symm ▸ i.2⟩
  let idx : Fin m := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))) j₀
  let Xhat : Fin m → Fin p → ℂ := fun r k ↦ ((hk k).eigenvectorBasis idx).ofLp r
  let X : Matrix (Fin m) (Fin p) ℂ := Matrix.of fun r l ↦ vecIDFT (Xhat r) l
  refine ⟨X, ?_, ?_⟩
  · intro hX0
    have h0 := (hk 0).eigenvectorBasis.norm_eq_one idx
    have hzero : Xhat = 0 := by
      ext r l
      have hvec0 : (fun l' ↦ X r l') = 0 := funext fun l' ↦ congrFun (congrFun hX0 r) l'
      have hdft := congrFun (congrArg vecDFT hvec0) l
      simp only [X, Matrix.of_apply] at hdft
      rw [vecDFT_vecIDFT, vecDFT_zero, Pi.zero_apply] at hdft
      exact hdft
    have hv0 : (hk 0).eigenvectorBasis idx = 0 := by
      ext r; exact congrFun (congrFun hzero r) 0
    rw [hv0, norm_zero] at h0
    norm_num at h0
  · ext r l
    have hdft_eq : ∀ k : Fin p,
        vecDFT (fun s ↦ tprodMat C X r s) k =
          vecDFT (fun s ↦ circAction (C.eigentuple hC i) X r s) k := fun k ↦ by
      rw [vecDFT_tprodMat, vecDFT_circAction, vecDFT_eigentuple]
      have hX_dft : (fun j ↦ vecDFT (fun s ↦ X j s) k) =
          ((hk k).eigenvectorBasis idx).ofLp := by
        ext j; simp [X, Matrix.of_apply, vecDFT_vecIDFT, Xhat]
      rw [hX_dft, congrFun hX_dft r]
      have hmv := congrFun ((hk k).mulVec_eigenvectorBasis idx) r
      have heig : (hk k).eigenvalues idx = (hk k).eigenvalues₀ j₀ :=
        Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq (hk k) j₀
      rw [heig] at hmv
      change (fourierSlice C k *ᵥ ((hk k).eigenvectorBasis idx).ofLp) r =
        (((hk k).eigenvalues₀ j₀ : ℝ) : ℂ) * ((hk k).eigenvectorBasis idx).ofLp r
      simpa only [Pi.smul_apply, smul_eq_mul, Complex.real_smul] using hmv
    have hfun := congrFun (vecIDFT_vecDFT (fun s ↦ tprodMat C X r s)) l
    have hfun' := congrFun (vecIDFT_vecDFT (fun s ↦ circAction (C.eigentuple hC i) X r s)) l
    rw [← hfun, ← hfun']
    congr 1; exact funext hdft_eq

/-- Monotonicity of canonical eigentuples under `fourierLE`:
`i ≤ j → fourierLE (C.eigentuple hC j) (C.eigentuple hC i)`. -/
theorem eigentuple_antitone_fourierLE {m p : ℕ} [NeZero p] (C : TTensor m m p)
    (hC : C.IsTHermitian) {i j : Fin m} (hij : i ≤ j) :
    fourierLE (C.eigentuple hC j) (C.eigentuple hC i) := by
  rw [fourierLE_iff]
  refine ⟨fun k ↦ by simp [vecDFT_eigentuple], fun k ↦ ?_⟩
  simp only [vecDFT_eigentuple, Complex.ofReal_re]
  exact ((isTHermitian_iff_fourierSlice C).mp hC k).eigenvalues₀_antitone hij

/-- Maximum eigentuple `d_{\max}(C) := C.eigentuple hC 0` (`m, p ≠ 0`). -/
noncomputable def TTensor.dMax {m p : ℕ} [NeZero m] [NeZero p]
    (C : TTensor m m p) (hC : C.IsTHermitian) : Fin p → ℂ :=
  C.eigentuple hC 0

/-- Minimum eigentuple `d_{\min}(C) := C.eigentuple hC ⟨m - 1, ...⟩` (`m, p ≠ 0`). -/
noncomputable def TTensor.dMin {m p : ℕ} [NeZero m] [NeZero p]
    (C : TTensor m m p) (hC : C.IsTHermitian) : Fin p → ℂ :=
  C.eigentuple hC ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩

/-- Definitional unfolding of `TTensor.dMax`. -/
theorem TTensor.dMax_def {m p : ℕ} [NeZero m] [NeZero p]
    (C : TTensor m m p) (hC : C.IsTHermitian) :
    C.dMax hC = C.eigentuple hC 0 := by rfl

/-- Definitional unfolding of `TTensor.dMin`. -/
theorem TTensor.dMin_def {m p : ℕ} [NeZero m] [NeZero p]
    (C : TTensor m m p) (hC : C.IsTHermitian) :
    C.dMin hC = C.eigentuple hC ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩ := by rfl

@[simp] theorem vecDFT_dMax {m p : ℕ} [NeZero m] [NeZero p] (C : TTensor m m p)
    (hC : C.IsTHermitian) (k : Fin p) :
    vecDFT (C.dMax hC) k = (((isTHermitian_iff_fourierSlice C).mp hC k).maxEigenvalue : ℂ) := by
  rw [TTensor.dMax_def, vecDFT_eigentuple, Matrix.IsHermitian.maxEigenvalue_def]
  congr 3

@[simp] theorem vecDFT_dMin {m p : ℕ} [NeZero m] [NeZero p] (C : TTensor m m p)
    (hC : C.IsTHermitian) (k : Fin p) :
    vecDFT (C.dMin hC) k = (((isTHermitian_iff_fourierSlice C).mp hC k).minEigenvalue : ℂ) := by
  rw [TTensor.dMin_def, vecDFT_eigentuple,
    Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last]
  congr 2; ext; simp [Fintype.card_fin]

/-- Negation duality `d_{\min}(C) = -d_{\max}(-C)` (Section 5 duality, eigentuple part). -/
theorem TTensor.dMin_eq_neg_dMax_neg {m p : ℕ} [NeZero m] [NeZero p]
    (C : TTensor m m p) (hC : C.IsTHermitian) :
    C.dMin hC = -(-C).dMax (by
      rw [TTensor.isTHermitian_iff_bcirc, bcirc_neg]
      exact ((TTensor.isTHermitian_iff_bcirc C).mp hC).neg) := by
  have hneg : (-C).IsTHermitian := by
    rw [TTensor.isTHermitian_iff_bcirc, bcirc_neg]
    exact ((TTensor.isTHermitian_iff_bcirc C).mp hC).neg
  apply vecDFT_injective p
  ext k
  have hk := (isTHermitian_iff_fourierSlice C).mp hC k
  have hcongr : ∀ {A B : Matrix (Fin m) (Fin m) ℂ}
      (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian),
      hA.maxEigenvalue = hB.maxEigenvalue := fun {A B} h hA hB ↦ by subst h; rfl
  have hneg_dft : vecDFT (-(-C).dMax hneg) k = -vecDFT ((-C).dMax hneg) k := by
    have heq : -(-C).dMax hneg = (-1 : ℂ) • (-C).dMax hneg := by simp
    rw [heq, vecDFT_smul, Pi.smul_apply, smul_eq_mul, neg_one_mul]
  rw [vecDFT_dMin, hneg_dft, vecDFT_dMax,
    hcongr (fourierSlice_neg C k) _ hk.neg, hk.maxEigenvalue_neg, Complex.ofReal_neg, neg_neg]

/-- Upper bound `d_{\max}(C) ≤_F λ_{\max}(C) · e_1` in the Fourier domain. -/
theorem dMax_fourierLE_lambdaMax {m p : ℕ} [NeZero m] [NeZero p]
    (C : TTensor m m p) (hC : C.IsTHermitian) :
    fourierLE (C.dMax hC) ((C.lambdaMax hC : ℂ) • vecUnit p) := by
  rw [fourierLE_iff]
  refine ⟨fun k ↦ ⟨by simp [vecDFT_dMax], ?_⟩, fun k ↦ ?_⟩
  · rw [vecDFT_smul, Pi.smul_apply, smul_eq_mul, vecDFT_vecUnit, Pi.one_apply, mul_one,
      Complex.ofReal_im]
  · simp only [vecDFT_dMax, Complex.ofReal_re, vecDFT_smul, Pi.smul_apply, smul_eq_mul,
      vecDFT_vecUnit, Pi.one_apply, mul_one]
    rw [C.lambdaMax_eq_iSup_fourierSlice hC]
    exact le_ciSup (f := fun l : Fin p ↦ ((isTHermitian_iff_fourierSlice C).mp hC l).maxEigenvalue)
      (Set.Finite.bddAbove (Set.finite_range _)) k

/-- Quadratic-form characterization of TPSD tensors (`F_C(X) ≥_F 0` for all `X`). -/
theorem isTPSD_iff_quadForm_fourierLE {m p : ℕ} [NeZero p] {C : TTensor m m p}
    (hC : C.IsTHermitian) :
    C.IsTPSD ↔ ∀ X : Matrix (Fin m) (Fin p) ℂ, fourierLE 0 (quadForm C X) := by
  rw [isTPSD_iff_fourierSlice_posSemidef]
  have hherm := (isTHermitian_iff_fourierSlice C).mp hC
  constructor
  · intro hPSD X
    rw [fourierLE_iff]
    refine ⟨fun k ↦ ⟨by simp, ?_⟩, fun k ↦ ?_⟩
    · rw [vecDFT_quadForm]
      exact (hherm k).im_star_dotProduct_mulVec_self _
    · rw [vecDFT_quadForm, vecDFT_zero, Pi.zero_apply, Complex.zero_re]
      exact (Complex.nonneg_iff.mp ((hPSD k).dotProduct_mulVec_nonneg _)).1
  · intro hQ k
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hherm k, fun x ↦ ?_⟩
    let X : Matrix (Fin m) (Fin p) ℂ := Matrix.of fun i l ↦
      vecIDFT (fun k' ↦ if k' = k then x i else 0) l
    have hX : (fun i ↦ vecDFT (fun r ↦ X i r) k) = x := by
      ext i; simp [X, Matrix.of_apply, vecDFT_vecIDFT]
    have hkQ := (fourierLE_iff 0 (quadForm C X)).mp (hQ X)
    have hre := hkQ.2 k
    have him := (hkQ.1 k).2
    rw [vecDFT_zero, Pi.zero_apply, Complex.zero_re, vecDFT_quadForm, hX] at hre
    rw [vecDFT_quadForm, hX] at him
    exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩

/-- Quadratic-form characterization of TPD tensors (`F_C(X) >_F 0` when every Fourier slice of
`X` is nonzero). -/
theorem isTPD_iff_quadForm_fourierLT {m p : ℕ} [NeZero p] {C : TTensor m m p}
    (hC : C.IsTHermitian) :
    C.IsTPD ↔
      ∀ X : Matrix (Fin m) (Fin p) ℂ,
        (∀ k : Fin p, (fun i ↦ vecDFT (fun r ↦ X i r) k) ≠ 0) →
        fourierLT 0 (quadForm C X) := by
  rw [isTPD_iff_fourierSlice_posDef]
  have hherm := (isTHermitian_iff_fourierSlice C).mp hC
  constructor
  · intro hPD X hX
    rw [fourierLT_iff]
    refine ⟨fun k ↦ ⟨by simp, ?_⟩, fun k ↦ ?_⟩
    · rw [vecDFT_quadForm]
      exact (hherm k).im_star_dotProduct_mulVec_self _
    · rw [vecDFT_quadForm, vecDFT_zero, Pi.zero_apply, Complex.zero_re]
      exact (Complex.pos_iff.mp ((hPD k).dotProduct_mulVec_pos (hX k))).1
  · intro hQ k
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hherm k, fun x hx ↦ ?_⟩
    let X : Matrix (Fin m) (Fin p) ℂ := Matrix.of fun i l ↦ vecIDFT (fun _ ↦ x i) l
    have hX : ∀ k' : Fin p, (fun i ↦ vecDFT (fun r ↦ X i r) k') = x := fun k' ↦ by
      ext i; simp [X, Matrix.of_apply, vecDFT_vecIDFT]
    have hXne : ∀ k' : Fin p, (fun i ↦ vecDFT (fun r ↦ X i r) k') ≠ 0 := fun k' ↦ by
      rw [hX k']; exact hx
    have hkQ := (fourierLT_iff 0 (quadForm C X)).mp (hQ X hXne)
    have hre := hkQ.2 k
    have him := (hkQ.1 k).2
    rw [vecDFT_zero, Pi.zero_apply, Complex.zero_re, vecDFT_quadForm, hX k] at hre
    rw [vecDFT_quadForm, hX k] at him
    exact Complex.pos_iff.mpr ⟨hre, him.symm⟩

/-- Qi–Zhang TPSD equivalence via `dMin`: `C.IsTPSD ↔ fourierLE 0 (C.dMin hC)`. -/
theorem isTPSD_iff_dMin_fourierLE {m p : ℕ} [NeZero m] [NeZero p] {C : TTensor m m p}
    (hC : C.IsTHermitian) :
    C.IsTPSD ↔ fourierLE 0 (C.dMin hC) := by
  rw [isTPSD_iff_fourierSlice_posSemidef, fourierLE_iff]
  have hherm := (isTHermitian_iff_fourierSlice C).mp hC
  simp only [vecDFT_dMin, vecDFT_zero, Pi.zero_apply, Complex.zero_im, Complex.ofReal_im,
    and_self, Complex.zero_re, Complex.ofReal_re, implies_true, true_and]
  exact forall_congr' fun k ↦ (hherm k).posSemidef_iff_minEigenvalue_nonneg

/-- Qi–Zhang TPD equivalence via `dMin`: `C.IsTPD ↔ fourierLT 0 (C.dMin hC)`. -/
theorem isTPD_iff_dMin_fourierLT {m p : ℕ} [NeZero m] [NeZero p] {C : TTensor m m p}
    (hC : C.IsTHermitian) :
    C.IsTPD ↔ fourierLT 0 (C.dMin hC) := by
  rw [isTPD_iff_fourierSlice_posDef, fourierLT_iff]
  have hherm := (isTHermitian_iff_fourierSlice C).mp hC
  simp only [vecDFT_dMin, vecDFT_zero, Pi.zero_apply, Complex.zero_im, Complex.ofReal_im,
    and_self, Complex.zero_re, Complex.ofReal_re, implies_true, true_and]
  exact forall_congr' fun k ↦ (hherm k).posDef_iff_minEigenvalue_pos

/-- Spectral norm of eigentuple (Eq. (28)): `‖C‖_{vec} := dMax (cfcTensor Real.sqrt (Cᴴ ⋆ C))`. -/
noncomputable def TTensor.vecSpectralNorm {m n p : ℕ} [NeZero n] [NeZero p]
    (C : TTensor m n p) : Fin p → ℂ :=
  (tprod C.conjTranspose C |>.cfcTensor Real.sqrt).dMax
    (isTHermitian_cfcTensor Real.sqrt ((TTensor.isTPSD_iff_bcirc _).mpr
      (by rw [bcirc_tprod, bcirc_conjTranspose]
          exact Matrix.posSemidef_conjTranspose_mul_self _)).isTHermitian)

/-- Definitional unfolding of `TTensor.vecSpectralNorm`. -/
theorem TTensor.vecSpectralNorm_def {m n p : ℕ} [NeZero n] [NeZero p]
    (C : TTensor m n p) :
    C.vecSpectralNorm =
      (tprod C.conjTranspose C |>.cfcTensor Real.sqrt).dMax
        (isTHermitian_cfcTensor Real.sqrt ((TTensor.isTPSD_iff_bcirc _).mpr
          (by rw [bcirc_tprod, bcirc_conjTranspose]
              exact Matrix.posSemidef_conjTranspose_mul_self _)).isTHermitian) := by
  rfl

/-- Fourier DFT modes of `C.vecSpectralNorm` equal `‖fourierSlice C k‖`. -/
theorem vecDFT_vecSpectralNorm {m n p : ℕ} [NeZero n] [NeZero p]
    (C : TTensor m n p) (k : Fin p) :
    vecDFT C.vecSpectralNorm k = (‖fourierSlice C k‖ : ℂ) := by
  have hPSD : (tprod C.conjTranspose C).IsTPSD := by
    rw [TTensor.isTPSD_iff_bcirc, bcirc_tprod, bcirc_conjTranspose]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  rw [TTensor.vecSpectralNorm_def, vecDFT_dMax]
  congr 1
  have hCk := isTHermitian_cfcTensor Real.sqrt hPSD.isTHermitian
  have hAA : (fourierSlice C k)ᴴ * (fourierSlice C k) =
      fourierSlice (tprod C.conjTranspose C) k := by
    rw [fourierSlice_tprod, fourierSlice_conjTranspose]
  have hA : (fourierSlice (tprod C.conjTranspose C) k).PosSemidef := by
    rw [← hAA]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hHermAA : (fourierSlice (tprod C.conjTranspose C) k).IsHermitian := hA.isHermitian
  have hpos : (fourierSlice ((tprod C.conjTranspose C).cfcTensor Real.sqrt) k).IsHermitian :=
    (isTHermitian_iff_fourierSlice _).mp hCk k
  have hM : (cfc Real.sqrt (fourierSlice (tprod C.conjTranspose C) k)).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr
      (cfc_predicate Real.sqrt (fourierSlice (tprod C.conjTranspose C) k))
  have hmax_sqrt : hpos.maxEigenvalue = Real.sqrt hHermAA.maxEigenvalue := by
    have h0 : hpos.maxEigenvalue = hM.maxEigenvalue := by
      have heq : fourierSlice ((tprod C.conjTranspose C).cfcTensor Real.sqrt) k =
          cfc Real.sqrt (fourierSlice (tprod C.conjTranspose C) k) :=
        fourierSlice_cfcTensor Real.sqrt hPSD.isTHermitian k
      have hcongr : ∀ {X Y : Matrix (Fin n) (Fin n) ℂ}
          (h : X = Y) (hX : X.IsHermitian) (hY : Y.IsHermitian),
          hX.maxEigenvalue = hY.maxEigenvalue := fun {X Y} h hX hY ↦ by subst h; rfl
      exact hcongr heq hpos hM
    rw [h0]
    have hspec := fun i ↦ Matrix.IsHermitian.eigenvalues_mem_spectrum_real hM i
    have hspec_sqrt :
        spectrum ℝ (cfc Real.sqrt (fourierSlice (tprod C.conjTranspose C) k)) =
        Real.sqrt '' spectrum ℝ (fourierSlice (tprod C.conjTranspose C) k) := by
      have hc : ContinuousOn Real.sqrt (spectrum ℝ (fourierSlice (tprod C.conjTranspose C) k)) :=
        Real.continuous_sqrt.continuousOn
      exact cfc_map_spectrum Real.sqrt (fourierSlice (tprod C.conjTranspose C) k)
        (Matrix.isHermitian_iff_isSelfAdjoint.mpr hHermAA) hc
    have hle : hM.maxEigenvalue ≤ Real.sqrt hHermAA.maxEigenvalue := by
      rw [hM.maxEigenvalue_eq_sSup_range]
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨i, rfl⟩
      have hmem := hspec i
      rw [hspec_sqrt] at hmem
      rcases hmem with ⟨μ, hμ, hμ_eq⟩
      rw [← hμ_eq]
      rw [Matrix.IsHermitian.spectrum_real_eq_range_eigenvalues hHermAA] at hμ
      rcases hμ with ⟨j, rfl⟩
      exact Real.sqrt_le_sqrt (hHermAA.eigenvalues_le_maxEigenvalue j)
    have hge : Real.sqrt hHermAA.maxEigenvalue ≤ hM.maxEigenvalue := by
      have hmax_mem :
          hHermAA.maxEigenvalue ∈ spectrum ℝ (fourierSlice (tprod C.conjTranspose C) k) := by
        rw [hHermAA.maxEigenvalue_def,
          ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hHermAA ⟨0, Fintype.card_pos⟩]
        exact Matrix.IsHermitian.eigenvalues_mem_spectrum_real hHermAA _
      have hsqrt_mem : Real.sqrt hHermAA.maxEigenvalue ∈
          spectrum ℝ (cfc Real.sqrt (fourierSlice (tprod C.conjTranspose C) k)) := by
        rw [hspec_sqrt]
        exact ⟨_, hmax_mem, rfl⟩
      rw [Matrix.IsHermitian.spectrum_real_eq_range_eigenvalues hM] at hsqrt_mem
      rcases hsqrt_mem with ⟨j, hj⟩
      rw [← hj]
      exact hM.eigenvalues_le_maxEigenvalue j
    exact le_antisymm hle hge
  have hl2 : ‖fourierSlice C k‖ ^ 2 =
      (Matrix.isHermitian_conjTranspose_mul_self (fourierSlice C k)).maxEigenvalue := by
    have hnorm := Matrix.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self (fourierSlice C k)
    rw [← Matrix.IsHermitian.maxEigenvalue_def] at hnorm
    exact hnorm
  have hmax_eq : hHermAA.maxEigenvalue =
      (Matrix.isHermitian_conjTranspose_mul_self (fourierSlice C k)).maxEigenvalue := by
    have hcongr : ∀ {X Y : Matrix (Fin n) (Fin n) ℂ}
        (h : X = Y) (hX : X.IsHermitian) (hY : Y.IsHermitian),
        hX.maxEigenvalue = hY.maxEigenvalue := fun {X Y} h hX hY ↦ by subst h; rfl
    exact hcongr hAA.symm hHermAA _
  rw [hmax_sqrt, hmax_eq, ← hl2, Real.sqrt_sq (norm_nonneg _)]

/-! ### 3. Hermitian Dilation (Eqs. (38)–(39)) -/

/-- Block-matrix Hermitian dilation `D(C) : TTensor (m + n) (m + n) p` (Eq. (38)). -/
def TTensor.dilation {m n p : ℕ} (C : TTensor m n p) : TTensor (m + n) (m + n) p :=
  ⟨fun i j k ↦
    match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
    | Sum.inl i₀, Sum.inr j₀ => C i₀ j₀ k
    | Sum.inr i₀, Sum.inl j₀ => C.conjTranspose i₀ j₀ k
    | _, _ => 0⟩

/-- Definitional unfolding of `TTensor.dilation`. -/
theorem TTensor.dilation_def {m n p : ℕ} (C : TTensor m n p) :
    C.dilation = ⟨fun i j k ↦
      match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
      | Sum.inl i₀, Sum.inr j₀ => C i₀ j₀ k
      | Sum.inr i₀, Sum.inl j₀ => C.conjTranspose i₀ j₀ k
      | _, _ => 0⟩ := by rfl

/-- Fourier slices of `C.dilation` match `Matrix.blockDilation (fourierSlice C k)`
up to the canonical sum equivalence `finSumFinEquiv`. -/
theorem fourierSlice_dilation {m n p : ℕ} [NeZero p] (C : TTensor m n p) (k : Fin p) :
    fourierSlice C.dilation k =
      (Matrix.blockDilation (fourierSlice C k)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  ext i j
  rw [fourierSlice_apply, Matrix.submatrix_apply]
  rcases h1 : finSumFinEquiv.symm i with i₀ | i₀ <;>
    rcases h2 : finSumFinEquiv.symm j with j₀ | j₀
  · simp [TTensor.dilation_def, h1, h2, Matrix.blockDilation_apply_inl_inl, vecDFT_apply]
  · simp [TTensor.dilation_def, h1, h2, Matrix.blockDilation_apply_inl_inr, fourierSlice_apply]
  · simp only [TTensor.dilation_def, TTensor.mk_apply, h1, h2,
      Matrix.blockDilation_apply_inr_inl]
    have hct := congrFun (congrFun (fourierSlice_conjTranspose C k) i₀) j₀
    simpa only [Matrix.conjTranspose_apply, fourierSlice_apply] using hct
  · simp [TTensor.dilation_def, h1, h2, Matrix.blockDilation_apply_inr_inr, vecDFT_apply]

/-- Hermitianness of `C.dilation` for arbitrary rectangular `C : TTensor m n p`. -/
theorem isTHermitian_dilation {m n p : ℕ} (C : TTensor m n p) :
    C.dilation.IsTHermitian := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [TTensor.isTHermitian_def]; apply TTensor.ext_apply; intro _ _ k; exact Fin.elim0 k
  · have : NeZero p := ⟨Nat.ne_of_gt hp⟩
    rw [isTHermitian_iff_fourierSlice]
    intro k; rw [fourierSlice_dilation]
    exact (Matrix.isHermitian_blockDilation (fourierSlice C k)).submatrix finSumFinEquiv.symm

/-- Hermitian dilation square identity (Section 2.4): `D(C)^2` equals block diagonal `(C ⋆ Cᴴ,
Cᴴ ⋆ C)`. -/
theorem dilation_sq {m n p : ℕ} [NeZero p] (C : TTensor m n p) :
    C.dilation ^ 2 = ⟨fun i j k ↦
      match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
      | Sum.inl i₀, Sum.inl j₀ => tprod C C.conjTranspose i₀ j₀ k
      | Sum.inr i₀, Sum.inr j₀ => tprod C.conjTranspose C i₀ j₀ k
      | _, _ => 0⟩ := by
  apply fourierSlice_injective
  ext k i j
  rw [fourierSlice_pow, fourierSlice_dilation]
  have hmul : ((Matrix.blockDilation (fourierSlice C k)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm) ^ 2 =
      ((Matrix.blockDilation (fourierSlice C k)) ^ 2).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
    rw [pow_two, pow_two]
    exact (Matrix.submatrix_mul (Matrix.blockDilation (fourierSlice C k))
      (Matrix.blockDilation (fourierSlice C k))
      finSumFinEquiv.symm finSumFinEquiv.symm finSumFinEquiv.symm
      finSumFinEquiv.symm.bijective).symm
  rw [hmul, Matrix.blockDilation_sq, Matrix.submatrix_apply]
  rcases h1 : finSumFinEquiv.symm i with i₀ | i₀ <;>
    rcases h2 : finSumFinEquiv.symm j with j₀ | j₀
  · simp only [Matrix.fromBlocks_apply₁₁, fourierSlice_apply]
    have ht := congrFun (congrFun (fourierSlice_tprod C C.conjTranspose k) i₀) j₀
    rw [fourierSlice_conjTranspose] at ht
    rw [← ht, fourierSlice_apply]
    refine congrArg (fun f ↦ vecDFT f k) (funext fun r ↦ ?_)
    simp [h1, h2]
  · simp [fourierSlice_apply, vecDFT_apply, h1, h2]
  · simp [fourierSlice_apply, vecDFT_apply, h1, h2]
  · simp only [Matrix.fromBlocks_apply₂₂, fourierSlice_apply]
    have ht := congrFun (congrFun (fourierSlice_tprod C.conjTranspose C k) i₀) j₀
    rw [fourierSlice_conjTranspose] at ht
    rw [← ht, fourierSlice_apply]
    refine congrArg (fun f ↦ vecDFT f k) (funext fun r ↦ ?_)
    simp [h1, h2]

/-- Spectral norm of `C` equals `λ_{\max}(D(C))` when `n, p ≠ 0`. -/
theorem lambdaMax_dilation_eq_norm {m n p : ℕ} [NeZero n] [NeZero p]
    (C : TTensor m n p) :
    C.dilation.lambdaMax (isTHermitian_dilation C) = ‖C‖ := by
  rw [TTensor.lambdaMax_eq_iSup_fourierSlice, norm_eq_iSup_norm_fourierSlice]
  refine iSup_congr fun k ↦ ?_
  have h1 : (fourierSlice C.dilation k).IsHermitian :=
    (isTHermitian_iff_fourierSlice C.dilation).mp (isTHermitian_dilation C) k
  let D := Matrix.blockDilation (fourierSlice C k)
  have h2 : D.IsHermitian := Matrix.isHermitian_blockDilation (fourierSlice C k)
  have heig : h1.maxEigenvalue = h2.maxEigenvalue := by
    have hsub := fourierSlice_dilation C k
    have hin : ∀ x : EuclideanSpace ℂ (Fin (m + n)),
        ⟪x, (fourierSlice C.dilation k).toEuclideanLin x⟫_ℂ =
          ⟪WithLp.toLp 2 (x.ofLp ∘ finSumFinEquiv),
            D.toEuclideanLin (WithLp.toLp 2 (x.ofLp ∘ finSumFinEquiv))⟫_ℂ ∧
          ‖x‖ = ‖WithLp.toLp 2 (x.ofLp ∘ finSumFinEquiv)‖ := fun x ↦ by
      let y : EuclideanSpace ℂ (Fin m ⊕ Fin n) := WithLp.toLp 2 (x.ofLp ∘ finSumFinEquiv)
      change ⟪x, (fourierSlice C.dilation k).toEuclideanLin x⟫_ℂ =
          ⟪y, D.toEuclideanLin y⟫_ℂ ∧ ‖x‖ = ‖y‖
      have hnorm : ‖x‖ = ‖y‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq]
        exact (Equiv.sum_comp finSumFinEquiv (fun i ↦ ‖x i‖ ^ 2)).symm
      refine ⟨?_, hnorm⟩
      simp_rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      change star x.ofLp ⬝ᵥ (fourierSlice C.dilation k) *ᵥ x.ofLp =
        star (x.ofLp ∘ finSumFinEquiv) ⬝ᵥ D *ᵥ (x.ofLp ∘ finSumFinEquiv)
      rw [hsub]
      simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
      rw [← Equiv.sum_comp finSumFinEquiv.symm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [Function.comp_apply, Pi.star_apply]
      rw [Equiv.apply_symm_apply]
      congr 1
      rw [← Equiv.sum_comp finSumFinEquiv.symm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Equiv.apply_symm_apply]
    refine le_antisymm ?_ ?_
    · rw [h1.maxEigenvalue_eq_sSup_range]
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨i, rfl⟩
      let v := h1.eigenvectorBasis i
      have hv1 : ‖v‖ = 1 := h1.eigenvectorBasis.norm_eq_one i
      let y : EuclideanSpace ℂ (Fin m ⊕ Fin n) := WithLp.toLp 2 (v.ofLp ∘ finSumFinEquiv)
      obtain ⟨hinn, hy1⟩ := hin v
      have hre1 : RCLike.re ⟪v, (fourierSlice C.dilation k).toEuclideanLin v⟫_ℂ =
          h1.eigenvalues i := by
        have hv_eq : (fourierSlice C.dilation k).toEuclideanLin v =
            (h1.eigenvalues i : ℂ) • v := by
          ext ri; simpa [Matrix.toEuclideanLin] using congrFun (h1.mulVec_eigenvectorBasis i) ri
        rw [hv_eq, inner_smul_right, inner_self_eq_norm_sq_to_K, hv1]; simp
      have hle := h2.re_inner_le_maxEigenvalue_mul_norm_sq y
      rw [← hinn, hre1, ← hy1, hv1, one_pow, mul_one] at hle
      exact hle
    · rw [h2.maxEigenvalue_eq_sSup_range]
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨i, rfl⟩
      let w := h2.eigenvectorBasis i
      have hw1 : ‖w‖ = 1 := h2.eigenvectorBasis.norm_eq_one i
      let x : EuclideanSpace ℂ (Fin (m + n)) := WithLp.toLp 2 (w.ofLp ∘ finSumFinEquiv.symm)
      have hx_eq : WithLp.toLp 2 (x.ofLp ∘ finSumFinEquiv) = w := by
        ext s; simp [x, Function.comp_apply]
      obtain ⟨hinn, hx1⟩ := hin x
      rw [hx_eq] at hinn hx1
      have hre2 : RCLike.re ⟪w, D.toEuclideanLin w⟫_ℂ = h2.eigenvalues i := by
        have hw_eq : D.toEuclideanLin w = (h2.eigenvalues i : ℂ) • w := by
          ext ri; simpa [Matrix.toEuclideanLin] using congrFun (h2.mulVec_eigenvectorBasis i) ri
        rw [hw_eq, inner_smul_right, inner_self_eq_norm_sq_to_K, hw1]; simp
      have hle := h1.re_inner_le_maxEigenvalue_mul_norm_sq x
      rw [hinn, hre2, hx1, hw1, one_pow, mul_one] at hle
      exact hle
  have hsymm : h2.minEigenvalue = -h2.maxEigenvalue := by
    let S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ :=
      Matrix.diagonal (Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ (-1 : ℂ)))
    have hSD : S * D * S = -D := by
      ext a b
      cases a <;> cases b <;>
        simp [S, D, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.blockDilation_apply_inl_inl,
          Matrix.blockDilation_apply_inl_inr, Matrix.blockDilation_apply_inr_inl,
          Matrix.blockDilation_apply_inr_inr]
    have hS_unit : ∀ z : EuclideanSpace ℂ (Fin m ⊕ Fin n),
        let w : EuclideanSpace ℂ (Fin m ⊕ Fin n) := WithLp.toLp 2 (S *ᵥ z.ofLp)
        ⟪w, (-D).toEuclideanLin w⟫_ℂ = ⟪z, D.toEuclideanLin z⟫_ℂ ∧ ‖w‖ = ‖z‖ := fun z ↦ by
      intro w
      have hw_norm : ‖w‖ = ‖z‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        cases a <;> simp [w, S, Matrix.mulVec_diagonal]
      refine ⟨?_, hw_norm⟩
      simp_rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      change star (S *ᵥ z.ofLp) ⬝ᵥ (-D) *ᵥ (S *ᵥ z.ofLp) = star z.ofLp ⬝ᵥ D *ᵥ z.ofLp
      have hS_herm : Sᴴ = S := by
        rw [Matrix.diagonal_conjTranspose]
        congr 1; ext a; cases a <;> simp
      calc
        star (S *ᵥ z.ofLp) ⬝ᵥ (-D) *ᵥ (S *ᵥ z.ofLp)
          = (star z.ofLp ᵥ* Sᴴ) ⬝ᵥ ((-D * S) *ᵥ z.ofLp) := by
              rw [Matrix.star_mulVec, Matrix.mulVec_mulVec]
        _ = star z.ofLp ⬝ᵥ (S * (-D * S)) *ᵥ z.ofLp := by
              rw [hS_herm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = star z.ofLp ⬝ᵥ D *ᵥ z.ofLp := by
              have hneg_S : S * (-D * S) = -(S * D * S) := by
                rw [neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
              rw [hneg_S, hSD, neg_neg]
    have hmax_neg : h2.neg.maxEigenvalue = h2.maxEigenvalue := by
      refine le_antisymm ?_ ?_
      · rw [h2.neg.maxEigenvalue_eq_sSup_range]
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨i, rfl⟩
        let z := h2.neg.eigenvectorBasis i
        have hz1 : ‖z‖ = 1 := h2.neg.eigenvectorBasis.norm_eq_one i
        have hre_z : RCLike.re ⟪z, (-D).toEuclideanLin z⟫_ℂ = h2.neg.eigenvalues i := by
          have hz_eq : (-D).toEuclideanLin z = (h2.neg.eigenvalues i : ℂ) • z := by
            ext ri
            simpa [Matrix.toEuclideanLin, Matrix.neg_mulVec] using
              congrFun (h2.neg.mulVec_eigenvectorBasis i) ri
          rw [hz_eq, inner_smul_right, inner_self_eq_norm_sq_to_K, hz1]; simp
        let w₀ : EuclideanSpace ℂ (Fin m ⊕ Fin n) := WithLp.toLp 2 (S *ᵥ z.ofLp)
        have hw₀_eq : WithLp.toLp 2 (S *ᵥ w₀.ofLp) = z := by
          ext a; cases a <;> simp [w₀, S, Matrix.mulVec_diagonal]
        obtain ⟨hinn, hw₀1⟩ := hS_unit w₀
        rw [hw₀_eq] at hinn hw₀1
        have hle := h2.re_inner_le_maxEigenvalue_mul_norm_sq w₀
        rw [← hinn, hre_z, ← hw₀1, hz1, one_pow, mul_one] at hle
        exact hle
      · rw [h2.maxEigenvalue_eq_sSup_range]
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨i, rfl⟩
        let z := h2.eigenvectorBasis i
        have hz1 : ‖z‖ = 1 := h2.eigenvectorBasis.norm_eq_one i
        let w : EuclideanSpace ℂ (Fin m ⊕ Fin n) := WithLp.toLp 2 (S *ᵥ z.ofLp)
        obtain ⟨hinn, hw1⟩ := hS_unit z
        have hre_z : RCLike.re ⟪z, D.toEuclideanLin z⟫_ℂ = h2.eigenvalues i := by
          have hz_eq : D.toEuclideanLin z = (h2.eigenvalues i : ℂ) • z := by
            ext ri; simpa [Matrix.toEuclideanLin] using congrFun (h2.mulVec_eigenvectorBasis i) ri
          rw [hz_eq, inner_smul_right, inner_self_eq_norm_sq_to_K, hz1]; simp
        have hle := h2.neg.re_inner_le_maxEigenvalue_mul_norm_sq w
        rw [hinn, hre_z, hw1, hz1, one_pow, mul_one] at hle
        exact hle
    linarith [h2.maxEigenvalue_neg, hmax_neg]
  have hnorm : ‖D‖ = ‖fourierSlice C k‖ := Matrix.l2_opNorm_blockDilation (fourierSlice C k)
  rw [heig, ← hnorm, h2.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue, hsymm, abs_neg, max_self]
  have hnonneg : 0 ≤ h2.maxEigenvalue := by
    have hm := h2.minEigenvalue_le_maxEigenvalue
    linarith
  exact (abs_of_nonneg hnonneg).symm

end Papers.arxiv_2107_06285
