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

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Papers.arxiv_2107_06285.Spectral
public import TauCeti.Analysis.Matrix.FunctionalCalculus

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Exponential.Log

/-!
# Functional Calculus, Tensor Exponential/Logarithm, and Extreme Eigenvalues

This module formalizes Definition 2 (`exp`, `IsTensorLog`, `log`), `cfcTensor`, spectral
expansion, Lemma 2 (spectral mapping), and extreme eigenvalues `lambdaMax`/`lambdaMin` from
Section 2.2 of Shih Yu Chang and Yimin Wei, *T-product Tensors—Part I: Inequalities*
(`arXiv:2107.06285v2`, `T-Product_I_Inequalities_0810.tex`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_06285.TTensor.exp`, `Papers.arxiv_2107_06285.TTensor.IsTensorLog`,
  `Papers.arxiv_2107_06285.TTensor.log`, `Papers.arxiv_2107_06285.TTensor.cfcTensor`,
  `Papers.arxiv_2107_06285.hermitian_spectral_expansion_fourier`,
  `Papers.arxiv_2107_06285.spectral_mapping_cfcTensor`,
  `Papers.arxiv_2107_06285.TTensor.lambdaMax`, `Papers.arxiv_2107_06285.TTensor.lambdaMin`.

## Source correspondence

- Definition 2 (tensor exponential and tensor logarithm, Section 2.2):
  `TTensor.exp`, `TTensor.IsTensorLog`, `TTensor.log`.
- Section 2.2 Hermitian spectral expansion and extreme eigenvalues:
  `hermitian_spectral_expansion_fourier`, `TTensor.lambdaMax`, `TTensor.lambdaMin`,
  `TTensor.lambdaMax_eq_iSup_fourierSlice`, `TTensor.lambdaMin_eq_iInf_fourierSlice`,
  `TTensor.lambdaMin_eq_neg_lambdaMax_neg`.
- Lemma 2 (spectral mapping, Section 2.2):
  `TTensor.cfcTensor`, `spectral_mapping_cfcTensor`.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator
  MatrixOrder

namespace Papers.arxiv_2107_06285

/-! ### 1. Tensor Exponential, Logarithm, and Continuous Functional Calculus -/

/-- **Definition 2 (tensor exponential)**: `TTensor.exp X := NormedSpace.exp X`
via the Banach-algebra power series `∑ k, X^k / k!`. -/
noncomputable def TTensor.exp {m p : ℕ} (X : TTensor m m p) : TTensor m m p :=
  NormedSpace.exp X

/-- Definitional unfolding of `TTensor.exp`. -/
theorem TTensor.exp_def {m p : ℕ} (X : TTensor m m p) : X.exp = NormedSpace.exp X := by rfl

/-- `bcirc` intertwines tensor exponential with matrix exponential. -/
@[simp, grind =] theorem bcirc_exp {m p : ℕ} (X : TTensor m m p) :
    bcirc X.exp = NormedSpace.exp (bcirc X) := by
  let _ : NormedAlgebra ℚ (TTensor m m p) := .restrictScalars ℚ ℂ (TTensor m m p)
  let φ : TTensor m m p →ₐ[ℂ] Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ :=
    { toFun := bcirc
      map_one' := bcirc_one m p
      map_mul' := bcirc_mul
      map_zero' := bcirc_zero m m p
      map_add' := bcirc_add
      commutes' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, bcirc_smul_complex, bcirc_one,
          ← Algebra.algebraMap_eq_smul_one] }
  have hφ : Continuous φ := continuous_bcirc m m p
  rw [TTensor.exp_def]
  exact NormedSpace.map_exp φ hφ X

/-- `fourierSlice` intertwines tensor exponential with matrix exponential when `p ≠ 0`. -/
@[simp, grind =] theorem fourierSlice_exp {m p : ℕ} [NeZero p] (X : TTensor m m p) (k : Fin p) :
    fourierSlice X.exp k = NormedSpace.exp (fourierSlice X k) := by
  let _ : NormedAlgebra ℚ (TTensor m m p) := .restrictScalars ℚ ℂ (TTensor m m p)
  let φ : TTensor m m p →ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ :=
    { toFun := fun Y ↦ fourierSlice Y k
      map_one' := fourierSlice_one m p k
      map_mul' := fun Y Z ↦ fourierSlice_mul Y Z k
      map_zero' := fourierSlice_zero m m p k
      map_add' := fun Y Z ↦ fourierSlice_add Y Z k
      commutes' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, fourierSlice_smul_complex, fourierSlice_one,
          ← Algebra.algebraMap_eq_smul_one] }
  have hφ : Continuous φ := LinearMap.continuous_of_finiteDimensional φ.toLinearMap
  rw [TTensor.exp_def]
  exact NormedSpace.map_exp φ hφ X

/-- `TTensor.exp 0 = 1`. -/
@[simp] theorem TTensor.exp_zero (m p : ℕ) : (0 : TTensor m m p).exp = 1 := by
  rw [TTensor.exp_def, NormedSpace.exp_zero]

/-- Power series representation matching Definition 2 (`∑ k, X^k / k!`). -/
theorem TTensor.exp_eq_tsum {m p : ℕ} (X : TTensor m m p) :
    X.exp = ∑' k : ℕ, ((Nat.factorial k : ℂ))⁻¹ • (X ^ k) := by
  rw [TTensor.exp_def, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]

/-- **Definition 2 (tensor logarithm predicate)**: `X.IsTensorLog Y ↔ X.exp = Y`. -/
def TTensor.IsTensorLog {m p : ℕ} (X Y : TTensor m m p) : Prop := X.exp = Y

/-- Definitional unfolding of `TTensor.IsTensorLog`. -/
theorem TTensor.isTensorLog_def {m p : ℕ} (X Y : TTensor m m p) :
    X.IsTensorLog Y ↔ X.exp = Y := by rfl

/-- Canonical matrix-CFC tensor logarithm via `bcirc⁻¹ (cfc Real.log (bcirc Y))`. -/
noncomputable def TTensor.log {m p : ℕ} (Y : TTensor m m p) : TTensor m m p :=
  bcircInv (cfc Real.log (bcirc Y))

/-- Definitional unfolding of `TTensor.log`. -/
theorem TTensor.log_def {m p : ℕ} (Y : TTensor m m p) :
    Y.log = bcircInv (cfc Real.log (bcirc Y)) := by rfl

/-- Continuous functional calculus `f(C)` on Hermitian `TTensor m m p` via `bcirc`. -/
noncomputable def TTensor.cfcTensor {m p : ℕ} (f : ℝ → ℝ) (C : TTensor m m p) : TTensor m m p :=
  bcircInv (cfc f (bcirc C))

/-- Definitional unfolding of `TTensor.cfcTensor`. -/
theorem TTensor.cfcTensor_def {m p : ℕ} (f : ℝ → ℝ) (C : TTensor m m p) :
    C.cfcTensor f = bcircInv (cfc f (bcirc C)) := by rfl

private lemma bcirc_mul_sliceSelector {m p : ℕ} [NeZero p] (C : TTensor m m p) (l : Fin p) :
    let E : Matrix (Fin p × Fin m) (Fin m) ℂ :=
      Matrix.of fun ri j ↦ if ri.1 = l then (if ri.2 = j then 1 else 0) else 0
    bcirc C * (blockDFTUnitary m p * E) = (blockDFTUnitary m p * E) * fourierSlice C l := by
  intro E
  have hU := conjTranspose_blockDFTUnitary_mul_self m p
  rw [bcirc_eq_blockDFTUnitary_conj C]
  calc
    blockDFTUnitary m p * sliceBlockDiag (fourierSlice C) * (blockDFTUnitary m p)ᴴ *
        (blockDFTUnitary m p * E)
      = blockDFTUnitary m p * (sliceBlockDiag (fourierSlice C) * E) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (blockDFTUnitary m p)ᴴ (blockDFTUnitary m p), hU, Matrix.one_mul]
    _ = blockDFTUnitary m p * (E * fourierSlice C l) := by
        congr 1; ext ⟨r, i⟩ j
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, sliceBlockDiag_apply, E,
          Matrix.of_apply]
        by_cases hrl : r = l
        · subst hrl; simp
        · simp [hrl]
    _ = (blockDFTUnitary m p * E) * fourierSlice C l := by simp only [Matrix.mul_assoc]

/-- `bcirc` commutes with `TTensor.cfcTensor` when `p ≠ 0` and `C` is Hermitian. -/
theorem bcirc_cfcTensor {m p : ℕ} [NeZero p] (f : ℝ → ℝ)
    {C : TTensor m m p} (hC : C.IsTHermitian) :
    bcirc (C.cfcTensor f) = cfc f (bcirc C) := by
  let S : Fin p → Matrix (Fin m) (Fin m) ℂ := fun k ↦ cfc f (fourierSlice C k)
  let M : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := bcirc (ofFourierSlice S)
  have hM_eq : M = blockDFTUnitary m p * sliceBlockDiag S * (blockDFTUnitary m p)ᴴ := by
    change bcirc (ofFourierSlice S) = _
    rw [bcirc_eq_blockDFTUnitary_conj (ofFourierSlice S)]
    congr 2; ext ⟨k, i⟩ ⟨l, j⟩
    simp only [sliceBlockDiag_apply, fourierSlice_ofFourierSlice]
  have hM_bc : Matrix.IsBlockCirculant M := isBlockCirculant_bcirc (ofFourierSlice S)
  have hslice_Herm := (isTHermitian_iff_fourierSlice C).mp hC
  have hbC : (bcirc C).IsHermitian := (TTensor.isTHermitian_iff_bcirc C).mp hC
  have hcfc_slice : cfc f (bcirc C) = M := by
    let E : Fin p → Matrix (Fin p × Fin m) (Fin m) ℂ := fun l ↦
      Matrix.of fun ri j ↦ if ri.1 = l then (if ri.2 = j then 1 else 0) else 0
    let P : Fin p → Matrix (Fin p × Fin m) (Fin m) ℂ := fun l ↦ blockDFTUnitary m p * E l
    have hU := conjTranspose_blockDFTUnitary_mul_self m p
    have hU' := blockDFTUnitary_mul_conjTranspose_self m p
    have hcfc_P : ∀ l : Fin p, cfc f (bcirc C) * P l = P l * S l :=
      fun l ↦ hbC.cfc_mul_eq_mul_cfc (hslice_Herm l) (bcirc_mul_sliceSelector C l) f
    have hU_cfc : (blockDFTUnitary m p)ᴴ * cfc f (bcirc C) * blockDFTUnitary m p =
        sliceBlockDiag S := by
      ext ⟨k, i⟩ ⟨l, j⟩
      have hmul := congrArg (fun Z ↦ (blockDFTUnitary m p)ᴴ * Z) (hcfc_P l)
      have hkl := congrFun (congrFun hmul (k, i)) j
      have hleft : ((blockDFTUnitary m p)ᴴ * (cfc f (bcirc C) * P l)) (k, i) j =
          ((blockDFTUnitary m p)ᴴ * cfc f (bcirc C) * blockDFTUnitary m p) (k, i) (l, j) := by
        have h1 : (blockDFTUnitary m p)ᴴ * (cfc f (bcirc C) * P l) =
            ((blockDFTUnitary m p)ᴴ * cfc f (bcirc C) * blockDFTUnitary m p) * E l := by
          simp only [P, Matrix.mul_assoc]
        rw [h1, Matrix.mul_apply, Fintype.sum_prod_type]
        simp [E]
      have hright : ((blockDFTUnitary m p)ᴴ * (P l * S l)) (k, i) j =
          sliceBlockDiag S (k, i) (l, j) := by
        have h1 : (blockDFTUnitary m p)ᴴ * (P l * S l) = E l * S l := by
          simp only [P, ← Matrix.mul_assoc, hU, Matrix.one_mul]
        rw [h1, Matrix.mul_apply, sliceBlockDiag_apply]
        by_cases hkl' : k = l
        · subst hkl'; simp [E]
        · simp [E, hkl']
      rw [← hleft, ← hright]
      exact hkl
    calc
      cfc f (bcirc C)
        = (blockDFTUnitary m p * (blockDFTUnitary m p)ᴴ) * cfc f (bcirc C) *
            (blockDFTUnitary m p * (blockDFTUnitary m p)ᴴ) := by
          rw [hU', Matrix.one_mul, Matrix.mul_one]
      _ = blockDFTUnitary m p * ((blockDFTUnitary m p)ᴴ * cfc f (bcirc C) *
            blockDFTUnitary m p) * (blockDFTUnitary m p)ᴴ := by simp only [Matrix.mul_assoc]
      _ = M := by rw [hU_cfc, hM_eq]
  rw [TTensor.cfcTensor_def, hcfc_slice, bcirc_bcircInv_of_isBlockCirculant hM_bc]

/-- `fourierSlice` commutes with `TTensor.cfcTensor` when `p ≠ 0` and `C` is Hermitian. -/
theorem fourierSlice_cfcTensor {m p : ℕ} [NeZero p] (f : ℝ → ℝ)
    {C : TTensor m m p} (hC : C.IsTHermitian) (k : Fin p) :
    fourierSlice (C.cfcTensor f) k = cfc f (fourierSlice C k) := by
  have hbC : (bcirc C).IsHermitian := (TTensor.isTHermitian_iff_bcirc C).mp hC
  have hslice := (isTHermitian_iff_fourierSlice C).mp hC
  let E : Matrix (Fin p × Fin m) (Fin m) ℂ :=
    Matrix.of fun ri j ↦ if ri.1 = k then (if ri.2 = j then 1 else 0) else 0
  let P : Matrix (Fin p × Fin m) (Fin m) ℂ := blockDFTUnitary m p * E
  have hU := conjTranspose_blockDFTUnitary_mul_self m p
  have hcfc_P := hbC.cfc_mul_eq_mul_cfc (hslice k) (bcirc_mul_sliceSelector C k) f
  have hmul := congrArg (fun Z ↦ (blockDFTUnitary m p)ᴴ * Z) hcfc_P
  have hdiag : (blockDFTUnitary m p)ᴴ * bcirc (C.cfcTensor f) * P =
      (blockDFTUnitary m p)ᴴ * P * cfc f (fourierSlice C k) := by
    change (blockDFTUnitary m p)ᴴ * (cfc f (bcirc C) * P) =
      (blockDFTUnitary m p)ᴴ * (P * cfc f (fourierSlice C k)) at hmul
    rw [bcirc_cfcTensor f hC]
    simpa only [Matrix.mul_assoc] using hmul
  have hL : (blockDFTUnitary m p)ᴴ * bcirc (C.cfcTensor f) * P =
      E * fourierSlice (C.cfcTensor f) k := by
    calc
      (blockDFTUnitary m p)ᴴ * bcirc (C.cfcTensor f) * (blockDFTUnitary m p * E)
        = ((blockDFTUnitary m p)ᴴ * bcirc (C.cfcTensor f) * blockDFTUnitary m p) * E := by
          simp only [Matrix.mul_assoc]
      _ = sliceBlockDiag (fourierSlice (C.cfcTensor f)) * E := by
          rw [blockDFTUnitary_conj_bcirc]
      _ = E * fourierSlice (C.cfcTensor f) k := by
          ext ⟨r, i⟩ j
          simp only [Matrix.mul_apply, Fintype.sum_prod_type, sliceBlockDiag_apply, E,
            Matrix.of_apply]
          by_cases hrk : r = k
          · subst hrk; simp
          · simp [hrk]
  have hR : (blockDFTUnitary m p)ᴴ * P * cfc f (fourierSlice C k) =
      E * cfc f (fourierSlice C k) := by
    simp only [P, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [hL, hR] at hdiag
  ext i j
  have hij := congrFun (congrFun hdiag (k, i)) j
  simpa [E, Matrix.mul_apply] using hij

/-- `TTensor.cfcTensor` always produces a Hermitian tensor when `p ≠ 0` and `C` is Hermitian. -/
theorem isTHermitian_cfcTensor {m p : ℕ} [NeZero p] (f : ℝ → ℝ)
    {C : TTensor m m p} (hC : C.IsTHermitian) :
    (C.cfcTensor f).IsTHermitian := by
  rw [TTensor.isTHermitian_iff_bcirc, bcirc_cfcTensor f hC]
  exact Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate f (bcirc C))

/-- `TTensor.cfcTensor` agrees with `TTensor.log` on `Real.log`. -/
theorem TTensor.log_eq_cfcTensor {m p : ℕ} (Y : TTensor m m p) :
    Y.log = Y.cfcTensor Real.log := by rfl

/-- `bcirc` commutes with `TTensor.log` for Hermitian tensors when `p ≠ 0`. -/
theorem bcirc_log {m p : ℕ} [NeZero p] {Y : TTensor m m p} (hY : Y.IsTHermitian) :
    bcirc Y.log = cfc Real.log (bcirc Y) :=
  bcirc_cfcTensor Real.log hY

/-- `fourierSlice` commutes with `TTensor.log` for Hermitian tensors when `p ≠ 0`. -/
theorem fourierSlice_log {m p : ℕ} [NeZero p] {Y : TTensor m m p} (hY : Y.IsTHermitian)
    (k : Fin p) : fourierSlice Y.log k = cfc Real.log (fourierSlice Y k) :=
  fourierSlice_cfcTensor Real.log hY k

/-- For Hermitian `X`, `X.exp` is TPD (`X.exp.IsTPD`). -/
theorem TTensor.IsTHermitian.isTPD_exp {m p : ℕ} {X : TTensor m m p} (hX : X.IsTHermitian) :
    X.exp.IsTPD := by
  rw [TTensor.isTPD_iff_bcirc, bcirc_exp]
  exact ((TTensor.isTHermitian_iff_bcirc X).mp hX).posDef_exp

/-- Left inverse `(X.exp).log = X` for Hermitian `X` when `p ≠ 0`. -/
theorem TTensor.IsTHermitian.log_exp {m p : ℕ} [NeZero p] {X : TTensor m m p}
    (hX : X.IsTHermitian) : X.exp.log = X := by
  apply bcirc_injective
  rw [bcirc_log hX.isTPD_exp.isTHermitian, bcirc_exp,
    ((TTensor.isTHermitian_iff_bcirc X).mp hX).cfc_log_exp]

/-- Right inverse `(Y.log).exp = Y` for TPD `Y` when `p ≠ 0`. -/
theorem TTensor.IsTPD.exp_log {m p : ℕ} [NeZero p] {Y : TTensor m m p} (hY : Y.IsTPD) :
    Y.log.exp = Y := by
  apply bcirc_injective
  rw [bcirc_exp, bcirc_log hY.isTHermitian, ((TTensor.isTPD_iff_bcirc Y).mp hY).exp_cfc_log]

/-- A TPD tensor `Y` has Hermitian tensor logarithm `Y.log` satisfying `Y.log.IsTensorLog Y`. -/
theorem TTensor.IsTPD.isTensorLog_log {m p : ℕ} [NeZero p] {Y : TTensor m m p} (hY : Y.IsTPD) :
    Y.log.IsTHermitian ∧ Y.log.IsTensorLog Y :=
  ⟨isTHermitian_cfcTensor Real.log hY.isTHermitian, hY.exp_log⟩

/-! ### 2. Spectral Expansion (Eq. (20)), Spectral Mapping Lemma, and Extreme Eigenvalues -/

private theorem fourierSlice_sum {ι : Type*} {m n p : ℕ} (s : Finset ι)
    (g : ι → TTensor m n p) (k : Fin p) :
    fourierSlice (∑ x ∈ s, g x) k = ∑ x ∈ s, fourierSlice (g x) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, fourierSlice_add, ih]

private noncomputable def eigenSliceVec {m p : ℕ} [NeZero p] {C : TTensor m m p}
    (hC : C.IsTHermitian) (i : Fin m) (k : Fin p) : TTensor m 1 p :=
  ofFourierSlice fun l ↦ Matrix.of fun r _ ↦
    if l = k then
      (((isTHermitian_iff_fourierSlice C).mp hC k).eigenvectorUnitary :
        Matrix (Fin m) (Fin m) ℂ) r i
    else 0

private lemma eigenSliceVec_orthonormal {m p : ℕ} [NeZero p] {C : TTensor m m p}
    (hC : C.IsTHermitian) (k : Fin p) (i j : Fin m) :
    (i ≠ j → tprod (eigenSliceVec hC i k).conjTranspose (eigenSliceVec hC j k) = 0) ∧
      tprod (eigenSliceVec hC i k).conjTranspose (eigenSliceVec hC i k) =
        ofFourierSlice (fun l ↦ if l = k then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0) := by
  have hCk := (isTHermitian_iff_fourierSlice C).mp hC
  let U₀ := ((hCk k).eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)
  have hU₀ : U₀ᴴ * U₀ = 1 :=
    Unitary.coe_star_mul_self (hCk k).eigenvectorUnitary
  refine ⟨fun hij ↦ ?_, ?_⟩ <;> apply fourierSlice_injective <;> ext l r s
  · rw [fourierSlice_tprod, fourierSlice_conjTranspose, fourierSlice_zero]
    simp only [eigenSliceVec, fourierSlice_ofFourierSlice, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.zero_apply]
    by_cases hlk : l = k
    · subst hlk
      have hcol := congrFun (congrFun hU₀ i) j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hij,
        ↓reduceIte] at hcol
      simpa [U₀] using hcol
    · simp [hlk]
  · rw [fourierSlice_tprod, fourierSlice_conjTranspose]
    simp only [eigenSliceVec, fourierSlice_ofFourierSlice, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hlk : l = k
    · subst hlk
      have hcol := congrFun (congrFun hU₀ i) i
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at hcol
      have h00 : r = 0 ∧ s = 0 := ⟨Fin.ext (Nat.eq_zero_of_le_zero (Fin.is_le r)),
        Fin.ext (Nat.eq_zero_of_le_zero (Fin.is_le s))⟩
      rcases h00 with ⟨rfl, rfl⟩
      simpa [U₀] using hcol
    · simp [hlk]

private lemma spectral_sum_fourierSlice_eq {m p : ℕ} [NeZero p] {C : TTensor m m p}
    (hC : C.IsTHermitian) (g : ℝ → ℝ) (hdiag : ∀ l : Fin p,
      ((isTHermitian_iff_fourierSlice C).mp hC l).eigenvectorUnitary.1 *
        Matrix.diagonal (RCLike.ofReal ∘ g ∘
          ((isTHermitian_iff_fourierSlice C).mp hC l).eigenvalues) *
        (star ((isTHermitian_iff_fourierSlice C).mp hC l).eigenvectorUnitary :
          Matrix (Fin m) (Fin m) ℂ) = fourierSlice (C.cfcTensor g) l) :
    C.cfcTensor g = ∑ i : Fin m, ∑ k : Fin p,
      (g (((isTHermitian_iff_fourierSlice C).mp hC k).eigenvalues i) : ℂ) •
        tprod (eigenSliceVec hC i k) (eigenSliceVec hC i k).conjTranspose := by
  have hCk := (isTHermitian_iff_fourierSlice C).mp hC
  apply fourierSlice_injective
  ext l r s
  rw [← hdiag l, fourierSlice_sum]
  simp only [Matrix.sum_apply]
  have hinner : ∀ i : Fin m,
      fourierSlice (∑ k : Fin p, (g ((hCk k).eigenvalues i) : ℂ) •
        tprod (eigenSliceVec hC i k) (eigenSliceVec hC i k).conjTranspose) l r s =
      (g ((hCk l).eigenvalues i) : ℂ) *
        (((hCk l).eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) r i *
          star (((hCk l).eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) s i)) := fun i ↦ by
    rw [fourierSlice_sum]
    simp only [Matrix.sum_apply]
    rw [Finset.sum_eq_single l]
    · rw [fourierSlice_smul_complex, Matrix.smul_apply, smul_eq_mul, fourierSlice_tprod,
        fourierSlice_conjTranspose, Matrix.mul_apply]
      congr 1
      simp only [eigenSliceVec, fourierSlice_ofFourierSlice, Matrix.conjTranspose_apply,
        Matrix.of_apply, ↓reduceIte, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero]
    · intro k _ hkl
      rw [fourierSlice_smul_complex, Matrix.smul_apply, smul_eq_mul, fourierSlice_tprod,
        Matrix.mul_apply]
      simp only [eigenSliceVec, fourierSlice_ofFourierSlice, Matrix.of_apply, hkl.symm,
        ↓reduceIte, zero_mul, Finset.sum_const_zero, mul_zero]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  rw [Finset.sum_congr rfl fun i _ ↦ hinner i]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hst : (star ((hCk l).eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)) i s =
      star (((hCk l).eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) s i) := rfl
  rw [hst]; ring

private lemma cfcTensor_id_eq_self {m p : ℕ} [NeZero p] {C : TTensor m m p}
    (hC : C.IsTHermitian) : C.cfcTensor id = C := by
  apply bcirc_injective
  rw [bcirc_cfcTensor id hC]
  exact cfc_id ℝ (bcirc C) (ha := Matrix.isHermitian_iff_isSelfAdjoint.mp
    ((TTensor.isTHermitian_iff_bcirc C).mp hC))

private lemma cfcTensor_id_fourier_eq {m p : ℕ} [NeZero p] {C : TTensor m m p}
    (hC : C.IsTHermitian) (l : Fin p) :
    ((isTHermitian_iff_fourierSlice C).mp hC l).eigenvectorUnitary.1 *
      Matrix.diagonal (RCLike.ofReal ∘ id ∘
        ((isTHermitian_iff_fourierSlice C).mp hC l).eigenvalues) *
      (star ((isTHermitian_iff_fourierSlice C).mp hC l).eigenvectorUnitary :
        Matrix (Fin m) (Fin m) ℂ) = fourierSlice (C.cfcTensor id) l := by
  have hCk := (isTHermitian_iff_fourierSlice C).mp hC
  have hspec := (hCk l).spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  rw [fourierSlice_cfcTensor id hC l,
    cfc_id ℝ (fourierSlice C l) (ha := Matrix.isHermitian_iff_isSelfAdjoint.mp (hCk l))]
  exact hspec.symm

private lemma eigenSliceVec_cross_orth {m p : ℕ} [NeZero p] {C : TTensor m m p}
    (hC : C.IsTHermitian) {i j : Fin m} {k k' : Fin p} (hne : (i, k) ≠ (j, k')) :
    tprod (eigenSliceVec hC i k).conjTranspose (eigenSliceVec hC j k') = 0 := by
  by_cases hk : k = k'
  · subst hk
    have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
    exact (eigenSliceVec_orthonormal hC k i j).1 hij
  · apply fourierSlice_injective
    ext l r s
    rw [fourierSlice_tprod, fourierSlice_conjTranspose, fourierSlice_zero]
    simp only [eigenSliceVec, fourierSlice_ofFourierSlice, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.zero_apply]
    by_cases hlk : l = k
    · subst hlk
      simp [hk]
    · simp [hlk]

/-- **Hermitian spectral expansion (Section 2.2, Fourier form)**:
every Hermitian `C` decomposes orthogonally along the Fourier eigenbasis vectors
`P_{i,k} = E_{i,k} ⋆ E_{i,k}ᴴ` with real eigenvalues `μ k i = (fourierSlice C k).eigenvalues i`,
full self-idempotence on Fourier mode `k`, and mutual orthogonality across all `(i, k) ≠ (j, k')`.
-/
theorem hermitian_spectral_expansion_fourier {m p : ℕ} [NeZero p] {C : TTensor m m p}
    (hC : C.IsTHermitian) :
    ∃ (E : Fin m → Fin p → TTensor m 1 p) (μ : Fin p → Fin m → ℝ),
      (∀ k i, μ k i = ((isTHermitian_iff_fourierSlice C).mp hC k).eigenvalues i) ∧
      (∀ i k, tprod (E i k).conjTranspose (E i k) = ofFourierSlice (fun l ↦
        if l = k then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0)) ∧
      (∀ i j k k', (i, k) ≠ (j, k') → tprod (E i k).conjTranspose (E j k') = 0) ∧
      C = ∑ i : Fin m, ∑ k : Fin p,
        (μ k i : ℂ) • tprod (E i k) (E i k).conjTranspose := by
  have hCk := (isTHermitian_iff_fourierSlice C).mp hC
  refine ⟨eigenSliceVec hC, fun k i ↦ (hCk k).eigenvalues i, fun _ _ ↦ rfl,
    fun i k ↦ (eigenSliceVec_orthonormal hC k i i).2,
    fun _ _ _ _ hne ↦ eigenSliceVec_cross_orth hC hne, ?_⟩
  conv_lhs => rw [← cfcTensor_id_eq_self hC]
  exact spectral_sum_fourierSlice_eq hC id (cfcTensor_id_fourier_eq hC)

/-- **Lemma 2 (spectral mapping, Section 2.2)**: every Hermitian `C` admits a single orthonormal
Fourier spectral decomposition `(E, μ)` along which `C.cfcTensor f` maps eigenvalues via `f`
simultaneously for all `f : ℝ → ℝ`. -/
theorem spectral_mapping_cfcTensor {m p : ℕ} [NeZero p]
    {C : TTensor m m p} (hC : C.IsTHermitian) :
    ∃ (E : Fin m → Fin p → TTensor m 1 p) (μ : Fin p → Fin m → ℝ),
      (∀ k i, μ k i = ((isTHermitian_iff_fourierSlice C).mp hC k).eigenvalues i) ∧
      (∀ i k, tprod (E i k).conjTranspose (E i k) = ofFourierSlice (fun l ↦
        if l = k then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0)) ∧
      (∀ i j k k', (i, k) ≠ (j, k') → tprod (E i k).conjTranspose (E j k') = 0) ∧
      C = ∑ i : Fin m, ∑ k : Fin p,
        (μ k i : ℂ) • tprod (E i k) (E i k).conjTranspose ∧
      ∀ f : ℝ → ℝ, C.cfcTensor f = ∑ i : Fin m, ∑ k : Fin p,
        (f (μ k i) : ℂ) • tprod (E i k) (E i k).conjTranspose := by
  have hCk := (isTHermitian_iff_fourierSlice C).mp hC
  refine ⟨eigenSliceVec hC, fun k i ↦ (hCk k).eigenvalues i, fun _ _ ↦ rfl,
    fun i k ↦ (eigenSliceVec_orthonormal hC k i i).2,
    fun _ _ _ _ hne ↦ eigenSliceVec_cross_orth hC hne, ?_, fun f ↦ ?_⟩
  · conv_lhs => rw [← cfcTensor_id_eq_self hC]
    exact spectral_sum_fourierSlice_eq hC id (cfcTensor_id_fourier_eq hC)
  · refine spectral_sum_fourierSlice_eq hC f fun l ↦ ?_
    have hcfc := (hCk l).cfc_eq f
    rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply] at hcfc
    rw [fourierSlice_cfcTensor f hC l]
    exact hcfc.symm

/-- Maximum eigenvalue `λ_{\max}(C) := (bcirc C).isHermitian.maxEigenvalue`
when `C.IsTHermitian` (`m, p ≠ 0`). -/
noncomputable def TTensor.lambdaMax {m p : ℕ} [NeZero m] [NeZero p]
    (C : TTensor m m p) (hC : C.IsTHermitian) : ℝ :=
  ((TTensor.isTHermitian_iff_bcirc C).mp hC).maxEigenvalue

/-- Minimum eigenvalue `λ_{\min}(C) := (bcirc C).isHermitian.minEigenvalue`
when `C.IsTHermitian` (`m, p ≠ 0`). -/
noncomputable def TTensor.lambdaMin {m p : ℕ} [NeZero m] [NeZero p]
    (C : TTensor m m p) (hC : C.IsTHermitian) : ℝ :=
  ((TTensor.isTHermitian_iff_bcirc C).mp hC).minEigenvalue

/-- Definitional unfolding of `TTensor.lambdaMax`. -/
theorem TTensor.lambdaMax_def {m p : ℕ} [NeZero m] [NeZero p]
    (C : TTensor m m p) (hC : C.IsTHermitian) :
    C.lambdaMax hC = ((TTensor.isTHermitian_iff_bcirc C).mp hC).maxEigenvalue := by rfl

/-- Definitional unfolding of `TTensor.lambdaMin`. -/
theorem TTensor.lambdaMin_def {m p : ℕ} [NeZero m] [NeZero p]
    (C : TTensor m m p) (hC : C.IsTHermitian) :
    C.lambdaMin hC = ((TTensor.isTHermitian_iff_bcirc C).mp hC).minEigenvalue := by rfl

/-- Negation duality `λ_{\min}(C) = -λ_{\max}(-C)` (Section 5 duality, eigenvalue part). -/
theorem TTensor.lambdaMin_eq_neg_lambdaMax_neg {m p : ℕ} [NeZero m] [NeZero p]
    (C : TTensor m m p) (hC : C.IsTHermitian) :
    C.lambdaMin hC = -(-C).lambdaMax (by
      rw [TTensor.isTHermitian_iff_bcirc, bcirc_neg]
      exact ((TTensor.isTHermitian_iff_bcirc C).mp hC).neg) := by
  have hbC := (TTensor.isTHermitian_iff_bcirc C).mp hC
  have hneg : (-C).IsTHermitian := by
    rw [TTensor.isTHermitian_iff_bcirc, bcirc_neg]; exact hbC.neg
  have hmax : ((-C).lambdaMax hneg) = -hbC.minEigenvalue := by
    rw [TTensor.lambdaMax_def]
    have heq : ∀ {A B : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ}
        (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian),
        hA.maxEigenvalue = hB.maxEigenvalue := fun {A B} h hA hB ↦ by subst h; rfl
    rw [heq (bcirc_neg C) _ hbC.neg]
    exact hbC.maxEigenvalue_neg
  rw [TTensor.lambdaMin_def, hmax, neg_neg]

private theorem toEuclideanLin_mul_apply {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    (A : Matrix ι₁ ι₂ ℂ) (B : Matrix ι₂ ι₃ ℂ) (x : EuclideanSpace ℂ ι₃) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]

private theorem toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℂ ι) :
    (1 : Matrix ι ι ℂ).toEuclideanLin x = x := by
  ext i
  simp [Matrix.toEuclideanLin]

private theorem dotProduct_mulVec_blockDFTUnitary_eq {m p : ℕ} [NeZero p]
    (C : TTensor m m p) (y : Fin p × Fin m → ℂ) :
    star (blockDFTUnitary m p *ᵥ y) ⬝ᵥ bcirc C *ᵥ (blockDFTUnitary m p *ᵥ y) =
      ∑ k : Fin p, star (fun i ↦ y (k, i)) ⬝ᵥ fourierSlice C k *ᵥ (fun i ↦ y (k, i)) := by
  let U := blockDFTUnitary m p
  have hconj := blockDFTUnitary_conj_bcirc C
  calc
    star (U *ᵥ y) ⬝ᵥ bcirc C *ᵥ (U *ᵥ y)
      = (star y ᵥ* Uᴴ) ⬝ᵥ (bcirc C *ᵥ (U *ᵥ y)) := by rw [Matrix.star_mulVec]
    _ = star y ⬝ᵥ (Uᴴ *ᵥ (bcirc C *ᵥ (U *ᵥ y))) := by
          exact (Matrix.dotProduct_mulVec (star y) Uᴴ (bcirc C *ᵥ (U *ᵥ y))).symm
    _ = star y ⬝ᵥ (Uᴴ * bcirc C * U) *ᵥ y := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = star y ⬝ᵥ sliceBlockDiag (fourierSlice C) *ᵥ y := by rw [hconj]
    _ = ∑ k : Fin p, star (fun i ↦ y (k, i)) ⬝ᵥ fourierSlice C k *ᵥ (fun i ↦ y (k, i)) := by
          simp [dotProduct, Matrix.mulVec, sliceBlockDiag_apply, Fintype.sum_prod_type]

/-- `TTensor.lambdaMax` equals `⨆ k : Fin p, (fourierSlice C k).maxEigenvalue`. -/
theorem TTensor.lambdaMax_eq_iSup_fourierSlice {m p : ℕ} [NeZero m] [NeZero p]
    (C : TTensor m m p) (hC : C.IsTHermitian) :
    C.lambdaMax hC =
      ⨆ k : Fin p, ((isTHermitian_iff_fourierSlice C).mp hC k).maxEigenvalue := by
  classical
  have hbC := (TTensor.isTHermitian_iff_bcirc C).mp hC
  have hk := (isTHermitian_iff_fourierSlice C).mp hC
  have hinner_eq : ∀ (x : EuclideanSpace ℂ (Fin p × Fin m)),
      ⟪x, (bcirc C).toEuclideanLin x⟫_ℂ = star x.ofLp ⬝ᵥ (bcirc C *ᵥ x.ofLp) := fun x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  have hbound : ∀ x : EuclideanSpace ℂ (Fin p × Fin m),
      RCLike.re ⟪x, (bcirc C).toEuclideanLin x⟫_ℂ ≤
        (⨆ k : Fin p, ((isTHermitian_iff_fourierSlice C).mp hC k).maxEigenvalue) * ‖x‖ ^ 2 :=
      fun x ↦ by
    let y := (blockDFTUnitary m p)ᴴ *ᵥ x.ofLp
    have hxy : blockDFTUnitary m p *ᵥ y = x.ofLp := by
      change blockDFTUnitary m p *ᵥ ((blockDFTUnitary m p)ᴴ *ᵥ x.ofLp) = x.ofLp
      rw [Matrix.mulVec_mulVec, blockDFTUnitary_mul_conjTranspose_self, Matrix.one_mulVec]
    have hyn : ∑ k : Fin p, ‖WithLp.toLp 2 (fun i ↦ y (k, i))‖ ^ 2 = ‖x‖ ^ 2 := by
      have hyx : ‖WithLp.toLp 2 y‖ = ‖x‖ := by
        have hxU : ‖(blockDFTUnitary m p).toEuclideanLin (WithLp.toLp 2 y)‖ =
            ‖WithLp.toLp 2 y‖ := by
          have h1 : ⟪(blockDFTUnitary m p).toEuclideanLin (WithLp.toLp 2 y),
              (blockDFTUnitary m p).toEuclideanLin (WithLp.toLp 2 y)⟫_ℂ =
              ⟪WithLp.toLp 2 y, WithLp.toLp 2 y⟫_ℂ := by
            calc
              ⟪(blockDFTUnitary m p).toEuclideanLin (WithLp.toLp 2 y),
                  (blockDFTUnitary m p).toEuclideanLin (WithLp.toLp 2 y)⟫_ℂ
                = ⟪WithLp.toLp 2 y,
                    ((blockDFTUnitary m p)ᴴ * blockDFTUnitary m p).toEuclideanLin
                      (WithLp.toLp 2 y)⟫_ℂ := by
                    rw [toEuclideanLin_mul_apply, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
                    exact (LinearMap.adjoint_inner_right _ _ _).symm
              _ = ⟪WithLp.toLp 2 y, WithLp.toLp 2 y⟫_ℂ := by
                    rw [conjTranspose_blockDFTUnitary_mul_self, toEuclideanLin_one_apply]
          have hsq : ‖(blockDFTUnitary m p).toEuclideanLin (WithLp.toLp 2 y)‖ ^ 2 =
              ‖WithLp.toLp 2 y‖ ^ 2 := by
            rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
            exact congrArg RCLike.re h1
          exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
        have hx_eq : (blockDFTUnitary m p).toEuclideanLin (WithLp.toLp 2 y) = x := by
          ext ri; exact congrFun hxy ri
        rw [← hxU, hx_eq]
      rw [← hyx, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp [EuclideanSpace.norm_sq_eq]
    have hquad := dotProduct_mulVec_blockDFTUnitary_eq C y
    rw [hxy] at hquad
    rw [hinner_eq x, hquad, map_sum, ← hyn, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    let yk : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 (fun i ↦ y (k, i))
    have hre : RCLike.re (star (fun i ↦ y (k, i)) ⬝ᵥ fourierSlice C k *ᵥ (fun i ↦ y (k, i))) =
        RCLike.re ⟪yk, (fourierSlice C k).toEuclideanLin yk⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
    rw [hre]
    have hle := (hk k).re_inner_le_maxEigenvalue_mul_norm_sq yk
    have hci : ((isTHermitian_iff_fourierSlice C).mp hC k).maxEigenvalue ≤
        ⨆ l : Fin p, ((isTHermitian_iff_fourierSlice C).mp hC l).maxEigenvalue :=
      le_ciSup (Set.Finite.bddAbove (Set.finite_range
        fun l : Fin p ↦ ((isTHermitian_iff_fourierSlice C).mp hC l).maxEigenvalue)) k
    exact hle.trans (mul_le_mul_of_nonneg_right hci (sq_nonneg _))
  rw [TTensor.lambdaMax_def]
  refine le_antisymm ?_ ?_
  · rw [hbC.maxEigenvalue_eq_sSup_range]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    let v := hbC.eigenvectorBasis i
    have hv1 : ‖v‖ = 1 := hbC.eigenvectorBasis.norm_eq_one i
    have hv_eq : (bcirc C).toEuclideanLin v = (hbC.eigenvalues i : ℂ) • v := by
      ext ri
      have := congrFun (hbC.mulVec_eigenvectorBasis i) ri
      simpa [Matrix.toEuclideanLin] using this
    have hre : RCLike.re ⟪v, (bcirc C).toEuclideanLin v⟫_ℂ = hbC.eigenvalues i := by
      rw [hv_eq, inner_smul_right, inner_self_eq_norm_sq_to_K, hv1]; simp
    simpa [hv1, hre] using hbound v
  · refine ciSup_le fun k ↦ ?_
    rw [(hk k).maxEigenvalue_eq_sSup_range]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    let v := (hk k).eigenvectorBasis i
    have hv1 : ‖v‖ = 1 := (hk k).eigenvectorBasis.norm_eq_one i
    let y : Fin p × Fin m → ℂ := fun lj ↦ if lj.1 = k then v.ofLp lj.2 else 0
    let x : EuclideanSpace ℂ (Fin p × Fin m) :=
      (blockDFTUnitary m p).toEuclideanLin (WithLp.toLp 2 y)
    have hx1 : ‖x‖ = 1 := by
      have h1 : ⟪x, x⟫_ℂ = ⟪WithLp.toLp 2 y, WithLp.toLp 2 y⟫_ℂ := by
        calc
          ⟪x, x⟫_ℂ
            = ⟪WithLp.toLp 2 y,
                ((blockDFTUnitary m p)ᴴ * blockDFTUnitary m p).toEuclideanLin
                  (WithLp.toLp 2 y)⟫_ℂ := by
                simp only [x]
                rw [toEuclideanLin_mul_apply, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
                exact (LinearMap.adjoint_inner_right _ _ _).symm
          _ = ⟪WithLp.toLp 2 y, WithLp.toLp 2 y⟫_ℂ := by
                rw [conjTranspose_blockDFTUnitary_mul_self, toEuclideanLin_one_apply]
      have hsq : ‖x‖ ^ 2 = ‖WithLp.toLp 2 y‖ ^ 2 := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
        exact congrArg RCLike.re h1
      have hy1 : ‖WithLp.toLp 2 y‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single k]
        · have hv2 : ‖v‖ ^ 2 = 1 := by rw [hv1, one_pow]
          simpa [y, EuclideanSpace.norm_sq_eq] using hv2
        · intro l _ hlk; simp [y, hlk]
        · intro hk0; exact absurd (Finset.mem_univ k) hk0
      rw [hy1] at hsq
      nlinarith [norm_nonneg x]
    have hquad : RCLike.re ⟪x, (bcirc C).toEuclideanLin x⟫_ℂ = (hk k).eigenvalues i := by
      have hxof : x.ofLp = blockDFTUnitary m p *ᵥ y := rfl
      rw [hinner_eq x, hxof, dotProduct_mulVec_blockDFTUnitary_eq C y, map_sum,
        Finset.sum_eq_single k]
      · have hmv : fourierSlice C k *ᵥ v.ofLp = ((hk k).eigenvalues i : ℂ) • v.ofLp := by
          simpa using (hk k).mulVec_eigenvectorBasis i
        have hdot : star v.ofLp ⬝ᵥ fourierSlice C k *ᵥ v.ofLp = ((hk k).eigenvalues i : ℂ) := by
          rw [hmv, dotProduct_smul, smul_eq_mul]
          have hnorm : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
            have hvv : ⟪v, v⟫_ℂ = 1 := by
              rw [inner_self_eq_norm_sq_to_K, hv1]; simp
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hvv
            exact hvv
          rw [hnorm, mul_one]
        simp [y, hdot]
      · intro l _ hlk; simp [y, hlk, dotProduct, Matrix.mulVec]
      · intro hk0; exact absurd (Finset.mem_univ k) hk0
    have hle := hbC.re_inner_le_maxEigenvalue_mul_norm_sq x
    rw [hquad, hx1, one_pow, mul_one] at hle
    exact hle

/-- `TTensor.lambdaMin` equals `⨅ k : Fin p, (fourierSlice C k).minEigenvalue`. -/
theorem TTensor.lambdaMin_eq_iInf_fourierSlice {m p : ℕ} [NeZero m] [NeZero p]
    (C : TTensor m m p) (hC : C.IsTHermitian) :
    C.lambdaMin hC =
      ⨅ k : Fin p, ((isTHermitian_iff_fourierSlice C).mp hC k).minEigenvalue := by
  have hneg : (-C).IsTHermitian := by
    rw [TTensor.isTHermitian_iff_bcirc, bcirc_neg]
    exact ((TTensor.isTHermitian_iff_bcirc C).mp hC).neg
  rw [C.lambdaMin_eq_neg_lambdaMax_neg hC, (-C).lambdaMax_eq_iSup_fourierSlice hneg]
  have heq : (fun k : Fin p ↦ ((isTHermitian_iff_fourierSlice (-C)).mp hneg k).maxEigenvalue) =
      fun k : Fin p ↦ -((isTHermitian_iff_fourierSlice C).mp hC k).minEigenvalue := by
    ext k
    have hk := (isTHermitian_iff_fourierSlice C).mp hC k
    have hcongr : ∀ {A B : Matrix (Fin m) (Fin m) ℂ}
        (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian),
        hA.maxEigenvalue = hB.maxEigenvalue := fun {A B} h hA hB ↦ by subst h; rfl
    rw [hcongr (fourierSlice_neg C k) _ hk.neg]
    exact hk.maxEigenvalue_neg
  rw [heq]
  let f : Fin p → ℝ := fun k ↦ ((isTHermitian_iff_fourierSlice C).mp hC k).minEigenvalue
  change -⨆ k : Fin p, -f k = ⨅ k : Fin p, f k
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun k ↦ ?_
    have hk1 : -f k ≤ ⨆ j : Fin p, -f j :=
      le_ciSup (f := fun j ↦ -f j) (Set.Finite.bddAbove (Set.finite_range _)) k
    linarith
  · rw [le_neg]
    refine ciSup_le fun k ↦ ?_
    have hk1 : ⨅ j : Fin p, f j ≤ f k :=
      ciInf_le (f := f) (Set.Finite.bddBelow (Set.finite_range f)) k
    linarith

end Papers.arxiv_2107_06285
