/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha E. Kilmer, Arvind K. Saibaba,
   "Structured Matrix Approximations via Tensor Decompositions", arXiv:2105.01170v1,
   https://arxiv.org/abs/2105.01170. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.PatternKronecker
public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import TauCeti.LinearAlgebra.Matrix.SuperdiagonalShift

import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Basic

/-!
# Structured Matrix Approximations: Background and Matrix-to-Tensor Mapping

Formalizes Sections 2 and 3 (`\label{sec:background}`, lines 278–497) of
Kilmer and Saibaba, *Structured Matrix Approximations via Tensor Decompositions*
(`arXiv:2105.01170v1`), inside `namespace Papers.arxiv_2105_01170`.

## Main declarations

* Sections 2.1–2.2: `frontalSlice3`, `horizontalSlice3`, `twist3`, `squeeze3`, `mode1Unfold3`,
  `mode2Unfold3`, `mode3Unfold3`, `mode3Prod1`, `mode3Prod2`, `mode3Prod3`, `vecColMajor`,
  `reshapeColMajor`, `vecColMajor_mul_mul_transpose`.
* Sections 2.3–2.4: `cp3Eval`, `lateralSlice3_cp3Eval`, `tucker3Decomp`, `tucker3Eval`,
  `idCore3`, `tucker3Eval_idCore3`, `mode1Unfold3_tucker3Eval`, `mode2Unfold3_tucker3Eval`,
  `mode3Unfold3_tucker3Eval`, `lateralSlice3_tucker3Eval`, `tucker3Core`,
  `frobeniusNorm_tucker3Eval_of_isOrthonormalCols`.
* Section 3: `structWeighted`, `blockDiagPattern`, `bandedBlockPairs`, `symmBandedBlockPairs`,
  `tridiagPattern`, `toeplitzPattern`, `symmToeplitzPattern`, `matToTensor`, `tensorToMat`,
  `matToTensor_tensorToMat`, `tensorToMat_matToTensor_of_eq_patternKronSum`,
  `frobenius_norm_sub_tensorToMat`, `frobenius_norm_structWeighted_sub_tensorToMat`,
  `frobenius_norm_sq_sub_tensorToMat_general`.

## Source correspondence

* Sections 2.1–2.2 (lines 282–330): `frontalSlice3`, `horizontalSlice3`, `twist3`, `squeeze3`,
  `mode3Unfold3` (`\eqref{eq:mode3unfold}`), `mode3Prod1`, `mode3Prod2`, `mode3Prod3`,
  `vecColMajor_mul_mul_transpose`.
* Sections 2.3–2.4 (`\label{ssec:cp}`, lines 332–370): `cp3Eval`,
  `lateralSlice3_cp3Eval` (`\eqref{eq:cplat}`), `tucker3Eval`, `tucker3Eval_idCore3`,
  `mode3Unfold3_tucker3Eval` (`\eqref{eq:mode3flatkron}`), `lateralSlice3_tucker3Eval`
  (`\eqref{eq:klatslice}`), `tucker3Core`, `frobeniusNorm_tucker3Eval_of_isOrthonormalCols`.
* Section 3 (`\label{sec:mattotens}`, lines 377–497): `structWeighted` (`\eqref{eqn:kronsum}`),
  `isFrobOrthonormal_trace_transpose_kronecker_mul_eq_zero` (Remark 3.1), `blockDiagPattern`
  (Ex. 3.1), `bandedBlockPairs`, `symmBandedBlockPairs`, `tridiagPattern` (Ex. 3.2),
  `toeplitzPattern`, `symmToeplitzPattern` (Ex. 3.3), `matToTensor`,
  `tensorToMat`, `frobenius_norm_sub_tensorToMat` (Lemma 3.1).

## Formalization notes

1. **Example 3.2 (`bHank2.tex` line 411)**: Writes $p = m(2b+1) - b(b+1)$ and
   $p = m(b+1) - b(b+1)/2$ using block row size $m$ instead of outer block count $\ell$
   ($b < \ell$); the exact block counts are formalized in `card_bandedBlockPairs` and
   `card_symmBandedBlockPairs` (with sharpness witness `card_bandedBlockPairs_erratum_witness`).
2. **Example 3.3 (`\label{ex:btoep}`, `bHank2.tex` line 428)**: Writes the second upper-shift term
   as $\frac{1}{\sqrt{\ell-2}}\mathbf{E}_u$ instead of $\frac{1}{\sqrt{\ell-2}}\mathbf{E}_u^2$;
   the squared shift pattern is formalized in `toeplitzPattern` (with sharpness witness
   `not_isFrobOrthonormal_unrepaired_toeplitzPattern_three`).
-/

@[expose] public section

namespace Papers.arxiv_2105_01170

open Matrix
open scoped Kronecker Matrix.Norms.Frobenius InnerProductSpace

private def fin3ProdEquiv (m p n : ℕ) :
    ((d : Fin 3) → Fin (![m, p, n] d)) ≃ Fin m × Fin p × Fin n where
  toFun θ := (θ 0, θ 1, θ 2)
  invFun x d := match d with | ⟨0, _⟩ => x.1 | ⟨1, _⟩ => x.2.1 | ⟨2, _⟩ => x.2.2
  left_inv θ := funext fun d ↦ by fin_cases d <;> rfl
  right_inv _ := rfl

/-! ### 1. Order-3 slices, twisting/squeezing, unfoldings, mode products, and Kronecker-vec -/

section Order3SlicesAndUnfoldings

section Slices
variable {m p n : ℕ} {R : Type*}

section TensorSlices
variable (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R)

/-- The `k`-th frontal slice `X_{:,:,k}` of an `m × p × n` coordinate tensor. -/
def frontalSlice3 (k : Fin n) : Matrix (Fin m) (Fin p) R :=
  Matrix.of fun i j ↦ X (fun d ↦ match d with | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k)
/-- Definitional expansion of `frontalSlice3`. -/
theorem frontalSlice3_def (k : Fin n) : frontalSlice3 X k =
    Matrix.of fun i j ↦ X (fun d ↦ match d with | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k) := rfl
/-- Entrywise evaluation of `frontalSlice3`. -/
@[simp, grind =] theorem frontalSlice3_apply (k : Fin n) (i : Fin m) (j : Fin p) :
    frontalSlice3 X k i j =
      X (fun d ↦ match d with | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k) := rfl

/-- The `i`-th horizontal slice `X_{i,:,:}` of an `m × p × n` coordinate tensor. -/
def horizontalSlice3 (i : Fin m) : Matrix (Fin p) (Fin n) R :=
  Matrix.of fun j k ↦ X (fun d ↦ match d with | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k)
/-- Definitional expansion of `horizontalSlice3`. -/
theorem horizontalSlice3_def (i : Fin m) : horizontalSlice3 X i =
    Matrix.of fun j k ↦ X (fun d ↦ match d with | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k) := rfl
/-- Entrywise evaluation of `horizontalSlice3`. -/
@[simp, grind =] theorem horizontalSlice3_apply (i : Fin m) (j : Fin p) (k : Fin n) :
    horizontalSlice3 X i j k =
      X (fun d ↦ match d with | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k) := rfl
end TensorSlices

/-- Twisting an `m × n` matrix into an `m × 1 × n` coordinate tensor (`\mathrm{twist}`). -/
def twist3 (M : Matrix (Fin m) (Fin n) R) : ((d : Fin 3) → Fin (![m, 1, n] d)) → R :=
  sliceTensor3 (fun _ ↦ M)
/-- Definitional expansion of `twist3`. -/
theorem twist3_def (M : Matrix (Fin m) (Fin n) R) : twist3 M = sliceTensor3 (fun _ ↦ M) := rfl
/-- Entrywise evaluation of `twist3`. -/
@[simp, grind =] theorem twist3_apply (M : Matrix (Fin m) (Fin n) R)
    (θ : (d : Fin 3) → Fin (![m, 1, n] d)) : twist3 M θ = M (θ 0) (θ 2) := rfl

/-- Squeezing an `m × 1 × n` coordinate tensor into an `m × n` matrix (`\mathrm{sq}`). -/
def squeeze3 (X : ((d : Fin 3) → Fin (![m, 1, n] d)) → R) : Matrix (Fin m) (Fin n) R :=
  lateralSlice3 X 0
/-- Definitional expansion of `squeeze3`. -/
theorem squeeze3_def (X : ((d : Fin 3) → Fin (![m, 1, n] d)) → R) :
    squeeze3 X = lateralSlice3 X 0 := rfl
/-- Entrywise evaluation of `squeeze3`. -/
@[simp, grind =] theorem squeeze3_apply (X : ((d : Fin 3) → Fin (![m, 1, n] d)) → R)
    (i : Fin m) (j : Fin n) : squeeze3 X i j =
      X (fun d ↦ match d with | ⟨0, _⟩ => i | ⟨1, _⟩ => (0 : Fin 1) | ⟨2, _⟩ => j) := rfl
/-- Squeezing a twisted matrix recovers `M`: `\mathrm{sq}(\mathrm{twist}(M)) = M`. -/
@[simp, grind =] theorem squeeze3_twist3 (M : Matrix (Fin m) (Fin n) R) :
    squeeze3 (twist3 M) = M := by ext i j; rfl
/-- Twisting a squeezed `m × 1 × n` tensor recovers `X`. -/
@[simp, grind =] theorem twist3_squeeze3 (X : ((d : Fin 3) → Fin (![m, 1, n] d)) → R) :
    twist3 (squeeze3 X) = X := by
  rw [twist3_def, show (fun _ : Fin 1 ↦ squeeze3 X) = lateralSlice3 X from
    funext fun k ↦ congr_arg (lateralSlice3 X) (Subsingleton.elim 0 k), sliceTensor3_lateralSlice3]
end Slices

/-- `twist3` is a Frobenius-norm isometry from `m × n` matrices to `m × 1 × n` tensors. -/
@[simp, grind =] theorem frobeniusNorm_twist3 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm (twist3 M) = ‖M‖ := by
  rw [twist3_def, frobeniusNorm_sliceTensor3, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg M)]
/-- `squeeze3` is a Frobenius-norm isometry from `m × 1 × n` tensors to `m × n` matrices. -/
@[simp, grind =] theorem frobenius_norm_squeeze3 {m n : ℕ}
    (X : ((d : Fin 3) → Fin (![m, 1, n] d)) → ℝ) : ‖squeeze3 X‖ = frobeniusNorm X := by
  rw [← frobeniusNorm_twist3, twist3_squeeze3]

section UnfoldingsAndModeProds
variable {m p n r₁ r₂ r₃ : ℕ} {R : Type*}

section UnfoldDefs
variable (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R)

/-- Kolda–Bader mode-1 unfolding `[X_{:,:,1}, \dots, X_{:,:,n}]` of an `m × p × n` tensor. -/
def mode1Unfold3 : Matrix (Fin m) (Fin n × Fin p) R :=
  Matrix.of fun i kj ↦ frontalSlice3 X kj.1 i kj.2
/-- Definitional expansion of `mode1Unfold3`. -/
theorem mode1Unfold3_def : mode1Unfold3 X = Matrix.of fun i kj ↦ frontalSlice3 X kj.1 i kj.2 := rfl
/-- Entrywise evaluation of `mode1Unfold3`. -/
@[simp, grind =] theorem mode1Unfold3_apply (i : Fin m) (kj : Fin n × Fin p) :
    mode1Unfold3 X i kj =
      X (fun d ↦ match d with | ⟨0, _⟩ => i | ⟨1, _⟩ => kj.2 | ⟨2, _⟩ => kj.1) := rfl

/-- Kolda–Bader mode-2 unfolding `[X_{:,:,1}^\top, \dots, X_{:,:,n}^\top]`. -/
def mode2Unfold3 : Matrix (Fin p) (Fin n × Fin m) R :=
  Matrix.of fun j ki ↦ (frontalSlice3 X ki.1)ᵀ j ki.2
/-- Definitional expansion of `mode2Unfold3`. -/
theorem mode2Unfold3_def :
    mode2Unfold3 X = Matrix.of fun j ki ↦ (frontalSlice3 X ki.1)ᵀ j ki.2 := rfl
/-- Entrywise evaluation of `mode2Unfold3`. -/
@[simp, grind =] theorem mode2Unfold3_apply (j : Fin p) (ki : Fin n × Fin m) :
    mode2Unfold3 X j ki =
      X (fun d ↦ match d with | ⟨0, _⟩ => ki.2 | ⟨1, _⟩ => j | ⟨2, _⟩ => ki.1) := rfl

/-- Kolda–Bader mode-3 unfolding `[\mathrm{sq}(X_{:,1,:})^\top, \dots, \mathrm{sq}(X_{:,p,:})^\top]`
of an `m × p × n` tensor. -/
def mode3Unfold3 : Matrix (Fin n) (Fin p × Fin m) R :=
  Matrix.of fun k ji ↦ (lateralSlice3 X ji.1)ᵀ k ji.2
/-- Definitional expansion of `mode3Unfold3`. -/
theorem mode3Unfold3_def :
    mode3Unfold3 X = Matrix.of fun k ji ↦ (lateralSlice3 X ji.1)ᵀ k ji.2 := rfl
/-- Entrywise evaluation of `mode3Unfold3`. -/
@[simp, grind =] theorem mode3Unfold3_apply (k : Fin n) (ji : Fin p × Fin m) :
    mode3Unfold3 X k ji =
      X (fun d ↦ match d with | ⟨0, _⟩ => ji.2 | ⟨1, _⟩ => ji.1 | ⟨2, _⟩ => k) := rfl
end UnfoldDefs

/-- Column bijection bridging `mode1Unfold3` to `Matrix.modeUnfold 0`. -/
def mode1Unfold3ColEquiv (m p n : ℕ) :
    Fin n × Fin p ≃ ((j : {j : Fin 3 // j ≠ 0}) → Fin (![m, p, n] j)) where
  toFun kj := fun ⟨d, hd⟩ ↦
    match d, hd with | ⟨0, _⟩, hd => absurd rfl hd | ⟨1, _⟩, _ => kj.2 | ⟨2, _⟩, _ => kj.1
  invFun rest := (rest ⟨2, by decide⟩, rest ⟨1, by decide⟩)
  left_inv _ := rfl
  right_inv rest := funext fun ⟨⟨d, hlt⟩, hd⟩ ↦
    match d, hlt, hd with | 0, _, hd => absurd rfl hd | 1, _, _ => rfl | 2, _, _ => rfl
/-- Definitional evaluation of `mode1Unfold3ColEquiv`. -/
theorem mode1Unfold3ColEquiv_def (m p n : ℕ) (kj : Fin n × Fin p) :
    mode1Unfold3ColEquiv m p n kj = fun ⟨d, hd⟩ ↦
      match d, hd with | ⟨0, _⟩, hd => absurd rfl hd | ⟨1, _⟩, _ => kj.2 | ⟨2, _⟩, _ => kj.1 :=
  rfl
/-- Mode-`1` coordinate evaluation of `mode1Unfold3ColEquiv`. -/
@[simp, grind =] theorem mode1Unfold3ColEquiv_apply_one (m p n : ℕ) (kj : Fin n × Fin p) :
    mode1Unfold3ColEquiv m p n kj ⟨1, by decide⟩ = kj.2 := rfl
/-- Mode-`2` coordinate evaluation of `mode1Unfold3ColEquiv`. -/
@[simp, grind =] theorem mode1Unfold3ColEquiv_apply_two (m p n : ℕ) (kj : Fin n × Fin p) :
    mode1Unfold3ColEquiv m p n kj ⟨2, by decide⟩ = kj.1 := rfl
/-- Inverse evaluation of `mode1Unfold3ColEquiv`. -/
@[simp, grind =] theorem mode1Unfold3ColEquiv_symm_apply (m p n : ℕ)
    (rest : (j : {j : Fin 3 // j ≠ 0}) → Fin (![m, p, n] j)) :
    (mode1Unfold3ColEquiv m p n).symm rest = (rest ⟨2, by decide⟩, rest ⟨1, by decide⟩) := rfl

/-- Column bijection bridging `mode2Unfold3` to `Matrix.modeUnfold 1`. -/
def mode2Unfold3ColEquiv (m p n : ℕ) :
    Fin n × Fin m ≃ ((j : {j : Fin 3 // j ≠ 1}) → Fin (![m, p, n] j)) where
  toFun ki := fun ⟨d, hd⟩ ↦
    match d, hd with | ⟨0, _⟩, _ => ki.2 | ⟨1, _⟩, hd => absurd rfl hd | ⟨2, _⟩, _ => ki.1
  invFun rest := (rest ⟨2, by decide⟩, rest ⟨0, by decide⟩)
  left_inv _ := rfl
  right_inv rest := funext fun ⟨⟨d, hlt⟩, hd⟩ ↦
    match d, hlt, hd with | 0, _, _ => rfl | 1, _, hd => absurd rfl hd | 2, _, _ => rfl
/-- Definitional evaluation of `mode2Unfold3ColEquiv`. -/
theorem mode2Unfold3ColEquiv_def (m p n : ℕ) (ki : Fin n × Fin m) :
    mode2Unfold3ColEquiv m p n ki = fun ⟨d, hd⟩ ↦
      match d, hd with | ⟨0, _⟩, _ => ki.2 | ⟨1, _⟩, hd => absurd rfl hd | ⟨2, _⟩, _ => ki.1 :=
  rfl
/-- Mode-`0` coordinate evaluation of `mode2Unfold3ColEquiv`. -/
@[simp, grind =] theorem mode2Unfold3ColEquiv_apply_zero (m p n : ℕ) (ki : Fin n × Fin m) :
    mode2Unfold3ColEquiv m p n ki ⟨0, by decide⟩ = ki.2 := rfl
/-- Mode-`2` coordinate evaluation of `mode2Unfold3ColEquiv`. -/
@[simp, grind =] theorem mode2Unfold3ColEquiv_apply_two (m p n : ℕ) (ki : Fin n × Fin m) :
    mode2Unfold3ColEquiv m p n ki ⟨2, by decide⟩ = ki.1 := rfl
/-- Inverse evaluation of `mode2Unfold3ColEquiv`. -/
@[simp, grind =] theorem mode2Unfold3ColEquiv_symm_apply (m p n : ℕ)
    (rest : (j : {j : Fin 3 // j ≠ 1}) → Fin (![m, p, n] j)) :
    (mode2Unfold3ColEquiv m p n).symm rest = (rest ⟨2, by decide⟩, rest ⟨0, by decide⟩) := rfl

/-- Column bijection bridging `mode3Unfold3` to `Matrix.modeUnfold 2`. -/
def mode3Unfold3ColEquiv (m p n : ℕ) :
    Fin p × Fin m ≃ ((j : {j : Fin 3 // j ≠ 2}) → Fin (![m, p, n] j)) where
  toFun ji := fun ⟨d, hd⟩ ↦
    match d, hd with | ⟨0, _⟩, _ => ji.2 | ⟨1, _⟩, _ => ji.1 | ⟨2, _⟩, hd => absurd rfl hd
  invFun rest := (rest ⟨1, by decide⟩, rest ⟨0, by decide⟩)
  left_inv _ := rfl
  right_inv rest := funext fun ⟨⟨d, hlt⟩, hd⟩ ↦
    match d, hlt, hd with | 0, _, _ => rfl | 1, _, _ => rfl | 2, _, hd => absurd rfl hd
/-- Definitional evaluation of `mode3Unfold3ColEquiv`. -/
theorem mode3Unfold3ColEquiv_def (m p n : ℕ) (ji : Fin p × Fin m) :
    mode3Unfold3ColEquiv m p n ji = fun ⟨d, hd⟩ ↦
      match d, hd with | ⟨0, _⟩, _ => ji.2 | ⟨1, _⟩, _ => ji.1 | ⟨2, _⟩, hd => absurd rfl hd :=
  rfl
/-- Mode-`0` coordinate evaluation of `mode3Unfold3ColEquiv`. -/
@[simp, grind =] theorem mode3Unfold3ColEquiv_apply_zero (m p n : ℕ) (ji : Fin p × Fin m) :
    mode3Unfold3ColEquiv m p n ji ⟨0, by decide⟩ = ji.2 := rfl
/-- Mode-`1` coordinate evaluation of `mode3Unfold3ColEquiv`. -/
@[simp, grind =] theorem mode3Unfold3ColEquiv_apply_one (m p n : ℕ) (ji : Fin p × Fin m) :
    mode3Unfold3ColEquiv m p n ji ⟨1, by decide⟩ = ji.1 := rfl
/-- Inverse evaluation of `mode3Unfold3ColEquiv`. -/
@[simp, grind =] theorem mode3Unfold3ColEquiv_symm_apply (m p n : ℕ)
    (rest : (j : {j : Fin 3 // j ≠ 2}) → Fin (![m, p, n] j)) :
    (mode3Unfold3ColEquiv m p n).symm rest = (rest ⟨1, by decide⟩, rest ⟨0, by decide⟩) := rfl

/-- `mode1Unfold3 X` equals `Matrix.modeUnfold 0 X` up to `mode1Unfold3ColEquiv`. -/
theorem mode1Unfold3_eq_submatrix_modeUnfold (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R) :
    mode1Unfold3 X = (modeUnfold (0 : Fin 3) X).submatrix
      (finCongr (rfl : m = ![m, p, n] 0)) (mode1Unfold3ColEquiv m p n) :=
  Matrix.ext fun _ _ ↦ congr_arg X (funext fun d ↦ by fin_cases d <;> rfl)
/-- `mode2Unfold3 X` equals `Matrix.modeUnfold 1 X` up to `mode2Unfold3ColEquiv`. -/
theorem mode2Unfold3_eq_submatrix_modeUnfold (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R) :
    mode2Unfold3 X = (modeUnfold (1 : Fin 3) X).submatrix
      (finCongr (rfl : p = ![m, p, n] 1)) (mode2Unfold3ColEquiv m p n) :=
  Matrix.ext fun _ _ ↦ congr_arg X (funext fun d ↦ by fin_cases d <;> rfl)
/-- `mode3Unfold3 X` equals `Matrix.modeUnfold 2 X` up to `mode3Unfold3ColEquiv`. -/
theorem mode3Unfold3_eq_submatrix_modeUnfold (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R) :
    mode3Unfold3 X = (modeUnfold (2 : Fin 3) X).submatrix
      (finCongr (rfl : n = ![m, p, n] 2)) (mode3Unfold3ColEquiv m p n) :=
  Matrix.ext fun _ _ ↦ congr_arg X (funext fun d ↦ by fin_cases d <;> rfl)

private lemma range_mulVecLin_submatrix_refl {α β γ S : Type*} [CommSemiring S]
    [Fintype β] [Fintype γ] (M : Matrix α β S) (e : γ ≃ β) :
    LinearMap.range (M.submatrix (Equiv.refl α) e).mulVecLin = LinearMap.range M.mulVecLin := by
  ext y; simp only [LinearMap.mem_range, mulVecLin_apply]
  have hmul : ∀ v : γ → S, (M.submatrix (Equiv.refl α) e) *ᵥ v = M *ᵥ (v ∘ e.symm) := fun v ↦
    funext fun _ ↦ Fintype.sum_equiv e _ _ fun _ ↦ by simp
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨v ∘ e.symm, (hmul v).symm.trans hv⟩,
    fun ⟨w, hw⟩ ↦ ⟨w ∘ e, (hmul (w ∘ e)).trans (by simpa [Function.comp_def] using hw)⟩⟩

/-- `mode1Unfold3 X` and `Matrix.modeUnfold 0 X` have the exact same column space. -/
theorem range_mulVecLin_mode1Unfold3 [CommSemiring R]
    (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R) :
    LinearMap.range (mode1Unfold3 X).mulVecLin =
      LinearMap.range (modeUnfold (0 : Fin 3) X).mulVecLin := by
  rw [mode1Unfold3_eq_submatrix_modeUnfold]
  exact range_mulVecLin_submatrix_refl (modeUnfold (0 : Fin 3) X) (mode1Unfold3ColEquiv m p n)
/-- `mode2Unfold3 X` and `Matrix.modeUnfold 1 X` have the exact same column space. -/
theorem range_mulVecLin_mode2Unfold3 [CommSemiring R]
    (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R) :
    LinearMap.range (mode2Unfold3 X).mulVecLin =
      LinearMap.range (modeUnfold (1 : Fin 3) X).mulVecLin := by
  rw [mode2Unfold3_eq_submatrix_modeUnfold]
  exact range_mulVecLin_submatrix_refl (modeUnfold (1 : Fin 3) X) (mode2Unfold3ColEquiv m p n)
/-- `mode3Unfold3 X` and `Matrix.modeUnfold 2 X` have the exact same column space. -/
theorem range_mulVecLin_mode3Unfold3 [CommSemiring R]
    (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R) :
    LinearMap.range (mode3Unfold3 X).mulVecLin =
      LinearMap.range (modeUnfold (2 : Fin 3) X).mulVecLin := by
  rw [mode3Unfold3_eq_submatrix_modeUnfold]
  exact range_mulVecLin_submatrix_refl (modeUnfold (2 : Fin 3) X) (mode3Unfold3ColEquiv m p n)

/-- `mode1Unfold3 X` has the same matrix rank as `Matrix.modeUnfold 0 X`. -/
@[simp, grind =] theorem rank_mode1Unfold3 [CommRing R]
    (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R) :
    (mode1Unfold3 X).rank = (modeUnfold (0 : Fin 3) X).rank :=
  (congr_arg Matrix.rank (mode1Unfold3_eq_submatrix_modeUnfold X)).trans
    ((modeUnfold (0 : Fin 3) X).rank_submatrix (Equiv.refl _) (mode1Unfold3ColEquiv m p n))
/-- `mode2Unfold3 X` has the same matrix rank as `Matrix.modeUnfold 1 X`. -/
@[simp, grind =] theorem rank_mode2Unfold3 [CommRing R]
    (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R) :
    (mode2Unfold3 X).rank = (modeUnfold (1 : Fin 3) X).rank :=
  (congr_arg Matrix.rank (mode2Unfold3_eq_submatrix_modeUnfold X)).trans
    ((modeUnfold (1 : Fin 3) X).rank_submatrix (Equiv.refl _) (mode2Unfold3ColEquiv m p n))
/-- `mode3Unfold3 X` has the same matrix rank as `Matrix.modeUnfold 2 X`. -/
@[simp, grind =] theorem rank_mode3Unfold3 [CommRing R]
    (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R) :
    (mode3Unfold3 X).rank = (modeUnfold (2 : Fin 3) X).rank :=
  (congr_arg Matrix.rank (mode3Unfold3_eq_submatrix_modeUnfold X)).trans
    ((modeUnfold (2 : Fin 3) X).rank_submatrix (Equiv.refl _) (mode3Unfold3ColEquiv m p n))

/-- Order-3 mode-1 product `X ×₁ U` mapping `m × p × n` tensors to `r₁ × p × n` tensors. -/
def mode3Prod1 [Semiring R] (U : Matrix (Fin r₁) (Fin m) R)
    (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R) : ((d : Fin 3) → Fin (![r₁, p, n] d)) → R :=
  fun θ ↦ ∑ i : Fin m,
    U (θ 0) i * X (fun d ↦ match d with | ⟨0, _⟩ => i | ⟨1, _⟩ => θ 1 | ⟨2, _⟩ => θ 2)
/-- Definitional expansion of `mode3Prod1`. -/
theorem mode3Prod1_def [Semiring R] (U : Matrix (Fin r₁) (Fin m) R)
    (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R) : mode3Prod1 U X = fun θ ↦ ∑ i : Fin m,
      U (θ 0) i * X (fun d ↦ match d with | ⟨0, _⟩ => i | ⟨1, _⟩ => θ 1 | ⟨2, _⟩ => θ 2) := rfl
/-- Entrywise evaluation of `mode3Prod1`. -/
@[simp, grind =] theorem mode3Prod1_apply [Semiring R] (U : Matrix (Fin r₁) (Fin m) R)
    (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R) (θ : (d : Fin 3) → Fin (![r₁, p, n] d)) :
    mode3Prod1 U X θ = ∑ i : Fin m,
      U (θ 0) i * X (fun d ↦ match d with | ⟨0, _⟩ => i | ⟨1, _⟩ => θ 1 | ⟨2, _⟩ => θ 2) := rfl

/-- Order-3 mode-2 product `X ×₂ V` mapping `m × p × n` tensors to `m × r₂ × n` tensors. -/
def mode3Prod2 [Semiring R] (V : Matrix (Fin r₂) (Fin p) R)
    (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R) : ((d : Fin 3) → Fin (![m, r₂, n] d)) → R :=
  fun θ ↦ ∑ j : Fin p,
    V (θ 1) j * X (fun d ↦ match d with | ⟨0, _⟩ => θ 0 | ⟨1, _⟩ => j | ⟨2, _⟩ => θ 2)
/-- Definitional expansion of `mode3Prod2`. -/
theorem mode3Prod2_def [Semiring R] (V : Matrix (Fin r₂) (Fin p) R)
    (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R) : mode3Prod2 V X = fun θ ↦ ∑ j : Fin p,
      V (θ 1) j * X (fun d ↦ match d with | ⟨0, _⟩ => θ 0 | ⟨1, _⟩ => j | ⟨2, _⟩ => θ 2) := rfl
/-- Entrywise evaluation of `mode3Prod2`. -/
@[simp, grind =] theorem mode3Prod2_apply [Semiring R] (V : Matrix (Fin r₂) (Fin p) R)
    (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R) (θ : (d : Fin 3) → Fin (![m, r₂, n] d)) :
    mode3Prod2 V X θ = ∑ j : Fin p,
      V (θ 1) j * X (fun d ↦ match d with | ⟨0, _⟩ => θ 0 | ⟨1, _⟩ => j | ⟨2, _⟩ => θ 2) := rfl

/-- Order-3 mode-3 product `X ×₃ W` mapping `m × p × n` tensors to `m × p × r₃` tensors. -/
def mode3Prod3 [Semiring R] (W : Matrix (Fin r₃) (Fin n) R)
    (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R) : ((d : Fin 3) → Fin (![m, p, r₃] d)) → R :=
  fun θ ↦ ∑ k : Fin n,
    W (θ 2) k * X (fun d ↦ match d with | ⟨0, _⟩ => θ 0 | ⟨1, _⟩ => θ 1 | ⟨2, _⟩ => k)
/-- Definitional expansion of `mode3Prod3`. -/
theorem mode3Prod3_def [Semiring R] (W : Matrix (Fin r₃) (Fin n) R)
    (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R) : mode3Prod3 W X = fun θ ↦ ∑ k : Fin n,
      W (θ 2) k * X (fun d ↦ match d with | ⟨0, _⟩ => θ 0 | ⟨1, _⟩ => θ 1 | ⟨2, _⟩ => k) := rfl
/-- Entrywise evaluation of `mode3Prod3`. -/
@[simp, grind =] theorem mode3Prod3_apply [Semiring R] (W : Matrix (Fin r₃) (Fin n) R)
    (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R) (θ : (d : Fin 3) → Fin (![m, p, r₃] d)) :
    mode3Prod3 W X θ = ∑ k : Fin n,
      W (θ 2) k * X (fun d ↦ match d with | ⟨0, _⟩ => θ 0 | ⟨1, _⟩ => θ 1 | ⟨2, _⟩ => k) := rfl

/-- Mode-1 unfolding of `X ×₁ U`: `(X ×₁ U)_{(1)} = U * X_{(1)}` over any semiring `R`. -/
@[simp, grind =] theorem mode1Unfold3_mode3Prod1 [Semiring R] (U : Matrix (Fin r₁) (Fin m) R)
    (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R) :
    mode1Unfold3 (mode3Prod1 U X) = U * mode1Unfold3 X := by ext i kj; simp [Matrix.mul_apply]
/-- Mode-2 unfolding of `X ×₂ V`: `(X ×₂ V)_{(2)} = V * X_{(2)}` over any semiring `R`. -/
@[simp, grind =] theorem mode2Unfold3_mode3Prod2 [Semiring R] (V : Matrix (Fin r₂) (Fin p) R)
    (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R) :
    mode2Unfold3 (mode3Prod2 V X) = V * mode2Unfold3 X := by ext j ki; simp [Matrix.mul_apply]
/-- Mode-3 unfolding of `X ×₃ W`: `(X ×₃ W)_{(3)} = W * X_{(3)}` over any semiring `R`. -/
@[simp, grind =] theorem mode3Unfold3_mode3Prod3 [Semiring R] (W : Matrix (Fin r₃) (Fin n) R)
    (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R) :
    mode3Unfold3 (mode3Prod3 W X) = W * mode3Unfold3 X := by ext k ji; simp [Matrix.mul_apply]
end UnfoldingsAndModeProds

section VecReshape
variable {m n p ℓ : ℕ} {R : Type*}

/-- Column-major vectorization `\mathrm{vec}(M) : Fin n × Fin m → R` of an `m × n` matrix. -/
def vecColMajor (M : Matrix (Fin m) (Fin n) R) : Fin n × Fin m → R := fun ji ↦ M ji.2 ji.1
/-- Definitional expansion of `vecColMajor`. -/
theorem vecColMajor_def (M : Matrix (Fin m) (Fin n) R) : vecColMajor M = fun ji ↦ M ji.2 ji.1 := rfl
/-- Entrywise evaluation of `vecColMajor`. -/
@[simp, grind =] theorem vecColMajor_apply (M : Matrix (Fin m) (Fin n) R) (ji : Fin n × Fin m) :
    vecColMajor M ji = M ji.2 ji.1 := rfl
/-- Bridge identifying `vecColMajor M` with Mathlib's `Matrix.vec M`. -/
theorem vecColMajor_eq_vec (M : Matrix (Fin m) (Fin n) R) : vecColMajor M = M.vec := rfl

/-- Column-major reshaping `\mathrm{reshape}(v, [m, n])` of a vector `v : Fin n × Fin m → R` into
an `m × n` matrix. -/
def reshapeColMajor (v : Fin n × Fin m → R) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j ↦ v (j, i)
/-- Definitional expansion of `reshapeColMajor`. -/
theorem reshapeColMajor_def (v : Fin n × Fin m → R) :
    reshapeColMajor v = Matrix.of fun i j ↦ v (j, i) := rfl
/-- Entrywise evaluation of `reshapeColMajor`. -/
@[simp, grind =] theorem reshapeColMajor_apply (v : Fin n × Fin m → R) (i : Fin m) (j : Fin n) :
    reshapeColMajor v i j = v (j, i) := rfl
/-- Reshaping a column-major vectorized matrix recovers `M`. -/
@[simp, grind =] theorem reshapeColMajor_vecColMajor (M : Matrix (Fin m) (Fin n) R) :
    reshapeColMajor (vecColMajor M) = M := by ext i j; rfl
/-- Column-major vectorizing a reshaped vector recovers `v`. -/
@[simp, grind =] theorem vecColMajor_reshapeColMajor (v : Fin n × Fin m → R) :
    vecColMajor (reshapeColMajor v) = v := by ext ⟨j, i⟩; rfl
/-- Kronecker-vec identity `\mathrm{vec}(A * X * B^\top) = (B \otimes A) *ᵥ \mathrm{vec}(X)` over
any commutative semiring `R`. -/
theorem vecColMajor_mul_mul_transpose [CommSemiring R]
    (A : Matrix (Fin m) (Fin p) R) (X : Matrix (Fin p) (Fin ℓ) R) (B : Matrix (Fin n) (Fin ℓ) R) :
    vecColMajor (A * X * Bᵀ) = (B ⊗ₖ A) *ᵥ vecColMajor X :=
  (kronecker_mulVec_vec A X B).symm
end VecReshape

end Order3SlicesAndUnfoldings

/-! ### 2. Order-3 CP decomposition and Tucker-3 / HOSVD decomposition -/

section CP3AndTucker3

section CP3
variable {m p n r : ℕ} {R : Type*} [CommSemiring R]

section CP3Factors
variable (X : Matrix (Fin m) (Fin r) R) (Y : Matrix (Fin p) (Fin r) R)
  (Z : Matrix (Fin n) (Fin r) R)

/-- Order-3 Kruskal/CP tensor evaluation `\llbracket X, Y, Z \rrbracket` over a commutative
semiring `R`. -/
def cp3Eval : ((d : Fin 3) → Fin (![m, p, n] d)) → R :=
  ∑ t : Fin r, outerProd fun d ↦
    match d with | ⟨0, _⟩ => fun i ↦ X i t | ⟨1, _⟩ => fun j ↦ Y j t | ⟨2, _⟩ => fun k ↦ Z k t
/-- Definitional expansion of `cp3Eval`. -/
theorem cp3Eval_def : cp3Eval X Y Z = ∑ t : Fin r, outerProd fun d ↦
    match d with
    | ⟨0, _⟩ => fun i ↦ X i t | ⟨1, _⟩ => fun j ↦ Y j t | ⟨2, _⟩ => fun k ↦ Z k t := rfl
/-- Coordinate evaluation of `cp3Eval`. -/
@[simp, grind =] theorem cp3Eval_apply (θ : (d : Fin 3) → Fin (![m, p, n] d)) :
    cp3Eval X Y Z θ = ∑ t : Fin r, X (θ 0) t * Y (θ 1) t * Z (θ 2) t := by
  simp only [cp3Eval_def, Finset.sum_apply, outerProd_apply, Fin.prod_univ_three]
/-- Every Kruskal tensor `cp3Eval X Y Z` realizes a length-`r` CP decomposition. -/
theorem isCPDecomp_cp3Eval : IsCPDecomp (cp3Eval X Y Z) r :=
  (isCPDecomp_iff_unweighted (by decide : 0 < 3)).mpr ⟨_, rfl⟩
/-- The CP rank of `cp3Eval X Y Z` is at most `r`. -/
theorem cpRank_cp3Eval_le : cpRank (cp3Eval X Y Z) ≤ r :=
  cpRank_le_of_isCPDecomp (isCPDecomp_cp3Eval X Y Z)
end CP3Factors

/-- An order-3 tensor admits a length-`r` CP decomposition iff it equals `cp3Eval X Y Z`. -/
theorem isCPDecomp_three_iff_exists_cp3Eval {A : ((d : Fin 3) → Fin (![m, p, n] d)) → R} :
    IsCPDecomp A r ↔ ∃ (X : Matrix (Fin m) (Fin r) R) (Y : Matrix (Fin p) (Fin r) R)
      (Z : Matrix (Fin n) (Fin r) R), A = cp3Eval X Y Z := by
  rw [isCPDecomp_iff_unweighted (by decide : 0 < 3)]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨Matrix.of (fun i t ↦ u t 0 i), Matrix.of (fun j t ↦ u t 1 j),
    Matrix.of (fun k t ↦ u t 2 k), hu.trans (Finset.sum_congr rfl fun t _ ↦
      congr_arg outerProd (funext fun d ↦ by fin_cases d <;> rfl))⟩,
    fun ⟨_, _, _, h⟩ ↦ ⟨_, h⟩⟩

/-- Lateral-slice joint diagonalization of `cp3Eval`: the `k`-th lateral slice equals
`X * diagonal (Y k) * Zᵀ`. -/
theorem lateralSlice3_cp3Eval (X : Matrix (Fin m) (Fin r) R)
    (Y : Matrix (Fin p) (Fin r) R) (Z : Matrix (Fin n) (Fin r) R) (k : Fin p) :
    lateralSlice3 (cp3Eval X Y Z) k = X * diagonal (Y k) * Zᵀ := by
  classical
  ext i j; rw [lateralSlice3_apply, cp3Eval_apply, Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply]
/-- Frontal-slice joint diagonalization of `cp3Eval`: the `k`-th frontal slice equals
`X * diagonal (Z k) * Yᵀ`. -/
theorem frontalSlice3_cp3Eval (X : Matrix (Fin m) (Fin r) R)
    (Y : Matrix (Fin p) (Fin r) R) (Z : Matrix (Fin n) (Fin r) R) (k : Fin n) :
    frontalSlice3 (cp3Eval X Y Z) k = X * diagonal (Z k) * Yᵀ := by
  classical
  ext i j; rw [frontalSlice3_apply, cp3Eval_apply, Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Horizontal-slice joint diagonalization of `cp3Eval`: the `i`-th horizontal slice equals
`Y * diagonal (X i) * Zᵀ`. -/
theorem horizontalSlice3_cp3Eval (X : Matrix (Fin m) (Fin r) R)
    (Y : Matrix (Fin p) (Fin r) R) (Z : Matrix (Fin n) (Fin r) R) (i : Fin m) :
    horizontalSlice3 (cp3Eval X Y Z) i = Y * diagonal (X i) * Zᵀ := by
  classical
  ext j k; rw [horizontalSlice3_apply, cp3Eval_apply, Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
end CP3

section Tucker3
variable {m p n r r₁ r₂ r₃ : ℕ}

/-- Bundled order-3 `Matrix.TuckerDecomp` `[G; U, V, W]` with core `G` and mode factors
`U`, `V`, `W`. -/
def tucker3Decomp {R : Type*} (G : ((d : Fin 3) → Fin (![r₁, r₂, r₃] d)) → R)
    (U : Matrix (Fin m) (Fin r₁) R) (V : Matrix (Fin p) (Fin r₂) R)
    (W : Matrix (Fin n) (Fin r₃) R) : TuckerDecomp 3 ![m, p, n] ![r₁, r₂, r₃] R :=
  ⟨G, fun d ↦ match d with | ⟨0, _⟩ => U | ⟨1, _⟩ => V | ⟨2, _⟩ => W⟩
/-- Definitional expansion of `tucker3Decomp`. -/
theorem tucker3Decomp_def {R : Type*} (G : ((d : Fin 3) → Fin (![r₁, r₂, r₃] d)) → R)
    (U : Matrix (Fin m) (Fin r₁) R) (V : Matrix (Fin p) (Fin r₂) R)
    (W : Matrix (Fin n) (Fin r₃) R) : tucker3Decomp G U V W =
      ⟨G, fun d ↦ match d with | ⟨0, _⟩ => U | ⟨1, _⟩ => V | ⟨2, _⟩ => W⟩ := rfl
/-- Core of `tucker3Decomp`. -/
@[simp, grind =] theorem tucker3Decomp_core {R : Type*}
    (G : ((d : Fin 3) → Fin (![r₁, r₂, r₃] d)) → R) (U : Matrix (Fin m) (Fin r₁) R)
    (V : Matrix (Fin p) (Fin r₂) R) (W : Matrix (Fin n) (Fin r₃) R) :
    (tucker3Decomp G U V W).core = G := rfl
/-- Mode-`0` factor of `tucker3Decomp`. -/
@[simp, grind =] theorem tucker3Decomp_factors_zero {R : Type*}
    (G : ((d : Fin 3) → Fin (![r₁, r₂, r₃] d)) → R) (U : Matrix (Fin m) (Fin r₁) R)
    (V : Matrix (Fin p) (Fin r₂) R) (W : Matrix (Fin n) (Fin r₃) R) :
    (tucker3Decomp G U V W).factors 0 = U := rfl
/-- Mode-`1` factor of `tucker3Decomp`. -/
@[simp, grind =] theorem tucker3Decomp_factors_one {R : Type*}
    (G : ((d : Fin 3) → Fin (![r₁, r₂, r₃] d)) → R) (U : Matrix (Fin m) (Fin r₁) R)
    (V : Matrix (Fin p) (Fin r₂) R) (W : Matrix (Fin n) (Fin r₃) R) :
    (tucker3Decomp G U V W).factors 1 = V := rfl
/-- Mode-`2` factor of `tucker3Decomp`. -/
@[simp, grind =] theorem tucker3Decomp_factors_two {R : Type*}
    (G : ((d : Fin 3) → Fin (![r₁, r₂, r₃] d)) → R) (U : Matrix (Fin m) (Fin r₁) R)
    (V : Matrix (Fin p) (Fin r₂) R) (W : Matrix (Fin n) (Fin r₃) R) :
    (tucker3Decomp G U V W).factors 2 = W := rfl

/-- Orthogonality characterization for `tucker3Decomp`. -/
theorem isOrthogonal_tucker3Decomp_iff {R : Type*} [Semiring R]
    {G : ((d : Fin 3) → Fin (![r₁, r₂, r₃] d)) → R} {U : Matrix (Fin m) (Fin r₁) R}
    {V : Matrix (Fin p) (Fin r₂) R} {W : Matrix (Fin n) (Fin r₃) R} :
    (tucker3Decomp G U V W).IsOrthogonal ↔
      U.IsOrthonormalCols ∧ V.IsOrthonormalCols ∧ W.IsOrthonormalCols := by
  rw [TuckerDecomp.isOrthogonal_iff]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨hU, hV, hW⟩ d ↦ by fin_cases d <;> assumption⟩

/-- The `r × r × r` superdiagonal identity core tensor, equal to `1` on the main diagonal
`i = j = k` and `0` elsewhere. -/
def idCore3 {R : Type*} [Zero R] [One R] (r : ℕ) : ((d : Fin 3) → Fin (![r, r, r] d)) → R :=
  fun θ ↦ if (θ 0).1 = (θ 1).1 ∧ (θ 1).1 = (θ 2).1 then 1 else 0
/-- Definitional expansion of `idCore3`. -/
theorem idCore3_def {R : Type*} [Zero R] [One R] (r : ℕ) :
    (idCore3 r : ((d : Fin 3) → Fin (![r, r, r] d)) → R) =
      fun θ ↦ if (θ 0).1 = (θ 1).1 ∧ (θ 1).1 = (θ 2).1 then 1 else 0 := rfl
/-- Coordinate evaluation of `idCore3`. -/
@[simp, grind =] theorem idCore3_apply {R : Type*} [Zero R] [One R] (r : ℕ)
    (θ : (d : Fin 3) → Fin (![r, r, r] d)) :
    (idCore3 r : ((d : Fin 3) → Fin (![r, r, r] d)) → R) θ =
      if (θ 0).1 = (θ 1).1 ∧ (θ 1).1 = (θ 2).1 then 1 else 0 := rfl

private lemma frontalSlice3_eq_lateralSlice3 {R : Type*}
    (G : ((d : Fin 3) → Fin (![r₁, r₂, r₃] d)) → R) (i : Fin r₁) (j : Fin r₂) (k : Fin r₃) :
    frontalSlice3 G k i j = lateralSlice3 G j i k :=
  congr_arg G (funext fun d ↦ by fin_cases d <;> rfl)

private lemma sum3_321 {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (f : α → β → γ → M) : (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ b, ∑ a, f a b c := by
  rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := Finset.univ (α := α))]
  rw [Finset.sum_comm]

section Tucker3Semiring
variable {R : Type*} [CommSemiring R]

section Tucker3EvalOps
variable (G : ((d : Fin 3) → Fin (![r₁, r₂, r₃] d)) → R)
  (U : Matrix (Fin m) (Fin r₁) R) (V : Matrix (Fin p) (Fin r₂) R) (W : Matrix (Fin n) (Fin r₃) R)

/-- Multilinear evaluation `[G; U, V, W]` of an order-3 Tucker decomposition over a commutative
semiring `R`. -/
def tucker3Eval : ((d : Fin 3) → Fin (![m, p, n] d)) → R := (tucker3Decomp G U V W).eval
/-- Definitional expansion of `tucker3Eval`. -/
theorem tucker3Eval_def : tucker3Eval G U V W = (tucker3Decomp G U V W).eval := rfl
/-- Coordinate evaluation of `tucker3Eval`. -/
@[simp, grind =] theorem tucker3Eval_apply (θ : (d : Fin 3) → Fin (![m, p, n] d)) :
    tucker3Eval G U V W θ = ∑ idx : (d : Fin 3) → Fin (![r₁, r₂, r₃] d),
      U (θ 0) (idx 0) * V (θ 1) (idx 1) * W (θ 2) (idx 2) * G idx := by
  rw [tucker3Eval_def, TuckerDecomp.eval_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Fin.prod_univ_three]; rfl

private lemma tucker3Eval_apply_sum (θ : (d : Fin 3) → Fin (![m, p, n] d)) :
    tucker3Eval G U V W θ = ∑ i : Fin r₁, ∑ j : Fin r₂, ∑ k : Fin r₃,
      U (θ 0) i * V (θ 1) j * W (θ 2) k * frontalSlice3 G k i j := by
  rw [tucker3Eval_apply]
  refine (Fintype.sum_equiv (fin3ProdEquiv r₁ r₂ r₃) _
    (fun x ↦ U (θ 0) x.1 * V (θ 1) x.2.1 * W (θ 2) x.2.2 * frontalSlice3 G x.2.2 x.1 x.2.1)
    (fun idx ↦ congr_arg _ (congr_arg G (funext fun d ↦ by fin_cases d <;> rfl)))).trans ?_
  simp [Fintype.sum_prod_type]

/-- Sequential mode-product representation `[G; U, V, W] = G ×₁ U ×₂ V ×₃ W` over a commutative
semiring `R`. -/
theorem tucker3Eval_eq_mode3Prod :
    tucker3Eval G U V W = mode3Prod3 W (mode3Prod2 V (mode3Prod1 U G)) := by
  ext θ; rw [tucker3Eval_apply_sum, sum3_321]
  simp only [mode3Prod3_apply, mode3Prod2_apply, mode3Prod1_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun i _ ↦ ?_
  refine (by ring : U (θ 0) i * V (θ 1) j * W (θ 2) k * frontalSlice3 G k i j =
    W (θ 2) k * (V (θ 1) j * (U (θ 0) i * frontalSlice3 G k i j))).trans ?_
  congr 3

/-- Triple rank-one outer-product expansion of `tucker3Eval` over a commutative semiring `R`. -/
theorem tucker3Eval_eq_sum_outerProd :
    tucker3Eval G U V W = ∑ i : Fin r₁, ∑ j : Fin r₂, ∑ k : Fin r₃,
      G (fun d ↦ match d with | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k) •
        outerProd (fun d ↦ match d with
          | ⟨0, _⟩ => fun a ↦ U a i | ⟨1, _⟩ => fun b ↦ V b j | ⟨2, _⟩ => fun c ↦ W c k) := by
  ext θ; rw [tucker3Eval_apply_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, outerProd_apply, Fin.prod_univ_three,
    frontalSlice3_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Mode-1 unfolding of `tucker3Eval`:
`[G; U, V, W]_{(1)} = U * G_{(1)} * (W^\top \otimes V^\top)`. -/
theorem mode1Unfold3_tucker3Eval :
    mode1Unfold3 (tucker3Eval G U V W) = U * mode1Unfold3 G * (Wᵀ ⊗ₖ Vᵀ) := by
  rw [Matrix.mul_assoc]; ext i ⟨k, j⟩; rw [mode1Unfold3_apply, tucker3Eval_apply_sum]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, transpose_apply,
    mode1Unfold3_def, of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k₃ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring

/-- Mode-2 unfolding of `tucker3Eval`:
`[G; U, V, W]_{(2)} = V * G_{(2)} * (W^\top \otimes U^\top)`. -/
theorem mode2Unfold3_tucker3Eval :
    mode2Unfold3 (tucker3Eval G U V W) = V * mode2Unfold3 G * (Wᵀ ⊗ₖ Uᵀ) := by
  rw [Matrix.mul_assoc]; ext j ⟨k, i⟩; rw [mode2Unfold3_apply, tucker3Eval_apply_sum]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, transpose_apply,
    mode2Unfold3_def, of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k₃ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦ by ring

/-- Mode-3 unfolding of `tucker3Eval`:
`[G; U, V, W]_{(3)} = W * G_{(3)} * (V^\top \otimes U^\top)`. -/
theorem mode3Unfold3_tucker3Eval :
    mode3Unfold3 (tucker3Eval G U V W) = W * mode3Unfold3 G * (Vᵀ ⊗ₖ Uᵀ) := by
  rw [Matrix.mul_assoc]; ext k ⟨j, i⟩; rw [mode3Unfold3_apply, tucker3Eval_apply_sum, sum3_321]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, transpose_apply,
    mode3Unfold3_def, of_apply, Finset.mul_sum, frontalSlice3_eq_lateralSlice3]
  exact Finset.sum_congr rfl fun k₃ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
    Finset.sum_congr rfl fun i₁ _ ↦ by ring

/-- Lateral-slice expansion of `tucker3Eval`: the `k`-th lateral slice equals
`U * (∑ j, V k j • lateralSlice3 G j) * Wᵀ`. -/
theorem lateralSlice3_tucker3Eval (k : Fin p) :
    lateralSlice3 (tucker3Eval G U V W) k =
      U * (∑ j : Fin r₂, V k j • lateralSlice3 G j) * Wᵀ := by
  rw [Matrix.mul_assoc]; ext a b; rw [lateralSlice3_apply, tucker3Eval_apply_sum]
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, transpose_apply,
    Finset.mul_sum, Finset.sum_mul, frontalSlice3_eq_lateralSlice3]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k₃ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring
end Tucker3EvalOps

/-- Evaluating `tucker3Eval` on the superdiagonal identity core `idCore3 r` recovers
`cp3Eval X Y Z`. -/
@[simp, grind =] theorem tucker3Eval_idCore3 (X : Matrix (Fin m) (Fin r) R)
    (Y : Matrix (Fin p) (Fin r) R) (Z : Matrix (Fin n) (Fin r) R) :
    tucker3Eval (idCore3 r) X Y Z = cp3Eval X Y Z := by
  ext θ; rw [tucker3Eval_apply, cp3Eval_apply]
  let diag : Fin r → (d : Fin 3) → Fin (![r, r, r] d) :=
    fun t d ↦ match d with | ⟨0, _⟩ => t | ⟨1, _⟩ => t | ⟨2, _⟩ => t
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image diag))]
  · rw [Finset.sum_image fun a _ b _ h ↦ congr_fun h 0]
    exact Finset.sum_congr rfl fun t _ ↦ by simp [diag]
  · intro idx _ hnot
    have hne : ¬ ((idx 0).1 = (idx 1).1 ∧ (idx 1).1 = (idx 2).1) := fun ⟨h01, h12⟩ ↦
      hnot (Finset.mem_image.mpr ⟨idx 0, Finset.mem_univ _, funext fun d ↦ by
        fin_cases d <;> simp [diag] <;> omega⟩)
    simp [idCore3_apply, hne]

/-- Order-3 Tucker core contraction `X ×₁ U^\top ×₂ V^\top ×₃ W^\top` over a commutative
semiring `R`. -/
def tucker3Core (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R)
    (U : Matrix (Fin m) (Fin r₁) R) (V : Matrix (Fin p) (Fin r₂) R)
    (W : Matrix (Fin n) (Fin r₃) R) : ((d : Fin 3) → Fin (![r₁, r₂, r₃] d)) → R :=
  tucker3Eval X Uᵀ Vᵀ Wᵀ
/-- Definitional expansion of `tucker3Core`. -/
theorem tucker3Core_def (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R)
    (U : Matrix (Fin m) (Fin r₁) R) (V : Matrix (Fin p) (Fin r₂) R)
    (W : Matrix (Fin n) (Fin r₃) R) : tucker3Core X U V W = tucker3Eval X Uᵀ Vᵀ Wᵀ := rfl
/-- Coordinate evaluation of `tucker3Core`. -/
@[simp, grind =] theorem tucker3Core_apply (X : ((d : Fin 3) → Fin (![m, p, n] d)) → R)
    (U : Matrix (Fin m) (Fin r₁) R) (V : Matrix (Fin p) (Fin r₂) R)
    (W : Matrix (Fin n) (Fin r₃) R) (idx : (d : Fin 3) → Fin (![r₁, r₂, r₃] d)) :
    tucker3Core X U V W idx = ∑ θ : (d : Fin 3) → Fin (![m, p, n] d),
      U (θ 0) (idx 0) * V (θ 1) (idx 1) * W (θ 2) (idx 2) * X θ :=
  tucker3Eval_apply X Uᵀ Vᵀ Wᵀ idx

/-- Exact Tucker core recovery when `U`, `V`, and `W` have orthonormal columns. -/
theorem tucker3Core_tucker3Eval_of_isOrthonormalCols
    {U : Matrix (Fin m) (Fin r₁) R} {V : Matrix (Fin p) (Fin r₂) R}
    {W : Matrix (Fin n) (Fin r₃) R}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (hW : W.IsOrthonormalCols)
    (G : ((d : Fin 3) → Fin (![r₁, r₂, r₃] d)) → R) :
    tucker3Core (tucker3Eval G U V W) U V W = G := by
  rw [tucker3Core_def, tucker3Eval_def, tucker3Eval_def, TuckerDecomp.eval_def,
    TuckerDecomp.eval_def]
  change multilinearContract (tucker3Decomp _ Uᵀ Vᵀ Wᵀ).factors
    (multilinearContract (tucker3Decomp G U V W).factors G) = G
  rw [multilinearContract_multilinearContract]
  convert multilinearContract_one G using 2
  funext k; fin_cases k
  · exact isOrthonormalCols_iff.mp hU
  · exact isOrthonormalCols_iff.mp hV
  · exact isOrthonormalCols_iff.mp hW
end Tucker3Semiring

/-- Frobenius-norm preservation of real order-3 Tucker evaluation when `U`, `V`, and `W` have
orthonormal columns. -/
theorem frobeniusNorm_tucker3Eval_of_isOrthonormalCols
    (G : ((d : Fin 3) → Fin (![r₁, r₂, r₃] d)) → ℝ)
    {U : Matrix (Fin m) (Fin r₁) ℝ} {V : Matrix (Fin p) (Fin r₂) ℝ}
    {W : Matrix (Fin n) (Fin r₃) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (hW : W.IsOrthonormalCols) :
    frobeniusNorm (tucker3Eval G U V W) = frobeniusNorm G :=
  (tucker3Decomp G U V W).frobeniusNorm_eval_eq_frobeniusNorm_core
    (isOrthogonal_tucker3Decomp_iff.mpr ⟨hU, hV, hW⟩)
end Tucker3

end CP3AndTucker3

/-! ### 3. Block-matrix synthesis, structured patterns (Examples 3.1–3.3), and Lemma 3.1 -/

section BlockStructuredMappings

section StructWeightedAndInheritance

/-- Weighted block synthesis `∑ k, normIndicator (S k) ⊗ₖ (√|S k| • A_blk k)` mapping support sets
`S` and blocks `A_blk` to an `(ℓ * m) × (q * n)` real block matrix. -/
noncomputable def structWeighted {p ℓ q m n : ℕ} (S : Fin p → Finset (Fin ℓ × Fin q))
    (A_blk : Fin p → Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin ℓ × Fin m) (Fin q × Fin n) ℝ :=
  patternKronSum (fun k ↦ normIndicator (S k)) (fun k ↦ Real.sqrt ((S k).card : ℝ) • A_blk k)
/-- Definitional expansion of `structWeighted`. -/
theorem structWeighted_def {p ℓ q m n : ℕ} (S : Fin p → Finset (Fin ℓ × Fin q))
    (A_blk : Fin p → Matrix (Fin m) (Fin n) ℝ) : structWeighted S A_blk =
      patternKronSum (fun k ↦ normIndicator (S k))
        (fun k ↦ Real.sqrt ((S k).card : ℝ) • A_blk k) := rfl
/-- Entrywise evaluation of `structWeighted` via indicator cancellation of `\sqrt{|S_k|}`. -/
@[simp, grind =] theorem structWeighted_apply {p ℓ q m n : ℕ}
    (S : Fin p → Finset (Fin ℓ × Fin q)) (A_blk : Fin p → Matrix (Fin m) (Fin n) ℝ)
    (iu : Fin ℓ × Fin m) (jv : Fin q × Fin n) : structWeighted S A_blk iu jv =
      ∑ k : Fin p, if (iu.1, jv.1) ∈ S k then A_blk k iu.2 jv.2 else 0 := by
  rw [structWeighted_def, patternKronSum_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcancel : normIndicator (S k) iu.1 jv.1 *
      (Real.sqrt ((S k).card : ℝ) • A_blk k) iu.2 jv.2 =
        (Real.sqrt ((S k).card : ℝ) • normIndicator (S k)) iu.1 jv.1 * A_blk k iu.2 jv.2 := by
    simp only [Matrix.smul_apply, smul_eq_mul]; ring
  rw [hcancel, smul_sqrt_card_normIndicator_apply]; split_ifs <;> simp

/-- Exact block-matrix decomposition: if `S` has pairwise disjoint supports and `A` equals
`A_blk k` on every block `(i, j) ∈ S k` and `0` outside `⋃ k, S k`, then
`structWeighted S A_blk = A`. -/
theorem structWeighted_eq_of_blocks {p ℓ q m n : ℕ} {S : Fin p → Finset (Fin ℓ × Fin q)}
    (hdisj : Pairwise (Function.onFun Disjoint S))
    {A : Matrix (Fin ℓ × Fin m) (Fin q × Fin n) ℝ} {A_blk : Fin p → Matrix (Fin m) (Fin n) ℝ}
    (hblk : ∀ k, ∀ ij ∈ S k, ∀ u v, A (ij.1, u) (ij.2, v) = A_blk k u v)
    (hzero : ∀ ij, (∀ k, ij ∉ S k) → ∀ u v, A (ij.1, u) (ij.2, v) = 0) :
    structWeighted S A_blk = A := by
  ext ⟨i, u⟩ ⟨j, v⟩; rw [structWeighted_apply]
  by_cases hex : ∃ k : Fin p, (i, j) ∈ S k
  · obtain ⟨k₀, hk₀⟩ := hex; rw [Finset.sum_eq_single k₀]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk₀ h, hblk k₀ (i, j) hk₀ u v]
    · intro k _ hne; simp [Finset.disjoint_left.mp (hdisj hne.symm) hk₀]
    · exact fun h ↦ absurd (Finset.mem_univ k₀) h
  · push Not at hex; rw [Finset.sum_eq_zero fun k _ ↦ by simp [hex k], hzero (i, j) hex u v]

/-- For a Frobenius-orthonormal pattern family `E` and any `j ≠ k`, the Kronecker terms
`E j ⊗ₖ K` and `E k ⊗ₖ L` are trace-orthogonal: `((E j ⊗ₖ K)ᵀ * (E k ⊗ₖ L)).trace = 0`. -/
theorem isFrobOrthonormal_trace_transpose_kronecker_mul_eq_zero
    {κ ι₁ ι₂ μ₁ μ₂ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype μ₁] [Fintype μ₂]
    {E : κ → Matrix ι₁ ι₂ ℝ} (hE : IsFrobOrthonormal E) {j k : κ} (hjk : j ≠ k)
    (K L : Matrix μ₁ μ₂ ℝ) : ((E j ⊗ₖ K)ᵀ * (E k ⊗ₖ L)).trace = 0 :=
  Matrix.trace_transpose_kronecker_mul_eq_zero (hE.trace_transpose_mul_eq_zero hjk) K L

/-- Banded structure inheritance for `Matrix.patternScalarSum` (`\mathrm{struct}`). -/
theorem isBanded_patternScalarSum {κ R : Type*} [CommSemiring R] [Fintype κ] {n l u : ℕ}
    {E : κ → Matrix (Fin n) (Fin n) R} (hE : ∀ k, (E k).IsBanded l u) (v : κ → R) :
    (Matrix.patternScalarSum E v).IsBanded l u := by
  rw [isBanded_def]; intro i j hgt; rw [patternScalarSum_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [(isBanded_def (E k) l u).mp (hE k) i j hgt, mul_zero]
/-- Toeplitz structure inheritance for `Matrix.patternScalarSum` (`\mathrm{struct}`). -/
theorem isToeplitz_patternScalarSum {κ R : Type*} [CommSemiring R] [Fintype κ] {n : ℕ}
    {E : κ → Matrix (Fin n) (Fin n) R} (hE : ∀ k, (E k).IsToeplitz) (v : κ → R) :
    (Matrix.patternScalarSum E v).IsToeplitz := by
  rw [isToeplitz_def]; intro i₁ j₁ i₂ j₂ hdiag; simp only [patternScalarSum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [(isToeplitz_def (E k)).mp (hE k) i₁ j₁ i₂ j₂ hdiag]
end StructWeightedAndInheritance

section ExamplesPatterns

/-- Block-diagonal pattern matrix `E_k = Matrix.single k k 1` of size `p × p`. -/
def blockDiagPattern (p : ℕ) (k : Fin p) : Matrix (Fin p) (Fin p) ℝ := Matrix.single k k 1
/-- Definitional expansion of `blockDiagPattern`. -/
theorem blockDiagPattern_def (p : ℕ) (k : Fin p) :
    blockDiagPattern p k = Matrix.single k k 1 := rfl
/-- Entrywise evaluation of `blockDiagPattern`. -/
@[simp, grind =] theorem blockDiagPattern_apply (p : ℕ) (k i j : Fin p) :
    blockDiagPattern p k i j = if k = i ∧ k = j then 1 else 0 := Matrix.single_apply k k 1 i j
/-- `blockDiagPattern p k` coincides with `Matrix.normIndicator {(k, k)}`. -/
theorem blockDiagPattern_eq_normIndicator (p : ℕ) (k : Fin p) :
    blockDiagPattern p k = normIndicator {(k, k)} := by
  ext i j; rw [blockDiagPattern_apply, normIndicator_apply]; simp [eq_comm]
/-- `blockDiagPattern p` is Frobenius-orthonormal for all `p : ℕ`. -/
theorem isFrobOrthonormal_blockDiagPattern (p : ℕ) : IsFrobOrthonormal (blockDiagPattern p) := by
  rw [show blockDiagPattern p = fun k ↦ normIndicator ({(k, k)} : Finset (Fin p × Fin p)) from
    funext (blockDiagPattern_eq_normIndicator p)]
  exact isFrobOrthonormal_normIndicator (fun _ ↦ Finset.singleton_nonempty _)
    (fun _ _ hjk ↦ Finset.disjoint_singleton.mpr fun h ↦ hjk (Prod.mk.inj h).1)
/-- Entrywise block-diagonal Kronecker synthesis evaluation for `blockDiagPattern p`. -/
@[grind =] theorem patternKronSum_blockDiagPattern_apply {p m n : ℕ}
    (A_blk : Fin p → Matrix (Fin m) (Fin n) ℝ) (iu : Fin p × Fin m) (jv : Fin p × Fin n) :
    patternKronSum (blockDiagPattern p) A_blk iu jv =
      if iu.1 = jv.1 then A_blk iu.1 iu.2 jv.2 else 0 := by
  rw [patternKronSum_apply]; by_cases hij : iu.1 = jv.1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h, Finset.sum_eq_single iu.1]
    · simp [hij]
    · intro k _ hne; simp [hne]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]; exact Finset.sum_eq_zero fun k _ ↦ by
      simp [show ¬ (k = iu.1 ∧ k = jv.1) from fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)]

private def toeplitzDiagPairs (ℓ : ℕ) (s : ℤ) : Finset (Fin ℓ × Fin ℓ) :=
  Finset.univ.filter fun ij : Fin ℓ × Fin ℓ ↦ (ij.2 : ℤ) - (ij.1 : ℤ) = s

private lemma mem_toeplitzDiagPairs_iff {ℓ : ℕ} {s : ℤ} {ij : Fin ℓ × Fin ℓ} :
    ij ∈ toeplitzDiagPairs ℓ s ↔ (ij.2 : ℤ) - (ij.1 : ℤ) = s := by simp [toeplitzDiagPairs]

private lemma card_toeplitzDiagPairs_nonneg {ℓ d : ℕ} (hd : d ≤ ℓ) :
    (toeplitzDiagPairs ℓ (d : ℤ)).card = ℓ - d := by
  let f : Fin (ℓ - d) → Fin ℓ × Fin ℓ := fun i ↦ (⟨i.1, by omega⟩, ⟨i.1 + d, by omega⟩)
  have himg : Finset.univ.image f = toeplitzDiagPairs ℓ (d : ℤ) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_toeplitzDiagPairs_iff, f]
    refine ⟨fun ⟨a, h⟩ ↦ ?_, fun hij ↦ ⟨⟨i.1, by omega⟩, Prod.ext rfl (Fin.ext ?_)⟩⟩
    · have := Fin.mk.inj (Prod.mk.inj h).1; have := Fin.mk.inj (Prod.mk.inj h).2; omega
    · dsimp only; omega
  rw [← himg, Finset.card_image_of_injective _ fun a b h ↦
    Fin.ext (Fin.mk.inj (Prod.mk.inj h).1), Finset.card_univ, Fintype.card_fin]

private lemma card_toeplitzDiagPairs_neg {ℓ d : ℕ} (hd : d ≤ ℓ) :
    (toeplitzDiagPairs ℓ (-(d : ℤ))).card = ℓ - d := by
  have himg : (toeplitzDiagPairs ℓ (d : ℤ)).image Prod.swap = toeplitzDiagPairs ℓ (-(d : ℤ)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_image, mem_toeplitzDiagPairs_iff, Prod.exists, Prod.swap_prod_mk]
    exact ⟨fun ⟨_, _, hab, h⟩ ↦ by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; omega,
      fun h ↦ ⟨j, i, by omega, rfl⟩⟩
  rw [← himg, Finset.card_image_of_injective _ Prod.swap_injective,
    card_toeplitzDiagPairs_nonneg hd]

/-- Active index pairs `|(j : ℤ) - (i : ℤ)| ≤ b` in an `ℓ × ℓ` block-banded matrix with
bandwidth `b`. -/
def bandedBlockPairs (ℓ b : ℕ) : Finset (Fin ℓ × Fin ℓ) :=
  Finset.univ.filter fun ij : Fin ℓ × Fin ℓ ↦ |(ij.2 : ℤ) - (ij.1 : ℤ)| ≤ (b : ℤ)
/-- Definitional expansion of `bandedBlockPairs`. -/
theorem bandedBlockPairs_def (ℓ b : ℕ) : bandedBlockPairs ℓ b =
    Finset.univ.filter fun ij : Fin ℓ × Fin ℓ ↦ |(ij.2 : ℤ) - (ij.1 : ℤ)| ≤ (b : ℤ) := rfl
/-- Membership characterization for `bandedBlockPairs`. -/
@[simp, grind =] theorem mem_bandedBlockPairs_iff {ℓ b : ℕ} {ij : Fin ℓ × Fin ℓ} :
    ij ∈ bandedBlockPairs ℓ b ↔ |(ij.2 : ℤ) - (ij.1 : ℤ)| ≤ (b : ℤ) := by
  simp [bandedBlockPairs_def]

/-- Upper-triangular active index pairs `i ≤ j` and `j - i ≤ b` for symmetric `ℓ × ℓ`
block-banded matrices with bandwidth `b`. -/
def symmBandedBlockPairs (ℓ b : ℕ) : Finset (Fin ℓ × Fin ℓ) :=
  Finset.univ.filter fun ij : Fin ℓ × Fin ℓ ↦ ij.1 ≤ ij.2 ∧ (ij.2 : ℕ) - (ij.1 : ℕ) ≤ b
/-- Definitional expansion of `symmBandedBlockPairs`. -/
theorem symmBandedBlockPairs_def (ℓ b : ℕ) : symmBandedBlockPairs ℓ b =
    Finset.univ.filter fun ij : Fin ℓ × Fin ℓ ↦ ij.1 ≤ ij.2 ∧ (ij.2 : ℕ) - (ij.1 : ℕ) ≤ b := rfl
/-- Membership characterization for `symmBandedBlockPairs`. -/
@[simp, grind =] theorem mem_symmBandedBlockPairs_iff {ℓ b : ℕ} {ij : Fin ℓ × Fin ℓ} :
    ij ∈ symmBandedBlockPairs ℓ b ↔ ij.1 ≤ ij.2 ∧ (ij.2 : ℕ) - (ij.1 : ℕ) ≤ b := by
  simp [symmBandedBlockPairs_def]

private lemma card_symmBandedBlockPairs_le {ℓ b : ℕ} (hb : b ≤ ℓ) :
    (symmBandedBlockPairs ℓ b).card = ℓ * (b + 1) - b * (b + 1) / 2 := by
  induction b with
  | zero =>
    have h0 : symmBandedBlockPairs ℓ 0 = toeplitzDiagPairs ℓ (0 : ℕ) := by
      ext ⟨i, j⟩; simp [mem_toeplitzDiagPairs_iff]; omega
    rw [h0, card_toeplitzDiagPairs_nonneg (Nat.zero_le ℓ)]; simp
  | succ b ih =>
    have hunion : symmBandedBlockPairs ℓ (b + 1) =
        symmBandedBlockPairs ℓ b ∪ toeplitzDiagPairs ℓ ((b + 1 : ℕ) : ℤ) := by
      ext ⟨i, j⟩; simp [mem_toeplitzDiagPairs_iff]; omega
    have hdisj : Disjoint (symmBandedBlockPairs ℓ b) (toeplitzDiagPairs ℓ ((b + 1 : ℕ) : ℤ)) :=
      Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 ↦ by
        simp [mem_toeplitzDiagPairs_iff] at h1 h2; omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, ih (Nat.le_of_succ_le hb),
      card_toeplitzDiagPairs_nonneg hb]
    have hdiv : (b + 1) * (b + 1 + 1) / 2 = b * (b + 1) / 2 + (b + 1) := by
      rw [show (b + 1) * (b + 1 + 1) = b * (b + 1) + 2 * (b + 1) by ring,
        Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    have hle : b * (b + 1) / 2 ≤ ℓ * (b + 1) :=
      (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_right (b + 1) (Nat.le_of_succ_le hb))
    have hmul : ℓ * (b + 1 + 1) = ℓ * (b + 1) + ℓ := Nat.mul_succ ℓ (b + 1)
    omega

private lemma card_bandedBlockPairs_le {ℓ b : ℕ} (hb : b ≤ ℓ) :
    (bandedBlockPairs ℓ b).card = ℓ * (2 * b + 1) - b * (b + 1) := by
  induction b with
  | zero =>
    have h0 : bandedBlockPairs ℓ 0 = toeplitzDiagPairs ℓ (0 : ℕ) := by
      ext ⟨i, j⟩; simp [abs_le, mem_toeplitzDiagPairs_iff]; omega
    rw [h0, card_toeplitzDiagPairs_nonneg (Nat.zero_le ℓ)]; simp
  | succ b ih =>
    let P := toeplitzDiagPairs ℓ ((b + 1 : ℕ) : ℤ)
    let N := toeplitzDiagPairs ℓ (-((b + 1 : ℕ) : ℤ))
    have hunion : bandedBlockPairs ℓ (b + 1) = bandedBlockPairs ℓ b ∪ (P ∪ N) := by
      ext ⟨i, j⟩; simp [P, N, abs_le, mem_toeplitzDiagPairs_iff]; omega
    have hdisj₁ : Disjoint (bandedBlockPairs ℓ b) (P ∪ N) :=
      Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 ↦ by
        simp [P, N, abs_le, mem_toeplitzDiagPairs_iff] at h1 h2; omega
    have hdisj₂ : Disjoint P N :=
      Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 ↦ by
        simp [P, N, mem_toeplitzDiagPairs_iff] at h1 h2; omega
    rw [hunion, Finset.card_union_of_disjoint hdisj₁, Finset.card_union_of_disjoint hdisj₂,
      ih (Nat.le_of_succ_le hb), card_toeplitzDiagPairs_nonneg hb, card_toeplitzDiagPairs_neg hb]
    have hle : b * (b + 1) ≤ ℓ * (2 * b + 1) := by nlinarith [Nat.le_of_succ_le hb]
    have hm1 : ℓ * (2 * (b + 1) + 1) = ℓ * (2 * b + 1) + 2 * ℓ := by ring
    have hm2 : (b + 1) * (b + 1 + 1) = b * (b + 1) + 2 * (b + 1) := by ring
    omega

/-- Cardinality of `symmBandedBlockPairs ℓ b` for `b < ℓ`:
`ℓ * (b + 1) - b * (b + 1) / 2`. -/
theorem card_symmBandedBlockPairs {ℓ b : ℕ} (hb : b < ℓ) :
    (symmBandedBlockPairs ℓ b).card = ℓ * (b + 1) - b * (b + 1) / 2 :=
  card_symmBandedBlockPairs_le (Nat.le_of_lt hb)
/-- Cardinality of `bandedBlockPairs ℓ b` for `b < ℓ`: `ℓ * (2 * b + 1) - b * (b + 1)`. -/
theorem card_bandedBlockPairs {ℓ b : ℕ} (hb : b < ℓ) :
    (bandedBlockPairs ℓ b).card = ℓ * (2 * b + 1) - b * (b + 1) :=
  card_bandedBlockPairs_le (Nat.le_of_lt hb)
/-- Cardinality of `bandedBlockPairs ℓ 1` for `1 ≤ ℓ`: `3 * ℓ - 2`. -/
theorem card_bandedBlockPairs_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (bandedBlockPairs ℓ 1).card = 3 * ℓ - 2 := by rw [card_bandedBlockPairs_le hℓ]; omega
/-- Cardinality of `symmBandedBlockPairs ℓ 1` for `1 ≤ ℓ`: `2 * ℓ - 1`. -/
theorem card_symmBandedBlockPairs_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (symmBandedBlockPairs ℓ 1).card = 2 * ℓ - 1 := by rw [card_symmBandedBlockPairs_le hℓ]; omega

/-- Block-tridiagonal orthonormal pattern family indexing single active entries in
`bandedBlockPairs ℓ 1`. -/
noncomputable def tridiagPattern (ℓ : ℕ) (k : Fin (bandedBlockPairs ℓ 1).card) :
    Matrix (Fin ℓ) (Fin ℓ) ℝ := normIndicator {((bandedBlockPairs ℓ 1).equivFin.symm k).1}
/-- Definitional expansion of `tridiagPattern`. -/
theorem tridiagPattern_def (ℓ : ℕ) (k : Fin (bandedBlockPairs ℓ 1).card) :
    tridiagPattern ℓ k = normIndicator {((bandedBlockPairs ℓ 1).equivFin.symm k).1} := rfl
/-- Entrywise evaluation of `tridiagPattern`. -/
@[simp, grind =] theorem tridiagPattern_apply (ℓ : ℕ) (k : Fin (bandedBlockPairs ℓ 1).card)
    (i j : Fin ℓ) : tridiagPattern ℓ k i j =
      if (i, j) = ((bandedBlockPairs ℓ 1).equivFin.symm k).1 then 1 else 0 := by
  rw [tridiagPattern_def, normIndicator_apply]; simp
/-- `tridiagPattern ℓ` is Frobenius-orthonormal for all `ℓ : ℕ`. -/
theorem isFrobOrthonormal_tridiagPattern (ℓ : ℕ) : IsFrobOrthonormal (tridiagPattern ℓ) :=
  isFrobOrthonormal_normIndicator (fun _ ↦ Finset.singleton_nonempty _) fun _ _ hjk ↦
    Finset.disjoint_singleton.mpr fun h ↦
      hjk ((bandedBlockPairs ℓ 1).equivFin.symm.injective (Subtype.ext h))
/-- Every matrix in `tridiagPattern ℓ` is tridiagonal (`Matrix.IsBanded 1 1`). -/
theorem isBanded_tridiagPattern (ℓ : ℕ) (k : Fin (bandedBlockPairs ℓ 1).card) :
    (tridiagPattern ℓ k).IsBanded 1 1 := by
  rw [isBanded_def]; intro i j hgt; rw [tridiagPattern_apply, ite_eq_right_iff]; intro heq
  have hmem := ((bandedBlockPairs ℓ 1).equivFin.symm k).2
  rw [← heq] at hmem; simp only [mem_bandedBlockPairs_iff, abs_le] at hmem; omega

private def toeplitzOffset (ℓ : ℕ) (k : Fin (2 * ℓ - 1)) : ℤ :=
  if k.1 = 0 then 0 else if k.1 < ℓ then -(k.1 : ℤ) else ((k.1 - (ℓ - 1) : ℕ) : ℤ)

/-- Frobenius-orthonormal Toeplitz shift pattern family on `Fin (2 * ℓ - 1)` consisting of the
normalized identity (`k = 0`), lower-shift powers (`1 ≤ k < ℓ`), and upper-shift powers
(`ℓ ≤ k < 2 * ℓ - 1`). -/
noncomputable def toeplitzPattern (ℓ : ℕ) (k : Fin (2 * ℓ - 1)) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  if k.1 = 0 then (Real.sqrt (ℓ : ℝ))⁻¹ • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)
  else if k.1 < ℓ then (Real.sqrt ((ℓ - k.1 : ℕ) : ℝ))⁻¹ •
    ((TauCeti.superdiagonalShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℝ) ^ k.1)ᵀ
  else let d := k.1 - (ℓ - 1)
    (Real.sqrt ((ℓ - d : ℕ) : ℝ))⁻¹ • (TauCeti.superdiagonalShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℝ) ^ d
/-- Definitional expansion of `toeplitzPattern`. -/
theorem toeplitzPattern_def (ℓ : ℕ) (k : Fin (2 * ℓ - 1)) : toeplitzPattern ℓ k =
    if k.1 = 0 then (Real.sqrt (ℓ : ℝ))⁻¹ • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    else if k.1 < ℓ then (Real.sqrt ((ℓ - k.1 : ℕ) : ℝ))⁻¹ •
      ((TauCeti.superdiagonalShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℝ) ^ k.1)ᵀ
    else let d := k.1 - (ℓ - 1)
      (Real.sqrt ((ℓ - d : ℕ) : ℝ))⁻¹ •
        (TauCeti.superdiagonalShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℝ) ^ d := rfl
/-- Entrywise evaluation of `toeplitzPattern`. -/
@[simp, grind =] theorem toeplitzPattern_apply (ℓ : ℕ) (k : Fin (2 * ℓ - 1)) (i j : Fin ℓ) :
    toeplitzPattern ℓ k i j =
      if k.1 = 0 then (if i = j then (Real.sqrt (ℓ : ℝ))⁻¹ else 0)
      else if k.1 < ℓ then
        (if (j : ℕ) + k.1 = (i : ℕ) then (Real.sqrt ((ℓ - k.1 : ℕ) : ℝ))⁻¹ else 0)
      else
        (if (i : ℕ) + (k.1 - (ℓ - 1)) = (j : ℕ) then
          (Real.sqrt ((ℓ - (k.1 - (ℓ - 1)) : ℕ) : ℝ))⁻¹ else 0) := by
  rw [toeplitzPattern_def]
  by_cases hk0 : k.1 = 0
  · simp only [hk0, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one,
      mul_zero]
  · by_cases hklt : k.1 < ℓ <;>
      simp only [hk0, hklt, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, transpose_apply,
        PaperLib.Matrix.superdiagonalShift_pow_apply, mul_ite, mul_one, mul_zero]

private lemma toeplitzPattern_eq_normIndicator (ℓ : ℕ) (k : Fin (2 * ℓ - 1)) :
    toeplitzPattern ℓ k = normIndicator (toeplitzDiagPairs ℓ (toeplitzOffset ℓ k)) := by
  ext i j; rw [toeplitzPattern_apply, toeplitzOffset]
  by_cases hk0 : k.1 = 0
  · simp only [hk0, ↓reduceIte, normIndicator_apply, mem_toeplitzDiagPairs_iff]
    rw [show (toeplitzDiagPairs ℓ 0).card = ℓ by
      simpa using card_toeplitzDiagPairs_nonneg (Nat.zero_le ℓ)]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, show (j : ℤ) - (i : ℤ) ≠ 0 from fun h ↦ hij (Fin.ext (by omega))]
  · by_cases hklt : k.1 < ℓ
    · simp only [hk0, hklt, ↓reduceIte, normIndicator_apply, mem_toeplitzDiagPairs_iff,
        card_toeplitzDiagPairs_neg (Nat.le_of_lt hklt)]
      by_cases hij : (j : ℕ) + k.1 = (i : ℕ) <;>
        simp [hij, show ((j : ℤ) - (i : ℤ) = -(k.1 : ℤ)) ↔ (j : ℕ) + k.1 = (i : ℕ) by omega]
    · have hd_le : k.1 - (ℓ - 1) ≤ ℓ := by have := k.2; omega
      simp only [hk0, hklt, ↓reduceIte, normIndicator_apply, mem_toeplitzDiagPairs_iff,
        card_toeplitzDiagPairs_nonneg hd_le]
      by_cases hij : (i : ℕ) + (k.1 - (ℓ - 1)) = (j : ℕ) <;>
        simp [hij, show ((j : ℤ) - (i : ℤ) = ((k.1 - (ℓ - 1) : ℕ) : ℤ)) ↔
          (i : ℕ) + (k.1 - (ℓ - 1)) = (j : ℕ) by omega]

/-- `toeplitzPattern ℓ` is Frobenius-orthonormal for all `ℓ : ℕ`. -/
theorem isFrobOrthonormal_toeplitzPattern (ℓ : ℕ) : IsFrobOrthonormal (toeplitzPattern ℓ) := by
  rw [show toeplitzPattern ℓ = fun k ↦ normIndicator (toeplitzDiagPairs ℓ (toeplitzOffset ℓ k))
    from funext (toeplitzPattern_eq_normIndicator ℓ)]
  refine isFrobOrthonormal_normIndicator (fun k ↦ ?_) (fun j k hjk ↦ ?_)
  · rw [← Finset.card_pos, toeplitzOffset]; split_ifs with hk0 hklt
    · have hcard := card_toeplitzDiagPairs_nonneg (Nat.zero_le ℓ)
      simp only [Nat.cast_zero] at hcard; have := k.2; omega
    · rw [card_toeplitzDiagPairs_neg (Nat.le_of_lt hklt)]; omega
    · have hd : k.1 - (ℓ - 1) < ℓ := by have := k.2; omega
      rw [card_toeplitzDiagPairs_nonneg (Nat.le_of_lt hd)]; omega
  · refine Finset.disjoint_left.mpr fun ij h1 h2 ↦ hjk (Fin.ext ?_)
    rw [mem_toeplitzDiagPairs_iff] at h1 h2
    have hoff := h1.symm.trans h2; simp only [toeplitzOffset] at hoff
    have := j.2; have := k.2; split_ifs at hoff <;> omega

/-- Every matrix in `toeplitzPattern ℓ` is Toeplitz. -/
theorem isToeplitz_toeplitzPattern (ℓ : ℕ) (k : Fin (2 * ℓ - 1)) :
    (toeplitzPattern ℓ k).IsToeplitz := by
  rw [toeplitzPattern_eq_normIndicator, isToeplitz_def]; intro i₁ j₁ i₂ j₂ hdiag
  simp only [normIndicator_apply, mem_toeplitzDiagPairs_iff]
  simp [show ((j₁ : ℤ) - (i₁ : ℤ) = toeplitzOffset ℓ k) ↔
    ((j₂ : ℤ) - (i₂ : ℤ) = toeplitzOffset ℓ k) by omega]

private def symmToeplitzDiagPairs (ℓ : ℕ) (k : Fin ℓ) : Finset (Fin ℓ × Fin ℓ) :=
  Finset.univ.filter fun ij : Fin ℓ × Fin ℓ ↦ |(ij.2 : ℤ) - (ij.1 : ℤ)| = (k.1 : ℤ)

private lemma mem_symmToeplitzDiagPairs_iff {ℓ : ℕ} {k : Fin ℓ} {ij : Fin ℓ × Fin ℓ} :
    ij ∈ symmToeplitzDiagPairs ℓ k ↔ |(ij.2 : ℤ) - (ij.1 : ℤ)| = (k.1 : ℤ) := by
  simp [symmToeplitzDiagPairs]

private lemma card_symmToeplitzDiagPairs_ne_zero {ℓ : ℕ} {k : Fin ℓ} (hk : k.1 ≠ 0) :
    (symmToeplitzDiagPairs ℓ k).card = 2 * (ℓ - k.1) := by
  have hunion : symmToeplitzDiagPairs ℓ k =
      toeplitzDiagPairs ℓ (k.1 : ℤ) ∪ toeplitzDiagPairs ℓ (-(k.1 : ℤ)) := by
    ext ⟨i, j⟩
    simp [mem_symmToeplitzDiagPairs_iff, mem_toeplitzDiagPairs_iff, abs_eq (Int.natCast_nonneg k.1)]
  have hdisj : Disjoint (toeplitzDiagPairs ℓ (k.1 : ℤ)) (toeplitzDiagPairs ℓ (-(k.1 : ℤ))) :=
    Finset.disjoint_left.mpr fun ij h1 h2 ↦ by rw [mem_toeplitzDiagPairs_iff] at h1 h2; omega
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    card_toeplitzDiagPairs_nonneg (Nat.le_of_lt k.2),
    card_toeplitzDiagPairs_neg (Nat.le_of_lt k.2), two_mul]

/-- Symmetric block-Toeplitz pattern family on `Fin ℓ`, normalized on the main diagonal (`k = 0`)
and on each symmetric `k`-th off-diagonal pair (`0 < k < ℓ`). -/
noncomputable def symmToeplitzPattern (ℓ : ℕ) (k : Fin ℓ) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  if k.1 = 0 then (Real.sqrt (ℓ : ℝ))⁻¹ • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)
  else (Real.sqrt ((2 * (ℓ - k.1) : ℕ) : ℝ))⁻¹ •
    (((TauCeti.superdiagonalShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℝ) ^ k.1)ᵀ +
      (TauCeti.superdiagonalShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℝ) ^ k.1)
/-- Definitional expansion of `symmToeplitzPattern`. -/
theorem symmToeplitzPattern_def (ℓ : ℕ) (k : Fin ℓ) : symmToeplitzPattern ℓ k =
    if k.1 = 0 then (Real.sqrt (ℓ : ℝ))⁻¹ • (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    else (Real.sqrt ((2 * (ℓ - k.1) : ℕ) : ℝ))⁻¹ •
      (((TauCeti.superdiagonalShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℝ) ^ k.1)ᵀ +
        (TauCeti.superdiagonalShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℝ) ^ k.1) := rfl
/-- Entrywise evaluation of `symmToeplitzPattern`. -/
@[simp, grind =] theorem symmToeplitzPattern_apply (ℓ : ℕ) (k i j : Fin ℓ) :
    symmToeplitzPattern ℓ k i j =
      if k.1 = 0 then (if i = j then (Real.sqrt (ℓ : ℝ))⁻¹ else 0)
      else (Real.sqrt ((2 * (ℓ - k.1) : ℕ) : ℝ))⁻¹ *
        ((if (j : ℕ) + k.1 = (i : ℕ) then 1 else 0) +
          (if (i : ℕ) + k.1 = (j : ℕ) then 1 else 0)) := by
  rw [symmToeplitzPattern_def]
  by_cases hk0 : k.1 = 0 <;>
    simp only [hk0, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.add_apply,
      transpose_apply, PaperLib.Matrix.superdiagonalShift_pow_apply, mul_ite, mul_one, mul_zero]

private lemma symmToeplitzPattern_eq_normIndicator (ℓ : ℕ) (k : Fin ℓ) :
    symmToeplitzPattern ℓ k = normIndicator (symmToeplitzDiagPairs ℓ k) := by
  ext i j; rw [symmToeplitzPattern_apply]
  by_cases hk0 : k.1 = 0
  · have hcard : (symmToeplitzDiagPairs ℓ k).card = ℓ := by
      rw [show symmToeplitzDiagPairs ℓ k = toeplitzDiagPairs ℓ 0 by
        ext ij; simp [mem_symmToeplitzDiagPairs_iff, mem_toeplitzDiagPairs_iff, hk0]]
      simpa using card_toeplitzDiagPairs_nonneg (Nat.zero_le ℓ)
    simp only [hk0, ↓reduceIte, normIndicator_apply, mem_symmToeplitzDiagPairs_iff, hcard,
      Nat.cast_zero, abs_eq_zero]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, show (j : ℤ) - (i : ℤ) ≠ 0 from fun h ↦ hij (Fin.ext (by omega))]
  · simp only [hk0, ↓reduceIte, normIndicator_apply, mem_symmToeplitzDiagPairs_iff,
      card_symmToeplitzDiagPairs_ne_zero hk0, abs_eq (Int.natCast_nonneg k.1)]
    by_cases h1 : (j : ℕ) + k.1 = (i : ℕ)
    · simp [h1, show (i : ℕ) + k.1 ≠ (j : ℕ) by omega,
        show (j : ℤ) - (i : ℤ) = -(k.1 : ℤ) by omega]
    · by_cases h2 : (i : ℕ) + k.1 = (j : ℕ)
      · simp [h1, h2, show (j : ℤ) - (i : ℤ) = (k.1 : ℤ) by omega]
      · have hnot : ¬ ((j : ℤ) - (i : ℤ) = (k.1 : ℤ) ∨
            (j : ℤ) - (i : ℤ) = -(k.1 : ℤ)) := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]; simp [h1, h2]

/-- `symmToeplitzPattern ℓ` is Frobenius-orthonormal for all `ℓ : ℕ`. -/
theorem isFrobOrthonormal_symmToeplitzPattern (ℓ : ℕ) :
    IsFrobOrthonormal (symmToeplitzPattern ℓ) := by
  rw [show symmToeplitzPattern ℓ = fun k ↦ normIndicator (symmToeplitzDiagPairs ℓ k)
    from funext (symmToeplitzPattern_eq_normIndicator ℓ)]
  refine isFrobOrthonormal_normIndicator (fun k ↦ ?_) (fun j k hjk ↦ ?_)
  · rw [← Finset.card_pos]; by_cases hk0 : k.1 = 0
    · rw [show symmToeplitzDiagPairs ℓ k = toeplitzDiagPairs ℓ 0 by
        ext ij; simp [mem_symmToeplitzDiagPairs_iff, mem_toeplitzDiagPairs_iff, hk0]]
      have hcard := card_toeplitzDiagPairs_nonneg (Nat.zero_le ℓ)
      simp only [Nat.cast_zero, Nat.sub_zero] at hcard; rw [hcard]; exact Nat.zero_lt_of_lt k.2
    · rw [card_symmToeplitzDiagPairs_ne_zero hk0]; have := k.2; omega
  · refine Finset.disjoint_left.mpr fun ij h1 h2 ↦ hjk (Fin.ext ?_)
    rw [mem_symmToeplitzDiagPairs_iff] at h1 h2; exact Int.ofNat.inj (h1.symm.trans h2)

/-- Every matrix in `symmToeplitzPattern ℓ` is symmetric. -/
theorem isSymm_symmToeplitzPattern (ℓ : ℕ) (k : Fin ℓ) : (symmToeplitzPattern ℓ k).IsSymm := by
  rw [symmToeplitzPattern_eq_normIndicator, IsSymm]; ext i j
  simp only [transpose_apply, normIndicator_apply, mem_symmToeplitzDiagPairs_iff, abs_sub_comm]
/-- Every matrix in `symmToeplitzPattern ℓ` is Toeplitz. -/
theorem isToeplitz_symmToeplitzPattern (ℓ : ℕ) (k : Fin ℓ) :
    (symmToeplitzPattern ℓ k).IsToeplitz := by
  rw [symmToeplitzPattern_eq_normIndicator, isToeplitz_def]; intro i₁ j₁ i₂ j₂ hdiag
  simp only [normIndicator_apply, mem_symmToeplitzDiagPairs_iff]
  rw [show (j₁ : ℤ) - (i₁ : ℤ) = (j₂ : ℤ) - (i₂ : ℤ) by omega]
end ExamplesPatterns

section MatToTensorAndLemma31
variable {p ℓ q m n : ℕ}

section MatTensorDefs
variable (E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ)

/-- Matrix-to-tensor mapping `\mathcal{T}_{\mathcal{E}}[A]` taking an `(ℓ * m) × (q * n)` matrix
to an `m × p × n` tensor with `k`-th lateral slice `kroneckerRightContract (E k) A`. -/
noncomputable def matToTensor (A : Matrix (Fin ℓ × Fin m) (Fin q × Fin n) ℝ) :
    ((d : Fin 3) → Fin (![m, p, n] d)) → ℝ :=
  sliceTensor3 (fun k ↦ kroneckerRightContract (E k) A)
/-- Definitional expansion of `matToTensor`. -/
theorem matToTensor_def (A : Matrix (Fin ℓ × Fin m) (Fin q × Fin n) ℝ) :
    matToTensor E A = sliceTensor3 (fun k ↦ kroneckerRightContract (E k) A) := rfl
/-- Coordinate evaluation of `matToTensor`. -/
@[simp, grind =] theorem matToTensor_apply (A : Matrix (Fin ℓ × Fin m) (Fin q × Fin n) ℝ)
    (θ : (d : Fin 3) → Fin (![m, p, n] d)) :
    matToTensor E A θ = kroneckerRightContract (E (θ 1)) A (θ 0) (θ 2) := rfl
/-- Extracting the `k`-th lateral slice of `matToTensor E A` yields
`kroneckerRightContract (E k) A`. -/
@[simp, grind =] theorem lateralSlice3_matToTensor
    (A : Matrix (Fin ℓ × Fin m) (Fin q × Fin n) ℝ) (k : Fin p) :
    lateralSlice3 (matToTensor E A) k = kroneckerRightContract (E k) A :=
  congr_fun (lateralSlice3_sliceTensor3 _) k
/-- `matToTensor E` maps `0` to `0`. -/
@[simp, grind =] theorem matToTensor_zero :
    matToTensor E (0 : Matrix (Fin ℓ × Fin m) (Fin q × Fin n) ℝ) = 0 := by
  simp only [matToTensor_def, kroneckerRightContract_zero_right]; rfl
/-- `matToTensor E` preserves subtraction. -/
theorem matToTensor_sub (A₁ A₂ : Matrix (Fin ℓ × Fin m) (Fin q × Fin n) ℝ) :
    matToTensor E (A₁ - A₂) = matToTensor E A₁ - matToTensor E A₂ := by
  simp only [matToTensor_def, kroneckerRightContract_sub_right]; rfl

/-- Tensor-to-matrix mapping `\mathcal{M}_{\mathcal{E}}[X]` synthesizing an `m × p × n` tensor
into an `(ℓ * m) × (q * n)` block-structured matrix via `patternKronSum E (lateralSlice3 X)`. -/
noncomputable def tensorToMat (X : ((d : Fin 3) → Fin (![m, p, n] d)) → ℝ) :
    Matrix (Fin ℓ × Fin m) (Fin q × Fin n) ℝ := patternKronSum E (lateralSlice3 X)
/-- Definitional expansion of `tensorToMat`. -/
theorem tensorToMat_def (X : ((d : Fin 3) → Fin (![m, p, n] d)) → ℝ) :
    tensorToMat E X = patternKronSum E (lateralSlice3 X) := rfl
/-- Entrywise evaluation of `tensorToMat`. -/
@[simp, grind =] theorem tensorToMat_apply (X : ((d : Fin 3) → Fin (![m, p, n] d)) → ℝ)
    (iu : Fin ℓ × Fin m) (jv : Fin q × Fin n) :
    tensorToMat E X iu jv = ∑ k : Fin p, E k iu.1 jv.1 * lateralSlice3 X k iu.2 jv.2 :=
  patternKronSum_apply E (lateralSlice3 X) iu jv
/-- `tensorToMat E` maps `0` to `0`. -/
@[simp, grind =] theorem tensorToMat_zero :
    tensorToMat E (0 : ((d : Fin 3) → Fin (![m, p, n] d)) → ℝ) = 0 := by
  rw [tensorToMat_def, lateralSlice3_zero, patternKronSum_zero]
/-- `tensorToMat E` preserves subtraction. -/
theorem tensorToMat_sub (X₁ X₂ : ((d : Fin 3) → Fin (![m, p, n] d)) → ℝ) :
    tensorToMat E (X₁ - X₂) = tensorToMat E X₁ - tensorToMat E X₂ := by
  rw [tensorToMat_def, tensorToMat_def, tensorToMat_def, lateralSlice3_sub, patternKronSum_sub]
end MatTensorDefs

/-- For nonempty pairwise-disjoint supports `S`, the `k`-th lateral slice of `matToTensor` on
`structWeighted S A_blk` recovers `\sqrt{|S_k|} • A_blk k`. -/
theorem lateralSlice3_matToTensor_structWeighted {S : Fin p → Finset (Fin ℓ × Fin q)}
    (hne : ∀ k, (S k).Nonempty) (hdisj : Pairwise (Function.onFun Disjoint S))
    (A_blk : Fin p → Matrix (Fin m) (Fin n) ℝ) (k : Fin p) :
    lateralSlice3 (matToTensor (fun j ↦ normIndicator (S j)) (structWeighted S A_blk)) k =
      Real.sqrt ((S k).card : ℝ) • A_blk k := by
  rw [lateralSlice3_matToTensor, structWeighted_def]
  exact (isFrobOrthonormal_normIndicator hne hdisj).kroneckerRightContract_patternKronSum _ k

/-- Left inverse identity `\mathcal{T}_{\mathcal{E}}[\mathcal{M}_{\mathcal{E}}[X]] = X` for
every Frobenius-orthonormal pattern family `E`. -/
@[grind =] theorem matToTensor_tensorToMat {E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ}
    (hE : IsFrobOrthonormal E) (X : ((d : Fin 3) → Fin (![m, p, n] d)) → ℝ) :
    matToTensor E (tensorToMat E X) = X := by
  rw [matToTensor_def, tensorToMat_def, show
    (fun k ↦ kroneckerRightContract (E k) (patternKronSum E (lateralSlice3 X))) = lateralSlice3 X
    from funext fun k ↦ hE.kroneckerRightContract_patternKronSum (lateralSlice3 X) k,
    sliceTensor3_lateralSlice3]

/-- **Right inverse on the structured subspace**
`\mathcal{M}_{\mathcal{E}}[\mathcal{T}_{\mathcal{E}}[A]] = A` when `A = patternKronSum E B`. -/
theorem tensorToMat_matToTensor_of_eq_patternKronSum {E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ}
    (hE : IsFrobOrthonormal E) {A : Matrix (Fin ℓ × Fin m) (Fin q × Fin n) ℝ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℝ} (hA : A = patternKronSum E B) :
    tensorToMat E (matToTensor E A) = A := by
  rw [hA, tensorToMat_def, matToTensor_def, lateralSlice3_sliceTensor3]
  exact congr_arg (patternKronSum E) (funext fun k ↦ hE.kroneckerRightContract_patternKronSum B k)

/-- Specialization of `tensorToMat_matToTensor_of_eq_patternKronSum` to `structWeighted S A_blk`. -/
theorem tensorToMat_matToTensor_structWeighted {S : Fin p → Finset (Fin ℓ × Fin q)}
    (hne : ∀ k, (S k).Nonempty) (hdisj : Pairwise (Function.onFun Disjoint S))
    (A_blk : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    tensorToMat (fun k ↦ normIndicator (S k))
      (matToTensor (fun k ↦ normIndicator (S k)) (structWeighted S A_blk)) =
        structWeighted S A_blk :=
  tensorToMat_matToTensor_of_eq_patternKronSum
    (isFrobOrthonormal_normIndicator hne hdisj) (structWeighted_def S A_blk)

/-- Frobenius-norm isometry of `tensorToMat E` for Frobenius-orthonormal `E`. -/
theorem frobenius_norm_tensorToMat {E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ}
    (hE : IsFrobOrthonormal E) (X : ((d : Fin 3) → Fin (![m, p, n] d)) → ℝ) :
    ‖tensorToMat E X‖ = frobeniusNorm X :=
  hE.frobenius_norm_patternKronSum_lateralSlice3 X

/-- For Frobenius-orthonormal `E` and any `A` in the `patternKronSum E` subspace,
`‖A - \mathcal{M}_{\mathcal{E}}[T]‖_F = ‖\mathcal{T}_{\mathcal{E}}[A] - T‖_F`. -/
theorem frobenius_norm_sub_tensorToMat {E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ}
    (hE : IsFrobOrthonormal E) {A : Matrix (Fin ℓ × Fin m) (Fin q × Fin n) ℝ}
    (hA : ∃ B, A = patternKronSum E B) (T : ((d : Fin 3) → Fin (![m, p, n] d)) → ℝ) :
    ‖A - tensorToMat E T‖ = frobeniusNorm (matToTensor E A - T) := by
  obtain ⟨B, hAB⟩ := hA
  calc ‖A - tensorToMat E T‖
      = ‖tensorToMat E (matToTensor E A) - tensorToMat E T‖ := by
          rw [tensorToMat_matToTensor_of_eq_patternKronSum hE hAB]
    _ = ‖tensorToMat E (matToTensor E A - T)‖ := by rw [tensorToMat_sub]
    _ = frobeniusNorm (matToTensor E A - T) := frobenius_norm_tensorToMat hE _

/-- Frobenius-norm approximation equivalence for `structWeighted S A_blk` with nonempty
pairwise-disjoint supports `S`. -/
theorem frobenius_norm_structWeighted_sub_tensorToMat {S : Fin p → Finset (Fin ℓ × Fin q)}
    (hne : ∀ k, (S k).Nonempty) (hdisj : Pairwise (Function.onFun Disjoint S))
    (A_blk : Fin p → Matrix (Fin m) (Fin n) ℝ) (T : ((d : Fin 3) → Fin (![m, p, n] d)) → ℝ) :
    ‖structWeighted S A_blk - tensorToMat (fun k ↦ normIndicator (S k)) T‖ =
      frobeniusNorm
        (matToTensor (fun k ↦ normIndicator (S k)) (structWeighted S A_blk) - T) :=
  frobenius_norm_sub_tensorToMat (isFrobOrthonormal_normIndicator hne hdisj)
    ⟨_, structWeighted_def S A_blk⟩ T

/-- Unconditional Pythagorean identity for Frobenius-orthonormal `E` and any matrix `A`:
`‖A - \mathcal{M}_{\mathcal{E}}[T]‖_F^2 =
‖A - \mathcal{M}_{\mathcal{E}}[\mathcal{T}_{\mathcal{E}}[A]]‖_F^2 +
‖\mathcal{T}_{\mathcal{E}}[A] - T‖_F^2`. -/
theorem frobenius_norm_sq_sub_tensorToMat_general {E : Fin p → Matrix (Fin ℓ) (Fin q) ℝ}
    (hE : IsFrobOrthonormal E) (A : Matrix (Fin ℓ × Fin m) (Fin q × Fin n) ℝ)
    (T : ((d : Fin 3) → Fin (![m, p, n] d)) → ℝ) :
    ‖A - tensorToMat E T‖ ^ 2 =
      ‖A - tensorToMat E (matToTensor E A)‖ ^ 2 + frobeniusNorm (matToTensor E A - T) ^ 2 := by
  rw [tensorToMat_def, hE.frobenius_norm_sq_sub_patternKronSum A (lateralSlice3 T)]
  have hproj : patternKronSum E (fun k ↦ kroneckerRightContract (E k) A) =
      tensorToMat E (matToTensor E A) := by
    rw [tensorToMat_def, matToTensor_def, lateralSlice3_sliceTensor3]
  have hdiff : (∑ k : Fin p, ‖kroneckerRightContract (E k) A - lateralSlice3 T k‖ ^ 2) =
      frobeniusNorm (matToTensor E A - T) ^ 2 := by
    rw [← sum_frobenius_norm_sq_lateralSlice3 (matToTensor E A - T)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [lateralSlice3_sub, Pi.sub_apply, lateralSlice3_matToTensor]
  rw [hproj, hdiff]
end MatToTensorAndLemma31

end BlockStructuredMappings

/-! ### 4. Concrete witnesses and formalization-notes sharpness counterexamples -/

section Witnesses

/-- Concrete `2 × 2 × 2` witness verifying `cp3Eval`, `tucker3Eval` with `idCore3 2`, and
`lateralSlice3_cp3Eval` on non-zero factor matrices. -/
theorem cp3Eval_tucker3Eval_fin_two_witness :
    ∃ X Y Z : Matrix (Fin 2) (Fin 2) ℝ, cp3Eval X Y Z ≠ 0 ∧
      tucker3Eval (idCore3 2) X Y Z = cp3Eval X Y Z ∧
      lateralSlice3 (cp3Eval X Y Z) 0 = X * diagonal (Y 0) * Zᵀ := by
  refine ⟨1, 1, 1, fun h ↦ ?_, tucker3Eval_idCore3 1 1 1, lateralSlice3_cp3Eval 1 1 1 0⟩
  have h0 := congr_fun (congr_fun (congr_arg (fun T ↦ lateralSlice3 T 0) h) 0) 0
  rw [lateralSlice3_cp3Eval] at h0; simp [Matrix.mul_apply, Fin.sum_univ_two] at h0

/-- Sharpness counterexample showing `(bandedBlockPairs 3 1).card = 7 ≠ 4` (with `ℓ = 3, b = 1`,
refuting the formula `m * (2 * b + 1) - b * (b + 1)` at `m = 2`). -/
theorem card_bandedBlockPairs_erratum_witness :
    (bandedBlockPairs 3 1).card = 7 ∧ (bandedBlockPairs 3 1).card ≠ 2 * (2 * 1 + 1) - 1 * 2 := by
  have hc : (bandedBlockPairs 3 1).card = 7 := card_bandedBlockPairs (by decide : 1 < 3)
  exact ⟨hc, by omega⟩

/-- Concrete `3 × 3` witness verifying `toeplitzPattern 3` and its `E_u^2` entry. -/
theorem toeplitzPattern_three_witness :
    IsFrobOrthonormal (toeplitzPattern 3) ∧ (∀ k : Fin 5, (toeplitzPattern 3 k).IsToeplitz) ∧
      toeplitzPattern 3 ⟨4, by decide⟩ 0 2 = 1 :=
  ⟨isFrobOrthonormal_toeplitzPattern 3, isToeplitz_toeplitzPattern 3, by simp⟩

/-- Counterexample showing that replacing `E_u^2` by `E_u` at `k = 4` in `toeplitzPattern 3`
destroys `Matrix.IsFrobOrthonormal`. -/
theorem not_isFrobOrthonormal_unrepaired_toeplitzPattern_three :
    ¬ IsFrobOrthonormal (Function.update (toeplitzPattern 3) ⟨4, by decide⟩
      ((Real.sqrt ((3 - 2 : ℕ) : ℝ))⁻¹ •
        (TauCeti.superdiagonalShift 3 : Matrix (Fin 3) (Fin 3) ℝ))) := by
  intro hE
  have hnorm := hE.norm_eq_one ⟨4, by decide⟩; rw [Function.update_self] at hnorm
  have hsq : ‖((Real.sqrt ((3 - 2 : ℕ) : ℝ))⁻¹ •
      (TauCeti.superdiagonalShift 3 : Matrix (Fin 3) (Fin 3) ℝ))‖ ^ 2 = 1 := by
    rw [hnorm, one_pow]
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul] at hsq
  simp [Fin.sum_univ_three, TauCeti.superdiagonalShift_apply] at hsq

/-- Concrete `3 × 3` witness verifying `symmToeplitzPattern 3`. -/
theorem symmToeplitzPattern_three_witness :
    IsFrobOrthonormal (symmToeplitzPattern 3) ∧
      (∀ k : Fin 3, (symmToeplitzPattern 3 k).IsSymm ∧ (symmToeplitzPattern 3 k).IsToeplitz) ∧
      symmToeplitzPattern 3 1 0 1 ≠ 0 :=
  ⟨isFrobOrthonormal_symmToeplitzPattern 3,
    fun k ↦ ⟨isSymm_symmToeplitzPattern 3 k, isToeplitz_symmToeplitzPattern 3 k⟩, by simp⟩

/-- Concrete `2 × 2` witness verifying `frobenius_norm_sub_tensorToMat` on non-zero
block-diagonal matrices and tensors. -/
theorem frobenius_norm_sub_tensorToMat_fin_two_witness :
    ∃ (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
      (T : ((d : Fin 3) → Fin (![2, 2, 2] d)) → ℝ),
      A ≠ 0 ∧ T ≠ 0 ∧ 0 < ‖A - tensorToMat (blockDiagPattern 2) T‖ ∧
        ‖A - tensorToMat (blockDiagPattern 2) T‖ =
          frobeniusNorm (matToTensor (blockDiagPattern 2) A - T) := by
  let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    patternKronSum (blockDiagPattern 2) (fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  let T : ((d : Fin 3) → Fin (![2, 2, 2] d)) → ℝ :=
    sliceTensor3 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have hA0 : A (0, 0) (0, 0) = 2 := by simp [A]
  have hAT : (A - tensorToMat (blockDiagPattern 2) T) (0, 0) (0, 0) = 1 := by
    simp [A, T, tensorToMat_def]; norm_num
  refine ⟨A, T, fun h ↦ by simp [h] at hA0, fun h ↦ ?_, ?_,
    frobenius_norm_sub_tensorToMat (isFrobOrthonormal_blockDiagPattern 2) ⟨_, rfl⟩ T⟩
  · have hT0 := congr_fun (congr_fun (congr_fun (congr_arg lateralSlice3 h) 0) 0) 0
    dsimp only [T] at hT0; rw [lateralSlice3_sliceTensor3] at hT0; simp at hT0
  · rw [norm_pos_iff]; intro hzero; rw [hzero] at hAT; simp at hAT

/-- Sharpness witness showing `‖A - tensorToMat E T‖ ≠ frobeniusNorm (matToTensor E A - T)`
when `A` lies outside the `patternKronSum E` subspace. -/
theorem exists_frobenius_norm_sub_tensorToMat_ne_of_not_mem_span :
    ∃ A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ,
      ‖A - tensorToMat (blockDiagPattern 2) (0 : ((d : Fin 3) → Fin (![2, 2, 2] d)) → ℝ)‖ ≠
        frobeniusNorm (matToTensor (blockDiagPattern 2) A - 0) := by
  let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := Matrix.single (0, 0) (1, 0) 1
  refine ⟨A, ?_⟩
  have hmat : matToTensor (blockDiagPattern 2) A = 0 := by
    rw [matToTensor_def, ← sliceTensor3_zero]; congr 1; ext k u v
    simp only [kroneckerRightContract_apply, Fin.sum_univ_two, blockDiagPattern_apply, star_trivial,
      A, Matrix.single_apply]
    fin_cases k <;> simp
  rw [tensorToMat_zero, sub_zero, hmat, sub_zero, frobeniusNorm_zero]
  refine norm_ne_zero_iff.mpr fun hA0 ↦ ?_
  have h01 : A (0, 0) (1, 0) = 1 := by simp [A]
  rw [hA0] at h01; simp at h01
end Witnesses

end Papers.arxiv_2105_01170
