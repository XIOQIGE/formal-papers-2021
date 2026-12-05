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

public import Papers.arxiv_2107_06285.Eigenanalysis

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.InnerProductSpace.BasisSpan
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Courant–Fischer Theorem under the T-Product and Extreme Eigentuple Duality

This module formalizes Section 5 (Theorem 1.8 and the extreme eigentuple/eigenvalue duality
relation) of Shih Yu Chang and Yimin Wei, *T-product Tensors—Part I: Inequalities*
(`arXiv:2107.06285v2`, `T-Product_I_Inequalities_0810.tex`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_06285.TTensor.rayleighQuotient`, `Papers.arxiv_2107_06285.fourierCol`,
  `Papers.arxiv_2107_06285.isVecInvertible_quadForm_idTensor_iff`,
  `Papers.arxiv_2107_06285.vecDFT_rayleighQuotient`.
- `Papers.arxiv_2107_06285.fourierSliceSubspace`,
  `Papers.arxiv_2107_06285.finrank_fourierSliceSubspace`,
  `Papers.arxiv_2107_06285.IsShiftInvariant`,
  `Papers.arxiv_2107_06285.isShiftInvariant_iff_exists_fourierSliceSubspace`.
- `Papers.arxiv_2107_06285.TTensor.eigenmatrix`,
  `Papers.arxiv_2107_06285.courant_fischer_lower_bound_of_eigenSubspace`,
  `Papers.arxiv_2107_06285.courant_fischer_upper_bound_forall_subspace`,
  `Papers.arxiv_2107_06285.courant_fischer_min_max_upper_bound_of_eigenSubspace`,
  `Papers.arxiv_2107_06285.courant_fischer_min_max_lower_bound_forall_subspace`,
  `Papers.arxiv_2107_06285.courant_fischer_max_min`,
  `Papers.arxiv_2107_06285.courant_fischer_min_max`,
  `Papers.arxiv_2107_06285.courant_fischer_max_min_vecDFT`,
  `Papers.arxiv_2107_06285.courant_fischer_min_max_vecDFT`.
- `Papers.arxiv_2107_06285.min_max_eigentuple_duality`,
  `Papers.arxiv_2107_06285.nonvacuous_courant_fischer_witness`.

## Source correspondence

- Theorem 1.8 (Courant–Fischer theorem under the T-product, Sections 1.2 and 5):
  `courant_fischer_lower_bound_of_eigenSubspace`,
  `courant_fischer_upper_bound_forall_subspace`,
  `courant_fischer_min_max_upper_bound_of_eigenSubspace`,
  `courant_fischer_min_max_lower_bound_forall_subspace`,
  `courant_fischer_max_min`, `courant_fischer_min_max`,
  `courant_fischer_max_min_vecDFT`, `courant_fischer_min_max_vecDFT`.
- Extreme eigentuple and eigenvalue duality (Section 5):
  `min_max_eigentuple_duality`.

## Formalization Notes

- For `p ≥ 2`, optimizing over arbitrary `ℂ`-subspaces of dimension `k * p` fails the literal
  claim of Theorem 1.8 (a general `k * p`-dimensional subspace may concentrate on fewer than `p`
  Fourier slices and avoid the top eigenvectors on one slice while exceeding dimension `k` on
  another; see `README.md#formalization-notes`). The paper's own subspaces `S_k = span {U_j^{[l]}}`
  and `T_k = span {U_j^{[l]}}` are Fourier-decomposable (equivalently, circulant-shift-invariant
  `ℂ[ℤ/pℤ]`-submodules) with uniform slice dimension `k` (resp. `m - k + 1`), on which Theorem 1.8
  holds sharply in the Fourier tube order `fourierLE`.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2107_06285

/-! ### 1. T-Product Rayleigh Quotient and Fourier Column Coordinates -/

/-- T-product Rayleigh quotient `(Xᴴ ⋆ A ⋆ X) /_⊙ (Xᴴ ⋆ X)` of `A : TTensor m m p` at
`X : Matrix (Fin m) (Fin p) ℂ`. -/
noncomputable def TTensor.rayleighQuotient {m p : ℕ} (A : TTensor m m p)
    (X : Matrix (Fin m) (Fin p) ℂ) : Fin p → ℂ :=
  vecDivOdot (quadForm A X) (quadForm (idTensor m p) X)

/-- Definitional unfolding of `TTensor.rayleighQuotient`. -/
theorem TTensor.rayleighQuotient_def {m p : ℕ} (A : TTensor m m p)
    (X : Matrix (Fin m) (Fin p) ℂ) :
    A.rayleighQuotient X = vecDivOdot (quadForm A X) (quadForm (idTensor m p) X) := by
  rfl

/-- The `l`-th Fourier column vector `(vecDFT (X i ·) l)_{i : Fin m}` of a matrix
`X : Matrix (Fin m) (Fin p) ℂ`. -/
noncomputable def fourierCol {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℂ) (l : Fin p) : Fin m → ℂ :=
  fun i ↦ vecDFT (fun r ↦ X i r) l

/-- Definitional unfolding of `fourierCol`. -/
theorem fourierCol_def {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℂ) (l : Fin p) :
    fourierCol X l = fun i ↦ vecDFT (fun r ↦ X i r) l := by
  rfl

@[simp, grind =] theorem fourierCol_apply {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℂ)
    (l : Fin p) (i : Fin m) :
    fourierCol X l i = vecDFT (fun r ↦ X i r) l := by
  rfl

/-- Reconstruct a matrix `Matrix (Fin m) (Fin p) ℂ` from its Fourier columns. -/
noncomputable def ofFourierCol {m p : ℕ} (f : Fin p → (Fin m → ℂ)) :
    Matrix (Fin m) (Fin p) ℂ :=
  Matrix.of fun i r ↦ vecIDFT (fun l ↦ f l i) r

/-- Definitional unfolding of `ofFourierCol`. -/
theorem ofFourierCol_def {m p : ℕ} (f : Fin p → (Fin m → ℂ)) :
    ofFourierCol f = Matrix.of fun i r ↦ vecIDFT (fun l ↦ f l i) r := by
  rfl

@[simp, grind =] theorem ofFourierCol_apply {m p : ℕ} (f : Fin p → (Fin m → ℂ))
    (i : Fin m) (r : Fin p) :
    ofFourierCol f i r = vecIDFT (fun l ↦ f l i) r := by
  rfl

@[simp] theorem fourierCol_ofFourierCol {m p : ℕ} [NeZero p] (f : Fin p → (Fin m → ℂ))
    (l : Fin p) :
    fourierCol (ofFourierCol f) l = f l := by
  ext i
  rw [fourierCol_apply]
  change vecDFT (vecIDFT fun k ↦ f k i) l = f l i
  rw [vecDFT_vecIDFT]

@[simp] theorem ofFourierCol_fourierCol {m p : ℕ} [NeZero p] (X : Matrix (Fin m) (Fin p) ℂ) :
    ofFourierCol (fourierCol X) = X := by
  ext i r
  rw [ofFourierCol_apply]
  change vecIDFT (vecDFT fun s ↦ X i s) r = X i r
  rw [vecIDFT_vecDFT]

/-- `fourierCol` is injective when `p ≠ 0`. -/
theorem fourierCol_injective {m p : ℕ} [NeZero p] :
    Function.Injective (fourierCol (m := m) (p := p)) :=
  Function.LeftInverse.injective ofFourierCol_fourierCol

@[simp] theorem fourierCol_zero {m p : ℕ} (l : Fin p) :
    fourierCol (0 : Matrix (Fin m) (Fin p) ℂ) l = 0 := by
  ext i
  rw [fourierCol_apply]
  change vecDFT (0 : Fin p → ℂ) l = 0
  rw [vecDFT_zero]; rfl

@[simp] theorem fourierCol_add {m p : ℕ} (X Y : Matrix (Fin m) (Fin p) ℂ) (l : Fin p) :
    fourierCol (X + Y) l = fourierCol X l + fourierCol Y l := by
  ext i
  rw [fourierCol_apply, Pi.add_apply, fourierCol_apply, fourierCol_apply]
  change vecDFT ((fun r ↦ X i r) + (fun r ↦ Y i r)) l = _
  rw [vecDFT_add]; rfl

@[simp] theorem fourierCol_smul {m p : ℕ} (c : ℂ) (X : Matrix (Fin m) (Fin p) ℂ) (l : Fin p) :
    fourierCol (c • X) l = c • fourierCol X l := by
  ext i
  rw [fourierCol_apply, Pi.smul_apply, smul_eq_mul, fourierCol_apply]
  change vecDFT (c • fun r ↦ X i r) l = _
  rw [vecDFT_smul]; rfl

@[simp] theorem fourierCol_circAction {m p : ℕ} [NeZero p] (d : Fin p → ℂ)
    (X : Matrix (Fin m) (Fin p) ℂ) (l : Fin p) :
    fourierCol (circAction d X) l = vecDFT d l • fourierCol X l := by
  ext i
  rw [fourierCol_apply, vecDFT_circAction, Pi.smul_apply, smul_eq_mul, fourierCol_apply]

/-- Linear equivalence between `Matrix (Fin m) (Fin p) ℂ` and tuples of Fourier columns. -/
noncomputable def fourierColLinearEquiv (m p : ℕ) [NeZero p] :
    Matrix (Fin m) (Fin p) ℂ ≃ₗ[ℂ] (Fin p → (Fin m → ℂ)) where
  toFun := fourierCol
  invFun := ofFourierCol
  left_inv := ofFourierCol_fourierCol
  right_inv f := funext (fourierCol_ofFourierCol f)
  map_add' X Y := funext (fourierCol_add X Y)
  map_smul' c X := funext (fourierCol_smul c X)

@[simp] theorem fourierColLinearEquiv_apply {m p : ℕ} [NeZero p]
    (X : Matrix (Fin m) (Fin p) ℂ) (l : Fin p) :
    fourierColLinearEquiv m p X l = fourierCol X l := by
  rfl

private theorem star_dotProduct_self_eq_norm_sq {m : ℕ} (v : Fin m → ℂ) :
    star v ⬝ᵥ v = ((‖WithLp.toLp 2 v‖ ^ 2 : ℝ) : ℂ) := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 v)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  simpa using h

private theorem star_dotProduct_self_ne_zero_iff {m : ℕ} (v : Fin m → ℂ) :
    star v ⬝ᵥ v ≠ 0 ↔ v ≠ 0 := by
  rw [star_dotProduct_self_eq_norm_sq, Complex.ofReal_ne_zero, pow_ne_zero_iff two_ne_zero,
    norm_ne_zero_iff]
  constructor
  · intro h hv; exact h (by ext i; exact congrFun hv i)
  · intro hv h; exact hv (funext fun i ↦ congrArg (fun x : EuclideanSpace ℂ (Fin m) ↦ x i) h)

/-- `quadForm (idTensor m p) X` is `vecOdot`-invertible iff every Fourier column of `X` is
nonzero. -/
theorem isVecInvertible_quadForm_idTensor_iff {m p : ℕ} [NeZero p]
    (X : Matrix (Fin m) (Fin p) ℂ) :
    IsVecInvertible (quadForm (idTensor m p) X) ↔ ∀ l : Fin p, fourierCol X l ≠ 0 := by
  rw [isVecInvertible_iff_forall_vecDFT_ne_zero]
  refine forall_congr' fun l ↦ ?_
  rw [vecDFT_quadForm, fourierSlice_idTensor, Matrix.one_mulVec]
  exact star_dotProduct_self_ne_zero_iff (fourierCol X l)

/-- Fourier modes of the T-product Rayleigh quotient equal the slicewise matrix Rayleigh
quotients. -/
theorem vecDFT_rayleighQuotient {m p : ℕ} [NeZero p] (A : TTensor m m p)
    {X : Matrix (Fin m) (Fin p) ℂ} (hX : IsVecInvertible (quadForm (idTensor m p) X))
    (l : Fin p) :
    vecDFT (A.rayleighQuotient X) l =
      (star (fourierCol X l) ⬝ᵥ (fourierSlice A l *ᵥ fourierCol X l)) /
        (star (fourierCol X l) ⬝ᵥ fourierCol X l) := by
  rw [TTensor.rayleighQuotient_def, vecDFT_vecDivOdot _ hX, vecDFT_quadForm, vecDFT_quadForm,
    fourierSlice_idTensor, Matrix.one_mulVec]
  rfl

private theorem re_star_dotProduct_mulVec_eq_re_inner {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (v : Fin m → ℂ) :
    (star v ⬝ᵥ (M *ᵥ v)).re =
      RCLike.re ⟪M.toEuclideanLin (WithLp.toLp 2 v), WithLp.toLp 2 v⟫_ℂ := by
  have h1 : ⟪WithLp.toLp 2 v, M.toEuclideanLin (WithLp.toLp 2 v)⟫_ℂ = star v ⬝ᵥ (M *ᵥ v) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  rw [← h1]
  change (⟪WithLp.toLp 2 v, M.toEuclideanLin (WithLp.toLp 2 v)⟫_ℂ).re =
    (⟪M.toEuclideanLin (WithLp.toLp 2 v), WithLp.toLp 2 v⟫_ℂ).re
  rw [← inner_conj_symm, Complex.conj_re]

/-- For Hermitian `A`, every DFT mode of `A.rayleighQuotient X` is real. -/
theorem vecDFT_rayleighQuotient_im_eq_zero {m p : ℕ} [NeZero p] {A : TTensor m m p}
    (hA : A.IsTHermitian) {X : Matrix (Fin m) (Fin p) ℂ}
    (hX : IsVecInvertible (quadForm (idTensor m p) X)) (l : Fin p) :
    (vecDFT (A.rayleighQuotient X) l).im = 0 := by
  rw [vecDFT_rayleighQuotient A hX l, star_dotProduct_self_eq_norm_sq]
  have him : (star (fourierCol X l) ⬝ᵥ (fourierSlice A l *ᵥ fourierCol X l)).im = 0 :=
    ((isTHermitian_iff_fourierSlice A).mp hA l).im_star_dotProduct_mulVec_self _
  have hnum : star (fourierCol X l) ⬝ᵥ (fourierSlice A l *ᵥ fourierCol X l) =
      (((star (fourierCol X l) ⬝ᵥ (fourierSlice A l *ᵥ fourierCol X l)).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him]
  rw [hnum, ← Complex.ofReal_div, Complex.ofReal_im]

/-- Real part of the `l`-th DFT mode of `A.rayleighQuotient X` in inner-product form. -/
theorem vecDFT_rayleighQuotient_re {m p : ℕ} [NeZero p] {A : TTensor m m p}
    (hA : A.IsTHermitian) {X : Matrix (Fin m) (Fin p) ℂ}
    (hX : IsVecInvertible (quadForm (idTensor m p) X)) (l : Fin p) :
    (vecDFT (A.rayleighQuotient X) l).re =
      RCLike.re ⟪(fourierSlice A l).toEuclideanLin (WithLp.toLp 2 (fourierCol X l)),
        WithLp.toLp 2 (fourierCol X l)⟫_ℂ / ‖WithLp.toLp 2 (fourierCol X l)‖ ^ 2 := by
  rw [vecDFT_rayleighQuotient A hX l, star_dotProduct_self_eq_norm_sq]
  have him : (star (fourierCol X l) ⬝ᵥ (fourierSlice A l *ᵥ fourierCol X l)).im = 0 :=
    ((isTHermitian_iff_fourierSlice A).mp hA l).im_star_dotProduct_mulVec_self _
  have hnum : star (fourierCol X l) ⬝ᵥ (fourierSlice A l *ᵥ fourierCol X l) =
      (((star (fourierCol X l) ⬝ᵥ (fourierSlice A l *ᵥ fourierCol X l)).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him]
  rw [hnum, ← Complex.ofReal_div, Complex.ofReal_re, re_star_dotProduct_mulVec_eq_re_inner]

/-- Negation law for the T-product Rayleigh quotient. -/
theorem TTensor.rayleighQuotient_neg {m p : ℕ} [NeZero p] (A : TTensor m m p)
    {X : Matrix (Fin m) (Fin p) ℂ} (hX : IsVecInvertible (quadForm (idTensor m p) X)) :
    (-A).rayleighQuotient X = -A.rayleighQuotient X := by
  apply vecDFT_injective p
  ext l
  have hneg_dft : vecDFT (-A.rayleighQuotient X) l = -vecDFT (A.rayleighQuotient X) l := by
    have heq : -A.rayleighQuotient X = (-1 : ℂ) • A.rayleighQuotient X := by simp
    rw [heq, vecDFT_smul, Pi.smul_apply, smul_eq_mul, neg_one_mul]
  rw [hneg_dft, vecDFT_rayleighQuotient _ hX l, vecDFT_rayleighQuotient _ hX l,
    fourierSlice_neg, Matrix.neg_mulVec, dotProduct_neg, neg_div]

/-! ### 2. Fourier-Decomposable and Circulant-Shift-Invariant Subspaces -/

/-- Fourier-decomposable subspace `{X : Matrix (Fin m) (Fin p) ℂ | ∀ l, fourierCol X l ∈ S l}`
prescribing a `ℂ`-subspace `S l ⊆ ℂ^m` on each Fourier slice `l : Fin p`. -/
noncomputable def fourierSliceSubspace {m p : ℕ} (S : Fin p → Submodule ℂ (Fin m → ℂ)) :
    Submodule ℂ (Matrix (Fin m) (Fin p) ℂ) where
  carrier := {X | ∀ l : Fin p, fourierCol X l ∈ S l}
  add_mem' {X Y} hX hY l := by rw [fourierCol_add]; exact (S l).add_mem (hX l) (hY l)
  zero_mem' l := by rw [fourierCol_zero]; exact (S l).zero_mem
  smul_mem' c {X} hX l := by rw [fourierCol_smul]; exact (S l).smul_mem c (hX l)

/-- Definitional carrier characterization of `fourierSliceSubspace`. -/
theorem fourierSliceSubspace_def {m p : ℕ} (S : Fin p → Submodule ℂ (Fin m → ℂ)) :
    (fourierSliceSubspace S : Set (Matrix (Fin m) (Fin p) ℂ)) =
      {X | ∀ l : Fin p, fourierCol X l ∈ S l} := by
  rfl

@[simp, grind =] theorem mem_fourierSliceSubspace_iff {m p : ℕ}
    (S : Fin p → Submodule ℂ (Fin m → ℂ)) (X : Matrix (Fin m) (Fin p) ℂ) :
    X ∈ fourierSliceSubspace S ↔ ∀ l : Fin p, fourierCol X l ∈ S l := by
  rfl

/-- Dimension formula: `finrank ℂ (fourierSliceSubspace S) = ∑ l, finrank ℂ (S l)`. -/
theorem finrank_fourierSliceSubspace {m p : ℕ} [NeZero p]
    (S : Fin p → Submodule ℂ (Fin m → ℂ)) :
    Module.finrank ℂ (fourierSliceSubspace S) = ∑ l : Fin p, Module.finrank ℂ (S l) := by
  let e : fourierSliceSubspace S ≃ₗ[ℂ] (∀ l : Fin p, S l) :=
    { toFun := fun X l ↦ ⟨fourierCol X.1 l, X.2 l⟩
      invFun := fun f ↦ ⟨ofFourierCol (fun l ↦ (f l).1), fun l ↦ by
        rw [fourierCol_ofFourierCol]; exact (f l).2⟩
      left_inv := fun X ↦ Subtype.ext (ofFourierCol_fourierCol X.1)
      right_inv := fun f ↦ funext fun l ↦ Subtype.ext (fourierCol_ofFourierCol _ l)
      map_add' := fun X Y ↦ funext fun l ↦ Subtype.ext (fourierCol_add X.1 Y.1 l)
      map_smul' := fun c X ↦ funext fun l ↦ Subtype.ext (fourierCol_smul c X.1 l) }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype]

/-- Constant-slice-dimension corollary: if `∀ l, finrank ℂ (S l) = k`, then
`finrank ℂ (fourierSliceSubspace S) = k * p`. -/
theorem finrank_fourierSliceSubspace_const {m p k : ℕ} [NeZero p]
    (S : Fin p → Submodule ℂ (Fin m → ℂ)) (hS : ∀ l : Fin p, Module.finrank ℂ (S l) = k) :
    Module.finrank ℂ (fourierSliceSubspace S) = k * p := by
  rw [finrank_fourierSliceSubspace]
  simp [hS, mul_comm]

/-- A subspace `W ⊆ Matrix (Fin m) (Fin p) ℂ` is **circulant-shift-invariant** (a `ℂ[ℤ/pℤ]`-module
under the circulant action `circAction`) if `circAction d X ∈ W` for all `d` and `X ∈ W`. -/
def IsShiftInvariant {m p : ℕ} (W : Submodule ℂ (Matrix (Fin m) (Fin p) ℂ)) : Prop :=
  ∀ (d : Fin p → ℂ) (X : Matrix (Fin m) (Fin p) ℂ), X ∈ W → circAction d X ∈ W

/-- Definitional unfolding of `IsShiftInvariant`. -/
theorem isShiftInvariant_def {m p : ℕ} (W : Submodule ℂ (Matrix (Fin m) (Fin p) ℂ)) :
    IsShiftInvariant W ↔
      ∀ (d : Fin p → ℂ) (X : Matrix (Fin m) (Fin p) ℂ), X ∈ W → circAction d X ∈ W := by
  rfl

@[simp, grind =] theorem isShiftInvariant_iff {m p : ℕ}
    (W : Submodule ℂ (Matrix (Fin m) (Fin p) ℂ)) :
    IsShiftInvariant W ↔
      ∀ (d : Fin p → ℂ) (X : Matrix (Fin m) (Fin p) ℂ), X ∈ W → circAction d X ∈ W := by
  rfl

/-- Every Fourier-decomposable subspace `fourierSliceSubspace S` is circulant-shift-invariant. -/
theorem isShiftInvariant_fourierSliceSubspace {m p : ℕ} [NeZero p]
    (S : Fin p → Submodule ℂ (Fin m → ℂ)) :
    IsShiftInvariant (fourierSliceSubspace S) := by
  intro d X hX l
  rw [fourierCol_circAction]
  exact (S l).smul_mem (vecDFT d l) (hX l)

private lemma circAction_sum_left {m p : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin p → ℂ)
    (X : Matrix (Fin m) (Fin p) ℂ) :
    circAction (∑ a ∈ s, f a) X = ∑ a ∈ s, circAction (f a) X := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i k; simp [circAction_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    ext i k
    simp [circAction_apply, mul_add, Finset.sum_add_distrib]

private lemma circAction_smul_left {m p : ℕ} (c : ℂ) (d : Fin p → ℂ)
    (X : Matrix (Fin m) (Fin p) ℂ) :
    circAction (c • d) X = c • circAction d X := by
  ext i k
  simp only [circAction_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

private lemma circAction_single {m p : ℕ} [NeZero p] (r : Fin p)
    (X : Matrix (Fin m) (Fin p) ℂ) :
    circAction (Pi.single r (1 : ℂ)) X = Matrix.of (fun i k ↦ X i (k - r)) := by
  ext i k
  rw [circAction_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (k - r)]
  · simp
  · intro s _ hs
    have hne : k - s ≠ r := by
      intro heq
      apply hs
      rw [← heq, sub_sub_cancel]
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- A subspace `W` is circulant-shift-invariant iff it is closed under the single cyclic column
shift `X ↦ (i, k) ↦ X i (k - 1)`. -/
theorem isShiftInvariant_iff_cyclicShift {m p : ℕ} [NeZero p]
    (W : Submodule ℂ (Matrix (Fin m) (Fin p) ℂ)) :
    IsShiftInvariant W ↔
      ∀ X ∈ W, Matrix.of (fun i (k : Fin p) ↦ X i (k - 1)) ∈ W := by
  constructor
  · intro hW X hX
    rw [← circAction_single (1 : Fin p) X]
    exact hW (Pi.single (1 : Fin p) 1) X hX
  · intro hshift
    have hpow : ∀ (n : ℕ) (X : Matrix (Fin m) (Fin p) ℂ),
        X ∈ W → Matrix.of (fun i (k : Fin p) ↦ X i (k - Fin.ofNat p n)) ∈ W := by
      intro n
      induction n with
      | zero =>
        intro X hX
        have h0 : Matrix.of (fun i (k : Fin p) ↦ X i (k - Fin.ofNat p 0)) = X := by
          ext i k; simp
        rwa [h0]
      | succ n ih =>
        intro X hX
        have h1 := hshift _ (ih X hX)
        have heq : Matrix.of (fun i (k : Fin p) ↦
            Matrix.of (fun i' (k' : Fin p) ↦ X i' (k' - Fin.ofNat p n)) i (k - 1)) =
            Matrix.of (fun i (k : Fin p) ↦ X i (k - Fin.ofNat p (n + 1))) := by
          ext i k
          simp only [Matrix.of_apply]
          congr 1
          have hstep : Fin.ofNat p (n + 1) = Fin.ofNat p n + 1 := by
            ext; simp [Fin.val_add]
          rw [hstep]; abel
        rwa [heq] at h1
    intro d X hX
    have hd : d = ∑ r : Fin p, d r • Pi.single r (1 : ℂ) := by
      ext s
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hd, circAction_sum_left]
    refine Submodule.sum_mem W fun r _ ↦ ?_
    rw [circAction_smul_left, circAction_single]
    refine W.smul_mem (d r) ?_
    have hr : Fin.ofNat p (r : ℕ) = r := by ext; simp
    simpa [hr] using hpow (r : ℕ) X hX

/-- Exact characterization: a subspace `W ⊆ Matrix (Fin m) (Fin p) ℂ` is circulant-shift-invariant
iff it is Fourier-decomposable (`W = fourierSliceSubspace S` for some family of slice subspaces
`S : Fin p → Submodule ℂ (Fin m → ℂ)`). -/
theorem isShiftInvariant_iff_exists_fourierSliceSubspace {m p : ℕ} [NeZero p]
    (W : Submodule ℂ (Matrix (Fin m) (Fin p) ℂ)) :
    IsShiftInvariant W ↔
      ∃ S : Fin p → Submodule ℂ (Fin m → ℂ), W = fourierSliceSubspace S := by
  constructor
  · intro hW
    let proj : Fin p → Matrix (Fin m) (Fin p) ℂ →ₗ[ℂ] (Fin m → ℂ) := fun l ↦
      { toFun := fun X ↦ fourierCol X l
        map_add' := fun X Y ↦ fourierCol_add X Y l
        map_smul' := fun c X ↦ fourierCol_smul c X l }
    refine ⟨fun l ↦ Submodule.map (proj l) W, le_antisymm ?_ ?_⟩
    · intro X hX l
      exact ⟨X, hX, rfl⟩
    · intro X hX
      have hex : ∀ l : Fin p, ∃ Y ∈ W, fourierCol Y l = fourierCol X l := fun l ↦ hX l
      choose Y hYW hYeq using hex
      let Z : Matrix (Fin m) (Fin p) ℂ :=
        ∑ l : Fin p, circAction (vecIDFT (Pi.single l (1 : ℂ))) (Y l)
      have hZW : Z ∈ W := Submodule.sum_mem W fun l _ ↦ hW _ (Y l) (hYW l)
      have hZX : Z = X := by
        apply fourierCol_injective
        ext k i
        have hsum : fourierCol Z k =
            ∑ l : Fin p, fourierCol (circAction (vecIDFT (Pi.single l (1 : ℂ))) (Y l)) k := by
          have hlin := map_sum (proj k)
            (fun l ↦ circAction (vecIDFT (Pi.single l (1 : ℂ))) (Y l)) Finset.univ
          exact hlin
        rw [hsum, Finset.sum_apply, Finset.sum_eq_single k]
        · rw [fourierCol_circAction, vecDFT_vecIDFT, Pi.single_eq_same, one_smul, hYeq k]
        · intro l _ hlk
          rw [fourierCol_circAction, vecDFT_vecIDFT, Pi.single_eq_of_ne (Ne.symm hlk),
            zero_smul, Pi.zero_apply]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rwa [← hZX]
  · rintro ⟨S, rfl⟩
    exact isShiftInvariant_fourierSliceSubspace S

/-! ### 3. Canonical Eigenmatrices and Theorem 8 (Courant–Fischer under the T-Product) -/

private noncomputable def finCardIdx {m : ℕ} (j : Fin m) : Fin (Fintype.card (Fin m)) :=
  ⟨j.1, (Fintype.card_fin m).symm ▸ j.2⟩

private lemma finCardIdx_val {m : ℕ} (j : Fin m) : (finCardIdx j : ℕ) = (j : ℕ) := rfl

private lemma finCardIdx_injective (m : ℕ) : Function.Injective (finCardIdx (m := m)) := by
  intro a b h
  exact Fin.ext (congrArg (fun x : Fin (Fintype.card (Fin m)) ↦ (x : ℕ)) h)

private noncomputable def sliceBasis {m p : ℕ} [NeZero p] (A : TTensor m m p)
    (hA : A.IsTHermitian) (l : Fin p) :
    OrthonormalBasis (Fin (Fintype.card (Fin m))) ℂ (EuclideanSpace ℂ (Fin m)) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    ((isTHermitian_iff_fourierSlice A).mp hA l)).eigenvectorBasis finrank_euclideanSpace

/-- The `j`-th canonical eigenmatrix `U_j : Matrix (Fin m) (Fin p) ℂ` of Hermitian `A`, whose
`l`-th Fourier column is the `j`-th orthonormal eigenvector of `fourierSlice A l`. -/
noncomputable def TTensor.eigenmatrix {m p : ℕ} [NeZero p] (A : TTensor m m p)
    (hA : A.IsTHermitian) (j : Fin m) : Matrix (Fin m) (Fin p) ℂ :=
  ofFourierCol fun l ↦
    ((Matrix.isSymmetric_toEuclideanLin_iff.mpr
      ((isTHermitian_iff_fourierSlice A).mp hA l)).eigenvectorBasis finrank_euclideanSpace
      ⟨j.1, (Fintype.card_fin m).symm ▸ j.2⟩).ofLp

/-- Definitional unfolding of `TTensor.eigenmatrix`. -/
theorem TTensor.eigenmatrix_def {m p : ℕ} [NeZero p] (A : TTensor m m p)
    (hA : A.IsTHermitian) (j : Fin m) :
    A.eigenmatrix hA j =
      ofFourierCol fun l ↦
        ((Matrix.isSymmetric_toEuclideanLin_iff.mpr
          ((isTHermitian_iff_fourierSlice A).mp hA l)).eigenvectorBasis finrank_euclideanSpace
          ⟨j.1, (Fintype.card_fin m).symm ▸ j.2⟩).ofLp := by
  rfl

private lemma fourierCol_eigenmatrix {m p : ℕ} [NeZero p] (A : TTensor m m p)
    (hA : A.IsTHermitian) (j : Fin m) (l : Fin p) :
    fourierCol (A.eigenmatrix hA j) l = (sliceBasis A hA l (finCardIdx j)).ofLp := by
  rw [TTensor.eigenmatrix_def, fourierCol_ofFourierCol]
  rfl

/-- Every canonical eigenmatrix `A.eigenmatrix hA j` has `vecOdot`-invertible norm-squared form
`Xᴴ ⋆ X = e_1`. -/
theorem isVecInvertible_quadForm_eigenmatrix {m p : ℕ} [NeZero p] (A : TTensor m m p)
    (hA : A.IsTHermitian) (j : Fin m) :
    IsVecInvertible (quadForm (idTensor m p) (A.eigenmatrix hA j)) := by
  rw [isVecInvertible_quadForm_idTensor_iff]
  intro l h0
  rw [fourierCol_eigenmatrix] at h0
  have h1 := (sliceBasis A hA l).norm_eq_one (finCardIdx j)
  have hzero : sliceBasis A hA l (finCardIdx j) = 0 := by
    ext i; exact congrFun h0 i
  rw [hzero, norm_zero] at h1
  norm_num at h1

/-- Every canonical eigenmatrix `A.eigenmatrix hA j` forms an eigenpair with `A.eigentuple hA j`.
-/
theorem isEigenpair_eigenmatrix {m p : ℕ} [NeZero p] (A : TTensor m m p)
    (hA : A.IsTHermitian) (j : Fin m) :
    IsEigenpair A (A.eigentuple hA j) (A.eigenmatrix hA j) := by
  rw [isEigenpair_def]
  refine ⟨?_, ?_⟩
  · intro h0
    have hinv := isVecInvertible_quadForm_eigenmatrix A hA j
    have hne := (isVecInvertible_quadForm_idTensor_iff _).mp hinv 0
    rw [h0, fourierCol_zero] at hne
    exact hne rfl
  · apply fourierCol_injective
    ext l i
    rw [fourierCol_apply, vecDFT_tprodMat, fourierCol_circAction, vecDFT_eigentuple,
      Pi.smul_apply, smul_eq_mul, fourierCol_eigenmatrix]
    have hcol : (fun r ↦ vecDFT (fun s ↦ A.eigenmatrix hA j r s) l) =
        (sliceBasis A hA l (finCardIdx j)).ofLp :=
      fourierCol_eigenmatrix A hA j l
    rw [hcol]
    have hi : ((fourierSlice A l).toEuclideanLin (sliceBasis A hA l (finCardIdx j))).ofLp i =
        (((isTHermitian_iff_fourierSlice A).mp hA l).eigenvalues₀ (finCardIdx j) : ℂ) *
          (sliceBasis A hA l (finCardIdx j)).ofLp i := by
      simp [sliceBasis, Matrix.IsHermitian.eigenvalues₀]
    exact hi

/-- The Rayleigh quotient of `A` at `A.eigenmatrix hA j` equals `A.eigentuple hA j`. -/
theorem rayleighQuotient_eigenmatrix {m p : ℕ} [NeZero p] (A : TTensor m m p)
    (hA : A.IsTHermitian) (j : Fin m) :
    A.rayleighQuotient (A.eigenmatrix hA j) = A.eigentuple hA j := by
  have hinv := isVecInvertible_quadForm_eigenmatrix A hA j
  apply vecDFT_injective p
  ext l
  rw [vecDFT_rayleighQuotient A hinv l, vecDFT_eigentuple, fourierCol_eigenmatrix,
    star_dotProduct_self_eq_norm_sq]
  have h1 : ‖WithLp.toLp 2 (sliceBasis A hA l (finCardIdx j)).ofLp‖ = 1 :=
    (sliceBasis A hA l).norm_eq_one (finCardIdx j)
  rw [h1, one_pow, Complex.ofReal_one, div_one]
  have hmv : fourierSlice A l *ᵥ (sliceBasis A hA l (finCardIdx j)).ofLp =
      (((isTHermitian_iff_fourierSlice A).mp hA l).eigenvalues₀ (finCardIdx j) : ℂ) •
        (sliceBasis A hA l (finCardIdx j)).ofLp := by
    ext i
    have hi : ((fourierSlice A l).toEuclideanLin (sliceBasis A hA l (finCardIdx j))).ofLp i =
        (((isTHermitian_iff_fourierSlice A).mp hA l).eigenvalues₀ (finCardIdx j) : ℂ) *
          (sliceBasis A hA l (finCardIdx j)).ofLp i := by
      simp [sliceBasis, Matrix.IsHermitian.eigenvalues₀]
    exact hi
  rw [hmv, dotProduct_smul, smul_eq_mul, star_dotProduct_self_eq_norm_sq, h1, one_pow,
    Complex.ofReal_one, mul_one]
  rfl

private noncomputable def eigenSliceSubspace {m p : ℕ} [NeZero p] (A : TTensor m m p)
    (hA : A.IsTHermitian) (I : Finset (Fin m)) (l : Fin p) : Submodule ℂ (Fin m → ℂ) :=
  Submodule.map (WithLp.linearEquiv 2 ℂ (Fin m → ℂ)).toLinearMap
    ((sliceBasis A hA l).spanIndices ↑(I.image finCardIdx))

private lemma finrank_eigenSliceSubspace {m p : ℕ} [NeZero p] (A : TTensor m m p)
    (hA : A.IsTHermitian) (I : Finset (Fin m)) (l : Fin p) :
    Module.finrank ℂ (eigenSliceSubspace A hA I l) = I.card := by
  rw [eigenSliceSubspace, LinearEquiv.finrank_map_eq, (sliceBasis A hA l).finrank_spanIndices,
    Finset.card_image_of_injective I (finCardIdx_injective m)]

private lemma eigenmatrix_mem_eigenSliceSubspace {m p : ℕ} [NeZero p] (A : TTensor m m p)
    (hA : A.IsTHermitian) (I : Finset (Fin m)) {j : Fin m} (hj : j ∈ I) :
    A.eigenmatrix hA j ∈ fourierSliceSubspace (eigenSliceSubspace A hA I) := by
  intro l
  rw [fourierCol_eigenmatrix]
  refine ⟨sliceBasis A hA l (finCardIdx j), ?_, rfl⟩
  exact (sliceBasis A hA l).mem_spanIndices_of_mem
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem finCardIdx hj))

private lemma fourierSliceSubspace_eigenSlice_eq_span {m p : ℕ} [NeZero p] (A : TTensor m m p)
    (hA : A.IsTHermitian) (I : Finset (Fin m)) :
    fourierSliceSubspace (eigenSliceSubspace A hA I) =
      Submodule.span ℂ
        {Y : Matrix (Fin m) (Fin p) ℂ |
          ∃ (j : Fin m) (_ : j ∈ I) (s : Fin p),
            Y = circAction (Pi.single s (1 : ℂ)) (A.eigenmatrix hA j)} := by
  set G : Set (Matrix (Fin m) (Fin p) ℂ) :=
    {Y | ∃ (j : Fin m) (_ : j ∈ I) (s : Fin p),
      Y = circAction (Pi.single s (1 : ℂ)) (A.eigenmatrix hA j)}
  refine le_antisymm ?_ ?_
  · have hcirc_mem : ∀ (j : Fin m) (_ : j ∈ I) (d : Fin p → ℂ),
        circAction d (A.eigenmatrix hA j) ∈ Submodule.span ℂ G := by
      intro j hj d
      have hd : d = ∑ s : Fin p, d s • Pi.single s (1 : ℂ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      rw [hd, circAction_sum_left]
      refine Submodule.sum_mem _ fun s _ ↦ ?_
      rw [circAction_smul_left]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, s, rfl⟩)
    intro X hX
    let Z : Matrix (Fin m) (Fin p) ℂ :=
      ∑ l : Fin p, ∑ j ∈ I,
        ((sliceBasis A hA l).repr (WithLp.toLp 2 (fourierCol X l)) (finCardIdx j)) •
          circAction (vecIDFT (Pi.single l (1 : ℂ))) (A.eigenmatrix hA j)
    have hZmem : Z ∈ Submodule.span ℂ G :=
      Submodule.sum_mem _ fun l _ ↦ Submodule.sum_mem _ fun j hj ↦
        Submodule.smul_mem _ _ (hcirc_mem j hj _)
    have hZX : Z = X := by
      apply fourierCol_injective
      ext k i
      have hcol_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin m) (Fin p) ℂ),
          fourierCol (∑ a ∈ s, f a) k = ∑ a ∈ s, fourierCol (f a) k := by
        intro ι s f
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      have hZk : fourierCol Z k =
          ∑ j ∈ I, ((sliceBasis A hA k).repr (WithLp.toLp 2 (fourierCol X k)) (finCardIdx j)) •
            (sliceBasis A hA k (finCardIdx j)).ofLp := by
        dsimp only [Z]
        rw [hcol_sum, Finset.sum_eq_single k]
        · rw [hcol_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [fourierCol_smul, fourierCol_circAction, vecDFT_vecIDFT, Pi.single_eq_same,
            one_smul, fourierCol_eigenmatrix]
        · intro l _ hlk
          rw [hcol_sum]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [fourierCol_smul, fourierCol_circAction, vecDFT_vecIDFT,
            Pi.single_eq_of_ne (Ne.symm hlk), zero_smul, smul_zero]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      have hx_mem : WithLp.toLp 2 (fourierCol X k) ∈
          (sliceBasis A hA k).spanIndices ↑(I.image finCardIdx) := by
        rcases hX k with ⟨v, hv, hveq⟩
        have hv' : WithLp.toLp 2 (fourierCol X k) = v := by
          ext r; exact (congrFun hveq r).symm
        rwa [hv']
      have hrepr := ((sliceBasis A hA k).sum_repr (WithLp.toLp 2 (fourierCol X k))).symm
      have hsum_eq :
          ∑ r : Fin (Fintype.card (Fin m)),
              ((sliceBasis A hA k).repr (WithLp.toLp 2 (fourierCol X k)) r) •
                sliceBasis A hA k r =
            ∑ j ∈ I,
              ((sliceBasis A hA k).repr (WithLp.toLp 2 (fourierCol X k)) (finCardIdx j)) •
                sliceBasis A hA k (finCardIdx j) := by
        rw [← Finset.sum_subset (Finset.subset_univ (I.image finCardIdx))]
        · exact Finset.sum_image (fun a _ b _ h ↦ finCardIdx_injective m h)
        · intro r _ hr
          have h0 := (sliceBasis A hA k).repr_eq_zero_of_mem_spanIndices hx_mem
            (by simpa using hr)
          rw [h0, zero_smul]
      rw [hsum_eq] at hrepr
      rw [hZk]
      have hi := congrArg (fun v : EuclideanSpace ℂ (Fin m) ↦ v i) hrepr
      simpa [Finset.sum_apply] using hi.symm
    rwa [← hZX]
  · refine Submodule.span_le.mpr ?_
    rintro Y ⟨j, hj, s, rfl⟩
    exact isShiftInvariant_fourierSliceSubspace _ (Pi.single s 1) (A.eigenmatrix hA j)
      (eigenmatrix_mem_eigenSliceSubspace A hA I hj)

private lemma rayleigh_re_ge_of_mem_spanIndices {m p : ℕ} [NeZero p] (A : TTensor m m p)
    (hA : A.IsTHermitian) {I : Finset (Fin m)} {k : Fin m}
    (hkI : ∀ j ∈ I, j ≤ k) {X : Matrix (Fin m) (Fin p) ℂ}
    (hXmem : X ∈ fourierSliceSubspace (eigenSliceSubspace A hA I))
    (hXinv : IsVecInvertible (quadForm (idTensor m p) X)) :
    fourierLE (A.eigentuple hA k) (A.rayleighQuotient X) := by
  rw [fourierLE_iff]
  refine ⟨fun l ↦ ⟨by simp [vecDFT_eigentuple], vecDFT_rayleighQuotient_im_eq_zero hA hXinv l⟩,
    fun l ↦ ?_⟩
  rw [vecDFT_eigentuple, Complex.ofReal_re, vecDFT_rayleighQuotient_re hA hXinv l]
  have hcol_ne : fourierCol X l ≠ 0 := (isVecInvertible_quadForm_idTensor_iff X).mp hXinv l
  have hnorm_pos : 0 < ‖WithLp.toLp 2 (fourierCol X l)‖ ^ 2 := by
    have hne : WithLp.toLp 2 (fourierCol X l) ≠ 0 := fun h ↦
      hcol_ne (funext fun i ↦ congrArg (fun v : EuclideanSpace ℂ (Fin m) ↦ v i) h)
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [le_div_iff₀ hnorm_pos]
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    ((isTHermitian_iff_fourierSlice A).mp hA l)
  have hx_mem : WithLp.toLp 2 (fourierCol X l) ∈
      (sliceBasis A hA l).spanIndices ↑(I.image finCardIdx) := by
    rcases hXmem l with ⟨v, hv, hveq⟩
    have hv' : WithLp.toLp 2 (fourierCol X l) = v := by
      ext r; exact (congrFun hveq r).symm
    rwa [hv']
  have hle := hT.le_re_inner_apply_self_of_mem_spanIndices finrank_euclideanSpace
    (s := ↑(I.image finCardIdx)) (c := hT.eigenvalues finrank_euclideanSpace (finCardIdx k))
    (fun r hr ↦ by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hr) with ⟨j, hjI, rfl⟩
      exact hT.eigenvalues_antitone finrank_euclideanSpace (hkI j hjI))
    hx_mem
  simpa [Matrix.IsHermitian.eigenvalues₀, finCardIdx] using hle

private lemma rayleigh_re_le_of_mem_spanIndices {m p : ℕ} [NeZero p] (A : TTensor m m p)
    (hA : A.IsTHermitian) {I : Finset (Fin m)} {k : Fin m}
    (hkI : ∀ j ∈ I, k ≤ j) {X : Matrix (Fin m) (Fin p) ℂ}
    (hXmem : X ∈ fourierSliceSubspace (eigenSliceSubspace A hA I))
    (hXinv : IsVecInvertible (quadForm (idTensor m p) X)) :
    fourierLE (A.rayleighQuotient X) (A.eigentuple hA k) := by
  rw [fourierLE_iff]
  refine ⟨fun l ↦ ⟨vecDFT_rayleighQuotient_im_eq_zero hA hXinv l, by simp [vecDFT_eigentuple]⟩,
    fun l ↦ ?_⟩
  rw [vecDFT_eigentuple, Complex.ofReal_re, vecDFT_rayleighQuotient_re hA hXinv l]
  have hcol_ne : fourierCol X l ≠ 0 := (isVecInvertible_quadForm_idTensor_iff X).mp hXinv l
  have hnorm_pos : 0 < ‖WithLp.toLp 2 (fourierCol X l)‖ ^ 2 := by
    have hne : WithLp.toLp 2 (fourierCol X l) ≠ 0 := fun h ↦
      hcol_ne (funext fun i ↦ congrArg (fun v : EuclideanSpace ℂ (Fin m) ↦ v i) h)
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [div_le_iff₀ hnorm_pos]
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    ((isTHermitian_iff_fourierSlice A).mp hA l)
  have hx_mem : WithLp.toLp 2 (fourierCol X l) ∈
      (sliceBasis A hA l).spanIndices ↑(I.image finCardIdx) := by
    rcases hXmem l with ⟨v, hv, hveq⟩
    have hv' : WithLp.toLp 2 (fourierCol X l) = v := by
      ext r; exact (congrFun hveq r).symm
    rwa [hv']
  have hle := hT.re_inner_apply_self_le_of_mem_spanIndices finrank_euclideanSpace
    (s := ↑(I.image finCardIdx)) (c := hT.eigenvalues finrank_euclideanSpace (finCardIdx k))
    (fun r hr ↦ by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hr) with ⟨j, hjI, rfl⟩
      exact hT.eigenvalues_antitone finrank_euclideanSpace (hkI j hjI))
    hx_mem
  simpa [Matrix.IsHermitian.eigenvalues₀, finCardIdx] using hle

/-- **Theorem 1.8 (Courant–Fischer max-min, attainment on the top `k + 1` eigen-subspace)**:
The Fourier-decomposable subspace `S_k = span {U_j^{[s]} | j ≤ k, s : Fin p}` has slice
dimension `k + 1` and total `ℂ`-dimension `(k + 1) * p`; every invertible `X ∈ S_k` satisfies
`A.eigentuple hA k ≤_F A.rayleighQuotient X`, with equality at `X = A.eigenmatrix hA k`. -/
theorem courant_fischer_lower_bound_of_eigenSubspace {m p : ℕ} [NeZero p]
    (A : TTensor m m p) (hA : A.IsTHermitian) (k : Fin m) :
    ∃ S : Fin p → Submodule ℂ (Fin m → ℂ),
      (∀ l : Fin p, Module.finrank ℂ (S l) = (k : ℕ) + 1) ∧
      Module.finrank ℂ (fourierSliceSubspace S) = ((k : ℕ) + 1) * p ∧
      fourierSliceSubspace S =
        Submodule.span ℂ
          {Y : Matrix (Fin m) (Fin p) ℂ |
            ∃ (j : Fin m) (_ : j ≤ k) (s : Fin p),
              Y = circAction (Pi.single s (1 : ℂ)) (A.eigenmatrix hA j)} ∧
      (∀ X ∈ fourierSliceSubspace S, IsVecInvertible (quadForm (idTensor m p) X) →
        fourierLE (A.eigentuple hA k) (A.rayleighQuotient X)) ∧
      (∃ X ∈ fourierSliceSubspace S, IsVecInvertible (quadForm (idTensor m p) X) ∧
        A.rayleighQuotient X = A.eigentuple hA k) := by
  let S := eigenSliceSubspace A hA (Finset.Iic k)
  have hSdim : ∀ l : Fin p, Module.finrank ℂ (S l) = (k : ℕ) + 1 := fun l ↦ by
    rw [finrank_eigenSliceSubspace, Fin.card_Iic]
  refine ⟨S, hSdim, finrank_fourierSliceSubspace_const S hSdim, ?_, ?_, ?_⟩
  · simpa [Finset.mem_Iic] using fourierSliceSubspace_eigenSlice_eq_span A hA (Finset.Iic k)
  · intro X hXmem hXinv
    exact rayleigh_re_ge_of_mem_spanIndices A hA (fun j hj ↦ Finset.mem_Iic.mp hj) hXmem hXinv
  · exact ⟨A.eigenmatrix hA k,
      eigenmatrix_mem_eigenSliceSubspace A hA (Finset.Iic k) (Finset.mem_Iic.mpr le_rfl),
      isVecInvertible_quadForm_eigenmatrix A hA k, rayleighQuotient_eigenmatrix A hA k⟩

/-- **Theorem 1.8 (Courant–Fischer max-min, upper bound over every Fourier-decomposable subspace of
slice dimension `k + 1`)**: Every `fourierSliceSubspace S` with `∀ l, finrank ℂ (S l) = k + 1`
contains an invertible `X` with `A.rayleighQuotient X ≤_F A.eigentuple hA k`. -/
theorem courant_fischer_upper_bound_forall_subspace {m p : ℕ} [NeZero p]
    (A : TTensor m m p) (hA : A.IsTHermitian) (k : Fin m)
    (S : Fin p → Submodule ℂ (Fin m → ℂ))
    (hS : ∀ l : Fin p, Module.finrank ℂ (S l) = (k : ℕ) + 1) :
    (∃ X ∈ fourierSliceSubspace S, IsVecInvertible (quadForm (idTensor m p) X) ∧
      fourierLE (A.rayleighQuotient X) (A.eigentuple hA k)) ∧
    (∀ v : Fin p → ℂ,
      (∀ X ∈ fourierSliceSubspace S, IsVecInvertible (quadForm (idTensor m p) X) →
        fourierLE v (A.rayleighQuotient X)) →
      fourierLE v (A.eigentuple hA k)) := by
  have hex : ∀ l : Fin p, ∃ x : EuclideanSpace ℂ (Fin m),
      x.ofLp ∈ S l ∧ ‖x‖ = 1 ∧
        RCLike.re ⟪(fourierSlice A l).toEuclideanLin x, x⟫_ℂ ≤
          ((isTHermitian_iff_fourierSlice A).mp hA l).eigenvalues₀ (finCardIdx k) := by
    intro l
    let V : Submodule ℂ (EuclideanSpace ℂ (Fin m)) :=
      Submodule.map (WithLp.linearEquiv 2 ℂ (Fin m → ℂ)).symm.toLinearMap (S l)
    have hVdim : Module.finrank ℂ V = (finCardIdx k : ℕ) + 1 := by
      rw [LinearEquiv.finrank_map_eq, hS l, finCardIdx_val]
    have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
      ((isTHermitian_iff_fourierSlice A).mp hA l)
    obtain ⟨x, hxV, hx1, hxle⟩ :=
      hT.exists_unit_vector_re_inner_le_eigenvalue finrank_euclideanSpace (finCardIdx k) V hVdim
    have hxS : x.ofLp ∈ S l := by
      rcases hxV with ⟨v, hv, rfl⟩
      exact hv
    exact ⟨x, hxS, hx1, hxle⟩
  choose x hxS hx1 hxle using hex
  let X : Matrix (Fin m) (Fin p) ℂ := ofFourierCol fun l ↦ (x l).ofLp
  have hXmem : X ∈ fourierSliceSubspace S := fun l ↦ by
    rw [fourierCol_ofFourierCol]; exact hxS l
  have hXinv : IsVecInvertible (quadForm (idTensor m p) X) := by
    rw [isVecInvertible_quadForm_idTensor_iff]
    intro l h0
    rw [fourierCol_ofFourierCol] at h0
    have hz : x l = 0 := by ext i; exact congrFun h0 i
    have h1 := hx1 l
    rw [hz, norm_zero] at h1
    norm_num at h1
  have hXle : fourierLE (A.rayleighQuotient X) (A.eigentuple hA k) := by
    rw [fourierLE_iff]
    refine ⟨fun l ↦ ⟨vecDFT_rayleighQuotient_im_eq_zero hA hXinv l, by simp [vecDFT_eigentuple]⟩,
      fun l ↦ ?_⟩
    rw [vecDFT_eigentuple, Complex.ofReal_re, vecDFT_rayleighQuotient_re hA hXinv l]
    have hcol : WithLp.toLp 2 (fourierCol X l) = x l := by
      ext i; simp [X]
    rw [hcol, hx1 l, one_pow, div_one]
    exact hxle l
  refine ⟨⟨X, hXmem, hXinv, hXle⟩, fun v hv ↦ ?_⟩
  have h1 := (fourierLE_iff v (A.rayleighQuotient X)).mp (hv X hXmem hXinv)
  have h2 := (fourierLE_iff (A.rayleighQuotient X) (A.eigentuple hA k)).mp hXle
  rw [fourierLE_iff]
  exact ⟨fun l ↦ ⟨(h1.1 l).1, (h2.1 l).2⟩, fun l ↦ (h1.2 l).trans (h2.2 l)⟩

/-- **Theorem 1.8 (Courant–Fischer min-max, attainment on the bottom `m - k` eigen-subspace)**:
The Fourier-decomposable subspace `T_k = span {U_j^{[s]} | k ≤ j, s : Fin p}` has slice
dimension `m - k` and total `ℂ`-dimension `(m - k) * p`; every invertible `X ∈ T_k` satisfies
`A.rayleighQuotient X ≤_F A.eigentuple hA k`, with equality at `X = A.eigenmatrix hA k`. -/
theorem courant_fischer_min_max_upper_bound_of_eigenSubspace {m p : ℕ} [NeZero p]
    (A : TTensor m m p) (hA : A.IsTHermitian) (k : Fin m) :
    ∃ T : Fin p → Submodule ℂ (Fin m → ℂ),
      (∀ l : Fin p, Module.finrank ℂ (T l) = m - (k : ℕ)) ∧
      Module.finrank ℂ (fourierSliceSubspace T) = (m - (k : ℕ)) * p ∧
      fourierSliceSubspace T =
        Submodule.span ℂ
          {Y : Matrix (Fin m) (Fin p) ℂ |
            ∃ (j : Fin m) (_ : k ≤ j) (s : Fin p),
              Y = circAction (Pi.single s (1 : ℂ)) (A.eigenmatrix hA j)} ∧
      (∀ X ∈ fourierSliceSubspace T, IsVecInvertible (quadForm (idTensor m p) X) →
        fourierLE (A.rayleighQuotient X) (A.eigentuple hA k)) ∧
      (∃ X ∈ fourierSliceSubspace T, IsVecInvertible (quadForm (idTensor m p) X) ∧
        A.rayleighQuotient X = A.eigentuple hA k) := by
  let T := eigenSliceSubspace A hA (Finset.Ici k)
  have hTdim : ∀ l : Fin p, Module.finrank ℂ (T l) = m - (k : ℕ) := fun l ↦ by
    rw [finrank_eigenSliceSubspace, Fin.card_Ici]
  refine ⟨T, hTdim, finrank_fourierSliceSubspace_const T hTdim, ?_, ?_, ?_⟩
  · simpa [Finset.mem_Ici] using fourierSliceSubspace_eigenSlice_eq_span A hA (Finset.Ici k)
  · intro X hXmem hXinv
    exact rayleigh_re_le_of_mem_spanIndices A hA (fun j hj ↦ Finset.mem_Ici.mp hj) hXmem hXinv
  · exact ⟨A.eigenmatrix hA k,
      eigenmatrix_mem_eigenSliceSubspace A hA (Finset.Ici k) (Finset.mem_Ici.mpr le_rfl),
      isVecInvertible_quadForm_eigenmatrix A hA k, rayleighQuotient_eigenmatrix A hA k⟩

/-- **Theorem 1.8 (Courant–Fischer min-max, lower bound over every Fourier-decomposable subspace of
slice dimension `m - k`)**: Every `fourierSliceSubspace T` with `∀ l, finrank ℂ (T l) = m - k`
contains an invertible `X` with `A.eigentuple hA k ≤_F A.rayleighQuotient X`. -/
theorem courant_fischer_min_max_lower_bound_forall_subspace {m p : ℕ} [NeZero p]
    (A : TTensor m m p) (hA : A.IsTHermitian) (k : Fin m)
    (T : Fin p → Submodule ℂ (Fin m → ℂ))
    (hT : ∀ l : Fin p, Module.finrank ℂ (T l) = m - (k : ℕ)) :
    (∃ X ∈ fourierSliceSubspace T, IsVecInvertible (quadForm (idTensor m p) X) ∧
      fourierLE (A.eigentuple hA k) (A.rayleighQuotient X)) ∧
    (∀ v : Fin p → ℂ,
      (∀ X ∈ fourierSliceSubspace T, IsVecInvertible (quadForm (idTensor m p) X) →
        fourierLE (A.rayleighQuotient X) v) →
      fourierLE (A.eigentuple hA k) v) := by
  have hex : ∀ l : Fin p, ∃ x : EuclideanSpace ℂ (Fin m),
      x.ofLp ∈ T l ∧ ‖x‖ = 1 ∧
        ((isTHermitian_iff_fourierSlice A).mp hA l).eigenvalues₀ (finCardIdx k) ≤
          RCLike.re ⟪(fourierSlice A l).toEuclideanLin x, x⟫_ℂ := by
    intro l
    let V : Submodule ℂ (EuclideanSpace ℂ (Fin m)) :=
      Submodule.map (WithLp.linearEquiv 2 ℂ (Fin m → ℂ)).symm.toLinearMap (T l)
    let W : Submodule ℂ (EuclideanSpace ℂ (Fin m)) :=
      (sliceBasis A hA l).spanIndices ↑(Finset.Iic (finCardIdx k))
    have hVdim : Module.finrank ℂ V = m - (k : ℕ) := by
      rw [LinearEquiv.finrank_map_eq, hT l]
    have hWdim : Module.finrank ℂ W = (k : ℕ) + 1 := by
      rw [(sliceBasis A hA l).finrank_spanIndices, Fin.card_Iic, finCardIdx_val]
    have hE : Module.finrank ℂ (EuclideanSpace ℂ (Fin m)) = m := by
      rw [finrank_euclideanSpace, Fintype.card_fin]
    have hlt : Module.finrank ℂ (EuclideanSpace ℂ (Fin m)) <
        Module.finrank ℂ V + Module.finrank ℂ W := by
      rw [hE, hVdim, hWdim]
      have hk : (k : ℕ) < m := k.2
      omega
    have hinf : V ⊓ W ≠ ⊥ := Submodule.inf_ne_bot_of_finrank_lt hlt
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
    obtain ⟨hzV, hzW⟩ := Submodule.mem_inf.mp hz
    have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
    let x : EuclideanSpace ℂ (Fin m) := ((‖z‖⁻¹ : ℝ) : ℂ) • z
    have hx1 : ‖x‖ = 1 := by
      simp [x, norm_smul, inv_mul_cancel₀ hzn]
    have hxV : x ∈ V := V.smul_mem _ hzV
    have hxW : x ∈ W := W.smul_mem _ hzW
    have hxT : x.ofLp ∈ T l := by
      rcases hxV with ⟨v, hv, hveq⟩
      rw [← hveq]; exact hv
    have hSym := Matrix.isSymmetric_toEuclideanLin_iff.mpr
      ((isTHermitian_iff_fourierSlice A).mp hA l)
    have hle := hSym.le_re_inner_apply_self_of_mem_spanIndices finrank_euclideanSpace
      (s := ↑(Finset.Iic (finCardIdx k)))
      (c := hSym.eigenvalues finrank_euclideanSpace (finCardIdx k))
      (fun r hr ↦ hSym.eigenvalues_antitone finrank_euclideanSpace (by simpa using hr))
      hxW
    rw [hx1, one_pow, mul_one] at hle
    exact ⟨x, hxT, hx1, hle⟩
  choose x hxT hx1 hxge using hex
  let X : Matrix (Fin m) (Fin p) ℂ := ofFourierCol fun l ↦ (x l).ofLp
  have hXmem : X ∈ fourierSliceSubspace T := fun l ↦ by
    rw [fourierCol_ofFourierCol]; exact hxT l
  have hXinv : IsVecInvertible (quadForm (idTensor m p) X) := by
    rw [isVecInvertible_quadForm_idTensor_iff]
    intro l h0
    rw [fourierCol_ofFourierCol] at h0
    have hz : x l = 0 := by ext i; exact congrFun h0 i
    have h1 := hx1 l
    rw [hz, norm_zero] at h1
    norm_num at h1
  have hXge : fourierLE (A.eigentuple hA k) (A.rayleighQuotient X) := by
    rw [fourierLE_iff]
    refine ⟨fun l ↦ ⟨by simp [vecDFT_eigentuple], vecDFT_rayleighQuotient_im_eq_zero hA hXinv l⟩,
      fun l ↦ ?_⟩
    rw [vecDFT_eigentuple, Complex.ofReal_re, vecDFT_rayleighQuotient_re hA hXinv l]
    have hcol : WithLp.toLp 2 (fourierCol X l) = x l := by
      ext i; simp [X]
    rw [hcol, hx1 l, one_pow, div_one]
    exact hxge l
  refine ⟨⟨X, hXmem, hXinv, hXge⟩, fun v hv ↦ ?_⟩
  have h1 := (fourierLE_iff (A.eigentuple hA k) (A.rayleighQuotient X)).mp hXge
  have h2 := (fourierLE_iff (A.rayleighQuotient X) v).mp (hv X hXmem hXinv)
  rw [fourierLE_iff]
  exact ⟨fun l ↦ ⟨(h1.1 l).1, (h2.1 l).2⟩, fun l ↦ (h1.2 l).trans (h2.2 l)⟩

/-- **Theorem 1.8 (Courant–Fischer max-min theorem under the T-product, tube order form)**:
Combines attainment on the top `k + 1` eigen-subspace with the upper bound over every
Fourier-decomposable subspace of slice dimension `k + 1`. -/
theorem courant_fischer_max_min {m p : ℕ} [NeZero p]
    (A : TTensor m m p) (hA : A.IsTHermitian) (k : Fin m) :
    (∃ S : Fin p → Submodule ℂ (Fin m → ℂ),
      (∀ l : Fin p, Module.finrank ℂ (S l) = (k : ℕ) + 1) ∧
      (∀ X ∈ fourierSliceSubspace S, IsVecInvertible (quadForm (idTensor m p) X) →
        fourierLE (A.eigentuple hA k) (A.rayleighQuotient X)) ∧
      (∃ X ∈ fourierSliceSubspace S, IsVecInvertible (quadForm (idTensor m p) X) ∧
        A.rayleighQuotient X = A.eigentuple hA k)) ∧
    (∀ S : Fin p → Submodule ℂ (Fin m → ℂ),
      (∀ l : Fin p, Module.finrank ℂ (S l) = (k : ℕ) + 1) →
      ∃ X ∈ fourierSliceSubspace S, IsVecInvertible (quadForm (idTensor m p) X) ∧
        fourierLE (A.rayleighQuotient X) (A.eigentuple hA k)) := by
  obtain ⟨S, hSdim, _, _, hge, hatt⟩ := courant_fischer_lower_bound_of_eigenSubspace A hA k
  exact ⟨⟨S, hSdim, hge, hatt⟩, fun S' hS' ↦
    (courant_fischer_upper_bound_forall_subspace A hA k S' hS').1⟩

/-- **Theorem 1.8 (Courant–Fischer min-max theorem under the T-product, tube order form)**:
Combines attainment on the bottom `m - k` eigen-subspace with the lower bound over every
Fourier-decomposable subspace of slice dimension `m - k`. -/
theorem courant_fischer_min_max {m p : ℕ} [NeZero p]
    (A : TTensor m m p) (hA : A.IsTHermitian) (k : Fin m) :
    (∃ T : Fin p → Submodule ℂ (Fin m → ℂ),
      (∀ l : Fin p, Module.finrank ℂ (T l) = m - (k : ℕ)) ∧
      (∀ X ∈ fourierSliceSubspace T, IsVecInvertible (quadForm (idTensor m p) X) →
        fourierLE (A.rayleighQuotient X) (A.eigentuple hA k)) ∧
      (∃ X ∈ fourierSliceSubspace T, IsVecInvertible (quadForm (idTensor m p) X) ∧
        A.rayleighQuotient X = A.eigentuple hA k)) ∧
    (∀ T : Fin p → Submodule ℂ (Fin m → ℂ),
      (∀ l : Fin p, Module.finrank ℂ (T l) = m - (k : ℕ)) →
      ∃ X ∈ fourierSliceSubspace T, IsVecInvertible (quadForm (idTensor m p) X) ∧
        fourierLE (A.eigentuple hA k) (A.rayleighQuotient X)) := by
  obtain ⟨T, hTdim, _, _, hle, hatt⟩ := courant_fischer_min_max_upper_bound_of_eigenSubspace A hA k
  exact ⟨⟨T, hTdim, hle, hatt⟩, fun T' hT' ↦
    (courant_fischer_min_max_lower_bound_forall_subspace A hA k T' hT').1⟩

private lemma rayleigh_re_bounds {m p : ℕ} [NeZero p] [NeZero m] {A : TTensor m m p}
    (hA : A.IsTHermitian) {X : Matrix (Fin m) (Fin p) ℂ}
    (hXinv : IsVecInvertible (quadForm (idTensor m p) X)) (l : Fin p) :
    ((isTHermitian_iff_fourierSlice A).mp hA l).minEigenvalue ≤
      (vecDFT (A.rayleighQuotient X) l).re ∧
    (vecDFT (A.rayleighQuotient X) l).re ≤
      ((isTHermitian_iff_fourierSlice A).mp hA l).maxEigenvalue := by
  have hk := (isTHermitian_iff_fourierSlice A).mp hA l
  have hcol_ne : fourierCol X l ≠ 0 := (isVecInvertible_quadForm_idTensor_iff X).mp hXinv l
  let v : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 (fourierCol X l)
  have hnorm_pos : 0 < ‖v‖ ^ 2 := by
    have hne : v ≠ 0 := fun h ↦
      hcol_ne (funext fun i ↦ congrArg (fun w : EuclideanSpace ℂ (Fin m) ↦ w i) h)
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [vecDFT_rayleighQuotient_re hA hXinv l]
  have hsym : RCLike.re ⟪(fourierSlice A l).toEuclideanLin v, v⟫_ℂ =
      RCLike.re ⟪v, (fourierSlice A l).toEuclideanLin v⟫_ℂ := by
    change (⟪(fourierSlice A l).toEuclideanLin v, v⟫_ℂ).re =
      (⟪v, (fourierSlice A l).toEuclideanLin v⟫_ℂ).re
    rw [← inner_conj_symm, Complex.conj_re]
  rw [hsym]
  exact ⟨(le_div_iff₀ hnorm_pos).mpr (hk.minEigenvalue_mul_norm_sq_le_re_inner v),
    (div_le_iff₀ hnorm_pos).mpr (hk.re_inner_le_maxEigenvalue_mul_norm_sq v)⟩

/-- **Theorem 1.8 (explicit `⨆`–`⨅` Fourier-coordinate identity)**: For every `k : Fin m` and
frequency `l : Fin p`, the `l`-th DFT mode of `A.eigentuple hA k` equals the `⨆` over
Fourier-decomposable subspaces of slice dimension `k + 1` of the `⨅` of the `l`-th DFT mode of
the Rayleigh quotient. -/
theorem courant_fischer_max_min_vecDFT {m p : ℕ} [NeZero p]
    (A : TTensor m m p) (hA : A.IsTHermitian) (k : Fin m) (l : Fin p) :
    (vecDFT (A.eigentuple hA k) l).re =
      ⨆ S : {S : Fin p → Submodule ℂ (Fin m → ℂ) //
          ∀ l' : Fin p, Module.finrank ℂ (S l') = (k : ℕ) + 1},
        ⨅ X : {X : Matrix (Fin m) (Fin p) ℂ //
            X ∈ fourierSliceSubspace S.1 ∧ IsVecInvertible (quadForm (idTensor m p) X)},
          (vecDFT (A.rayleighQuotient X.1) l).re := by
  have : NeZero m := ⟨Nat.ne_of_gt k.pos⟩
  obtain ⟨⟨S₀, hS₀dim, hS₀ge, _⟩, hupper⟩ := courant_fischer_max_min A hA k
  have : Nonempty {S : Fin p → Submodule ℂ (Fin m → ℂ) //
      ∀ l' : Fin p, Module.finrank ℂ (S l') = (k : ℕ) + 1} := ⟨⟨S₀, hS₀dim⟩⟩
  have hinner_bdd : ∀ S : {S : Fin p → Submodule ℂ (Fin m → ℂ) //
      ∀ l' : Fin p, Module.finrank ℂ (S l') = (k : ℕ) + 1},
      BddBelow (Set.range fun X : {X : Matrix (Fin m) (Fin p) ℂ //
          X ∈ fourierSliceSubspace S.1 ∧ IsVecInvertible (quadForm (idTensor m p) X)} ↦
        (vecDFT (A.rayleighQuotient X.1) l).re) := fun S ↦
    ⟨((isTHermitian_iff_fourierSlice A).mp hA l).minEigenvalue, by
      rintro _ ⟨X, rfl⟩; exact (rayleigh_re_bounds hA X.2.2 l).1⟩
  have houter_le : ∀ S : {S : Fin p → Submodule ℂ (Fin m → ℂ) //
      ∀ l' : Fin p, Module.finrank ℂ (S l') = (k : ℕ) + 1},
      (⨅ X : {X : Matrix (Fin m) (Fin p) ℂ //
          X ∈ fourierSliceSubspace S.1 ∧ IsVecInvertible (quadForm (idTensor m p) X)},
        (vecDFT (A.rayleighQuotient X.1) l).re) ≤ (vecDFT (A.eigentuple hA k) l).re := fun S ↦ by
    obtain ⟨X, hXmem, hXinv, hXle⟩ := hupper S.1 S.2
    exact (ciInf_le (hinner_bdd S) ⟨X, hXmem, hXinv⟩).trans
      (((fourierLE_iff _ _).mp hXle).2 l)
  refine le_antisymm ?_ (ciSup_le houter_le)
  have hbdd_outer : BddAbove (Set.range fun S : {S : Fin p → Submodule ℂ (Fin m → ℂ) //
      ∀ l' : Fin p, Module.finrank ℂ (S l') = (k : ℕ) + 1} ↦
      ⨅ X : {X : Matrix (Fin m) (Fin p) ℂ //
          X ∈ fourierSliceSubspace S.1 ∧ IsVecInvertible (quadForm (idTensor m p) X)},
        (vecDFT (A.rayleighQuotient X.1) l).re) :=
    ⟨(vecDFT (A.eigentuple hA k) l).re, by rintro _ ⟨S, rfl⟩; exact houter_le S⟩
  refine le_ciSup_of_le hbdd_outer ⟨S₀, hS₀dim⟩ ?_
  have : Nonempty {X : Matrix (Fin m) (Fin p) ℂ //
      X ∈ fourierSliceSubspace S₀ ∧ IsVecInvertible (quadForm (idTensor m p) X)} := by
    obtain ⟨X, hXmem, hXinv, _⟩ := hupper S₀ hS₀dim
    exact ⟨⟨X, hXmem, hXinv⟩⟩
  exact le_ciInf fun X ↦ ((fourierLE_iff _ _).mp (hS₀ge X.1 X.2.1 X.2.2)).2 l

/-- **Theorem 1.8 (explicit `⨅`–`⨆` Fourier-coordinate identity)**: Dual min-max identity on every
Fourier frequency `l : Fin p` over Fourier-decomposable subspaces of slice dimension `m - k`. -/
theorem courant_fischer_min_max_vecDFT {m p : ℕ} [NeZero p]
    (A : TTensor m m p) (hA : A.IsTHermitian) (k : Fin m) (l : Fin p) :
    (vecDFT (A.eigentuple hA k) l).re =
      ⨅ T : {T : Fin p → Submodule ℂ (Fin m → ℂ) //
          ∀ l' : Fin p, Module.finrank ℂ (T l') = m - (k : ℕ)},
        ⨆ X : {X : Matrix (Fin m) (Fin p) ℂ //
            X ∈ fourierSliceSubspace T.1 ∧ IsVecInvertible (quadForm (idTensor m p) X)},
          (vecDFT (A.rayleighQuotient X.1) l).re := by
  have : NeZero m := ⟨Nat.ne_of_gt k.pos⟩
  obtain ⟨⟨T₀, hT₀dim, hT₀le, _⟩, hlower⟩ := courant_fischer_min_max A hA k
  have : Nonempty {T : Fin p → Submodule ℂ (Fin m → ℂ) //
      ∀ l' : Fin p, Module.finrank ℂ (T l') = m - (k : ℕ)} := ⟨⟨T₀, hT₀dim⟩⟩
  have hinner_bdd : ∀ T : {T : Fin p → Submodule ℂ (Fin m → ℂ) //
      ∀ l' : Fin p, Module.finrank ℂ (T l') = m - (k : ℕ)},
      BddAbove (Set.range fun X : {X : Matrix (Fin m) (Fin p) ℂ //
          X ∈ fourierSliceSubspace T.1 ∧ IsVecInvertible (quadForm (idTensor m p) X)} ↦
        (vecDFT (A.rayleighQuotient X.1) l).re) := fun T ↦
    ⟨((isTHermitian_iff_fourierSlice A).mp hA l).maxEigenvalue, by
      rintro _ ⟨X, rfl⟩; exact (rayleigh_re_bounds hA X.2.2 l).2⟩
  have houter_ge : ∀ T : {T : Fin p → Submodule ℂ (Fin m → ℂ) //
      ∀ l' : Fin p, Module.finrank ℂ (T l') = m - (k : ℕ)},
      (vecDFT (A.eigentuple hA k) l).re ≤
        ⨆ X : {X : Matrix (Fin m) (Fin p) ℂ //
            X ∈ fourierSliceSubspace T.1 ∧ IsVecInvertible (quadForm (idTensor m p) X)},
          (vecDFT (A.rayleighQuotient X.1) l).re := fun T ↦ by
    obtain ⟨X, hXmem, hXinv, hXge⟩ := hlower T.1 T.2
    exact (((fourierLE_iff _ _).mp hXge).2 l).trans (le_ciSup (hinner_bdd T) ⟨X, hXmem, hXinv⟩)
  refine le_antisymm (le_ciInf houter_ge) ?_
  have hbdd_outer : BddBelow (Set.range fun T : {T : Fin p → Submodule ℂ (Fin m → ℂ) //
      ∀ l' : Fin p, Module.finrank ℂ (T l') = m - (k : ℕ)} ↦
      ⨆ X : {X : Matrix (Fin m) (Fin p) ℂ //
          X ∈ fourierSliceSubspace T.1 ∧ IsVecInvertible (quadForm (idTensor m p) X)},
        (vecDFT (A.rayleighQuotient X.1) l).re) :=
    ⟨(vecDFT (A.eigentuple hA k) l).re, by rintro _ ⟨T, rfl⟩; exact houter_ge T⟩
  refine ciInf_le_of_le hbdd_outer ⟨T₀, hT₀dim⟩ ?_
  have : Nonempty {X : Matrix (Fin m) (Fin p) ℂ //
      X ∈ fourierSliceSubspace T₀ ∧ IsVecInvertible (quadForm (idTensor m p) X)} := by
    obtain ⟨X, hXmem, hXinv, _⟩ := hlower T₀ hT₀dim
    exact ⟨⟨X, hXmem, hXinv⟩⟩
  exact ciSup_le fun X ↦ ((fourierLE_iff _ _).mp (hT₀le X.1 X.2.1 X.2.2)).2 l

/-! ### 4. Minimum/Maximum Duality (Section 5) and Joint Non-Vacuity Witness -/

/-- Negation preserves T-Hermitianity. -/
theorem TTensor.IsTHermitian.neg {m p : ℕ} {A : TTensor m m p} (hA : A.IsTHermitian) :
    (-A).IsTHermitian := by
  rw [TTensor.isTHermitian_iff_bcirc, bcirc_neg]
  exact ((TTensor.isTHermitian_iff_bcirc A).mp hA).neg

/-- **Section 5 duality**: Extreme eigentuple and eigenvalue negation duality
`d_{\min}(A) = -d_{\max}(-A)` and `λ_{\min}(A) = -λ_{\max}(-A)`. -/
theorem min_max_eigentuple_duality {m p : ℕ} [NeZero m] [NeZero p]
    (A : TTensor m m p) (hA : A.IsTHermitian) :
    A.dMin hA = -(-A).dMax hA.neg ∧ A.lambdaMin hA = -(-A).lambdaMax hA.neg :=
  ⟨A.dMin_eq_neg_dMax_neg hA, A.lambdaMin_eq_neg_lambdaMax_neg hA⟩

private lemma posDef_two_diag_off {a b c : ℝ} (ha : 0 < a - |c|) (hb : 0 < b - |c|) :
    (!![(a : ℂ), (c : ℂ); (c : ℂ), (b : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · have hquad : star x ⬝ᵥ (!![(a : ℂ), (c : ℂ); (c : ℂ), (b : ℂ)] *ᵥ x) =
        (((a * ‖x 0‖ ^ 2 + b * ‖x 1‖ ^ 2 + 2 * c * (star (x 0) * x 1).re : ℝ) : ℂ)) := by
      have h0 : star (x 0) * x 0 = ((‖x 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have h1 : star (x 1) * x 1 = ((‖x 1‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have hcross : star (x 0) * x 1 + star (x 1) * x 0 =
          ((2 * (star (x 0) * x 1).re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp <;> ring
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.star_apply]
      calc
        star (x 0) * ((a : ℂ) * x 0 + (c : ℂ) * x 1) +
            star (x 1) * ((c : ℂ) * x 0 + (b : ℂ) * x 1)
          = (a : ℂ) * (star (x 0) * x 0) + (b : ℂ) * (star (x 1) * x 1) +
              (c : ℂ) * (star (x 0) * x 1 + star (x 1) * x 0) := by ring
        _ = _ := by rw [h0, h1, hcross]; push_cast; ring
    rw [hquad, Complex.pos_iff]
    refine ⟨?_, rfl⟩
    simp only [Complex.ofReal_re]
    have hcs : |2 * c * (star (x 0) * x 1).re| ≤ |c| * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by
      have hre : |(star (x 0) * x 1).re| ≤ ‖x 0‖ * ‖x 1‖ := by
        calc |(star (x 0) * x 1).re| ≤ ‖star (x 0) * x 1‖ := Complex.abs_re_le_norm _
          _ = ‖x 0‖ * ‖x 1‖ := by rw [norm_mul, norm_star]
      have ham : 2 * (‖x 0‖ * ‖x 1‖) ≤ ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
        nlinarith [sq_nonneg (‖x 0‖ - ‖x 1‖)]
      calc |2 * c * (star (x 0) * x 1).re|
          = |c| * (2 * |(star (x 0) * x 1).re|) := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
        _ ≤ |c| * (2 * (‖x 0‖ * ‖x 1‖)) := by gcongr
        _ ≤ |c| * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by gcongr
    have hge : -(2 * c * (star (x 0) * x 1).re) ≤ |c| * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) :=
      (neg_le_abs _).trans hcs
    have hnz : 0 < ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
      by_contra hle
      push Not at hle
      have h0 : x 0 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖])
      have h1 : x 1 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖])
      exact hx (funext fun i ↦ by fin_cases i <;> assumption)
    by_cases hx0 : ‖x 0‖ = 0
    · have h1 : 0 < ‖x 1‖ ^ 2 := by rw [hx0] at hnz; linarith
      nlinarith [mul_pos hb h1]
    · have h0 : 0 < ‖x 0‖ ^ 2 := sq_pos_of_ne_zero hx0
      nlinarith [mul_pos ha h0, mul_nonneg (le_of_lt hb) (sq_nonneg ‖x 1‖)]

/-- **Joint non-vacuity witness**: Explicit non-f-diagonal, non-commuting `2 × 2 × 2` TPD tensors
`A, B : TTensor 2 2 2` with strictly separated eigentuples `A.eigentuple hA 1 <_F A.eigentuple hA 0`
and nontrivial Courant–Fischer attainment. -/
theorem nonvacuous_courant_fischer_witness :
    ∃ (A B : TTensor 2 2 2) (hA : A.IsTPD) (_ : B.IsTPD),
      ¬A.IsFDiagonal ∧ ¬B.IsFDiagonal ∧
      tprod A B ≠ tprod B A ∧
      A.eigentuple hA.isTHermitian 0 ≠ A.eigentuple hA.isTHermitian 1 ∧
      fourierLT (A.eigentuple hA.isTHermitian 1) (A.eigentuple hA.isTHermitian 0) ∧
      (∃ X : Matrix (Fin 2) (Fin 2) ℂ,
        IsVecInvertible (quadForm (idTensor 2 2) X) ∧
        A.rayleighQuotient X = A.eigentuple hA.isTHermitian 0) ∧
      (∃ Y : Matrix (Fin 2) (Fin 2) ℂ,
        IsVecInvertible (quadForm (idTensor 2 2) Y) ∧
        A.rayleighQuotient Y = A.eigentuple hA.isTHermitian 1) := by
  let fA : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun l ↦
    if l = 0 then !![(3 : ℂ), (1 : ℂ); (1 : ℂ), (3 : ℂ)]
    else !![(5 : ℂ), (0 : ℂ); (0 : ℂ), (2 : ℂ)]
  let fB : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun l ↦
    if l = 0 then !![(3 : ℂ), (0 : ℂ); (0 : ℂ), (1 : ℂ)]
    else !![(2 : ℂ), (1 : ℂ); (1 : ℂ), (2 : ℂ)]
  let A : TTensor 2 2 2 := ofFourierSlice fA
  let B : TTensor 2 2 2 := ofFourierSlice fB
  have hA_slice : ∀ l : Fin 2, fourierSlice A l = fA l := fun l ↦ fourierSlice_ofFourierSlice fA l
  have hB_slice : ∀ l : Fin 2, fourierSlice B l = fB l := fun l ↦ fourierSlice_ofFourierSlice fB l
  have hA : A.IsTPD := by
    rw [isTPD_iff_fourierSlice_posDef]
    intro l; rw [hA_slice l]
    fin_cases l
    · exact posDef_two_diag_off (a := 3) (b := 3) (c := 1) (by norm_num) (by norm_num)
    · exact posDef_two_diag_off (a := 5) (b := 2) (c := 0) (by norm_num) (by norm_num)
  have hB : B.IsTPD := by
    rw [isTPD_iff_fourierSlice_posDef]
    intro l; rw [hB_slice l]
    fin_cases l
    · exact posDef_two_diag_off (a := 3) (b := 1) (c := 0) (by norm_num) (by norm_num)
    · exact posDef_two_diag_off (a := 2) (b := 2) (c := 1) (by norm_num) (by norm_num)
  have hAnondiag : ¬A.IsFDiagonal := by
    intro hd
    have h01 : fourierSlice A 0 0 1 = 0 := by
      rw [fourierSlice_apply]
      have hz : (fun r ↦ A 0 1 r) = 0 :=
        funext fun r ↦ (TTensor.isFDiagonal_iff A).mp hd 0 1 r (by decide)
      rw [hz, vecDFT_zero, Pi.zero_apply]
    have h01' : fourierSlice A 0 0 1 = 1 := by
      rw [hA_slice 0]; simp [fA]
    rw [h01'] at h01
    exact one_ne_zero h01
  have hBnondiag : ¬B.IsFDiagonal := by
    intro hd
    have h01 : fourierSlice B 1 0 1 = 0 := by
      rw [fourierSlice_apply]
      have hz : (fun r ↦ B 0 1 r) = 0 :=
        funext fun r ↦ (TTensor.isFDiagonal_iff B).mp hd 0 1 r (by decide)
      rw [hz, vecDFT_zero, Pi.zero_apply]
    have h01' : fourierSlice B 1 0 1 = 1 := by
      rw [hB_slice 1]; simp [fB]
    rw [h01'] at h01
    exact one_ne_zero h01
  have hnoncomm : tprod A B ≠ tprod B A := by
    intro hcomm
    have h0 := congrArg (fun T ↦ fourierSlice T 0 0 1) hcomm
    simp only [fourierSlice_tprod, hA_slice, hB_slice, fA, fB, ↓reduceIte, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h0
    norm_num at h0
  have hlt : fourierLT (A.eigentuple hA.isTHermitian 1) (A.eigentuple hA.isTHermitian 0) := by
    rw [fourierLT_iff]
    refine ⟨fun l ↦ by simp [vecDFT_eigentuple], fun l ↦ ?_⟩
    simp only [vecDFT_eigentuple, Complex.ofReal_re]
    have hk := (isTHermitian_iff_fourierSlice A).mp hA.isTHermitian l
    have hmax : hk.eigenvalues₀ ⟨0, by decide⟩ = hk.maxEigenvalue := by
      rw [Matrix.IsHermitian.maxEigenvalue_def]
    have hmin : hk.eigenvalues₀ ⟨1, by decide⟩ = hk.minEigenvalue := by
      rw [Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last]; rfl
    change hk.eigenvalues₀ ⟨1, by decide⟩ < hk.eigenvalues₀ ⟨0, by decide⟩
    rw [hmin, hmax]
    fin_cases l <;> dsimp only at hk ⊢
    · let u : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 : ℂ), (1 : ℂ)]
      let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 : ℂ), (-1 : ℂ)]
      have hu : ‖u‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [u]
      have hv : ‖v‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [v]
      have hre_u : RCLike.re ⟪u, (fourierSlice A 0).toEuclideanLin u⟫_ℂ = 8 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        change (star u.ofLp ⬝ᵥ (fourierSlice A 0 *ᵥ u.ofLp)).re = 8
        rw [hA_slice 0]
        simp [u, fA, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        norm_num
      have hre_v : RCLike.re ⟪v, (fourierSlice A 0).toEuclideanLin v⟫_ℂ = 4 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        change (star v.ofLp ⬝ᵥ (fourierSlice A 0 *ᵥ v.ofLp)).re = 4
        rw [hA_slice 0]
        simp [v, fA, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        norm_num
      have h1 := hk.re_inner_le_maxEigenvalue_mul_norm_sq u
      have h2 := hk.minEigenvalue_mul_norm_sq_le_re_inner v
      change RCLike.re ⟪u, (fourierSlice A 0).toEuclideanLin u⟫_ℂ ≤ _ at h1
      change _ ≤ RCLike.re ⟪v, (fourierSlice A 0).toEuclideanLin v⟫_ℂ at h2
      rw [hu, hre_u] at h1
      rw [hv, hre_v] at h2
      linarith
    · let u : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 : ℂ), (0 : ℂ)]
      let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(0 : ℂ), (1 : ℂ)]
      have hu : ‖u‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [u]
      have hv : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [v]
      have hre_u : RCLike.re ⟪u, (fourierSlice A 1).toEuclideanLin u⟫_ℂ = 5 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        change (star u.ofLp ⬝ᵥ (fourierSlice A 1 *ᵥ u.ofLp)).re = 5
        rw [hA_slice 1]
        simp [u, fA, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      have hre_v : RCLike.re ⟪v, (fourierSlice A 1).toEuclideanLin v⟫_ℂ = 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        change (star v.ofLp ⬝ᵥ (fourierSlice A 1 *ᵥ v.ofLp)).re = 2
        rw [hA_slice 1]
        simp [v, fA, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      have h1 := hk.re_inner_le_maxEigenvalue_mul_norm_sq u
      have h2 := hk.minEigenvalue_mul_norm_sq_le_re_inner v
      change RCLike.re ⟪u, (fourierSlice A 1).toEuclideanLin u⟫_ℂ ≤ _ at h1
      change _ ≤ RCLike.re ⟪v, (fourierSlice A 1).toEuclideanLin v⟫_ℂ at h2
      rw [hu, hre_u] at h1
      rw [hv, hre_v] at h2
      linarith
  have hne : A.eigentuple hA.isTHermitian 0 ≠ A.eigentuple hA.isTHermitian 1 := by
    intro heq
    have h0 := ((fourierLT_iff _ _).mp hlt).2 0
    rw [heq] at h0
    exact lt_irrefl _ h0
  exact ⟨A, B, hA, hB, hAnondiag, hBnondiag, hnoncomm, hne, hlt,
    ⟨A.eigenmatrix hA.isTHermitian 0, isVecInvertible_quadForm_eigenmatrix A hA.isTHermitian 0,
      rayleighQuotient_eigenmatrix A hA.isTHermitian 0⟩,
    ⟨A.eigenmatrix hA.isTHermitian 1, isVecInvertible_quadForm_eigenmatrix A hA.isTHermitian 1,
      rayleighQuotient_eigenmatrix A hA.isTHermitian 1⟩⟩

end Papers.arxiv_2107_06285
