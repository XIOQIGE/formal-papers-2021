module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Baddoo, Benjamin Herrmann,
   Beverley J. McKeon, J. Nathan Kutz, Steven L. Brunton, "Physics-informed dynamic mode
   decomposition (piDMD)", arXiv:2112.04307 (v1), https://arxiv.org/abs/2112.04307. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04307.Defs
public import PaperLib.LinearAlgebra.Determinant.Condensation
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Spatially Local piDMD (`arXiv:2112.04307v1`, Section 4.4 and Appendices C.1, C.2, C.4, C.5)

This module formalizes physics-informed dynamic mode decomposition (piDMD) for spatially local
systems with row-decoupled sparsity patterns, local total least squares, and weighted Tikhonov
regularization under standard Lean axioms (see `LocalSymTridiag.lean` for symmetric tridiagonal
piDMD, Appendices C.3–C.4):

1. **General masked-sparsity row-decoupled piDMD**: exact Pythagorean residual and minimum-norm
   decompositions for arbitrary row-support patterns `S : n → Finset n`, unifying tridiagonal
   piDMD (`local.tex`, `Eq:localSol`), variable local support (`appendices.tex`, `Ap:localVar`),
   and periodic tridiagonal piDMD (`appendices.tex`, `Ap:localPer`).
2. **Local total least squares and unbiasedness under zero-mean noise in `Y`** (`appendices.tex`,
   `Ap:localTLS`): entrywise unbiasedness of `sparsePiDMDSol`, `tridiagonalPiDMD`, `varLocalPiDMD`,
   and `periodicTridiagPiDMD` under integrable zero-mean noise in `Y`, exact row-wise TLS
   constraint decoupling `sparse_mul_add_eq_iff`, and exact row-wise TLS perturbation lower bound
   with explicit attainment (`localTLS_row_lower_bound`, `exists_localTLS_row_attains`).
3. **Weaker spatial locality / weighted Tikhonov regularization** (`appendices.tex`,
   `Ap:localGen`, `Eq:localWeak`, `Eq:weakSol`): concrete counterexample showing that the literal
   printed formula minimizes neither the literal unsquared objective nor the intended squared
   Tikhonov objective, together with the sharp repaired closed-form row-wise solution
   `A i = (Y * Xᴴ) i ᵥ* (X * Xᴴ + λ • diag(|H_{i,j}|²))⁻¹` (Formalization Note #5).
4. **Non-vacuity witnesses** for tridiagonal and weak-locality piDMD.
-/

namespace Papers.arxiv_2112_04307

open Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder

public section

/-! ### 1. General Masked-Sparsity Row-Decoupled piDMD -/

/-- Set of `n × n` matrices whose `i`-th row vanishes outside the finset `S i`. -/
def sparsitySet {𝕜 n : Type*} [Zero 𝕜] (S : n → Finset n) : Set (Matrix n n 𝕜) :=
  {A | ∀ i j, j ∉ S i → A i j = 0}

/-- Definitional unfolding of `sparsitySet`. -/
theorem sparsitySet_def {𝕜 n : Type*} [Zero 𝕜] (S : n → Finset n) :
    sparsitySet (𝕜 := 𝕜) S = {A | ∀ i j, j ∉ S i → A i j = 0} := by
  rfl

/-- Membership characterization for `sparsitySet`. -/
@[simp]
theorem mem_sparsitySet_iff {𝕜 n : Type*} [Zero 𝕜] {S : n → Finset n} {A : Matrix n n 𝕜} :
    A ∈ sparsitySet S ↔ ∀ i j, j ∉ S i → A i j = 0 :=
  Iff.rfl

/-- Row-wise minimum-norm piDMD solution for an arbitrary row-support pattern `S : n → Finset n`:
each row `i` is solved on its active indices `S i` by `rowMinNormSol` and set to `0` outside. -/
noncomputable def sparsePiDMDSol {𝕜 n m : Type*} [RCLike 𝕜] [DecidableEq n]
    [Fintype m] (S : n → Finset n) (X Y : Matrix n m 𝕜) : Matrix n n 𝕜 :=
  Matrix.of fun i j ↦
    if h : j ∈ S i then
      rowMinNormSol (Y i) (X.submatrix (fun k : S i ↦ (k : n)) id) ⟨j, h⟩
    else 0

/-- Definitional unfolding of `sparsePiDMDSol`. -/
theorem sparsePiDMDSol_def {𝕜 n m : Type*} [RCLike 𝕜] [DecidableEq n] [Fintype m]
    (S : n → Finset n) (X Y : Matrix n m 𝕜) :
    sparsePiDMDSol S X Y = Matrix.of fun i j ↦
      if h : j ∈ S i then
        rowMinNormSol (Y i) (X.submatrix (fun k : S i ↦ (k : n)) id) ⟨j, h⟩
      else 0 := by
  rfl

/-- Entry formula for `sparsePiDMDSol`. -/
@[simp]
theorem sparsePiDMDSol_apply {𝕜 n m : Type*} [RCLike 𝕜] [DecidableEq n] [Fintype m]
    (S : n → Finset n) (X Y : Matrix n m 𝕜) (i j : n) :
    sparsePiDMDSol S X Y i j =
      if h : j ∈ S i then
        rowMinNormSol (Y i) (X.submatrix (fun k : S i ↦ (k : n)) id) ⟨j, h⟩
      else 0 := by
  rfl

/-- `sparsePiDMDSol S X Y` satisfies the sparsity constraint `sparsitySet S`. -/
theorem sparsePiDMDSol_mem_sparsitySet {𝕜 n m : Type*} [RCLike 𝕜] [DecidableEq n]
    [Fintype m] (S : n → Finset n) (X Y : Matrix n m 𝕜) :
    sparsePiDMDSol S X Y ∈ sparsitySet S := by
  intro i j hj
  simp [hj]

private lemma sparsitySet_sub_mem {𝕜 n : Type*} [AddGroup 𝕜] {S : n → Finset n}
    {A B : Matrix n n 𝕜} (hA : A ∈ sparsitySet S) (hB : B ∈ sparsitySet S) :
    A - B ∈ sparsitySet S := by
  intro i j hj
  simp [hA i j hj, hB i j hj]

private lemma row_mul_eq_submatrix_vecMul {𝕜 n m : Type*} [CommSemiring 𝕜] [Fintype n]
    {S : n → Finset n} {A : Matrix n n 𝕜} (hA : A ∈ sparsitySet S)
    (X : Matrix n m 𝕜) (i : n) :
    (A * X) i =
      (fun k : S i ↦ A i k) ᵥ* X.submatrix (fun k : S i ↦ (k : n)) id := by
  classical
  ext t
  simp only [Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq]
  rw [← Finset.sum_subset (Finset.subset_univ (S i))]
  · exact (Finset.sum_coe_sort (S i) fun j ↦ A i j * X j t).symm
  · intro j _ hj
    simp [hA i j hj]

private lemma sparsePiDMDSol_row_restrict {𝕜 n m : Type*} [RCLike 𝕜] [DecidableEq n]
    [Fintype m] (S : n → Finset n) (X Y : Matrix n m 𝕜) (i : n) :
    (fun k : S i ↦ sparsePiDMDSol S X Y i k) =
      rowMinNormSol (Y i) (X.submatrix (fun k : S i ↦ (k : n)) id) := by
  ext ⟨j, hj⟩
  simp [hj]

private lemma frobenius_norm_sq_eq_sum_support {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {S : n → Finset n} {A : Matrix n n 𝕜} (hA : A ∈ sparsitySet S) :
    ‖A‖ ^ 2 = ∑ i : n, ‖WithLp.toLp 2 (fun k : S i ↦ A i k)‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_eq]
  have hnn : 0 ≤ ∑ k : S i, ‖A i k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.sq_sqrt hnn]
  rw [← Finset.sum_subset (Finset.subset_univ (S i))]
  · exact (Finset.sum_coe_sort (S i) fun j ↦ ‖A i j‖ ^ 2).symm
  · intro j _ hj
    simp [hA i j hj]

/-- Pythagorean residual decomposition for masked-sparsity piDMD: for every matrix `A` supported
on `S`, `‖Y - A * X‖ ^ 2 = ‖Y - S_* * X‖ ^ 2 + ‖(S_* - A) * X‖ ^ 2` where
`S_* = sparsePiDMDSol S X Y`. -/
theorem frobenius_norm_sq_sub_mul_eq_sparsePiDMDSol {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] [Fintype m] (S : n → Finset n) (X Y : Matrix n m 𝕜)
    {A : Matrix n n 𝕜} (hA : A ∈ sparsitySet S) :
    ‖Y - A * X‖ ^ 2 =
      ‖Y - sparsePiDMDSol S X Y * X‖ ^ 2 + ‖(sparsePiDMDSol S X Y - A) * X‖ ^ 2 := by
  have hS : sparsePiDMDSol S X Y ∈ sparsitySet S := sparsePiDMDSol_mem_sparsitySet S X Y
  have hD : sparsePiDMDSol S X Y - A ∈ sparsitySet S := sparsitySet_sub_mem hS hA
  rw [frobenius_norm_sq_eq_sum_rows, frobenius_norm_sq_eq_sum_rows, frobenius_norm_sq_eq_sum_rows,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrowA : (Y - A * X) i =
      Y i - (fun k : S i ↦ A i k) ᵥ* X.submatrix (fun k : S i ↦ (k : n)) id := by
    ext t
    simp [← row_mul_eq_submatrix_vecMul hA X i]
  have hrowS : (Y - sparsePiDMDSol S X Y * X) i =
      Y i - rowMinNormSol (Y i) (X.submatrix (fun k : S i ↦ (k : n)) id) ᵥ*
        X.submatrix (fun k : S i ↦ (k : n)) id := by
    have hsub : (Y - sparsePiDMDSol S X Y * X) i = Y i - (sparsePiDMDSol S X Y * X) i := rfl
    rw [hsub, row_mul_eq_submatrix_vecMul hS X i, sparsePiDMDSol_row_restrict]
  have hrowD : ((sparsePiDMDSol S X Y - A) * X) i =
      (rowMinNormSol (Y i) (X.submatrix (fun k : S i ↦ (k : n)) id) - (fun k : S i ↦ A i k)) ᵥ*
        X.submatrix (fun k : S i ↦ (k : n)) id := by
    rw [row_mul_eq_submatrix_vecMul hD X i]
    congr 1
    ext ⟨j, hj⟩
    simp [hj]
  rw [hrowA, hrowS, hrowD]
  exact row_norm_sq_sub_vecMul_eq_pinv (Y i) (X.submatrix (fun k : S i ↦ (k : n)) id)
    (fun k : S i ↦ A i k)

/-- Characterization of masked-sparsity piDMD minimizers: `A` minimizes `‖Y - B * X‖` over
`sparsitySet S` iff `A ∈ sparsitySet S` and `A * X = sparsePiDMDSol S X Y * X`. -/
theorem isPiDMDMin_sparsitySet_iff {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Fintype m] {S : n → Finset n} {X Y : Matrix n m 𝕜} {A : Matrix n n 𝕜} :
    IsPiDMDMin (sparsitySet S) X Y A ↔
      A ∈ sparsitySet S ∧ A * X = sparsePiDMDSol S X Y * X := by
  rw [isPiDMDMin_iff]
  constructor
  · intro ⟨hA, hmin⟩
    refine ⟨hA, ?_⟩
    have hle₁ := hmin (sparsePiDMDSol S X Y) (sparsePiDMDSol_mem_sparsitySet S X Y)
    have hpyth := frobenius_norm_sq_sub_mul_eq_sparsePiDMDSol S X Y hA
    have hle₂ : ‖Y - sparsePiDMDSol S X Y * X‖ ≤ ‖Y - A * X‖ := by
      nlinarith [norm_nonneg (Y - sparsePiDMDSol S X Y * X), norm_nonneg (Y - A * X),
        sq_nonneg ‖(sparsePiDMDSol S X Y - A) * X‖]
    have heq : ‖Y - A * X‖ = ‖Y - sparsePiDMDSol S X Y * X‖ := le_antisymm hle₁ hle₂
    rw [heq] at hpyth
    have hz : ‖(sparsePiDMDSol S X Y - A) * X‖ = 0 := by
      nlinarith [norm_nonneg ((sparsePiDMDSol S X Y - A) * X)]
    have hsub : (sparsePiDMDSol S X Y - A) * X = 0 := norm_eq_zero.mp hz
    rw [Matrix.sub_mul, sub_eq_zero] at hsub
    exact hsub.symm
  · intro ⟨hA, hAX⟩
    refine ⟨hA, fun B hB ↦ ?_⟩
    rw [hAX]
    have hpyth := frobenius_norm_sq_sub_mul_eq_sparsePiDMDSol S X Y hB
    nlinarith [norm_nonneg (Y - sparsePiDMDSol S X Y * X), norm_nonneg (Y - B * X),
      sq_nonneg ‖(sparsePiDMDSol S X Y - B) * X‖]

private lemma frobenius_norm_sq_eq_add_sparsePiDMDSol {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] [Fintype m] {S : n → Finset n} {X Y : Matrix n m 𝕜} {A : Matrix n n 𝕜}
    (hA : A ∈ sparsitySet S) (hAX : A * X = sparsePiDMDSol S X Y * X) :
    ‖A‖ ^ 2 = ‖sparsePiDMDSol S X Y‖ ^ 2 + ‖A - sparsePiDMDSol S X Y‖ ^ 2 := by
  have hS : sparsePiDMDSol S X Y ∈ sparsitySet S := sparsePiDMDSol_mem_sparsitySet S X Y
  have hD : A - sparsePiDMDSol S X Y ∈ sparsitySet S := sparsitySet_sub_mem hA hS
  rw [frobenius_norm_sq_eq_sum_support hA, frobenius_norm_sq_eq_sum_support hS,
    frobenius_norm_sq_eq_sum_support hD, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set Xi := X.submatrix (fun k : S i ↦ (k : n)) id
  set ai : S i → 𝕜 := fun k ↦ A i k
  have hrowAX : Matrix.replicateRow (Fin 1) ai * Xi =
      (Matrix.replicateRow (Fin 1) (Y i) * Xi.pinv) * Xi := by
    have hi : (A * X) i = (sparsePiDMDSol S X Y * X) i := congrFun hAX i
    rw [row_mul_eq_submatrix_vecMul hA X i, row_mul_eq_submatrix_vecMul hS X i,
      sparsePiDMDSol_row_restrict] at hi
    ext r t
    have hr : r = 0 := Subsingleton.elim r 0
    subst hr
    have ht := congrFun hi t
    simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.vecMul, dotProduct,
      rowMinNormSol_def] at ht ⊢
    exact ht
  have hpyth := frobenius_norm_sq_eq_add_pinv_of_mul_eq hrowAX
  have hrowS : Matrix.replicateRow (Fin 1) (Y i) * Xi.pinv =
      Matrix.replicateRow (Fin 1) (fun k : S i ↦ sparsePiDMDSol S X Y i k) := by
    ext r k
    have hr : r = 0 := Subsingleton.elim r 0
    subst hr
    simp [rowMinNormSol_def, Xi]
  have hrowD : Matrix.replicateRow (Fin 1) ai - Matrix.replicateRow (Fin 1) (Y i) * Xi.pinv =
      Matrix.replicateRow (Fin 1) (fun k : S i ↦ (A - sparsePiDMDSol S X Y) i k) := by
    rw [hrowS]
    ext r k
    simp [ai]
  rw [hrowD, hrowS, frobenius_norm_replicateRow, frobenius_norm_replicateRow,
    frobenius_norm_replicateRow] at hpyth
  exact hpyth

/-- `sparsePiDMDSol S X Y` is a minimum-Frobenius-norm piDMD minimizer over `sparsitySet S`. -/
theorem isMinNormPiDMDMin_sparsePiDMDSol {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Fintype m] (S : n → Finset n) (X Y : Matrix n m 𝕜) :
    IsMinNormPiDMDMin (sparsitySet S) X Y (sparsePiDMDSol S X Y) := by
  rw [isMinNormPiDMDMin_iff]
  refine ⟨isPiDMDMin_sparsitySet_iff.mpr ⟨sparsePiDMDSol_mem_sparsitySet S X Y, rfl⟩, ?_⟩
  intro B hB
  rcases isPiDMDMin_sparsitySet_iff.mp hB with ⟨hBmem, hBX⟩
  have hpyth := frobenius_norm_sq_eq_add_sparsePiDMDSol hBmem hBX
  nlinarith [norm_nonneg (sparsePiDMDSol S X Y), norm_nonneg B,
    sq_nonneg ‖B - sparsePiDMDSol S X Y‖]

/-- Uniqueness of the minimum-Frobenius-norm piDMD minimizer over any row-support pattern `S`. -/
theorem existsUnique_isMinNormPiDMDMin_sparsitySet {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n]
    [Fintype m] (S : n → Finset n) (X Y : Matrix n m 𝕜) :
    ∃! A : Matrix n n 𝕜, IsMinNormPiDMDMin (sparsitySet S) X Y A := by
  classical
  refine ⟨sparsePiDMDSol S X Y, isMinNormPiDMDMin_sparsePiDMDSol S X Y, fun A hA ↦ ?_⟩
  dsimp only at hA
  rw [isMinNormPiDMDMin_iff] at hA
  rcases isPiDMDMin_sparsitySet_iff.mp hA.1 with ⟨hAmem, hAX⟩
  have hle₁ : ‖A‖ ≤ ‖sparsePiDMDSol S X Y‖ :=
    hA.2 (sparsePiDMDSol S X Y)
      (isPiDMDMin_sparsitySet_iff.mpr ⟨sparsePiDMDSol_mem_sparsitySet S X Y, rfl⟩)
  have hpyth := frobenius_norm_sq_eq_add_sparsePiDMDSol hAmem hAX
  have hle₂ : ‖sparsePiDMDSol S X Y‖ ≤ ‖A‖ := by
    nlinarith [norm_nonneg (sparsePiDMDSol S X Y), norm_nonneg A,
      sq_nonneg ‖A - sparsePiDMDSol S X Y‖]
  have heq : ‖A‖ = ‖sparsePiDMDSol S X Y‖ := le_antisymm hle₁ hle₂
  rw [heq] at hpyth
  have hz : ‖A - sparsePiDMDSol S X Y‖ = 0 := by
    nlinarith [norm_nonneg (A - sparsePiDMDSol S X Y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-! ### 1a. Tridiagonal piDMD (`Eq:localSol`) -/

/-- Row-support pattern for tridiagonal `n × n` matrices: `|i - j| ≤ 1`. -/
def tridiagSupport (n : ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ i.1 ≤ j.1 + 1 ∧ j.1 ≤ i.1 + 1

/-- Definitional unfolding of `tridiagSupport`. -/
theorem tridiagSupport_def (n : ℕ) (i : Fin n) :
    tridiagSupport n i = Finset.univ.filter fun j ↦ i.1 ≤ j.1 + 1 ∧ j.1 ≤ i.1 + 1 := by
  rfl

/-- Membership characterization for `tridiagSupport`. -/
@[simp]
theorem mem_tridiagSupport_iff {n : ℕ} {i j : Fin n} :
    j ∈ tridiagSupport n i ↔ i.1 ≤ j.1 + 1 ∧ j.1 ≤ i.1 + 1 := by
  simp [tridiagSupport_def]

/-- The tridiagonal sparsity set coincides with the canonical `Matrix.IsTridiagonal` predicate. -/
theorem sparsitySet_tridiagSupport_eq {𝕜 : Type*} [Zero 𝕜] (n : ℕ) :
    sparsitySet (𝕜 := 𝕜) (tridiagSupport n) = {A : Matrix (Fin n) (Fin n) 𝕜 | A.IsTridiagonal} := by
  ext A
  simp only [mem_sparsitySet_iff, mem_tridiagSupport_iff, Set.mem_ofPred_eq,
    Matrix.isTridiagonal_iff]
  constructor
  · intro h i j hij
    apply h i j
    omega
  · intro h i j hij
    apply h i j
    omega

/-- Minimum-norm tridiagonal piDMD solution (`Eq:localSol`). -/
noncomputable def tridiagonalPiDMD {𝕜 m : Type*} [RCLike 𝕜] {n : ℕ} [Fintype m]
    (X Y : Matrix (Fin n) m 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  sparsePiDMDSol (tridiagSupport n) X Y

/-- Definitional unfolding of `tridiagonalPiDMD`. -/
theorem tridiagonalPiDMD_def {𝕜 m : Type*} [RCLike 𝕜] {n : ℕ} [Fintype m]
    (X Y : Matrix (Fin n) m 𝕜) :
    tridiagonalPiDMD X Y = sparsePiDMDSol (tridiagSupport n) X Y := by
  rfl

/-- `tridiagonalPiDMD X Y` is the minimum-Frobenius-norm solution to tridiagonal piDMD
(`Eq:tridiagonalMin`, `Eq:localSol`). -/
theorem isMinNormPiDMDMin_tridiagonalPiDMD {𝕜 m : Type*} [RCLike 𝕜] {n : ℕ} [Fintype m]
    (X Y : Matrix (Fin n) m 𝕜) :
    IsMinNormPiDMDMin {A : Matrix (Fin n) (Fin n) 𝕜 | A.IsTridiagonal} X Y
      (tridiagonalPiDMD X Y) := by
  rw [← sparsitySet_tridiagSupport_eq, tridiagonalPiDMD_def]
  exact isMinNormPiDMDMin_sparsePiDMDSol (tridiagSupport n) X Y

/-- Uniqueness of the minimum-norm tridiagonal piDMD minimizer. -/
theorem existsUnique_isMinNormPiDMDMin_tridiagonal {𝕜 m : Type*} [RCLike 𝕜] {n : ℕ} [Fintype m]
    (X Y : Matrix (Fin n) m 𝕜) :
    ∃! A : Matrix (Fin n) (Fin n) 𝕜,
      IsMinNormPiDMDMin {B : Matrix (Fin n) (Fin n) 𝕜 | B.IsTridiagonal} X Y A := by
  rw [← sparsitySet_tridiagSupport_eq]
  exact existsUnique_isMinNormPiDMDMin_sparsitySet (tridiagSupport n) X Y

/-! ### 1b. Variable Local Support piDMD (`Ap:localVar`) -/

/-- Row-support pattern allowing row `i` to depend on `l i` entries below the diagonal and `u i`
entries above the diagonal (`i - l i ≤ j ≤ i + u i`), covering `d`-diagonal matrices (`l = u = d`)
and variable boundary stencils (`Ap:localVar`). Note that the compiled appendix prints transposed
subscripts `A_{i - l(i), i}, ..., A_{i + u(i), i}` for the `i`-th row entries
`A_{i, i - l(i)}, ..., A_{i, i + u(i)}`. -/
def varLocalSupport {n : ℕ} (l u : Fin n → ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ i.1 ≤ j.1 + l i ∧ j.1 ≤ i.1 + u i

/-- Definitional unfolding of `varLocalSupport`. -/
theorem varLocalSupport_def {n : ℕ} (l u : Fin n → ℕ) (i : Fin n) :
    varLocalSupport l u i = Finset.univ.filter fun j ↦ i.1 ≤ j.1 + l i ∧ j.1 ≤ i.1 + u i := by
  rfl

/-- Membership characterization for `varLocalSupport`. -/
@[simp]
theorem mem_varLocalSupport_iff {n : ℕ} {l u : Fin n → ℕ} {i j : Fin n} :
    j ∈ varLocalSupport l u i ↔ i.1 ≤ j.1 + l i ∧ j.1 ≤ i.1 + u i := by
  simp [varLocalSupport_def]

/-- Setting `l i = u i = 1` recovers the tridiagonal support pattern (`Ap:localVar`). -/
theorem varLocalSupport_const_one (n : ℕ) :
    varLocalSupport (fun _ : Fin n ↦ 1) (fun _ ↦ 1) = tridiagSupport n := by
  funext i
  ext j
  simp

/-- Minimum-norm variable-support local piDMD solution (`Ap:localVar`). -/
noncomputable def varLocalPiDMD {𝕜 m : Type*} [RCLike 𝕜] {n : ℕ} [Fintype m]
    (l u : Fin n → ℕ) (X Y : Matrix (Fin n) m 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  sparsePiDMDSol (varLocalSupport l u) X Y

/-- Definitional unfolding of `varLocalPiDMD`. -/
theorem varLocalPiDMD_def {𝕜 m : Type*} [RCLike 𝕜] {n : ℕ} [Fintype m]
    (l u : Fin n → ℕ) (X Y : Matrix (Fin n) m 𝕜) :
    varLocalPiDMD l u X Y = sparsePiDMDSol (varLocalSupport l u) X Y := by
  rfl

/-- `varLocalPiDMD l u X Y` is the minimum-Frobenius-norm piDMD minimizer over variable local
support matrices (`Ap:localVar`). -/
theorem isMinNormPiDMDMin_varLocalPiDMD {𝕜 m : Type*} [RCLike 𝕜] {n : ℕ} [Fintype m]
    (l u : Fin n → ℕ) (X Y : Matrix (Fin n) m 𝕜) :
    IsMinNormPiDMDMin (sparsitySet (varLocalSupport l u)) X Y (varLocalPiDMD l u X Y) :=
  isMinNormPiDMDMin_sparsePiDMDSol (varLocalSupport l u) X Y

/-- Uniqueness of the minimum-norm variable-support local piDMD minimizer. -/
theorem existsUnique_isMinNormPiDMDMin_varLocal {𝕜 m : Type*} [RCLike 𝕜] {n : ℕ} [Fintype m]
    (l u : Fin n → ℕ) (X Y : Matrix (Fin n) m 𝕜) :
    ∃! A : Matrix (Fin n) (Fin n) 𝕜,
      IsMinNormPiDMDMin (sparsitySet (varLocalSupport l u)) X Y A :=
  existsUnique_isMinNormPiDMDMin_sparsitySet (varLocalSupport l u) X Y

/-! ### 1c. Periodic Tridiagonal piDMD (`Ap:localPer`) -/

/-- Row-support pattern for periodic tridiagonal `n × n` matrices (`Ap:localPer`), allowing
`j = i` or `j ≡ i ± 1 (mod n)`. -/
def periodicTridiagSupport (n : ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ i.1 = j.1 ∨ (i.1 + 1) % n = j.1 ∨ (j.1 + 1) % n = i.1

/-- Definitional unfolding of `periodicTridiagSupport`. -/
theorem periodicTridiagSupport_def (n : ℕ) (i : Fin n) :
    periodicTridiagSupport n i =
      Finset.univ.filter fun j ↦ i.1 = j.1 ∨ (i.1 + 1) % n = j.1 ∨ (j.1 + 1) % n = i.1 := by
  rfl

/-- Membership characterization for `periodicTridiagSupport`. -/
@[simp]
theorem mem_periodicTridiagSupport_iff {n : ℕ} {i j : Fin n} :
    j ∈ periodicTridiagSupport n i ↔ i.1 = j.1 ∨ (i.1 + 1) % n = j.1 ∨ (j.1 + 1) % n = i.1 := by
  simp [periodicTridiagSupport_def]

/-- Every tridiagonal support entry lies in the periodic tridiagonal support. -/
theorem tridiagSupport_subset_periodicTridiagSupport (n : ℕ) (i : Fin n) :
    tridiagSupport n i ⊆ periodicTridiagSupport n i := by
  intro j hj
  rw [mem_tridiagSupport_iff] at hj
  rw [mem_periodicTridiagSupport_iff]
  by_cases h0 : i.1 = j.1
  · exact Or.inl h0
  · by_cases h1 : i.1 + 1 = j.1
    · exact Or.inr (Or.inl (by rw [h1, Nat.mod_eq_of_lt j.2]))
    · have h2 : j.1 + 1 = i.1 := by omega
      exact Or.inr (Or.inr (by rw [h2, Nat.mod_eq_of_lt i.2]))

/-- Minimum-norm periodic tridiagonal piDMD solution (`Ap:localPer`). -/
noncomputable def periodicTridiagPiDMD {𝕜 m : Type*} [RCLike 𝕜] {n : ℕ} [Fintype m]
    (X Y : Matrix (Fin n) m 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  sparsePiDMDSol (periodicTridiagSupport n) X Y

/-- Definitional unfolding of `periodicTridiagPiDMD`. -/
theorem periodicTridiagPiDMD_def {𝕜 m : Type*} [RCLike 𝕜] {n : ℕ} [Fintype m]
    (X Y : Matrix (Fin n) m 𝕜) :
    periodicTridiagPiDMD X Y = sparsePiDMDSol (periodicTridiagSupport n) X Y := by
  rfl

/-- `periodicTridiagPiDMD X Y` is the minimum-Frobenius-norm piDMD minimizer over periodic
tridiagonal matrices (`Ap:localPer`). -/
theorem isMinNormPiDMDMin_periodicTridiagPiDMD {𝕜 m : Type*} [RCLike 𝕜] {n : ℕ} [Fintype m]
    (X Y : Matrix (Fin n) m 𝕜) :
    IsMinNormPiDMDMin (sparsitySet (periodicTridiagSupport n)) X Y
      (periodicTridiagPiDMD X Y) :=
  isMinNormPiDMDMin_sparsePiDMDSol (periodicTridiagSupport n) X Y

/-- Uniqueness of the minimum-norm periodic tridiagonal piDMD minimizer. -/
theorem existsUnique_isMinNormPiDMDMin_periodicTridiag {𝕜 m : Type*} [RCLike 𝕜] {n : ℕ}
    [Fintype m] (X Y : Matrix (Fin n) m 𝕜) :
    ∃! A : Matrix (Fin n) (Fin n) 𝕜,
      IsMinNormPiDMDMin (sparsitySet (periodicTridiagSupport n)) X Y A :=
  existsUnique_isMinNormPiDMDMin_sparsitySet (periodicTridiagSupport n) X Y

/-! ### 2. Unbiasedness and Row-Decoupled Local Total Least Squares (`Ap:localTLS`) -/

/-- Additivity of `sparsePiDMDSol` in the target snapshot matrix `Y`. -/
theorem sparsePiDMDSol_add_right {𝕜 n m : Type*} [RCLike 𝕜] [DecidableEq n] [Fintype m]
    (S : n → Finset n) (X Y₁ Y₂ : Matrix n m 𝕜) :
    sparsePiDMDSol S X (Y₁ + Y₂) = sparsePiDMDSol S X Y₁ + sparsePiDMDSol S X Y₂ := by
  ext i j
  simp only [sparsePiDMDSol_apply, Matrix.add_apply]
  split_ifs with h
  · simp only [rowMinNormSol_def, Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.add_apply,
      add_mul, Finset.sum_add_distrib]
  · simp

/-- Entrywise integrability of `sparsePiDMDSol S X (E ω)` when every entry of `E` is integrable
(`Ap:localTLS`). -/
theorem integrable_sparsePiDMDSol_noise {𝕜 n m Ω : Type*} [RCLike 𝕜] [DecidableEq n] [Fintype m]
    [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} (S : n → Finset n) (X : Matrix n m 𝕜)
    {E : Ω → Matrix n m 𝕜} (hInt : ∀ i j, MeasureTheory.Integrable (fun ω ↦ E ω i j) P)
    (i j : n) :
    MeasureTheory.Integrable (fun ω ↦ sparsePiDMDSol S X (E ω) i j) P := by
  simp_rw [sparsePiDMDSol_apply]
  by_cases h : j ∈ S i
  · simp only [h, ↓reduceDIte, rowMinNormSol_def, Matrix.mul_apply, Matrix.replicateRow_apply]
    exact MeasureTheory.integrable_finsetSum _ fun t _ ↦ (hInt i t).mul_const _
  · simp only [h, ↓reduceDIte]
    exact MeasureTheory.integrable_zero Ω 𝕜 P

/-- Entrywise unbiasedness of masked-sparsity piDMD under zero-mean noise in `Y` (`Ap:localTLS`):
for deterministic `X` and integrable zero-mean random noise `E`,
`∫ ω, sparsePiDMDSol S X (E ω) i j ∂P = 0`. -/
theorem integral_sparsePiDMDSol_noise_eq_zero {𝕜 n m Ω : Type*} [RCLike 𝕜] [DecidableEq n]
    [Fintype m] [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} (S : n → Finset n)
    (X : Matrix n m 𝕜) {E : Ω → Matrix n m 𝕜}
    (hInt : ∀ i j, MeasureTheory.Integrable (fun ω ↦ E ω i j) P)
    (hMean : ∀ i j, ∫ ω, E ω i j ∂P = 0) (i j : n) :
    ∫ ω, sparsePiDMDSol S X (E ω) i j ∂P = 0 := by
  simp_rw [sparsePiDMDSol_apply]
  by_cases h : j ∈ S i
  · simp only [h, ↓reduceDIte, rowMinNormSol_def, Matrix.mul_apply, Matrix.replicateRow_apply]
    rw [MeasureTheory.integral_finsetSum _ fun t _ ↦ (hInt i t).mul_const _]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [MeasureTheory.integral_mul_const, hMean i t, zero_mul]
  · simp only [h, ↓reduceDIte]
    exact MeasureTheory.integral_zero Ω 𝕜

/-- Entrywise unbiasedness of masked-sparsity piDMD with additive zero-mean noise in `Y` under a
probability measure (`Ap:localTLS`). -/
theorem integral_sparsePiDMDSol_add_noise {𝕜 n m Ω : Type*} [RCLike 𝕜] [DecidableEq n]
    [Fintype m] [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] (S : n → Finset n) (X Y : Matrix n m 𝕜)
    {E : Ω → Matrix n m 𝕜}
    (hInt : ∀ i j, MeasureTheory.Integrable (fun ω ↦ E ω i j) P)
    (hMean : ∀ i j, ∫ ω, E ω i j ∂P = 0) (i j : n) :
    ∫ ω, sparsePiDMDSol S X (Y + E ω) i j ∂P = sparsePiDMDSol S X Y i j := by
  have hfun : (fun ω ↦ sparsePiDMDSol S X (Y + E ω) i j) =
      fun ω ↦ sparsePiDMDSol S X Y i j + sparsePiDMDSol S X (E ω) i j := by
    ext ω
    exact congrFun (congrFun (sparsePiDMDSol_add_right S X Y (E ω)) i) j
  rw [hfun, MeasureTheory.integral_add (MeasureTheory.integrable_const _)
    (integrable_sparsePiDMDSol_noise S X hInt i j), MeasureTheory.integral_const,
    MeasureTheory.probReal_univ, one_smul, integral_sparsePiDMDSol_noise_eq_zero S X hInt hMean,
    add_zero]

/-- Entrywise unbiasedness of tridiagonal piDMD under zero-mean noise in `Y` (`Ap:localTLS`). -/
theorem integral_tridiagonalPiDMD_noise_eq_zero {𝕜 m Ω : Type*} [RCLike 𝕜] {n : ℕ} [Fintype m]
    [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} (X : Matrix (Fin n) m 𝕜)
    {E : Ω → Matrix (Fin n) m 𝕜}
    (hInt : ∀ i j, MeasureTheory.Integrable (fun ω ↦ E ω i j) P)
    (hMean : ∀ i j, ∫ ω, E ω i j ∂P = 0) (i j : Fin n) :
    ∫ ω, tridiagonalPiDMD X (E ω) i j ∂P = 0 :=
  integral_sparsePiDMDSol_noise_eq_zero (tridiagSupport n) X hInt hMean i j

/-- Entrywise unbiasedness of tridiagonal piDMD with additive zero-mean noise in `Y` under a
probability measure (`Ap:localTLS`). -/
theorem integral_tridiagonalPiDMD_add_noise {𝕜 m Ω : Type*} [RCLike 𝕜] {n : ℕ} [Fintype m]
    [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    (X Y : Matrix (Fin n) m 𝕜) {E : Ω → Matrix (Fin n) m 𝕜}
    (hInt : ∀ i j, MeasureTheory.Integrable (fun ω ↦ E ω i j) P)
    (hMean : ∀ i j, ∫ ω, E ω i j ∂P = 0) (i j : Fin n) :
    ∫ ω, tridiagonalPiDMD X (Y + E ω) i j ∂P = tridiagonalPiDMD X Y i j :=
  integral_sparsePiDMDSol_add_noise (tridiagSupport n) X Y hInt hMean i j

/-- Entrywise unbiasedness of variable local-support piDMD under zero-mean noise in `Y`
(`Ap:localTLS`). -/
theorem integral_varLocalPiDMD_noise_eq_zero {𝕜 m Ω : Type*} [RCLike 𝕜] {n : ℕ} [Fintype m]
    [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} (l u : Fin n → ℕ) (X : Matrix (Fin n) m 𝕜)
    {E : Ω → Matrix (Fin n) m 𝕜}
    (hInt : ∀ i j, MeasureTheory.Integrable (fun ω ↦ E ω i j) P)
    (hMean : ∀ i j, ∫ ω, E ω i j ∂P = 0) (i j : Fin n) :
    ∫ ω, varLocalPiDMD l u X (E ω) i j ∂P = 0 :=
  integral_sparsePiDMDSol_noise_eq_zero (varLocalSupport l u) X hInt hMean i j

/-- Entrywise unbiasedness of periodic tridiagonal piDMD under zero-mean noise in `Y`
(`Ap:localTLS`). -/
theorem integral_periodicTridiagPiDMD_noise_eq_zero {𝕜 m Ω : Type*} [RCLike 𝕜] {n : ℕ}
    [Fintype m] [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} (X : Matrix (Fin n) m 𝕜)
    {E : Ω → Matrix (Fin n) m 𝕜}
    (hInt : ∀ i j, MeasureTheory.Integrable (fun ω ↦ E ω i j) P)
    (hMean : ∀ i j, ∫ ω, E ω i j ∂P = 0) (i j : Fin n) :
    ∫ ω, periodicTridiagPiDMD X (E ω) i j ∂P = 0 :=
  integral_sparsePiDMDSol_noise_eq_zero (periodicTridiagSupport n) X hInt hMean i j

/-- Exact row-wise total least squares (TLS) constraint decoupling for any sparsity pattern `S`
(`Ap:localTLS`): for `A ∈ sparsitySet S`, the global perturbed equation `A * (X + ΔX) = Y + ΔY`
holds iff each row `i` couples only to the local support rows `S i` of `X + ΔX` and row `i` of
`Y + ΔY`. -/
theorem sparse_mul_add_eq_iff {𝕜 n m : Type*} [CommSemiring 𝕜] [Fintype n]
    {S : n → Finset n} {A : Matrix n n 𝕜} (hA : A ∈ sparsitySet S)
    (X Y ΔX ΔY : Matrix n m 𝕜) :
    A * (X + ΔX) = Y + ΔY ↔
      ∀ i : n, (fun k : S i ↦ A i k) ᵥ* ((X + ΔX).submatrix (fun k : S i ↦ (k : n)) id) =
        Y i + ΔY i := by
  constructor
  · intro h i
    have hi := congrFun h i
    rwa [row_mul_eq_submatrix_vecMul hA (X + ΔX) i] at hi
  · intro h
    ext i t
    have hi := congrFun (h i) t
    rw [← row_mul_eq_submatrix_vecMul hA (X + ΔX) i] at hi
    exact hi

/-- Specialization of row-wise TLS constraint decoupling to tridiagonal matrices
(`Ap:localTLS`). -/
theorem tridiagonal_mul_add_eq_iff {𝕜 m : Type*} [CommSemiring 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsTridiagonal)
    (X Y ΔX ΔY : Matrix (Fin n) m 𝕜) :
    A * (X + ΔX) = Y + ΔY ↔
      ∀ i : Fin n, (fun k : tridiagSupport n i ↦ A i k) ᵥ*
          ((X + ΔX).submatrix (fun k : tridiagSupport n i ↦ (k : Fin n)) id) =
        Y i + ΔY i := by
  have hmem : A ∈ sparsitySet (tridiagSupport n) := by
    rwa [sparsitySet_tridiagSupport_eq]
  exact sparse_mul_add_eq_iff hmem X Y ΔX ΔY

private lemma norm_sq_toLp_two {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] (u : ι → 𝕜) :
    ‖WithLp.toLp 2 u‖ ^ 2 = ∑ t : ι, ‖u t‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Row-wise local Total Least Squares perturbation lower bound (`Ap:localTLS`): for any row `i`
with local support `S i`, local coefficient row `a_i := fun k : S i ↦ A i k`, local snapshot block
`X_i := X.submatrix (fun k : S i ↦ (k : n)) id`, and any local perturbations `ΔX_i, Δy_i`
satisfying `a_i ᵥ* (X_i + ΔX_i) = Y i + Δy_i`,
`‖Y i - a_i ᵥ* X_i‖₂² / (1 + ‖a_i‖₂²) ≤ ‖ΔX_i‖_F² + ‖Δy_i‖₂²`. -/
theorem localTLS_row_lower_bound {𝕜 n m : Type*} [RCLike 𝕜] [Fintype m]
    (S : n → Finset n) (X Y : Matrix n m 𝕜) (A : Matrix n n 𝕜) (i : n)
    (ΔX_i : Matrix (S i) m 𝕜) (Δy_i : m → 𝕜)
    (hEq : (fun k : S i ↦ A i k) ᵥ*
        (X.submatrix (fun k : S i ↦ (k : n)) id + ΔX_i) = Y i + Δy_i) :
    ‖WithLp.toLp 2 (Y i - (fun k : S i ↦ A i k) ᵥ*
        X.submatrix (fun k : S i ↦ (k : n)) id)‖ ^ 2 /
        (1 + ‖WithLp.toLp 2 (fun k : S i ↦ A i k)‖ ^ 2) ≤
      ‖ΔX_i‖ ^ 2 + ‖WithLp.toLp 2 Δy_i‖ ^ 2 := by
  set a_i : S i → 𝕜 := fun k ↦ A i k
  set X_i : Matrix (S i) m 𝕜 := X.submatrix (fun k : S i ↦ (k : n)) id
  have hden : 0 < 1 + ‖WithLp.toLp 2 a_i‖ ^ 2 := by positivity
  rw [div_le_iff₀ hden, norm_sq_toLp_two, norm_sq_toLp_two, norm_sq_toLp_two,
    frobenius_norm_sq_eq_sum]
  have hres : ∀ t : m, (Y i - a_i ᵥ* X_i) t = (a_i ᵥ* ΔX_i) t - Δy_i t := by
    intro t
    have ht := congrFun hEq t
    rw [Matrix.vecMul_add] at ht
    simp only [Pi.add_apply, Pi.sub_apply] at ht ⊢
    linear_combination -ht
  have hpt : ∀ t : m, ‖(Y i - a_i ᵥ* X_i) t‖ ^ 2 ≤
      (∑ k : S i, ‖ΔX_i k t‖ ^ 2 + ‖Δy_i t‖ ^ 2) * (1 + ∑ k : S i, ‖a_i k‖ ^ 2) := by
    intro t
    let u : Option (S i) → ℝ := Option.elim' 1 fun k ↦ ‖a_i k‖
    let v : Option (S i) → ℝ := Option.elim' ‖Δy_i t‖ fun k ↦ ‖ΔX_i k t‖
    have hle1 : ‖(Y i - a_i ᵥ* X_i) t‖ ≤ ∑ o : Option (S i), u o * v o := by
      rw [hres t, Fintype.sum_option]
      calc
        ‖(a_i ᵥ* ΔX_i) t - Δy_i t‖
          ≤ ‖(a_i ᵥ* ΔX_i) t‖ + ‖Δy_i t‖ := norm_sub_le _ _
        _ ≤ (∑ k : S i, ‖a_i k * ΔX_i k t‖) + ‖Δy_i t‖ := by
              gcongr
              exact norm_sum_le Finset.univ (fun k : S i ↦ a_i k * ΔX_i k t)
        _ = u none * v none + ∑ k : S i, u (some k) * v (some k) := by
              simp [u, v, add_comm]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Option (S i))) u v
    have hsq : ‖(Y i - a_i ᵥ* X_i) t‖ ^ 2 ≤ (∑ o : Option (S i), u o * v o) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle1 2
    have hu2 : ∑ o : Option (S i), u o ^ 2 = 1 + ∑ k : S i, ‖a_i k‖ ^ 2 := by
      rw [Fintype.sum_option]
      simp [u]
    have hv2 : ∑ o : Option (S i), v o ^ 2 = ∑ k : S i, ‖ΔX_i k t‖ ^ 2 + ‖Δy_i t‖ ^ 2 := by
      rw [Fintype.sum_option]
      simp [v, add_comm]
    rw [hu2, hv2, mul_comm] at hcs
    exact hsq.trans hcs
  calc
    ∑ t : m, ‖(Y i - a_i ᵥ* X_i) t‖ ^ 2
      ≤ ∑ t : m, (∑ k : S i, ‖ΔX_i k t‖ ^ 2 + ‖Δy_i t‖ ^ 2) * (1 + ∑ k : S i, ‖a_i k‖ ^ 2) :=
          Finset.sum_le_sum fun t _ ↦ hpt t
    _ = ((∑ t : m, ∑ k : S i, ‖ΔX_i k t‖ ^ 2) + ∑ t : m, ‖Δy_i t‖ ^ 2) *
          (1 + ∑ k : S i, ‖a_i k‖ ^ 2) := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib]
    _ = ((∑ k : S i, ∑ t : m, ‖ΔX_i k t‖ ^ 2) + ∑ t : m, ‖Δy_i t‖ ^ 2) *
          (1 + ∑ k : S i, ‖a_i k‖ ^ 2) := by
          rw [Finset.sum_comm]

/-- Explicit attainment of the row-wise local Total Least Squares lower bound (`Ap:localTLS`):
for every row `i`, explicit local perturbations `ΔX_i, Δy_i` satisfy
`a_i ᵥ* (X_i + ΔX_i) = Y i + Δy_i` with exact equality
`‖ΔX_i‖_F² + ‖Δy_i‖₂² = ‖Y i - a_i ᵥ* X_i‖₂² / (1 + ‖a_i‖₂²)`. -/
theorem exists_localTLS_row_attains {𝕜 n m : Type*} [RCLike 𝕜] [Fintype m]
    (S : n → Finset n) (X Y : Matrix n m 𝕜) (A : Matrix n n 𝕜) (i : n) :
    ∃ (ΔX_i : Matrix (S i) m 𝕜) (Δy_i : m → 𝕜),
      (fun k : S i ↦ A i k) ᵥ*
          (X.submatrix (fun k : S i ↦ (k : n)) id + ΔX_i) = Y i + Δy_i ∧
        ‖ΔX_i‖ ^ 2 + ‖WithLp.toLp 2 Δy_i‖ ^ 2 =
          ‖WithLp.toLp 2 (Y i - (fun k : S i ↦ A i k) ᵥ*
              X.submatrix (fun k : S i ↦ (k : n)) id)‖ ^ 2 /
            (1 + ‖WithLp.toLp 2 (fun k : S i ↦ A i k)‖ ^ 2) := by
  set a_i : S i → 𝕜 := fun k ↦ A i k
  set X_i : Matrix (S i) m 𝕜 := X.submatrix (fun k : S i ↦ (k : n)) id
  set r_i : m → 𝕜 := Y i - a_i ᵥ* X_i
  set d : ℝ := 1 + ‖WithLp.toLp 2 a_i‖ ^ 2
  have hd_pos : 0 < d := by positivity
  have hd_ne : (d : 𝕜) ≠ 0 := by exact_mod_cast hd_pos.ne'
  let ΔX_i : Matrix (S i) m 𝕜 := Matrix.of fun k t ↦ (star (a_i k) * r_i t) / (d : 𝕜)
  let Δy_i : m → 𝕜 := fun t ↦ -(r_i t) / (d : 𝕜)
  refine ⟨ΔX_i, Δy_i, ?_, ?_⟩
  · ext t
    rw [Matrix.vecMul_add]
    simp only [Pi.add_apply, Matrix.vecMul, dotProduct, ΔX_i, Δy_i, Matrix.of_apply]
    have hsum : ∑ k : S i, a_i k * (star (a_i k) * r_i t / (d : 𝕜)) =
        (((‖WithLp.toLp 2 a_i‖ ^ 2 : ℝ) : 𝕜) / (d : 𝕜)) * r_i t := by
      have hterm : ∀ k : S i, a_i k * (star (a_i k) * r_i t / (d : 𝕜)) =
          ((‖a_i k‖ ^ 2 : ℝ) : 𝕜) * (r_i t / (d : 𝕜)) := by
        intro k
        rw [RCLike.star_def, ← mul_div_assoc, ← mul_assoc, RCLike.mul_conj, ← map_pow,
          mul_div_assoc]
      simp_rw [hterm, ← Finset.sum_mul, ← map_sum, ← norm_sq_toLp_two a_i]
      ring
    rw [hsum]
    have hcomb : (((‖WithLp.toLp 2 a_i‖ ^ 2 : ℝ) : 𝕜) / (d : 𝕜)) * r_i t + r_i t / (d : 𝕜) =
        r_i t := by
      have hd_eq : ((‖WithLp.toLp 2 a_i‖ ^ 2 : ℝ) : 𝕜) + 1 = (d : 𝕜) := by
        simp [d, add_comm]
      calc
        (((‖WithLp.toLp 2 a_i‖ ^ 2 : ℝ) : 𝕜) / (d : 𝕜)) * r_i t + r_i t / (d : 𝕜)
          = ((((‖WithLp.toLp 2 a_i‖ ^ 2 : ℝ) : 𝕜) + 1) / (d : 𝕜)) * r_i t := by ring
        _ = ((d : 𝕜) / (d : 𝕜)) * r_i t := by rw [hd_eq]
        _ = r_i t := by rw [div_self hd_ne, one_mul]
    have hr : r_i t = Y i t - ∑ k : S i, a_i k * X_i k t := rfl
    calc
      (∑ k : S i, a_i k * X_i k t) +
          (((‖WithLp.toLp 2 a_i‖ ^ 2 : ℝ) : 𝕜) / (d : 𝕜)) * r_i t
        = (∑ k : S i, a_i k * X_i k t) +
            ((((‖WithLp.toLp 2 a_i‖ ^ 2 : ℝ) : 𝕜) / (d : 𝕜)) * r_i t + r_i t / (d : 𝕜)) +
            -(r_i t) / (d : 𝕜) := by ring
      _ = (∑ k : S i, a_i k * X_i k t) + r_i t + -(r_i t) / (d : 𝕜) := by rw [hcomb]
      _ = Y i t + -(r_i t) / (d : 𝕜) := by rw [hr]; ring
  · rw [frobenius_norm_sq_eq_sum, norm_sq_toLp_two Δy_i, norm_sq_toLp_two r_i]
    have hXnorm : ∑ k : S i, ∑ t : m, ‖ΔX_i k t‖ ^ 2 =
        ‖WithLp.toLp 2 a_i‖ ^ 2 * (∑ t : m, ‖r_i t‖ ^ 2) / d ^ 2 := by
      have hterm : ∀ k : S i, ∀ t : m,
          ‖ΔX_i k t‖ ^ 2 = ‖a_i k‖ ^ 2 * ‖r_i t‖ ^ 2 / d ^ 2 := by
        intro k t
        simp only [ΔX_i, Matrix.of_apply, norm_div, norm_mul, norm_star, RCLike.norm_ofReal,
          abs_of_pos hd_pos, div_pow, mul_pow]
      simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul,
        ← norm_sq_toLp_two a_i]
    have hynorm : ∑ t : m, ‖Δy_i t‖ ^ 2 = (∑ t : m, ‖r_i t‖ ^ 2) / d ^ 2 := by
      have hterm : ∀ t : m, ‖Δy_i t‖ ^ 2 = ‖r_i t‖ ^ 2 / d ^ 2 := by
        intro t
        simp only [Δy_i, norm_div, norm_neg, RCLike.norm_ofReal, abs_of_pos hd_pos, div_pow]
      simp_rw [hterm, ← Finset.sum_div]
    rw [hXnorm, hynorm]
    have hd_ne_r : d ≠ 0 := hd_pos.ne'
    have hnum : ‖WithLp.toLp 2 a_i‖ ^ 2 * (∑ t : m, ‖r_i t‖ ^ 2) / d ^ 2 +
        (∑ t : m, ‖r_i t‖ ^ 2) / d ^ 2 =
        d * (∑ t : m, ‖r_i t‖ ^ 2) / d ^ 2 := by
      simp only [d]; ring
    rw [hnum]
    field_simp [hd_ne_r]

/-- Global-to-local TLS lower bound for a sparse matrix `A ∈ sparsitySet S` (`Ap:localTLS`): if
`A * (X + ΔX) = Y + ΔY`, then each row `i` satisfies the local TLS lower bound in terms of the
local support rows of `ΔX` and row `i` of `ΔY`. -/
theorem sparse_localTLS_row_lower_bound {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m]
    {S : n → Finset n} {A : Matrix n n 𝕜} (hA : A ∈ sparsitySet S)
    (X Y ΔX ΔY : Matrix n m 𝕜) (hEq : A * (X + ΔX) = Y + ΔY) (i : n) :
    ‖WithLp.toLp 2 ((Y - A * X) i)‖ ^ 2 /
        (1 + ‖WithLp.toLp 2 (fun k : S i ↦ A i k)‖ ^ 2) ≤
      ‖ΔX.submatrix (fun k : S i ↦ (k : n)) id‖ ^ 2 + ‖WithLp.toLp 2 (ΔY i)‖ ^ 2 := by
  have hrow : (Y - A * X) i =
      Y i - (fun k : S i ↦ A i k) ᵥ* X.submatrix (fun k : S i ↦ (k : n)) id := by
    have hsub : (Y - A * X) i = Y i - (A * X) i := rfl
    rw [hsub, row_mul_eq_submatrix_vecMul hA X i]
  have hloc := (sparse_mul_add_eq_iff hA X Y ΔX ΔY).mp hEq i
  have hsubadd : (X + ΔX).submatrix (fun k : S i ↦ (k : n)) id =
      X.submatrix (fun k : S i ↦ (k : n)) id + ΔX.submatrix (fun k : S i ↦ (k : n)) id := rfl
  rw [hsubadd] at hloc
  rw [hrow]
  exact localTLS_row_lower_bound S X Y A i (ΔX.submatrix (fun k : S i ↦ (k : n)) id) (ΔY i) hloc

/-! ### 3. Weaker Spatial Locality / Weighted Tikhonov (`Ap:localGen`, Formalization Note #5) -/

/-- Literal unsquared weak-locality objective printed in `Eq:localWeak`:
`‖Y - A * X‖ + lam * ‖H ⊙ A‖`. -/
noncomputable def weakLocalCostUnsquared {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m]
    (X Y : Matrix n m 𝕜) (H : Matrix n n 𝕜) (lam : ℝ) (A : Matrix n n 𝕜) : ℝ :=
  ‖Y - A * X‖ + lam * ‖H ⊙ A‖

/-- Definitional unfolding of `weakLocalCostUnsquared`. -/
theorem weakLocalCostUnsquared_def {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m]
    (X Y : Matrix n m 𝕜) (H : Matrix n n 𝕜) (lam : ℝ) (A : Matrix n n 𝕜) :
    weakLocalCostUnsquared X Y H lam A = ‖Y - A * X‖ + lam * ‖H ⊙ A‖ := by
  rfl

/-- Repaired squared weighted Tikhonov objective for weak spatial locality:
`‖Y - A * X‖ ^ 2 + lam * ‖H ⊙ A‖ ^ 2`. -/
noncomputable def weakLocalCost {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m]
    (X Y : Matrix n m 𝕜) (H : Matrix n n 𝕜) (lam : ℝ) (A : Matrix n n 𝕜) : ℝ :=
  ‖Y - A * X‖ ^ 2 + lam * ‖H ⊙ A‖ ^ 2

/-- Definitional unfolding of `weakLocalCost`. -/
theorem weakLocalCost_def {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m]
    (X Y : Matrix n m 𝕜) (H : Matrix n n 𝕜) (lam : ℝ) (A : Matrix n n 𝕜) :
    weakLocalCost X Y H lam A = ‖Y - A * X‖ ^ 2 + lam * ‖H ⊙ A‖ ^ 2 := by
  rfl

/-- Row-wise regularized Gram matrix `X * Xᴴ + lam • diag(|H i j|²)` for the repaired squared
weak-locality objective. -/
def weakLocalGram {𝕜 n m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq n]
    (X : Matrix n m 𝕜) (H : Matrix n n 𝕜) (lam : ℝ) (i : n) : Matrix n n 𝕜 :=
  X * Xᴴ + (lam : 𝕜) • Matrix.diagonal fun j ↦ ((‖H i j‖ ^ 2 : ℝ) : 𝕜)

/-- Definitional unfolding of `weakLocalGram`. -/
theorem weakLocalGram_def {𝕜 n m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq n]
    (X : Matrix n m 𝕜) (H : Matrix n n 𝕜) (lam : ℝ) (i : n) :
    weakLocalGram X H lam i =
      X * Xᴴ + (lam : 𝕜) • Matrix.diagonal fun j ↦ ((‖H i j‖ ^ 2 : ℝ) : 𝕜) := by
  rfl

/-- Repaired closed-form weak-locality piDMD solution:
row `i` equals `(Y * Xᴴ) i ᵥ* (X * Xᴴ + lam • diag(|H i j|²))⁻¹`. -/
noncomputable def weakLocalPiDMD {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Fintype m] (X Y : Matrix n m 𝕜) (H : Matrix n n 𝕜) (lam : ℝ) : Matrix n n 𝕜 :=
  Matrix.of fun i ↦ (Y * Xᴴ) i ᵥ* (weakLocalGram X H lam i)⁻¹

/-- Definitional unfolding of `weakLocalPiDMD`. -/
theorem weakLocalPiDMD_def {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m]
    (X Y : Matrix n m 𝕜) (H : Matrix n n 𝕜) (lam : ℝ) :
    weakLocalPiDMD X Y H lam = Matrix.of fun i ↦ (Y * Xᴴ) i ᵥ* (weakLocalGram X H lam i)⁻¹ := by
  rfl

/-- Row formula for `weakLocalPiDMD`. -/
@[simp]
theorem weakLocalPiDMD_row {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m]
    (X Y : Matrix n m 𝕜) (H : Matrix n n 𝕜) (lam : ℝ) (i : n) :
    weakLocalPiDMD X Y H lam i = (Y * Xᴴ) i ᵥ* (weakLocalGram X H lam i)⁻¹ := by
  rfl

/-- Literal formula printed in `Eq:weakSol`, which omits both the regularization factor `lam` and
the squares on the weights `H i j`. -/
noncomputable def weakLocalPaperFormula {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Fintype m] (X Y : Matrix n m 𝕜) (H : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  Matrix.of fun i ↦ (Y * Xᴴ) i ᵥ* (X * Xᴴ + Matrix.diagonal (H i))⁻¹

/-- Definitional unfolding of `weakLocalPaperFormula`. -/
theorem weakLocalPaperFormula_def {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Fintype m] (X Y : Matrix n m 𝕜) (H : Matrix n n 𝕜) :
    weakLocalPaperFormula X Y H =
      Matrix.of fun i ↦ (Y * Xᴴ) i ᵥ* (X * Xᴴ + Matrix.diagonal (H i))⁻¹ := by
  rfl

/-- Formalization Note #5 counterexample: on `1 × 1` real matrices with `X = 1`, `Y = 1`, `H = 2`,
and `lam = 3` (strictly positive weights and invertible `X * Xᴴ + diag(H i)`), the literal printed
formula `weakLocalPaperFormula X Y H = 1/3` fails to minimize both the literal unsquared objective
`Eq:localWeak` (beaten by `A = 0`) and the intended squared objective `weakLocalCost` (beaten by
`weakLocalPiDMD X Y H 3 = 1/13`). -/
theorem erratum_weakLocal_counterexample :
    ∃ (X Y H : Matrix (Fin 1) (Fin 1) ℝ) (lam : ℝ),
      0 < lam ∧ (∀ i j, 0 < H i j) ∧
      (∀ i, IsUnit (X * Xᴴ + Matrix.diagonal (H i))) ∧
      weakLocalCostUnsquared X Y H lam 0 <
        weakLocalCostUnsquared X Y H lam (weakLocalPaperFormula X Y H) ∧
      weakLocalCost X Y H lam (weakLocalPiDMD X Y H lam) <
        weakLocalCost X Y H lam (weakLocalPaperFormula X Y H) := by
  let X : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Y : Matrix (Fin 1) (Fin 1) ℝ := 1
  let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
  let lam : ℝ := 3
  have hG : X * Xᴴ + Matrix.diagonal (H 0) = Matrix.of fun _ _ ↦ (3 : ℝ) := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi; subst hj
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Matrix.of_apply, X, H, Fin.sum_univ_one, Matrix.one_apply_eq]
    norm_num
  have hG_unit : ∀ i : Fin 1, IsUnit (X * Xᴴ + Matrix.diagonal (H i)) := by
    intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [Matrix.isUnit_iff_isUnit_det, hG]
    simp
  have hlit : weakLocalPaperFormula X Y H = Matrix.of fun _ _ ↦ (1 / 3 : ℝ) := by
    have hinv : (X * Xᴴ + Matrix.diagonal (H 0))⁻¹ = Matrix.of fun _ _ ↦ (1 / 3 : ℝ) := by
      rw [hG]
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi; subst hj
    rw [weakLocalPaperFormula_def]
    simp only [Matrix.of_apply]
    rw [hinv]
    simp [X, Y, Matrix.vecMul, dotProduct]
  refine ⟨X, Y, H, lam, by norm_num [lam], fun _ _ ↦ by norm_num [H], hG_unit, ?_, ?_⟩
  · rw [hlit, weakLocalCostUnsquared_def, weakLocalCostUnsquared_def]
    have hnorm1 : ∀ c : ℝ, ‖(Matrix.of fun (_ _ : Fin 1) ↦ c)‖ = |c| := by
      intro c
      have hsq : ‖(Matrix.of fun (_ _ : Fin 1) ↦ c)‖ ^ 2 = |c| ^ 2 := by
        rw [frobenius_norm_sq_eq_sum]
        simp [Real.norm_eq_abs]
      nlinarith [norm_nonneg (Matrix.of fun (_ _ : Fin 1) ↦ c), abs_nonneg c]
    have hA0 : Y - (0 : Matrix (Fin 1) (Fin 1) ℝ) * X = Matrix.of fun _ _ ↦ (1 : ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [X, Y]
    have hH0 : H ⊙ (0 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.of fun _ _ ↦ (0 : ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [H]
    have hA1 : Y - (Matrix.of fun _ _ ↦ (1 / 3 : ℝ)) * X = Matrix.of fun _ _ ↦ (2 / 3 : ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [X, Y]; norm_num
    have hH1 : H ⊙ (Matrix.of fun _ _ ↦ (1 / 3 : ℝ)) = Matrix.of fun _ _ ↦ (2 / 3 : ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [H]; norm_num
    rw [hA0, hH0, hA1, hH1]
    simp_rw [hnorm1]
    norm_num [lam]
  · have hopt : weakLocalPiDMD X Y H lam = Matrix.of fun _ _ ↦ (1 / 13 : ℝ) := by
      have hGopt : weakLocalGram X H lam 0 = Matrix.of fun _ _ ↦ (13 : ℝ) := by
        ext i j; fin_cases i; fin_cases j
        simp [weakLocalGram_def, X, H, lam]; norm_num
      have hinv : (weakLocalGram X H lam 0)⁻¹ = Matrix.of fun _ _ ↦ (1 / 13 : ℝ) := by
        rw [hGopt]
        apply Matrix.inv_eq_right_inv
        ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
      ext i j; fin_cases i; fin_cases j
      simp [weakLocalPiDMD_row, hinv, X, Y, Matrix.vecMul, dotProduct]
    rw [hlit, hopt, weakLocalCost_def, weakLocalCost_def, frobenius_norm_sq_eq_sum,
      frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum]
    simp only [Fin.sum_univ_one, Matrix.sub_apply, Matrix.mul_apply, Matrix.hadamard_apply,
      Matrix.of_apply, X, Y, H, lam, Matrix.one_apply_eq, Real.norm_eq_abs, sq_abs]
    norm_num

/-- Row-wise decomposition of the repaired squared weak-locality objective. -/
theorem weakLocalCost_eq_sum_rows {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m]
    (X Y : Matrix n m 𝕜) (H : Matrix n n 𝕜) (lam : ℝ) (A : Matrix n n 𝕜) :
    weakLocalCost X Y H lam A =
      ∑ i : n, (‖WithLp.toLp 2 (Y i - A i ᵥ* X)‖ ^ 2 +
        lam * ∑ j : n, ‖H i j‖ ^ 2 * ‖A i j‖ ^ 2) := by
  rw [weakLocalCost_def, frobenius_norm_sq_eq_sum_rows, frobenius_norm_sq_eq_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow : (Y - A * X) i = Y i - A i ᵥ* X := by
    ext t; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
  rw [hrow]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.hadamard_apply, norm_mul, mul_pow]

/-- The row-wise regularized Gram matrix `weakLocalGram X H lam i` is positive semidefinite
whenever `0 ≤ lam`. -/
theorem weakLocalGram_posSemidef {𝕜 n m : Type*} [RCLike 𝕜] [DecidableEq n]
    [Fintype m] (X : Matrix n m 𝕜) (H : Matrix n n 𝕜) {lam : ℝ} (hlam : 0 ≤ lam) (i : n) :
    (weakLocalGram X H lam i).PosSemidef := by
  rw [weakLocalGram_def]
  have h1 : (X * Xᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose X
  have h2 : ((lam : 𝕜) • Matrix.diagonal fun j ↦ ((‖H i j‖ ^ 2 : ℝ) : 𝕜)).PosSemidef := by
    have hsmul : ((lam : 𝕜) • Matrix.diagonal fun j ↦ ((‖H i j‖ ^ 2 : ℝ) : 𝕜)) =
        Matrix.diagonal fun j ↦ (((lam * ‖H i j‖ ^ 2 : ℝ) : 𝕜)) := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    rw [hsmul, Matrix.posSemidef_diagonal_iff]
    intro j
    exact RCLike.ofReal_nonneg.mpr (mul_nonneg hlam (sq_nonneg _))
  exact h1.add h2

/-- If `0 < lam` and row `i` of `H` has all nonzero weights, then `weakLocalGram X H lam i` is
positive definite (and hence invertible). -/
theorem weakLocalGram_posDef_of_ne_zero {𝕜 n m : Type*} [RCLike 𝕜] [DecidableEq n]
    [Fintype m] (X : Matrix n m 𝕜) (H : Matrix n n 𝕜) {lam : ℝ} (hlam : 0 < lam) {i : n}
    (hH : ∀ j, H i j ≠ 0) :
    (weakLocalGram X H lam i).PosDef := by
  rw [weakLocalGram_def]
  have h1 : (X * Xᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose X
  have h2 : ((lam : 𝕜) • Matrix.diagonal fun j ↦ ((‖H i j‖ ^ 2 : ℝ) : 𝕜)).PosDef := by
    have hsmul : ((lam : 𝕜) • Matrix.diagonal fun j ↦ ((‖H i j‖ ^ 2 : ℝ) : 𝕜)) =
        Matrix.diagonal fun j ↦ (((lam * ‖H i j‖ ^ 2 : ℝ) : 𝕜)) := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    rw [hsmul, Matrix.posDef_diagonal_iff]
    intro j
    exact RCLike.ofReal_pos.mpr (mul_pos hlam (sq_pos_of_pos (norm_pos_iff.mpr (hH j))))
  rw [add_comm]
  exact h2.add_posSemidef h1

/-- If `X * Xᴴ` is positive definite and `0 ≤ lam`, then `weakLocalGram X H lam i` is positive
definite. -/
theorem weakLocalGram_posDef_of_posDef {𝕜 n m : Type*} [RCLike 𝕜] [DecidableEq n]
    [Fintype m] {X : Matrix n m 𝕜} (hX : (X * Xᴴ).PosDef) (H : Matrix n n 𝕜) {lam : ℝ}
    (hlam : 0 ≤ lam) (i : n) :
    (weakLocalGram X H lam i).PosDef := by
  rw [weakLocalGram_def]
  have h2 : ((lam : 𝕜) • Matrix.diagonal fun j ↦ ((‖H i j‖ ^ 2 : ℝ) : 𝕜)).PosSemidef := by
    have hsmul : ((lam : 𝕜) • Matrix.diagonal fun j ↦ ((‖H i j‖ ^ 2 : ℝ) : 𝕜)) =
        Matrix.diagonal fun j ↦ (((lam * ‖H i j‖ ^ 2 : ℝ) : 𝕜)) := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    rw [hsmul, Matrix.posSemidef_diagonal_iff]
    intro j
    exact RCLike.ofReal_nonneg.mpr (mul_nonneg hlam (sq_nonneg _))
  exact hX.add_posSemidef h2

private lemma weakLocalRow_quadratic_expand {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Fintype m] (X Y : Matrix n m 𝕜) (H : Matrix n n 𝕜) (lam : ℝ) (i : n) (a δ : n → 𝕜) :
    (‖WithLp.toLp 2 (Y i - (a + δ) ᵥ* X)‖ ^ 2 + lam * ∑ j : n, ‖H i j‖ ^ 2 * ‖(a + δ) j‖ ^ 2) =
      (‖WithLp.toLp 2 (Y i - a ᵥ* X)‖ ^ 2 + lam * ∑ j : n, ‖H i j‖ ^ 2 * ‖a j‖ ^ 2) +
        2 * RCLike.re (star δ ⬝ᵥ (a ᵥ* weakLocalGram X H lam i - (Y * Xᴴ) i)) +
        (‖WithLp.toLp 2 (δ ᵥ* X)‖ ^ 2 + lam * ∑ j : n, ‖H i j‖ ^ 2 * ‖δ j‖ ^ 2) := by
  have hnorm_sq : ∀ (u : m → 𝕜), ‖WithLp.toLp 2 u‖ ^ 2 = ∑ t : m, ‖u t‖ ^ 2 := by
    intro u
    rw [EuclideanSpace.norm_eq]
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hadd_sq : ∀ x y : 𝕜, ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * RCLike.re (star y * x) + ‖y‖ ^ 2 := by
    intro x y
    have h1 : ‖x + y‖ ^ 2 = RCLike.re (star (x + y) * (x + y)) := by
      rw [RCLike.star_def, mul_comm, RCLike.mul_conj]; simp
    have h2 : ‖x‖ ^ 2 = RCLike.re (star x * x) := by
      rw [RCLike.star_def, mul_comm, RCLike.mul_conj]; simp
    have h3 : ‖y‖ ^ 2 = RCLike.re (star y * y) := by
      rw [RCLike.star_def, mul_comm, RCLike.mul_conj]; simp
    have hcross : RCLike.re (star x * y) = RCLike.re (star y * x) := by
      have hc : star (star y * x) = star x * y := by simp [mul_comm]
      rw [← hc, RCLike.star_def, RCLike.conj_re]
    rw [h1, h2, h3, star_add, add_mul, mul_add, mul_add, map_add, map_add, map_add, hcross]
    ring
  have hsub_sq : ∀ x y : 𝕜, ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * RCLike.re (star y * x) + ‖y‖ ^ 2 := by
    intro x y
    have h := hadd_sq x (-y)
    rw [sub_eq_add_neg, h, norm_neg, star_neg, neg_mul, map_neg]
    ring
  have hpart1 : ‖WithLp.toLp 2 (Y i - (a + δ) ᵥ* X)‖ ^ 2 =
      ‖WithLp.toLp 2 (Y i - a ᵥ* X)‖ ^ 2 +
        2 * RCLike.re (star δ ⬝ᵥ (a ᵥ* (X * Xᴴ) - (Y * Xᴴ) i)) +
        ‖WithLp.toLp 2 (δ ᵥ* X)‖ ^ 2 := by
    rw [hnorm_sq, hnorm_sq, hnorm_sq]
    have hsplit : ∀ t : m, (Y i - (a + δ) ᵥ* X) t = (Y i - a ᵥ* X) t - (δ ᵥ* X) t := by
      intro t
      simp only [Pi.sub_apply, Matrix.add_vecMul, Pi.add_apply]
      ring
    simp_rw [hsplit, hsub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hcross : -(∑ t : m, RCLike.re (star ((δ ᵥ* X) t) * (Y i - a ᵥ* X) t)) =
        RCLike.re (star δ ⬝ᵥ (a ᵥ* (X * Xᴴ) - (Y * Xᴴ) i)) := by
      rw [← map_sum, ← map_neg]
      congr 1
      simp only [dotProduct, Pi.star_apply, Pi.sub_apply, Matrix.vecMul, Matrix.mul_apply,
        Matrix.conjTranspose_apply, star_sum, star_mul', mul_sub, Finset.sum_mul, Finset.mul_sum,
        Finset.sum_sub_distrib, neg_sub]
      congr 1
      · rw [Finset.sum_comm]
        conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
          Finset.sum_congr rfl fun x _ ↦ by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
    linarith
  have hpart2 : lam * ∑ j : n, ‖H i j‖ ^ 2 * ‖(a + δ) j‖ ^ 2 =
      lam * (∑ j : n, ‖H i j‖ ^ 2 * ‖a j‖ ^ 2) +
        2 * RCLike.re (star δ ⬝ᵥ
          (a ᵥ* ((lam : 𝕜) • Matrix.diagonal fun j ↦ ((‖H i j‖ ^ 2 : ℝ) : 𝕜)))) +
        lam * ∑ j : n, ‖H i j‖ ^ 2 * ‖δ j‖ ^ 2 := by
    have hdiag : ∀ j : n,
        (a ᵥ* ((lam : 𝕜) • Matrix.diagonal fun k ↦ ((‖H i k‖ ^ 2 : ℝ) : 𝕜))) j =
        ((lam * ‖H i j‖ ^ 2 : ℝ) : 𝕜) * a j := by
      intro j
      simp [Matrix.vecMul, dotProduct, Matrix.diagonal_apply, mul_comm]
    have hcross : lam * (∑ j : n, ‖H i j‖ ^ 2 * (2 * RCLike.re (star (δ j) * a j))) =
        2 * RCLike.re (star δ ⬝ᵥ
          (a ᵥ* ((lam : 𝕜) • Matrix.diagonal fun j ↦ ((‖H i j‖ ^ 2 : ℝ) : 𝕜)))) := by
      rw [dotProduct, map_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Pi.star_apply, hdiag j, mul_left_comm (star (δ j)), RCLike.re_ofReal_mul]
      ring
    have hexp : ∑ j : n, ‖H i j‖ ^ 2 * ‖(a + δ) j‖ ^ 2 =
        (∑ j : n, ‖H i j‖ ^ 2 * ‖a j‖ ^ 2) +
        (∑ j : n, ‖H i j‖ ^ 2 * (2 * RCLike.re (star (δ j) * a j))) +
        (∑ j : n, ‖H i j‖ ^ 2 * ‖δ j‖ ^ 2) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Pi.add_apply, hadd_sq]
      ring
    rw [hexp, mul_add, mul_add, hcross]
  have hG : a ᵥ* weakLocalGram X H lam i - (Y * Xᴴ) i =
      (a ᵥ* (X * Xᴴ) - (Y * Xᴴ) i) +
        a ᵥ* ((lam : 𝕜) • Matrix.diagonal fun j ↦ ((‖H i j‖ ^ 2 : ℝ) : 𝕜)) := by
    rw [weakLocalGram_def, Matrix.vecMul_add]
    abel
  rw [hpart1, hpart2, hG, dotProduct_add, map_add]
  ring

/-- Exact first-order optimality characterization for the repaired squared weak-locality objective
(`0 ≤ lam`): `A` minimizes `weakLocalCost X Y H lam` globally iff every row satisfies the linear
normal equation `A i ᵥ* weakLocalGram X H lam i = (Y * Xᴴ) i`. -/
theorem isMin_weakLocalCost_iff {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m]
    (X Y : Matrix n m 𝕜) (H : Matrix n n 𝕜) {lam : ℝ} (hlam : 0 ≤ lam) (A : Matrix n n 𝕜) :
    (∀ B : Matrix n n 𝕜, weakLocalCost X Y H lam A ≤ weakLocalCost X Y H lam B) ↔
      ∀ i : n, A i ᵥ* weakLocalGram X H lam i = (Y * Xᴴ) i := by
  constructor
  · intro hmin i
    set r : n → 𝕜 := A i ᵥ* weakLocalGram X H lam i - (Y * Xᴴ) i
    have hquad : ∀ t : ℝ,
        0 ≤ 2 * t * (∑ j : n, ‖r j‖ ^ 2) +
          t ^ 2 * (‖WithLp.toLp 2 (r ᵥ* X)‖ ^ 2 + lam * ∑ j : n, ‖H i j‖ ^ 2 * ‖r j‖ ^ 2) := by
      intro t
      let B : Matrix n n 𝕜 := A.updateRow i (A i + (t : 𝕜) • r)
      have hle := hmin B
      rw [weakLocalCost_eq_sum_rows, weakLocalCost_eq_sum_rows] at hle
      have hdiff :
          (∑ k : n, (‖WithLp.toLp 2 (Y k - B k ᵥ* X)‖ ^ 2 +
              lam * ∑ j : n, ‖H k j‖ ^ 2 * ‖B k j‖ ^ 2)) -
          (∑ k : n, (‖WithLp.toLp 2 (Y k - A k ᵥ* X)‖ ^ 2 +
              lam * ∑ j : n, ‖H k j‖ ^ 2 * ‖A k j‖ ^ 2)) =
          (‖WithLp.toLp 2 (Y i - (A i + (t : 𝕜) • r) ᵥ* X)‖ ^ 2 +
              lam * ∑ j : n, ‖H i j‖ ^ 2 * ‖(A i + (t : 𝕜) • r) j‖ ^ 2) -
          (‖WithLp.toLp 2 (Y i - A i ᵥ* X)‖ ^ 2 +
              lam * ∑ j : n, ‖H i j‖ ^ 2 * ‖A i j‖ ^ 2) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp [B]
        · intro k _ hk; simp [B, Matrix.updateRow_ne hk]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hge0 : 0 ≤
          (‖WithLp.toLp 2 (Y i - (A i + (t : 𝕜) • r) ᵥ* X)‖ ^ 2 +
              lam * ∑ j : n, ‖H i j‖ ^ 2 * ‖(A i + (t : 𝕜) • r) j‖ ^ 2) -
          (‖WithLp.toLp 2 (Y i - A i ᵥ* X)‖ ^ 2 +
              lam * ∑ j : n, ‖H i j‖ ^ 2 * ‖A i j‖ ^ 2) := by linarith
      rw [weakLocalRow_quadratic_expand X Y H lam i (A i) ((t : 𝕜) • r)] at hge0
      have h1 : RCLike.re (star ((t : 𝕜) • r) ⬝ᵥ r) = t * ∑ j : n, ‖r j‖ ^ 2 := by
        simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
          RCLike.star_def, RCLike.conj_ofReal, mul_assoc, ← Finset.mul_sum, RCLike.re_ofReal_mul]
        rw [map_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_comm, RCLike.mul_conj]
        simp
      have h2 : ‖WithLp.toLp 2 (((t : 𝕜) • r) ᵥ* X)‖ ^ 2 =
          t ^ 2 * ‖WithLp.toLp 2 (r ᵥ* X)‖ ^ 2 := by
        rw [Matrix.smul_vecMul, WithLp.toLp_smul, norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]
      have h3 : ∑ j : n, ‖H i j‖ ^ 2 * ‖((t : 𝕜) • r) j‖ ^ 2 =
          t ^ 2 * ∑ j : n, ‖H i j‖ ^ 2 * ‖r j‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Pi.smul_apply, norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]
        ring
      change 0 ≤ _ + 2 * RCLike.re (star ((t : 𝕜) • r) ⬝ᵥ r) + _ - _ at hge0
      rw [h1, h2, h3] at hge0
      linarith
    set s := ∑ j : n, ‖r j‖ ^ 2
    set c := ‖WithLp.toLp 2 (r ᵥ* X)‖ ^ 2 + lam * ∑ j : n, ‖H i j‖ ^ 2 * ‖r j‖ ^ 2
    have hs_nn : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hc_nn : 0 ≤ c := add_nonneg (sq_nonneg _)
      (mul_nonneg hlam (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    have hs0 : s = 0 := by
      by_contra hne
      have _hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hne)
      set t := -s / (c + 1)
      have hden : 0 < c + 1 := by linarith
      have ht := hquad t
      have hcalc : 2 * t * s + t ^ 2 * c = -(s ^ 2 * (c + 2)) / (c + 1) ^ 2 := by
        simp only [t]
        field_simp [hden.ne']
        ring
      rw [hcalc] at ht
      have hnum : 0 < s ^ 2 * (c + 2) := by positivity
      have hden2 : 0 < (c + 1) ^ 2 := by positivity
      have hneg : -(s ^ 2 * (c + 2)) / (c + 1) ^ 2 < 0 :=
        div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden2
      linarith
    have hr0 : r = 0 := by
      ext j
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg ‖r k‖).mp hs0 j
        (Finset.mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj0)
    exact sub_eq_zero.mp hr0
  · intro hnorm B
    rw [weakLocalCost_eq_sum_rows, weakLocalCost_eq_sum_rows]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsplit : B i = A i + (B i - A i) := by abel
    conv_rhs => rw [hsplit]
    rw [weakLocalRow_quadratic_expand X Y H lam i (A i) (B i - A i), hnorm i, sub_self,
      dotProduct_zero, map_zero, mul_zero, add_zero]
    have hnn : 0 ≤ ‖WithLp.toLp 2 ((B i - A i) ᵥ* X)‖ ^ 2 +
        lam * ∑ j : n, ‖H i j‖ ^ 2 * ‖(B i - A i) j‖ ^ 2 :=
      add_nonneg (sq_nonneg _)
        (mul_nonneg hlam (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    linarith

/-- Sharp repair for `Ap:localGen`: when each regularized Gram matrix `weakLocalGram X H lam i`
is invertible and `0 ≤ lam`, `weakLocalPiDMD X Y H lam` is the **unique** global minimizer of
`weakLocalCost X Y H lam`. -/
theorem existsUnique_isMin_weakLocalCost {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Fintype m] (X Y : Matrix n m 𝕜) (H : Matrix n n 𝕜) {lam : ℝ} (hlam : 0 ≤ lam)
    (hunit : ∀ i : n, IsUnit (weakLocalGram X H lam i)) :
    (∀ B : Matrix n n 𝕜,
        weakLocalCost X Y H lam (weakLocalPiDMD X Y H lam) ≤ weakLocalCost X Y H lam B) ∧
      ∀ A : Matrix n n 𝕜,
        (∀ B : Matrix n n 𝕜, weakLocalCost X Y H lam A ≤ weakLocalCost X Y H lam B) →
          A = weakLocalPiDMD X Y H lam := by
  have hGinvG : ∀ i : n, (weakLocalGram X H lam i)⁻¹ * weakLocalGram X H lam i = 1 :=
    fun i ↦ Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (hunit i))
  have hGGinv : ∀ i : n, weakLocalGram X H lam i * (weakLocalGram X H lam i)⁻¹ = 1 :=
    fun i ↦ Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (hunit i))
  refine ⟨(isMin_weakLocalCost_iff X Y H hlam (weakLocalPiDMD X Y H lam)).mpr fun i ↦ ?_,
    fun A hA ↦ ?_⟩
  · rw [weakLocalPiDMD_row, Matrix.vecMul_vecMul, hGinvG i, Matrix.vecMul_one]
  · have hnorm := (isMin_weakLocalCost_iff X Y H hlam A).mp hA
    ext i j
    have hi : A i = (Y * Xᴴ) i ᵥ* (weakLocalGram X H lam i)⁻¹ := by
      calc
        A i = A i ᵥ* (1 : Matrix n n 𝕜) := (Matrix.vecMul_one (A i)).symm
        _ = A i ᵥ* (weakLocalGram X H lam i * (weakLocalGram X H lam i)⁻¹) := by rw [hGGinv i]
        _ = (A i ᵥ* weakLocalGram X H lam i) ᵥ* (weakLocalGram X H lam i)⁻¹ := by
              rw [Matrix.vecMul_vecMul]
        _ = (Y * Xᴴ) i ᵥ* (weakLocalGram X H lam i)⁻¹ := by rw [hnorm i]
    exact congrFun hi j

/-- Corollary for positive-definite weights (`0 < lam`, all entries of `H` nonzero):
`weakLocalPiDMD X Y H lam` is the unique global minimizer of `weakLocalCost X Y H lam`. -/
theorem weakLocalPiDMD_isMin_unique_of_ne_zero {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] [Fintype m] (X Y : Matrix n m 𝕜) (H : Matrix n n 𝕜) {lam : ℝ}
    (hlam : 0 < lam) (hH : ∀ i j, H i j ≠ 0) :
    (∀ B : Matrix n n 𝕜,
        weakLocalCost X Y H lam (weakLocalPiDMD X Y H lam) ≤ weakLocalCost X Y H lam B) ∧
      ∀ A : Matrix n n 𝕜,
        (∀ B : Matrix n n 𝕜, weakLocalCost X Y H lam A ≤ weakLocalCost X Y H lam B) →
          A = weakLocalPiDMD X Y H lam :=
  existsUnique_isMin_weakLocalCost X Y H hlam.le fun i ↦
    (weakLocalGram_posDef_of_ne_zero X H hlam (hH i)).isUnit

/-! ### 4. Non-Vacuity Witnesses -/

/-- Non-vacuity witness for tridiagonal piDMD: a nontrivial `3 × 3` non-diagonal tridiagonal
matrix is recovered as the unique minimum-norm tridiagonal piDMD minimizer for `X = 1`. -/
theorem exists_tridiagonalPiDMD_witness :
    ∃ (X Y A : Matrix (Fin 3) (Fin 3) ℝ),
      X ≠ 0 ∧ A 0 1 ≠ 0 ∧ A.IsTridiagonal ∧
        IsMinNormPiDMDMin {B : Matrix (Fin 3) (Fin 3) ℝ | B.IsTridiagonal} X Y A := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, 1, 0], ![1, 3, -1], ![0, -1, 4]]
  have hAtri : A.IsTridiagonal := by
    rw [Matrix.isTridiagonal_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [A]
  refine ⟨1, A, A, ?_, ?_, hAtri, ?_⟩
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h
    norm_num at h00
  · simp [A]
  · have hEq : A = tridiagonalPiDMD (1 : Matrix (Fin 3) (Fin 3) ℝ) A := by
      have hminA : IsPiDMDMin {B : Matrix (Fin 3) (Fin 3) ℝ | B.IsTridiagonal}
          (1 : Matrix (Fin 3) (Fin 3) ℝ) A A := by
        rw [isPiDMDMin_iff]
        exact ⟨hAtri, fun B _ ↦ by simp⟩
      have hminS : IsPiDMDMin (sparsitySet (tridiagSupport 3))
          (1 : Matrix (Fin 3) (Fin 3) ℝ) A A := by
        rwa [sparsitySet_tridiagSupport_eq]
      have hAX := (isPiDMDMin_sparsitySet_iff.mp hminS).2
      simpa [tridiagonalPiDMD_def] using hAX
    nth_rw 2 [hEq]
    exact isMinNormPiDMDMin_tridiagonalPiDMD (1 : Matrix (Fin 3) (Fin 3) ℝ) A

/-- Non-vacuity witness for weak-locality piDMD: on `2 × 2` real matrices with `X = 1`, `lam = 1`,
and positive weights `H`, `weakLocalPiDMD X Y H 1` is a nonzero unique global minimizer. -/
theorem exists_weakLocalPiDMD_witness :
    ∃ (X Y H A : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ),
      0 < lam ∧ (∀ i j, H i j ≠ 0) ∧ A ≠ 0 ∧
        A = weakLocalPiDMD X Y H lam ∧
        ∀ B : Matrix (Fin 2) (Fin 2) ℝ,
          weakLocalCost X Y H lam A ≤ weakLocalCost X Y H lam B := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 5]
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let lam : ℝ := 1
  have huniq := weakLocalPiDMD_isMin_unique_of_ne_zero X Y H (lam := lam) (by norm_num [lam])
    (fun _ _ ↦ by simp [H])
  refine ⟨X, Y, H, weakLocalPiDMD X Y H lam, lam, by norm_num [lam], fun _ _ ↦ by simp [H], ?_,
    rfl, huniq.1⟩
  intro hzero
  have hnorm := (isMin_weakLocalCost_iff X Y H (by norm_num [lam]) (weakLocalPiDMD X Y H lam)).mp
    huniq.1 0
  rw [hzero] at hnorm
  have hrow0 : (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 = 0 := rfl
  rw [hrow0, Matrix.zero_vecMul] at hnorm
  have h0 := congrFun hnorm 0
  simp [X, Y] at h0

end

end Papers.arxiv_2112_04307
