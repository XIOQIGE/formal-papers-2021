module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Sheng Soh, Antonios Varvitsiotis, "A
   Non-commutative Extension of Lee-Seung's Algorithm for Positive Semidefinite Factorizations",
   arXiv:2106.00293 (v1), https://arxiv.org/abs/2106.00293. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HadamardProduct
public import PaperLib.LinearAlgebra.NonnegativeTensor.Basic
public import Papers.arxiv_2106_00293.MMUAlgorithm

/-!
# Schur Product Theorem, Nonnegative Tensor PSD Factorizations, and Non-Commutative Witness

This module formalizes the tensor positive semidefinite (PSD) factorization theory of Section 5 and
a concrete non-commutative `Fin 2` strict-decrease witness for Section 4 of Soh and Varvitsiotis
(`arXiv:2106.00293v1`) under standard Lean axioms:

1. **Schur Product Theorem & Nonnegative Tensor PSD Factorizations**: entry sum `matrixSum`,
   Hadamard closure (`posSemidef_hadamard`, `posDef_hadamard`, `iteratedHadamard`),
   `TensorPSDFactorization`, nonnegativity of factorizable hypermatrices, 3-mode `tensorPSDLoss3`,
   mode-3 subproblem reduction, and cyclic 3-block `tensorMMUAltIter3` positive-definite invariance,
   monotonicity, and convergence.
2. **Non-Commutative `Fin 2` Strict-Decrease Witness**: concrete `2 × 2` positive definite
   non-commuting factors `strictDecA₀`, `strictDecB₀` and target `strictDecX` proving
   `exists_noncomm_posDef_strictDecrease_mmuAltStep_fin_two`.

## Main declarations

- **Tensor PSD**: `matrixSum`, `posSemidef_hadamard`, `posDef_hadamard`, `iteratedHadamard`,
  `TensorPSDFactorization`, `HasTensorPSDFactorization`, `isNonneg_of_hasTensorPSDFactorization`,
  `hasTensorPSDFactorization_two_iff_hasPSDFactorization`, `tensorPSDLoss3`, `tensorHadamardAtoms3`,
  `tensorSliceVec3`, `tensorSubproblemLoss3`, `tensorPSDLoss3_eq_sum_mode3`,
  `tensorSubproblemLoss3_eq_subproblemLoss`, `tensorMMUUpdateMode3`, `tensorMMUUpdateMode1`,
  `tensorMMUUpdateMode2`, `tensorMMUAltStep3`, `tensorMMUAltIter3`,
  `tensorMMUAltIter3_posDef_and_antitone_loss`, `exists_tendsto_tensorPSDLoss3_tensorMMUAltIter3`.
- **Witness**: `strictDecA₀`, `strictDecA₀_def`, `strictDecB₀`, `strictDecB₀_def`, `strictDecX`,
  `strictDecX_def`, `exists_noncomm_posDef_strictDecrease_mmuAltStep_fin_two`.

## Source correspondence

- Section 5 (`sec_nmf.tex`, lines 61-83, ``, ``, ``,
  ``): Schur product theorem, tensor PSD factorizations, and 3-mode alternating tensor
  MMU.
- Section 4 (`sec_convergence.tex`): concrete non-commutative `Fin 2` positive definite strict
  decrease witness for `mmuAltStep`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Matrix Set Topology
open scoped BigOperators MatrixOrder

namespace Papers.arxiv_2106_00293

/-! ### 1. Schur Product Theorem and PSD Factorizations for Nonnegative Tensors -/

section TensorPSD

/-- Sum of all entries $\mathrm{sum}(M) = \sum_{p, q} M_{pq}$ of a square matrix `M`. -/
def matrixSum {κ : Type*} [Fintype κ] (M : Matrix κ κ ℝ) : ℝ := ∑ p, ∑ q, M p q

lemma matrixSum_def {κ : Type*} [Fintype κ] (M : Matrix κ κ ℝ) :
    matrixSum M = ∑ p, ∑ q, M p q := rfl

/-- Nonnegativity of `matrixSum M` when `M` is positive semidefinite. -/
theorem matrixSum_nonneg_of_posSemidef {κ : Type*} [Fintype κ] {M : Matrix κ κ ℝ}
    (hM : M.PosSemidef) : 0 ≤ matrixSum M := by
  simpa only [dotProduct, Matrix.mulVec, star_trivial, one_mul, mul_one, matrixSum_def] using
    hM.dotProduct_mulVec_nonneg (fun _ : κ ↦ (1 : ℝ))

/-- Identity `matrixSum (M ⊙ N) = (Mᵀ * N).trace` relating the entry sum of a Hadamard product to
the trace inner product. -/
theorem matrixSum_hadamard_eq_trace_transpose_mul {κ : Type*} [Fintype κ] (M N : Matrix κ κ ℝ) :
    matrixSum (M ⊙ N) = (Mᵀ * N).trace := by
  simp only [matrixSum_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.hadamard_apply]
  exact Finset.sum_comm

/-- For symmetric `M`, `matrixSum (M ⊙ N)` equals `(M * N).trace`. -/
theorem matrixSum_hadamard_eq_trace_mul_of_isSymm {κ : Type*} [Fintype κ]
    {M : Matrix κ κ ℝ} (hM : M.IsSymm) (N : Matrix κ κ ℝ) :
    matrixSum (M ⊙ N) = (M * N).trace := by
  rw [matrixSum_hadamard_eq_trace_transpose_mul, hM.eq]

/-- **Schur product theorem** (positive semidefinite case): `M ⊙ N` is positive semidefinite when
`M` and `N` are positive semidefinite. -/
theorem posSemidef_hadamard {κ : Type*} {M N : Matrix κ κ ℝ}
    (hM : M.PosSemidef) (hN : N.PosSemidef) : (M ⊙ N).PosSemidef := hM.hadamard hN

/-- **Schur product theorem** (positive definite case): `M ⊙ N` is positive definite when `M` and
`N` are positive definite. -/
theorem posDef_hadamard {κ : Type*} {M N : Matrix κ κ ℝ}
    (hM : M.PosDef) (hN : N.PosDef) : (M ⊙ N).PosDef := hM.hadamard hN

/-- Entrywise `n`-fold Hadamard product of a family `F : Fin n → Matrix κ κ ℝ`. -/
def iteratedHadamard {n : ℕ} {κ : Type*} (F : Fin n → Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun p q ↦ ∏ m : Fin n, F m p q

lemma iteratedHadamard_def {n : ℕ} {κ : Type*} (F : Fin n → Matrix κ κ ℝ) :
    iteratedHadamard F = Matrix.of fun p q ↦ ∏ m : Fin n, F m p q := rfl

@[simp, grind =] lemma iteratedHadamard_apply {n : ℕ} {κ : Type*} (F : Fin n → Matrix κ κ ℝ)
    (p q : κ) : iteratedHadamard F p q = ∏ m : Fin n, F m p q := rfl

@[simp] lemma iteratedHadamard_fin_zero {κ : Type*} (F : Fin 0 → Matrix κ κ ℝ) :
    iteratedHadamard F = Matrix.of fun _ _ ↦ 1 := by ext p q; simp

@[simp] lemma iteratedHadamard_fin_one {κ : Type*} (M : Matrix κ κ ℝ) :
    iteratedHadamard ![M] = M := by ext p q; simp

/-- Recursive decomposition of `iteratedHadamard` along `Fin.cons`. -/
lemma iteratedHadamard_cons {n : ℕ} {κ : Type*} (M : Matrix κ κ ℝ) (G : Fin n → Matrix κ κ ℝ) :
    iteratedHadamard (Fin.cons M G) = M ⊙ iteratedHadamard G := by
  ext p q; simp [Fin.prod_univ_succ]

@[simp] lemma iteratedHadamard_fin_two {κ : Type*} (M₀ M₁ : Matrix κ κ ℝ) :
    iteratedHadamard ![M₀, M₁] = M₀ ⊙ M₁ := by ext p q; simp [Fin.prod_univ_two]

@[simp] lemma iteratedHadamard_fin_three {κ : Type*} (M₀ M₁ M₂ : Matrix κ κ ℝ) :
    iteratedHadamard ![M₀, M₁, M₂] = M₀ ⊙ M₁ ⊙ M₂ := by
  ext p q; simp [Fin.prod_univ_three, mul_assoc]

/-- Entrywise sum expansion of `matrixSum (iteratedHadamard F)`. -/
theorem matrixSum_iteratedHadamard {n : ℕ} {κ : Type*} [Fintype κ]
    (F : Fin n → Matrix κ κ ℝ) :
    matrixSum (iteratedHadamard F) = ∑ p, ∑ q, ∏ m : Fin n, F m p q := rfl

/-- Symmetry of `iteratedHadamard F` when every factor `F m` is symmetric. -/
theorem isSymm_iteratedHadamard {n : ℕ} {κ : Type*} {F : Fin n → Matrix κ κ ℝ}
    (hF : ∀ m, (F m).IsSymm) : (iteratedHadamard F).IsSymm := by
  ext p q; simp only [Matrix.transpose_apply, iteratedHadamard_apply]
  exact Finset.prod_congr rfl fun m _ ↦ (hF m).apply p q

/-- Positive semidefiniteness of the `n`-fold Hadamard product `iteratedHadamard F` when every
factor `F m` is positive semidefinite. -/
theorem posSemidef_iteratedHadamard :
    ∀ {n : ℕ} {κ : Type*} {F : Fin n → Matrix κ κ ℝ},
      (∀ m, (F m).PosSemidef) → (iteratedHadamard F).PosSemidef
  | 0, _, F, _ => by rw [iteratedHadamard_fin_zero]; exact Matrix.posSemidef_of_one
  | _ + 1, _, F, hF => by
    have hsplit : F = Fin.cons (F 0) (fun m ↦ F m.succ) := by
      ext m p q; exact Fin.cases rfl (fun _ ↦ rfl) m
    rw [hsplit, iteratedHadamard_cons]
    exact posSemidef_hadamard (hF 0) (posSemidef_iteratedHadamard fun m ↦ hF m.succ)

/-- Positive definiteness of the `n`-fold Hadamard product `iteratedHadamard F` for `n > 0` when
every factor `F m` is positive definite. -/
theorem posDef_iteratedHadamard :
    ∀ {n : ℕ} {κ : Type*}, 0 < n → ∀ {F : Fin n → Matrix κ κ ℝ},
      (∀ m, (F m).PosDef) → (iteratedHadamard F).PosDef
  | 0, _, hn, _, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, _, F, hF => by
    have hsplit : F = ![F 0] := by ext m p q; fin_cases m; rfl
    rw [hsplit, iteratedHadamard_fin_one]; exact hF 0
  | n + 2, _, _, F, hF => by
    have hsplit : F = Fin.cons (F 0) (fun m ↦ F m.succ) := by
      ext m p q; exact Fin.cases rfl (fun _ ↦ rfl) m
    rw [hsplit, iteratedHadamard_cons]
    exact posDef_hadamard (hF 0) (posDef_iteratedHadamard (Nat.succ_pos n) fun m ↦ hF m.succ)

/-- An `r`-dimensional positive semidefinite factorization of `T : Hypermatrix n (Fin d) ℝ`. -/
@[ext] structure TensorPSDFactorization {n d : ℕ} (T : Hypermatrix n (Fin d) ℝ) (r : ℕ) where
  /-- Mode-indexed `r × r` real matrix factors `C m i`. -/
  C : Fin n → Fin d → Matrix (Fin r) (Fin r) ℝ
  /-- Positive semidefiniteness of every factor `C m i`. -/
  posSemidef_C : ∀ m i, (C m i).PosSemidef
  /-- Entrywise Hadamard-sum factorization identity. -/
  entry_eq : ∀ idx : Fin n → Fin d, ∑ p : Fin r, ∑ q : Fin r, ∏ m : Fin n, C m (idx m) p q = T idx

/-- Reformulation of `F.entry_eq` in terms of `matrixSum` and `iteratedHadamard`. -/
theorem TensorPSDFactorization.matrixSum_iteratedHadamard_eq {n d : ℕ}
    {T : Hypermatrix n (Fin d) ℝ} {r : ℕ} (F : TensorPSDFactorization T r)
    (idx : Fin n → Fin d) : matrixSum (iteratedHadamard fun m ↦ F.C m (idx m)) = T idx :=
  F.entry_eq idx

/-- Existence of an `r`-dimensional tensor PSD factorization of `T : Hypermatrix n (Fin d) ℝ`. -/
def HasTensorPSDFactorization {n d : ℕ} (T : Hypermatrix n (Fin d) ℝ) (r : ℕ) : Prop :=
  Nonempty (TensorPSDFactorization T r)

lemma hasTensorPSDFactorization_def {n d : ℕ} (T : Hypermatrix n (Fin d) ℝ) (r : ℕ) :
    HasTensorPSDFactorization T r = Nonempty (TensorPSDFactorization T r) := rfl

/-- Explicit existential characterization of `HasTensorPSDFactorization T r` via entrywise
Hadamard-product sums. -/
theorem hasTensorPSDFactorization_iff {n d : ℕ} {T : Hypermatrix n (Fin d) ℝ} {r : ℕ} :
    HasTensorPSDFactorization T r ↔
      ∃ C : Fin n → Fin d → Matrix (Fin r) (Fin r) ℝ, (∀ m i, (C m i).PosSemidef) ∧
        ∀ idx : Fin n → Fin d, ∑ p : Fin r, ∑ q : Fin r, ∏ m : Fin n, C m (idx m) p q = T idx :=
  ⟨fun ⟨F⟩ ↦ ⟨F.C, F.posSemidef_C, F.entry_eq⟩, fun ⟨C, hC, heq⟩ ↦ ⟨⟨C, hC, heq⟩⟩⟩

/-- Existential characterization of `HasTensorPSDFactorization T r` via `matrixSum` and
`iteratedHadamard`. -/
theorem hasTensorPSDFactorization_iff_matrixSum {n d : ℕ} {T : Hypermatrix n (Fin d) ℝ} {r : ℕ} :
    HasTensorPSDFactorization T r ↔
      ∃ C : Fin n → Fin d → Matrix (Fin r) (Fin r) ℝ, (∀ m i, (C m i).PosSemidef) ∧
        ∀ idx : Fin n → Fin d, matrixSum (iteratedHadamard fun m ↦ C m (idx m)) = T idx :=
  hasTensorPSDFactorization_iff

/-- Every hypermatrix admitting a tensor PSD factorization is entrywise nonnegative. -/
theorem isNonneg_of_hasTensorPSDFactorization {n d : ℕ} {T : Hypermatrix n (Fin d) ℝ} {r : ℕ}
    (h : HasTensorPSDFactorization T r) : T.IsNonneg := by
  obtain ⟨F⟩ := h; intro idx; rw [← F.matrixSum_iteratedHadamard_eq idx]
  exact matrixSum_nonneg_of_posSemidef
    (posSemidef_iteratedHadamard fun m ↦ F.posSemidef_C m (idx m))

/-- Order-`2` equivalence between `HasTensorPSDFactorization` and `HasPSDFactorization`. -/
theorem hasTensorPSDFactorization_two_iff_hasPSDFactorization {d r : ℕ}
    (T : Hypermatrix 2 (Fin d) ℝ) :
    HasTensorPSDFactorization T r ↔ HasPSDFactorization (Matrix.of fun i j ↦ T ![i, j]) r := by
  constructor
  · rintro ⟨F⟩; refine ⟨⟨F.C 0, F.C 1, F.posSemidef_C 0, F.posSemidef_C 1, fun i j ↦ ?_⟩⟩
    have hsymm := Matrix.isHermitian_iff_isSymm.mp (F.posSemidef_C 0 i).isHermitian
    rw [← matrixSum_hadamard_eq_trace_mul_of_isSymm hsymm, ← iteratedHadamard_fin_two]
    have hfun : (![F.C 0 i, F.C 1 j] : Fin 2 → _) = fun m ↦ F.C m (![i, j] m) := by
      ext m p q; fin_cases m <;> rfl
    rw [hfun]; exact F.matrixSum_iteratedHadamard_eq ![i, j]
  · rintro ⟨F⟩
    refine ⟨⟨![F.A, F.B], fun m i ↦ by fin_cases m; exacts [F.posSemidef_A i, F.posSemidef_B i],
      fun idx ↦ ?_⟩⟩
    have hidx : idx = ![idx 0, idx 1] := by ext m; fin_cases m <;> rfl
    have hsymm := Matrix.isHermitian_iff_isSymm.mp (F.posSemidef_A (idx 0)).isHermitian
    have heq : (∑ p, ∑ q, ∏ m : Fin 2, (![F.A, F.B] m) (idx m) p q) =
        matrixSum (F.A (idx 0) ⊙ F.B (idx 1)) := by
      rw [← iteratedHadamard_fin_two, matrixSum_iteratedHadamard]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      simp [Fin.prod_univ_two]
    rw [heq, matrixSum_hadamard_eq_trace_mul_of_isSymm hsymm, F.trace_mul_eq (idx 0) (idx 1),
      Matrix.of_apply, ← hidx]

/-- 3-mode tensor PSD squared-loss objective. -/
def tensorPSDLoss3 {d : ℕ} {κ : Type*} [Fintype κ]
    (T : Hypermatrix 3 (Fin d) ℝ) (C₁ C₂ C₃ : Fin d → Matrix κ κ ℝ) : ℝ :=
  ∑ i₁ : Fin d, ∑ i₂ : Fin d, ∑ i₃ : Fin d,
    (T ![i₁, i₂, i₃] - matrixSum (C₁ i₁ ⊙ C₂ i₂ ⊙ C₃ i₃)) ^ 2

lemma tensorPSDLoss3_def {d : ℕ} {κ : Type*} [Fintype κ]
    (T : Hypermatrix 3 (Fin d) ℝ) (C₁ C₂ C₃ : Fin d → Matrix κ κ ℝ) :
    tensorPSDLoss3 T C₁ C₂ C₃ = ∑ i₁ : Fin d, ∑ i₂ : Fin d, ∑ i₃ : Fin d,
      (T ![i₁, i₂, i₃] - matrixSum (C₁ i₁ ⊙ C₂ i₂ ⊙ C₃ i₃)) ^ 2 := rfl

/-- Nonnegativity of the 3-mode tensor PSD squared-loss objective `tensorPSDLoss3`. -/
theorem tensorPSDLoss3_nonneg {d : ℕ} {κ : Type*} [Fintype κ]
    (T : Hypermatrix 3 (Fin d) ℝ) (C₁ C₂ C₃ : Fin d → Matrix κ κ ℝ) :
    0 ≤ tensorPSDLoss3 T C₁ C₂ C₃ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Characterization of zero `tensorPSDLoss3` as exact 3-mode Hadamard-sum recovery across all
entries. -/
theorem tensorPSDLoss3_eq_zero_iff {d : ℕ} {κ : Type*} [Fintype κ]
    {T : Hypermatrix 3 (Fin d) ℝ} {C₁ C₂ C₃ : Fin d → Matrix κ κ ℝ} :
    tensorPSDLoss3 T C₁ C₂ C₃ = 0 ↔
      ∀ i₁ i₂ i₃, matrixSum (C₁ i₁ ⊙ C₂ i₂ ⊙ C₃ i₃) = T ![i₁, i₂, i₃] := by
  rw [tensorPSDLoss3_def]
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
    sq_nonneg _), Finset.mem_univ, forall_true_left, sq_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h i₁ i₂ i₃ ↦ (h i₁ i₂ i₃).symm, fun h i₁ i₂ i₃ ↦ (h i₁ i₂ i₃).symm⟩

/-- Pairwise Hadamard atom family `(i₁, i₂) ↦ C₁ i₁ ⊙ C₂ i₂` for the mode-3 subproblem. -/
def tensorHadamardAtoms3 {d : ℕ} {κ : Type*}
    (C₁ C₂ : Fin d → Matrix κ κ ℝ) (p : Fin d × Fin d) : Matrix κ κ ℝ := C₁ p.1 ⊙ C₂ p.2

lemma tensorHadamardAtoms3_def {d : ℕ} {κ : Type*} (C₁ C₂ : Fin d → Matrix κ κ ℝ) :
    tensorHadamardAtoms3 C₁ C₂ = fun p : Fin d × Fin d ↦ C₁ p.1 ⊙ C₂ p.2 := rfl

@[simp, grind =] lemma tensorHadamardAtoms3_apply {d : ℕ} {κ : Type*}
    (C₁ C₂ : Fin d → Matrix κ κ ℝ) (p : Fin d × Fin d) :
    tensorHadamardAtoms3 C₁ C₂ p = C₁ p.1 ⊙ C₂ p.2 := rfl

/-- Symmetry of each pairwise Hadamard atom `tensorHadamardAtoms3 C₁ C₂ p` when `C₁` and `C₂`
consist of symmetric matrices. -/
theorem isSymm_tensorHadamardAtoms3 {d : ℕ} {κ : Type*} {C₁ C₂ : Fin d → Matrix κ κ ℝ}
    (hC₁ : ∀ i₁, (C₁ i₁).IsSymm) (hC₂ : ∀ i₂, (C₂ i₂).IsSymm) (p : Fin d × Fin d) :
    (tensorHadamardAtoms3 C₁ C₂ p).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, tensorHadamardAtoms3_apply, Matrix.hadamard_apply]
  rw [(hC₁ p.1).apply a b, (hC₂ p.2).apply a b]

/-- Positive semidefiniteness of each pairwise Hadamard atom `tensorHadamardAtoms3 C₁ C₂ p` when
`C₁` and `C₂` consist of positive semidefinite matrices. -/
theorem posSemidef_tensorHadamardAtoms3 {d : ℕ} {κ : Type*} {C₁ C₂ : Fin d → Matrix κ κ ℝ}
    (hC₁ : ∀ i₁, (C₁ i₁).PosSemidef) (hC₂ : ∀ i₂, (C₂ i₂).PosSemidef) (p : Fin d × Fin d) :
    (tensorHadamardAtoms3 C₁ C₂ p).PosSemidef := posSemidef_hadamard (hC₁ p.1) (hC₂ p.2)

/-- Positive definiteness of each pairwise Hadamard atom `tensorHadamardAtoms3 C₁ C₂ p` when `C₁`
and `C₂` consist of positive definite matrices. -/
theorem posDef_tensorHadamardAtoms3 {d : ℕ} {κ : Type*} {C₁ C₂ : Fin d → Matrix κ κ ℝ}
    (hC₁ : ∀ i₁, (C₁ i₁).PosDef) (hC₂ : ∀ i₂, (C₂ i₂).PosDef) (p : Fin d × Fin d) :
    (tensorHadamardAtoms3 C₁ C₂ p).PosDef := posDef_hadamard (hC₁ p.1) (hC₂ p.2)

/-- Vectorization $\mathrm{vec}(T_{::i_3}) \in \mathbb{R}^{d \times d}$ of the `i₃`-th mode-3 slice
of `T`. -/
def tensorSliceVec3 {d : ℕ} (T : Hypermatrix 3 (Fin d) ℝ) (i₃ : Fin d) :
    EuclideanSpace ℝ (Fin d × Fin d) :=
  WithLp.toLp 2 fun p ↦ T ![p.1, p.2, i₃]

lemma tensorSliceVec3_def {d : ℕ} (T : Hypermatrix 3 (Fin d) ℝ) (i₃ : Fin d) :
    tensorSliceVec3 T i₃ = WithLp.toLp 2 fun p ↦ T ![p.1, p.2, i₃] := rfl

@[simp, grind =] lemma tensorSliceVec3_apply {d : ℕ} (T : Hypermatrix 3 (Fin d) ℝ) (i₃ : Fin d)
    (p : Fin d × Fin d) : (tensorSliceVec3 T i₃).ofLp p = T ![p.1, p.2, i₃] := rfl

/-- Entrywise nonnegativity of the vectorized mode-3 slice `tensorSliceVec3 T i₃` for nonnegative
`T`. -/
theorem tensorSliceVec3_nonneg {d : ℕ} {T : Hypermatrix 3 (Fin d) ℝ} (hT : T.IsNonneg)
    (i₃ : Fin d) (p : Fin d × Fin d) : 0 ≤ (tensorSliceVec3 T i₃).ofLp p := hT ![p.1, p.2, i₃]

/-- The vectorized mode-3 slice `tensorSliceVec3 T i₃` is nonzero if and only if the `i₃`-th slice
of `T` has at least one nonzero entry. -/
theorem tensorSliceVec3_ne_zero_iff {d : ℕ} {T : Hypermatrix 3 (Fin d) ℝ} {i₃ : Fin d} :
    tensorSliceVec3 T i₃ ≠ 0 ↔ ∃ i₁ i₂, T ![i₁, i₂, i₃] ≠ 0 :=
  ⟨fun hne ↦ by by_contra! hall; exact hne (PiLp.ext fun p ↦ hall p.1 p.2),
    fun ⟨i₁, i₂, hi⟩ h0 ↦ hi (by simpa using congrFun (congrArg WithLp.ofLp h0) (i₁, i₂))⟩

/-- Mode-3 matrix subproblem squared-loss objective. -/
def tensorSubproblemLoss3 {d : ℕ} {κ : Type*} [Fintype κ]
    (T : Hypermatrix 3 (Fin d) ℝ) (C₁ C₂ : Fin d → Matrix κ κ ℝ)
    (i₃ : Fin d) (C : Matrix κ κ ℝ) : ℝ :=
  ∑ i₁ : Fin d, ∑ i₂ : Fin d, (T ![i₁, i₂, i₃] - ((C₁ i₁ ⊙ C₂ i₂) * C).trace) ^ 2

lemma tensorSubproblemLoss3_def {d : ℕ} {κ : Type*} [Fintype κ]
    (T : Hypermatrix 3 (Fin d) ℝ) (C₁ C₂ : Fin d → Matrix κ κ ℝ)
    (i₃ : Fin d) (C : Matrix κ κ ℝ) :
    tensorSubproblemLoss3 T C₁ C₂ i₃ C =
      ∑ i₁ : Fin d, ∑ i₂ : Fin d, (T ![i₁, i₂, i₃] - ((C₁ i₁ ⊙ C₂ i₂) * C).trace) ^ 2 := rfl

/-- Identification of `tensorSubproblemLoss3` with the matrix MMU `subproblemLoss` on
`tensorHadamardAtoms3 C₁ C₂` and `tensorSliceVec3 T i₃`. -/
theorem tensorSubproblemLoss3_eq_subproblemLoss {d : ℕ} {κ : Type*} [Fintype κ]
    (T : Hypermatrix 3 (Fin d) ℝ) (C₁ C₂ : Fin d → Matrix κ κ ℝ)
    (i₃ : Fin d) (C : Matrix κ κ ℝ) :
    tensorSubproblemLoss3 T C₁ C₂ i₃ C =
      subproblemLoss (tensorHadamardAtoms3 C₁ C₂) (tensorSliceVec3 T i₃) C := by
  rw [tensorSubproblemLoss3_def, subproblemLoss_def, Fintype.sum_prod_type]; rfl

/-- Decomposition of `tensorPSDLoss3` as the sum over mode-3 slices of `tensorSubproblemLoss3` when
`C₁` and `C₂` consist of symmetric matrices. -/
theorem tensorPSDLoss3_eq_sum_mode3 {d : ℕ} {κ : Type*} [Fintype κ]
    (T : Hypermatrix 3 (Fin d) ℝ) {C₁ C₂ : Fin d → Matrix κ κ ℝ}
    (hC₁ : ∀ i₁, (C₁ i₁).IsSymm) (hC₂ : ∀ i₂, (C₂ i₂).IsSymm) (C₃ : Fin d → Matrix κ κ ℝ) :
    tensorPSDLoss3 T C₁ C₂ C₃ = ∑ i₃ : Fin d, tensorSubproblemLoss3 T C₁ C₂ i₃ (C₃ i₃) := by
  rw [tensorPSDLoss3_def]; simp_rw [tensorSubproblemLoss3_def]
  conv_lhs => arg 2; ext i₁; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₃ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦
    Finset.sum_congr rfl fun i₂ _ ↦ ?_
  have hsymm : (C₁ i₁ ⊙ C₂ i₂).IsSymm := by
    simpa only [tensorHadamardAtoms3_apply] using isSymm_tensorHadamardAtoms3 hC₁ hC₂ (i₁, i₂)
  rw [matrixSum_hadamard_eq_trace_mul_of_isSymm hsymm (C₃ i₃)]

private def swapModes13 {d : ℕ} (T : Hypermatrix 3 (Fin d) ℝ) : Hypermatrix 3 (Fin d) ℝ :=
  fun idx ↦ T ![idx 2, idx 1, idx 0]

private lemma swapModes13_apply {d : ℕ} (T : Hypermatrix 3 (Fin d) ℝ)
    (idx : Fin 3 → Fin d) : swapModes13 T idx = T ![idx 2, idx 1, idx 0] := rfl

private def swapModes23 {d : ℕ} (T : Hypermatrix 3 (Fin d) ℝ) : Hypermatrix 3 (Fin d) ℝ :=
  fun idx ↦ T ![idx 0, idx 2, idx 1]

private lemma swapModes23_apply {d : ℕ} (T : Hypermatrix 3 (Fin d) ℝ)
    (idx : Fin 3 → Fin d) : swapModes23 T idx = T ![idx 0, idx 2, idx 1] := rfl

private lemma tensorPSDLoss3_swapModes13 {d : ℕ} {κ : Type*} [Fintype κ]
    (T : Hypermatrix 3 (Fin d) ℝ) (C₁ C₂ C₃ : Fin d → Matrix κ κ ℝ) :
    tensorPSDLoss3 (swapModes13 T) C₃ C₂ C₁ = tensorPSDLoss3 T C₁ C₂ C₃ := by
  rw [tensorPSDLoss3_def, tensorPSDLoss3_def, Finset.sum_comm]
  conv_lhs => arg 2; ext i₁; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
    Finset.sum_congr rfl fun i₃ _ ↦ ?_
  have hsum : matrixSum (C₃ i₃ ⊙ C₂ i₂ ⊙ C₁ i₁) = matrixSum (C₁ i₁ ⊙ C₂ i₂ ⊙ C₃ i₃) := by
    simp only [matrixSum_def, Matrix.hadamard_apply]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hsum, swapModes13_apply]; rfl

private lemma tensorPSDLoss3_swapModes23 {d : ℕ} {κ : Type*} [Fintype κ]
    (T : Hypermatrix 3 (Fin d) ℝ) (C₁ C₂ C₃ : Fin d → Matrix κ κ ℝ) :
    tensorPSDLoss3 (swapModes23 T) C₁ C₃ C₂ = tensorPSDLoss3 T C₁ C₂ C₃ := by
  rw [tensorPSDLoss3_def, tensorPSDLoss3_def]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun i₃ _ ↦ ?_
  have hsum : matrixSum (C₁ i₁ ⊙ C₃ i₃ ⊙ C₂ i₂) = matrixSum (C₁ i₁ ⊙ C₂ i₂ ⊙ C₃ i₃) := by
    simp only [matrixSum_def, Matrix.hadamard_apply]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hsum, swapModes23_apply]; rfl

/-- Mode-3 MMU update for 3-mode tensor PSD factorization fixing `C₁` and `C₂`. -/
def tensorMMUUpdateMode3 {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (T : Hypermatrix 3 (Fin d) ℝ) (C₁ C₂ C₃ : Fin d → Matrix κ κ ℝ) (i₃ : Fin d) : Matrix κ κ ℝ :=
  mmuStep (tensorHadamardAtoms3 C₁ C₂) (tensorSliceVec3 T i₃) (C₃ i₃)

lemma tensorMMUUpdateMode3_def {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (T : Hypermatrix 3 (Fin d) ℝ) (C₁ C₂ C₃ : Fin d → Matrix κ κ ℝ) (i₃ : Fin d) :
    tensorMMUUpdateMode3 T C₁ C₂ C₃ i₃ =
      mmuStep (tensorHadamardAtoms3 C₁ C₂) (tensorSliceVec3 T i₃) (C₃ i₃) := rfl

/-- Mode-1 MMU update for 3-mode tensor PSD factorization fixing `C₂` and `C₃`. -/
def tensorMMUUpdateMode1 {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (T : Hypermatrix 3 (Fin d) ℝ) (C₂ C₃ C₁ : Fin d → Matrix κ κ ℝ) (i₁ : Fin d) : Matrix κ κ ℝ :=
  tensorMMUUpdateMode3 (fun idx ↦ T ![idx 2, idx 1, idx 0]) C₃ C₂ C₁ i₁

lemma tensorMMUUpdateMode1_def {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (T : Hypermatrix 3 (Fin d) ℝ) (C₂ C₃ C₁ : Fin d → Matrix κ κ ℝ) (i₁ : Fin d) :
    tensorMMUUpdateMode1 T C₂ C₃ C₁ i₁ =
      tensorMMUUpdateMode3 (fun idx ↦ T ![idx 2, idx 1, idx 0]) C₃ C₂ C₁ i₁ := rfl

/-- Mode-2 MMU update for 3-mode tensor PSD factorization fixing `C₁` and `C₃`. -/
def tensorMMUUpdateMode2 {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (T : Hypermatrix 3 (Fin d) ℝ) (C₁ C₃ C₂ : Fin d → Matrix κ κ ℝ) (i₂ : Fin d) : Matrix κ κ ℝ :=
  tensorMMUUpdateMode3 (fun idx ↦ T ![idx 0, idx 2, idx 1]) C₁ C₃ C₂ i₂

lemma tensorMMUUpdateMode2_def {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (T : Hypermatrix 3 (Fin d) ℝ) (C₁ C₃ C₂ : Fin d → Matrix κ κ ℝ) (i₂ : Fin d) :
    tensorMMUUpdateMode2 T C₁ C₃ C₂ i₂ =
      tensorMMUUpdateMode3 (fun idx ↦ T ![idx 0, idx 2, idx 1]) C₁ C₃ C₂ i₂ := rfl

/-- Cyclic 3-block alternating MMU step `(C₁, C₂, C₃) ↦ (C₁', C₂', C₃')`. -/
def tensorMMUAltStep3 {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] (T : Hypermatrix 3 (Fin d) ℝ)
    (C : (Fin d → Matrix κ κ ℝ) × (Fin d → Matrix κ κ ℝ) × (Fin d → Matrix κ κ ℝ)) :
    (Fin d → Matrix κ κ ℝ) × (Fin d → Matrix κ κ ℝ) × (Fin d → Matrix κ κ ℝ) :=
  let C₁' := tensorMMUUpdateMode1 T C.2.1 C.2.2 C.1
  let C₂' := tensorMMUUpdateMode2 T C₁' C.2.2 C.2.1
  (C₁', C₂', tensorMMUUpdateMode3 T C₁' C₂' C.2.2)

lemma tensorMMUAltStep3_def {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (T : Hypermatrix 3 (Fin d) ℝ)
    (C : (Fin d → Matrix κ κ ℝ) × (Fin d → Matrix κ κ ℝ) × (Fin d → Matrix κ κ ℝ)) :
    tensorMMUAltStep3 T C =
      (tensorMMUUpdateMode1 T C.2.1 C.2.2 C.1,
        tensorMMUUpdateMode2 T (tensorMMUUpdateMode1 T C.2.1 C.2.2 C.1) C.2.2 C.2.1,
        tensorMMUUpdateMode3 T (tensorMMUUpdateMode1 T C.2.1 C.2.2 C.1)
          (tensorMMUUpdateMode2 T (tensorMMUUpdateMode1 T C.2.1 C.2.2 C.1) C.2.2 C.2.1) C.2.2) :=
  rfl

/-- Trajectory `(tensorMMUAltStep3 T)^[t] (C₁₀, C₂₀, C₃₀)` of 3-mode tensor MMU updates. -/
def tensorMMUAltIter3 {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (T : Hypermatrix 3 (Fin d) ℝ) (C₁₀ C₂₀ C₃₀ : Fin d → Matrix κ κ ℝ) (t : ℕ) :
    (Fin d → Matrix κ κ ℝ) × (Fin d → Matrix κ κ ℝ) × (Fin d → Matrix κ κ ℝ) :=
  (tensorMMUAltStep3 T)^[t] (C₁₀, C₂₀, C₃₀)

lemma tensorMMUAltIter3_def {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (T : Hypermatrix 3 (Fin d) ℝ) (C₁₀ C₂₀ C₃₀ : Fin d → Matrix κ κ ℝ) (t : ℕ) :
    tensorMMUAltIter3 T C₁₀ C₂₀ C₃₀ t = (tensorMMUAltStep3 T)^[t] (C₁₀, C₂₀, C₃₀) := rfl

@[simp, grind =] lemma tensorMMUAltIter3_zero {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (T : Hypermatrix 3 (Fin d) ℝ) (C₁₀ C₂₀ C₃₀ : Fin d → Matrix κ κ ℝ) :
    tensorMMUAltIter3 T C₁₀ C₂₀ C₃₀ 0 = (C₁₀, C₂₀, C₃₀) := rfl

/-- One-step recurrence for the 3-mode alternating tensor MMU trajectory `tensorMMUAltIter3`. -/
theorem tensorMMUAltIter3_succ {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (T : Hypermatrix 3 (Fin d) ℝ) (C₁₀ C₂₀ C₃₀ : Fin d → Matrix κ κ ℝ) (t : ℕ) :
    tensorMMUAltIter3 T C₁₀ C₂₀ C₃₀ (t + 1) =
      tensorMMUAltStep3 T (tensorMMUAltIter3 T C₁₀ C₂₀ C₃₀ t) :=
  Function.iterate_succ_apply' (tensorMMUAltStep3 T) t (C₁₀, C₂₀, C₃₀)

/-- Positive semidefiniteness preservation under `tensorMMUUpdateMode3` for nonnegative `T` and
positive semidefinite `C₁`, `C₂`. -/
theorem tensorMMUUpdateMode3_posSemidef {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : Hypermatrix 3 (Fin d) ℝ} (hT : T.IsNonneg)
    {C₁ C₂ : Fin d → Matrix κ κ ℝ} (hC₁ : ∀ i₁, (C₁ i₁).PosSemidef)
    (hC₂ : ∀ i₂, (C₂ i₂).PosSemidef) (C₃ : Fin d → Matrix κ κ ℝ) (i₃ : Fin d) :
    (tensorMMUUpdateMode3 T C₁ C₂ C₃ i₃).PosSemidef :=
  posSemidef_mmuStep (posSemidef_tensorHadamardAtoms3 hC₁ hC₂)
    (tensorSliceVec3_nonneg hT i₃) (C₃ i₃)

/-- Positive definiteness preservation under `tensorMMUUpdateMode3` when `T` is nonnegative with
nonzero mode-3 slices and `C₁`, `C₂`, `C₃` are positive definite. -/
theorem tensorMMUUpdateMode3_posDef {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : Hypermatrix 3 (Fin d) ℝ} (hT : T.IsNonneg) (hslice₃ : ∀ i₃, ∃ i₁ i₂, T ![i₁, i₂, i₃] ≠ 0)
    {C₁ C₂ C₃ : Fin d → Matrix κ κ ℝ} (hC₁ : ∀ i₁, (C₁ i₁).PosDef)
    (hC₂ : ∀ i₂, (C₂ i₂).PosDef) (hC₃ : ∀ i₃, (C₃ i₃).PosDef) (i₃ : Fin d) :
    (tensorMMUUpdateMode3 T C₁ C₂ C₃ i₃).PosDef :=
  posDef_mmuStep (posDef_tensorHadamardAtoms3 hC₁ hC₂) (hC₃ i₃)
    (tensorSliceVec3_nonneg hT i₃) (tensorSliceVec3_ne_zero_iff.mpr (hslice₃ i₃))

/-- Positive definiteness preservation under `tensorMMUUpdateMode1` when `T` is nonnegative with
nonzero mode-1 slices and `C₁`, `C₂`, `C₃` are positive definite. -/
theorem tensorMMUUpdateMode1_posDef {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : Hypermatrix 3 (Fin d) ℝ} (hT : T.IsNonneg) (hslice₁ : ∀ i₁, ∃ i₂ i₃, T ![i₁, i₂, i₃] ≠ 0)
    {C₁ C₂ C₃ : Fin d → Matrix κ κ ℝ} (hC₁ : ∀ i₁, (C₁ i₁).PosDef)
    (hC₂ : ∀ i₂, (C₂ i₂).PosDef) (hC₃ : ∀ i₃, (C₃ i₃).PosDef) (i₁ : Fin d) :
    (tensorMMUUpdateMode1 T C₂ C₃ C₁ i₁).PosDef :=
  tensorMMUUpdateMode3_posDef (fun idx ↦ hT ![idx 2, idx 1, idx 0])
    (fun i₁ ↦ let ⟨i₂, i₃, hi⟩ := hslice₁ i₁; ⟨i₃, i₂, by simpa using hi⟩) hC₃ hC₂ hC₁ i₁

/-- Positive definiteness preservation under `tensorMMUUpdateMode2` when `T` is nonnegative with
nonzero mode-2 slices and `C₁`, `C₂`, `C₃` are positive definite. -/
theorem tensorMMUUpdateMode2_posDef {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : Hypermatrix 3 (Fin d) ℝ} (hT : T.IsNonneg) (hslice₂ : ∀ i₂, ∃ i₁ i₃, T ![i₁, i₂, i₃] ≠ 0)
    {C₁ C₂ C₃ : Fin d → Matrix κ κ ℝ} (hC₁ : ∀ i₁, (C₁ i₁).PosDef)
    (hC₂ : ∀ i₂, (C₂ i₂).PosDef) (hC₃ : ∀ i₃, (C₃ i₃).PosDef) (i₂ : Fin d) :
    (tensorMMUUpdateMode2 T C₁ C₃ C₂ i₂).PosDef :=
  tensorMMUUpdateMode3_posDef (fun idx ↦ hT ![idx 0, idx 2, idx 1])
    (fun i₂ ↦ let ⟨i₁, i₃, hi⟩ := hslice₂ i₂; ⟨i₁, i₃, by simpa using hi⟩) hC₁ hC₃ hC₂ i₂

/-- Monotone decrease of `tensorPSDLoss3` under the mode-3 MMU update `tensorMMUUpdateMode3`. -/
theorem tensorPSDLoss3_tensorMMUUpdateMode3_le {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (T : Hypermatrix 3 (Fin d) ℝ) {C₁ C₂ C₃ : Fin d → Matrix κ κ ℝ}
    (hC₁ : ∀ i₁, (C₁ i₁).PosDef) (hC₂ : ∀ i₂, (C₂ i₂).PosDef) (hC₃ : ∀ i₃, (C₃ i₃).PosDef) :
    tensorPSDLoss3 T C₁ C₂ (tensorMMUUpdateMode3 T C₁ C₂ C₃) ≤ tensorPSDLoss3 T C₁ C₂ C₃ := by
  have hC₁s := fun i₁ ↦ Matrix.isHermitian_iff_isSymm.mp (hC₁ i₁).isHermitian
  have hC₂s := fun i₂ ↦ Matrix.isHermitian_iff_isSymm.mp (hC₂ i₂).isHermitian
  rw [tensorPSDLoss3_eq_sum_mode3 T hC₁s hC₂s, tensorPSDLoss3_eq_sum_mode3 T hC₁s hC₂s]
  refine Finset.sum_le_sum fun i₃ _ ↦ ?_; have : Nonempty (Fin d × Fin d) := ⟨(i₃, i₃)⟩
  rw [tensorSubproblemLoss3_eq_subproblemLoss, tensorSubproblemLoss3_eq_subproblemLoss]
  exact subproblemLoss_mmuStep_le (posDef_tensorHadamardAtoms3 hC₁ hC₂) (hC₃ i₃)
    (tensorSliceVec3 T i₃)

/-- Monotone decrease of `tensorPSDLoss3` under the mode-1 MMU update `tensorMMUUpdateMode1`. -/
theorem tensorPSDLoss3_tensorMMUUpdateMode1_le {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (T : Hypermatrix 3 (Fin d) ℝ) {C₁ C₂ C₃ : Fin d → Matrix κ κ ℝ}
    (hC₁ : ∀ i₁, (C₁ i₁).PosDef) (hC₂ : ∀ i₂, (C₂ i₂).PosDef) (hC₃ : ∀ i₃, (C₃ i₃).PosDef) :
    tensorPSDLoss3 T (tensorMMUUpdateMode1 T C₂ C₃ C₁) C₂ C₃ ≤ tensorPSDLoss3 T C₁ C₂ C₃ := by
  rw [← tensorPSDLoss3_swapModes13 T _ C₂ C₃, ← tensorPSDLoss3_swapModes13 T C₁ C₂ C₃]
  exact tensorPSDLoss3_tensorMMUUpdateMode3_le (swapModes13 T) hC₃ hC₂ hC₁

/-- Monotone decrease of `tensorPSDLoss3` under the mode-2 MMU update `tensorMMUUpdateMode2`. -/
theorem tensorPSDLoss3_tensorMMUUpdateMode2_le {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (T : Hypermatrix 3 (Fin d) ℝ) {C₁ C₂ C₃ : Fin d → Matrix κ κ ℝ}
    (hC₁ : ∀ i₁, (C₁ i₁).PosDef) (hC₂ : ∀ i₂, (C₂ i₂).PosDef) (hC₃ : ∀ i₃, (C₃ i₃).PosDef) :
    tensorPSDLoss3 T C₁ (tensorMMUUpdateMode2 T C₁ C₃ C₂) C₃ ≤ tensorPSDLoss3 T C₁ C₂ C₃ := by
  rw [← tensorPSDLoss3_swapModes23 T C₁ _ C₃, ← tensorPSDLoss3_swapModes23 T C₁ C₂ C₃]
  exact tensorPSDLoss3_tensorMMUUpdateMode3_le (swapModes23 T) hC₁ hC₃ hC₂

/-- Single-cycle monotone decrease of `tensorPSDLoss3` under `tensorMMUAltStep3`. -/
theorem tensorPSDLoss3_tensorMMUAltStep3_le {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : Hypermatrix 3 (Fin d) ℝ} (hT : T.IsNonneg)
    (hslice₁ : ∀ i₁, ∃ i₂ i₃, T ![i₁, i₂, i₃] ≠ 0) (hslice₂ : ∀ i₂, ∃ i₁ i₃, T ![i₁, i₂, i₃] ≠ 0)
    {C₁ C₂ C₃ : Fin d → Matrix κ κ ℝ} (hC₁ : ∀ i₁, (C₁ i₁).PosDef)
    (hC₂ : ∀ i₂, (C₂ i₂).PosDef) (hC₃ : ∀ i₃, (C₃ i₃).PosDef) :
    tensorPSDLoss3 T (tensorMMUAltStep3 T (C₁, C₂, C₃)).1
        (tensorMMUAltStep3 T (C₁, C₂, C₃)).2.1 (tensorMMUAltStep3 T (C₁, C₂, C₃)).2.2 ≤
      tensorPSDLoss3 T C₁ C₂ C₃ := by
  let C₁' := tensorMMUUpdateMode1 T C₂ C₃ C₁
  have hC₁' := tensorMMUUpdateMode1_posDef hT hslice₁ hC₁ hC₂ hC₃
  let C₂' := tensorMMUUpdateMode2 T C₁' C₃ C₂
  have hC₂' := tensorMMUUpdateMode2_posDef hT hslice₂ hC₁' hC₂ hC₃
  exact (tensorPSDLoss3_tensorMMUUpdateMode3_le T hC₁' hC₂' hC₃).trans
    ((tensorPSDLoss3_tensorMMUUpdateMode2_le T hC₁' hC₂ hC₃).trans
      (tensorPSDLoss3_tensorMMUUpdateMode1_le T hC₁ hC₂ hC₃))

/-- Preservation of positive definiteness across all iterates of `tensorMMUAltIter3`. -/
theorem posDef_tensorMMUAltIter3 {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : Hypermatrix 3 (Fin d) ℝ} (hT : T.IsNonneg)
    (hslice₁ : ∀ i₁, ∃ i₂ i₃, T ![i₁, i₂, i₃] ≠ 0) (hslice₂ : ∀ i₂, ∃ i₁ i₃, T ![i₁, i₂, i₃] ≠ 0)
    (hslice₃ : ∀ i₃, ∃ i₁ i₂, T ![i₁, i₂, i₃] ≠ 0) {C₁₀ C₂₀ C₃₀ : Fin d → Matrix κ κ ℝ}
    (hC₁₀ : ∀ i₁, (C₁₀ i₁).PosDef) (hC₂₀ : ∀ i₂, (C₂₀ i₂).PosDef) (hC₃₀ : ∀ i₃, (C₃₀ i₃).PosDef)
    (t : ℕ) :
    (∀ i₁, ((tensorMMUAltIter3 T C₁₀ C₂₀ C₃₀ t).1 i₁).PosDef) ∧
      (∀ i₂, ((tensorMMUAltIter3 T C₁₀ C₂₀ C₃₀ t).2.1 i₂).PosDef) ∧
      (∀ i₃, ((tensorMMUAltIter3 T C₁₀ C₂₀ C₃₀ t).2.2 i₃).PosDef) := by
  induction t with
  | zero => exact ⟨hC₁₀, hC₂₀, hC₃₀⟩
  | succ t ih =>
    obtain ⟨h1t, h2t, h3t⟩ := ih; rw [tensorMMUAltIter3_succ, tensorMMUAltStep3_def]
    have h1' := tensorMMUUpdateMode1_posDef hT hslice₁ h1t h2t h3t
    have h2' := tensorMMUUpdateMode2_posDef hT hslice₂ h1' h2t h3t
    exact ⟨h1', h2', tensorMMUUpdateMode3_posDef hT hslice₃ h1' h2' h3t⟩

/-- Full trajectory theorem for the 3-mode alternating tensor MMU algorithm: positive definiteness
is preserved across all iterates and `tensorPSDLoss3` is nonincreasing. -/
theorem tensorMMUAltIter3_posDef_and_antitone_loss {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : Hypermatrix 3 (Fin d) ℝ} (hT : T.IsNonneg)
    (hslice₁ : ∀ i₁, ∃ i₂ i₃, T ![i₁, i₂, i₃] ≠ 0) (hslice₂ : ∀ i₂, ∃ i₁ i₃, T ![i₁, i₂, i₃] ≠ 0)
    (hslice₃ : ∀ i₃, ∃ i₁ i₂, T ![i₁, i₂, i₃] ≠ 0) {C₁₀ C₂₀ C₃₀ : Fin d → Matrix κ κ ℝ}
    (hC₁₀ : ∀ i₁, (C₁₀ i₁).PosDef) (hC₂₀ : ∀ i₂, (C₂₀ i₂).PosDef)
    (hC₃₀ : ∀ i₃, (C₃₀ i₃).PosDef) :
    (∀ t, (∀ i₁, ((tensorMMUAltIter3 T C₁₀ C₂₀ C₃₀ t).1 i₁).PosDef) ∧
        (∀ i₂, ((tensorMMUAltIter3 T C₁₀ C₂₀ C₃₀ t).2.1 i₂).PosDef) ∧
        (∀ i₃, ((tensorMMUAltIter3 T C₁₀ C₂₀ C₃₀ t).2.2 i₃).PosDef)) ∧
      Antitone (fun t : ℕ ↦
        tensorPSDLoss3 T (tensorMMUAltIter3 T C₁₀ C₂₀ C₃₀ t).1
          (tensorMMUAltIter3 T C₁₀ C₂₀ C₃₀ t).2.1 (tensorMMUAltIter3 T C₁₀ C₂₀ C₃₀ t).2.2) := by
  have hpd := posDef_tensorMMUAltIter3 hT hslice₁ hslice₂ hslice₃ hC₁₀ hC₂₀ hC₃₀
  refine ⟨hpd, antitone_nat_of_succ_le fun t ↦ ?_⟩
  rw [tensorMMUAltIter3_succ]; obtain ⟨h1t, h2t, h3t⟩ := hpd t
  exact tensorPSDLoss3_tensorMMUAltStep3_le hT hslice₁ hslice₂ h1t h2t h3t

/-- Convergence of `tensorPSDLoss3` along `tensorMMUAltIter3` to a nonnegative limit `L ≥ 0`. -/
theorem exists_tendsto_tensorPSDLoss3_tensorMMUAltIter3 {d : ℕ} {κ : Type*} [Fintype κ]
    [DecidableEq κ] {T : Hypermatrix 3 (Fin d) ℝ} (hT : T.IsNonneg)
    (hslice₁ : ∀ i₁, ∃ i₂ i₃, T ![i₁, i₂, i₃] ≠ 0) (hslice₂ : ∀ i₂, ∃ i₁ i₃, T ![i₁, i₂, i₃] ≠ 0)
    (hslice₃ : ∀ i₃, ∃ i₁ i₂, T ![i₁, i₂, i₃] ≠ 0) {C₁₀ C₂₀ C₃₀ : Fin d → Matrix κ κ ℝ}
    (hC₁₀ : ∀ i₁, (C₁₀ i₁).PosDef) (hC₂₀ : ∀ i₂, (C₂₀ i₂).PosDef)
    (hC₃₀ : ∀ i₃, (C₃₀ i₃).PosDef) :
    ∃ L ≥ 0, Tendsto (fun t : ℕ ↦
        tensorPSDLoss3 T (tensorMMUAltIter3 T C₁₀ C₂₀ C₃₀ t).1
          (tensorMMUAltIter3 T C₁₀ C₂₀ C₃₀ t).2.1 (tensorMMUAltIter3 T C₁₀ C₂₀ C₃₀ t).2.2)
      atTop (𝓝 L) := by
  obtain ⟨_, hanti⟩ :=
    tensorMMUAltIter3_posDef_and_antitone_loss hT hslice₁ hslice₂ hslice₃ hC₁₀ hC₂₀ hC₃₀
  have hbdd : BddBelow (Set.range fun t : ℕ ↦
      tensorPSDLoss3 T (tensorMMUAltIter3 T C₁₀ C₂₀ C₃₀ t).1
        (tensorMMUAltIter3 T C₁₀ C₂₀ C₃₀ t).2.1 (tensorMMUAltIter3 T C₁₀ C₂₀ C₃₀ t).2.2) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact tensorPSDLoss3_nonneg T _ _ _⟩
  exact ⟨_, le_ciInf fun _ ↦ tensorPSDLoss3_nonneg T _ _ _, tendsto_atTop_ciInf hanti hbdd⟩

/-- Strictly positive tensor corollary for `tensorMMUAltIter3`. -/
theorem tensorMMUAltIter3_posDef_and_antitone_loss_of_pos {d : ℕ} {κ : Type*} [Fintype κ]
    [DecidableEq κ] {T : Hypermatrix 3 (Fin d) ℝ} (hT : ∀ idx, 0 < T idx)
    {C₁₀ C₂₀ C₃₀ : Fin d → Matrix κ κ ℝ} (hC₁₀ : ∀ i₁, (C₁₀ i₁).PosDef)
    (hC₂₀ : ∀ i₂, (C₂₀ i₂).PosDef) (hC₃₀ : ∀ i₃, (C₃₀ i₃).PosDef) :
    (∀ t, (∀ i₁, ((tensorMMUAltIter3 T C₁₀ C₂₀ C₃₀ t).1 i₁).PosDef) ∧
        (∀ i₂, ((tensorMMUAltIter3 T C₁₀ C₂₀ C₃₀ t).2.1 i₂).PosDef) ∧
        (∀ i₃, ((tensorMMUAltIter3 T C₁₀ C₂₀ C₃₀ t).2.2 i₃).PosDef)) ∧
      Antitone (fun t : ℕ ↦
        tensorPSDLoss3 T (tensorMMUAltIter3 T C₁₀ C₂₀ C₃₀ t).1
          (tensorMMUAltIter3 T C₁₀ C₂₀ C₃₀ t).2.1 (tensorMMUAltIter3 T C₁₀ C₂₀ C₃₀ t).2.2) :=
  tensorMMUAltIter3_posDef_and_antitone_loss (fun idx ↦ (hT idx).le)
    (fun i₁ ↦ ⟨i₁, i₁, (hT ![i₁, i₁, i₁]).ne'⟩) (fun i₂ ↦ ⟨i₂, i₂, (hT ![i₂, i₂, i₂]).ne'⟩)
    (fun i₃ ↦ ⟨i₃, i₃, (hT ![i₃, i₃, i₃]).ne'⟩) hC₁₀ hC₂₀ hC₃₀

end TensorPSD

/-! ### 2. Concrete Non-Commutative `Fin 2` Intended-Domain Strict-Decrease Witness -/

section StrictDecreaseWitness

/-- Concrete pair of non-commuting `2 × 2` positive definite row factors. -/
def strictDecA₀ (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  if i = 0 then Matrix.of fun p q ↦ if p = 0 ∧ q = 0 then 2 else if p = 1 ∧ q = 1 then 1 else 0
  else Matrix.of fun p q ↦ if p = q then 2 else 1

lemma strictDecA₀_def (i : Fin 2) :
    strictDecA₀ i =
      if i = 0 then
        Matrix.of fun p q ↦ if p = 0 ∧ q = 0 then 2 else if p = 1 ∧ q = 1 then 1 else 0
      else Matrix.of fun p q ↦ if p = q then 2 else 1 := rfl

private lemma strictDecA₀_zero_def : strictDecA₀ 0 =
    Matrix.of fun p q : Fin 2 ↦ if p = 0 ∧ q = 0 then 2 else if p = 1 ∧ q = 1 then 1 else 0 := rfl

private lemma strictDecA₀_one_def :
    strictDecA₀ 1 = Matrix.of fun p q : Fin 2 ↦ if p = q then 2 else 1 := rfl

/-- Concrete pair of non-commuting `2 × 2` positive definite column factors. -/
def strictDecB₀ (j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  if j = 0 then Matrix.of fun p q ↦ if p = 0 ∧ q = 0 then 3 else if p = 1 ∧ q = 1 then 2 else 1
  else Matrix.of fun p q ↦ if p = 0 ∧ q = 0 then 2 else if p = 1 ∧ q = 1 then 1 else 0

lemma strictDecB₀_def (j : Fin 2) :
    strictDecB₀ j =
      if j = 0 then
        Matrix.of fun p q ↦ if p = 0 ∧ q = 0 then 3 else if p = 1 ∧ q = 1 then 2 else 1
      else Matrix.of fun p q ↦ if p = 0 ∧ q = 0 then 2 else if p = 1 ∧ q = 1 then 1 else 0 := rfl

private lemma strictDecB₀_zero_def : strictDecB₀ 0 =
    Matrix.of fun p q : Fin 2 ↦ if p = 0 ∧ q = 0 then 3 else if p = 1 ∧ q = 1 then 2 else 1 := rfl

private lemma strictDecB₀_one_def : strictDecB₀ 1 =
    Matrix.of fun p q : Fin 2 ↦ if p = 0 ∧ q = 0 then 2 else if p = 1 ∧ q = 1 then 1 else 0 := rfl

/-- Concrete entrywise strictly positive `2 × 2` target matrix. -/
def strictDecX : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1

lemma strictDecX_def : strictDecX = Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ) := rfl

private lemma posDef_fin_two (a b c : ℝ) (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : M 0 0 = a) (h01 : M 0 1 = b) (h10 : M 1 0 = b) (h11 : M 1 1 = c) : M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]; ext p q; fin_cases p <;> fin_cases q <;> simp [h01, h10]
  · have hq : star v ⬝ᵥ (M *ᵥ v) =
        a * (v 0 + (b / a) * v 1) ^ 2 + ((a * c - b ^ 2) / a) * v 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, h00, h01, h10, h11]
      field_simp; ring
    have hor : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! hall; exact hv (funext fun k ↦ by fin_cases k; exacts [hall.1, hall.2])
    rw [hq]; rcases eq_or_ne (v 1) 0 with h1 | h1
    · have h0 := hor.resolve_right (not_not.mpr h1); rw [h1]; norm_num; positivity
    · have h1sq := mul_pos (div_pos hdet ha) (sq_pos_of_ne_zero h1)
      linarith [mul_nonneg ha.le (sq_nonneg (v 0 + (b / a) * v 1))]

private lemma posDef_strictDecA₀ : ∀ i : Fin 2, (strictDecA₀ i).PosDef := by
  intro i; fin_cases i
  · exact posDef_fin_two 2 0 1 (by norm_num) (by norm_num)
      (by simp [strictDecA₀_zero_def]) (by simp [strictDecA₀_zero_def])
      (by simp [strictDecA₀_zero_def]) (by simp [strictDecA₀_zero_def])
  · exact posDef_fin_two 2 1 2 (by norm_num) (by norm_num)
      (by simp [strictDecA₀_one_def]) (by simp [strictDecA₀_one_def])
      (by simp [strictDecA₀_one_def]) (by simp [strictDecA₀_one_def])

private lemma posDef_strictDecB₀ : ∀ j : Fin 2, (strictDecB₀ j).PosDef := by
  intro j; fin_cases j
  · exact posDef_fin_two 3 1 2 (by norm_num) (by norm_num)
      (by simp [strictDecB₀_zero_def]) (by simp [strictDecB₀_zero_def])
      (by simp [strictDecB₀_zero_def]) (by simp [strictDecB₀_zero_def])
  · exact posDef_strictDecA₀ 0

private lemma not_commute_strictDecA₀ : ¬ Commute (strictDecA₀ 0) (strictDecA₀ 1) := by
  intro hcomm; have h01 := congrFun (congrFun hcomm.eq 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, strictDecA₀_zero_def, strictDecA₀_one_def,
    Matrix.of_apply] at h01; norm_num at h01

private lemma not_commute_strictDecB₀ : ¬ Commute (strictDecB₀ 0) (strictDecB₀ 1) := by
  intro hcomm; have h01 := congrFun (congrFun hcomm.eq 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, strictDecB₀_zero_def, strictDecB₀_one_def,
    Matrix.of_apply] at h01; norm_num at h01

private lemma isEntrywisePos_strictDecX : IsEntrywisePos strictDecX := fun _ _ ↦ by
  simp [strictDecX_def]

private lemma mmuAltStep_strictDec_ne :
    mmuAltStep strictDecX (strictDecA₀, strictDecB₀) ≠ (strictDecA₀, strictDecB₀) := by
  intro hfix; rw [mmuAltStep_eq_self_iff] at hfix
  have h0 : mmuStep strictDecB₀ (rowVec strictDecX 0) (strictDecA₀ 0) = strictDecA₀ 0 := by
    simpa only [mmuUpdateA_apply] using congrFun hfix.1 0
  have hq := congrArg (mmuQuadOp strictDecB₀ (strictDecA₀ 0)) h0
  rw [mmuQuadOp_mmuStep posDef_strictDecB₀ (posDef_strictDecA₀ 0) (rowVec strictDecX 0),
    mmuQuadOp_self posDef_strictDecB₀ (posDef_strictDecA₀ 0)] at hq
  have h00 := congrFun (congrFun hq 0) 0
  simp only [adjointMatrix_apply, rowVec_apply, strictDecX_def, normalMatrix_def,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Fin.sum_univ_two, strictDecB₀_zero_def, strictDecB₀_one_def,
    strictDecA₀_zero_def, Matrix.of_apply] at h00; norm_num at h00

private lemma psdFactorizationLoss_mmuAltStep_strictDec_lt :
    psdFactorizationLoss strictDecX (mmuAltStep strictDecX (strictDecA₀, strictDecB₀)).1
        (mmuAltStep strictDecX (strictDecA₀, strictDecB₀)).2 <
      psdFactorizationLoss strictDecX strictDecA₀ strictDecB₀ :=
  psdFactorizationLoss_mmuAltStep_lt_of_ne isEntrywisePos_strictDecX.isEntrywiseNonneg
    (fun _ ↦ ⟨0, one_ne_zero⟩) (fun _ ↦ ⟨0, one_ne_zero⟩)
    posDef_strictDecA₀ posDef_strictDecB₀ mmuAltStep_strictDec_ne

/-- Existence of a non-commutative `2 × 2` intended-domain strict-decrease witness satisfying all
hypotheses of `mmuAltIter_posDef_and_antitone_loss` with strict first-step decrease. -/
theorem exists_noncomm_posDef_strictDecrease_mmuAltStep_fin_two :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (A₀ B₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      IsEntrywisePos X ∧ IsEntrywiseNonneg X ∧
      (∀ i, ∃ j, X i j ≠ 0) ∧ (∀ j, ∃ i, X i j ≠ 0) ∧
      (∀ i, (A₀ i).PosDef) ∧ (∀ j, (B₀ j).PosDef) ∧
      ¬ Commute (A₀ 0) (A₀ 1) ∧ ¬ Commute (B₀ 0) (B₀ 1) ∧ mmuAltStep X (A₀, B₀) ≠ (A₀, B₀) ∧
      psdFactorizationLoss X (mmuAltStep X (A₀, B₀)).1 (mmuAltStep X (A₀, B₀)).2 <
        psdFactorizationLoss X A₀ B₀ :=
  ⟨strictDecX, strictDecA₀, strictDecB₀, isEntrywisePos_strictDecX,
    isEntrywisePos_strictDecX.isEntrywiseNonneg, fun _ ↦ ⟨0, one_ne_zero⟩,
    fun _ ↦ ⟨0, one_ne_zero⟩, posDef_strictDecA₀, posDef_strictDecB₀, not_commute_strictDecA₀,
    not_commute_strictDecB₀, mmuAltStep_strictDec_ne, psdFactorizationLoss_mmuAltStep_strictDec_lt⟩

end StrictDecreaseWitness

end Papers.arxiv_2106_00293
