module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Lu, "On the Column and Row Ranks of a
   Matrix", arXiv:2112.06638 (v1), https://arxiv.org/abs/2112.06638. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_06638.UTVDecomposition
public import TauCeti.LinearAlgebra.Matrix.Echelon.KernelBasis
public import TauCeti.LinearAlgebra.Matrix.Echelon.RowReduce
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# CR Decomposition, Gaussian-Elimination Rank Equality, and Rank Decomposition

This module formalizes Section 4 of Jun Lu, *On the Column and Row Ranks of a Matrix*
(`arXiv:2112.06638v1`):
1. The CR decomposition (`crColMatrix`, `crRowMatrix`, `cr_decomposition_eq`,
   `exists_cr_decomposition`) $\mathbf{A} = \mathbf{C} \mathbf{R}$ constructed from the reduced
   row echelon form (RREF) of $\mathbf{A}$, together with the full RREF block-permutation form
   $\mathbf{R}_0 = \begin{bmatrix} \mathbf{I}_r & \mathbf{F} \\ \mathbf{0} & \mathbf{0}
   \end{bmatrix} \mathbf{P}$ (`rrefFullMatrix_eq_block_mul_perm`).
2. The third proof that row rank equals column rank (`rowRank_eq_colRank_via_cr`) by sandwiching
   $\mathrm{rowRank}(\mathbf{A})$ and $\mathrm{rowRank}(\mathbf{R})$ via $\mathbf{A} =
   \mathbf{C} \mathbf{R}$ and $\mathbf{R} = (\mathbf{C}^\top \mathbf{C})^{-1} \mathbf{C}^\top
   \mathbf{A}$.
3. Rank decomposition $\mathbf{A} = \mathbf{D} \mathbf{F}$ (`exists_rank_decomposition_via_ulv`,
   `exists_rank_decomposition_via_ulv_alt`) and the invertible change-of-basis relation between
   any two rank decompositions (`exists_invertible_between_rank_decompositions`).
4. The invertible equivalence normal form $\mathbf{A} = \mathbf{E}_1 \begin{bmatrix}
   \mathbf{I}_r & \mathbf{0} \\ \mathbf{0} & \mathbf{0} \end{bmatrix} \mathbf{E}_2$
   (`exists_invertible_equivalence_normal_form`, `rowRank_eq_colRank_via_equivalence`).

## Main declarations

- `Papers.arxiv_2112_06638.rrefRank`, `Papers.arxiv_2112_06638.rrefPivotCols`,
  `Papers.arxiv_2112_06638.crColMatrix`, `Papers.arxiv_2112_06638.crRowMatrix`,
  `Papers.arxiv_2112_06638.cr_decomposition_eq`,
  `Papers.arxiv_2112_06638.rrefFullMatrix`,
  `Papers.arxiv_2112_06638.isReducedRowEchelon_rrefFullMatrix`,
  `Papers.arxiv_2112_06638.rrefFullMatrix_eq_block_mul_perm`,
  `Papers.arxiv_2112_06638.exists_cr_decomposition`: CR decomposition via RREF.
- `Papers.arxiv_2112_06638.isUnit_transpose_mul_self_of_linearIndependent_col`,
  `Papers.arxiv_2112_06638.rowRank_eq_colRank_via_cr`: third proof of Theorem
   via CR decomposition.
- `Papers.arxiv_2112_06638.exists_rank_decomposition_via_ulv`,
  `Papers.arxiv_2112_06638.exists_rank_decomposition_via_ulv_alt`,
  `Papers.arxiv_2112_06638.exists_invertible_between_rank_decompositions`: rank decomposition
  and connection between rank decompositions.
- `Papers.arxiv_2112_06638.exists_invertible_equivalence_normal_form`,
  `Papers.arxiv_2112_06638.rowRank_eq_colRank_via_equivalence`: invertible equivalence normal
  form.

## Source correspondence

Corresponds to `matrixRank.tex` (`arXiv:2112.06638v1`):
- Section 4 (`Gaussian Elimination Way`, lines 894–942): `rrefRank`, `rrefPivotCols`,
  `crColMatrix`, `crRowMatrix`, `cr_decomposition_eq`, `rrefFullMatrix`,
  `isReducedRowEchelon_rrefFullMatrix`, `rrefFullMatrix_eq_block_mul_perm`,
  `exists_cr_decomposition` (Theorem ),
  `isUnit_transpose_mul_self_of_linearIndependent_col`, and `rowRank_eq_colRank_via_cr`
  (Proof 3 of Theorem ).
- Section 4.1 (`Rank Decomposition`, lines 956–1008): `exists_rank_decomposition_via_ulv`,
  `exists_rank_decomposition_via_ulv_alt` (Theorem ), and
  `exists_invertible_between_rank_decompositions` (Lemma ).
- Section 4.2 (`Beyond UTV Decomposition`, lines 1048–1063):
  `exists_invertible_equivalence_normal_form` and `rowRank_eq_colRank_via_equivalence`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_06638

open Matrix Submodule

section CRDecomposition

variable {m n : ℕ}

/-- Number of nonzero rows (pivots) in the reduced row echelon form of `A`. -/
noncomputable def rrefRank (A : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  (TauCeti.rowReduce (List.ofFn A)).length

/-- Definitional expansion of `rrefRank`. -/
theorem rrefRank_def (A : Matrix (Fin m) (Fin n) ℝ) :
    rrefRank A = (TauCeti.rowReduce (List.ofFn A)).length := rfl

/-- Strictly increasing embedding of the `rrefRank A` pivot column indices of `A`. -/
noncomputable def rrefPivotCols (A : Matrix (Fin m) (Fin n) ℝ) : Fin (rrefRank A) ↪ Fin n :=
  ⟨TauCeti.pivotColumn (List.ofFn A), TauCeti.pivotColumn_injective _⟩

/-- The pivot column indices of `A` are strictly increasing. -/
theorem strictMono_rrefPivotCols (A : Matrix (Fin m) (Fin n) ℝ) :
    StrictMono (rrefPivotCols A) := fun _ _ hij ↦
  TauCeti.strictMono_fst_get_rowReduce (List.ofFn A) hij

/-- The number of RREF pivots is at most the number of columns `n`. -/
theorem rrefRank_le_width (A : Matrix (Fin m) (Fin n) ℝ) : rrefRank A ≤ n := by
  simpa using Fintype.card_le_of_injective _ (rrefPivotCols A).injective

/-- The `m × (rrefRank A)` matrix $\mathbf{C}$ consisting of the pivot columns of `A`. -/
noncomputable def crColMatrix (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin (rrefRank A)) ℝ :=
  A.submatrix id (rrefPivotCols A)

/-- Definitional expansion of `crColMatrix`. -/
theorem crColMatrix_def (A : Matrix (Fin m) (Fin n) ℝ) :
    crColMatrix A = A.submatrix id (rrefPivotCols A) := rfl

/-- The `(rrefRank A) × n` matrix $\mathbf{R}$ consisting of the nonzero rows of the reduced row
echelon form of `A`. -/
noncomputable def crRowMatrix (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin (rrefRank A)) (Fin n) ℝ :=
  TauCeti.rowReduceMatrix (List.ofFn A)

/-- Definitional expansion of `crRowMatrix`. -/
theorem crRowMatrix_def (A : Matrix (Fin m) (Fin n) ℝ) :
    crRowMatrix A = TauCeti.rowReduceMatrix (List.ofFn A) := rfl

/-- The pivot columns of `crRowMatrix A` form the `(rrefRank A) × (rrefRank A)` identity
matrix $\mathbf{I}_r$. -/
@[simp]
theorem crRowMatrix_submatrix_pivotCols (A : Matrix (Fin m) (Fin n) ℝ) :
    (crRowMatrix A).submatrix id (rrefPivotCols A) = 1 := by
  ext i i'
  change TauCeti.rowReduceMatrix (List.ofFn A) i (TauCeti.pivotColumn (List.ofFn A) i') =
    (1 : Matrix (Fin (rrefRank A)) (Fin (rrefRank A)) ℝ) i i'
  rw [TauCeti.rowReduceMatrix_pivotColumn (List.ofFn A) i i', Matrix.one_apply]
  by_cases h : i = i'
  · simp [h]
    rfl
  · simp only [h, ↓reduceIte, ite_eq_right_iff, one_ne_zero, imp_false]
    exact Ne.symm h

private lemma exists_left_mul_eq_crRowMatrix (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ M : Matrix (Fin (rrefRank A)) (Fin m) ℝ, M * A = crRowMatrix A := by
  have hrow_mem : ∀ i : Fin (rrefRank A),
      (crRowMatrix A) i ∈ Submodule.span ℝ (Set.range A.row) := by
    intro i
    have h1 : (crRowMatrix A) i ∈
        Submodule.span ℝ {v : Fin n → ℝ | v ∈ (TauCeti.rowReduce (List.ofFn A)).map Prod.snd} := by
      rw [← TauCeti.range_row_rowReduceMatrix]
      exact Submodule.subset_span ⟨i, rfl⟩
    rw [TauCeti.span_rowReduce] at h1
    have hset : {v : Fin n → ℝ | v ∈ List.ofFn A} = Set.range A.row := by
      ext v
      exact List.mem_ofFn' A v
    rwa [hset] at h1
  let M : Matrix (Fin (rrefRank A)) (Fin m) ℝ := Matrix.of fun i a ↦
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hrow_mem i) |>.choose a
  refine ⟨M, ?_⟩
  ext i j
  have hspec := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hrow_mem i) |>.choose_spec
  have hj := congrFun hspec j
  simpa [M, Matrix.mul_apply, mul_comm] using hj

/-- The `rrefRank A` pivot columns of `A` in `crColMatrix A` are linearly independent. -/
theorem linearIndependent_crColMatrix (A : Matrix (Fin m) (Fin n) ℝ) :
    LinearIndependent ℝ (crColMatrix A).col := by
  obtain ⟨M, hMA⟩ := exists_left_mul_eq_crRowMatrix A
  have hMC : M * crColMatrix A = 1 := by
    calc M * crColMatrix A = (M * A).submatrix id (rrefPivotCols A) := by
          ext i k
          simp [crColMatrix_def, Matrix.mul_apply]
      _ = (crRowMatrix A).submatrix id (rrefPivotCols A) := by rw [hMA]
      _ = 1 := crRowMatrix_submatrix_pivotCols A
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hmul : (crColMatrix A) *ᵥ g = 0 := by
    ext a
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hg a
  have hg0 : g = 0 := by
    calc g = 1 *ᵥ g := (one_mulVec g).symm
      _ = (M * crColMatrix A) *ᵥ g := by rw [hMC]
      _ = M *ᵥ ((crColMatrix A) *ᵥ g) := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmul, mulVec_zero]
  exact fun i ↦ congrFun hg0 i

/-- The number of RREF pivots is at most the row count `m`. -/
theorem rrefRank_le_height (A : Matrix (Fin m) (Fin n) ℝ) : rrefRank A ≤ m := by
  have hli := linearIndependent_crColMatrix A
  have hcard := hli.fintype_card_le_finrank
  simpa [Module.finrank_pi] using hcard

/-- **CR Factorization Identity**: $\mathbf{A} = \mathbf{C} \mathbf{R}$, where $\mathbf{C}$
consists of the $r$ independent pivot columns of $\mathbf{A}$ and $\mathbf{R}$ is the RREF of
$\mathbf{A}$ without its zero rows. -/
theorem cr_decomposition_eq (A : Matrix (Fin m) (Fin n) ℝ) :
    A = crColMatrix A * crRowMatrix A := by
  ext a j
  have hkv := congrFun (TauCeti.mulVec_kernelVector A j) a
  simp only [Matrix.mulVec, dotProduct, TauCeti.kernelVector_apply, Pi.zero_apply,
    mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_eq_zero] at hkv
  rw [hkv, Finset.sum_comm, Matrix.mul_apply]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rfl

/-- The column rank of `A` equals `rrefRank A` (and `A.rank = rrefRank A`). -/
theorem colRank_eq_rrefRank (A : Matrix (Fin m) (Fin n) ℝ) : colRank A = rrefRank A := by
  have hspan : colSpace A = Submodule.span ℝ (Set.range (crColMatrix A).col) := by
    refine le_antisymm ?_ ?_
    · rw [colSpace_def, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun i ↦ (crRowMatrix A) i j, ?_⟩
      ext a
      have ha := congrFun (congrFun (cr_decomposition_eq A) a) j
      simpa [crColMatrix_def, Matrix.mul_apply, mul_comm] using ha.symm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [colSpace_def]
      exact Submodule.subset_span ⟨rrefPivotCols A i, rfl⟩
  have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range (crColMatrix A).col)) = rrefRank A :=
    (linearIndependent_iff_card_eq_finrank_span.mp (linearIndependent_crColMatrix A)).symm.trans
      (Fintype.card_fin _)
  rw [colRank_def, hspan, hfin]

/-- Full $m \times n$ reduced row echelon form $\mathbf{R}_0 = \begin{bmatrix} \mathbf{R} \\
\mathbf{0} \end{bmatrix}$ of $\mathbf{A}$, obtained by padding `crRowMatrix A` with $m - r$
zero rows at the bottom. -/
noncomputable def rrefFullMatrix (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  blockPadRows (rrefRank_le_height A) (crRowMatrix A)

/-- Definitional expansion of `rrefFullMatrix`. -/
theorem rrefFullMatrix_def (A : Matrix (Fin m) (Fin n) ℝ) :
    rrefFullMatrix A = blockPadRows (rrefRank_le_height A) (crRowMatrix A) := rfl

/-- `rrefFullMatrix A` is in reduced row echelon form (`Matrix.IsReducedRowEchelon`). -/
theorem isReducedRowEchelon_rrefFullMatrix (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.IsReducedRowEchelon (rrefFullMatrix A) := by
  have hrref := TauCeti.isReducedRowEchelon_rowReduceMatrix (List.ofFn A)
  have hrm := rrefRank_le_height A
  refine
    { isRowEchelon := ?_
      eq_one := ?_
      eq_zero := ?_ }
  · intro i₁ i₂ hlt j₂ hz
    by_cases hi₂ : (i₂ : ℕ) < rrefRank A
    · have hi₁ : (i₁ : ℕ) < rrefRank A := lt_trans hlt hi₂
      rw [rrefFullMatrix_def, blockPadRows_apply_lt hrm _ hi₂ j₂]
      exact hrref.isRowEchelon (Fin.mk_lt_mk.mpr hlt) fun j₁ hj₁ ↦ by
        have h1 := hz j₁ hj₁
        rwa [rrefFullMatrix_def, blockPadRows_apply_lt hrm _ hi₁ j₁] at h1
    · rw [rrefFullMatrix_def, blockPadRows_apply_of_ge hrm _ (Nat.not_lt.mp hi₂) j₂]
  · intro i c hc
    have hi : (i : ℕ) < rrefRank A := by
      by_contra hge
      exact hc.2 (by rw [rrefFullMatrix_def, blockPadRows_apply_of_ge hrm _ (Nat.not_lt.mp hge) c])
    rw [rrefFullMatrix_def, blockPadRows_apply_lt hrm _ hi c]
    refine hrref.eq_one ⟨fun j hj ↦ ?_, ?_⟩
    · have h1 := hc.1 j hj
      rwa [rrefFullMatrix_def, blockPadRows_apply_lt hrm _ hi j] at h1
    · have h2 := hc.2
      rwa [rrefFullMatrix_def, blockPadRows_apply_lt hrm _ hi c] at h2
  · intro i₁ i₂ c hlt hc
    have hi₂ : (i₂ : ℕ) < rrefRank A := by
      by_contra hge
      exact hc.2 (by rw [rrefFullMatrix_def, blockPadRows_apply_of_ge hrm _ (Nat.not_lt.mp hge) c])
    have hi₁ : (i₁ : ℕ) < rrefRank A := lt_trans hlt hi₂
    have hc' : (TauCeti.rowReduceMatrix (List.ofFn A)).IsLeadingEntry ⟨i₂.1, hi₂⟩ c := by
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · have h1 := hc.1 j hj
        rwa [rrefFullMatrix_def, blockPadRows_apply_lt hrm _ hi₂ j] at h1
      · have h2 := hc.2
        rwa [rrefFullMatrix_def, blockPadRows_apply_lt hrm _ hi₂ c] at h2
    rw [rrefFullMatrix_def, blockPadRows_apply_lt hrm _ hi₁ c]
    exact hrref.eq_zero (Fin.mk_lt_mk.mpr hlt) hc'

/-- Horizontal concatenation $\begin{bmatrix} \mathbf{M}_1 & \mathbf{M}_2 \end{bmatrix}$ of an
$m \times r$ matrix and an $m \times (n - r)$ matrix into an $m \times n$ matrix (for $r \le n$). -/
noncomputable def joinColsCR {m n r : ℕ} (_hrn : r ≤ n) (M₁ : Matrix (Fin m) (Fin r) ℝ)
    (M₂ : Matrix (Fin m) (Fin (n - r)) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if hj : (j : ℕ) < r then M₁ i ⟨j.1, hj⟩ else M₂ i ⟨j.1 - r, by omega⟩

/-- Block-permutation decomposition of the full RREF matrix (Section 4, line 920):
$$\mathbf{R}_0 = \begin{bmatrix} \mathbf{I}_r & \mathbf{F} \\ \mathbf{0} & \mathbf{0}
\end{bmatrix} \mathbf{P},$$
where $\mathbf{P}$ is an $n \times n$ permutation matrix placing the columns of $\mathbf{I}_r$
into the pivot column positions of $\mathbf{A}$. -/
theorem rrefFullMatrix_eq_block_mul_perm (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (F : Matrix (Fin (rrefRank A)) (Fin (n - rrefRank A)) ℝ) (π : Equiv.Perm (Fin n)),
      (∀ i : Fin (rrefRank A), π (Fin.castLE (rrefRank_le_width A) i) = rrefPivotCols A i) ∧
      rrefFullMatrix A =
        blockPadRows (rrefRank_le_height A)
          (joinColsCR (rrefRank_le_width A) 1 F) * (π.permMatrix ℝ) := by
  let r := rrefRank A
  have hrn : r ≤ n := rrefRank_le_width A
  have hrm : r ≤ m := rrefRank_le_height A
  let J := rrefPivotCols A
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (Fin.castLE hrn) J (Fin.castLE_injective hrn) J.injective
  let F : Matrix (Fin r) (Fin (n - r)) ℝ :=
    Matrix.of fun i t ↦ (crRowMatrix A) i (π ⟨r + t.1, by omega⟩)
  let P : Matrix (Fin n) (Fin n) ℝ := π.permMatrix ℝ
  have hmul_P : ∀ (M : Matrix (Fin m) (Fin n) ℝ) (a : Fin m) (c : Fin n),
      (M * P) a c = M a (π⁻¹ c) := by
    intro M a c
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (π⁻¹ c)]
    · simp [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    · intro k _ hk
      have hsymm : π⁻¹ (π k) = k := Equiv.symm_apply_apply π k
      simp only [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Option.mem_def, Option.some.injEq, mul_ite, mul_one, mul_zero, ite_eq_right_iff]
      intro h
      exact absurd (by rw [← h, hsymm]) hk
    · intro hnot
      exact absurd (Finset.mem_univ (π⁻¹ c)) hnot
  refine ⟨F, π, hπ, ?_⟩
  ext a c
  rw [hmul_P]
  by_cases ha : (a : ℕ) < r
  · rw [rrefFullMatrix_def, blockPadRows_apply_lt hrm _ ha c,
      blockPadRows_apply_lt hrm _ ha (π⁻¹ c)]
    simp only [joinColsCR, Matrix.of_apply]
    split_ifs with hc
    · let k : Fin r := ⟨(π⁻¹ c).1, hc⟩
      have hcast : π⁻¹ c = Fin.castLE hrn k := Fin.ext rfl
      have hc_eq : c = J k := by
        calc c = π (π⁻¹ c) := (Equiv.apply_symm_apply π c).symm
          _ = π (Fin.castLE hrn k) := by rw [hcast]
          _ = J k := hπ k
      have hpiv := congrFun (congrFun (crRowMatrix_submatrix_pivotCols A) ⟨a.1, ha⟩) k
      simp only [submatrix_apply, id_eq] at hpiv
      have hpiv' : crRowMatrix A ⟨a.1, ha⟩ c = (1 : Matrix (Fin r) (Fin r) ℝ) ⟨a.1, ha⟩ k := by
        rw [hc_eq]
        exact hpiv
      exact hpiv'
    · have hge : rrefRank A ≤ ((π⁻¹ c : Fin n) : ℕ) := Nat.not_lt.mp hc
      have hlt_n : ((π⁻¹ c : Fin n) : ℕ) < n := (π⁻¹ c).2
      have hidx : (⟨r + ((π⁻¹ c).1 - rrefRank A), by dsimp only [r]; omega⟩ : Fin n) = π⁻¹ c :=
        Fin.ext (by dsimp only [r]; omega)
      have hpi : π (π⁻¹ c) = c := Equiv.apply_symm_apply π c
      dsimp only [F, Matrix.of_apply]
      rw [hidx, hpi]
  · have hage : r ≤ (a : ℕ) := Nat.not_lt.mp ha
    rw [rrefFullMatrix_def, blockPadRows_apply_of_ge hrm _ hage c,
      blockPadRows_apply_of_ge hrm _ hage (π⁻¹ c)]

/-- **CR Decomposition**: any matrix
$\mathbf{A} \in \mathbb{R}^{m \times n}$ of rank $r := \mathrm{rank}(\mathbf{A})$ can be factored
as $\mathbf{A} = \mathbf{C} \mathbf{R}$, where $\mathbf{C} \in \mathbb{R}^{m \times r}$ consists
of $r$ linearly independent columns of $\mathbf{A}$ and $\mathbf{R} \in \mathbb{R}^{r \times n}$
is the reduced row echelon form of $\mathbf{A}$ without its zero rows. -/
theorem exists_cr_decomposition (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (J : Fin A.rank ↪ Fin n) (C : Matrix (Fin m) (Fin A.rank) ℝ)
      (R : Matrix (Fin A.rank) (Fin n) ℝ),
      C = A.submatrix id J ∧
      LinearIndependent ℝ C.col ∧
      R.submatrix id J = 1 ∧
      Matrix.IsReducedRowEchelon (blockPadRows A.rank_le_height R) ∧
      A = C * R := by
  have hrk : rrefRank A = A.rank := (colRank_eq_rrefRank A).symm.trans (colRank_eq_rank A)
  let e : Fin A.rank ≃ Fin (rrefRank A) := finCongr hrk.symm
  let J : Fin A.rank ↪ Fin n := e.toEmbedding.trans (rrefPivotCols A)
  let C : Matrix (Fin m) (Fin A.rank) ℝ := A.submatrix id J
  let R : Matrix (Fin A.rank) (Fin n) ℝ := (crRowMatrix A).submatrix e id
  refine ⟨J, C, R, rfl, ?_, ?_, ?_, ?_⟩
  · have hcol : C.col = (crColMatrix A).col ∘ e := by
      ext i k
      rfl
    rw [hcol]
    exact (linearIndependent_crColMatrix A).comp e e.injective
  · ext i j
    have hij := congrFun (congrFun (crRowMatrix_submatrix_pivotCols A) (e i)) (e j)
    simpa [R, J, Matrix.one_apply, e.injective.eq_iff] using hij
  · have hpad : blockPadRows A.rank_le_height R = rrefFullMatrix A := by
      ext a j
      by_cases ha : (a : ℕ) < A.rank
      · have ha' : (a : ℕ) < rrefRank A := hrk ▸ ha
        rw [blockPadRows_apply_lt A.rank_le_height R ha j,
          rrefFullMatrix_def, blockPadRows_apply_lt (rrefRank_le_height A) _ ha' j]
        rfl
      · have hage : A.rank ≤ (a : ℕ) := Nat.not_lt.mp ha
        have hage' : rrefRank A ≤ (a : ℕ) := hrk ▸ hage
        rw [blockPadRows_apply_of_ge A.rank_le_height R hage j,
          rrefFullMatrix_def, blockPadRows_apply_of_ge (rrefRank_le_height A) _ hage' j]
    rw [hpad]
    exact isReducedRowEchelon_rrefFullMatrix A
  · calc A = crColMatrix A * crRowMatrix A := cr_decomposition_eq A
      _ = C * R := by
          ext a j
          rw [Matrix.mul_apply, Matrix.mul_apply]
          exact (Equiv.sum_comp e fun k ↦ crColMatrix A a k * crRowMatrix A k j).symm

end CRDecomposition

section ThirdProofRankEquality

variable {m n r : ℕ}

/-- If $\mathbf{C} \in \mathbb{R}^{m \times r}$ has linearly independent columns, then the Gram
matrix $\mathbf{C}^\top \mathbf{C} \in \mathbb{R}^{r \times r}$ is nonsingular (`IsUnit`). -/
theorem isUnit_transpose_mul_self_of_linearIndependent_col {C : Matrix (Fin m) (Fin r) ℝ}
    (hC : LinearIndependent ℝ C.col) : IsUnit (Cᵀ * C) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have hsub : (Cᵀ * C) *ᵥ (x - y) = 0 := by
    rw [mulVec_sub, hxy, sub_self]
  have hdot : (x - y) ⬝ᵥ ((Cᵀ * C) *ᵥ (x - y)) = 0 := by
    rw [hsub, dotProduct_zero]
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_self_eq_zero] at hdot
  have hinj : Function.Injective C.mulVec := Matrix.mulVec_injective_iff.mpr hC
  exact sub_eq_zero.mp (hinj (by simpa using hdot))

/-- **Row Rank Equals Column Rank (CR / Gaussian-Elimination Proof)**
(Third Way): from $\mathbf{A} = \mathbf{C} \mathbf{R}$
and $\mathbf{R} = (\mathbf{C}^\top \mathbf{C})^{-1} \mathbf{C}^\top \mathbf{A}$, sandwiching
yields $\mathrm{rowRank}(\mathbf{A}) = \mathrm{rowRank}(\mathbf{R}) = r =
\mathrm{colRank}(\mathbf{A})$. -/
theorem rowRank_eq_colRank_via_cr (A : Matrix (Fin m) (Fin n) ℝ) :
    rowRank A = colRank A := by
  let C := crColMatrix A
  let R := crRowMatrix A
  let r := rrefRank A
  have hAC : A = C * R := cr_decomposition_eq A
  have hC_li : LinearIndependent ℝ C.col := linearIndependent_crColMatrix A
  have hCTC : IsUnit (Cᵀ * C) := isUnit_transpose_mul_self_of_linearIndependent_col hC_li
  have hCTC_det : IsUnit (Cᵀ * C).det := (Matrix.isUnit_iff_isUnit_det _).mp hCTC
  have hR_eq : R = ((Cᵀ * C)⁻¹ * Cᵀ) * A := by
    calc R = 1 * R := (Matrix.one_mul R).symm
      _ = ((Cᵀ * C)⁻¹ * (Cᵀ * C)) * R := by rw [Matrix.nonsing_inv_mul _ hCTC_det]
      _ = (Cᵀ * C)⁻¹ * (Cᵀ * (C * R)) := by simp only [Matrix.mul_assoc]
      _ = ((Cᵀ * C)⁻¹ * Cᵀ) * A := by rw [← hAC, Matrix.mul_assoc]
  have hR_row_li : LinearIndependent ℝ R.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi := congrFun hg (rrefPivotCols A i)
    have hpiv := fun k ↦ congrFun (congrFun (crRowMatrix_submatrix_pivotCols A) k) i
    have hsum : (∑ k : Fin r, g k * R k (rrefPivotCols A i)) = g i := by
      dsimp only [R]
      rw [Finset.sum_eq_single i]
      · have h1 := hpiv i
        simp only [submatrix_apply, id_eq, Matrix.one_apply_eq] at h1
        rw [h1, mul_one]
      · intro k _ hki
        have h0 := hpiv k
        simp only [submatrix_apply, id_eq, Matrix.one_apply_ne hki] at h0
        rw [h0, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_univ i) hnot
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact hsum.symm.trans hi
  have hR_rowRank : rowRank R = r := by
    rw [rowRank_def, rowSpace_def, ← Fintype.card_fin r,
      linearIndependent_iff_card_eq_finrank_span.mp hR_row_li, Set.finrank]
  have h_le : rowRank A ≤ rowRank R := by
    rw [rowRank_def, rowRank_def]
    refine Submodule.finrank_mono ?_
    rw [rowSpace_def, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    rw [rowSpace_eq_range_mulVecLin_transpose, SetLike.mem_coe, LinearMap.mem_range]
    refine ⟨C.row a, ?_⟩
    ext j
    have ha := congrFun (congrFun hAC a) j
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.vecMul, dotProduct,
      Matrix.mul_apply, mul_comm] using ha.symm
  have h_ge : rowRank R ≤ rowRank A := by
    rw [rowRank_def, rowRank_def]
    refine Submodule.finrank_mono ?_
    rw [rowSpace_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [rowSpace_eq_range_mulVecLin_transpose, SetLike.mem_coe, LinearMap.mem_range]
    let B := (Cᵀ * C)⁻¹ * Cᵀ
    refine ⟨B.row i, ?_⟩
    ext j
    have hi := congrFun (congrFun hR_eq i) j
    simpa [B, Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.vecMul, dotProduct,
      Matrix.mul_apply, mul_comm] using hi.symm
  rw [le_antisymm h_le h_ge, hR_rowRank, colRank_eq_rrefRank]

end ThirdProofRankEquality

section RankDecompositionAndEquivalence

variable {m n r : ℕ}

/-- **Rank Decomposition** (first construction via
reduced ULV): any $m \times n$ real matrix $\mathbf{A}$ of rank $r := \mathrm{rank}(\mathbf{A})$
factors as $\mathbf{A} = \mathbf{D} \mathbf{F}$ with $\mathbf{D} \in \mathbb{R}^{m \times r}$
of rank $r$ and $\mathbf{F} \in \mathbb{R}^{r \times n}$ of rank $r$ (taking
$\mathbf{D} = \mathbf{U}_0 \mathbf{L}$ and $\mathbf{F} = \mathbf{V}_0$). -/
theorem exists_rank_decomposition_via_ulv (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (D : Matrix (Fin m) (Fin A.rank) ℝ) (F : Matrix (Fin A.rank) (Fin n) ℝ),
      D.rank = A.rank ∧ F.rank = A.rank ∧ A = D * F := by
  obtain ⟨U₀, L, V₀, _, hU₀, _, hV₀, _, hL, hA⟩ := exists_reduced_ulv_decomposition A
  have hrk : colRank A = A.rank := colRank_eq_rank A
  let D : Matrix (Fin m) (Fin A.rank) ℝ :=
    (U₀ * L).submatrix (Equiv.refl _) (finCongr hrk.symm)
  let F : Matrix (Fin A.rank) (Fin n) ℝ :=
    V₀.submatrix (finCongr hrk.symm) (Equiv.refl _)
  have hD_rank : D.rank = A.rank := by
    dsimp only [D]
    rw [Matrix.rank_submatrix, Matrix.rank_mul_eq_left_of_isUnit_det L U₀
      ((Matrix.isUnit_iff_isUnit_det L).mp hL)]
    have hU₀_col : LinearIndependent ℝ U₀.col := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hmul : U₀ *ᵥ g = 0 := by
        ext i
        simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hg i
      have hg0 : g = 0 := by
        calc g = 1 *ᵥ g := (one_mulVec g).symm
          _ = (U₀ᵀ * U₀) *ᵥ g := by rw [hU₀]
          _ = U₀ᵀ *ᵥ (U₀ *ᵥ g) := (mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hmul, mulVec_zero]
      intro i
      exact congrFun hg0 i
    have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range U₀.col)) = colRank A :=
      (linearIndependent_iff_card_eq_finrank_span.mp hU₀_col).symm.trans (Fintype.card_fin _)
    rw [Matrix.rank_eq_finrank_span_cols, hfin, hrk]
  have hF_rank : F.rank = A.rank := by
    dsimp only [F]
    rw [Matrix.rank_submatrix, ← Matrix.rank_transpose]
    have hV₀T_col : LinearIndependent ℝ V₀ᵀ.col := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hmul : V₀ᵀ *ᵥ g = 0 := by
        ext i
        simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hg i
      have hg0 : g = 0 := by
        calc g = 1 *ᵥ g := (one_mulVec g).symm
          _ = (V₀ * V₀ᵀ) *ᵥ g := by rw [hV₀]
          _ = V₀ *ᵥ (V₀ᵀ *ᵥ g) := (mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hmul, mulVec_zero]
      intro i
      exact congrFun hg0 i
    have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range V₀ᵀ.col)) = colRank A :=
      (linearIndependent_iff_card_eq_finrank_span.mp hV₀T_col).symm.trans (Fintype.card_fin _)
    rw [Matrix.rank_eq_finrank_span_cols, hfin, hrk]
  refine ⟨D, F, hD_rank, hF_rank, ?_⟩
  calc A = U₀ * L * V₀ := hA
    _ = D * F := by
      ext i j
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact (Equiv.sum_comp (finCongr hrk.symm) fun k ↦ (U₀ * L) i k * V₀ k j).symm

/-- **Rank Decomposition** (second construction via
reduced ULV): taking $\mathbf{D} = \mathbf{U}_0$ and $\mathbf{F} = \mathbf{L} \mathbf{V}_0$
also gives a full-rank decomposition $\mathbf{A} = \mathbf{D} \mathbf{F}$. -/
theorem exists_rank_decomposition_via_ulv_alt (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (D : Matrix (Fin m) (Fin A.rank) ℝ) (F : Matrix (Fin A.rank) (Fin n) ℝ),
      D.rank = A.rank ∧ F.rank = A.rank ∧ A = D * F := by
  obtain ⟨U₀, L, V₀, _, hU₀, _, hV₀, _, hL, hA⟩ := exists_reduced_ulv_decomposition A
  have hrk : colRank A = A.rank := colRank_eq_rank A
  let D : Matrix (Fin m) (Fin A.rank) ℝ :=
    U₀.submatrix (Equiv.refl _) (finCongr hrk.symm)
  let F : Matrix (Fin A.rank) (Fin n) ℝ :=
    (L * V₀).submatrix (finCongr hrk.symm) (Equiv.refl _)
  have hD_rank : D.rank = A.rank := by
    dsimp only [D]
    rw [Matrix.rank_submatrix]
    have hU₀_col : LinearIndependent ℝ U₀.col := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hmul : U₀ *ᵥ g = 0 := by
        ext i
        simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hg i
      have hg0 : g = 0 := by
        calc g = 1 *ᵥ g := (one_mulVec g).symm
          _ = (U₀ᵀ * U₀) *ᵥ g := by rw [hU₀]
          _ = U₀ᵀ *ᵥ (U₀ *ᵥ g) := (mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hmul, mulVec_zero]
      intro i
      exact congrFun hg0 i
    have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range U₀.col)) = colRank A :=
      (linearIndependent_iff_card_eq_finrank_span.mp hU₀_col).symm.trans (Fintype.card_fin _)
    rw [Matrix.rank_eq_finrank_span_cols, hfin, hrk]
  have hF_rank : F.rank = A.rank := by
    dsimp only [F]
    rw [Matrix.rank_submatrix, Matrix.rank_mul_eq_right_of_isUnit_det L V₀
      ((Matrix.isUnit_iff_isUnit_det L).mp hL), ← Matrix.rank_transpose]
    have hV₀T_col : LinearIndependent ℝ V₀ᵀ.col := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hmul : V₀ᵀ *ᵥ g = 0 := by
        ext i
        simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hg i
      have hg0 : g = 0 := by
        calc g = 1 *ᵥ g := (one_mulVec g).symm
          _ = (V₀ * V₀ᵀ) *ᵥ g := by rw [hV₀]
          _ = V₀ *ᵥ (V₀ᵀ *ᵥ g) := (mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hmul, mulVec_zero]
      intro i
      exact congrFun hg0 i
    have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range V₀ᵀ.col)) = colRank A :=
      (linearIndependent_iff_card_eq_finrank_span.mp hV₀T_col).symm.trans (Fintype.card_fin _)
    rw [Matrix.rank_eq_finrank_span_cols, hfin, hrk]
  refine ⟨D, F, hD_rank, hF_rank, ?_⟩
  calc A = U₀ * L * V₀ := hA
    _ = U₀ * (L * V₀) := Matrix.mul_assoc _ _ _
    _ = D * F := by
      ext i j
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact (Equiv.sum_comp (finCongr hrk.symm) fun k ↦ U₀ i k * (L * V₀) k j).symm

/-- **Connection Between Rank Decompositions**: for any
two rank decompositions $\mathbf{A} = \mathbf{D}_1 \mathbf{F}_1 = \mathbf{D}_2 \mathbf{F}_2$
through $\mathbb{R}^r$ (with $\mathbf{D}_1, \mathbf{D}_2 \in \mathbb{R}^{m \times r}$ and
$\mathbf{F}_1, \mathbf{F}_2 \in \mathbb{R}^{r \times n}$ of rank $r$), there exists an
invertible matrix $\mathbf{P} \in \mathbb{R}^{r \times r}$ (explicitly
$\mathbf{P} = \mathbf{F}_2 \mathbf{F}_1^\top (\mathbf{F}_1 \mathbf{F}_1^\top)^{-1}$) such that
$\mathbf{D}_1 = \mathbf{D}_2 \mathbf{P}$ and $\mathbf{F}_1 = \mathbf{P}^{-1} \mathbf{F}_2$. -/
theorem exists_invertible_between_rank_decompositions {A : Matrix (Fin m) (Fin n) ℝ}
    {D₁ D₂ : Matrix (Fin m) (Fin r) ℝ} {F₁ F₂ : Matrix (Fin r) (Fin n) ℝ}
    (_hD₁ : D₁.rank = r) (hF₁ : F₁.rank = r) (hD₂ : D₂.rank = r) (hF₂ : F₂.rank = r)
    (h₁ : A = D₁ * F₁) (h₂ : A = D₂ * F₂) :
    ∃ P : Matrix (Fin r) (Fin r) ℝ, IsUnit P ∧ D₁ = D₂ * P ∧ F₁ = P⁻¹ * F₂ := by
  have hF₁T_col : LinearIndependent ℝ F₁ᵀ.col := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin,
      ← Matrix.rank_eq_finrank_span_cols, Matrix.rank_transpose, hF₁]
  have hFF : IsUnit (F₁ᵀᵀ * F₁ᵀ) := isUnit_transpose_mul_self_of_linearIndependent_col hF₁T_col
  rw [transpose_transpose] at hFF
  have hFF_det : IsUnit (F₁ * F₁ᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hFF
  let P : Matrix (Fin r) (Fin r) ℝ := F₂ * F₁ᵀ * (F₁ * F₁ᵀ)⁻¹
  have hD_eq : D₁ = D₂ * P := by
    have hmul : D₁ * F₁ * F₁ᵀ = D₂ * F₂ * F₁ᵀ := by
      rw [← h₁, ← h₂]
    calc D₁ = D₁ * 1 := (Matrix.mul_one D₁).symm
      _ = D₁ * ((F₁ * F₁ᵀ) * (F₁ * F₁ᵀ)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hFF_det]
      _ = (D₁ * F₁ * F₁ᵀ) * (F₁ * F₁ᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (D₂ * F₂ * F₁ᵀ) * (F₁ * F₁ᵀ)⁻¹ := by rw [hmul]
      _ = D₂ * P := by simp only [P, Matrix.mul_assoc]
  have hD₂_col : LinearIndependent ℝ D₂.col := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin,
      ← Matrix.rank_eq_finrank_span_cols, hD₂]
  have hDD : IsUnit (D₂ᵀ * D₂) := isUnit_transpose_mul_self_of_linearIndependent_col hD₂_col
  have hDD_det : IsUnit (D₂ᵀ * D₂).det := (Matrix.isUnit_iff_isUnit_det _).mp hDD
  have hF_eq : F₂ = P * F₁ := by
    have hmul : D₂ * F₂ = D₂ * (P * F₁) := by
      calc D₂ * F₂ = A := h₂.symm
        _ = D₁ * F₁ := h₁
        _ = (D₂ * P) * F₁ := by rw [hD_eq]
        _ = D₂ * (P * F₁) := Matrix.mul_assoc _ _ _
    calc F₂ = 1 * F₂ := (Matrix.one_mul F₂).symm
      _ = ((D₂ᵀ * D₂)⁻¹ * (D₂ᵀ * D₂)) * F₂ := by rw [Matrix.nonsing_inv_mul _ hDD_det]
      _ = (D₂ᵀ * D₂)⁻¹ * (D₂ᵀ * (D₂ * F₂)) := by simp only [Matrix.mul_assoc]
      _ = (D₂ᵀ * D₂)⁻¹ * (D₂ᵀ * (D₂ * (P * F₁))) := by rw [hmul]
      _ = ((D₂ᵀ * D₂)⁻¹ * (D₂ᵀ * D₂)) * (P * F₁) := by simp only [Matrix.mul_assoc]
      _ = P * F₁ := by rw [Matrix.nonsing_inv_mul _ hDD_det, Matrix.one_mul]
  have hP_rank : P.rank = r := by
    refine le_antisymm (by simpa using P.rank_le_width) ?_
    calc r = F₂.rank := hF₂.symm
      _ = (P * F₁).rank := by rw [hF_eq]
      _ ≤ P.rank := Matrix.rank_mul_le_left P F₁
  have hP_col : LinearIndependent ℝ P.col := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin,
      ← Matrix.rank_eq_finrank_span_cols, hP_rank]
  have hP_unit : IsUnit P := Matrix.linearIndependent_col_iff_isUnit.mp hP_col
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit
  refine ⟨P, hP_unit, hD_eq, ?_⟩
  calc F₁ = 1 * F₁ := (Matrix.one_mul F₁).symm
    _ = (P⁻¹ * P) * F₁ := by rw [Matrix.nonsing_inv_mul P hP_det]
    _ = P⁻¹ * (P * F₁) := Matrix.mul_assoc _ _ _
    _ = P⁻¹ * F₂ := by rw [hF_eq]

/-- **Invertible Equivalence Normal Form** (Section 4.2, `Beyond UTV Decomposition`, line 1051):
every $m \times n$ real matrix $\mathbf{A}$ of rank $r := \mathrm{rank}(\mathbf{A})$ can be factored
as
$$\mathbf{A} = \mathbf{E}_1 \begin{bmatrix} \mathbf{I}_r & \mathbf{0} \\ \mathbf{0} & \mathbf{0}
\end{bmatrix} \mathbf{E}_2,$$
where $\mathbf{E}_1 \in GL_m(\mathbb{R})$ and $\mathbf{E}_2 \in GL_n(\mathbb{R})$ are
invertible matrices. -/
theorem exists_invertible_equivalence_normal_form (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (E₁ : Matrix (Fin m) (Fin m) ℝ) (E₂ : Matrix (Fin n) (Fin n) ℝ),
      IsUnit E₁ ∧ IsUnit E₂ ∧
      A = E₁ * blockDiagZero A.rank_le_height A.rank_le_width 1 * E₂ := by
  let r := A.rank
  have hrm : r ≤ m := A.rank_le_height
  have hrn : r ≤ n := A.rank_le_width
  obtain ⟨F, π, hπ, hR_full⟩ := rrefFullMatrix_eq_block_mul_perm A
  have hrk : rrefRank A = r := (colRank_eq_rrefRank A).symm.trans (colRank_eq_rank A)
  let e : Fin r ≃ Fin (rrefRank A) := finCongr hrk.symm
  let C : Matrix (Fin m) (Fin r) ℝ := (crColMatrix A).submatrix id e
  let R : Matrix (Fin r) (Fin n) ℝ := (crRowMatrix A).submatrix e id
  have hC_li : LinearIndependent ℝ C.col :=
    (linearIndependent_crColMatrix A).comp e e.injective
  have hACR : A = C * R := by
    calc A = crColMatrix A * crRowMatrix A := cr_decomposition_eq A
      _ = C * R := by
          ext a j
          rw [Matrix.mul_apply, Matrix.mul_apply]
          exact (Equiv.sum_comp e fun k ↦ crColMatrix A a k * crRowMatrix A k j).symm
  let spanC := Submodule.span ℝ (Set.range C.col)
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl spanC
  have hdimW : Module.finrank ℝ W = m - r := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq spanC W
    rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_pi, Fintype.card_fin] at hsum
    have hspanC : Module.finrank ℝ spanC = r := by
      have h1 := linearIndependent_iff_card_eq_finrank_span.mp hC_li
      rw [Fintype.card_fin] at h1
      exact h1.symm
    omega
  let bW_basis : Module.Basis (Fin (m - r)) ℝ W :=
    (Module.finBasis ℝ W).reindex (finCongr hdimW)
  let E₁ : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun a j ↦
    if hj : (j : ℕ) < r then C a ⟨j.1, hj⟩ else (bW_basis ⟨j.1 - r, by omega⟩ : Fin m → ℝ) a
  have hE₁_col : LinearIndependent ℝ E₁.col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let uC : Fin m → ℝ := ∑ k : Fin r, g (Fin.castLE hrm k) • C.col k
    let uW : Fin m → ℝ :=
      ∑ t : Fin (m - r), g ⟨r + t.1, by omega⟩ • (bW_basis t : Fin m → ℝ)
    have huC_mem : uC ∈ spanC :=
      Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have huW_mem : uW ∈ W :=
      Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (bW_basis t).2
    have hsplit : (∑ j : Fin m, g j • E₁.col j) = uC + uW := by
      let eSum : Fin r ⊕ Fin (m - r) ≃ Fin m :=
        finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hrm))
      rw [← Equiv.sum_comp eSum (fun j ↦ g j • E₁.col j), Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : (eSum (Sum.inl k) : ℕ) < r := by simp [eSum]
        have heq : E₁.col (eSum (Sum.inl k)) = C.col k := by
          ext a
          simp only [Matrix.col_apply, E₁, Matrix.of_apply, hk, ↓reduceDIte]
          congr 1
        rw [heq]
        congr 1
      · refine Finset.sum_congr rfl fun t _ ↦ ?_
        have ht : ¬ ((eSum (Sum.inr t) : Fin m) : ℕ) < r := by simp [eSum]
        have heq : E₁.col (eSum (Sum.inr t)) = (bW_basis t : Fin m → ℝ) := by
          ext a
          simp only [Matrix.col_apply, E₁, Matrix.of_apply, ht, ↓reduceDIte]
          exact congrFun (congrArg Subtype.val (congrArg bW_basis (Fin.ext (by simp [eSum])))) a
        rw [heq]
        congr 1
    have hsum0 : uC + uW = 0 := hsplit.symm.trans hg
    have huC_eq : uC = -uW := eq_neg_of_add_eq_zero_left hsum0
    have huC_W : uC ∈ W := huC_eq ▸ Submodule.neg_mem _ huW_mem
    have huC_zero : uC = 0 := (Submodule.disjoint_def.mp hW.disjoint) uC huC_mem huC_W
    have huW_zero : uW = 0 := neg_eq_zero.mp (huC_eq ▸ huC_zero)
    have hbW_li : LinearIndependent ℝ (fun t : Fin (m - r) ↦ (bW_basis t : Fin m → ℝ)) :=
      bW_basis.linearIndependent.map' W.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    intro j
    by_cases hj : (j : ℕ) < r
    · have hj_eq : j = Fin.castLE hrm ⟨j.1, hj⟩ := Fin.ext rfl
      rw [hj_eq]
      exact Fintype.linearIndependent_iff.mp hC_li _ huC_zero ⟨j.1, hj⟩
    · have hge : r ≤ (j : ℕ) := Nat.not_lt.mp hj
      have hj_eq : j = (⟨r + (j.1 - r), by omega⟩ : Fin m) :=
        Fin.ext (Nat.add_sub_of_le hge).symm
      rw [hj_eq]
      exact Fintype.linearIndependent_iff.mp hbW_li _ huW_zero ⟨j.1 - r, by omega⟩
  have hE₁_unit : IsUnit E₁ := Matrix.linearIndependent_col_iff_isUnit.mp hE₁_col
  have hE₁_sub : E₁.submatrix id (Fin.castLE hrm) = C := by
    ext a k
    simp [E₁]
  let F' : Matrix (Fin r) (Fin (n - r)) ℝ :=
    F.submatrix (finCongr hrk.symm) (finCongr (by rw [hrk]))
  let U_mat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    if hi : (i : ℕ) < r then
      if hj : (j : ℕ) < r then (1 : Matrix (Fin r) (Fin r) ℝ) ⟨i.1, hi⟩ ⟨j.1, hj⟩
      else F' ⟨i.1, hi⟩ ⟨j.1 - r, by omega⟩
    else if i = j then 1 else 0
  have hU_tri : U_mat.IsUpperTriangular := by
    intro i j hij
    have hij' : (j : ℕ) < (i : ℕ) := hij
    by_cases hi : (i : ℕ) < r
    · have hj : (j : ℕ) < r := lt_trans hij' hi
      simp only [U_mat, Matrix.of_apply, hi, hj, ↓reduceDIte]
      exact Matrix.one_apply_ne (Fin.ne_of_gt (Fin.mk_lt_mk.mpr hij'))
    · have hne : i ≠ j := Fin.ne_of_gt hij
      simp [U_mat, hi, hne]
  have hU_diag : ∀ i : Fin n, U_mat i i = 1 := by
    intro i
    by_cases hi : (i : ℕ) < r <;> simp [U_mat, hi]
  have hU_unit : IsUnit U_mat := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hU_tri]
    simp [hU_diag]
  let P : Matrix (Fin n) (Fin n) ℝ := π.permMatrix ℝ
  have hPPT : P * Pᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (π i)]
    · simp only [P, Matrix.transpose_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
        Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, ↓reduceIte, one_mul,
        π.injective.eq_iff, eq_comm]
    · intro k _ hk
      simp only [P, Matrix.transpose_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
        Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, mul_ite, mul_one, mul_zero,
        ite_eq_right_iff]
      intro _ h2
      exact absurd h2.symm hk
    · intro hnot
      exact absurd (Finset.mem_univ (π i)) hnot
  have hP_unit : IsUnit P := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : P.det * P.det = 1 := by
      simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hPPT
    exact isUnit_iff_exists_inv.mpr ⟨P.det, hdet⟩
  let E₂ : Matrix (Fin n) (Fin n) ℝ := U_mat * P
  have hE₂_unit : IsUnit E₂ := hU_unit.mul hP_unit
  have hblock_U : blockDiagZero hrm hrn (1 : Matrix (Fin r) (Fin r) ℝ) * U_mat =
      blockPadRows hrm (joinColsCR hrn 1 F') := by
    ext i j
    by_cases hi : (i : ℕ) < r
    · rw [blockPadRows_apply_lt hrm _ hi j, Matrix.mul_apply]
      rw [Finset.sum_eq_single (Fin.castLE hrn ⟨i.1, hi⟩)]
      · rw [blockDiagZero_apply_lt hrm hrn 1 hi (by simpa using hi)]
        by_cases hj : (j : ℕ) < r <;> simp [U_mat, joinColsCR, hi, hj, Matrix.one_apply]
      · intro k _ hk
        by_cases hk_lt : (k : ℕ) < r
        · rw [blockDiagZero_apply_lt hrm hrn 1 hi hk_lt]
          have hne : (⟨i.1, hi⟩ : Fin r) ≠ ⟨k.1, hk_lt⟩ := fun h ↦
            hk (Fin.ext (by simpa using congrArg Fin.val h.symm))
          rw [Matrix.one_apply_ne hne, zero_mul]
        · rw [blockDiagZero_apply_of_ge_right hrm hrn 1 i (Nat.not_lt.mp hk_lt), zero_mul]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · have hige : r ≤ (i : ℕ) := Nat.not_lt.mp hi
      rw [blockPadRows_apply_of_ge hrm _ hige j, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [blockDiagZero_apply_of_ge_left hrm hrn 1 hige k, zero_mul]
  have hpadR : blockPadRows hrm R = blockPadRows hrm (joinColsCR hrn 1 F') * P := by
    have h1 : blockPadRows hrm R = rrefFullMatrix A := by
      ext a j
      by_cases ha : (a : ℕ) < r
      · have ha' : (a : ℕ) < rrefRank A := hrk ▸ ha
        rw [blockPadRows_apply_lt hrm R ha j,
          rrefFullMatrix_def, blockPadRows_apply_lt (rrefRank_le_height A) _ ha' j]
        dsimp only [R, submatrix_apply, id_eq]
        congr 1
      · have hage : r ≤ (a : ℕ) := Nat.not_lt.mp ha
        have hage' : rrefRank A ≤ (a : ℕ) := hrk ▸ hage
        rw [blockPadRows_apply_of_ge hrm R hage j,
          rrefFullMatrix_def, blockPadRows_apply_of_ge (rrefRank_le_height A) _ hage' j]
    have h2 : blockPadRows (rrefRank_le_height A) (joinColsCR (rrefRank_le_width A) 1 F) =
        blockPadRows hrm (joinColsCR hrn 1 F') := by
      ext a j
      by_cases ha : (a : ℕ) < r
      · have ha' : (a : ℕ) < rrefRank A := hrk ▸ ha
        rw [blockPadRows_apply_lt (rrefRank_le_height A) _ ha' j,
          blockPadRows_apply_lt hrm _ ha j]
        simp only [joinColsCR, Matrix.of_apply, F']
        by_cases hj : (j : ℕ) < r
        · have hj' : (j : ℕ) < rrefRank A := hrk ▸ hj
          simp [hj, hj', Matrix.one_apply]
        · have hj' : ¬ (j : ℕ) < rrefRank A := by omega
          simp only [hj, hj', ↓reduceDIte, submatrix_apply, finCongr_apply]
          congr 1
          exact Fin.ext (by simp [hrk])
      · have hage : r ≤ (a : ℕ) := Nat.not_lt.mp ha
        have hage' : rrefRank A ≤ (a : ℕ) := hrk ▸ hage
        rw [blockPadRows_apply_of_ge (rrefRank_le_height A) _ hage' j,
          blockPadRows_apply_of_ge hrm _ hage j]
    rw [h1, hR_full, h2]
  refine ⟨E₁, E₂, hE₁_unit, hE₂_unit, ?_⟩
  calc A = C * R := hACR
    _ = E₁.submatrix id (Fin.castLE hrm) * R := by rw [hE₁_sub]
    _ = E₁ * blockPadRows hrm R := (mul_blockPadRows_eq_submatrix hrm E₁ R).symm
    _ = E₁ * (blockPadRows hrm (joinColsCR hrn 1 F') * P) := by rw [hpadR]
    _ = E₁ * ((blockDiagZero hrm hrn 1 * U_mat) * P) := by rw [hblock_U]
    _ = E₁ * blockDiagZero hrm hrn 1 * E₂ := by simp only [E₂, Matrix.mul_assoc]

/-- **Row Rank Equals Column Rank via Invertible Equivalence** (Section 4.2, line 1058):
from $\mathbf{A} = \mathbf{E}_1 \begin{bmatrix} \mathbf{I}_r & \mathbf{0} \\ \mathbf{0} & \mathbf{0}
\end{bmatrix} \mathbf{E}_2$ with $\mathbf{E}_1, \mathbf{E}_2$ invertible,
$\mathrm{rowRank}(\mathbf{A}) = \mathrm{colRank}(\mathbf{A})$. -/
theorem rowRank_eq_colRank_via_equivalence (A : Matrix (Fin m) (Fin n) ℝ) :
    rowRank A = colRank A := by
  obtain ⟨E₁, E₂, hE₁, hE₂, hA⟩ := exists_invertible_equivalence_normal_form A
  have hE₁_det : IsUnit E₁.det := (Matrix.isUnit_iff_isUnit_det E₁).mp hE₁
  have hE₂_det : IsUnit E₂.det := (Matrix.isUnit_iff_isUnit_det E₂).mp hE₂
  let D := blockDiagZero A.rank_le_height A.rank_le_width (1 : Matrix (Fin A.rank) (Fin A.rank) ℝ)
  have hD_rank : rowRank D = A.rank ∧ colRank D = A.rank :=
    rowRank_eq_colRank_of_blockDiagZero A.rank_le_height A.rank_le_width isUnit_one
  have hcol : colRank A = A.rank := colRank_eq_rank A
  have hrow : rowRank A = A.rank := by
    have hAT : Aᵀ = E₂ᵀ * (Dᵀ * E₁ᵀ) := by
      calc Aᵀ = (E₁ * D * E₂)ᵀ := congrArg Matrix.transpose hA
        _ = E₂ᵀ * (E₁ * D)ᵀ := transpose_mul (E₁ * D) E₂
        _ = E₂ᵀ * (Dᵀ * E₁ᵀ) := by rw [transpose_mul]
    calc rowRank A = colRank Aᵀ := rowRank_eq_colRank_transpose A
      _ = Aᵀ.rank := colRank_eq_rank Aᵀ
      _ = (E₂ᵀ * (Dᵀ * E₁ᵀ)).rank := by rw [hAT]
      _ = (Dᵀ * E₁ᵀ).rank :=
          Matrix.rank_mul_eq_right_of_isUnit_det E₂ᵀ (Dᵀ * E₁ᵀ)
            (by simpa [Matrix.det_transpose] using hE₂_det)
      _ = Dᵀ.rank :=
          Matrix.rank_mul_eq_left_of_isUnit_det E₁ᵀ Dᵀ
            (by simpa [Matrix.det_transpose] using hE₁_det)
      _ = colRank Dᵀ := (colRank_eq_rank Dᵀ).symm
      _ = rowRank D := (rowRank_eq_colRank_transpose D).symm
      _ = A.rank := hD_rank.1
  exact hrow.trans hcol.symm

end RankDecompositionAndEquivalence

end Papers.arxiv_2112_06638
