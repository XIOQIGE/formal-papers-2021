module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Mickelin, Sertac Karaman, "Recovering
   orthogonal tensors under arbitrarily strong, but locally correlated, noise",
   arXiv:2102.09661, https://arxiv.org/abs/2102.09661. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09661.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef

/-!
# Row-Block Partition, Normal Equations, and Local Update for Step 1 (`\ref{sec:details2}`)

This module defines the lexicographic row-block partition `RowBlockIdx n m := Lex (Fin m × Fin n)`,
the Step 1 normal-equations matrix `sylvesterGramMatrix`, and the exact row-block least-squares
update `rowBlockUpdate` from `\eqref{eq:update}` (`draft.tex:439-448`) inside
`namespace Papers.arxiv_2102_09661`.
-/

public section

namespace Papers.arxiv_2102_09661

open scoped BigOperators Matrix

/-! ### 1. Row-block structure and normal equations for Step 1 -/

section RowBlockStructure

/-- Lexicographically ordered `(slice, row)` block index `toLex (i, ℓ) : Lex (Fin m × Fin n)`
indexing row blocks `[X_i]_ℓ` in `\eqref{eq:update}`. -/
abbrev RowBlockIdx (n m : ℕ) : Type := Lex (Fin m × Fin n)

/-- Characterization of lexicographical `≤` on `RowBlockIdx n m`. -/
theorem rowBlockIdx_le_iff {n m : ℕ} {p q : RowBlockIdx n m} :
    p ≤ q ↔ (ofLex p).1 < (ofLex q).1 ∨
      ((ofLex p).1 = (ofLex q).1 ∧ (ofLex p).2 ≤ (ofLex q).2) :=
  Prod.Lex.le_iff

/-- Characterization of lexicographical `<` on `RowBlockIdx n m`. -/
theorem rowBlockIdx_lt_iff {n m : ℕ} {p q : RowBlockIdx n m} :
    p < q ↔ (ofLex p).1 < (ofLex q).1 ∨
      ((ofLex p).1 = (ofLex q).1 ∧ (ofLex p).2 < (ofLex q).2) :=
  Prod.Lex.lt_iff

/-- Cardinality of `RowBlockIdx n m` equals `m * n`. -/
theorem card_rowBlockIdx (n m : ℕ) : Fintype.card (RowBlockIdx n m) = m * n :=
  (Fintype.card_congr (ofLex : RowBlockIdx n m ≃ Fin m × Fin n)).trans (by simp)

/-- Row-block index `toLex (i, ℓ)` assigned to variable `v : SylvesterVarIdx n b m`. -/
def varRowBlock {n b m : ℕ} (v : SylvesterVarIdx n b m) : RowBlockIdx n m :=
  toLex (v.1.1, v.1.2.1)

/-- Definitional unfolding of `varRowBlock`. -/
theorem varRowBlock_def {n b m : ℕ} (v : SylvesterVarIdx n b m) :
    varRowBlock v = toLex (v.1.1, v.1.2.1) := by rfl

/-- Slice coordinate of `varRowBlock v`. -/
@[simp, grind =] theorem varRowBlock_slice {n b m : ℕ} (v : SylvesterVarIdx n b m) :
    (ofLex (varRowBlock v)).1 = v.1.1 := by rfl

/-- Row coordinate of `varRowBlock v`. -/
@[simp, grind =] theorem varRowBlock_row {n b m : ℕ} (v : SylvesterVarIdx n b m) :
    (ofLex (varRowBlock v)).2 = v.1.2.1 := by rfl

/-- Finite set of variable indices belonging to row block `p : RowBlockIdx n m`. -/
def rowBlockVars (n b m : ℕ) (p : RowBlockIdx n m) : Finset (SylvesterVarIdx n b m) :=
  Finset.univ.filter fun v ↦ varRowBlock v = p

/-- Definitional unfolding of `rowBlockVars`. -/
theorem rowBlockVars_def (n b m : ℕ) (p : RowBlockIdx n m) :
    rowBlockVars n b m p = Finset.univ.filter fun v ↦ varRowBlock v = p := by rfl

/-- Membership criterion for `rowBlockVars`. -/
@[simp, grind =] theorem mem_rowBlockVars_iff {n b m : ℕ} {p : RowBlockIdx n m}
    {v : SylvesterVarIdx n b m} :
    v ∈ rowBlockVars n b m p ↔ varRowBlock v = p := by
  simp [rowBlockVars]

/-- Normal-equations Gram matrix `Lᵀ L` of the coupled Sylvester system `\eqref{eq:sylvester}`. -/
noncomputable def sylvesterGramMatrix {n m : ℕ} (b : ℕ)
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (SylvesterVarIdx n b m) (SylvesterVarIdx n b m) ℝ :=
  (sylvesterMatrix b M)ᵀ * sylvesterMatrix b M

/-- Definitional unfolding of `sylvesterGramMatrix`. -/
theorem sylvesterGramMatrix_def {n m : ℕ} (b : ℕ) (M : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    sylvesterGramMatrix b M = (sylvesterMatrix b M)ᵀ * sylvesterMatrix b M := by rfl

/-- Normal-equations right-hand side `Lᵀ b` of the coupled Sylvester system
`\eqref{eq:sylvester}`. -/
noncomputable def sylvesterNormalRhs {n m : ℕ} (b : ℕ)
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ) : SylvesterVarIdx n b m → ℝ :=
  (sylvesterMatrix b M)ᵀ *ᵥ sylvesterRhsVec b M

/-- Definitional unfolding of `sylvesterNormalRhs`. -/
theorem sylvesterNormalRhs_def {n m : ℕ} (b : ℕ) (M : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    sylvesterNormalRhs b M = (sylvesterMatrix b M)ᵀ *ᵥ sylvesterRhsVec b M := by rfl

/-- `sylvesterGramMatrix b M` is symmetric (`IsSymm`). -/
theorem sylvesterGramMatrix_isSymm {n m : ℕ} (b : ℕ)
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ) : (sylvesterGramMatrix b M).IsSymm := by
  rw [Matrix.IsSymm, sylvesterGramMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- `sylvesterGramMatrix b M` is Hermitian (`IsHermitian`). -/
theorem sylvesterGramMatrix_isHermitian {n m : ℕ} (b : ℕ)
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ) : (sylvesterGramMatrix b M).IsHermitian :=
  sylvesterGramMatrix_isSymm b M

/-- `sylvesterGramMatrix b M` is always positive semidefinite. -/
theorem sylvesterGramMatrix_posSemidef {n m : ℕ} (b : ℕ)
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ) : (sylvesterGramMatrix b M).PosSemidef := by
  simpa [sylvesterGramMatrix_def] using
    Matrix.posSemidef_conjTranspose_mul_self (sylvesterMatrix b M)

/-- When `sylvesterMatrix b M` has trivial kernel (`Function.Injective mulVec`), its Gram matrix
`sylvesterGramMatrix b M` is positive definite. -/
theorem sylvesterGramMatrix_posDef {n m : ℕ} {b : ℕ} {M : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hM : Function.Injective (sylvesterMatrix b M).mulVec) :
    (sylvesterGramMatrix b M).PosDef := by
  simpa [sylvesterGramMatrix_def] using
    Matrix.PosDef.conjTranspose_mul_self (sylvesterMatrix b M) hM

/-- When `sylvesterMatrix b M` has trivial kernel, `sylvesterGramMatrix b M` is invertible. -/
theorem sylvesterGramMatrix_isUnit {n m : ℕ} {b : ℕ} {M : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hM : Function.Injective (sylvesterMatrix b M).mulVec) :
    IsUnit (sylvesterGramMatrix b M) :=
  (sylvesterGramMatrix_posDef hM).isUnit

/-- Least-squares characterization via `Matrix.isLeastSquaresSol_iff_normal_mulVec`: `x` minimizes
the Euclidean residual of `sylvesterMatrix b M *ᵥ x ≈ sylvesterRhsVec b M` iff
`sylvesterGramMatrix b M *ᵥ x = sylvesterNormalRhs b M`. -/
theorem sylvesterMatrix_isLeastSquaresSol_iff {n m : ℕ} (b : ℕ)
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ) (x : SylvesterVarIdx n b m → ℝ) :
    (sylvesterMatrix b M).IsLeastSquaresSol
        (WithLp.toLp 2 (sylvesterRhsVec b M)) (WithLp.toLp 2 x) ↔
      sylvesterGramMatrix b M *ᵥ x = sylvesterNormalRhs b M := by
  simpa [sylvesterGramMatrix_def, sylvesterNormalRhs_def] using
    (Matrix.isLeastSquaresSol_iff_normal_mulVec
      (A := sylvesterMatrix b M)
      (b := WithLp.toLp 2 (sylvesterRhsVec b M))
      (x := WithLp.toLp 2 x))

/-- Coordinate squared-sum equivalence for least-squares optimality of `x`. -/
theorem sylvesterLeastSquares_eq_iff_normal {n m : ℕ} (b : ℕ)
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ) (x : SylvesterVarIdx n b m → ℝ) :
    (∀ y : SylvesterVarIdx n b m → ℝ,
      ∑ e : SylvesterEqIdx n b m,
        ((sylvesterMatrix b M *ᵥ x) e - sylvesterRhsVec b M e) ^ 2 ≤
      ∑ e : SylvesterEqIdx n b m,
        ((sylvesterMatrix b M *ᵥ y) e - sylvesterRhsVec b M e) ^ 2) ↔
      sylvesterGramMatrix b M *ᵥ x = sylvesterNormalRhs b M := by
  rw [← sylvesterMatrix_isLeastSquaresSol_iff b M x, Matrix.isLeastSquaresSol_iff]
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using h y.ofLp
  · have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (h (WithLp.toLp 2 y))
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hle
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hle

end RowBlockStructure

/-! ### 2. Single row-block update `\eqref{eq:update}` and variational optimality -/

section RowBlockUpdate

/-- Single row-block update `\eqref{eq:update}` at block `p = (i, ℓ)`: solves the block normal
system `H_{p,p} y_p = rhs_p - ∑_{w ∉ p} H_{p, w} x_w` on coordinates `varRowBlock v = p` while
leaving all other coordinates equal to `x`. -/
noncomputable def rowBlockUpdate {n m : ℕ} (b : ℕ)
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ) (p : RowBlockIdx n m)
    (x : SylvesterVarIdx n b m → ℝ) : SylvesterVarIdx n b m → ℝ :=
  let H := sylvesterGramMatrix b M
  let rhs := sylvesterNormalRhs b M
  let Hpp := H.toSquareBlock varRowBlock p
  let bp : {v : SylvesterVarIdx n b m // varRowBlock v = p} → ℝ :=
    fun v ↦ rhs v.1 - ∑ w : SylvesterVarIdx n b m,
      if varRowBlock w = p then 0 else H v.1 w * x w
  let yB := Hpp⁻¹ *ᵥ bp
  fun v ↦ if hv : varRowBlock v = p then yB ⟨v, hv⟩ else x v

/-- Definitional unfolding of `rowBlockUpdate`. -/
theorem rowBlockUpdate_def {n m : ℕ} (b : ℕ)
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ) (p : RowBlockIdx n m)
    (x : SylvesterVarIdx n b m → ℝ) :
    rowBlockUpdate b M p x =
      let H := sylvesterGramMatrix b M
      let rhs := sylvesterNormalRhs b M
      let Hpp := H.toSquareBlock varRowBlock p
      let bp : {v : SylvesterVarIdx n b m // varRowBlock v = p} → ℝ :=
        fun v ↦ rhs v.1 - ∑ w : SylvesterVarIdx n b m,
          if varRowBlock w = p then 0 else H v.1 w * x w
      let yB := Hpp⁻¹ *ᵥ bp
      fun v ↦ if hv : varRowBlock v = p then yB ⟨v, hv⟩ else x v := by rfl

/-- `rowBlockUpdate` preserves all coordinates outside block `p`. -/
theorem rowBlockUpdate_apply_of_ne {n m : ℕ} (b : ℕ)
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ) {p : RowBlockIdx n m}
    (x : SylvesterVarIdx n b m → ℝ) {v : SylvesterVarIdx n b m} (hv : varRowBlock v ≠ p) :
    rowBlockUpdate b M p x v = x v := by
  simp [rowBlockUpdate, hv]

/-- Updating an inner-row block `(ofLex p).2 ∈ intervalSet n (sliceIndex b (ofLex p).1) (2 * b)`
is a no-op since no `SylvesterVarIdx` coordinate lies in that block. -/
theorem rowBlockUpdate_id_of_mem_intervalSet {n m : ℕ} (b : ℕ)
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ) {p : RowBlockIdx n m}
    (hp : (ofLex p).2 ∈ intervalSet n (sliceIndex b (ofLex p).1) (2 * b))
    (x : SylvesterVarIdx n b m → ℝ) :
    rowBlockUpdate b M p x = x := by
  ext v
  refine rowBlockUpdate_apply_of_ne b M x fun hvp ↦ ?_
  have hnot := v.2.1
  rw [← hvp] at hp
  exact hnot hp

/-- When `sylvesterMatrix b M` has trivial kernel, `rowBlockUpdate b M p x` satisfies the
block normal equation `(H *ᵥ rowBlockUpdate b M p x) v = rhs v` on block `p`. -/
theorem rowBlockUpdate_normal_eq {n m : ℕ} {b : ℕ}
    {M : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hM : Function.Injective (sylvesterMatrix b M).mulVec)
    (p : RowBlockIdx n m) (x : SylvesterVarIdx n b m → ℝ)
    {v : SylvesterVarIdx n b m} (hv : varRowBlock v = p) :
    (sylvesterGramMatrix b M *ᵥ rowBlockUpdate b M p x) v = sylvesterNormalRhs b M v := by
  classical
  let H := sylvesterGramMatrix b M
  let rhs := sylvesterNormalRhs b M
  let Hpp := H.toSquareBlock varRowBlock p
  let bp : {w : SylvesterVarIdx n b m // varRowBlock w = p} → ℝ :=
    fun w ↦ rhs w.1 - ∑ u : SylvesterVarIdx n b m,
      if varRowBlock u = p then 0 else H w.1 u * x u
  have hHpp_pos : Hpp.PosDef := (sylvesterGramMatrix_posDef hM).submatrix Subtype.val_injective
  have hdet : IsUnit Hpp.det := (Matrix.isUnit_iff_isUnit_det Hpp).mp hHpp_pos.isUnit
  have hsolve : Hpp *ᵥ (Hpp⁻¹ *ᵥ bp) = bp := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Hpp hdet, Matrix.one_mulVec]
  have hrow := congr_fun hsolve ⟨v, hv⟩
  change (∑ w : {w : SylvesterVarIdx n b m // varRowBlock w = p},
      H v w.1 * (Hpp⁻¹ *ᵥ bp) w) = bp ⟨v, hv⟩ at hrow
  have hsub : (∑ w : {w : SylvesterVarIdx n b m // varRowBlock w = p},
      H v w.1 * (Hpp⁻¹ *ᵥ bp) w) =
      ∑ w : SylvesterVarIdx n b m,
        if varRowBlock w = p then H v w * rowBlockUpdate b M p x w else 0 := by
    have heq1 : (∑ w : {w : SylvesterVarIdx n b m // varRowBlock w = p},
        H v w.1 * (Hpp⁻¹ *ᵥ bp) w) =
        ∑ w : {w : SylvesterVarIdx n b m // varRowBlock w = p},
          H v w.1 * rowBlockUpdate b M p x w.1 :=
      Finset.sum_congr rfl fun w _ ↦ by simp [rowBlockUpdate, w.2, H, rhs, Hpp, bp]
    have heq2 : (∑ w ∈ Finset.univ.filter (fun w : SylvesterVarIdx n b m ↦ varRowBlock w = p),
        H v w * rowBlockUpdate b M p x w) =
        ∑ w : {w : SylvesterVarIdx n b m // varRowBlock w = p},
          H v w.1 * rowBlockUpdate b M p x w.1 :=
      Finset.sum_subtype _ (fun _ ↦ by simp) _
    rw [heq1, ← heq2, Finset.sum_filter]
  have hoff : (∑ w : SylvesterVarIdx n b m, if varRowBlock w = p then 0 else H v w * x w) =
      ∑ w : SylvesterVarIdx n b m,
        if varRowBlock w = p then 0 else H v w * rowBlockUpdate b M p x w := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs with hwp
    · rfl
    · rw [rowBlockUpdate_apply_of_ne b M x hwp]
  change ∑ w : SylvesterVarIdx n b m, H v w * rowBlockUpdate b M p x w = rhs v
  have hsplit : (∑ w : SylvesterVarIdx n b m, H v w * rowBlockUpdate b M p x w) =
      (∑ w : SylvesterVarIdx n b m,
        if varRowBlock w = p then H v w * rowBlockUpdate b M p x w else 0) +
      (∑ w : SylvesterVarIdx n b m,
        if varRowBlock w = p then 0 else H v w * rowBlockUpdate b M p x w) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> ring
  rw [hsplit, ← hsub, hrow, ← hoff]
  dsimp [bp, rhs]
  ring

private lemma residual_orth_split {n m b : ℕ} (M : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (u y : SylvesterVarIdx n b m → ℝ)
    (horth : (sylvesterGramMatrix b M *ᵥ u - sylvesterNormalRhs b M) ⬝ᵥ (y - u) = 0) :
    (∑ e : SylvesterEqIdx n b m,
        ((sylvesterMatrix b M *ᵥ y) e - sylvesterRhsVec b M e) ^ 2) =
      (∑ e : SylvesterEqIdx n b m,
        ((sylvesterMatrix b M *ᵥ u) e - sylvesterRhsVec b M e) ^ 2) +
      ∑ e : SylvesterEqIdx n b m, (sylvesterMatrix b M *ᵥ (y - u)) e ^ 2 := by
  let L := sylvesterMatrix b M
  let bvec := sylvesterRhsVec b M
  have hinner : (L *ᵥ u - bvec) ⬝ᵥ (L *ᵥ (y - u)) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec]
    exact horth
  have hstep : ∀ e : SylvesterEqIdx n b m,
      ((L *ᵥ y) e - bvec e) ^ 2 =
        ((L *ᵥ u) e - bvec e) ^ 2 +
          2 * ((L *ᵥ u - bvec) e * (L *ᵥ (y - u)) e) +
          (L *ᵥ (y - u)) e ^ 2 := fun e ↦ by
    have he : (L *ᵥ y) e - bvec e = ((L *ᵥ u) e - bvec e) + (L *ᵥ (y - u)) e := by
      rw [Matrix.mulVec_sub, Pi.sub_apply]; ring
    rw [he]
    change _ = _ + 2 * (((L *ᵥ u) e - bvec e) * (L *ᵥ (y - u)) e) + _
    ring
  rw [Finset.sum_congr rfl fun e _ ↦ hstep e, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  change _ + 2 * ((L *ᵥ u - bvec) ⬝ᵥ (L *ᵥ (y - u))) + _ = _
  rw [hinner, mul_zero, add_zero]

private lemma rowBlockUpdate_horth {n m b : ℕ} {M : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hM : Function.Injective (sylvesterMatrix b M).mulVec) (p : RowBlockIdx n m)
    (x y : SylvesterVarIdx n b m → ℝ)
    (hy : ∀ w : SylvesterVarIdx n b m, varRowBlock w ≠ p → y w = x w) :
    (sylvesterGramMatrix b M *ᵥ rowBlockUpdate b M p x - sylvesterNormalRhs b M) ⬝ᵥ
      (y - rowBlockUpdate b M p x) = 0 := by
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  by_cases hv : varRowBlock v = p
  · rw [Pi.sub_apply, rowBlockUpdate_normal_eq hM p x hv, sub_self, zero_mul]
  · rw [Pi.sub_apply y _ v, hy v hv, rowBlockUpdate_apply_of_ne b M x hv, sub_self, mul_zero]

/-- Variational characterization of `rowBlockUpdate`: holding all coordinates outside block `p`
fixed to `x`, `rowBlockUpdate b M p x` minimizes the global squared residual
`‖sylvesterMatrix b M *ᵥ y - sylvesterRhsVec b M‖²`, uniquely so. -/
theorem rowBlockUpdate_minimizes_residual {n m b : ℕ}
    {M : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hM : Function.Injective (sylvesterMatrix b M).mulVec)
    (p : RowBlockIdx n m) (x y : SylvesterVarIdx n b m → ℝ)
    (hy : ∀ w : SylvesterVarIdx n b m, varRowBlock w ≠ p → y w = x w) :
    (∑ e : SylvesterEqIdx n b m,
        ((sylvesterMatrix b M *ᵥ rowBlockUpdate b M p x) e - sylvesterRhsVec b M e) ^ 2) ≤
      ∑ e : SylvesterEqIdx n b m,
        ((sylvesterMatrix b M *ᵥ y) e - sylvesterRhsVec b M e) ^ 2 := by
  rw [residual_orth_split M _ y (rowBlockUpdate_horth hM p x y hy)]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Uniqueness of the `rowBlockUpdate` block minimizer on the global residual. -/
theorem rowBlockUpdate_unique_minimizer {n m b : ℕ}
    {M : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hM : Function.Injective (sylvesterMatrix b M).mulVec)
    (p : RowBlockIdx n m) (x y : SylvesterVarIdx n b m → ℝ)
    (hy : ∀ w : SylvesterVarIdx n b m, varRowBlock w ≠ p → y w = x w) :
    (∑ e : SylvesterEqIdx n b m,
        ((sylvesterMatrix b M *ᵥ y) e - sylvesterRhsVec b M e) ^ 2) =
      (∑ e : SylvesterEqIdx n b m,
        ((sylvesterMatrix b M *ᵥ rowBlockUpdate b M p x) e - sylvesterRhsVec b M e) ^ 2) ↔
      y = rowBlockUpdate b M p x := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  rw [residual_orth_split M _ y (rowBlockUpdate_horth hM p x y hy)] at heq
  have hsum0 :
      ∑ e : SylvesterEqIdx n b m,
        (sylvesterMatrix b M *ᵥ (y - rowBlockUpdate b M p x)) e ^ 2 = 0 := by linarith
  have hmul0 : sylvesterMatrix b M *ᵥ (y - rowBlockUpdate b M p x) = 0 := by
    ext e
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      hsum0 e (Finset.mem_univ e))
  exact sub_eq_zero.mp (hM (hmul0.trans (Matrix.mulVec_zero _).symm))

/-- Exact `\eqref{eq:update}` objective summed over all `j ≠ i` and all `(p', q') ∉ quadSuppSet`
for outer-row matrices `varVecToMatrices y`. -/
def rowBlockPaperObj {n m : ℕ} (b : ℕ) (M : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (i : Fin m) (y : SylvesterVarIdx n b m → ℝ) : ℝ :=
  ∑ j : Fin m, if j = i then 0 else
    ∑ p' : Fin n, ∑ q' : Fin n,
      if (p', q') ∈ quadSuppSet n b (sliceIndex b i.1) (sliceIndex b j.1) then 0 else
        (sylvesterPair (M i) (M j) (varVecToMatrices y i) (varVecToMatrices y j) p' q' -
          sylvesterRhs (M i) (M j) p' q') ^ 2

private lemma quadSuppSet_symm_slice {n b k₁ k₂ : ℕ} {p q : Fin n} :
    (p, q) ∈ quadSuppSet n b k₁ k₂ ↔ (p, q) ∈ quadSuppSet n b k₂ k₁ := by
  simp only [mem_quadSuppSet_iff]; tauto

private lemma quadSuppSet_symm_entry {n b k₁ k₂ : ℕ} {p q : Fin n} :
    (p, q) ∈ quadSuppSet n b k₁ k₂ ↔ (q, p) ∈ quadSuppSet n b k₁ k₂ := by
  simp only [mem_quadSuppSet_iff, natDist_comm]; tauto

private lemma sum_entry_eq_two_mul_lt {n b : ℕ} (k₁ k₂ : ℕ) (f : Fin n → Fin n → ℝ)
    (hdiag : ∀ p : Fin n, f p p = 0) (hsym : ∀ p q : Fin n, f q p = f p q) :
    (∑ p : Fin n, ∑ q : Fin n, if (p, q) ∈ quadSuppSet n b k₁ k₂ then 0 else f p q) =
      2 * ∑ p : Fin n, ∑ q : Fin n,
        if p < q ∧ (p, q) ∉ quadSuppSet n b k₁ k₂ then f p q else 0 := by
  have h1 : (∑ p : Fin n, ∑ q : Fin n, if (p, q) ∈ quadSuppSet n b k₁ k₂ then 0 else f p q) =
      (∑ p : Fin n, ∑ q : Fin n,
        if p < q ∧ (p, q) ∉ quadSuppSet n b k₁ k₂ then f p q else 0) +
      (∑ p : Fin n, ∑ q : Fin n,
        if q < p ∧ (p, q) ∉ quadSuppSet n b k₁ k₂ then f p q else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · by_cases hs : (p, q) ∈ quadSuppSet n b k₁ k₂ <;> simp [hpq, hpq.not_gt, hs]
    · by_cases hs : (p, p) ∈ quadSuppSet n b k₁ k₂ <;> simp [hdiag p, hs]
    · by_cases hs : (p, q) ∈ quadSuppSet n b k₁ k₂ <;> simp [hqp, hqp.not_gt, hs]
  have h2 : (∑ p : Fin n, ∑ q : Fin n,
        if q < p ∧ (p, q) ∉ quadSuppSet n b k₁ k₂ then f p q else 0) =
      ∑ p : Fin n, ∑ q : Fin n,
        if p < q ∧ (p, q) ∉ quadSuppSet n b k₁ k₂ then f p q else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hmem : (p, q) ∈ quadSuppSet n b k₁ k₂
    · have hmem' := quadSuppSet_symm_entry.mp hmem
      simp [hmem, hmem']
    · have hmem' : (q, p) ∉ quadSuppSet n b k₁ k₂ := fun h ↦ hmem (quadSuppSet_symm_entry.mpr h)
      by_cases hpq : p < q <;> simp [hpq, hmem, hmem', hsym q p]
  rw [h1, h2, two_mul]

private lemma sum_sylvesterEqIdx_eq {n m b : ℕ} (f : Fin m → Fin m → Fin n → Fin n → ℝ) :
    (∑ e : SylvesterEqIdx n b m, f e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2) =
      ∑ a : Fin m, ∑ c : Fin m, if a < c then
        ∑ p : Fin n, ∑ q : Fin n,
          if p < q ∧ (p, q) ∉ quadSuppSet n b (sliceIndex b a.1) (sliceIndex b c.1)
          then f a c p q else 0 else 0 := by
  classical
  let Q : Fin m × Fin m × Fin n × Fin n → Bool := fun u ↦
    decide (u.1 < u.2.1 ∧ u.2.2.1 < u.2.2.2 ∧
      (u.2.2.1, u.2.2.2) ∉ quadSuppSet n b (sliceIndex b u.1.1) (sliceIndex b u.2.1.1))
  have hsub : (∑ e : SylvesterEqIdx n b m, f e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2) =
      ∑ u ∈ Finset.univ.filter fun u ↦ Q u = true, f u.1 u.2.1 u.2.2.1 u.2.2.2 :=
    (Finset.sum_subtype (Finset.univ.filter fun u ↦ Q u = true)
      (fun _ ↦ by simp [Q]) fun u ↦ f u.1 u.2.1 u.2.2.1 u.2.2.2).symm
  rw [hsub, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Fintype.sum_prod_type]
  by_cases hac : a < c
  · simp only [hac, ↓reduceIte]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases h1 : p < q ∧ (p, q) ∉ quadSuppSet n b (sliceIndex b a.1) (sliceIndex b c.1)
    · simp only [Q, decide_eq_true_eq]
      rw [ite_eq_left ⟨hac, h1⟩, ite_eq_left h1]
    · simp only [Q, decide_eq_true_eq]
      rw [ite_eq_right fun h ↦ h1 h.2, ite_eq_right h1]
  · simp only [hac, ↓reduceIte]
    exact Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ by
      simp only [Q, decide_eq_true_eq]
      rw [ite_eq_right fun h ↦ hac h.1]

private lemma global_residual_split_slice {n m b : ℕ}
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ) (i : Fin m) (y : SylvesterVarIdx n b m → ℝ) :
    2 * (∑ e : SylvesterEqIdx n b m,
        ((sylvesterMatrix b M *ᵥ y) e - sylvesterRhsVec b M e) ^ 2) =
      rowBlockPaperObj b M i y +
        2 * ∑ e : SylvesterEqIdx n b m,
          if e.1.1 ≠ i ∧ e.1.2.1 ≠ i then
            ((sylvesterMatrix b M *ᵥ y) e - sylvesterRhsVec b M e) ^ 2 else 0 := by
  let term : Fin m → Fin m → Fin n → Fin n → ℝ := fun a c p q ↦
    (sylvesterPair (M a) (M c) (varVecToMatrices y a) (varVecToMatrices y c) p q -
      sylvesterRhs (M a) (M c) p q) ^ 2
  have hterm_val : ∀ e : SylvesterEqIdx n b m,
      ((sylvesterMatrix b M *ᵥ y) e - sylvesterRhsVec b M e) ^ 2 =
        term e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 := fun e ↦ by
    rw [sylvesterMatrix_mulVec_apply, sylvesterRhsVec_apply]
  have hterm_diag : ∀ a c p, term a c p p = 0 := fun a c p ↦ by
    dsimp only [term]; rw [sylvesterPair_diag, sylvesterRhs_diag]; ring
  have hterm_sym_pq : ∀ a c p q, term a c q p = term a c p q := fun a c p q ↦ by
    dsimp only [term]; rw [sylvesterPair_skew, sylvesterRhs_skew]; ring
  have hterm_sym_ac : ∀ a c p q, term c a p q = term a c p q := fun a c p q ↦ by
    dsimp only [term]
    rw [sylvesterPair_swap, sylvesterRhs_swap]
    simp only [Matrix.neg_apply]
    ring
  let S : Fin m → Fin m → ℝ := fun a c ↦
    ∑ p : Fin n, ∑ q : Fin n,
      if p < q ∧ (p, q) ∉ quadSuppSet n b (sliceIndex b a.1) (sliceIndex b c.1)
      then term a c p q else 0
  have hS_sym : ∀ a c, S c a = S a c := fun a c ↦ by
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hmem : (p, q) ∈ quadSuppSet n b (sliceIndex b a.1) (sliceIndex b c.1)
    · simp [hmem, quadSuppSet_symm_slice.mpr hmem]
    · have hmem' : (p, q) ∉ quadSuppSet n b (sliceIndex b c.1) (sliceIndex b a.1) :=
        fun h ↦ hmem (quadSuppSet_symm_slice.mp h)
      by_cases hpq : p < q <;> simp [hpq, hmem, hmem', hterm_sym_ac]
  have hpaper : rowBlockPaperObj b M i y = 2 * ∑ j : Fin m, if j = i then 0 else S i j := by
    rw [rowBlockPaperObj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hji
    · simp
    · exact sum_entry_eq_two_mul_lt _ _ (term i j) (hterm_diag i j) (hterm_sym_pq i j)
  have hsum_eq : (∑ e : SylvesterEqIdx n b m,
        ((sylvesterMatrix b M *ᵥ y) e - sylvesterRhsVec b M e) ^ 2) =
      ∑ a : Fin m, ∑ c : Fin m, if a < c then S a c else 0 := by
    simp_rw [hterm_val]; exact sum_sylvesterEqIdx_eq term
  have hother : (∑ e : SylvesterEqIdx n b m,
        if e.1.1 ≠ i ∧ e.1.2.1 ≠ i then
          ((sylvesterMatrix b M *ᵥ y) e - sylvesterRhsVec b M e) ^ 2 else 0) =
      ∑ a : Fin m, ∑ c : Fin m, if a < c ∧ a ≠ i ∧ c ≠ i then S a c else 0 := by
    simp_rw [hterm_val]
    rw [sum_sylvesterEqIdx_eq (fun a c p q ↦ if a ≠ i ∧ c ≠ i then term a c p q else 0)]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hcond : a < c ∧ a ≠ i ∧ c ≠ i
    · simp [hcond, S]
    · by_cases hac : a < c
      · simp [hac, show ¬ (a ≠ i ∧ c ≠ i) from fun h ↦ hcond ⟨hac, h⟩]
      · simp [hac]
  have hsplit_i : (∑ a : Fin m, ∑ c : Fin m, if a < c then S a c else 0) =
      (∑ j : Fin m, if j = i then 0 else S i j) +
        (∑ a : Fin m, ∑ c : Fin m, if a < c ∧ a ≠ i ∧ c ≠ i then S a c else 0) := by
    have hsplit_ac : ∀ a c : Fin m, (if a < c then S a c else 0) =
        (if a = i ∧ i < c then S i c else 0) + (if c = i ∧ a < i then S a i else 0) +
          (if a < c ∧ a ≠ i ∧ c ≠ i then S a c else 0) := fun a c ↦ by
      by_cases ha : a = i <;> by_cases hc : c = i <;> by_cases hac : a < c
      · subst ha hc; exact False.elim (lt_irrefl _ hac)
      · subst ha; simp [hc]
      · subst ha; simp [hc, hac]
      · subst ha; simp [hc, hac]
      · subst hc; simp [ha, hac]
      · subst hc; simp [ha, hac]
      · simp [ha, hc, hac]
      · simp [ha, hc, hac]
    simp_rw [hsplit_ac, Finset.sum_add_distrib]
    have ha_sum : (∑ a : Fin m, ∑ c : Fin m, if a = i ∧ i < c then S i c else 0) =
        ∑ c : Fin m, if i < c then S i c else 0 :=
      (Finset.sum_eq_single i (fun _ _ ha ↦ by simp [ha])
        (fun hi ↦ False.elim (hi (Finset.mem_univ i)))).trans (by simp)
    have hc_sum : (∑ a : Fin m, ∑ c : Fin m, if c = i ∧ a < i then S a i else 0) =
        ∑ a : Fin m, if a < i then S a i else 0 :=
      Finset.sum_congr rfl fun a _ ↦
        (Finset.sum_eq_single i (fun _ _ hc ↦ by simp [hc])
          (fun hi ↦ False.elim (hi (Finset.mem_univ i)))).trans (by simp)
    have hi_pair : (∑ j : Fin m, if j = i then 0 else S i j) =
        (∑ c : Fin m, if i < c then S i c else 0) +
          (∑ a : Fin m, if a < i then S a i else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, hij.ne', hij.not_gt]
      · simp
      · simp [hji, hji.ne, hji.not_gt, hS_sym]
    rw [ha_sum, hc_sum, hi_pair]
  rw [hsum_eq, hsplit_i, mul_add, hpaper, hother]

private lemma global_residual_non_i_const {n m b : ℕ}
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ) (p : RowBlockIdx n m)
    (x y : SylvesterVarIdx n b m → ℝ)
    (hy : ∀ w : SylvesterVarIdx n b m, varRowBlock w ≠ p → y w = x w) :
    (∑ e : SylvesterEqIdx n b m,
      if e.1.1 ≠ (ofLex p).1 ∧ e.1.2.1 ≠ (ofLex p).1 then
        ((sylvesterMatrix b M *ᵥ y) e - sylvesterRhsVec b M e) ^ 2 else 0) =
    ∑ e : SylvesterEqIdx n b m,
      if e.1.1 ≠ (ofLex p).1 ∧ e.1.2.1 ≠ (ofLex p).1 then
        ((sylvesterMatrix b M *ᵥ x) e - sylvesterRhsVec b M e) ^ 2 else 0 := by
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs with he
  · have hmul : (sylvesterMatrix b M *ᵥ y) e = (sylvesterMatrix b M *ᵥ x) e := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : varRowBlock v = p
      · have hv1 : v.1.1 = (ofLex p).1 := by rw [← hv]; rfl
        have h0 : sylvesterMatrix b M e v = 0 := by
          simp [sylvesterMatrix_apply, hv1, he.1.symm, he.2.symm]
        rw [h0, zero_mul, zero_mul]
      · rw [hy v hv]
    rw [hmul]
  · rfl

/-- Variational characterization of `rowBlockUpdate` on the paper's exact objective
`rowBlockPaperObj` (`\eqref{eq:update}`): holding all coordinates outside block `p` fixed to `x`,
`rowBlockUpdate b M p x` minimizes `rowBlockPaperObj b M (ofLex p).1`. -/
theorem rowBlockUpdate_minimizes_paperObj {n m b : ℕ}
    {M : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hM : Function.Injective (sylvesterMatrix b M).mulVec)
    (p : RowBlockIdx n m) (x y : SylvesterVarIdx n b m → ℝ)
    (hy : ∀ w : SylvesterVarIdx n b m, varRowBlock w ≠ p → y w = x w) :
    rowBlockPaperObj b M (ofLex p).1 (rowBlockUpdate b M p x) ≤
      rowBlockPaperObj b M (ofLex p).1 y := by
  have hu : ∀ w : SylvesterVarIdx n b m, varRowBlock w ≠ p → rowBlockUpdate b M p x w = x w :=
    fun w hw ↦ rowBlockUpdate_apply_of_ne b M x hw
  have hle := mul_le_mul_of_nonneg_left
    (rowBlockUpdate_minimizes_residual hM p x y hy) (by positivity : (0 : ℝ) ≤ 2)
  rw [global_residual_split_slice M (ofLex p).1 (rowBlockUpdate b M p x),
    global_residual_split_slice M (ofLex p).1 y,
    global_residual_non_i_const M p x (rowBlockUpdate b M p x) hu,
    global_residual_non_i_const M p x y hy] at hle
  linarith

end RowBlockUpdate

end Papers.arxiv_2102_09661
