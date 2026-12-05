module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilchand Mahto, Jagmohan Tanti, "Invariant
   bilinear forms under the rigid motions of a regular polygon", arXiv:2103.01517 (v1),
   https://arxiv.org/abs/2103.01517. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2103_01517.Defs
public import Papers.arxiv_2103_01517.ExplicitIrreps
public import Papers.arxiv_2103_01517.Irreps
public import TauCeti.RepresentationTheory.InvariantForm
public import TauCeti.RepresentationTheory.Pi.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Invariant Bilinear Forms of Complex Representations of `DihedralGroup m`

Characterizes the space of invariant bilinear forms `Ξ_G` (and its matrix realization `Ξ'_G`) for
every finite-dimensional complex representation of `DihedralGroup m` (`m ≥ 1`), proves the internal
block-direct-sum decomposition, characterizes non-degeneracy, and computes the dimensions of the
full, symmetric, and alternating (skew-symmetric) invariant form spaces (`arXiv:2103.01517v1`)
under standard Lean axioms.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2103.01517v1`):
- Section 1 & Section 6: Theorem 1.2 (``), Theorem 1.3 (``),
  and Subsection 6.1 (degenerate invariant spaces).
- Section 4: Remark 4.1, Note 4.1, Lemmas 4.1–4.4 (``, ``,
  ``, ``), and Remark 4.2.
- Section 5: Theorem 5.1 (``), Corollary 5.1, and Corollary 5.2.

## Formalization Notes

None in the results formalized in this module.
-/

public section

namespace Papers.arxiv_2103_01517

open LinearMap (BilinForm)
open Matrix DirectSum
open scoped Kronecker

section OrthogonalityAndBlocks

private theorem irrepDeg_pos {m : ℕ} (i : IrrepIdx m) : 0 < irrepDeg i := by
  cases i <;> simp

private theorem repMatrix_modelRep_eq_blockDiagonal' {m : ℕ} (hm : 1 ≤ m) (k : IrrepIdx m → ℕ)
    (g : DihedralGroup m) :
    repMatrix (modelRep m hm k) (modelBasis m k) g =
      Matrix.blockDiagonal' fun i ↦
        (1 : Matrix (Fin (k i)) (Fin (k i)) ℂ) ⊗ₖ irrepMat i g := by
  ext ⟨i, a, u⟩ ⟨j, b, v⟩
  rw [repMatrix_modelRep_apply, Matrix.blockDiagonal'_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceDIte, cast_eq, Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs <;> simp
  · simp [hij]

/-- The matrix representation of `modelRep m hm k` in `modelBasis m k` is orthogonal:
`C(g)ᵀ * C(g) = 1`. -/
theorem repMatrix_modelRep_transpose_mul_self {m : ℕ} (hm : 1 ≤ m) (k : IrrepIdx m → ℕ)
    (g : DihedralGroup m) :
    (repMatrix (modelRep m hm k) (modelBasis m k) g)ᵀ *
      repMatrix (modelRep m hm k) (modelBasis m k) g = 1 := by
  rw [repMatrix_modelRep_eq_blockDiagonal', Matrix.blockDiagonal'_transpose,
    ← Matrix.blockDiagonal'_mul]
  convert Matrix.blockDiagonal'_one using 1; congr 1; funext i
  rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, irrepMat_transpose_mul_self, Matrix.one_kronecker_one]; rfl

/-- The matrix representation of `modelRep m hm k` in `modelBasis m k` satisfies
`C(g) * C(g)ᵀ = 1`. -/
theorem repMatrix_modelRep_mul_transpose_self {m : ℕ} (hm : 1 ≤ m) (k : IrrepIdx m → ℕ)
    (g : DihedralGroup m) :
    repMatrix (modelRep m hm k) (modelBasis m k) g *
      (repMatrix (modelRep m hm k) (modelBasis m k) g)ᵀ = 1 := by
  rw [repMatrix_modelRep_eq_blockDiagonal', Matrix.blockDiagonal'_transpose,
    ← Matrix.blockDiagonal'_mul]
  convert Matrix.blockDiagonal'_one using 1; congr 1; funext i
  rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, irrepMat_mul_transpose_self hm, Matrix.one_kronecker_one]; rfl

/-- Because `repMatrix (modelRep m hm k) (modelBasis m k) g` is orthogonal, invariance
`C(g)ᵀ * X * C(g) = X` is equivalent to commutation `X * C(g) = C(g) * X`. -/
theorem mem_invariantMatrixSpace_modelRep_iff_comm {m : ℕ} (hm : 1 ≤ m) (k : IrrepIdx m → ℕ)
    {X : Matrix (BlockIdx m k) (BlockIdx m k) ℂ} :
    X ∈ invariantMatrixSpace (modelRep m hm k) (modelBasis m k) ↔
      ∀ g : DihedralGroup m,
        X * repMatrix (modelRep m hm k) (modelBasis m k) g =
          repMatrix (modelRep m hm k) (modelBasis m k) g * X := by
  rw [mem_invariantMatrixSpace_iff]
  refine ⟨fun hX g ↦ ?_, fun hcomm g ↦ ?_⟩
  · have hmul := congrArg (repMatrix (modelRep m hm k) (modelBasis m k) g * ·) (hX g)
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, repMatrix_modelRep_mul_transpose_self hm k g,
      Matrix.one_mul] at hmul
  · rw [Matrix.mul_assoc, hcomm g, ← Matrix.mul_assoc,
      repMatrix_modelRep_transpose_mul_self hm k g, Matrix.one_mul]

/-- The block-diagonal matrix on `BlockIdx m k` whose `(i, i)`-th diagonal block is
`A i ⊗ₖ I_{irrepDeg i}` and whose off-diagonal `(i, j)`-th blocks (`i ≠ j`) vanish. -/
noncomputable def modelBlockMatrix (m : ℕ) (k : IrrepIdx m → ℕ)
    (A : ∀ i : IrrepIdx m, Matrix (Fin (k i)) (Fin (k i)) ℂ) :
    Matrix (BlockIdx m k) (BlockIdx m k) ℂ :=
  Matrix.blockDiagonal' fun i ↦
    A i ⊗ₖ (1 : Matrix (Fin (irrepDeg i)) (Fin (irrepDeg i)) ℂ)

/-- Entrywise formula for `modelBlockMatrix`. -/
theorem modelBlockMatrix_apply (m : ℕ) (k : IrrepIdx m → ℕ)
    (A : ∀ i : IrrepIdx m, Matrix (Fin (k i)) (Fin (k i)) ℂ) (p q : BlockIdx m k) :
    modelBlockMatrix m k A p q =
      if h : p.1 = q.1 then
        if p.2.2 = h ▸ q.2.2 then A p.1 p.2.1 (h ▸ q.2.1) else 0
      else 0 := by
  rcases p with ⟨i, a, u⟩; rcases q with ⟨j, b, v⟩
  rw [modelBlockMatrix, Matrix.blockDiagonal'_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceDIte, cast_eq, Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs <;> simp
  · simp [hij]

@[simp]
theorem modelBlockMatrix_apply_same (m : ℕ) (k : IrrepIdx m → ℕ)
    (A : ∀ i : IrrepIdx m, Matrix (Fin (k i)) (Fin (k i)) ℂ)
    (i : IrrepIdx m) (a b : Fin (k i)) (u v : Fin (irrepDeg i)) :
    modelBlockMatrix m k A ⟨i, a, u⟩ ⟨i, b, v⟩ = if u = v then A i a b else 0 := by
  simp [modelBlockMatrix_apply]

theorem modelBlockMatrix_apply_ne (m : ℕ) (k : IrrepIdx m → ℕ)
    (A : ∀ i : IrrepIdx m, Matrix (Fin (k i)) (Fin (k i)) ℂ)
    {p q : BlockIdx m k} (h : p.1 ≠ q.1) : modelBlockMatrix m k A p q = 0 := by
  simp [modelBlockMatrix_apply, h]

theorem modelBlockMatrix_injective (m : ℕ) (k : IrrepIdx m → ℕ) :
    Function.Injective (modelBlockMatrix m k) := fun _ _ hAB ↦ by
  funext i a b
  simpa using congrFun (congrFun hAB ⟨i, a, ⟨0, irrepDeg_pos i⟩⟩) ⟨i, b, ⟨0, irrepDeg_pos i⟩⟩

theorem modelBlockMatrix_transpose (m : ℕ) (k : IrrepIdx m → ℕ)
    (A : ∀ i : IrrepIdx m, Matrix (Fin (k i)) (Fin (k i)) ℂ) :
    (modelBlockMatrix m k A)ᵀ = modelBlockMatrix m k fun i ↦ (A i)ᵀ := by
  rw [modelBlockMatrix, modelBlockMatrix, Matrix.blockDiagonal'_transpose]
  congr 1; funext i; rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one]

private theorem submatrix_eq_zero_of_intertwining_ne {m : ℕ} (hm : 1 ≤ m) {i j : IrrepIdx m}
    (hij : i ≠ j) (B : Matrix (Fin (irrepDeg i)) (Fin (irrepDeg j)) ℂ)
    (hcomm : ∀ g : DihedralGroup m, B * irrepMat j g = irrepMat i g * B) : B = 0 := by
  by_contra hB
  let f : (Fin (irrepDeg j) → ℂ) →ₗ[ℂ] (Fin (irrepDeg i) → ℂ) := Matrix.toLin' B
  have hf : ∀ g v, f (irrepRep m hm j g v) = irrepRep m hm i g (f v) := fun g v ↦ by
    simp only [f, irrepRep_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hcomm g]
  have hf_ne : f ≠ 0 := fun h0 ↦ hB (Matrix.toLin'.injective (by simpa [f] using h0))
  let K : Subrepresentation (irrepRep m hm j) :=
    ⟨LinearMap.ker f, fun g {v} hv ↦ by rw [LinearMap.mem_ker] at hv ⊢; rw [hf g v, hv, map_zero]⟩
  let R : Subrepresentation (irrepRep m hm i) :=
    ⟨LinearMap.range f, fun g {w} ⟨v, hv⟩ ↦ ⟨irrepRep m hm j g v, hv ▸ hf g v⟩⟩
  have hK : LinearMap.ker f = ⊥ :=
    (irrepRep_isIrreducible hm j).eq_bot_or_eq_top K |>.elim
      (congrArg Subrepresentation.toSubmodule) fun h ↦
        (hf_ne (LinearMap.ext fun v ↦ by
          have hv : v ∈ K.toSubmodule := by rw [h]; trivial
          exact hv)).elim
  have hR : LinearMap.range f = ⊤ :=
    (irrepRep_isIrreducible hm i).eq_bot_or_eq_top R |>.elim
      (fun h ↦ (hf_ne (LinearMap.ext fun v ↦ by
        have hv : f v ∈ R.toSubmodule := ⟨v, rfl⟩; rw [h] at hv; exact hv)).elim)
      (congrArg Subrepresentation.toSubmodule)
  exact (irrepRep_pairwise_not_equiv hm hij.symm).false
    { toLinearEquiv := LinearEquiv.ofBijective f
        ⟨LinearMap.ker_eq_bot.mp hK, LinearMap.range_eq_top.mp hR⟩
      isIntertwining' := fun g ↦ LinearMap.ext fun v ↦ hf g v }

private theorem submatrix_eq_diag_of_comm_degTwo {m : ℕ} (t : Fin ((m - 1) / 2))
    (B : Matrix (Fin 2) (Fin 2) ℂ)
    (hcomm : ∀ g : DihedralGroup m, B * degTwoMat t g = degTwoMat t g * B) (u v : Fin 2) :
    B u v = if u = v then B 0 0 else 0 := by
  have hsr : B * reflMat = reflMat * B := by simpa [degTwoMat_sr] using hcomm (.sr 0)
  have hm3 : 3 ≤ m := by have := t.isLt; omega
  have h1val : (1 : ZMod m).val = 1 := by have : Fact (1 < m) := ⟨by omega⟩; exact ZMod.val_one m
  have hr : B * rotMat (degTwoAngle m t) = rotMat (degTwoAngle m t) * B := by
    simpa [degTwoMat_r, h1val] using hcomm (.r 1)
  have h01 : B 0 1 = 0 := by
    have h := congrFun (congrFun hsr 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, reflMat_apply_zero_zero,
      reflMat_apply_zero_one, reflMat_apply_one_one] at h
    exact (mul_eq_zero.mp (show (2 : ℂ) * B 0 1 = 0 by linear_combination -h)).resolve_left
      (by norm_num)
  have h10 : B 1 0 = 0 := by
    have h := congrFun (congrFun hsr 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, reflMat_apply_zero_zero,
      reflMat_apply_one_zero, reflMat_apply_one_one] at h
    exact (mul_eq_zero.mp (show (2 : ℂ) * B 1 0 = 0 by linear_combination h)).resolve_left
      (by norm_num)
  have hdiag : B 0 0 = B 1 1 := by
    have h := congrFun (congrFun hr 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, rotMat_apply_zero_zero,
      rotMat_apply_zero_one, rotMat_apply_one_one, h01] at h
    have hsin : (Real.sin (degTwoAngle m t) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sin_degTwoAngle_pos t).ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (Real.sin (degTwoAngle m t) : ℂ) *
      (B 0 0 - B 1 1) = 0 by linear_combination -h)).resolve_left hsin)
  fin_cases u <;> fin_cases v <;> simp [h01, h10, hdiag]

private theorem submatrix_eq_diag_of_comm {m : ℕ} {i : IrrepIdx m}
    (B : Matrix (Fin (irrepDeg i)) (Fin (irrepDeg i)) ℂ)
    (hcomm : ∀ g : DihedralGroup m, B * irrepMat i g = irrepMat i g * B)
    (u v : Fin (irrepDeg i)) :
    B u v = if u = v then B ⟨0, irrepDeg_pos i⟩ ⟨0, irrepDeg_pos i⟩ else 0 := by
  cases i with
  | degOne _ => fin_cases u; fin_cases v; rfl
  | degTwo t =>
    refine submatrix_eq_diag_of_comm_degTwo t B (fun g ↦ ?_) u v
    ext a b; have hg := congrFun (congrFun (hcomm g) a) b
    change ∑ x : Fin 2, B a x * irrepMat (.degTwo t) g x b =
      ∑ x : Fin 2, irrepMat (.degTwo t) g a x * B x b at hg
    change ∑ x : Fin 2, B a x * degTwoMat t g x b =
      ∑ x : Fin 2, degTwoMat t g a x * B x b
    simpa [irrepMat_degTwo] using hg

/-- Explicit Schur block characterization of `Ξ'_G` on `modelRep m hm k`: `X` is invariant iff it
is block-diagonal with `(i, i)`-th block `A i ⊗ₖ I_{irrepDeg i}` for some family `A`. -/
theorem mem_invariantMatrixSpace_modelRep_iff_exists_blocks {m : ℕ} (hm : 1 ≤ m)
    (k : IrrepIdx m → ℕ) {X : Matrix (BlockIdx m k) (BlockIdx m k) ℂ} :
    X ∈ invariantMatrixSpace (modelRep m hm k) (modelBasis m k) ↔
      ∃ A : ∀ i : IrrepIdx m, Matrix (Fin (k i)) (Fin (k i)) ℂ,
        X = modelBlockMatrix m k A := by
  rw [mem_invariantMatrixSpace_modelRep_iff_comm]
  constructor
  · intro hcomm
    have hsub : ∀ (i j : IrrepIdx m) (a : Fin (k i)) (b : Fin (k j)) (g : DihedralGroup m),
        (Matrix.of fun u v ↦ X ⟨i, a, u⟩ ⟨j, b, v⟩) * irrepMat j g =
          irrepMat i g * (Matrix.of fun u v ↦ X ⟨i, a, u⟩ ⟨j, b, v⟩) := fun i j a b g ↦ by
      ext u v; have h := congrFun (congrFun (hcomm g) ⟨i, a, u⟩) ⟨j, b, v⟩
      simp only [Matrix.mul_apply, Matrix.of_apply] at h ⊢
      have hlhs : ∑ r : BlockIdx m k,
          X ⟨i, a, u⟩ r * repMatrix (modelRep m hm k) (modelBasis m k) g r ⟨j, b, v⟩ =
          ∑ w : Fin (irrepDeg j), X ⟨i, a, u⟩ ⟨j, b, w⟩ * irrepMat j g w v := by
        rw [Fintype.sum_sigma, Finset.sum_eq_single j (fun _ _ hj ↦ Finset.sum_eq_zero fun _ _ ↦
          by simp [repMatrix_modelRep_apply, hj]) (by simp), Fintype.sum_prod_type,
          Finset.sum_eq_single b (fun _ _ hb ↦ Finset.sum_eq_zero fun _ _ ↦
          by simp [repMatrix_modelRep_apply, hb]) (by simp)]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [repMatrix_modelRep_apply]
      have hrhs : ∑ r : BlockIdx m k,
          repMatrix (modelRep m hm k) (modelBasis m k) g ⟨i, a, u⟩ r * X r ⟨j, b, v⟩ =
          ∑ w : Fin (irrepDeg i), irrepMat i g u w * X ⟨i, a, w⟩ ⟨j, b, v⟩ := by
        rw [Fintype.sum_sigma, Finset.sum_eq_single i (fun _ _ hi ↦ Finset.sum_eq_zero fun _ _ ↦
          by simp [repMatrix_modelRep_apply, Ne.symm hi]) (by simp), Fintype.sum_prod_type,
          Finset.sum_eq_single a (fun _ _ ha ↦ Finset.sum_eq_zero fun _ _ ↦
          by simp [repMatrix_modelRep_apply, Ne.symm ha]) (by simp)]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [repMatrix_modelRep_apply]
      rwa [hlhs, hrhs] at h
    refine ⟨fun i ↦ Matrix.of fun a b ↦
      X ⟨i, a, ⟨0, irrepDeg_pos i⟩⟩ ⟨i, b, ⟨0, irrepDeg_pos i⟩⟩, ?_⟩
    ext ⟨i, a, u⟩ ⟨j, b, v⟩
    by_cases hij : i = j
    · subst hij
      rw [modelBlockMatrix_apply_same]
      simpa using submatrix_eq_diag_of_comm
        (Matrix.of fun u v ↦ X ⟨i, a, u⟩ ⟨i, b, v⟩) (hsub i i a b) u v
    · have h0 := submatrix_eq_zero_of_intertwining_ne hm hij
        (Matrix.of fun u v ↦ X ⟨i, a, u⟩ ⟨j, b, v⟩) (hsub i j a b)
      rw [modelBlockMatrix_apply_ne m k _ (p := ⟨i, a, u⟩) (q := ⟨j, b, v⟩) hij]
      exact congrFun (congrFun h0 u) v
  · rintro ⟨A, rfl⟩ g
    rw [modelBlockMatrix, repMatrix_modelRep_eq_blockDiagonal' hm k g,
      ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    congr 1; funext i
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

/-- Canonical linear equivalence identifying the space of `k i × k i` block parameter families
with `invariantMatrixSpace (modelRep m hm k) (modelBasis m k)`. -/
noncomputable def modelInvariantMatrixEquiv {m : ℕ} (hm : 1 ≤ m) (k : IrrepIdx m → ℕ) :
    (∀ i : IrrepIdx m, Matrix (Fin (k i)) (Fin (k i)) ℂ) ≃ₗ[ℂ]
      invariantMatrixSpace (modelRep m hm k) (modelBasis m k) where
  toFun A :=
    ⟨modelBlockMatrix m k A,
      (mem_invariantMatrixSpace_modelRep_iff_exists_blocks hm k).mpr ⟨A, rfl⟩⟩
  invFun X i := Matrix.of fun a b ↦ X.1 ⟨i, a, ⟨0, irrepDeg_pos i⟩⟩ ⟨i, b, ⟨0, irrepDeg_pos i⟩⟩
  left_inv A := by funext i; ext a b; simp
  right_inv X := Subtype.ext <| by
    dsimp only
    obtain ⟨A, hA⟩ := (mem_invariantMatrixSpace_modelRep_iff_exists_blocks hm k).mp X.2
    rw [hA]; congr 1; funext i; ext a b; simp
  map_add' A B := Subtype.ext <| by
    ext ⟨i, a, u⟩ ⟨j, b, v⟩
    by_cases h : i = j
    · subst h; by_cases huv : u = v <;> simp [modelBlockMatrix_apply_same, huv]
    · simp [modelBlockMatrix_apply, h]
  map_smul' c A := Subtype.ext <| by
    ext ⟨i, a, u⟩ ⟨j, b, v⟩
    by_cases h : i = j
    · subst h; by_cases huv : u = v <;> simp [modelBlockMatrix_apply_same, huv]
    · simp [modelBlockMatrix_apply, h]

@[simp]
theorem coe_modelInvariantMatrixEquiv_apply {m : ℕ} (hm : 1 ≤ m) (k : IrrepIdx m → ℕ)
    (A : ∀ i : IrrepIdx m, Matrix (Fin (k i)) (Fin (k i)) ℂ) :
    (modelInvariantMatrixEquiv hm k A : Matrix (BlockIdx m k) (BlockIdx m k) ℂ) =
      modelBlockMatrix m k A := by rfl

/-- The `(i, i)`-th diagonal block submatrix `X^{ii}_{d_i k_i}` of a matrix `X`. -/
def diagBlock {m : ℕ} {k : IrrepIdx m → ℕ} (X : Matrix (BlockIdx m k) (BlockIdx m k) ℂ)
    (i : IrrepIdx m) :
    Matrix (Fin (k i) × Fin (irrepDeg i)) (Fin (k i) × Fin (irrepDeg i)) ℂ :=
  fun p q ↦ X ⟨i, p⟩ ⟨i, q⟩

@[simp]
theorem diagBlock_apply {m : ℕ} {k : IrrepIdx m → ℕ} (X : Matrix (BlockIdx m k) (BlockIdx m k) ℂ)
    (i : IrrepIdx m) (p q : Fin (k i) × Fin (irrepDeg i)) :
    diagBlock X i p q = X ⟨i, p⟩ ⟨i, q⟩ := by rfl

/-- Standard ordered basis of the `i`-th isotypic component `Fin (k i) → Fin (irrepDeg i) → ℂ`. -/
noncomputable def isotypicBasis (m : ℕ) (k : IrrepIdx m → ℕ) (i : IrrepIdx m) :
    Module.Basis (Fin (k i) × Fin (irrepDeg i)) ℂ (Fin (k i) → Fin (irrepDeg i) → ℂ) :=
  Module.Basis.ofEquivFun
    ⟨⟨⟨fun f p ↦ f p.1 p.2, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      fun g a u ↦ g (a, u), fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem repMatrix_isotypic_eq_diagBlock {m : ℕ} (hm : 1 ≤ m) (k : IrrepIdx m → ℕ)
    (i : IrrepIdx m) (g : DihedralGroup m) :
    repMatrix (Representation.pi fun _ : Fin (k i) ↦ irrepRep m hm i) (isotypicBasis m k i) g =
      diagBlock (repMatrix (modelRep m hm k) (modelBasis m k) g) i := by
  ext ⟨a, u⟩ ⟨b, v⟩
  rw [repMatrix_def, LinearMap.toMatrix_apply, diagBlock_apply, repMatrix_modelRep_apply]
  have hbasis : isotypicBasis m k i (b, v) = Pi.single b (Pi.single v (1 : ℂ)) := by
    funext c w
    change (isotypicBasis m k i).repr (isotypicBasis m k i (b, v)) (c, w) = _
    rw [Module.Basis.repr_self]
    by_cases hcb : c = b <;> by_cases hwv : w = v <;> simp_all
  change ((Representation.pi fun _ : Fin (k i) ↦ irrepRep m hm i) g
      (isotypicBasis m k i (b, v))) a u = _
  rw [hbasis, Representation.pi_apply]; simp only [↓reduceDIte]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, Pi.single_eq_same, irrepRep_apply, Matrix.mulVec, dotProduct,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
  · simp [hab]

private theorem eq_blockDiagonal'_diagBlock {m : ℕ} {k : IrrepIdx m → ℕ}
    {M : Matrix (BlockIdx m k) (BlockIdx m k) ℂ}
    (hblock : ∀ p q : BlockIdx m k, p.1 ≠ q.1 → M p q = 0) :
    M = Matrix.blockDiagonal' (diagBlock M) := by
  ext ⟨i, p⟩ ⟨j, q⟩; rw [Matrix.blockDiagonal'_apply]
  by_cases h : i = j
  · subst h; simp [diagBlock]
  · simp [h, hblock ⟨i, p⟩ ⟨j, q⟩ h]

/-- Blockwise invariance criterion: a block-diagonal matrix `X` lies in the invariant matrix space
of `modelRep m hm k` iff each diagonal block `diagBlock X i` is invariant under `k_i · ρ_i`. -/
theorem note4_1 {m : ℕ} (hm : 1 ≤ m) (k : IrrepIdx m → ℕ)
    {X : Matrix (BlockIdx m k) (BlockIdx m k) ℂ}
    (hblock : ∀ p q : BlockIdx m k, p.1 ≠ q.1 → X p q = 0) :
    X ∈ invariantMatrixSpace (modelRep m hm k) (modelBasis m k) ↔
      ∀ i : IrrepIdx m,
        diagBlock X i ∈ invariantMatrixSpace
          (Representation.pi fun _ : Fin (k i) ↦ irrepRep m hm i) (isotypicBasis m k i) := by
  have hXeq := eq_blockDiagonal'_diagBlock hblock
  have hCdiag : ∀ g : DihedralGroup m,
      repMatrix (modelRep m hm k) (modelBasis m k) g =
        Matrix.blockDiagonal' (diagBlock (repMatrix (modelRep m hm k) (modelBasis m k) g)) :=
    fun g ↦ eq_blockDiagonal'_diagBlock fun p q hpq ↦ by simp [repMatrix_modelRep_apply, hpq]
  simp only [mem_invariantMatrixSpace_iff, repMatrix_isotypic_eq_diagBlock]
  refine ⟨fun hX i g ↦ ?_, fun hdiag g ↦ ?_⟩
  · have hg := hX g
    rw [hCdiag g, hXeq, Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul,
      ← Matrix.blockDiagonal'_mul] at hg
    ext p q; simpa [Matrix.blockDiagonal'_apply] using congrFun (congrFun hg ⟨i, p⟩) ⟨i, q⟩
  · rw [hCdiag g, hXeq, Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul,
      ← Matrix.blockDiagonal'_mul]
    congr 1; funext i; exact hdiag i g

end OrthogonalityAndBlocks

section DirectSumDecomposition

/-- The `i`-th block subspace `W_{(G, k_i ρ_i)}` of `invariantMatrixSpace (modelRep m hm k)
(modelBasis m k)`, consisting of invariant matrices supported strictly on the `(i, i)`-th block. -/
noncomputable def blockSubspace {m : ℕ} (hm : 1 ≤ m) (k : IrrepIdx m → ℕ) (i : IrrepIdx m) :
    Submodule ℂ (invariantMatrixSpace (modelRep m hm k) (modelBasis m k)) where
  carrier := {X | ∀ p q : BlockIdx m k, (p.1 ≠ i ∨ q.1 ≠ i) → X.1 p q = 0}
  add_mem' hX hY p q h := by rw [Submodule.coe_add, Matrix.add_apply, hX p q h, hY p q h, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c _ hX p q h := by rw [Submodule.coe_smul, Matrix.smul_apply, hX p q h, smul_zero]

@[simp]
theorem mem_blockSubspace_iff {m : ℕ} (hm : 1 ≤ m) (k : IrrepIdx m → ℕ) (i : IrrepIdx m)
    {X : invariantMatrixSpace (modelRep m hm k) (modelBasis m k)} :
    X ∈ blockSubspace hm k i ↔ ∀ p q : BlockIdx m k, (p.1 ≠ i ∨ q.1 ≠ i) → X.1 p q = 0 := by rfl

private noncomputable def singleBlock {m : ℕ} (hm : 1 ≤ m) (k : IrrepIdx m → ℕ) (i : IrrepIdx m)
    (M : Matrix (Fin (k i)) (Fin (k i)) ℂ) : blockSubspace hm k i :=
  ⟨modelInvariantMatrixEquiv hm k (fun j ↦ if h : j = i then h ▸ M else 0), by
    intro ⟨r, a, u⟩ ⟨s, b, v⟩ hrs; rw [coe_modelInvariantMatrixEquiv_apply]
    by_cases heq : r = s
    · subst heq; simp [modelBlockMatrix_apply_same, hrs.elim id id]
    · simp [modelBlockMatrix_apply, heq]⟩

/-- Internal direct-sum decomposition of `invariantMatrixSpace (modelRep m hm k) (modelBasis m k)`
into its isotypic block subspaces `blockSubspace hm k i`. -/
theorem isInternal_blockSubspace {m : ℕ} (hm : 1 ≤ m) (k : IrrepIdx m → ℕ) :
    DirectSum.IsInternal (blockSubspace hm k) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]; intro i; rw [Submodule.disjoint_def]; intro X hXi hXrest
    let offI : Submodule ℂ (invariantMatrixSpace (modelRep m hm k) (modelBasis m k)) :=
      { carrier := {Y | ∀ p q : BlockIdx m k, p.1 = i → q.1 = i → Y.1 p q = 0}
        add_mem' := fun h₁ h₂ p q hp hq ↦ by
          rw [Submodule.coe_add, Matrix.add_apply, h₁ p q hp hq, h₂ p q hp hq, add_zero]
        zero_mem' := fun _ _ _ _ ↦ rfl
        smul_mem' := fun c _ h p q hp hq ↦ by
          rw [Submodule.coe_smul, Matrix.smul_apply, h p q hp hq, smul_zero] }
    have hle : (⨆ j ≠ i, blockSubspace hm k j) ≤ offI :=
      iSup₂_le fun j hji Y hYj p q hp _ ↦ hYj p q (Or.inl (hp ▸ hji.symm))
    apply Subtype.ext; ext p q
    by_cases hp : p.1 = i
    · by_cases hq : q.1 = i
      · exact hle hXrest p q hp hq
      · exact hXi p q (Or.inr hq)
    · exact hXi p q (Or.inl hp)
  · rw [eq_top_iff]; intro X _
    obtain ⟨A, hA⟩ := (mem_invariantMatrixSpace_modelRep_iff_exists_blocks hm k).mp X.2
    have hsum : X = ∑ i : IrrepIdx m, (singleBlock hm k i (A i)).1 := by
      apply Subtype.ext; rw [Submodule.coe_sum]; ext ⟨r, a, u⟩ ⟨s, b, v⟩
      rw [Matrix.sum_apply, Finset.sum_eq_single r
        (fun j _ hjr ↦ (singleBlock hm k j (A j)).2 ⟨r, a, u⟩ ⟨s, b, v⟩ (Or.inl (Ne.symm hjr)))
        (by simp), hA]
      change modelBlockMatrix m k A ⟨r, a, u⟩ ⟨s, b, v⟩ =
        modelBlockMatrix m k (fun j ↦ if h : j = r then h ▸ A r else 0) ⟨r, a, u⟩ ⟨s, b, v⟩
      by_cases hrs : r = s
      · subst hrs; simp
      · simp [modelBlockMatrix_apply, hrs]
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i (singleBlock hm k i (A i)).2

/-- Canonical linear equivalence `blockSubspace hm k i ≃ₗ[ℂ] Matrix (Fin (k i)) (Fin (k i)) ℂ`. -/
noncomputable def blockSubspaceEquiv {m : ℕ} (hm : 1 ≤ m) (k : IrrepIdx m → ℕ) (i : IrrepIdx m) :
    blockSubspace hm k i ≃ₗ[ℂ] Matrix (Fin (k i)) (Fin (k i)) ℂ where
  toFun X := Matrix.of fun a b ↦ X.1.1 ⟨i, a, ⟨0, irrepDeg_pos i⟩⟩ ⟨i, b, ⟨0, irrepDeg_pos i⟩⟩
  invFun M := singleBlock hm k i M
  left_inv X := Subtype.ext <| Subtype.ext <| by
    obtain ⟨A, hA⟩ := (mem_invariantMatrixSpace_modelRep_iff_exists_blocks hm k).mp X.1.2
    ext ⟨j, a, u⟩ ⟨l, b, v⟩
    change modelBlockMatrix m k (fun r ↦ if h : r = i then h ▸ Matrix.of fun a b ↦
      X.1.1 ⟨i, a, ⟨0, irrepDeg_pos i⟩⟩ ⟨i, b, ⟨0, irrepDeg_pos i⟩⟩ else 0)
      ⟨j, a, u⟩ ⟨l, b, v⟩ = X.1.1 ⟨j, a, u⟩ ⟨l, b, v⟩
    by_cases hjl : j = l
    · subst hjl; rw [modelBlockMatrix_apply_same]
      by_cases hji : j = i
      · subst hji; simp [hA]
      · simp [hji, X.2 ⟨j, a, u⟩ ⟨j, b, v⟩ (Or.inl hji)]
    · simp [modelBlockMatrix_apply, hjl, hA]
  right_inv M := by
    ext a b
    change modelBlockMatrix m k (fun r ↦ if h : r = i then h ▸ M else 0)
      ⟨i, a, ⟨0, irrepDeg_pos i⟩⟩ ⟨i, b, ⟨0, irrepDeg_pos i⟩⟩ = M a b
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Dimension of the `i`-th isotypic block subspace is `(k i) ^ 2`. -/
theorem finrank_blockSubspace {m : ℕ} (hm : 1 ≤ m) (k : IrrepIdx m → ℕ) (i : IrrepIdx m) :
    Module.finrank ℂ (blockSubspace hm k i) = (k i) ^ 2 := by
  rw [(blockSubspaceEquiv hm k i).finrank_eq, Module.finrank_matrix, Module.finrank_self,
    mul_one, Fintype.card_fin, sq]

/-- Every finite-dimensional complex representation `ρ` of `DihedralGroup m` (`m ≥ 1`) has
`invariantForms ρ ≃ₗ[ℂ] ∀ i, Matrix (Fin (multiplicity hm ρ i)) (Fin (multiplicity hm ρ i)) ℂ`. -/
theorem invariantFormsEquivPiMatrix {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (DihedralGroup m) V) :
    Nonempty (TauCeti.Representation.invariantForms ρ ≃ₗ[ℂ]
      ∀ i : IrrepIdx m, Matrix (Fin (multiplicity hm ρ i)) (Fin (multiplicity hm ρ i)) ℂ) := by
  obtain ⟨e⟩ := equiv_modelRep hm ρ
  exact ⟨(invariantFormsEquivOfEquiv e).trans
    ((invariantFormsEquivMatrixSpace (modelRep m hm (multiplicity hm ρ))
      (modelBasis m (multiplicity hm ρ))).trans
      (modelInvariantMatrixEquiv hm (multiplicity hm ρ)).symm)⟩

/-- Direct-sum form: `invariantForms ρ` is linearly isomorphic to
`⨁ i : IrrepIdx m, Matrix (Fin (multiplicity hm ρ i)) (Fin (multiplicity hm ρ i)) ℂ`. -/
theorem invariantFormsEquivDirectSumMatrix {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (DihedralGroup m) V) :
    Nonempty (TauCeti.Representation.invariantForms ρ ≃ₗ[ℂ]
      ⨁ i : IrrepIdx m, Matrix (Fin (multiplicity hm ρ i)) (Fin (multiplicity hm ρ i)) ℂ) := by
  obtain ⟨e⟩ := invariantFormsEquivPiMatrix hm ρ
  exact ⟨e.trans (DirectSum.linearEquivFunOnFintype ℂ (IrrepIdx m) _).symm⟩

end DirectSumDecomposition

section DeterminantsAndNondegeneracy

/-- The `i`-th diagonal block of `modelBlockMatrix m k A` is `A i ⊗ₖ I_{irrepDeg i}`. -/
theorem diagBlock_modelBlockMatrix (m : ℕ) (k : IrrepIdx m → ℕ)
    (A : ∀ i : IrrepIdx m, Matrix (Fin (k i)) (Fin (k i)) ℂ) (i : IrrepIdx m) :
    diagBlock (modelBlockMatrix m k A) i =
      A i ⊗ₖ (1 : Matrix (Fin (irrepDeg i)) (Fin (irrepDeg i)) ℂ) := by
  ext ⟨a, u⟩ ⟨b, v⟩
  simp only [diagBlock_apply, modelBlockMatrix_apply_same, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  split_ifs <;> simp

/-- Determinant of the `i`-th diagonal block of `modelBlockMatrix m k A` is `(A i).det ^ d_i`. -/
theorem det_diagBlock_modelBlockMatrix (m : ℕ) (k : IrrepIdx m → ℕ)
    (A : ∀ i : IrrepIdx m, Matrix (Fin (k i)) (Fin (k i)) ℂ) (i : IrrepIdx m) :
    (diagBlock (modelBlockMatrix m k A) i).det = (A i).det ^ irrepDeg i := by
  rw [diagBlock_modelBlockMatrix, Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one,
    Fintype.card_fin]

/-- Determinant of `modelBlockMatrix m k A` is `∏ i, (A i).det ^ irrepDeg i`. -/
theorem det_modelBlockMatrix (m : ℕ) (k : IrrepIdx m → ℕ)
    (A : ∀ i : IrrepIdx m, Matrix (Fin (k i)) (Fin (k i)) ℂ) :
    (modelBlockMatrix m k A).det = ∏ i : IrrepIdx m, (A i).det ^ irrepDeg i := by
  rw [modelBlockMatrix, Matrix.det_blockDiagonal']
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one, Fintype.card_fin]

/-- For `X ∈ invariantMatrixSpace (modelRep m hm k) (modelBasis m k)`, `X.det` is the product of
the determinants of its diagonal blocks `diagBlock X i`. -/
theorem det_eq_prod_diagBlock {m : ℕ} (hm : 1 ≤ m) (k : IrrepIdx m → ℕ)
    {X : Matrix (BlockIdx m k) (BlockIdx m k) ℂ}
    (hX : X ∈ invariantMatrixSpace (modelRep m hm k) (modelBasis m k)) :
    X.det = ∏ i : IrrepIdx m, (diagBlock X i).det := by
  obtain ⟨A, rfl⟩ := (mem_invariantMatrixSpace_modelRep_iff_exists_blocks hm k).mp hX
  rw [det_modelBlockMatrix]
  exact Finset.prod_congr rfl fun i _ ↦ (det_diagBlock_modelBlockMatrix m k A i).symm

/-- If `X` is `modelRep`-invariant and every `diagBlock X i` is non-singular, then `X` is
non-singular. -/
theorem isUnit_det_of_forall_diagBlock {m : ℕ} (hm : 1 ≤ m) (k : IrrepIdx m → ℕ)
    {X : Matrix (BlockIdx m k) (BlockIdx m k) ℂ}
    (hX : X ∈ invariantMatrixSpace (modelRep m hm k) (modelBasis m k))
    (hdet : ∀ i : IrrepIdx m, IsUnit (diagBlock X i).det) : IsUnit X.det := by
  rw [det_eq_prod_diagBlock hm k hX, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  exact fun i _ ↦ (hdet i).ne_zero

/-- An invariant matrix `X` of `modelRep m hm k` is singular iff some diagonal block is singular. -/
theorem det_eq_zero_iff_exists_diagBlock_det_eq_zero {m : ℕ} (hm : 1 ≤ m) (k : IrrepIdx m → ℕ)
    {X : Matrix (BlockIdx m k) (BlockIdx m k) ℂ}
    (hX : X ∈ invariantMatrixSpace (modelRep m hm k) (modelBasis m k)) :
    X.det = 0 ↔ ∃ i : IrrepIdx m, (diagBlock X i).det = 0 := by
  rw [det_eq_prod_diagBlock hm k hX, Finset.prod_eq_zero_iff]; simp

/-- The bilinear form `Matrix.toBilin (modelBasis m k) X` of an invariant matrix `X` is
degenerate iff at least one diagonal block `diagBlock X i` is singular. -/
theorem not_nondegenerate_toBilin_iff_exists_diagBlock_det_eq_zero {m : ℕ} (hm : 1 ≤ m)
    (k : IrrepIdx m → ℕ) {X : Matrix (BlockIdx m k) (BlockIdx m k) ℂ}
    (hX : X ∈ invariantMatrixSpace (modelRep m hm k) (modelBasis m k)) :
    ¬ (Matrix.toBilin (modelBasis m k) X).Nondegenerate ↔
      ∃ i : IrrepIdx m, (diagBlock X i).det = 0 := by
  rw [BilinForm.nondegenerate_iff_det_ne_zero (modelBasis m k), BilinForm.toMatrix_toBilin,
    not_not, det_eq_zero_iff_exists_diagBlock_det_eq_zero hm k hX]

private theorem exists_nondegenerate_of_modelMatrix {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (DihedralGroup m) V)
    (X : Matrix (BlockIdx m (multiplicity hm ρ)) (BlockIdx m (multiplicity hm ρ)) ℂ)
    (hX : X ∈ invariantMatrixSpace (modelRep m hm (multiplicity hm ρ))
      (modelBasis m (multiplicity hm ρ))) (hdet : IsUnit X.det) :
    ∃ B ∈ TauCeti.Representation.invariantForms ρ, B.Nondegenerate := by
  obtain ⟨e⟩ := equiv_modelRep hm ρ
  let Bm := (invariantFormsEquivMatrixSpace _ (modelBasis m (multiplicity hm ρ))).symm ⟨X, hX⟩
  have hnd : Bm.1.Nondegenerate := by
    rw [nondegenerate_iff_isUnit_det_invariantFormsEquivMatrixSpace _
      (modelBasis m (multiplicity hm ρ)) Bm]
    simpa [Bm] using hdet
  exact ⟨(invariantFormsEquivOfEquiv e.symm Bm).1, (invariantFormsEquivOfEquiv e.symm Bm).2,
    (nondegenerate_invariantFormsEquivOfEquiv_iff e.symm Bm).mpr hnd⟩

/-- Every finite-dimensional complex representation of `DihedralGroup m` (`m ≥ 1`) admits a
non-degenerate invariant bilinear form. -/
theorem exists_nondegenerate_invariantForm {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (DihedralGroup m) V) :
    ∃ B ∈ TauCeti.Representation.invariantForms ρ, B.Nondegenerate := by
  let k := multiplicity hm ρ
  have hX : modelBlockMatrix m k (fun _ ↦ 1) ∈
      invariantMatrixSpace (modelRep m hm k) (modelBasis m k) :=
    (mem_invariantMatrixSpace_modelRep_iff_exists_blocks hm k).mpr ⟨fun _ ↦ 1, rfl⟩
  exact exists_nondegenerate_of_modelMatrix hm ρ _ hX
    (isUnit_det_of_forall_diagBlock hm k hX fun i ↦ by
      rw [det_diagBlock_modelBlockMatrix, Matrix.det_one, one_pow]; exact isUnit_one)

/-- Every finite-dimensional complex irreducible representation of `DihedralGroup m` (`m ≥ 1`)
admits a non-degenerate invariant bilinear form. -/
theorem exists_nondegenerate_invariantForm_irrep {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (σ : Representation ℂ (DihedralGroup m) V) [σ.IsIrreducible] :
    ∃ B ∈ TauCeti.Representation.invariantForms σ, B.Nondegenerate := by
  obtain ⟨i, ⟨e⟩, _⟩ := exists_unique_irrep_equiv hm σ
  let b := Pi.basisFun ℂ (Fin (irrepDeg i))
  have h1 : (1 : Matrix (Fin (irrepDeg i)) (Fin (irrepDeg i)) ℂ) ∈
      invariantMatrixSpace (irrepRep m hm i) b := by
    rw [mem_invariantMatrixSpace_iff]; intro g
    rw [Matrix.mul_one, repMatrix_irrepRep, irrepMat_transpose_mul_self]
  let Bi := (invariantFormsEquivMatrixSpace (irrepRep m hm i) b).symm ⟨1, h1⟩
  have hnd : Bi.1.Nondegenerate := by
    rw [nondegenerate_iff_isUnit_det_invariantFormsEquivMatrixSpace _ b Bi]; simp [Bi]
  exact ⟨(invariantFormsEquivOfEquiv e.symm Bi).1, (invariantFormsEquivOfEquiv e.symm Bi).2,
    (nondegenerate_invariantFormsEquivOfEquiv_iff e.symm Bi).mpr hnd⟩

/-- A finite-dimensional complex representation `σ` of `DihedralGroup m` (`m ≥ 1`) admits a
non-degenerate invariant bilinear form iff every irreducible `irrepRep m hm i` admits one. -/
theorem exists_nondegenerate_iff_forall_irrep {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (σ : Representation ℂ (DihedralGroup m) V) :
    (∃ B ∈ TauCeti.Representation.invariantForms σ, B.Nondegenerate) ↔
      (∀ i : IrrepIdx m,
        ∃ B ∈ TauCeti.Representation.invariantForms (irrepRep m hm i), B.Nondegenerate) := by
  refine ⟨fun _ i ↦ exists_nondegenerate_invariantForm_irrep hm (irrepRep m hm i), fun hirrep ↦ ?_⟩
  let k := multiplicity hm σ
  choose Bi hBi_mem hBi_nd using hirrep
  let Mi : ∀ i : IrrepIdx m, Matrix (Fin (irrepDeg i)) (Fin (irrepDeg i)) ℂ :=
    fun i ↦ BilinForm.toMatrix (Pi.basisFun ℂ (Fin (irrepDeg i))) (Bi i)
  have hMi_inv : ∀ i g, (irrepMat i g)ᵀ * Mi i * irrepMat i g = Mi i := fun i g ↦ by
    have h := (isInvariantForm_iff_toMatrix_mem (irrepRep m hm i)
      (Pi.basisFun ℂ (Fin (irrepDeg i))) (Bi i)).mp
      (TauCeti.Representation.mem_invariantForms.mp (hBi_mem i))
    rw [mem_invariantMatrixSpace_iff] at h; simpa [Mi, repMatrix_irrepRep] using h g
  let X : Matrix (BlockIdx m k) (BlockIdx m k) ℂ :=
    Matrix.blockDiagonal' fun i ↦ (1 : Matrix (Fin (k i)) (Fin (k i)) ℂ) ⊗ₖ Mi i
  have hX : X ∈ invariantMatrixSpace (modelRep m hm k) (modelBasis m k) := by
    rw [mem_invariantMatrixSpace_iff]; intro g
    rw [repMatrix_modelRep_eq_blockDiagonal' hm k g, Matrix.blockDiagonal'_transpose,
      ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    congr 1; funext i
    rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, hMi_inv i g]
  exact exists_nondegenerate_of_modelMatrix hm σ X hX
    (isUnit_det_of_forall_diagBlock hm k hX fun i ↦ by
      have hdiag : diagBlock X i = (1 : Matrix (Fin (k i)) (Fin (k i)) ℂ) ⊗ₖ Mi i := by
        ext p q; simp [X, diagBlock]
      rw [hdiag, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul, Fintype.card_fin]
      exact (isUnit_iff_ne_zero.mpr ((BilinForm.nondegenerate_iff_det_ne_zero
        (Pi.basisFun ℂ (Fin (irrepDeg i)))).mp (hBi_nd i))).pow (k i))

/-- Over `ℂ`, if `dim_ℂ V > 0` and `ρ` admits a non-degenerate invariant bilinear form, then it
admits infinitely many (obtained by nonzero scalar rescaling). -/
theorem infinite_nondegenerate_invariantForms {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (hdim : 0 < Module.finrank ℂ V)
    (hex : ∃ B ∈ TauCeti.Representation.invariantForms ρ, B.Nondegenerate) :
    {B : BilinForm ℂ V |
      B ∈ TauCeti.Representation.invariantForms ρ ∧ B.Nondegenerate}.Infinite := by
  obtain ⟨B, hBmem, hBnd⟩ := hex
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hdim
  obtain ⟨x, y, hxy⟩ : ∃ x y : V, B x y ≠ 0 := by
    by_contra hall; push Not at hall
    obtain ⟨v, hv⟩ := exists_ne (0 : V); exact hv (hBnd.1 v (hall v))
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) • B)
    (fun n₁ n₂ heq ↦ by
      have hval := LinearMap.congr_fun (LinearMap.congr_fun heq x) y
      simp only [LinearMap.smul_apply, smul_eq_mul] at hval
      have : n₁ + 1 = n₂ + 1 := Nat.cast_injective (mul_right_cancel₀ hxy hval); omega)
    (fun n ↦ by
      have hc : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      exact ⟨Submodule.smul_mem _ _ hBmem,
        ⟨fun u hu ↦ hBnd.1 u fun w ↦
            (mul_eq_zero.mp (by simpa [smul_eq_mul] using hu w)).resolve_left hc,
         fun w hw ↦ hBnd.2 w fun u ↦
            (mul_eq_zero.mp (by simpa [smul_eq_mul] using hw u)).resolve_left hc⟩⟩)

/-- Every positive-dimensional finite-dimensional complex representation of `DihedralGroup m`
(`m ≥ 1`) admits infinitely many non-degenerate invariant bilinear forms. -/
theorem infinite_nondegenerate_invariantForms_dihedral {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (DihedralGroup m) V) (hdim : 0 < Module.finrank ℂ V) :
    {B : BilinForm ℂ V |
      B ∈ TauCeti.Representation.invariantForms ρ ∧ B.Nondegenerate}.Infinite :=
  infinite_nondegenerate_invariantForms ρ hdim (exists_nondegenerate_invariantForm hm ρ)

/-- No finite-dimensional complex representation of `DihedralGroup m` (`m ≥ 1`) has a degenerate
invariant bilinear form space. -/
theorem not_isDegenerateInvariantSpace {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (DihedralGroup m) V) : ¬ IsDegenerateInvariantSpace ρ := by
  rw [isDegenerateInvariantSpace_iff]; intro hdeg
  obtain ⟨B, hBmem, hBnd⟩ := exists_nondegenerate_invariantForm hm ρ
  exact hdeg B (TauCeti.Representation.mem_invariantForms.mp hBmem) hBnd

end DeterminantsAndNondegeneracy

section Dimensions

/-- Over `ℂ`, a bilinear form is alternating (`B x x = 0`) iff it is skew-symmetric
(`B x y = -B y x`). -/
theorem isAlt_iff_isSkewSymm {V : Type*} [AddCommGroup V] [Module ℂ V] (B : BilinForm ℂ V) :
    B.IsAlt ↔ ∀ x y : V, B x y = -B y x := by
  refine ⟨fun h x y ↦ ?_, fun h x ↦ ?_⟩
  · have hxy := h (x + y)
    simp only [map_add, LinearMap.add_apply, h x, h y, zero_add, add_zero] at hxy
    exact eq_neg_of_add_eq_zero_right hxy
  · exact (mul_eq_zero.mp (show (2 : ℂ) * B x x = 0 by linear_combination h x x)).resolve_left
      (by norm_num)

private theorem toBilin_isSymm_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*}
    [AddCommGroup V] [Module ℂ V] (b : Module.Basis ι ℂ V) (X : Matrix ι ι ℂ) :
    (Matrix.toBilin b X).IsSymm ↔ Xᵀ = X := by
  have hval : ∀ p q, Matrix.toBilin b X (b p) (b q) = X p q := fun p q ↦ by
    rw [← BilinForm.toMatrix_apply b, BilinForm.toMatrix_toBilin]
  rw [BilinForm.isSymm_iff_basis b]
  refine ⟨fun h ↦ by ext p q; have hpq := h q p; rwa [hval, hval] at hpq,
    fun h p q ↦ by rw [hval, hval]; exact congrFun (congrFun h q) p⟩

private theorem card_fin_le_pair (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} = n * (n + 1) / 2 := by
  rw [Fintype.card_subtype]
  let A := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≤ p.2
  let B := Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 ≤ p.1
  have hAB : A.card = B.card :=
    Finset.card_bij (fun p _ ↦ p.swap) (fun p hp ↦ by simpa [A, B] using hp)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, by simpa [A, B] using hp, Prod.swap_swap p⟩)
  have hunion : A ∪ B = Finset.univ := by ext ⟨a, b⟩; simp [A, B, le_total]
  have hinter : (A ∩ B).card = n :=
    (Finset.card_bij (t := Finset.univ (α := Fin n)) (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ hp₁ _ hp₂ h ↦ by
        simp only [A, B, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h
          ((le_antisymm hp₁.1 hp₁.2).symm.trans (h.trans (le_antisymm hp₂.1 hp₂.2))))
      (fun a _ ↦ ⟨(a, a), by simp [A, B], rfl⟩)).trans (by simp)
  have hsum := Finset.card_union_add_card_inter A B
  rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hinter, ← hAB] at hsum
  have : n * (n + 1) = n * n + n := by ring
  change A.card = n * (n + 1) / 2; omega

private def symmOfUpper {n : ℕ} (f : {p : Fin n × Fin n // p.1 ≤ p.2} → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b ↦ if h : a ≤ b then f ⟨(a, b), h⟩ else f ⟨(b, a), le_of_not_ge h⟩

private noncomputable def symmetricInvariantFormsModelEquiv {m : ℕ} (hm : 1 ≤ m)
    (k : IrrepIdx m → ℕ) :
    TauCeti.Representation.symmetricInvariantForms (modelRep m hm k) ≃ₗ[ℂ]
      ∀ i : IrrepIdx m, {p : Fin (k i) × Fin (k i) // p.1 ≤ p.2} → ℂ :=
  let e : TauCeti.Representation.invariantForms (modelRep m hm k) ≃ₗ[ℂ]
      ∀ i : IrrepIdx m, Matrix (Fin (k i)) (Fin (k i)) ℂ :=
    (invariantFormsEquivMatrixSpace (modelRep m hm k) (modelBasis m k)).trans
      (modelInvariantMatrixEquiv hm k).symm
  have he_symm : ∀ A, (e.symm A : BilinForm ℂ (ModelSpace m k)) =
      Matrix.toBilin (modelBasis m k) (modelBlockMatrix m k A) := fun A ↦ by simp [e]
  { toFun := fun B i p ↦
      e ⟨B.1, TauCeti.Representation.symmetricInvariantForms_le _ B.2⟩ i p.1.1 p.1.2
    invFun := fun f ↦
      let B := e.symm fun i ↦ symmOfUpper (f i)
      ⟨B.1, TauCeti.Representation.mem_symmetricInvariantForms.mpr
        ⟨TauCeti.Representation.mem_invariantForms.mp B.2, by
          rw [he_symm, toBilin_isSymm_iff, modelBlockMatrix_transpose]
          congr 1; funext i; ext a b
          simp only [Matrix.transpose_apply, symmOfUpper, Matrix.of_apply]
          by_cases hab : a ≤ b
          · by_cases hba : b ≤ a
            · obtain rfl := le_antisymm hab hba; simp
            · simp [hab, hba]
          · simp [hab, le_of_not_ge hab]⟩⟩
    left_inv := fun B ↦ Subtype.ext <| by
      let Binv : TauCeti.Representation.invariantForms (modelRep m hm k) :=
        ⟨B.1, TauCeti.Representation.symmetricInvariantForms_le _ B.2⟩
      have hA : modelBlockMatrix m k (e Binv) = BilinForm.toMatrix (modelBasis m k) B.1 := by
        have h := congrArg (fun x ↦ BilinForm.toMatrix (modelBasis m k) x.1)
          (e.symm_apply_apply Binv)
        rwa [he_symm, BilinForm.toMatrix_toBilin] at h
      have hsymm : ∀ i, (e Binv i)ᵀ = e Binv i := congrFun <| modelBlockMatrix_injective m k <| by
        rw [← modelBlockMatrix_transpose, hA, ← toBilin_isSymm_iff (modelBasis m k),
          Matrix.toBilin_toMatrix]
        exact (TauCeti.Representation.mem_symmetricInvariantForms.mp B.2).2
      have hrec : (fun i ↦ symmOfUpper fun p ↦ e Binv i p.1.1 p.1.2) = e Binv := by
        funext i; ext a b; simp only [symmOfUpper, Matrix.of_apply]
        split_ifs with hab
        · rfl
        · exact congrFun (congrFun (hsymm i) a) b
      change (e.symm fun i ↦ symmOfUpper fun p ↦ e Binv i p.1.1 p.1.2).1 = B.1
      rw [hrec, e.symm_apply_apply]
    right_inv := fun f ↦ by
      funext i ⟨⟨a, b⟩, hab⟩
      change e (e.symm fun j ↦ symmOfUpper (f j)) i a b = f i ⟨(a, b), hab⟩
      rw [LinearEquiv.apply_symm_apply]; simp [symmOfUpper, hab]
    map_add' := fun B₁ B₂ ↦ by
      funext i p; exact congrFun (congrFun (congrFun (map_add e
        ⟨B₁.1, TauCeti.Representation.symmetricInvariantForms_le _ B₁.2⟩
        ⟨B₂.1, TauCeti.Representation.symmetricInvariantForms_le _ B₂.2⟩) i) p.1.1) p.1.2
    map_smul' := fun c B ↦ by
      funext i p; exact congrFun (congrFun (congrFun (map_smul e c
        ⟨B.1, TauCeti.Representation.symmetricInvariantForms_le _ B.2⟩) i) p.1.1) p.1.2 }

/-- Dimension of the space of invariant bilinear forms of a finite-dimensional complex
representation `ρ` of `DihedralGroup m` (`m ≥ 1`) equals `∑ i, (multiplicity hm ρ i) ^ 2`. -/
theorem finrank_invariantForms {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (DihedralGroup m) V) :
    Module.finrank ℂ (TauCeti.Representation.invariantForms ρ) =
      ∑ i : IrrepIdx m, (multiplicity hm ρ i) ^ 2 := by
  obtain ⟨e⟩ := invariantFormsEquivPiMatrix hm ρ
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, sq]

/-- Dimension of the space of symmetric invariant bilinear forms of a finite-dimensional complex
representation `ρ` of `DihedralGroup m` (`m ≥ 1`) equals `∑ i, k_i * (k_i + 1) / 2`. -/
theorem finrank_symmetricInvariantForms {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (DihedralGroup m) V) :
    Module.finrank ℂ (TauCeti.Representation.symmetricInvariantForms ρ) =
      ∑ i : IrrepIdx m, multiplicity hm ρ i * (multiplicity hm ρ i + 1) / 2 := by
  obtain ⟨e⟩ := equiv_modelRep hm ρ
  rw [(symmetricInvariantFormsEquivOfEquiv e).finrank_eq,
    (symmetricInvariantFormsModelEquiv hm (multiplicity hm ρ)).finrank_eq,
    Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Module.finrank_fintype_fun_eq_card, card_fin_le_pair]

/-- Dimension of the space of alternating (skew-symmetric) invariant bilinear forms of a
finite-dimensional complex representation `ρ` of `DihedralGroup m` (`m ≥ 1`) equals
`∑ i, k_i * (k_i - 1) / 2`. -/
theorem finrank_alternatingInvariantForms {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (DihedralGroup m) V) :
    Module.finrank ℂ (TauCeti.Representation.alternatingInvariantForms ρ) =
      ∑ i : IrrepIdx m, multiplicity hm ρ i * (multiplicity hm ρ i - 1) / 2 := by
  have hsup : TauCeti.Representation.symmetricInvariantForms ρ ⊔
      TauCeti.Representation.alternatingInvariantForms ρ =
      TauCeti.Representation.invariantForms ρ := by
    refine le_antisymm (sup_le (TauCeti.Representation.symmetricInvariantForms_le ρ)
      (TauCeti.Representation.alternatingInvariantForms_le ρ)) fun B hB ↦ ?_
    have hflip : B.flip ∈ TauCeti.Representation.invariantForms ρ :=
      TauCeti.Representation.mem_invariantForms.mpr
        (TauCeti.Representation.mem_invariantForms.mp hB).flip
    let Bs : BilinForm ℂ V := (2 : ℂ)⁻¹ • (B + B.flip)
    let Ba : BilinForm ℂ V := (2 : ℂ)⁻¹ • (B - B.flip)
    have hBs : Bs ∈ TauCeti.Representation.symmetricInvariantForms ρ :=
      TauCeti.Representation.mem_symmetricInvariantForms.mpr
        ⟨TauCeti.Representation.mem_invariantForms.mp
          (Submodule.smul_mem _ _ (Submodule.add_mem _ hB hflip)),
          BilinForm.isSymm_def.mpr fun x y ↦ by
            simp only [Bs, LinearMap.smul_apply, LinearMap.add_apply, BilinForm.flip_apply,
              smul_eq_mul]; ring⟩
    have hBa : Ba ∈ TauCeti.Representation.alternatingInvariantForms ρ :=
      TauCeti.Representation.mem_alternatingInvariantForms.mpr
        ⟨TauCeti.Representation.mem_invariantForms.mp
          (Submodule.smul_mem _ _ (Submodule.sub_mem _ hB hflip)), fun x ↦ by simp [Ba]⟩
    have hdecomp : Bs + Ba = B := by
      ext x y; simp only [Bs, Ba, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
        smul_eq_mul]; ring
    rw [← hdecomp]; exact Submodule.add_mem_sup hBs hBa
  have hinf : TauCeti.Representation.symmetricInvariantForms ρ ⊓
      TauCeti.Representation.alternatingInvariantForms ρ = ⊥ :=
    TauCeti.Representation.symmetricInvariantForms_inf_alternatingInvariantForms
      (IsUnit.isRegular (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℂ) ≠ 0))).left ρ
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (TauCeti.Representation.symmetricInvariantForms ρ)
    (TauCeti.Representation.alternatingInvariantForms ρ)
  rw [hsup, hinf, finrank_bot, add_zero, finrank_invariantForms hm ρ,
    finrank_symmetricInvariantForms hm ρ] at hdim
  have hsplit : ∑ i : IrrepIdx m, (multiplicity hm ρ i) ^ 2 =
      ∑ i : IrrepIdx m, multiplicity hm ρ i * (multiplicity hm ρ i + 1) / 2 +
      ∑ i : IrrepIdx m, multiplicity hm ρ i * (multiplicity hm ρ i - 1) / 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 := Nat.mul_div_cancel' (Nat.even_mul_succ_self (multiplicity hm ρ i)).two_dvd
    have h2 := Nat.mul_div_cancel' (Nat.even_mul_pred_self (multiplicity hm ρ i)).two_dvd
    have hsum : multiplicity hm ρ i * (multiplicity hm ρ i + 1) +
        multiplicity hm ρ i * (multiplicity hm ρ i - 1) = 2 * (multiplicity hm ρ i) ^ 2 := by
      cases multiplicity hm ρ i with
      | zero => rfl
      | succ r => simp; ring
    omega
  omega

end Dimensions

end Papers.arxiv_2103_01517
