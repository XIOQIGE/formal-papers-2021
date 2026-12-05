module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Hu, Haesol Im, Xinxin Li, Henry
   Wolkowicz, "A Semismooth Newton-Type Method for the Nearest Doubly Stochastic Matrix
   Problem", arXiv:2107.09631 (v1), https://arxiv.org/abs/2107.09631. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SemismoothProjection
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Data.Matrix.SupportGraph

import PaperLib.Optimization.Convex.PolyhedralErrorBound

/-!
# Vectorized Primal-Dual Formulation, KKT Optimality, and Support Graph Connectedness

Formalizes Section 1.1.1 (nearest doubly stochastic matrix problem, column-major vectorization,
full and reduced assignment operators, KKT optimality, and the nonsmooth dual equation) and
Section 2.1 (bipartite support graph, reduced adjacency block matrix, block-partition and
permutation characterizations of connectedness, and dual matrix entrywise formulas) of
`NewtonNearestDSmatrix_submission.tex` (`arXiv:2107.09631v1`).

## Main declarations

- `PrimalSpace`, `FullDualSpace`, `DualSpace`, `toVec`, `toMat`, `vecEquivMat`, `primalFinEquiv`,
  `dualFinEquiv`, `dualCol`, `dualRow`, `mkDual`, `fullConstraintOp`, `constraintOp`, `dualOnes`,
  `fullDualOnes`, `uniformDoublyStochastic`.
- `posPartVec`, `negPartVec`, `posPartVec_eq_projSignedCone`, `dualMatrix`, `primalFromDual`,
  `dualSlackFromDual`, `dualResidual`, `IsNearestDoublyStochastic`,
  `existsUnique_nearestDoublyStochastic`, `nearestDoublyStochastic`,
  `isNearestDoublyStochastic_iff_kkt`, `isNearestDoublyStochastic_iff_exists_dualResidual_eq_zero`.
- `reducedAdjMatrix`, `supportGraph_adjMatrix_eq_fromBlocks`,
  `supportGraph_connected_iff_no_block_partition`, `supportGraph_connected_iff_no_perm_blockDiag`,
  `supportGraph_connected_iff_no_permMatrix_blockDiag`.

## Source correspondence

Anchored to `NewtonNearestDSmatrix_submission.tex`
(`arXiv:2107.09631v1`):
- ``, ``, ``: `PrimalSpace`, `DualSpace`,
  `fullConstraintOp`, `constraintOp`, `mem_doublyStochastic_iff_constraintOp`,
  `IsNearestDoublyStochastic`.
- ``, ``, ``,
  ``, ``: `posPartVec`, `dualResidual`,
  `existsUnique_nearestDoublyStochastic`, `nearestDoublyStochastic`,
  `isNearestDoublyStochastic_iff_kkt`, `isNearestDoublyStochastic_iff_exists_dualResidual_eq_zero`.
- ``, ``, ``, ``, ``:
  `reducedAdjMatrix`, `supportGraph_adjMatrix_eq_fromBlocks`,
  `supportGraph_connected_iff_no_block_partition`, `supportGraph_connected_iff_no_perm_blockDiag`,
  `dualMatrix`, `primalFromDual`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2107_09631

open Matrix

/-! ### Primal and dual Euclidean spaces -/

section Spaces

/-- Euclidean space $\mathbb{R}^{n \times n}$ of vectorized primal matrices with Frobenius norm. -/
abbrev PrimalSpace (n : ℕ) : Type := EuclideanSpace ℝ (Fin n × Fin n)
/-- Full dual Euclidean space $\mathbb{R}^n \oplus \mathbb{R}^n$ of column and row multipliers. -/
abbrev FullDualSpace (n : ℕ) : Type := EuclideanSpace ℝ (Fin n ⊕ Fin n)
/-- Reduced dual space $\mathbb{R}^n \oplus \mathbb{R}^{n-1}$ dropping the $n$-th row constraint. -/
abbrev DualSpace (n : ℕ) : Type := EuclideanSpace ℝ (Fin n ⊕ Fin (n - 1))

variable {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) (x y : PrimalSpace n)

/-- Vectorization map sending $X \in \mathbb{R}^{n \times n}$ to `PrimalSpace n`. -/
def toVec (X : Matrix (Fin n) (Fin n) ℝ) : PrimalSpace n := WithLp.toLp 2 fun p ↦ X p.1 p.2
theorem toVec_def : toVec X = WithLp.toLp 2 fun p ↦ X p.1 p.2 := rfl

/-- Matricization map sending $x \in \mathrm{PrimalSpace}\, n$ to its $n \times n$ real matrix. -/
def toMat (x : PrimalSpace n) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ x (i, j)
theorem toMat_def : toMat x = Matrix.of fun i j ↦ x (i, j) := rfl

@[simp, grind =] theorem toVec_apply (p : Fin n × Fin n) : toVec X p = X p.1 p.2 := rfl
@[simp, grind =] theorem toMat_apply (i j : Fin n) : toMat x i j = x (i, j) := rfl
@[simp, grind =] theorem toMat_toVec : toMat (toVec X) = X := by ext i j; rfl
@[simp, grind =] theorem toVec_toMat : toVec (toMat x) = x := by ext ⟨i, j⟩; rfl
theorem toVec_injective : Function.Injective (toVec (n := n)) :=
  Function.LeftInverse.injective toMat_toVec
theorem toMat_injective : Function.Injective (toMat (n := n)) :=
  Function.LeftInverse.injective toVec_toMat

@[simp, grind =] theorem toVec_add : toVec (X + Y) = toVec X + toVec Y := by ext ⟨i, j⟩; rfl
@[simp, grind =] theorem toVec_sub : toVec (X - Y) = toVec X - toVec Y := by ext ⟨i, j⟩; rfl
@[simp, grind =] theorem toVec_neg : toVec (-X) = -toVec X := by ext ⟨i, j⟩; rfl
@[simp, grind =] theorem toVec_smul (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    toVec (c • X) = c • toVec X := by ext ⟨i, j⟩; rfl
@[simp, grind =] theorem toVec_zero : toVec (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by ext ⟨i, j⟩; rfl
@[simp, grind =] theorem toMat_add : toMat (x + y) = toMat x + toMat y := by ext i j; rfl
@[simp, grind =] theorem toMat_sub : toMat (x - y) = toMat x - toMat y := by ext i j; rfl
@[simp, grind =] theorem toMat_neg : toMat (-x) = -toMat x := by ext i j; rfl
@[simp, grind =] theorem toMat_smul (c : ℝ) (x : PrimalSpace n) :
    toMat (c • x) = c • toMat x := by ext i j; rfl
@[simp, grind =] theorem toMat_zero : toMat (0 : PrimalSpace n) = 0 := by ext i j; rfl

/-- Linear equivalence between `PrimalSpace n` and $n \times n$ real matrices. -/
def vecEquivMat (n : ℕ) : PrimalSpace n ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun := toMat; invFun := toVec; left_inv := toVec_toMat; right_inv := toMat_toVec
  map_add' := toMat_add; map_smul' := toMat_smul
theorem vecEquivMat_def (n : ℕ) :
    (vecEquivMat n : PrimalSpace n → Matrix (Fin n) (Fin n) ℝ) = toMat := rfl
@[simp, grind =] theorem vecEquivMat_apply : vecEquivMat n x = toMat x := rfl
@[simp, grind =] theorem vecEquivMat_symm_apply : (vecEquivMat n).symm X = toVec X := rfl

/-- Column-major linear isometry from `PrimalSpace n` to `EuclideanSpace ℝ (Fin (n * n))`. -/
noncomputable def primalFinEquiv (n : ℕ) :
    PrimalSpace n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n * n)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ((Equiv.prodComm (Fin n) (Fin n)).trans finProdFinEquiv)
theorem primalFinEquiv_def (n : ℕ) :
    primalFinEquiv n = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      ((Equiv.prodComm (Fin n) (Fin n)).trans finProdFinEquiv) := rfl
@[simp, grind =] theorem primalFinEquiv_symm_apply (v : EuclideanSpace ℝ (Fin (n * n)))
    (i j : Fin n) : (primalFinEquiv n).symm v (i, j) = v (finProdFinEquiv (j, i)) := by
  simp [primalFinEquiv_def]
@[simp, grind =] theorem primalFinEquiv_apply_finProdFinEquiv (x : PrimalSpace n) (i j : Fin n) :
    primalFinEquiv n x (finProdFinEquiv (j, i)) = x (i, j) := by simp [primalFinEquiv_def]

/-- Linear isometry from `DualSpace n` to `EuclideanSpace ℝ (Fin (2 * n - 1))`. -/
noncomputable def dualFinEquiv (n : ℕ) [NeZero n] :
    DualSpace n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * n - 1)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finSumFinEquiv.trans (finCongr (by have := NeZero.pos n; omega)))
theorem dualFinEquiv_def (n : ℕ) [NeZero n] :
    dualFinEquiv n = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finSumFinEquiv.trans (finCongr (by have := NeZero.pos n; omega))) := rfl
@[simp, grind =] theorem dualFinEquiv_symm_apply_inl [NeZero n]
    (v : EuclideanSpace ℝ (Fin (2 * n - 1))) (j : Fin n) :
    (dualFinEquiv n).symm v (.inl j) = v ⟨j.1, by have := NeZero.pos n; omega⟩ := by
  simp [dualFinEquiv_def]; rfl
@[simp, grind =] theorem dualFinEquiv_symm_apply_inr [NeZero n]
    (v : EuclideanSpace ℝ (Fin (2 * n - 1))) (i : Fin (n - 1)) :
    (dualFinEquiv n).symm v (.inr i) = v ⟨n + i.1, by omega⟩ := by
  simp [dualFinEquiv_def]; rfl

@[simp, grind =] theorem inner_toVec :
    ⟪toVec X, toVec Y⟫ = ∑ i : Fin n, ∑ j : Fin n, X i j * Y i j := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm (Y i j) (X i j)
@[simp, grind =] theorem norm_toVec_sq : ‖toVec X‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, X i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toVec]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (X i j)).symm

/-- Column dual multiplier $c_j = y_{\mathrm{inl}\, j}$. -/
def dualCol (y : DualSpace n) (j : Fin n) : ℝ := y (.inl j)
theorem dualCol_def (y : DualSpace n) (j : Fin n) : dualCol y j = y (.inl j) := rfl
/-- Extended row dual multiplier $r_i = y_{\mathrm{inr}\, i}$ for $i < n - 1$ and $r_{n-1} = 0$. -/
def dualRow (y : DualSpace n) (i : Fin n) : ℝ :=
  if h : i.1 < n - 1 then y (.inr ⟨i.1, h⟩) else 0
theorem dualRow_def (y : DualSpace n) (i : Fin n) :
    dualRow y i = if h : i.1 < n - 1 then y (.inr ⟨i.1, h⟩) else 0 := rfl
theorem dualRow_of_lt (y : DualSpace n) {i : Fin n} (h : i.1 < n - 1) :
    dualRow y i = y (.inr ⟨i.1, h⟩) := dite_eq_left h
theorem dualRow_of_ge (y : DualSpace n) {i : Fin n} (h : n - 1 ≤ i.1) :
    dualRow y i = 0 := dite_eq_right (Nat.not_lt.mpr h)
@[simp, grind =] theorem dualRow_last [NeZero n] (y : DualSpace n) :
    dualRow y ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ = 0 := dualRow_of_ge y le_rfl

/-- Constructs $y = (c, r) \in \mathrm{DualSpace}\, n$ from column and reduced row multipliers. -/
def mkDual (c : Fin n → ℝ) (r : Fin (n - 1) → ℝ) : DualSpace n := WithLp.toLp 2 (Sum.elim c r)
section MkDualAPI
variable (c : Fin n → ℝ) (r : Fin (n - 1) → ℝ)
theorem mkDual_def : mkDual c r = WithLp.toLp 2 (Sum.elim c r) := rfl
@[simp, grind =] theorem mkDual_apply_inl (j : Fin n) : mkDual c r (.inl j) = c j := rfl
@[simp, grind =] theorem mkDual_apply_inr (i : Fin (n - 1)) : mkDual c r (.inr i) = r i := rfl
@[simp, grind =] theorem dualCol_mkDual (j : Fin n) : dualCol (mkDual c r) j = c j := rfl
@[simp, grind =] theorem dualRow_mkDual_of_lt {i : Fin n} (h : i.1 < n - 1) :
    dualRow (mkDual c r) i = r ⟨i.1, h⟩ := dite_eq_left h
end MkDualAPI
@[simp, grind =] theorem mkDual_eta (y : DualSpace n) :
    mkDual (dualCol y) (fun i ↦ y (.inr i)) = y := by ext (j | i) <;> rfl

section DualColRowAPI
variable (y₁ y₂ : DualSpace n) (a : ℝ) (j : Fin n) (i : Fin n)

@[simp, grind =] theorem dualCol_add : dualCol (y₁ + y₂) j = dualCol y₁ j + dualCol y₂ j := rfl
@[simp, grind =] theorem dualCol_sub : dualCol (y₁ - y₂) j = dualCol y₁ j - dualCol y₂ j := rfl
@[simp, grind =] theorem dualCol_neg : dualCol (-y₁) j = -dualCol y₁ j := rfl
@[simp, grind =] theorem dualCol_smul : dualCol (a • y₁) j = a * dualCol y₁ j := rfl
@[simp, grind =] theorem dualCol_zero : dualCol (0 : DualSpace n) j = 0 := rfl
@[simp, grind =] theorem dualRow_add : dualRow (y₁ + y₂) i = dualRow y₁ i + dualRow y₂ i := by
  dsimp only [dualRow]; split_ifs <;> [rfl; exact (add_zero 0).symm]
@[simp, grind =] theorem dualRow_sub : dualRow (y₁ - y₂) i = dualRow y₁ i - dualRow y₂ i := by
  dsimp only [dualRow]; split_ifs <;> [rfl; exact (sub_zero 0).symm]
@[simp, grind =] theorem dualRow_neg : dualRow (-y₁) i = -dualRow y₁ i := by
  dsimp only [dualRow]; split_ifs <;> [rfl; exact neg_zero.symm]
@[simp, grind =] theorem dualRow_smul : dualRow (a • y₁) i = a * dualRow y₁ i := by
  dsimp only [dualRow]; split_ifs <;> [rfl; exact (mul_zero a).symm]
@[simp, grind =] theorem dualRow_zero : dualRow (0 : DualSpace n) i = 0 := by
  dsimp only [dualRow]; split_ifs <;> rfl
end DualColRowAPI

/-- Extensionality on `DualSpace n` via `dualCol` and `dualRow`. -/
theorem dualSpace_ext {y₁ y₂ : DualSpace n} (hcol : ∀ j : Fin n, dualCol y₁ j = dualCol y₂ j)
    (hrow : ∀ i : Fin n, dualRow y₁ i = dualRow y₂ i) : y₁ = y₂ := by
  ext (j | i)
  · exact hcol j
  · have h := hrow ⟨i.1, by omega⟩; rwa [dualRow_of_lt y₁ i.2, dualRow_of_lt y₂ i.2] at h

end Spaces

/-! ### Full and reduced assignment operators and doubly stochastic feasible set -/

section Constraints

/-- Full assignment operator $\bar{A}$ evaluating column sums on `.inl` and row sums on `.inr`. -/
noncomputable def fullConstraintOp (n : ℕ) : PrimalSpace n →L[ℝ] FullDualSpace n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun k ↦ match k with
        | .inl j => ∑ i : Fin n, x (i, j) | .inr i => ∑ j : Fin n, x (i, j)
      map_add' := fun _ _ ↦ by ext (j | i) <;> simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext (j | i) <;> simp [Finset.mul_sum] }
theorem fullConstraintOp_def (n : ℕ) :
    (fullConstraintOp n : PrimalSpace n → FullDualSpace n) = fun x ↦
      WithLp.toLp 2 fun k ↦ match k with
        | .inl j => ∑ i : Fin n, x (i, j) | .inr i => ∑ j : Fin n, x (i, j) := rfl

/-- Reduced assignment operator $A$ retaining $n$ column sums and the first $n - 1$ row sums. -/
noncomputable def constraintOp (n : ℕ) : PrimalSpace n →L[ℝ] DualSpace n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun k ↦ match k with
        | .inl j => ∑ i : Fin n, x (i, j) | .inr i => ∑ j : Fin n, x (⟨i.1, by omega⟩, j)
      map_add' := fun _ _ ↦ by ext (j | i) <;> simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext (j | i) <;> simp [Finset.mul_sum] }
theorem constraintOp_def (n : ℕ) :
    (constraintOp n : PrimalSpace n → DualSpace n) = fun x ↦
      WithLp.toLp 2 fun k ↦ match k with
        | .inl j => ∑ i : Fin n, x (i, j) | .inr i => ∑ j : Fin n, x (⟨i.1, by omega⟩, j) := rfl

/-- All-ones right-hand side vector $b = e \in \mathrm{DualSpace}\, n$. -/
def dualOnes (n : ℕ) : DualSpace n := WithLp.toLp 2 fun _ ↦ 1
theorem dualOnes_def (n : ℕ) : dualOnes n = WithLp.toLp 2 fun _ ↦ 1 := rfl
/-- All-ones right-hand side vector $\bar{e} \in \mathrm{FullDualSpace}\, n$. -/
def fullDualOnes (n : ℕ) : FullDualSpace n := WithLp.toLp 2 fun _ ↦ 1
theorem fullDualOnes_def (n : ℕ) : fullDualOnes n = WithLp.toLp 2 fun _ ↦ 1 := rfl

variable {n : ℕ}

section ConstraintApply
variable (x : PrimalSpace n)
@[simp, grind =] theorem fullConstraintOp_apply_inl (j : Fin n) :
    fullConstraintOp n x (.inl j) = ∑ i : Fin n, x (i, j) := rfl
@[simp, grind =] theorem fullConstraintOp_apply_inr (i : Fin n) :
    fullConstraintOp n x (.inr i) = ∑ j : Fin n, x (i, j) := rfl
@[simp, grind =] theorem constraintOp_apply_inl (j : Fin n) :
    constraintOp n x (.inl j) = ∑ i : Fin n, x (i, j) := rfl
@[simp, grind =] theorem constraintOp_apply_inr (i : Fin (n - 1)) :
    constraintOp n x (.inr i) = ∑ j : Fin n, x (⟨i.1, by omega⟩, j) := rfl
@[simp, grind =] theorem dualCol_constraintOp (j : Fin n) :
    dualCol (constraintOp n x) j = ∑ i : Fin n, x (i, j) := rfl
end ConstraintApply
@[simp, grind =] theorem dualOnes_apply (k : Fin n ⊕ Fin (n - 1)) : dualOnes n k = 1 := rfl
@[simp, grind =] theorem dualCol_dualOnes (j : Fin n) : dualCol (dualOnes n) j = 1 := rfl
@[simp, grind =] theorem fullDualOnes_apply (k : Fin n ⊕ Fin n) : fullDualOnes n k = 1 := rfl

private theorem sum_dualRow_mul (y : DualSpace n) (g : Fin n → ℝ) :
    ∑ i : Fin n, dualRow y i * g i =
      ∑ i' : Fin (n - 1), y (.inr i') * g ⟨i'.1, by omega⟩ := by
  let castRow : Fin (n - 1) → Fin n := fun i' ↦ ⟨i'.1, by omega⟩
  let emb : Fin (n - 1) ↪ Fin n :=
    ⟨castRow, fun (a b : Fin (n - 1)) h ↦ Fin.ext (by simpa [castRow] using congrArg Fin.val h)⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun i' _ ↦ by
      change dualRow y (castRow i') * g (castRow i') = _; rw [dualRow_of_lt y i'.2]
  · intro i _ hi
    have hge : n - 1 ≤ i.1 := by
      by_contra hlt
      exact hi (Finset.mem_map.mpr ⟨⟨i.1, Nat.lt_of_not_ge hlt⟩, Finset.mem_univ _, rfl⟩)
    rw [dualRow_of_ge y hge, zero_mul]

/-- Adjoint formula $(A^T y)_{ij} = r_i + c_j$, where $r_{n-1} = 0$. -/
@[simp, grind =] theorem constraintOp_adjoint_apply (y : DualSpace n) (p : Fin n × Fin n) :
    ((constraintOp n).adjoint y) p = dualRow y p.1 + dualCol y p.2 := by
  let w : PrimalSpace n := WithLp.toLp 2 fun q ↦ dualRow y q.1 + dualCol y q.2
  suffices (constraintOp n).adjoint y = w by rw [this]
  refine ext_inner_left ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [RCLike.inner_apply, conj_trivial, constraintOp_apply_inl, constraintOp_apply_inr, w]
  have hsplit :
      ∑ i : Fin n, ∑ j : Fin n, (dualRow y i + dualCol y j) * x (i, j) =
        (∑ i : Fin n, dualRow y i * ∑ j : Fin n, x (i, j)) +
          ∑ j : Fin n, y (.inl j) * ∑ i : Fin n, x (i, j) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j ↦ dualCol y j * x (i, j))]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsplit, sum_dualRow_mul y (fun i ↦ ∑ j : Fin n, x (i, j)), add_comm]

/-- Equivalence of the reduced system $Ax = b$ and the full assignment system $\bar{A}x = \bar{e}$.
-/
theorem constraintOp_eq_dualOnes_iff_fullConstraintOp (x : PrimalSpace n) :
    constraintOp n x = dualOnes n ↔ fullConstraintOp n x = fullDualOnes n := by
  refine ⟨fun hc ↦ ?_, fun hf ↦ ?_⟩
  · have hcol (j : Fin n) : ∑ i : Fin n, x (i, j) = 1 := by
      simpa using congrArg (fun v : DualSpace n ↦ v (.inl j)) hc
    have hrow_lt {i : Fin n} (hi : i.1 < n - 1) : ∑ j : Fin n, x (i, j) = 1 := by
      simpa using congrArg (fun v : DualSpace n ↦ v (.inr ⟨i.1, hi⟩)) hc
    ext (j | i)
    · exact hcol j
    · simp only [fullConstraintOp_apply_inr, fullDualOnes_apply]
      by_cases hi : i.1 < n - 1
      · exact hrow_lt hi
      · have hpos : 1 ≤ n := Nat.one_le_of_lt i.2
        have herase : ∀ k ∈ Finset.univ.erase i, ∑ j : Fin n, x (k, j) = 1 := fun k hk ↦ by
          have hne : k.1 ≠ i.1 := fun hv ↦ (Finset.ne_of_mem_erase hk) (Fin.ext hv)
          exact hrow_lt (by omega)
        have htotal : ∑ k : Fin n, ∑ j : Fin n, x (k, j) = n := by
          rw [Finset.sum_comm]; simp [hcol]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_congr rfl herase,
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
          nsmul_one, Nat.cast_sub hpos, Nat.cast_one] at htotal
        linarith
  · ext (j | i)
    · exact congrArg (fun v : FullDualSpace n ↦ v (.inl j)) hf
    · exact congrArg (fun v : FullDualSpace n ↦ v (.inr ⟨i.1, by omega⟩)) hf

/-- Vectorized feasible-region characterization: $X$ is doubly stochastic iff $A\,\mathrm{vec}(X)=b$
and $X \ge 0$. -/
theorem mem_doublyStochastic_iff_constraintOp (X : Matrix (Fin n) (Fin n) ℝ) :
    X ∈ doublyStochastic ℝ (Fin n) ↔
      constraintOp n (toVec X) = dualOnes n ∧ ∀ i j, 0 ≤ X i j := by
  rw [mem_doublyStochastic_iff_sum, constraintOp_eq_dualOnes_iff_fullConstraintOp]
  have hfull : fullConstraintOp n (toVec X) = fullDualOnes n ↔
      (∀ i : Fin n, ∑ j : Fin n, X i j = 1) ∧ ∀ j : Fin n, ∑ i : Fin n, X i j = 1 := by
    rw [PiLp.ext_iff, Sum.forall]; exact and_comm
  rw [hfull]; tauto

/-- Uniform $n \times n$ matrix with all entries equal to $n^{-1}$. -/
noncomputable def uniformDoublyStochastic (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ _ ↦ (n : ℝ)⁻¹
theorem uniformDoublyStochastic_def (n : ℕ) :
    uniformDoublyStochastic n = Matrix.of fun _ _ ↦ (n : ℝ)⁻¹ := rfl
@[simp, grind =] theorem uniformDoublyStochastic_apply (n : ℕ) (i j : Fin n) :
    uniformDoublyStochastic n i j = (n : ℝ)⁻¹ := rfl

theorem uniformDoublyStochastic_mem_doublyStochastic (n : ℕ) :
    uniformDoublyStochastic n ∈ doublyStochastic ℝ (Fin n) := by
  rw [mem_doublyStochastic_iff_sum]
  have hsum (i : Fin n) : ∑ _ : Fin n, (n : ℝ)⁻¹ = 1 := by
    have hn : (n : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero fun h ↦ Fin.elim0 (h ▸ i)).ne'
    simp [hn]
  exact ⟨fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n), hsum, hsum⟩

theorem uniformDoublyStochastic_pos (i j : Fin n) : 0 < uniformDoublyStochastic n i j :=
  inv_pos.mpr (Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.2))

/-- Full column rank of $A^T$: `(constraintOp n).adjoint` is injective. -/
theorem constraintOp_adjoint_injective : Function.Injective (constraintOp n).adjoint := by
  intro y₁ y₂ h
  set d : DualSpace n := y₁ - y₂
  have h0 : (constraintOp n).adjoint d = 0 := by rw [map_sub, h, sub_self]
  suffices d = 0 from sub_eq_zero.mp this
  rcases eq_or_ne n 0 with rfl | hn
  · ext (j | i) <;> [exact Fin.elim0 j; exact Fin.elim0 i]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    let ilast : Fin n := ⟨n - 1, Nat.sub_lt hpos zero_lt_one⟩
    let j₀ : Fin n := ⟨0, hpos⟩
    have hlast : dualRow d ilast = 0 := dualRow_of_ge d le_rfl
    have hcol (j : Fin n) : dualCol d j = 0 := by
      simpa [hlast] using congrArg (fun v : PrimalSpace n ↦ v (ilast, j)) h0
    exact dualSpace_ext hcol fun i ↦ by
      simpa [hcol j₀] using congrArg (fun v : PrimalSpace n ↦ v (i, j₀)) h0

/-- Full row rank of the reduced assignment operator $A$: `constraintOp n` is surjective. -/
theorem constraintOp_surjective (n : ℕ) : Function.Surjective (constraintOp n) := by
  intro y
  let R : Submodule ℝ (DualSpace n) := LinearMap.range (constraintOp n).toLinearMap
  have hne : (R : Set (DualSpace n)).Nonempty := ⟨0, R.zero_mem⟩
  have hcomp : IsComplete (R : Set (DualSpace n)) := R.isClosed_of_finiteDimensional.isComplete
  set p := GameTheory.hilbertProjection (R : Set (DualSpace n)) hne hcomp R.convex y
  have hpR : p ∈ R := GameTheory.hilbertProjection_mem _ hne hcomp R.convex y
  have hadj0 : (constraintOp n).adjoint (y - p) = 0 := ext_inner_right ℝ fun x ↦ by
    rw [inner_zero_left, ContinuousLinearMap.adjoint_inner_left]
    have h1 := GameTheory.inner_hilbertProjection_le_zero hne hcomp R.convex y
      (R.add_mem hpR ⟨x, rfl⟩)
    have h2 := GameTheory.inner_hilbertProjection_le_zero hne hcomp R.convex y
      (R.sub_mem hpR ⟨x, rfl⟩)
    rw [add_sub_cancel_left] at h1; rw [sub_sub_cancel_left, inner_neg_right] at h2
    exact le_antisymm h1 (neg_nonpos.mp h2)
  exact sub_eq_zero.mp (constraintOp_adjoint_injective (by rw [hadj0, map_zero])) ▸ hpR

end Constraints

/-! ### Orthant projections, dual matrices, dual residual, and KKT optimality -/

section Optimality

variable {n : ℕ}

/-- Metric projection $v_+$ onto the nonnegative orthant $\mathbb{R}_+^{n \times n}$. -/
def posPartVec (v : PrimalSpace n) : PrimalSpace n := WithLp.toLp 2 fun p ↦ max (v p) 0
/-- Nonpositive-part projection $v_- = (-v)_+$ onto $\mathbb{R}_+^{n \times n}$. -/
def negPartVec (v : PrimalSpace n) : PrimalSpace n := WithLp.toLp 2 fun p ↦ max (-v p) 0

section PosNegAPI
variable (v : PrimalSpace n) (p : Fin n × Fin n)
theorem posPartVec_def : posPartVec v = WithLp.toLp 2 fun p ↦ max (v p) 0 := rfl
theorem negPartVec_def : negPartVec v = WithLp.toLp 2 fun p ↦ max (-v p) 0 := rfl
@[simp, grind =] theorem posPartVec_apply : posPartVec v p = max (v p) 0 := rfl
@[simp, grind =] theorem negPartVec_apply : negPartVec v p = max (-v p) 0 := rfl
theorem posPartVec_nonneg : 0 ≤ posPartVec v p := le_max_right _ _
theorem negPartVec_nonneg : 0 ≤ negPartVec v p := le_max_right _ _
@[simp, grind =] theorem posPartVec_sub_negPartVec : posPartVec v - negPartVec v = v := by
  ext q; simp only [PiLp.sub_apply, posPartVec_apply, negPartVec_apply]
  rcases le_total 0 (v q) with h | h <;>
    [rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero];
      rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]]
@[grind =] theorem posPartVec_mul_negPartVec : posPartVec v p * negPartVec v p = 0 := by
  simp only [posPartVec_apply, negPartVec_apply]
  rcases le_total 0 (v p) with h | h <;> [rw [max_eq_right (neg_nonpos.mpr h), mul_zero];
    rw [max_eq_right h, zero_mul]]
@[simp, grind =] theorem inner_posPartVec_negPartVec : ⟪posPartVec v, negPartVec v⟫ = 0 := by
  rw [PiLp.inner_apply]
  exact Finset.sum_eq_zero fun q _ ↦ by simpa [mul_comm] using posPartVec_mul_negPartVec v q
end PosNegAPI

theorem eq_posPartVec_and_negPartVec_iff {v x z : PrimalSpace n} :
    (x = posPartVec v ∧ z = negPartVec v) ↔
      (x - z = v ∧ (∀ p, 0 ≤ x p) ∧ (∀ p, 0 ≤ z p) ∧ ⟪x, z⟫ = 0) := by
  refine ⟨fun ⟨hx, hz⟩ ↦ ?_, fun ⟨hsub, hx, hz, hinner⟩ ↦ ?_⟩
  · subst hx hz
    exact ⟨posPartVec_sub_negPartVec v, posPartVec_nonneg v, negPartVec_nonneg v,
      inner_posPartVec_negPartVec v⟩
  · rw [PiLp.inner_apply] at hinner
    have hcomp (p : Fin n × Fin n) : z p * x p = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ mul_nonneg (hz q) (hx q)).mp hinner p
        (Finset.mem_univ p)
    have hvp (p : Fin n × Fin n) : v p = x p - z p := by
      simpa using (congrArg (fun w : PrimalSpace n ↦ w p) hsub).symm
    constructor <;> ext p <;> simp only [posPartVec_apply, negPartVec_apply, hvp p, neg_sub] <;>
      rcases mul_eq_zero.mp (hcomp p) with hzp | hxp
    · rw [hzp, sub_zero, max_eq_left (hx p)]
    · rw [hxp, zero_sub, max_eq_right (neg_nonpos.mpr (hz p))]
    · rw [hzp, zero_sub, max_eq_right (neg_nonpos.mpr (hx p))]
    · rw [hxp, sub_zero, max_eq_left (hz p)]

/-- Explicit bridge identifying `posPartVec` with `Optimization.projSignedCone Finset.univ ∅`. -/
theorem posPartVec_eq_projSignedCone (n : ℕ) :
    posPartVec (n := n) = Optimization.projSignedCone (Finset.univ : Finset (Fin n × Fin n)) ∅ := by
  ext v p; rw [posPartVec_apply, Optimization.projSignedCone_apply]; simp [max_comm]

/-- Unprojected dual matrix $Y(y) = \mathrm{Mat}(\hat{x} + A^T y)$. -/
noncomputable def dualMatrix (XHat : Matrix (Fin n) (Fin n) ℝ) (y : DualSpace n) :
    Matrix (Fin n) (Fin n) ℝ := toMat (toVec XHat + (constraintOp n).adjoint y)
/-- Primal matrix candidate $X(y) = \mathrm{Mat}(\hat{x} + A^T y)_+$ induced by dual vector $y$. -/
noncomputable def primalFromDual (XHat : Matrix (Fin n) (Fin n) ℝ) (y : DualSpace n) :
    Matrix (Fin n) (Fin n) ℝ := toMat (posPartVec (toVec XHat + (constraintOp n).adjoint y))
/-- Dual nonnegativity slack matrix $Z(y) = \mathrm{Mat}(\hat{x} + A^T y)_-$. -/
noncomputable def dualSlackFromDual (XHat : Matrix (Fin n) (Fin n) ℝ) (y : DualSpace n) :
    Matrix (Fin n) (Fin n) ℝ := toMat (negPartVec (toVec XHat + (constraintOp n).adjoint y))
/-- Nonsmooth dual optimality residual $F(y) = A(\hat{x} + A^T y)_+ - b$ on `DualSpace n`. -/
noncomputable def dualResidual (XHat : Matrix (Fin n) (Fin n) ℝ) (y : DualSpace n) : DualSpace n :=
  constraintOp n (posPartVec (toVec XHat + (constraintOp n).adjoint y)) - dualOnes n
/-- Optimality predicate stating that $X^*$ is a nearest doubly stochastic matrix to $\hat{X}$ in
the Frobenius norm. -/
def IsNearestDoublyStochastic (XHat XStar : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  XStar ∈ doublyStochastic ℝ (Fin n) ∧
    ∀ X ∈ doublyStochastic ℝ (Fin n), ‖toVec (XStar - XHat)‖ ≤ ‖toVec (X - XHat)‖

section DualMatrixAPI
variable (XHat XStar : Matrix (Fin n) (Fin n) ℝ) (y : DualSpace n)

theorem dualMatrix_def : dualMatrix XHat y = toMat (toVec XHat + (constraintOp n).adjoint y) := rfl
theorem primalFromDual_def :
    primalFromDual XHat y = toMat (posPartVec (toVec XHat + (constraintOp n).adjoint y)) := rfl
theorem dualSlackFromDual_def :
    dualSlackFromDual XHat y = toMat (negPartVec (toVec XHat + (constraintOp n).adjoint y)) := rfl
theorem dualResidual_def :
    dualResidual XHat y =
      constraintOp n (posPartVec (toVec XHat + (constraintOp n).adjoint y)) - dualOnes n := rfl
theorem isNearestDoublyStochastic_def :
    IsNearestDoublyStochastic XHat XStar =
      (XStar ∈ doublyStochastic ℝ (Fin n) ∧
        ∀ X ∈ doublyStochastic ℝ (Fin n), ‖toVec (XStar - XHat)‖ ≤ ‖toVec (X - XHat)‖) := rfl
@[simp, grind =] theorem isNearestDoublyStochastic_iff :
    IsNearestDoublyStochastic XHat XStar ↔
      XStar ∈ doublyStochastic ℝ (Fin n) ∧
        ∀ X ∈ doublyStochastic ℝ (Fin n), ‖toVec (XStar - XHat)‖ ≤ ‖toVec (X - XHat)‖ := Iff.rfl

@[simp, grind =] theorem toVec_dualMatrix :
    toVec (dualMatrix XHat y) = toVec XHat + (constraintOp n).adjoint y := toVec_toMat _
@[simp, grind =] theorem toVec_primalFromDual :
    toVec (primalFromDual XHat y) = posPartVec (toVec XHat + (constraintOp n).adjoint y) :=
  toVec_toMat _
@[simp, grind =] theorem toVec_dualSlackFromDual :
    toVec (dualSlackFromDual XHat y) = negPartVec (toVec XHat + (constraintOp n).adjoint y) :=
  toVec_toMat _

@[simp, grind =] theorem dualMatrix_apply (i j : Fin n) :
    dualMatrix XHat y i j = XHat i j + dualRow y i + dualCol y j := by
  simp [dualMatrix_def, add_assoc]
theorem dualMatrix_apply_ite (i j : Fin n) :
    dualMatrix XHat y i j =
      if h : i.1 < n - 1 then XHat i j + y (.inr ⟨i.1, h⟩) + y (.inl j)
      else XHat i j + y (.inl j) := by
  rw [dualMatrix_apply, dualRow_def, dualCol_def]; split_ifs <;> ring

@[simp, grind =] theorem primalFromDual_apply (i j : Fin n) :
    primalFromDual XHat y i j = max (XHat i j + dualRow y i + dualCol y j) 0 := by
  simp [primalFromDual_def, add_assoc]
theorem primalFromDual_apply_ite (i j : Fin n) :
    primalFromDual XHat y i j =
      if h : i.1 < n - 1 then max (XHat i j + y (.inr ⟨i.1, h⟩) + y (.inl j)) 0
      else max (XHat i j + y (.inl j)) 0 := by
  rw [primalFromDual_apply, dualRow_def, dualCol_def]; split_ifs <;> [rfl; rw [add_zero]]

@[simp, grind =] theorem dualSlackFromDual_apply (i j : Fin n) :
    dualSlackFromDual XHat y i j = max (-(XHat i j + dualRow y i + dualCol y j)) 0 := by
  simp [dualSlackFromDual_def, add_assoc]
theorem primalFromDual_nonneg (i j : Fin n) : 0 ≤ primalFromDual XHat y i j := by
  rw [primalFromDual_apply]; exact le_max_right _ _
theorem dualSlackFromDual_nonneg (i j : Fin n) : 0 ≤ dualSlackFromDual XHat y i j := by
  rw [dualSlackFromDual_apply]; exact le_max_right _ _
@[simp, grind =] theorem primalFromDual_sub_dualSlackFromDual :
    primalFromDual XHat y - dualSlackFromDual XHat y = dualMatrix XHat y := by
  apply toVec_injective
  rw [toVec_sub, toVec_primalFromDual, toVec_dualSlackFromDual, toVec_dualMatrix,
    posPartVec_sub_negPartVec]

@[simp, grind =] theorem dualResidual_apply_inl (j : Fin n) :
    dualResidual XHat y (.inl j) =
      (∑ i : Fin n, max (XHat i j + dualRow y i + dualCol y j) 0) - 1 := by
  simp [dualResidual_def, add_assoc]
@[simp, grind =] theorem dualResidual_apply_inr (i : Fin (n - 1)) :
    dualResidual XHat y (.inr i) =
      (∑ j : Fin n, max (XHat ⟨i.1, by omega⟩ j + y (.inr i) + dualCol y j) 0) - 1 := by
  simp only [dualResidual_def, PiLp.sub_apply, constraintOp_apply_inr, posPartVec_apply,
    PiLp.add_apply, toVec_apply, constraintOp_adjoint_apply, dualOnes_apply, ← add_assoc]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  change max (XHat ⟨i.1, _⟩ j + dualRow y ⟨i.1, _⟩ + dualCol y j) 0 = _; rw [dualRow_of_lt y i.2]

theorem dualResidual_eq_zero_iff_primalFromDual_mem_doublyStochastic :
    dualResidual XHat y = 0 ↔ primalFromDual XHat y ∈ doublyStochastic ℝ (Fin n) := by
  rw [dualResidual_def, sub_eq_zero, mem_doublyStochastic_iff_constraintOp, toVec_primalFromDual]
  exact ⟨fun h ↦ ⟨h, primalFromDual_nonneg XHat y⟩, fun h ↦ h.1⟩

end DualMatrixAPI

theorem isNearestDoublyStochastic_iff_vec_half_sq (XHat XStar : Matrix (Fin n) (Fin n) ℝ) :
    IsNearestDoublyStochastic XHat XStar ↔
      (constraintOp n (toVec XStar) = dualOnes n ∧ ∀ p, 0 ≤ toVec XStar p) ∧
        ∀ x : PrimalSpace n, (constraintOp n x = dualOnes n ∧ ∀ p, 0 ≤ x p) →
          (1 / 2 : ℝ) * ‖toVec XStar - toVec XHat‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖x - toVec XHat‖ ^ 2 := by
  rw [isNearestDoublyStochastic_iff, mem_doublyStochastic_iff_constraintOp]
  have hnn (X : Matrix (Fin n) (Fin n) ℝ) : (∀ i j, 0 ≤ X i j) ↔ ∀ p, 0 ≤ toVec X p :=
    ⟨fun h ⟨i, j⟩ ↦ h i j, fun h i j ↦ h (i, j)⟩
  rw [hnn XStar]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h X hX ↦ ?_⟩
  · have hle := h (toMat x) (by
      rw [mem_doublyStochastic_iff_constraintOp, toVec_toMat]
      exact ⟨hx.1, fun i j ↦ hx.2 (i, j)⟩)
    rw [toVec_sub, toVec_sub, toVec_toMat] at hle
    linarith [pow_le_pow_left₀ (norm_nonneg _) hle 2]
  · rw [mem_doublyStochastic_iff_constraintOp, hnn X] at hX
    have hle := h (toVec X) hX
    rw [toVec_sub, toVec_sub]; exact le_of_sq_le_sq (by linarith) (norm_nonneg _)

private abbrev dsHalfspaceIdx (n : ℕ) : Type :=
  (Fin n ⊕ Fin (n - 1)) ⊕ (Fin n ⊕ Fin (n - 1)) ⊕ (Fin n × Fin n)
private noncomputable def dsHalfspaceNormal (n : ℕ) : dsHalfspaceIdx n → PrimalSpace n
  | .inl k => (constraintOp n).adjoint (EuclideanSpace.single k 1)
  | .inr (.inl k) => -(constraintOp n).adjoint (EuclideanSpace.single k 1)
  | .inr (.inr p) => -EuclideanSpace.single p 1
private def dsHalfspaceRhs (n : ℕ) : dsHalfspaceIdx n → ℝ
  | .inl _ => 1 | .inr (.inl _) => -1 | .inr (.inr _) => 0
private noncomputable def dsPolyhedron (n : ℕ) : Set (PrimalSpace n) :=
  {x | ∀ idx : dsHalfspaceIdx n, ⟪dsHalfspaceNormal n idx, x⟫ ≤ dsHalfspaceRhs n idx}
private theorem isConvexPolyhedron_dsPolyhedron (n : ℕ) :
    TauCeti.IsConvexPolyhedron (dsPolyhedron n) :=
  TauCeti.isConvexPolyhedron_halfspaceInter (dsHalfspaceNormal n) (dsHalfspaceRhs n)
private theorem mem_dsPolyhedron_iff (x : PrimalSpace n) :
    x ∈ dsPolyhedron n ↔ constraintOp n x = dualOnes n ∧ ∀ p, 0 ≤ x p := by
  rw [dsPolyhedron, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨?_, fun p ↦ ?_⟩, fun ⟨hc, hnn⟩ idx ↦ ?_⟩
  · ext k; have h1 := h (.inl k); have h2 := h (.inr (.inl k))
    simp only [dsHalfspaceNormal, dsHalfspaceRhs, ContinuousLinearMap.adjoint_inner_left,
      inner_neg_left, EuclideanSpace.inner_single_left, conj_trivial, one_mul,
      dualOnes_apply] at h1 h2 ⊢; linarith
  · have h3 := h (.inr (.inr p))
    simp only [dsHalfspaceNormal, dsHalfspaceRhs, inner_neg_left,
      EuclideanSpace.inner_single_left, conj_trivial, one_mul] at h3; linarith
  · rcases idx with k | k | p
    · simp [dsHalfspaceNormal, dsHalfspaceRhs, ContinuousLinearMap.adjoint_inner_left,
        EuclideanSpace.inner_single_left, hc]
    · simp [dsHalfspaceNormal, dsHalfspaceRhs, ContinuousLinearMap.adjoint_inner_left,
        EuclideanSpace.inner_single_left, hc]
    · have hp := hnn p; simp only [dsHalfspaceNormal, dsHalfspaceRhs, inner_neg_left,
        EuclideanSpace.inner_single_left, conj_trivial, one_mul]; linarith
private theorem mem_dsPolyhedron_iff_toMat (x : PrimalSpace n) :
    x ∈ dsPolyhedron n ↔ toMat x ∈ doublyStochastic ℝ (Fin n) := by
  rw [mem_dsPolyhedron_iff, mem_doublyStochastic_iff_constraintOp, toVec_toMat]
  exact and_congr_right fun _ ↦ ⟨fun h i j ↦ h (i, j), fun h ⟨i, j⟩ ↦ h i j⟩
private theorem nonempty_dsPolyhedron (n : ℕ) : (dsPolyhedron n).Nonempty :=
  ⟨toVec (uniformDoublyStochastic n), by
    rw [mem_dsPolyhedron_iff_toMat, toMat_toVec]
    exact uniformDoublyStochastic_mem_doublyStochastic n⟩

private theorem isNearestDoublyStochastic_iff_toVec_eq_proj
    (XHat XStar : Matrix (Fin n) (Fin n) ℝ) :
    IsNearestDoublyStochastic XHat XStar ↔
      toVec XStar = GameTheory.hilbertProjection (dsPolyhedron n) (nonempty_dsPolyhedron n)
        (isConvexPolyhedron_dsPolyhedron n).isClosed.isComplete
        (isConvexPolyhedron_dsPolyhedron n).convex (toVec XHat) := by
  set p := GameTheory.hilbertProjection (dsPolyhedron n) (nonempty_dsPolyhedron n)
    (isConvexPolyhedron_dsPolyhedron n).isClosed.isComplete
    (isConvexPolyhedron_dsPolyhedron n).convex (toVec XHat)
  have hpP : p ∈ dsPolyhedron n := GameTheory.hilbertProjection_mem _ _ _ _ _
  have hpythag (y : PrimalSpace n) (hy : y ∈ dsPolyhedron n) :
      ‖p - toVec XHat‖ ^ 2 + ‖y - p‖ ^ 2 ≤ ‖y - toVec XHat‖ ^ 2 := by
    have hvi := GameTheory.inner_hilbertProjection_le_zero (nonempty_dsPolyhedron n)
      (isConvexPolyhedron_dsPolyhedron n).isClosed.isComplete
      (isConvexPolyhedron_dsPolyhedron n).convex (toVec XHat) hy
    rw [show y - toVec XHat = (y - p) + (p - toVec XHat) by abel, norm_add_sq_real,
      show ⟪y - p, p - toVec XHat⟫ = -⟪toVec XHat - p, y - p⟫ by
        rw [real_inner_comm, ← inner_neg_left]; congr 1; abel]
    linarith
  refine ⟨fun ⟨hmem, hmin⟩ ↦ ?_, fun hxp ↦ ⟨?_, fun X hX ↦ ?_⟩⟩
  · have hxP : toVec XStar ∈ dsPolyhedron n := by rwa [mem_dsPolyhedron_iff_toMat, toMat_toVec]
    have hle := hmin (toMat p) ((mem_dsPolyhedron_iff_toMat p).mp hpP)
    rw [toVec_sub, toVec_sub, toVec_toMat] at hle
    have hzero : ‖toVec XStar - p‖ ^ 2 ≤ 0 := by
      linarith [hpythag (toVec XStar) hxP, pow_le_pow_left₀ (norm_nonneg _) hle 2]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hzero (sq_nonneg _))))
  · have : toVec XStar ∈ dsPolyhedron n := hxp ▸ hpP
    rwa [mem_dsPolyhedron_iff_toMat, toMat_toVec] at this
  · have hyP : toVec X ∈ dsPolyhedron n := by rwa [mem_dsPolyhedron_iff_toMat, toMat_toVec]
    rw [toVec_sub, toVec_sub, hxp]
    exact le_of_sq_le_sq (by linarith [hpythag (toVec X) hyP, sq_nonneg ‖toVec X - p‖])
      (norm_nonneg _)

/-- Unique existence of the nearest doubly stochastic matrix to $\hat{X}$. -/
theorem existsUnique_nearestDoublyStochastic (XHat : Matrix (Fin n) (Fin n) ℝ) :
    ∃! XStar, IsNearestDoublyStochastic XHat XStar := by
  set p := GameTheory.hilbertProjection (dsPolyhedron n) (nonempty_dsPolyhedron n)
    (isConvexPolyhedron_dsPolyhedron n).isClosed.isComplete
    (isConvexPolyhedron_dsPolyhedron n).convex (toVec XHat)
  refine ⟨toMat p, (isNearestDoublyStochastic_iff_toVec_eq_proj XHat (toMat p)).mpr
    (toVec_toMat p), fun X hX ↦ ?_⟩
  have h := (isNearestDoublyStochastic_iff_toVec_eq_proj XHat X).mp hX
  dsimp only [p]; rw [← h, toMat_toVec]

/-- The unique nearest doubly stochastic matrix to $\hat{X} \in \mathbb{R}^{n \times n}$. -/
noncomputable def nearestDoublyStochastic (XHat : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := (existsUnique_nearestDoublyStochastic XHat).choose
section NearestAPI
variable (XHat : Matrix (Fin n) (Fin n) ℝ)
theorem nearestDoublyStochastic_def :
    nearestDoublyStochastic XHat = (existsUnique_nearestDoublyStochastic XHat).choose := rfl
theorem nearestDoublyStochastic_spec :
    IsNearestDoublyStochastic XHat (nearestDoublyStochastic XHat) :=
  (existsUnique_nearestDoublyStochastic XHat).choose_spec.1
theorem nearestDoublyStochastic_mem_doublyStochastic :
    nearestDoublyStochastic XHat ∈ doublyStochastic ℝ (Fin n) :=
  (nearestDoublyStochastic_spec XHat).1
end NearestAPI
theorem nearestDoublyStochastic_eq_iff {XHat XStar : Matrix (Fin n) (Fin n) ℝ} :
    nearestDoublyStochastic XHat = XStar ↔ IsNearestDoublyStochastic XHat XStar :=
  ⟨fun h ↦ h ▸ nearestDoublyStochastic_spec XHat,
    fun h ↦ ((existsUnique_nearestDoublyStochastic XHat).choose_spec.2 XStar h).symm⟩

/-- Karush–Kuhn–Tucker optimality characterization for the nearest doubly stochastic matrix. -/
theorem isNearestDoublyStochastic_iff_kkt (XHat XStar : Matrix (Fin n) (Fin n) ℝ) :
    IsNearestDoublyStochastic XHat XStar ↔
      ∃ (y : DualSpace n) (z : PrimalSpace n),
        toVec XStar - toVec XHat - (constraintOp n).adjoint y - z = 0 ∧
        constraintOp n (toVec XStar) - dualOnes n = 0 ∧
        ⟪z, toVec XStar⟫ = 0 ∧ (∀ p, 0 ≤ toVec XStar p) ∧ (∀ p, 0 ≤ z p) := by
  refine ⟨fun hopt ↦ ?_, fun ⟨y, z, hstat, hfeas, hcomp, hx_nn, hz_nn⟩ ↦ ?_⟩
  · have hx_proj := (isNearestDoublyStochastic_iff_toVec_eq_proj XHat XStar).mp hopt
    have hxP : ∀ idx, ⟪dsHalfspaceNormal n idx, toVec XStar⟫ ≤ dsHalfspaceRhs n idx := by
      change toVec XStar ∈ dsPolyhedron n
      rw [mem_dsPolyhedron_iff_toMat, toMat_toVec]; exact hopt.1
    obtain ⟨c, hc_nonneg, hc_inact, hv_sum⟩ :=
      TauCeti.mem_active_cone_of_forall_inner_le_zero (dsHalfspaceNormal n) (dsHalfspaceRhs n)
        hxP fun w hw ↦ hx_proj ▸ GameTheory.inner_hilbertProjection_le_zero
          (nonempty_dsPolyhedron n) (isConvexPolyhedron_dsPolyhedron n).isClosed.isComplete
          (isConvexPolyhedron_dsPolyhedron n).convex (toVec XHat) hw
    let y : DualSpace n := WithLp.toLp 2 fun k ↦ c (.inr (.inl k)) - c (.inl k)
    let z : PrimalSpace n := WithLp.toLp 2 fun p ↦ c (.inr (.inr p))
    have hx_feas := (mem_dsPolyhedron_iff (toVec XStar)).mp hxP
    refine ⟨y, z, ext_inner_right ℝ fun w ↦ ?_, sub_eq_zero.mpr hx_feas.1, ?_, hx_feas.2,
      fun p ↦ hc_nonneg _⟩
    · rw [inner_zero_left, inner_sub_left, inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
        show ⟪toVec XStar - toVec XHat, w⟫ = -⟪toVec XHat - toVec XStar, w⟫ by
          rw [← inner_neg_left]; congr 1; abel,
        hv_sum, sum_inner, Fintype.sum_sum_type (α₁ := Fin n ⊕ Fin (n - 1)),
        Fintype.sum_sum_type (α₁ := Fin n ⊕ Fin (n - 1)), PiLp.inner_apply, PiLp.inner_apply]
      simp only [dsHalfspaceNormal, real_inner_smul_left, inner_neg_left,
        ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_single_left,
        RCLike.inner_apply, conj_trivial, one_mul, mul_neg, Finset.sum_neg_distrib, y, z,
        mul_comm (w _), mul_comm (constraintOp n w _), sub_mul, Finset.sum_sub_distrib]
      ring
    · rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun p _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, z]
      rcases (hx_feas.2 p).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul]
      · rw [hc_inact _ (by simp only [dsHalfspaceNormal, dsHalfspaceRhs, inner_neg_left,
          EuclideanSpace.inner_single_left, conj_trivial, one_mul]; linarith), mul_zero]
  · rw [isNearestDoublyStochastic_iff_toVec_eq_proj, GameTheory.eq_hilbertProjection_iff]
    refine ⟨(mem_dsPolyhedron_iff _).mpr ⟨sub_eq_zero.mp hfeas, hx_nn⟩, fun w hw ↦ ?_⟩
    have hw_feas := (mem_dsPolyhedron_iff w).mp hw
    have hdiff : toVec XHat - toVec XStar = -(constraintOp n).adjoint y - z := by
      calc toVec XHat - toVec XStar = -(toVec XStar - toVec XHat - (constraintOp n).adjoint y - z)
            - (constraintOp n).adjoint y - z := by abel
        _ = -(constraintOp n).adjoint y - z := by rw [hstat, neg_zero, zero_sub]
    rw [hdiff, inner_sub_left, inner_neg_left, ContinuousLinearMap.adjoint_inner_left, map_sub,
      hw_feas.1, sub_eq_zero.mp hfeas, sub_self, inner_zero_right, neg_zero, zero_sub,
      inner_sub_right, hcomp, sub_zero]
    have hzw : 0 ≤ ⟪z, w⟫ := by
      rw [PiLp.inner_apply]; exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hw_feas.2 p) (hz_nn p)
    linarith

/-- Nonsmooth dual equation characterization of optimality: $X^*$ is optimal iff
$x^* = (\hat{x} + A^T y^*)_+$ and $F(y^*) = 0$ for some $y^* \in \mathrm{DualSpace}\, n$. -/
theorem isNearestDoublyStochastic_iff_exists_dualResidual_eq_zero
    (XHat XStar : Matrix (Fin n) (Fin n) ℝ) :
    IsNearestDoublyStochastic XHat XStar ↔
      ∃ yStar : DualSpace n,
        toVec XStar = posPartVec (toVec XHat + (constraintOp n).adjoint yStar) ∧
        dualResidual XHat yStar = 0 := by
  rw [isNearestDoublyStochastic_iff_kkt]
  refine ⟨fun ⟨y, z, hstat, hfeas, hcomp, hx_nn, hz_nn⟩ ↦ ?_, fun ⟨y, hx_eq, hF⟩ ↦ ?_⟩
  · have hsub : toVec XStar - z = toVec XHat + (constraintOp n).adjoint y := by
      calc toVec XStar - z = (toVec XStar - toVec XHat - (constraintOp n).adjoint y - z) +
            (toVec XHat + (constraintOp n).adjoint y) := by abel
        _ = toVec XHat + (constraintOp n).adjoint y := by rw [hstat, zero_add]
    have heq := (eq_posPartVec_and_negPartVec_iff.mpr
      ⟨hsub, hx_nn, hz_nn, by rw [real_inner_comm, hcomp]⟩).1
    exact ⟨y, heq, by rw [dualResidual_def, ← heq, hfeas]⟩
  · set v := toVec XHat + (constraintOp n).adjoint y
    refine ⟨y, negPartVec v, ?_, by rw [hx_eq, ← dualResidual_def, hF],
      by rw [hx_eq, real_inner_comm, inner_posPartVec_negPartVec],
      fun p ↦ hx_eq ▸ posPartVec_nonneg v p, negPartVec_nonneg v⟩
    calc toVec XStar - toVec XHat - (constraintOp n).adjoint y - negPartVec v
        = (toVec XStar - negPartVec v) - v := by dsimp only [v]; abel
      _ = 0 := by rw [hx_eq, posPartVec_sub_negPartVec, sub_self]

theorem primalFromDual_mem_doublyStochastic_of_dualResidual_eq_zero
    {XHat : Matrix (Fin n) (Fin n) ℝ} {y : DualSpace n} (hy : dualResidual XHat y = 0) :
    primalFromDual XHat y ∈ doublyStochastic ℝ (Fin n) :=
  (dualResidual_eq_zero_iff_primalFromDual_mem_doublyStochastic XHat y).mp hy
/-- Any root $y$ of $F(y) = 0$ recovers the unique nearest doubly stochastic matrix. -/
theorem primalFromDual_eq_nearestDoublyStochastic_of_dualResidual_eq_zero
    {XHat : Matrix (Fin n) (Fin n) ℝ} {y : DualSpace n} (hy : dualResidual XHat y = 0) :
    primalFromDual XHat y = nearestDoublyStochastic XHat := by
  symm
  rw [nearestDoublyStochastic_eq_iff, isNearestDoublyStochastic_iff_exists_dualResidual_eq_zero]
  exact ⟨y, toVec_primalFromDual XHat y, hy⟩
theorem exists_dualResidual_eq_zero (XHat : Matrix (Fin n) (Fin n) ℝ) :
    ∃ yStar : DualSpace n,
      primalFromDual XHat yStar = nearestDoublyStochastic XHat ∧ dualResidual XHat yStar = 0 := by
  obtain ⟨yStar, _, hF⟩ := (isNearestDoublyStochastic_iff_exists_dualResidual_eq_zero XHat
    (nearestDoublyStochastic XHat)).mp (nearestDoublyStochastic_spec XHat)
  exact ⟨yStar, primalFromDual_eq_nearestDoublyStochastic_of_dualResidual_eq_zero hF, hF⟩

end Optimality

/-! ### Bipartite support graph, reduced adjacency matrix, and connectedness -/

section SupportGraphConnected

variable {ι κ α : Type*} [Zero α]

/-- Reduced zero-one adjacency matrix $B \in \beta^{\iota \times \kappa}$ of `X.supportGraph`. -/
noncomputable def reducedAdjMatrix (β : Type*) [Zero β] [One β] (X : Matrix ι κ α) :
    Matrix ι κ β := by classical exact Matrix.of fun i j ↦ if X i j ≠ 0 then 1 else 0

section AdjBlockAPI
variable (X : Matrix ι κ α)
theorem reducedAdjMatrix_def (β : Type*) [Zero β] [One β] :
    reducedAdjMatrix β X = by
      classical exact Matrix.of fun i j ↦ if X i j ≠ 0 then 1 else 0 := rfl
@[simp, grind =] theorem reducedAdjMatrix_apply_of_ne_zero (β : Type*) [Zero β] [One β]
    {i : ι} {j : κ} (h : X i j ≠ 0) : reducedAdjMatrix β X i j = 1 := by
  classical exact ite_eq_left h
@[simp, grind =] theorem reducedAdjMatrix_apply_of_eq_zero (β : Type*) [Zero β] [One β]
    {i : ι} {j : κ} (h : X i j = 0) : reducedAdjMatrix β X i j = 0 := by
  classical exact ite_eq_right (not_not.mpr h)
theorem reducedAdjMatrix_apply [DecidableEq α] (β : Type*) [Zero β] [One β] (i : ι) (j : κ) :
    reducedAdjMatrix β X i j = if X i j ≠ 0 then 1 else 0 := by by_cases h : X i j = 0 <;> simp [h]

variable {β : Type*} [Zero β] [One β] [DecidableRel X.supportGraph.Adj]
@[scoped grind =] theorem supportGraph_adjMatrix_inl_inl (i i' : ι) :
    X.supportGraph.adjMatrix β (.inl i) (.inl i') = 0 := by simp
@[scoped grind =] theorem supportGraph_adjMatrix_inr_inr (j j' : κ) :
    X.supportGraph.adjMatrix β (.inr j) (.inr j') = 0 := by simp
@[scoped grind =] theorem supportGraph_adjMatrix_inl_inr (i : ι) (j : κ) :
    X.supportGraph.adjMatrix β (.inl i) (.inr j) = reducedAdjMatrix β X i j := by
  rw [SimpleGraph.adjMatrix_apply]; by_cases h : X i j = 0 <;> simp [h]
@[scoped grind =] theorem supportGraph_adjMatrix_inr_inl (j : κ) (i : ι) :
    X.supportGraph.adjMatrix β (.inr j) (.inl i) = reducedAdjMatrix β X i j := by
  rw [SimpleGraph.adjMatrix_apply]; by_cases h : X i j = 0 <;> simp [h]

/-- Block adjacency matrix decomposition of `X.supportGraph` into zero diagonal blocks and $B, B^T$.
-/
theorem supportGraph_adjMatrix_eq_fromBlocks :
    X.supportGraph.adjMatrix β =
      Matrix.fromBlocks 0 (reducedAdjMatrix β X) (reducedAdjMatrix β X)ᵀ 0 :=
  Matrix.ext fun u v ↦ by
    rcases u with i | j <;> rcases v with i' | j' <;>
      [simp; (rw [supportGraph_adjMatrix_inl_inr]; simp);
        (rw [supportGraph_adjMatrix_inr_inl]; simp); simp]
end AdjBlockAPI

/-- Combinatorial block-partition characterization of bipartite support-graph connectedness. -/
theorem supportGraph_connected_iff_no_block_partition {m n : ℕ} (X : Matrix (Fin m) (Fin n) α)
    (hmn : 1 ≤ m + n) :
    X.supportGraph.Connected ↔
      ¬ ∃ (R : Finset (Fin m)) (C : Finset (Fin n)),
        1 ≤ R.card + C.card ∧ R.card + C.card ≤ m + n - 1 ∧
        (∀ i ∈ R, ∀ j ∉ C, X i j = 0) ∧ (∀ i ∉ R, ∀ j ∈ C, X i j = 0) := by
  classical
  refine ⟨fun hconn ⟨R, C, hge, hle, hRC, hcR⟩ ↦ ?_, fun hno ↦ ?_⟩
  · let S : Finset (Fin m ⊕ Fin n) := R.disjSum C
    have hScard : S.card = R.card + C.card := Finset.card_disjSum R C
    have hSc_card : Sᶜ.card = m + n - S.card := by
      rw [Finset.card_compl, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < Sᶜ.card)
    rw [Finset.mem_compl] at hv
    have hclosed : ∀ x ∈ S, ∀ y, X.supportGraph.Adj x y → y ∈ S := by
      rintro (i | j) hx (i' | j') hadj
      · exact False.elim (supportGraph_not_adj_inl_inl X i i' hadj)
      · have hiR : i ∈ R := by simpa [S] using hx
        suffices j' ∈ C by simpa [S] using this
        by_contra hj'; exact (supportGraph_adj_inl_inr X i j').mp hadj (hRC i hiR j' hj')
      · have hjC : j ∈ C := by simpa [S] using hx
        suffices i' ∈ R by simpa [S] using this
        by_contra hi'; exact (supportGraph_adj_inr_inl X j i').mp hadj (hcR i' hi' j hjC)
      · exact False.elim (supportGraph_not_adj_inr_inr X j j' hadj)
    have hwalk : ∀ {a b}, X.supportGraph.Walk a b → a ∈ S → b ∈ S := by
      intro a b w ha; induction w with
      | nil => exact ha | cons hadj _ ih => exact ih (hclosed _ ha _ hadj)
    obtain ⟨pw⟩ := hconn u v
    exact hv (hwalk pw hu)
  · have hVne : Nonempty (Fin m ⊕ Fin n) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact ⟨.inr ⟨0, by omega⟩⟩
      · exact ⟨.inl ⟨0, hm⟩⟩
    obtain ⟨v₀⟩ := hVne
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨v₀, fun w₀ ↦ ?_⟩; by_contra hnr
    let R : Finset (Fin m) := Finset.univ.filter fun i ↦ X.supportGraph.Reachable v₀ (.inl i)
    let C : Finset (Fin n) := Finset.univ.filter fun j ↦ X.supportGraph.Reachable v₀ (.inr j)
    have hmemS (u : Fin m ⊕ Fin n) : u ∈ R.disjSum C ↔ X.supportGraph.Reachable v₀ u := by
      rcases u with i | j <;> simp [R, C]
    have hv₀ : v₀ ∈ R.disjSum C := (hmemS v₀).mpr SimpleGraph.Reachable.rfl
    have hw₀ : w₀ ∉ R.disjSum C := mt (hmemS w₀).mp hnr
    have hpos : 1 ≤ R.card + C.card := by
      rw [← Finset.card_disjSum]; exact Finset.card_pos.mpr ⟨v₀, hv₀⟩
    have hlt : R.card + C.card < m + n := by
      simpa [Finset.card_disjSum, Fintype.card_sum] using Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ (R.disjSum C), fun heq ↦ hw₀ (heq ▸ Finset.mem_univ w₀)⟩)
    refine hno ⟨R, C, hpos, by omega, fun i hi j hj ↦ ?_, fun i hi j hj ↦ ?_⟩
    · by_contra hne0
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hi).2.trans ((supportGraph_adj_inl_inr X i j).mpr hne0).reachable⟩)
    · by_contra hne0
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hj).2.trans ((supportGraph_adj_inr_inl X j i).mpr hne0).reachable⟩)

private theorem card_filter_lt_fin {k p : ℕ} (hp : p ≤ k) :
    (Finset.univ.filter fun i : Fin k ↦ i.1 < p).card = p := by
  let castIdx : Fin p → Fin k := fun i ↦ ⟨i.1, by omega⟩
  let emb : Fin p ↪ Fin k :=
    ⟨castIdx, fun (a b : Fin p) h ↦ Fin.ext (by simpa [castIdx] using congrArg Fin.val h)⟩
  have heq : (Finset.univ.filter fun i : Fin k ↦ i.1 < p) = Finset.univ.map emb := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [heq, Finset.card_map, Finset.card_fin]

private theorem exists_perm_fin_iff_mem {k : ℕ} (S : Finset (Fin k)) :
    ∃ σ : Equiv.Perm (Fin k), ∀ i : Fin k, i.1 < S.card ↔ σ i ∈ S := by
  classical
  let A : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ i.1 < S.card
  have hAcard : A.card = S.card := card_filter_lt_fin (by simpa using Finset.card_le_univ S)
  let e₁ : {i : Fin k // i ∈ A} ≃ {x : Fin k // x ∈ S} :=
    Fintype.equivOfCardEq (by simpa [Fintype.card_coe] using hAcard)
  let e₂ : {i : Fin k // i ∉ A} ≃ {x : Fin k // x ∉ S} := Fintype.equivOfCardEq (by
    have h1 : Fintype.card {i : Fin k // i ∉ A} = Aᶜ.card := by
      simpa [Finset.mem_compl] using Fintype.card_coe Aᶜ
    have h2 : Fintype.card {x : Fin k // x ∉ S} = Sᶜ.card := by
      simpa [Finset.mem_compl] using Fintype.card_coe Sᶜ
    rw [h1, h2, Finset.card_compl, Finset.card_compl, hAcard])
  let σ : Equiv.Perm (Fin k) :=
    (Equiv.sumCompl (· ∈ A)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ S)))
  refine ⟨σ, fun i ↦ ?_⟩; rw [show (i.1 < S.card) ↔ i ∈ A by simp [A]]
  by_cases h : i ∈ A <;> [
    (simp only [σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos h, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl, (e₁ ⟨i, h⟩).2, iff_true]; exact h);
    (simp only [σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg h, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.sumCompl_apply_inr, (e₂ ⟨i, h⟩).2, iff_false]; exact h)]

private theorem mem_map_filter_lt_iff {k p : ℕ} (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    i ∈ (Finset.univ.filter fun a : Fin k ↦ a.1 < p).map σ.toEmbedding ↔ (σ.symm i).1 < p := by
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨a, ha, hai⟩ ↦ by simpa [← hai] using ha,
    fun hi ↦ ⟨σ.symm i, hi, σ.apply_symm_apply i⟩⟩

/-- Permutation block-diagonal characterization of bipartite support-graph connectedness. -/
theorem supportGraph_connected_iff_no_perm_blockDiag {m n : ℕ} (X : Matrix (Fin m) (Fin n) α)
    (hmn : 1 ≤ m + n) :
    X.supportGraph.Connected ↔
      ¬ ∃ (P : Equiv.Perm (Fin m)) (Q : Equiv.Perm (Fin n)) (p q : ℕ),
        p ≤ m ∧ q ≤ n ∧ 1 ≤ p + q ∧ p + q ≤ m + n - 1 ∧
        ∀ (i : Fin m) (j : Fin n),
          ((i.1 < p ∧ q ≤ j.1) ∨ (p ≤ i.1 ∧ j.1 < q)) → X (P i) (Q j) = 0 := by
  rw [supportGraph_connected_iff_no_block_partition X hmn]
  refine not_congr ⟨fun ⟨R, C, hge, hle, hRC, hcR⟩ ↦ ?_,
    fun ⟨P, Q, p, q, hp, hq, hge, hle, hzero⟩ ↦ ?_⟩
  · obtain ⟨P, hP⟩ := exists_perm_fin_iff_mem R; obtain ⟨Q, hQ⟩ := exists_perm_fin_iff_mem C
    refine ⟨P, Q, R.card, C.card, by simpa using Finset.card_le_univ R,
      by simpa using Finset.card_le_univ C, hge, hle, fun i j hij ↦ ?_⟩
    rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact hRC (P i) ((hP i).mp hi) (Q j) (fun hQj ↦ Nat.not_lt.mpr hj ((hQ j).mpr hQj))
    · exact hcR (P i) (fun hPi ↦ Nat.not_lt.mpr hi ((hP i).mpr hPi)) (Q j) ((hQ j).mp hj)
  · let R : Finset (Fin m) := (Finset.univ.filter fun i : Fin m ↦ i.1 < p).map P.toEmbedding
    let C : Finset (Fin n) := (Finset.univ.filter fun j : Fin n ↦ j.1 < q).map Q.toEmbedding
    have hRcard : R.card = p := by rw [Finset.card_map, card_filter_lt_fin hp]
    have hCcard : C.card = q := by rw [Finset.card_map, card_filter_lt_fin hq]
    refine ⟨R, C, by omega, by omega, fun i hi j hj ↦ ?_, fun i hi j hj ↦ ?_⟩
    · simpa using hzero (P.symm i) (Q.symm j)
        (Or.inl ⟨(mem_map_filter_lt_iff P i).mp hi,
          Nat.le_of_not_lt (mt (mem_map_filter_lt_iff Q j).mpr hj)⟩)
    · simpa using hzero (P.symm i) (Q.symm j)
        (Or.inr ⟨Nat.le_of_not_lt (mt (mem_map_filter_lt_iff P i).mpr hi),
          (mem_map_filter_lt_iff Q j).mp hj⟩)

/-- Permutation-matrix multiplication form of block-diagonal disconnectedness (`P * X * Q`). -/
theorem supportGraph_connected_iff_no_permMatrix_blockDiag {m n : ℕ} {γ : Type*} [Semiring γ]
    (X : Matrix (Fin m) (Fin n) γ) (hmn : 1 ≤ m + n) :
    X.supportGraph.Connected ↔
      ¬ ∃ (P : Equiv.Perm (Fin m)) (Q : Equiv.Perm (Fin n)) (p q : ℕ),
        p ≤ m ∧ q ≤ n ∧ 1 ≤ p + q ∧ p + q ≤ m + n - 1 ∧
        ∀ (i : Fin m) (j : Fin n),
          ((i.1 < p ∧ q ≤ j.1) ∨ (p ≤ i.1 ∧ j.1 < q)) →
            ((P.toPEquiv.toMatrix : Matrix (Fin m) (Fin m) γ) * X *
              (Q.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) γ)) i j = 0 := by
  rw [supportGraph_connected_iff_no_perm_blockDiag X hmn]
  have hmul (P : Equiv.Perm (Fin m)) (Q : Equiv.Perm (Fin n)) (i : Fin m) (j : Fin n) :
      ((P.toPEquiv.toMatrix : Matrix (Fin m) (Fin m) γ) * X *
        (Q.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) γ)) i j = X (P i) (Q.symm j) := by
    rw [PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul]; simp
  exact not_congr ⟨fun ⟨P, Q, p, q, hp, hq, hge, hle, hz⟩ ↦ ⟨P, Q.symm, p, q, hp, hq, hge, hle,
      fun i j hij ↦ by rw [hmul, Equiv.symm_symm]; exact hz i j hij⟩,
    fun ⟨P, Q, p, q, hp, hq, hge, hle, hz⟩ ↦
      ⟨P, Q.symm, p, q, hp, hq, hge, hle, fun i j hij ↦ by rw [← hmul]; exact hz i j hij⟩⟩

/-- Positive `[Nontrivial]` `Fin 2` connectedness witness. -/
theorem uniformDoublyStochastic2_supportGraph_connected :
    (uniformDoublyStochastic 2).supportGraph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  have hadj (i j : Fin 2) : (uniformDoublyStochastic 2).supportGraph.Adj (.inl i) (.inr j) := by
    rw [supportGraph_adj_inl_inr, uniformDoublyStochastic_apply]; norm_num
  refine ⟨.inl 0, fun w ↦ ?_⟩; rcases w with i | j
  · fin_cases i <;> [exact SimpleGraph.Reachable.rfl;
      exact (hadj 0 0).reachable.trans (hadj 1 0).symm.reachable]
  · exact (hadj 0 j).reachable

/-- Negative `[Nontrivial]` `Fin 2` connectedness witness. -/
theorem not_one_finTwo_supportGraph_connected :
    ¬ (1 : Matrix (Fin 2) (Fin 2) ℝ).supportGraph.Connected := by
  rw [supportGraph_connected_iff_no_block_partition (1 : Matrix (Fin 2) (Fin 2) ℝ) (by omega),
    not_not]
  refine ⟨{0}, {0}, by simp, by simp, fun i hi j hj ↦ ?_, fun i hi j hj ↦ ?_⟩
  · rw [Finset.mem_singleton] at hi hj; subst hi; fin_cases j <;> [exact False.elim (hj rfl); rfl]
  · rw [Finset.mem_singleton] at hi hj; subst hj; fin_cases i <;> [exact False.elim (hi rfl); rfl]

/-- Positive `[Nontrivial]` `Fin 2` optimality witness. -/
theorem isNearestDoublyStochastic_uniform_finTwo :
    IsNearestDoublyStochastic (uniformDoublyStochastic 2) (uniformDoublyStochastic 2) :=
  ⟨uniformDoublyStochastic_mem_doublyStochastic 2, fun _ _ ↦ by
    rw [sub_self, toVec_zero, norm_zero]; exact norm_nonneg _⟩

/-- Negative `[Nontrivial]` `Fin 2` optimality witness. -/
theorem not_isNearestDoublyStochastic_one_uniform_finTwo :
    ¬ IsNearestDoublyStochastic (1 : Matrix (Fin 2) (Fin 2) ℝ) (uniformDoublyStochastic 2) := by
  intro h
  have h1 : IsNearestDoublyStochastic (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 :=
    ⟨Submonoid.one_mem _, fun _ _ ↦ by rw [sub_self, toVec_zero, norm_zero]; exact norm_nonneg _⟩
  have heq := (existsUnique_nearestDoublyStochastic (1 : Matrix (Fin 2) (Fin 2) ℝ)).unique h h1
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) heq
  norm_num [Matrix.one_apply] at h01

end SupportGraphConnected
end Papers.arxiv_2107_09631
