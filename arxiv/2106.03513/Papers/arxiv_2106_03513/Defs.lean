module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "Dilation of
   stochastic matrices by coarse graining", arXiv:2106.03513 (v1),
   https://arxiv.org/abs/2106.03513. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.ConvexSpace.AffineMap
public import TauCeti.Analysis.Matrix.EuclideanLin

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Stochastic Matrices, Probability Simplices, Invariant Subspaces, and Shannon Entropy

Foundational definitions and general properties of rectangular and square stochastic matrices,
probability simplices, affine simplex maps, fixed-point theorems, orthogonal block-matrix
decompositions, and discrete Shannon entropy on simplices.

## Main declarations

- `Papers.arxiv_2106_03513.IsLeftStochastic`,
  `Papers.arxiv_2106_03513.IsRightStochastic`,
  `Papers.arxiv_2106_03513.IsBiStochastic`,
  `Papers.arxiv_2106_03513.card_eq_of_isBiStochastic`: rectangular and square left-, right-,
  and bi-stochastic real matrices, bridges to `Matrix.colStochastic` / `Matrix.rowStochastic` /
  `doublyStochastic`, and squareness of rectangular bi-stochastic matrices.
- `Papers.arxiv_2106_03513.interiorSimplex`,
  `Papers.arxiv_2106_03513.unitSumHyperplane`,
  `Papers.arxiv_2106_03513.allOnesVec`,
  `Papers.arxiv_2106_03513.barycenterSimplex`,
  `Papers.arxiv_2106_03513.applyStochastic`,
  `Papers.arxiv_2106_03513.leftStochasticEquivAffineMap`: probability simplices, open interiors,
  affine hyperplane invariance, and the canonical bijection between left-stochastic matrices and
  affine maps between standard simplices.
- `Papers.arxiv_2106_03513.IsFixedPoint`,
  `Papers.arxiv_2106_03513.exists_fixedPoint_of_isLeftStochastic`,
  `Papers.arxiv_2106_03513.existsUnique_fixedPoint_of_isIrreducible`,
  `Papers.arxiv_2106_03513.isFixedPoint_barycenterSimplex_of_isBiStochastic`: existence of fixed
  points for left-stochastic matrices, uniqueness and strict positivity for irreducible matrices,
  and barycenter invariance for bi-stochastic matrices.
- `Papers.arxiv_2106_03513.allOnesEuclidean`,
  `Papers.arxiv_2106_03513.allOnesLine`,
  `Papers.arxiv_2106_03513.zeroSumSubspace`,
  `Papers.arxiv_2106_03513.exists_adaptedOrthonormalBasis`: invariant-subspace and orthonormal
  block-matrix decompositions separating the all-ones line and its orthogonal complement.
- `Papers.arxiv_2106_03513.simplexToPMF`,
  `Papers.arxiv_2106_03513.simplexEntropy`,
  `Papers.arxiv_2106_03513.vecEntropy`: Shannon entropy on standard simplices and real tuples,
  with nonnegativity, uniform maximum bound, strict concavity, and mixture identities.

## Source correspondence

In `DSM_6.tex` (`arXiv:2106.03513v1`):
- Section `\label{sec:GD}`, Eq. `\ref{defleftstoch}`: `IsLeftStochastic`, `IsRightStochastic`,
  `IsBiStochastic`, `card_eq_of_isBiStochastic`.
- Eqs. `\ref{defDelta}`–`\ref{defhyper}`: `interiorSimplex`, `unitSumHyperplane`,
  `sum_mulVec_of_isLeftStochastic`, `applyStochastic`, `leftStochasticEquivAffineMap`.
- Eq. `\ref{defe}` & Perron–Frobenius fixed points: `allOnesVec`, `barycenterSimplex`,
  `rightStochastic_mulVec_allOnesVec`, `IsFixedPoint`, `exists_fixedPoint_of_isLeftStochastic`,
  `existsUnique_fixedPoint_of_isIrreducible`, `isFixedPoint_barycenterSimplex_of_isBiStochastic`.
- Eqs. `\ref{SONB}`–`\ref{TONB}`: `allOnesEuclidean`, `allOnesLine`, `zeroSumSubspace`,
  `toEuclideanLin_mem_zeroSumSubspace_of_isLeftStochastic`,
  `toEuclideanLin_mem_allOnesLine_of_isBiStochastic`, `exists_adaptedOrthonormalBasis`.
- Section `\label{sec:CG}`, Eq. `\ref{defent}`: `simplexToPMF`, `simplexEntropy`,
  `simplexEntropy_eq_sum`, `simplexEntropy_nonneg`, `simplexEntropy_le_log_card`,
  `simplexEntropy_barycenter`, `simplexEntropy_eq_log_card_iff`, `simplexEntropy_concavity`.

## Formalization Notes

None.
-/

@[expose] public section

open Convexity Finset Matrix
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2106_03513

/-! ### 1. Left-, right-, and bi-stochastic matrices -/

section StochasticMatrices

variable {ι κ μ : Type*}

/-- A real matrix `T` is left-stochastic if all entries are nonnegative and every column sums to
`1`. -/
def IsLeftStochastic [Fintype ι] (T : Matrix ι κ ℝ) : Prop :=
  (∀ i j, 0 ≤ T i j) ∧ ∀ j, ∑ i, T i j = 1

/-- Unfolding characterization of `IsLeftStochastic`. -/
@[simp, grind =]
lemma isLeftStochastic_iff [Fintype ι] (T : Matrix ι κ ℝ) :
    IsLeftStochastic T ↔ (∀ i j, 0 ≤ T i j) ∧ ∀ j, ∑ i, T i j = 1 :=
  Iff.rfl

/-- Every entry of a left-stochastic matrix is nonnegative. -/
lemma IsLeftStochastic.nonneg [Fintype ι] {T : Matrix ι κ ℝ} (hT : IsLeftStochastic T)
    (i : ι) (j : κ) : 0 ≤ T i j :=
  hT.1 i j

/-- Each column sum of a left-stochastic matrix equals `1`. -/
lemma IsLeftStochastic.sum_col [Fintype ι] {T : Matrix ι κ ℝ} (hT : IsLeftStochastic T) (j : κ) :
    ∑ i, T i j = 1 :=
  hT.2 j

/-- Every entry of a left-stochastic matrix is at most `1`. -/
lemma IsLeftStochastic.le_one [Fintype ι] {T : Matrix ι κ ℝ} (hT : IsLeftStochastic T)
    (i : ι) (j : κ) : T i j ≤ 1 := by
  rw [← hT.sum_col j]
  exact Finset.single_le_sum (fun k _ ↦ hT.nonneg k j) (Finset.mem_univ i)

/-- Product of two compatible left-stochastic matrices is left-stochastic. -/
lemma IsLeftStochastic.mul [Fintype ι] [Fintype κ] {T : Matrix ι κ ℝ} {U : Matrix κ μ ℝ}
    (hT : IsLeftStochastic T) (hU : IsLeftStochastic U) :
    IsLeftStochastic (T * U) := by
  refine ⟨fun i k ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hT.nonneg i j) (hU.nonneg j k),
    fun k ↦ ?_⟩
  simp_rw [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hT.sum_col, one_mul, hU.sum_col]

/-- The identity matrix is left-stochastic. -/
lemma isLeftStochastic_one [Fintype ι] [DecidableEq ι] :
    IsLeftStochastic (1 : Matrix ι ι ℝ) := by
  refine ⟨fun i j ↦ ?_, fun j ↦ by simp [Matrix.one_apply]⟩
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Powers of a square left-stochastic matrix are left-stochastic. -/
lemma IsLeftStochastic.pow [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℝ}
    (hT : IsLeftStochastic T) (n : ℕ) :
    IsLeftStochastic (T ^ n) := by
  induction n with
  | zero => simpa using isLeftStochastic_one (ι := ι)
  | succ k ih => rw [pow_succ]; exact ih.mul hT

/-- Equivalence between `IsLeftStochastic T` and `T ∈ Matrix.colStochastic ℝ ι` for square
matrices. -/
lemma isLeftStochastic_iff_mem_colStochastic [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℝ) :
    IsLeftStochastic T ↔ T ∈ Matrix.colStochastic ℝ ι := by
  rw [Matrix.mem_colStochastic_iff_sum]
  rfl

/-- A real matrix `T` is right-stochastic if its transpose `Tᵀ` is left-stochastic (equivalently,
all entries are nonnegative and every row sums to `1`). -/
def IsRightStochastic [Fintype κ] (T : Matrix ι κ ℝ) : Prop :=
  IsLeftStochastic Tᵀ

/-- Unfolding characterization of `IsRightStochastic`. -/
@[simp, grind =]
lemma isRightStochastic_iff [Fintype κ] (T : Matrix ι κ ℝ) :
    IsRightStochastic T ↔ (∀ i j, 0 ≤ T i j) ∧ ∀ i, ∑ j, T i j = 1 := by
  rw [IsRightStochastic, isLeftStochastic_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i j ↦ h1 j i, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun j i ↦ h1 i j, h2⟩⟩

/-- Every entry of a right-stochastic matrix is nonnegative. -/
lemma IsRightStochastic.nonneg [Fintype κ] {T : Matrix ι κ ℝ} (hT : IsRightStochastic T)
    (i : ι) (j : κ) : 0 ≤ T i j :=
  hT.1 j i

/-- Each row sum of a right-stochastic matrix equals `1`. -/
lemma IsRightStochastic.sum_row [Fintype κ] {T : Matrix ι κ ℝ} (hT : IsRightStochastic T)
    (i : ι) : ∑ j, T i j = 1 :=
  hT.2 i

/-- Equivalence between `IsRightStochastic T` and `T ∈ Matrix.rowStochastic ℝ ι` for square
matrices. -/
lemma isRightStochastic_iff_mem_rowStochastic [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℝ) :
    IsRightStochastic T ↔ T ∈ Matrix.rowStochastic ℝ ι := by
  rw [Matrix.mem_rowStochastic_iff_sum, isRightStochastic_iff]

/-- A real matrix `S` is bi-stochastic (doubly stochastic) if it is both left-stochastic and
right-stochastic. -/
def IsBiStochastic [Fintype ι] [Fintype κ] (S : Matrix ι κ ℝ) : Prop :=
  IsLeftStochastic S ∧ IsRightStochastic S

/-- Unfolding characterization of `IsBiStochastic`. -/
@[simp, grind =]
lemma isBiStochastic_iff [Fintype ι] [Fintype κ] (S : Matrix ι κ ℝ) :
    IsBiStochastic S ↔ (∀ i j, 0 ≤ S i j) ∧ (∀ j, ∑ i, S i j = 1) ∧ ∀ i, ∑ j, S i j = 1 := by
  rw [IsBiStochastic, isLeftStochastic_iff, isRightStochastic_iff]
  tauto

/-- A bi-stochastic matrix is left-stochastic. -/
lemma IsBiStochastic.left [Fintype ι] [Fintype κ] {S : Matrix ι κ ℝ} (hS : IsBiStochastic S) :
    IsLeftStochastic S :=
  hS.1

/-- A bi-stochastic matrix is right-stochastic. -/
lemma IsBiStochastic.right [Fintype ι] [Fintype κ] {S : Matrix ι κ ℝ} (hS : IsBiStochastic S) :
    IsRightStochastic S :=
  hS.2

/-- The transpose of a bi-stochastic matrix is bi-stochastic. -/
lemma IsBiStochastic.transpose [Fintype ι] [Fintype κ] {S : Matrix ι κ ℝ}
    (hS : IsBiStochastic S) : IsBiStochastic Sᵀ :=
  ⟨hS.2, hS.1⟩

/-- Every entry of a bi-stochastic matrix is nonnegative. -/
lemma IsBiStochastic.nonneg [Fintype ι] [Fintype κ] {S : Matrix ι κ ℝ} (hS : IsBiStochastic S)
    (i : ι) (j : κ) : 0 ≤ S i j :=
  hS.1.nonneg i j

/-- Each column sum of a bi-stochastic matrix equals `1`. -/
lemma IsBiStochastic.sum_col [Fintype ι] [Fintype κ] {S : Matrix ι κ ℝ} (hS : IsBiStochastic S)
    (j : κ) : ∑ i, S i j = 1 :=
  hS.1.sum_col j

/-- Each row sum of a bi-stochastic matrix equals `1`. -/
lemma IsBiStochastic.sum_row [Fintype ι] [Fintype κ] {S : Matrix ι κ ℝ} (hS : IsBiStochastic S)
    (i : ι) : ∑ j, S i j = 1 :=
  hS.2.sum_row i

/-- Every rectangular bi-stochastic matrix has equal numbers of rows and columns (`N = M`). -/
theorem card_eq_of_isBiStochastic [Fintype ι] [Fintype κ] {S : Matrix ι κ ℝ}
    (hS : IsBiStochastic S) : Fintype.card ι = Fintype.card κ := by
  have h1 : ∑ _i : ι, (1 : ℝ) = Fintype.card ι := by simp
  have h2 : ∑ _j : κ, (1 : ℝ) = Fintype.card κ := by simp
  have hsum : (Fintype.card ι : ℝ) = Fintype.card κ := by
    rw [← h1, ← h2]
    calc ∑ i : ι, (1 : ℝ) = ∑ i : ι, ∑ j : κ, S i j :=
          Finset.sum_congr rfl fun i _ ↦ (hS.sum_row i).symm
      _ = ∑ j : κ, ∑ i : ι, S i j := Finset.sum_comm
      _ = ∑ j : κ, (1 : ℝ) := Finset.sum_congr rfl fun j _ ↦ hS.sum_col j
  exact Nat.cast_injective hsum

/-- Equivalence between `IsBiStochastic S` and `S ∈ doublyStochastic ℝ ι` for square
matrices. -/
lemma isBiStochastic_iff_mem_doublyStochastic [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) :
    IsBiStochastic S ↔ S ∈ doublyStochastic ℝ ι := by
  rw [mem_doublyStochastic_iff_sum, isBiStochastic_iff]
  tauto

/-- Product of two compatible bi-stochastic matrices is bi-stochastic. -/
lemma IsBiStochastic.mul [Fintype ι] [Fintype κ] [Fintype μ]
    {S : Matrix ι κ ℝ} {U : Matrix κ μ ℝ}
    (hS : IsBiStochastic S) (hU : IsBiStochastic U) :
    IsBiStochastic (S * U) := by
  refine ⟨hS.left.mul hU.left, ?_⟩
  rw [IsRightStochastic, Matrix.transpose_mul]
  exact hU.right.mul hS.right

/-- The identity matrix is bi-stochastic. -/
lemma isBiStochastic_one [Fintype ι] [DecidableEq ι] :
    IsBiStochastic (1 : Matrix ι ι ℝ) := by
  refine ⟨isLeftStochastic_one, ?_⟩
  rw [IsRightStochastic, Matrix.transpose_one]
  exact isLeftStochastic_one

/-- Powers of a square bi-stochastic matrix are bi-stochastic. -/
lemma IsBiStochastic.pow [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : IsBiStochastic S) (n : ℕ) :
    IsBiStochastic (S ^ n) := by
  induction n with
  | zero => simpa using isBiStochastic_one (ι := ι)
  | succ k ih => rw [pow_succ]; exact ih.mul hS

end StochasticMatrices

/-! ### 2. Probability simplices, affine hyperplane, and affine maps -/

section SimplicesAndAffineMaps

variable {ι κ μ : Type*}

/-- Open interior of the standard probability simplex `StdSimplex ℝ ι`, consisting of distributions
with strictly positive weights on every state. -/
def interiorSimplex (ι : Type*) : Set (StdSimplex ℝ ι) :=
  {p | ∀ i, 0 < p.weights i}

/-- Membership characterization for `interiorSimplex`. -/
@[simp, grind =]
lemma mem_interiorSimplex_iff (p : StdSimplex ℝ ι) :
    p ∈ interiorSimplex ι ↔ ∀ i, 0 < p.weights i :=
  Iff.rfl

/-- Affine hyperplane of real tuples on `ι` whose coordinates sum to `1`. -/
def unitSumHyperplane (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {x | ∑ i, x i = 1}

/-- Membership characterization for `unitSumHyperplane`. -/
@[simp, grind =]
lemma mem_unitSumHyperplane_iff [Fintype ι] (x : ι → ℝ) :
    x ∈ unitSumHyperplane ι ↔ ∑ i, x i = 1 :=
  Iff.rfl

/-- All-ones vector `e = (1, ..., 1)` in `ι → ℝ`. -/
def allOnesVec (ι : Type*) : ι → ℝ :=
  fun _ ↦ 1

/-- Pointwise evaluation of `allOnesVec`. -/
@[simp, grind =]
lemma allOnesVec_apply (i : ι) : allOnesVec ι i = 1 := rfl

/-- Uniform barycenter `(|ι|)⁻¹ e` of the probability simplex `StdSimplex ℝ ι` when `ι` is
nonempty. -/
noncomputable def barycenterSimplex (ι : Type*) [Fintype ι] [Nonempty ι] : StdSimplex ℝ ι where
  weights := Finsupp.equivFunOnFinite.symm (fun _ ↦ (Fintype.card ι : ℝ)⁻¹)
  nonneg i := by simp
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp

/-- Pointwise coordinate evaluation of `barycenterSimplex`. -/
@[simp, grind =]
lemma barycenterSimplex_apply [Fintype ι] [Nonempty ι] (i : ι) :
    (barycenterSimplex ι).weights i = (Fintype.card ι : ℝ)⁻¹ :=
  rfl

/-- The uniform barycenter lies in the open interior `interiorSimplex ι`. -/
lemma barycenterSimplex_mem_interiorSimplex [Fintype ι] [Nonempty ι] :
    barycenterSimplex ι ∈ interiorSimplex ι := fun i ↦ by
  rw [barycenterSimplex_apply]
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

/-- Left multiplication by a left-stochastic matrix preserves the total coordinate sum of any
real vector. -/
lemma sum_mulVec_of_isLeftStochastic [Fintype ι] [Fintype κ] {T : Matrix ι κ ℝ}
    (hT : IsLeftStochastic T) (x : κ → ℝ) :
    ∑ i, (T *ᵥ x) i = ∑ j, x j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hT.sum_col, one_mul]

/-- Left multiplication by a left-stochastic matrix maps `unitSumHyperplane κ` into
`unitSumHyperplane ι`. -/
lemma mulVec_mem_unitSumHyperplane [Fintype ι] [Fintype κ] {T : Matrix ι κ ℝ}
    (hT : IsLeftStochastic T) {x : κ → ℝ} (hx : x ∈ unitSumHyperplane κ) :
    T *ᵥ x ∈ unitSumHyperplane ι := by
  rw [mem_unitSumHyperplane_iff, sum_mulVec_of_isLeftStochastic hT x]
  exact hx

/-- Left multiplication by a left-stochastic matrix preserves entrywise nonnegativity. -/
lemma nonneg_mulVec_of_isLeftStochastic [Fintype ι] [Fintype κ] {T : Matrix ι κ ℝ}
    (hT : IsLeftStochastic T) {x : κ → ℝ} (hx : ∀ j, 0 ≤ x j) (i : ι) :
    0 ≤ (T *ᵥ x) i :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hT.nonneg i j) (hx j)

/-- Action of a left-stochastic matrix `T : Matrix ι κ ℝ` on `StdSimplex ℝ κ → StdSimplex ℝ ι`. -/
noncomputable def applyStochastic [Fintype ι] [Fintype κ] (T : Matrix ι κ ℝ)
    (hT : IsLeftStochastic T) (p : StdSimplex ℝ κ) : StdSimplex ℝ ι where
  weights := Finsupp.equivFunOnFinite.symm (T *ᵥ p.weights)
  nonneg i := nonneg_mulVec_of_isLeftStochastic hT p.weights_nonneg i
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [sum_mulVec_of_isLeftStochastic hT]

/-- Coordinate evaluation of `applyStochastic T hT p`. -/
@[simp, grind =]
lemma applyStochastic_apply [Fintype ι] [Fintype κ] (T : Matrix ι κ ℝ)
    (hT : IsLeftStochastic T) (p : StdSimplex ℝ κ) (i : ι) :
    (applyStochastic T hT p).weights i = ∑ j, T i j * p.weights j :=
  rfl

/-- Vector equality `(applyStochastic T hT p).weights = T *ᵥ p.weights`. -/
lemma coe_weights_applyStochastic [Fintype ι] [Fintype κ] (T : Matrix ι κ ℝ)
    (hT : IsLeftStochastic T) (p : StdSimplex ℝ κ) :
    ⇑(applyStochastic T hT p).weights = T *ᵥ p.weights :=
  rfl

/-- Composition law `applyStochastic (T * U) = applyStochastic T ∘ applyStochastic U`. -/
lemma applyStochastic_mul [Fintype ι] [Fintype κ] [Fintype μ]
    {T : Matrix ι κ ℝ} {U : Matrix κ μ ℝ}
    (hT : IsLeftStochastic T) (hU : IsLeftStochastic U) (p : StdSimplex ℝ μ) :
    applyStochastic (T * U) (hT.mul hU) p =
      applyStochastic T hT (applyStochastic U hU p) := by
  ext i
  rw [coe_weights_applyStochastic, coe_weights_applyStochastic, coe_weights_applyStochastic,
    ← Matrix.mulVec_mulVec]

/-- Identity action `applyStochastic 1 = id`. -/
@[simp]
lemma applyStochastic_one [Fintype ι] [DecidableEq ι] (p : StdSimplex ℝ ι) :
    applyStochastic (1 : Matrix ι ι ℝ) isLeftStochastic_one p = p := by
  ext i
  rw [coe_weights_applyStochastic, Matrix.one_mulVec]

private lemma iConvexComb_applyStochastic [Fintype ι] [Fintype κ] (T : Matrix ι κ ℝ)
    (hT : IsLeftStochastic T) (p : StdSimplex ℝ κ) :
    p.iConvexComb (fun j ↦ applyStochastic T hT (.single j)) = applyStochastic T hT p := by
  classical
  ext i
  rw [StdSimplex.iConvexComb, StdSimplex.weights_sConvexComb, StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul]),
    Finsupp.sum_fintype _ _ (by simp)]
  simp [Finsupp.single_apply, mul_comm]

/-- Action of a left-stochastic matrix `T` on `StdSimplex ℝ κ` as a bundled affine map. -/
noncomputable def toAffineMap [Fintype ι] [Fintype κ] (T : Matrix ι κ ℝ)
    (hT : IsLeftStochastic T) :
    ConvexSpace.AffineMap ℝ (StdSimplex ℝ κ) (StdSimplex ℝ ι) :=
  StdSimplex.affineMapMk (fun j ↦ applyStochastic T hT (.single j))

/-- Function coercion of `toAffineMap T hT` equals `applyStochastic T hT`. -/
@[simp]
lemma coe_toAffineMap [Fintype ι] [Fintype κ] (T : Matrix ι κ ℝ) (hT : IsLeftStochastic T) :
    ⇑(toAffineMap T hT) = applyStochastic T hT := by
  ext p i
  rw [toAffineMap, StdSimplex.affineMapMk_apply, iConvexComb_applyStochastic]

/-- Left-stochastic matrix associated with an affine map `f : StdSimplex ℝ κ → StdSimplex ℝ ι`,
defined by `T i j := (f (StdSimplex.single j)).weights i`. -/
noncomputable def affineMapToMatrix [Fintype ι]
    (f : ConvexSpace.AffineMap ℝ (StdSimplex ℝ κ) (StdSimplex ℝ ι)) :
    {T : Matrix ι κ ℝ // IsLeftStochastic T} where
  val := Matrix.of fun i j ↦ (f (.single j)).weights i
  property := ⟨fun i j ↦ (f (.single j)).weights_nonneg i, fun j ↦ (f (.single j)).total_of_fintype⟩

/-- Entry formula for `affineMapToMatrix`. -/
@[simp, grind =]
lemma affineMapToMatrix_apply [Fintype ι]
    (f : ConvexSpace.AffineMap ℝ (StdSimplex ℝ κ) (StdSimplex ℝ ι)) (i : ι) (j : κ) :
    (affineMapToMatrix f).1 i j = (f (.single j)).weights i :=
  rfl

/-- Canonical bijection between left-stochastic matrices `Matrix ι κ ℝ` and bundled affine maps
`StdSimplex ℝ κ → StdSimplex ℝ ι`. -/
noncomputable def leftStochasticEquivAffineMap [Fintype ι] [Fintype κ] :
    {T : Matrix ι κ ℝ // IsLeftStochastic T} ≃
      ConvexSpace.AffineMap ℝ (StdSimplex ℝ κ) (StdSimplex ℝ ι) where
  toFun T := toAffineMap T.1 T.2
  invFun f := affineMapToMatrix f
  left_inv T := by
    classical
    ext i j
    simp [affineMapToMatrix_apply, coe_toAffineMap, applyStochastic_apply, Finsupp.single_apply]
  right_inv f := by
    refine StdSimplex.affineMap_ext fun j ↦ ?_
    classical
    ext i
    simp [coe_toAffineMap, applyStochastic_apply, affineMapToMatrix_apply, Finsupp.single_apply]

/-- Forward evaluation of `leftStochasticEquivAffineMap`. -/
@[simp]
lemma leftStochasticEquivAffineMap_apply [Fintype ι] [Fintype κ]
    (T : {T : Matrix ι κ ℝ // IsLeftStochastic T}) :
    leftStochasticEquivAffineMap T = toAffineMap T.1 T.2 :=
  rfl

/-- Inverse evaluation of `leftStochasticEquivAffineMap`. -/
@[simp]
lemma leftStochasticEquivAffineMap_symm_apply [Fintype ι] [Fintype κ]
    (f : ConvexSpace.AffineMap ℝ (StdSimplex ℝ κ) (StdSimplex ℝ ι)) :
    leftStochasticEquivAffineMap.symm f = affineMapToMatrix f :=
  rfl

end SimplicesAndAffineMaps

/-! ### 3. Fixed points of stochastic matrices -/

section FixedPoints

variable {ι : Type*} [Fintype ι]

/-- Predicate asserting that `p : StdSimplex ℝ ι` is a fixed point of `T : Matrix ι ι ℝ`, i.e.,
`T *ᵥ p.weights = p.weights`. -/
def IsFixedPoint (T : Matrix ι ι ℝ) (p : StdSimplex ℝ ι) : Prop :=
  T *ᵥ p.weights = p.weights

/-- Unfolding characterization of `IsFixedPoint`. -/
@[simp, grind =]
lemma isFixedPoint_iff (T : Matrix ι ι ℝ) (p : StdSimplex ℝ ι) :
    IsFixedPoint T p ↔ T *ᵥ p.weights = p.weights :=
  Iff.rfl

/-- Coordinatewise characterization of `IsFixedPoint`. -/
lemma isFixedPoint_iff_forall (T : Matrix ι ι ℝ) (p : StdSimplex ℝ ι) :
    IsFixedPoint T p ↔ ∀ i, ∑ j, T i j * p.weights j = p.weights i := by
  rw [IsFixedPoint, funext_iff]
  rfl

/-- Equivalence between `IsFixedPoint T p` and `applyStochastic T hT p = p`. -/
lemma isFixedPoint_iff_applyStochastic {T : Matrix ι ι ℝ} (hT : IsLeftStochastic T)
    (p : StdSimplex ℝ ι) :
    IsFixedPoint T p ↔ applyStochastic T hT p = p := by
  rw [IsFixedPoint, StdSimplex.ext_iff, Finsupp.ext_iff, funext_iff]
  rfl

/-- Every right-stochastic matrix fixes the all-ones vector `e`. -/
theorem rightStochastic_mulVec_allOnesVec {T : Matrix ι ι ℝ} (hT : IsRightStochastic T) :
    T *ᵥ allOnesVec ι = allOnesVec ι := by
  ext i
  simp [Matrix.mulVec, dotProduct, hT.sum_row i]

/-- Every left-stochastic square matrix on a nonempty finite index type admits at least one
fixed point `p ∈ StdSimplex ℝ ι`. -/
theorem exists_fixedPoint_of_isLeftStochastic [Nonempty ι] {T : Matrix ι ι ℝ}
    (hT : IsLeftStochastic T) :
    ∃ p : StdSimplex ℝ ι, IsFixedPoint T p := by
  obtain ⟨r, -, -, v, hv_nonneg, hv_ne, hTv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hT.1
  have hv_sum_pos : 0 < ∑ i, v i := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv_ne
    have hj_pos : 0 < v j := lt_of_le_of_ne (hv_nonneg j) (Ne.symm hj)
    exact Finset.sum_pos' (fun i _ ↦ hv_nonneg i) ⟨j, Finset.mem_univ j, hj_pos⟩
  have hr_eq : r = 1 := by
    have hsum1 : ∑ i, (T *ᵥ v) i = ∑ i, v i := sum_mulVec_of_isLeftStochastic hT v
    have hsum2 : ∑ i, (T *ᵥ v) i = r * ∑ i, v i := by
      simp [hTv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact mul_right_cancel₀ hv_sum_pos.ne' (by linarith)
  rw [hr_eq, one_smul] at hTv
  let p : StdSimplex ℝ ι :=
    { weights := Finsupp.equivFunOnFinite.symm ((∑ i, v i)⁻¹ • v)
      nonneg := fun i ↦ mul_nonneg (inv_nonneg.mpr hv_sum_pos.le) (hv_nonneg i)
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp [← Finset.mul_sum, hv_sum_pos.ne'] }
  refine ⟨p, ?_⟩
  rw [IsFixedPoint]
  change T *ᵥ ((∑ i, v i)⁻¹ • v) = (∑ i, v i)⁻¹ • v
  rw [Matrix.mulVec_smul, hTv]

/-- Every irreducible left-stochastic matrix on a nonempty finite index type admits a unique
fixed point `p ∈ StdSimplex ℝ ι`. -/
theorem existsUnique_fixedPoint_of_isIrreducible [Nonempty ι] {T : Matrix ι ι ℝ}
    (hT : IsLeftStochastic T) (hirr : T.IsIrreducible) :
    ∃! p : StdSimplex ℝ ι, IsFixedPoint T p := by
  classical
  have hT_row : Tᵀ ∈ Matrix.rowStochastic ℝ ι :=
    (isRightStochastic_iff_mem_rowStochastic Tᵀ).1 (by simpa [IsRightStochastic] using hT)
  obtain ⟨π, ⟨hπ_pos, hπ_sum, hπT⟩, huniq⟩ :=
    Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hT_row hirr.transpose
  rw [Matrix.vecMul_transpose] at hπT
  let p : StdSimplex ℝ ι :=
    { weights := Finsupp.equivFunOnFinite.symm π
      nonneg := fun i ↦ (hπ_pos i).le
      total := by rw [Finsupp.sum_fintype _ _ (by simp)]; exact hπ_sum }
  refine ⟨p, hπT, fun q hq ↦ ?_⟩
  by_cases hq_pos : ∀ i, 0 < q.weights i
  · have hq_eq : ⇑q.weights = π :=
      huniq q.weights ⟨hq_pos, q.total_of_fintype, by simpa [Matrix.vecMul_transpose] using hq⟩
    ext i
    exact congr_fun hq_eq i
  · exfalso
    push Not at hq_pos
    obtain ⟨i₀, hi₀_le⟩ := hq_pos
    have hi₀_eq : q.weights i₀ = 0 := le_antisymm hi₀_le (q.weights_nonneg i₀)
    have hpow_fix : ∀ k : ℕ, (T ^ k) *ᵥ q.weights = q.weights := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hq, ih]
    have hq_ne : ⇑q.weights ≠ (0 : ι → ℝ) := fun h ↦
      q.weights_ne_zero (DFunLike.coe_injective h)
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hq_ne
    have hj₀_pos : 0 < q.weights j₀ := lt_of_le_of_ne (q.weights_nonneg j₀) (Ne.symm hj₀)
    obtain ⟨k, _, hk_pos⟩ := hirr.hasAccess i₀ j₀
    have hle : (T ^ k) i₀ j₀ * q.weights j₀ ≤ ((T ^ k) *ᵥ q.weights) i₀ :=
      Finset.single_le_sum (fun m _ ↦ mul_nonneg ((hT.pow k).nonneg i₀ m) (q.weights_nonneg m))
        (Finset.mem_univ j₀)
    rw [hpow_fix k, hi₀_eq] at hle
    linarith [mul_pos hk_pos hj₀_pos]

/-- The unique fixed point of an irreducible left-stochastic matrix lies in the open interior
`interiorSimplex ι`. -/
theorem fixedPoint_mem_interiorSimplex_of_isIrreducible [Nonempty ι] {T : Matrix ι ι ℝ}
    (hT : IsLeftStochastic T) (hirr : T.IsIrreducible) {p : StdSimplex ℝ ι}
    (hp : IsFixedPoint T p) :
    p ∈ interiorSimplex ι := by
  classical
  have hT_row : Tᵀ ∈ Matrix.rowStochastic ℝ ι :=
    (isRightStochastic_iff_mem_rowStochastic Tᵀ).1 (by simpa [IsRightStochastic] using hT)
  obtain ⟨π, ⟨hπ_pos, hπ_sum, hπT⟩, _⟩ :=
    Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hT_row hirr.transpose
  rw [Matrix.vecMul_transpose] at hπT
  let p₀ : StdSimplex ℝ ι :=
    { weights := Finsupp.equivFunOnFinite.symm π
      nonneg := fun i ↦ (hπ_pos i).le
      total := by rw [Finsupp.sum_fintype _ _ (by simp)]; exact hπ_sum }
  obtain ⟨_, _, hu⟩ := existsUnique_fixedPoint_of_isIrreducible hT hirr
  have hp_eq : p = p₀ := (hu p hp).trans (hu p₀ hπT).symm
  intro i
  rw [hp_eq]
  exact hπ_pos i

/-- Every bi-stochastic square matrix fixes the uniform barycenter `barycenterSimplex ι`. -/
theorem isFixedPoint_barycenterSimplex_of_isBiStochastic [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS : IsBiStochastic S) :
    IsFixedPoint S (barycenterSimplex ι) := by
  rw [isFixedPoint_iff_forall]
  intro i
  simp only [barycenterSimplex_apply, ← Finset.sum_mul, hS.sum_row i, one_mul]

end FixedPoints

/-! ### 4. Orthogonal subspace decomposition and adapted block-matrix forms -/

section OrthogonalDecomposition

/-- All-ones vector `e` embedded into `EuclideanSpace ℝ ι`. -/
def allOnesEuclidean (ι : Type*) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun _ ↦ 1)

/-- Pointwise coordinate evaluation of `allOnesEuclidean`. -/
@[simp]
lemma allOnesEuclidean_apply {ι : Type*} (i : ι) : allOnesEuclidean ι i = 1 :=
  rfl

/-- One-dimensional subspace `ℝ · e` spanned by the all-ones vector in `EuclideanSpace ℝ ι`. -/
noncomputable def allOnesLine (ι : Type*) : Submodule ℝ (EuclideanSpace ℝ ι) :=
  Submodule.span ℝ {allOnesEuclidean ι}

/-- Zero-sum hyperplane `(ℝ · e)ᗮ = {x | e ⬝ᵥ x = 0}` in `EuclideanSpace ℝ ι`. -/
noncomputable def zeroSumSubspace (ι : Type*) [Fintype ι] : Submodule ℝ (EuclideanSpace ℝ ι) :=
  (allOnesLine ι)ᗮ

variable {ι : Type*} [Fintype ι]

/-- Membership in `zeroSumSubspace ι` is equivalent to `∑ i, x i = 0`. -/
@[simp]
lemma mem_zeroSumSubspace_iff (x : EuclideanSpace ℝ ι) :
    x ∈ zeroSumSubspace ι ↔ ∑ i, x i = 0 := by
  rw [zeroSumSubspace, allOnesLine, Submodule.mem_orthogonal_singleton_iff_inner_left]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

variable [DecidableEq ι]

/-- For any left-stochastic matrix `T`, its Euclidean operator maps `zeroSumSubspace ι` into
`zeroSumSubspace ι`. -/
theorem toEuclideanLin_mem_zeroSumSubspace_of_isLeftStochastic {T : Matrix ι ι ℝ}
    (hT : IsLeftStochastic T) {x : EuclideanSpace ℝ ι} (hx : x ∈ zeroSumSubspace ι) :
    T.toEuclideanLin x ∈ zeroSumSubspace ι := by
  rw [mem_zeroSumSubspace_iff] at hx ⊢
  change ∑ i, (T *ᵥ x.ofLp) i = 0
  exact (sum_mulVec_of_isLeftStochastic hT x.ofLp).trans hx

/-- For any left-stochastic matrix `T`, `Tᵀ.toEuclideanLin` fixes `allOnesEuclidean ι`. -/
theorem transpose_toEuclideanLin_allOnesEuclidean_of_isLeftStochastic {T : Matrix ι ι ℝ}
    (hT : IsLeftStochastic T) :
    Tᵀ.toEuclideanLin (allOnesEuclidean ι) = allOnesEuclidean ι := by
  ext i
  change (Tᵀ *ᵥ (allOnesEuclidean ι).ofLp) i = 1
  simp [Matrix.mulVec, dotProduct, hT.sum_col i]

/-- For any bi-stochastic matrix `S`, `S.toEuclideanLin` fixes `allOnesEuclidean ι`. -/
theorem toEuclideanLin_allOnesEuclidean_of_isBiStochastic {S : Matrix ι ι ℝ}
    (hS : IsBiStochastic S) :
    S.toEuclideanLin (allOnesEuclidean ι) = allOnesEuclidean ι := by
  ext i
  change (S *ᵥ (allOnesEuclidean ι).ofLp) i = 1
  simp [Matrix.mulVec, dotProduct, hS.sum_row i]

/-- For any bi-stochastic matrix `S`, `S.toEuclideanLin` leaves `allOnesLine ι` invariant. -/
theorem toEuclideanLin_mem_allOnesLine_of_isBiStochastic {S : Matrix ι ι ℝ}
    (hS : IsBiStochastic S) {x : EuclideanSpace ℝ ι} (hx : x ∈ allOnesLine ι) :
    S.toEuclideanLin x ∈ allOnesLine ι := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [map_smul, toEuclideanLin_allOnesEuclidean_of_isBiStochastic hS]
  exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))

/-- Existence of an orthonormal basis `b` of `EuclideanSpace ℝ ι` adapted to `ℝ · e ⊕ (ℝ · e)ᗮ`,
such that `b i₀ = (Real.sqrt |ι|)⁻¹ • e` and `b k ∈ zeroSumSubspace ι` for all `k ≠ i₀`. Under
this basis, every left-stochastic matrix has `(i₀, i₀)`-entry `1` and `(i₀, k)`-entry `0` for
`k ≠ i₀`, and every bi-stochastic matrix also has `(k, i₀)`-entry `0` for `k ≠ i₀`. -/
theorem exists_adaptedOrthonormalBasis [Nonempty ι] (i₀ : ι) :
    ∃ b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι),
      b i₀ = (Real.sqrt (Fintype.card ι))⁻¹ • allOnesEuclidean ι ∧
      (∀ k ≠ i₀, b k ∈ zeroSumSubspace ι) ∧
      (∀ {T : Matrix ι ι ℝ}, IsLeftStochastic T →
        LinearMap.toMatrix b.toBasis b.toBasis T.toEuclideanLin i₀ i₀ = 1 ∧
        ∀ k ≠ i₀, LinearMap.toMatrix b.toBasis b.toBasis T.toEuclideanLin i₀ k = 0) ∧
      (∀ {S : Matrix ι ι ℝ}, IsBiStochastic S →
        ∀ k ≠ i₀, LinearMap.toMatrix b.toBasis b.toBasis S.toEuclideanLin k i₀ = 0) := by
  let e : EuclideanSpace ℝ ι := allOnesEuclidean ι
  let c : ℝ := (Real.sqrt (Fintype.card ι))⁻¹
  have hN_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hnorm_e : ‖e‖ = Real.sqrt (Fintype.card ι) := by
    rw [EuclideanSpace.norm_eq]
    simp [e]
  have hnorm_unit : ‖c • e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), hnorm_e,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hN_pos)]
  let v : ι → EuclideanSpace ℝ ι := fun i ↦ if i = i₀ then c • e else 0
  have hv_orth : Orthonormal ℝ (({i₀} : Set ι).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    rw [Set.mem_singleton_iff] at ha hb
    subst ha hb
    simp [v, hnorm_unit]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := ι)) hv_orth
  have hbi₀ : b i₀ = c • e := by simpa [v] using hb i₀ (Set.mem_singleton i₀)
  have hbk_perp : ∀ k ≠ i₀, b k ∈ zeroSumSubspace ι := by
    intro k hk
    rw [zeroSumSubspace, allOnesLine, Submodule.mem_orthogonal_singleton_iff_inner_right]
    change ⟪e, b k⟫_ℝ = 0
    have hc_ne : c ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hN_pos)
    have hinner0 : ⟪c • e, b k⟫_ℝ = 0 := by
      rw [← hbi₀, b.inner_eq_ite, ite_eq_right fun h ↦ hk h.symm]
    rw [inner_smul_left, starRingEnd_apply, star_trivial, mul_eq_zero] at hinner0
    exact hinner0.resolve_left hc_ne
  have htoMat : ∀ (M : Matrix ι ι ℝ) (r s : ι),
      LinearMap.toMatrix b.toBasis b.toBasis M.toEuclideanLin r s =
        ⟪b r, M.toEuclideanLin (b s)⟫_ℝ := fun M r s ↦ by
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
  refine ⟨b, hbi₀, hbk_perp, ?_, ?_⟩
  · intro T hT
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [htoMat T i₀ i₀]
      have hadj : (T.toEuclideanLin).adjoint = Tᵀ.toEuclideanLin := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial]
      calc ⟪b i₀, T.toEuclideanLin (b i₀)⟫_ℝ
          = ⟪c • e, T.toEuclideanLin (c • e)⟫_ℝ := by rw [hbi₀]
        _ = ⟪(T.toEuclideanLin).adjoint (c • e), c • e⟫_ℝ :=
          (LinearMap.adjoint_inner_left T.toEuclideanLin (c • e) (c • e)).symm
        _ = ⟪c • e, c • e⟫_ℝ := by
          rw [hadj, map_smul, transpose_toEuclideanLin_allOnesEuclidean_of_isLeftStochastic hT]
        _ = 1 := by simpa [hbi₀] using b.inner_eq_ite i₀ i₀
    · rw [htoMat T i₀ k]
      have hmem : T.toEuclideanLin (b k) ∈ zeroSumSubspace ι :=
        toEuclideanLin_mem_zeroSumSubspace_of_isLeftStochastic hT (hbk_perp k hk)
      rw [hbi₀, inner_smul_left, starRingEnd_apply, star_trivial]
      have hperp : ⟪e, T.toEuclideanLin (b k)⟫_ℝ = 0 :=
        hmem e (Submodule.subset_span (Set.mem_singleton e))
      rw [hperp, mul_zero]
  · intro S hS k hk
    rw [htoMat S k i₀, hbi₀, map_smul, toEuclideanLin_allOnesEuclidean_of_isBiStochastic hS,
      ← hbi₀, b.inner_eq_ite, ite_eq_right hk]

end OrthogonalDecomposition

/-! ### 5. Shannon entropy on standard simplices -/

section SimplexEntropy

variable {ι : Type*} [Fintype ι]

/-- Canonical equivalence `StdSimplex ℝ ι ≃ PMF ι` on a finite type `ι`. -/
noncomputable def simplexToPMF (p : StdSimplex ℝ ι) : PMF ι :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (p.weights i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ p.weights_nonneg i),
      p.total_of_fintype, ENNReal.ofReal_one])

/-- Pointwise evaluation of `simplexToPMF p`. -/
@[simp, grind =]
lemma simplexToPMF_apply (p : StdSimplex ℝ ι) (i : ι) :
    simplexToPMF p i = ENNReal.ofReal (p.weights i) :=
  rfl

/-- Real-valued pointwise evaluation of `simplexToPMF p`. -/
lemma toReal_simplexToPMF_apply (p : StdSimplex ℝ ι) (i : ι) :
    (simplexToPMF p i).toReal = p.weights i :=
  ENNReal.toReal_ofReal (p.weights_nonneg i)

/-- Discrete Shannon entropy `H(p) = - ∑ i, p_i log p_i` on `StdSimplex ℝ ι`. -/
noncomputable def simplexEntropy (p : StdSimplex ℝ ι) : ℝ :=
  InformationTheory.pmfShannonEntropyReal (simplexToPMF p)

/-- Unfolding identity for `simplexEntropy` in terms of `InformationTheory.pmfShannonEntropyReal`.
-/
lemma simplexEntropy_def (p : StdSimplex ℝ ι) :
    simplexEntropy p = InformationTheory.pmfShannonEntropyReal (simplexToPMF p) :=
  rfl

/-- Coordinate sum formula `simplexEntropy p = ∑ i, Real.negMulLog (p.weights i)`. -/
lemma simplexEntropy_eq_sum (p : StdSimplex ℝ ι) :
    simplexEntropy p = ∑ i, Real.negMulLog (p.weights i) := by
  rw [simplexEntropy_def, InformationTheory.pmfShannonEntropyReal_def]
  simp only [toReal_simplexToPMF_apply]

/-- Discrete Shannon entropy on raw real tuples `x : ι → ℝ`, defined as
`∑ i, Real.negMulLog (x i)`. -/
noncomputable def vecEntropy (x : ι → ℝ) : ℝ :=
  ∑ i, Real.negMulLog (x i)

/-- Unfolding identity for `vecEntropy`. -/
lemma vecEntropy_def (x : ι → ℝ) :
    vecEntropy x = ∑ i, Real.negMulLog (x i) :=
  rfl

/-- Compatibility `simplexEntropy p = vecEntropy p.weights`. -/
lemma simplexEntropy_eq_vecEntropy (p : StdSimplex ℝ ι) :
    simplexEntropy p = vecEntropy p.weights :=
  simplexEntropy_eq_sum p

/-- Shannon entropy on `StdSimplex ℝ ι` is nonnegative. -/
lemma simplexEntropy_nonneg (p : StdSimplex ℝ ι) : 0 ≤ simplexEntropy p :=
  InformationTheory.pmfShannonEntropyReal_nonneg _

/-- Shannon entropy on `StdSimplex ℝ ι` is bounded above by `Real.log (Fintype.card ι)`. -/
theorem simplexEntropy_le_log_card (p : StdSimplex ℝ ι) :
    simplexEntropy p ≤ Real.log (Fintype.card ι) :=
  InformationTheory.pmfShannonEntropyReal_le_log_card _

/-- Shannon entropy at a point mass `StdSimplex.single i` equals `0`. -/
@[simp]
lemma simplexEntropy_single (i : ι) : simplexEntropy (StdSimplex.single (R := ℝ) i) = 0 := by
  rw [simplexEntropy_eq_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases h : j = i <;> simp [h]

/-- Shannon entropy at the uniform barycenter equals `Real.log (Fintype.card ι)`. -/
@[simp]
theorem simplexEntropy_barycenter [Nonempty ι] :
    simplexEntropy (barycenterSimplex ι) = Real.log (Fintype.card ι) := by
  rw [simplexEntropy_def, InformationTheory.pmfShannonEntropyReal_eq_log_card_iff]
  ext i
  simp [PMF.uniformFintype_apply, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos)]

/-- Equality `simplexEntropy p = Real.log (Fintype.card ι)` holds if and only if `p` is the
uniform barycenter `barycenterSimplex ι`. -/
theorem simplexEntropy_eq_log_card_iff [Nonempty ι] (p : StdSimplex ℝ ι) :
    simplexEntropy p = Real.log (Fintype.card ι) ↔ p = barycenterSimplex ι := by
  rw [simplexEntropy_def, InformationTheory.pmfShannonEntropyReal_eq_log_card_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i
    have hi := congrArg (fun q : PMF ι ↦ (q i).toReal) h
    simp only [toReal_simplexToPMF_apply, PMF.uniformFintype_apply] at hi
    rw [barycenterSimplex_apply, hi, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · rw [h]
    ext i
    simp [PMF.uniformFintype_apply, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos)]

/-- Concavity of `simplexEntropy` on `StdSimplex ℝ ι` under convex combinations with weights
`a, b ≥ 0`, `a + b = 1`. -/
theorem simplexEntropy_concavity {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (p q : StdSimplex ℝ ι) :
    a * simplexEntropy p + b * simplexEntropy q ≤
      simplexEntropy (convexCombPair a b ha hb hab p q) := by
  let a' : ℝ≥0 := ⟨a, ha⟩
  let b' : ℝ≥0 := ⟨b, hb⟩
  have hab' : a' + b' = 1 := NNReal.coe_injective hab
  have hmix : simplexToPMF (convexCombPair a b ha hb hab p q) =
      (simplexToPMF p).mix hab' (simplexToPMF q) := by
    ext i
    simp only [simplexToPMF_apply, StdSimplex.weights_convexCombPair, Finsupp.coe_add,
      Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, PMF.mix_apply]
    rw [ENNReal.ofReal_add (mul_nonneg ha (p.weights_nonneg i))
      (mul_nonneg hb (q.weights_nonneg i)), ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb,
      ENNReal.ofReal_eq_coe_nnreal ha, ENNReal.ofReal_eq_coe_nnreal hb]
    rfl
  rw [simplexEntropy_def, simplexEntropy_def, simplexEntropy_def, hmix]
  exact InformationTheory.add_mul_pmfShannonEntropyReal_le_mix hab' _ _

end SimplexEntropy

end Papers.arxiv_2106_03513

end
