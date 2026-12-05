module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill Serkh, Vladimir Rokhlin, "A Provably
   Componentwise Backward Stable $O(n^2)$ QR Algorithm for the Diagonalization of Colleague
   Matrices", arXiv:2102.12186 (v1), https://arxiv.org/abs/2102.12186. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.ColleagueMatrix
public import Papers.arxiv_2102_12186.PlaneRotations
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Frobenius
/-!
# Structured Lower-Hessenberg Generators, Matrix Seminorms, and Plane-Sweep Lemmas

Rank-one updates `p qᴴ`, band extractors, the structured lower-Hessenberg class $\mathcal{F}_n$,
generator reconstructions, Frobenius seminorms `‖·‖_H` and `‖·‖_T`, and adjacent-plane sweep
properties under standard Lean axioms (`arXiv:2102.12186v1`,
`manuscript.tex`, lines 436–533 and 888–1002).

## Main declarations
- `rankOne`, `superdiag`, `subdiag`, `IsStructuredHessenberg`, `isStructuredHessenberg_colleague`,
  `isStructuredHessenberg_planeSweepProd`, `qrSweep_isStructuredHessenberg_and_charpoly`.
- `hermitianFromGenerators`, `eq_hermitianFromGenerators`, `lem_apr1`,
  `counterexample_lem_apr1_swapped_lower`, `upperHessenbergFromTriGenerators`,
  `eq_upperHessenbergFromTriGenerators`, `lem_tpr1`.
- `upperHessenbergSeminorm`, `upperTriangularSeminorm`,
  `frobenius_norm_le_sqrt_two_mul_upperTriangularSeminorm`.
- `IsAdjacentPlaneMatrix`, `isAdjacentPlaneMatrix_iff_apply`, `lem_hesstri_eq`,
  `lem_hesstri_norm_le`, `lem_hesstri_adjacent_eq`, `lem_hesstri_adjacent_norm_le`, `lem_hesstri`.

## Source correspondence
- `\label{lem:apr1}` (lines 443–462), `\label{ahatdef}` (lines 2705–2715):
  `hermitianFromGenerators`, `eq_hermitianFromGenerators`, `lem_apr1`,
  `counterexample_lem_apr1_swapped_lower`.
- `\label{lem:tpr1}` (lines 470–487), `\label{bhatdef}` (lines 1688–1696):
  `upperHessenbergFromTriGenerators`, `eq_upperHessenbergFromTriGenerators`, `lem_tpr1`.
- `\label{defht}` (lines 494–515): `upperHessenbergSeminorm`, `upperTriangularSeminorm`.
- `\label{lem:hesstri}` (lines 522–532): `IsAdjacentPlaneMatrix`, `lem_hesstri_eq`,
  `lem_hesstri_norm_le`, `lem_hesstri_adjacent_eq`, `lem_hesstri_adjacent_norm_le`, `lem_hesstri`.
- `\label{sec:algorithm}` (lines 888–1002): `IsStructuredHessenberg`,
  `isStructuredHessenberg_colleague`, `isStructuredHessenberg_planeSweepProd`.

## Formalization notes
- In `\label{lem:apr1}` (`manuscript.tex`, line 456; repeated in `\label{ahatdef}`, line 2712), the
  strictly lower branch $j < i - 1$ prints $-q_j p_i^*$ instead of $-q_i \overline{p_j}$
  (equivalently $-q_i p_j^*$, matching line 1777). By $A = A^*$, for $j < i - 1$ one has
  $a_{i,j} = \overline{a_{j,i}} = \overline{-p_j \overline{q_i}} = -q_i \overline{p_j}$; see
  `counterexample_lem_apr1_swapped_lower`.
-/

public section
namespace Papers.arxiv_2102_12186
open Matrix
open scoped Matrix Matrix.Norms.Frobenius
/-! ### 1. Rank-one updates, band extractors, unitary norms, and class $\mathcal{F}_n$ -/
/-- Rank-one matrix `p qᴴ` over `ℂ` with `(i, j)`-entry `p i * star (q j)`. -/
def rankOne {n : Type*} (p q : n → ℂ) : Matrix n n ℂ := Matrix.vecMulVec p (star q)
theorem rankOne_def {n : Type*} (p q : n → ℂ) : rankOne p q = Matrix.vecMulVec p (star q) := by rfl
@[simp, grind =] theorem rankOne_apply {n : Type*} (p q : n → ℂ) (i j : n) :
    rankOne p q i j = p i * star (q j) := by rfl
@[simp] theorem rankOne_zero_left {n : Type*} (q : n → ℂ) : rankOne (0 : n → ℂ) q = 0 := by
  ext i j; simp
@[simp] theorem rankOne_zero_right {n : Type*} (p : n → ℂ) : rankOne p (0 : n → ℂ) = 0 := by
  ext i j; simp
@[simp] theorem conjTranspose_rankOne {n : Type*} (p q : n → ℂ) :
    (rankOne p q)ᴴ = rankOne q p := by ext i j; simp [conjTranspose_apply, mul_comm]
/-- Left multiplication of `rankOne p q` by `U` transforms `p` to `U *ᵥ p`. -/
theorem mul_rankOne {n : Type*} [Fintype n] (U : Matrix n n ℂ) (p q : n → ℂ) :
    U * rankOne p q = rankOne (U *ᵥ p) q := by
  ext i j; simp only [Matrix.mul_apply, rankOne_apply, mulVec, dotProduct, ← mul_assoc,
    ← Finset.sum_mul]
/-- Right multiplication of `rankOne p q` by `Uᴴ` transforms `q` to `U *ᵥ q`. -/
theorem rankOne_mul_conjTranspose {n : Type*} [Fintype n] (U : Matrix n n ℂ) (p q : n → ℂ) :
    rankOne p q * Uᴴ = rankOne p (U *ᵥ q) := by
  rw [← conjTranspose_inj, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_rankOne,
    mul_rankOne, conjTranspose_rankOne]
/-- Conjugating `rankOne p q` by `U` produces `rankOne (U *ᵥ p) (U *ᵥ q)`. -/
theorem mul_rankOne_conjTranspose {n : Type*} [Fintype n] (U : Matrix n n ℂ) (p q : n → ℂ) :
    U * rankOne p q * Uᴴ = rankOne (U *ᵥ p) (U *ᵥ q) := by
  rw [mul_rankOne, rankOne_mul_conjTranspose]
private lemma sq_frobenius_norm_eq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_normSq]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Complex.normSq_eq_norm_sq _
/-- The Frobenius norm of `rankOne p q` equals the product of the Euclidean norms of `p` and `q`. -/
theorem frobenius_norm_rankOne {n : Type*} [Fintype n] (p q : n → ℂ) :
    ‖rankOne p q‖ = ‖WithLp.toLp 2 p‖ * ‖WithLp.toLp 2 q‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), sq_frobenius_norm_eq, mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_pow]
/-- Left multiplication by a unitary matrix preserves the Frobenius norm. -/
theorem frobenius_norm_unitary_mul {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) (B : Matrix m n ℂ) : ‖U * B‖ = ‖B‖ := by
  have htr (X : Matrix m n ℂ) : ((‖X‖ ^ 2 : ℝ) : ℂ) = (Xᴴ * X).trace := by
    rw [← frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact Complex.ofReal_injective (by
    rw [htr, htr, (IsUnitaryCols.of_mem_unitaryGroup hU).conjTranspose_mul_self_mul])
/-- Right multiplication by a unitary matrix preserves the Frobenius norm. -/
theorem frobenius_norm_mul_unitary {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℂ) {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) : ‖B * U‖ = ‖B‖ := by
  have hU' : Uᴴ ∈ Matrix.unitaryGroup n ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_conjTranspose]
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  rw [← frobenius_norm_conjTranspose (B * U), conjTranspose_mul,
    frobenius_norm_unitary_mul hU' Bᴴ, frobenius_norm_conjTranspose]
/-- Multiplying a vector by a unitary matrix preserves its Euclidean `ℓ²` norm. -/
theorem norm_toLp_unitary_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (v : n → ℂ) :
    ‖WithLp.toLp 2 (U *ᵥ v)‖ = ‖WithLp.toLp 2 v‖ := by
  rw [← frobenius_norm_replicateCol (ι := Unit), ← frobenius_norm_replicateCol (ι := Unit) v,
    show replicateCol Unit (U *ᵥ v) = U * replicateCol Unit v by
      ext i ⟨⟩; simp [mulVec, dotProduct, Matrix.mul_apply]]
  exact frobenius_norm_unitary_mul hU (replicateCol Unit v)
/-- Superdiagonal extractor `i ↦ A_{i, i + 1}` on `Matrix (Fin n) (Fin n) ℂ`. -/
def superdiag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Fin (n - 1) → ℂ :=
  fun i ↦ A ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩
theorem superdiag_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    superdiag A = fun i ↦ A ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ := by rfl
@[simp, grind =] theorem superdiag_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin (n - 1)) :
    superdiag A i = A ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ := by rfl
/-- Subdiagonal extractor `i ↦ A_{i + 1, i}` on `Matrix (Fin n) (Fin n) ℂ`. -/
def subdiag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Fin (n - 1) → ℂ :=
  fun i ↦ A ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩
theorem subdiag_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    subdiag A = fun i ↦ A ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ := by rfl
@[simp, grind =] theorem subdiag_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin (n - 1)) :
    subdiag A i = A ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ := by rfl
/-- For a Hermitian matrix `A`, the subdiagonal equals the entrywise conjugate of `superdiag A`. -/
theorem subdiag_eq_star_superdiag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    subdiag A = star (superdiag A) := by
  ext i; change A ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ = star (A ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩)
  simpa only [conjTranspose_apply] using congr_fun (congr_fun hA.symm ⟨i.1 + 1, by omega⟩)
    ⟨i.1, by omega⟩
/-- Structured lower-Hessenberg predicate `(A, p, q)` for $\mathcal{F}_n$. -/
def IsStructuredHessenberg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (p q : Fin n → ℂ) : Prop :=
  A.IsHermitian ∧ (A + rankOne p q).IsLowerHessenberg
theorem isStructuredHessenberg_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (p q : Fin n → ℂ) :
    IsStructuredHessenberg A p q ↔ A.IsHermitian ∧ (A + rankOne p q).IsLowerHessenberg := by rfl
@[simp, grind =] theorem isStructuredHessenberg_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {p q : Fin n → ℂ} :
    IsStructuredHessenberg A p q ↔ A.IsHermitian ∧ (A + rankOne p q).IsLowerHessenberg := by rfl
/-- Rank-one decomposition of Good's colleague matrix in terms of `rankOne`. -/
theorem colleagueMatrix_eq_add_rankOne {n : ℕ} (hn : 0 < n) (c : Fin n → ℂ) :
    Matrix.colleagueMatrix c = Matrix.colleagueJacobi ℂ n +
      rankOne (Pi.single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 1) (Matrix.colleagueVec c) :=
  Matrix.colleagueMatrix_eq_add_vecMulVec hn c
/-- Canonical instantiation of $\mathcal{F}_n$ on Chebyshev colleague matrices (`0 < n`). -/
theorem isStructuredHessenberg_colleague {n : ℕ} (hn : 0 < n) (c : Fin n → ℂ) :
    IsStructuredHessenberg (Matrix.colleagueJacobi ℂ n)
      (Pi.single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 1) (Matrix.colleagueVec c) :=
  ⟨Matrix.isHermitian_colleagueJacobi ℂ n,
    colleagueMatrix_eq_add_rankOne hn c ▸ Matrix.isLowerHessenberg_colleagueMatrix c⟩
private lemma mul_planeSweepSuffix_ct_zero_above {n : ℕ} {L : Matrix (Fin n) (Fin n) ℂ}
    (hL : L.IsLowerTriangular) (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) (s : ℕ) :
    ∀ i j : Fin n, ((i : ℕ) + 1 < (j : ℕ) ∨ ((i : ℕ) < (j : ℕ) ∧ (j : ℕ) ≤ s)) →
      (L * (planeSweepSuffix Q s)ᴴ) i j = 0 := by
  generalize ht : (n - 1) - s = t; induction t generalizing s with
  | zero =>
    rw [planeSweepSuffix_of_ge Q (by omega), conjTranspose_one, Matrix.mul_one]
    exact fun _ _ _ ↦ hL (OrderDual.toDual_lt_toDual.mpr (Fin.lt_def.mpr (by omega)))
  | succ m ih =>
    let k : Fin (n - 1) := ⟨s, by omega⟩
    have hstep : L * (planeSweepSuffix Q s)ᴴ =
        (L * (planeSweepSuffix Q (s + 1))ᴴ) * (planeEmbed k (Q k))ᴴ := by
      change L * (planeSweepSuffix Q k.1)ᴴ = _
      rw [planeSweepSuffix_step Q k, conjTranspose_mul, Matrix.mul_assoc]
    rw [hstep]; have hprev := ih (s + 1) (by omega); intro i j hij
    by_cases hj0 : j = ⟨k.1, by omega⟩
    · rw [hj0] at hij ⊢; rw [mul_planeEmbed_conjTranspose_apply_k0,
        hprev i ⟨k.1, by omega⟩ (Or.inr ⟨by dsimp [k] at hij ⊢; omega, by dsimp [k]; omega⟩),
        hprev i ⟨k.1 + 1, by omega⟩ (Or.inl (by dsimp [k] at hij ⊢; omega))]
      simp [mulVec, dotProduct, Fin.sum_univ_two]
    · by_cases hj1 : j = ⟨k.1 + 1, by omega⟩
      · rw [hj1] at hij ⊢; rw [mul_planeEmbed_conjTranspose_apply_k1,
          hprev i ⟨k.1, by omega⟩ (Or.inr ⟨by dsimp [k] at hij ⊢; omega, by dsimp [k]; omega⟩),
          hprev i ⟨k.1 + 1, by omega⟩ (Or.inl (by dsimp [k] at hij ⊢; omega))]
        simp [mulVec, dotProduct, Fin.sum_univ_two]
      · rw [mul_planeEmbed_conjTranspose_apply_of_ne k (Q k) _ i hj0 hj1]
        exact hprev i j (by omega)
/-- Right-multiplying a lower-triangular matrix by `(planeSweepProd Q)ᴴ` gives lower Hessenberg. -/
theorem isLowerHessenberg_mul_planeSweepProd_conjTranspose {n : ℕ} {L : Matrix (Fin n) (Fin n) ℂ}
    (hL : L.IsLowerTriangular) (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) :
    (L * (planeSweepProd Q)ᴴ).IsLowerHessenberg := by
  rw [← planeSweepSuffix_zero]
  exact Matrix.isLowerHessenberg_fin_iff.mpr fun i j hij ↦
    mul_planeSweepSuffix_ct_zero_above hL Q 0 i j (Or.inl hij)
/-- Invariance of $\mathcal{F}_n$ under an adjacent-plane sweep `U = planeSweepProd Q`. -/
theorem isStructuredHessenberg_planeSweepProd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {p q : Fin n → ℂ} (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) (hA : A.IsHermitian)
    (hL : (planeSweepProd Q * (A + rankOne p q)).IsLowerTriangular) :
    IsStructuredHessenberg (planeSweepProd Q * A * (planeSweepProd Q)ᴴ)
      (planeSweepProd Q *ᵥ p) (planeSweepProd Q *ᵥ q) :=
  ⟨by rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hA.eq,
        Matrix.mul_assoc],
   by rw [← mul_rankOne_conjTranspose, ← add_mul, ← mul_add]
      exact isLowerHessenberg_mul_planeSweepProd_conjTranspose hL Q⟩
/-- Exact unitary QR sweep invariance and `charpoly` preservation in $\mathcal{F}_n$. -/
theorem qrSweep_isStructuredHessenberg_and_charpoly {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {p q : Fin n → ℂ} {Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ}
    (hQ : ∀ k, Q k ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hA : A.IsHermitian)
    (hL : (planeSweepProd Q * (A + rankOne p q)).IsLowerTriangular) :
    let U := planeSweepProd Q
    IsStructuredHessenberg (U * A * Uᴴ) (U *ᵥ p) (U *ᵥ q) ∧
      (U * A * Uᴴ + rankOne (U *ᵥ p) (U *ᵥ q)).charpoly = (A + rankOne p q).charpoly := by
  dsimp only; refine ⟨isStructuredHessenberg_planeSweepProd Q hA hL, ?_⟩
  have hU : (planeSweepProd Q)ᴴ * planeSweepProd Q = 1 := by
    simpa only [star_eq_conjTranspose] using
      mem_unitaryGroup_iff'.mp (planeSweepProd_mem_unitaryGroup hQ)
  rw [← mul_rankOne_conjTranspose, ← add_mul, ← mul_add, Matrix.charpoly_mul_comm,
    ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-! ### 2. Hermitian reconstruction from generators and lower-band counterexample -/
section HermitianGen
variable {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ)
/-- Reconstructs a matrix from diagonal `d`, superdiagonal `β`, and rank-one generators `(p, q)`. -/
def hermitianFromGenerators : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun (i j : Fin n) ↦
    if (i : ℕ) + 1 < (j : ℕ) then -p i * star (q j)
    else if h : (i : ℕ) + 1 = (j : ℕ) then β ⟨i.1, by omega⟩
    else if (i : ℕ) = (j : ℕ) then d i
    else if h : (j : ℕ) + 1 = (i : ℕ) then star (β ⟨j.1, by omega⟩)
    else -q i * star (p j)
theorem hermitianFromGenerators_def :
    hermitianFromGenerators d β p q = Matrix.of fun (i j : Fin n) ↦
      if (i : ℕ) + 1 < (j : ℕ) then -p i * star (q j)
      else if h : (i : ℕ) + 1 = (j : ℕ) then β ⟨i.1, by omega⟩
      else if (i : ℕ) = (j : ℕ) then d i
      else if h : (j : ℕ) + 1 = (i : ℕ) then star (β ⟨j.1, by omega⟩)
      else -q i * star (p j) := by rfl
theorem hermitianFromGenerators_apply_of_gt_succ {i j : Fin n} (hij : (i : ℕ) + 1 < (j : ℕ)) :
    hermitianFromGenerators d β p q i j = -p i * star (q j) := by
  rw [hermitianFromGenerators_def, of_apply, ite_eq_left hij]
theorem hermitianFromGenerators_apply_of_eq_succ {i j : Fin n} (hij : (i : ℕ) + 1 = (j : ℕ)) :
    hermitianFromGenerators d β p q i j = β ⟨i.1, by omega⟩ := by
  rw [hermitianFromGenerators_def, of_apply, ite_eq_right (by omega), dite_eq_left hij]
@[simp, grind =] theorem hermitianFromGenerators_apply_diag (i : Fin n) :
    hermitianFromGenerators d β p q i i = d i := by simp [hermitianFromGenerators]
theorem hermitianFromGenerators_apply_of_succ_eq {i j : Fin n} (hij : (j : ℕ) + 1 = (i : ℕ)) :
    hermitianFromGenerators d β p q i j = star (β ⟨j.1, by omega⟩) := by
  rw [hermitianFromGenerators_def, of_apply, ite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_right (by omega), dite_eq_left hij]
theorem hermitianFromGenerators_apply_of_succ_lt {i j : Fin n} (hij : (j : ℕ) + 1 < (i : ℕ)) :
    hermitianFromGenerators d β p q i j = -q i * star (p j) := by
  rw [hermitianFromGenerators_def, of_apply, ite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_right (by omega), dite_eq_right (by omega)]
@[simp] theorem diag_hermitianFromGenerators :
    Matrix.diag (hermitianFromGenerators d β p q) = d := by ext i; simp
@[simp] theorem superdiag_hermitianFromGenerators :
    superdiag (hermitianFromGenerators d β p q) = β := by
  ext i; simp [superdiag, hermitianFromGenerators_apply_of_eq_succ]
/-- Off-diagonal entries of `hermitianFromGenerators d β p q` are conjugate-symmetric. -/
theorem hermitianFromGenerators_apply_eq_star_of_ne {i j : Fin n} (hij : i ≠ j) :
    hermitianFromGenerators d β p q i j = star (hermitianFromGenerators d β p q j i) := by
  have hval : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
  by_cases h1 : (i : ℕ) + 1 < (j : ℕ)
  · rw [hermitianFromGenerators_apply_of_gt_succ _ _ _ _ h1,
      hermitianFromGenerators_apply_of_succ_lt _ _ _ _ h1]; simp [mul_comm]
  · by_cases h2 : (i : ℕ) + 1 = (j : ℕ)
    · rw [hermitianFromGenerators_apply_of_eq_succ _ _ _ _ h2,
        hermitianFromGenerators_apply_of_succ_eq _ _ _ _ h2, star_star]
    · by_cases h3 : (j : ℕ) + 1 = (i : ℕ)
      · rw [hermitianFromGenerators_apply_of_succ_eq _ _ _ _ h3,
          hermitianFromGenerators_apply_of_eq_succ _ _ _ _ h3]
      · have h4 : (j : ℕ) + 1 < (i : ℕ) := by omega
        rw [hermitianFromGenerators_apply_of_succ_lt _ _ _ _ h4,
          hermitianFromGenerators_apply_of_gt_succ _ _ _ _ h4]; simp [mul_comm]
/-- Adding `rankOne p q` to `hermitianFromGenerators d β p q` yields a lower-Hessenberg matrix. -/
theorem hermitianFromGenerators_add_rankOne_isLowerHessenberg :
    (hermitianFromGenerators d β p q + rankOne p q).IsLowerHessenberg := by
  rw [Matrix.isLowerHessenberg_fin_iff]; intro i j hij
  rw [Matrix.add_apply, hermitianFromGenerators_apply_of_gt_succ d β p q hij, rankOne_apply]; ring
end HermitianGen

/-- `hermitianFromGenerators d β p q` is Hermitian whenever its diagonal `d` is self-conjugate. -/
theorem isHermitian_hermitianFromGenerators {n : ℕ} {d : Fin n → ℂ} (hd : ∀ i, star (d i) = d i)
    (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) : (hermitianFromGenerators d β p q).IsHermitian := by
  ext i j; rw [conjTranspose_apply]; rcases eq_or_ne j i with rfl | hne
  · simp [hd j]
  · exact (hermitianFromGenerators_apply_eq_star_of_ne d β p q hne.symm).symm
/-- Reconstruction of a Hermitian matrix `A` with `A + rankOne p q` lower Hessenberg. -/
theorem eq_hermitianFromGenerators {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    {p q : Fin n → ℂ} (hH : (A + rankOne p q).IsLowerHessenberg) :
    A = hermitianFromGenerators (Matrix.diag A) (superdiag A) p q := by
  have hup {u v : Fin n} (huv : (u : ℕ) ≤ (v : ℕ)) :
      A u v = hermitianFromGenerators (Matrix.diag A) (superdiag A) p q u v := by
    by_cases h1 : (u : ℕ) + 1 < (v : ℕ)
    · have h0 := Matrix.isLowerHessenberg_fin_iff.mp hH u v h1
      rw [Matrix.add_apply, rankOne_apply] at h0
      rw [hermitianFromGenerators_apply_of_gt_succ _ _ _ _ h1]; linear_combination h0
    · by_cases h2 : (u : ℕ) + 1 = (v : ℕ)
      · rw [hermitianFromGenerators_apply_of_eq_succ _ _ _ _ h2, superdiag_apply]
        congr 1; exact Fin.ext h2.symm
      · obtain rfl : u = v := Fin.ext (by omega); simp
  ext i j; by_cases hij : (i : ℕ) ≤ (j : ℕ); · exact hup hij
  have hsym : A i j = star (A j i) := by
    simpa only [conjTranspose_apply] using congr_fun (congr_fun hA.symm i) j
  rw [hsym, hup (by omega), hermitianFromGenerators_apply_eq_star_of_ne _ _ _ _
    (Fin.ne_of_val_ne (by omega)), star_star]
/-- Five-band characterization of a Hermitian `A` with `A + rankOne p q` lower Hessenberg. -/
theorem lem_apr1 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    {p q : Fin n → ℂ} (hH : (A + rankOne p q).IsLowerHessenberg) (i j : Fin n) :
    ((i : ℕ) + 1 < (j : ℕ) → A i j = -p i * star (q j)) ∧
    (∀ h : (i : ℕ) + 1 = (j : ℕ), A i j = superdiag A ⟨i.1, by omega⟩) ∧
    (i = j → A i j = Matrix.diag A i) ∧
    (∀ h : (j : ℕ) + 1 = (i : ℕ), A i j = star (superdiag A ⟨j.1, by omega⟩)) ∧
    ((j : ℕ) + 1 < (i : ℕ) → A i j = -q i * star (p j)) := by
  have heq := congr_fun (congr_fun (eq_hermitianFromGenerators hA hH) i) j
  exact ⟨fun h ↦ heq.trans (hermitianFromGenerators_apply_of_gt_succ _ _ _ _ h),
    fun h ↦ heq.trans (hermitianFromGenerators_apply_of_eq_succ _ _ _ _ h),
    fun h ↦ by subst h; rfl,
    fun h ↦ heq.trans (hermitianFromGenerators_apply_of_succ_eq _ _ _ _ h),
    fun h ↦ heq.trans (hermitianFromGenerators_apply_of_succ_lt _ _ _ _ h)⟩
/-- $3 \times 3$ colleague counterexample refuting the swapped lower formula `-q_j p_i^*`. -/
theorem counterexample_lem_apr1_swapped_lower :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℂ) (p q : Fin 3 → ℂ),
      A.IsHermitian ∧ (A + rankOne p q).IsLowerHessenberg ∧
        ((0 : Fin 3) : ℕ) + 1 < ((2 : Fin 3) : ℕ) ∧ A 2 0 ≠ -q 0 * star (p 2) := by
  have hcol := isStructuredHessenberg_colleague (by decide : 0 < 3) (Pi.single 0 (1 : ℂ))
  refine ⟨Matrix.colleagueJacobi ℂ 3, Pi.single 2 1, Matrix.colleagueVec (Pi.single 0 (1 : ℂ)),
    hcol.1, hcol.2, by decide, ?_⟩
  have hA20 : Matrix.colleagueJacobi ℂ 3 2 0 = 0 := by
    rw [Matrix.colleagueJacobi_def, of_apply, ite_eq_right (by decide), ite_eq_right (by decide)]
  rw [hA20, Matrix.colleagueVec_apply_zero, Pi.single_eq_same, Pi.single_eq_same, star_one, mul_one,
    neg_div, neg_neg]
  exact (one_div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity)))).symm

/-! ### 3. Upper-Hessenberg reconstruction from lower-triangular rank-one perturbations -/
section TriGen
variable {n : ℕ} (d : Fin n → ℂ) (γ : Fin (n - 1) → ℂ) (p q : Fin n → ℂ)
/-- Reconstructs an upper-Hessenberg matrix from diagonal `d`, subdiagonal `γ`, and `(p, q)`. -/
def upperHessenbergFromTriGenerators : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun (i j : Fin n) ↦
    if (i : ℕ) < (j : ℕ) then -p i * star (q j)
    else if (i : ℕ) = (j : ℕ) then d i
    else if h : (j : ℕ) + 1 = (i : ℕ) then γ ⟨j.1, by omega⟩ else 0
theorem upperHessenbergFromTriGenerators_def :
    upperHessenbergFromTriGenerators d γ p q = Matrix.of fun (i j : Fin n) ↦
      if (i : ℕ) < (j : ℕ) then -p i * star (q j)
      else if (i : ℕ) = (j : ℕ) then d i
      else if h : (j : ℕ) + 1 = (i : ℕ) then γ ⟨j.1, by omega⟩ else 0 := by rfl
theorem upperHessenbergFromTriGenerators_apply_of_lt {i j : Fin n} (hij : (i : ℕ) < (j : ℕ)) :
    upperHessenbergFromTriGenerators d γ p q i j = -p i * star (q j) := by
  rw [upperHessenbergFromTriGenerators_def, of_apply, ite_eq_left hij]
@[simp, grind =] theorem upperHessenbergFromTriGenerators_apply_diag (i : Fin n) :
    upperHessenbergFromTriGenerators d γ p q i i = d i := by simp [upperHessenbergFromTriGenerators]
theorem upperHessenbergFromTriGenerators_apply_of_succ_eq {i j : Fin n}
    (hij : (j : ℕ) + 1 = (i : ℕ)) :
    upperHessenbergFromTriGenerators d γ p q i j = γ ⟨j.1, by omega⟩ := by
  rw [upperHessenbergFromTriGenerators_def, of_apply, ite_eq_right (by omega),
    ite_eq_right (by omega), dite_eq_left hij]
theorem upperHessenbergFromTriGenerators_apply_of_succ_lt {i j : Fin n}
    (hij : (j : ℕ) + 1 < (i : ℕ)) : upperHessenbergFromTriGenerators d γ p q i j = 0 := by
  rw [upperHessenbergFromTriGenerators_def, of_apply, ite_eq_right (by omega),
    ite_eq_right (by omega), dite_eq_right (by omega)]
@[simp] theorem diag_upperHessenbergFromTriGenerators :
    Matrix.diag (upperHessenbergFromTriGenerators d γ p q) = d := by ext i; simp
@[simp] theorem subdiag_upperHessenbergFromTriGenerators :
    subdiag (upperHessenbergFromTriGenerators d γ p q) = γ := by
  ext i; simp [subdiag, upperHessenbergFromTriGenerators_apply_of_succ_eq]
/-- `upperHessenbergFromTriGenerators d γ p q` is an upper-Hessenberg matrix. -/
theorem isUpperHessenberg_upperHessenbergFromTriGenerators :
    (upperHessenbergFromTriGenerators d γ p q).IsUpperHessenberg :=
  Matrix.isUpperHessenberg_fin_iff.mpr fun _ _ hij ↦
    upperHessenbergFromTriGenerators_apply_of_succ_lt d γ p q hij
/-- Adding `rankOne p q` to `upperHessenbergFromTriGenerators d γ p q` gives lower triangular. -/
theorem upperHessenbergFromTriGenerators_add_rankOne_isLowerTriangular :
    (upperHessenbergFromTriGenerators d γ p q + rankOne p q).IsLowerTriangular := fun i j hij ↦ by
  have hlt : (i : ℕ) < (j : ℕ) := OrderDual.toDual_lt_toDual.mp hij
  rw [Matrix.add_apply, upperHessenbergFromTriGenerators_apply_of_lt d γ p q hlt,
    rankOne_apply p q i j]; ring
end TriGen

/-- Upper-Hessenberg characterization of a matrix `B` with `B + rankOne p q` lower triangular. -/
theorem lem_tpr1 {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ} {p q : Fin n → ℂ}
    (hL : (B + rankOne p q).IsLowerTriangular) (i j : Fin n) :
    ((i : ℕ) < (j : ℕ) → B i j = -p i * star (q j)) ∧
    (i = j → B i j = Matrix.diag B i) ∧
    (∀ h : (j : ℕ) + 1 = (i : ℕ), B i j = subdiag B ⟨j.1, by omega⟩) := by
  refine ⟨fun hij ↦ ?_, fun hij ↦ by subst hij; rfl, fun hij ↦ ?_⟩
  · have h0 : (B + rankOne p q) i j = 0 :=
      hL (OrderDual.toDual_lt_toDual.mpr (Fin.lt_def.mpr hij))
    rw [Matrix.add_apply, rankOne_apply] at h0; linear_combination h0
  · rw [subdiag_apply]; congr 1; exact Fin.ext hij.symm
/-- On `(i : ℕ) ≤ (j : ℕ) + 1`, `B` agrees with `upperHessenbergFromTriGenerators` when
`B + rankOne p q` is lower triangular. -/
theorem eq_upperHessenbergFromTriGenerators {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    {p q : Fin n → ℂ} (hL : (B + rankOne p q).IsLowerTriangular) {i j : Fin n}
    (hij : (i : ℕ) ≤ (j : ℕ) + 1) :
    B i j = upperHessenbergFromTriGenerators (Matrix.diag B) (subdiag B) p q i j := by
  have h := lem_tpr1 hL i j; by_cases h1 : (i : ℕ) < (j : ℕ)
  · rw [h.1 h1, upperHessenbergFromTriGenerators_apply_of_lt _ _ _ _ h1]
  · by_cases h2 : (i : ℕ) = (j : ℕ)
    · obtain rfl : i = j := Fin.ext h2; simp
    · have h3 : (j : ℕ) + 1 = (i : ℕ) := by omega
      rw [h.2.2 h3, upperHessenbergFromTriGenerators_apply_of_succ_eq _ _ _ _ h3]

/-! ### 4. Upper-Hessenberg and upper-triangular Frobenius seminorms `‖·‖_H` and `‖·‖_T` -/
section Seminorms
variable {n : ℕ}
private def maskMatrix (P : Fin n → Fin n → Prop) [DecidableRel P]
    (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if P i j then A i j else 0
private lemma norm_maskMatrix (P : Fin n → Fin n → Prop) [DecidableRel P]
    (A : Matrix (Fin n) (Fin n) ℂ) :
    Real.sqrt (∑ ij : Fin n × Fin n, if P ij.1 ij.2 then ‖A ij.1 ij.2‖ ^ 2 else 0) =
      ‖maskMatrix P A‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (maskMatrix P A)), sq_frobenius_norm_eq, ← Fintype.sum_prod_type']
  congr 1; exact Finset.sum_congr rfl fun ij _ ↦ by dsimp [maskMatrix]; split_ifs <;> simp
private lemma norm_maskMatrix_smul (P : Fin n → Fin n → Prop) [DecidableRel P] (c : ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) : ‖maskMatrix P (c • A)‖ = ‖c‖ * ‖maskMatrix P A‖ := by
  rw [← norm_smul]; congr 1; ext i j; dsimp [maskMatrix]; split_ifs <;> simp
private lemma norm_maskMatrix_add_le (P : Fin n → Fin n → Prop) [DecidableRel P]
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    ‖maskMatrix P (A + B)‖ ≤ ‖maskMatrix P A‖ + ‖maskMatrix P B‖ := by
  refine (le_of_eq (congr_arg norm ?_)).trans (norm_add_le _ _)
  ext i j; dsimp [maskMatrix]; split_ifs <;> simp
private lemma norm_maskMatrix_congr (P : Fin n → Fin n → Prop) [DecidableRel P]
    {A B : Matrix (Fin n) (Fin n) ℂ} (h : ∀ i j, P i j → A i j = B i j) :
    ‖maskMatrix P A‖ = ‖maskMatrix P B‖ := by
  congr 1; ext i j; dsimp [maskMatrix]; split_ifs with hij; · exact h i j hij
  rfl
private lemma norm_apply_le_maskMatrix (P : Fin n → Fin n → Prop) [DecidableRel P]
    (A : Matrix (Fin n) (Fin n) ℂ) {i j : Fin n} (hij : P i j) : ‖A i j‖ ≤ ‖maskMatrix P A‖ := by
  have h := norm_apply_le_frobenius_norm (maskMatrix P A) i j
  rwa [maskMatrix, of_apply, ite_eq_left hij] at h

/-- Upper-Hessenberg Frobenius seminorm `‖A‖_H = √(∑_{i ≤ j + 1} ‖A i j‖²)`. -/
noncomputable def upperHessenbergSeminorm (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  Real.sqrt (∑ ij : Fin n × Fin n, if (ij.1 : ℕ) ≤ (ij.2 : ℕ) + 1 then ‖A ij.1 ij.2‖ ^ 2 else 0)
/-- Upper-triangular Frobenius seminorm `‖A‖_T = √(∑_{i ≤ j} ‖A i j‖²)`. -/
noncomputable def upperTriangularSeminorm (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  Real.sqrt (∑ ij : Fin n × Fin n, if (ij.1 : ℕ) ≤ (ij.2 : ℕ) then ‖A ij.1 ij.2‖ ^ 2 else 0)
section SeminormAPI
variable (A B : Matrix (Fin n) (Fin n) ℂ)
theorem upperHessenbergSeminorm_def : upperHessenbergSeminorm A = Real.sqrt
    (∑ ij : Fin n × Fin n, if (ij.1 : ℕ) ≤ (ij.2 : ℕ) + 1 then ‖A ij.1 ij.2‖ ^ 2 else 0) := by rfl
theorem upperTriangularSeminorm_def : upperTriangularSeminorm A =
    Real.sqrt (∑ ij : Fin n × Fin n, if (ij.1 : ℕ) ≤ (ij.2 : ℕ) then ‖A ij.1 ij.2‖ ^ 2 else 0) :=
  by rfl
private lemma upperHessenbergSeminorm_eq_mask :
    upperHessenbergSeminorm A = ‖maskMatrix (fun i j : Fin n ↦ (i : ℕ) ≤ (j : ℕ) + 1) A‖ :=
  norm_maskMatrix (fun i j : Fin n ↦ (i : ℕ) ≤ (j : ℕ) + 1) A
private lemma upperTriangularSeminorm_eq_mask :
    upperTriangularSeminorm A = ‖maskMatrix (fun i j : Fin n ↦ (i : ℕ) ≤ (j : ℕ)) A‖ :=
  norm_maskMatrix (fun i j : Fin n ↦ (i : ℕ) ≤ (j : ℕ)) A
theorem sq_upperHessenbergSeminorm : upperHessenbergSeminorm A ^ 2 =
    ∑ ij : Fin n × Fin n, if (ij.1 : ℕ) ≤ (ij.2 : ℕ) + 1 then ‖A ij.1 ij.2‖ ^ 2 else 0 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
theorem sq_upperTriangularSeminorm : upperTriangularSeminorm A ^ 2 =
    ∑ ij : Fin n × Fin n, if (ij.1 : ℕ) ≤ (ij.2 : ℕ) then ‖A ij.1 ij.2‖ ^ 2 else 0 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
theorem upperHessenbergSeminorm_nonneg : 0 ≤ upperHessenbergSeminorm A := Real.sqrt_nonneg _
theorem upperTriangularSeminorm_nonneg : 0 ≤ upperTriangularSeminorm A := Real.sqrt_nonneg _
@[simp] theorem upperHessenbergSeminorm_zero :
    upperHessenbergSeminorm (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by simp [upperHessenbergSeminorm]
@[simp] theorem upperTriangularSeminorm_zero :
    upperTriangularSeminorm (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by simp [upperTriangularSeminorm]
@[simp] theorem upperHessenbergSeminorm_neg :
    upperHessenbergSeminorm (-A) = upperHessenbergSeminorm A := by simp [upperHessenbergSeminorm]
@[simp] theorem upperTriangularSeminorm_neg :
    upperTriangularSeminorm (-A) = upperTriangularSeminorm A := by simp [upperTriangularSeminorm]
/-- Triangle inequality for `upperHessenbergSeminorm`. -/
theorem upperHessenbergSeminorm_add_le :
    upperHessenbergSeminorm (A + B) ≤ upperHessenbergSeminorm A + upperHessenbergSeminorm B := by
  simpa only [upperHessenbergSeminorm_eq_mask] using norm_maskMatrix_add_le _ A B
/-- Triangle inequality for `upperTriangularSeminorm`. -/
theorem upperTriangularSeminorm_add_le :
    upperTriangularSeminorm (A + B) ≤ upperTriangularSeminorm A + upperTriangularSeminorm B := by
  simpa only [upperTriangularSeminorm_eq_mask] using norm_maskMatrix_add_le _ A B
theorem upperHessenbergSeminorm_sub_le :
    upperHessenbergSeminorm (A - B) ≤ upperHessenbergSeminorm A + upperHessenbergSeminorm B := by
  simpa [sub_eq_add_neg] using upperHessenbergSeminorm_add_le A (-B)
theorem upperTriangularSeminorm_sub_le :
    upperTriangularSeminorm (A - B) ≤ upperTriangularSeminorm A + upperTriangularSeminorm B := by
  simpa [sub_eq_add_neg] using upperTriangularSeminorm_add_le A (-B)
/-- Monotonicity `‖A‖_T ≤ ‖A‖_H`. -/
theorem upperTriangularSeminorm_le_upperHessenbergSeminorm :
    upperTriangularSeminorm A ≤ upperHessenbergSeminorm A := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun ij _ ↦ ?_)
  by_cases h1 : (ij.1 : ℕ) ≤ (ij.2 : ℕ)
  · rw [ite_eq_left h1, ite_eq_left (by omega)]
  · rw [ite_eq_right h1]; split_ifs <;> positivity
/-- Bound `‖A‖_H ≤ ‖A‖` against the full Frobenius norm. -/
theorem upperHessenbergSeminorm_le_frobenius : upperHessenbergSeminorm A ≤ ‖A‖ := by
  rw [← sq_le_sq₀ (upperHessenbergSeminorm_nonneg A) (norm_nonneg A), sq_upperHessenbergSeminorm,
    sq_frobenius_norm_eq, ← Fintype.sum_prod_type']
  refine Finset.sum_le_sum fun ij _ ↦ ?_
  by_cases h1 : (ij.1 : ℕ) ≤ (ij.2 : ℕ) + 1
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1]; positivity
/-- Bound `‖A‖_T ≤ ‖A‖` against the full Frobenius norm. -/
theorem upperTriangularSeminorm_le_frobenius : upperTriangularSeminorm A ≤ ‖A‖ :=
  (upperTriangularSeminorm_le_upperHessenbergSeminorm A).trans
    (upperHessenbergSeminorm_le_frobenius A)
/-- Entrywise bound `‖A i j‖ ≤ ‖A‖_H` for `(i : ℕ) ≤ (j : ℕ) + 1`. -/
theorem norm_apply_le_upperHessenbergSeminorm {i j : Fin n} (hij : (i : ℕ) ≤ (j : ℕ) + 1) :
    ‖A i j‖ ≤ upperHessenbergSeminorm A := by
  rw [upperHessenbergSeminorm_eq_mask]; exact norm_apply_le_maskMatrix _ A hij
/-- Entrywise bound `‖A i j‖ ≤ ‖A‖_T` for `(i : ℕ) ≤ (j : ℕ)`. -/
theorem norm_apply_le_upperTriangularSeminorm {i j : Fin n} (hij : (i : ℕ) ≤ (j : ℕ)) :
    ‖A i j‖ ≤ upperTriangularSeminorm A := by
  rw [upperTriangularSeminorm_eq_mask]; exact norm_apply_le_maskMatrix _ A hij
end SeminormAPI
/-- Scalar homogeneity of `upperHessenbergSeminorm`. -/
theorem upperHessenbergSeminorm_smul (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    upperHessenbergSeminorm (c • A) = ‖c‖ * upperHessenbergSeminorm A := by
  simpa only [upperHessenbergSeminorm_eq_mask] using norm_maskMatrix_smul _ c A
/-- Scalar homogeneity of `upperTriangularSeminorm`. -/
theorem upperTriangularSeminorm_smul (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    upperTriangularSeminorm (c • A) = ‖c‖ * upperTriangularSeminorm A := by
  simpa only [upperTriangularSeminorm_eq_mask] using norm_maskMatrix_smul _ c A
/-- `upperHessenbergSeminorm` depends only on entries `(i, j)` with `(i : ℕ) ≤ (j : ℕ) + 1`. -/
theorem upperHessenbergSeminorm_congr {A B : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ i j : Fin n, (i : ℕ) ≤ (j : ℕ) + 1 → A i j = B i j) :
    upperHessenbergSeminorm A = upperHessenbergSeminorm B := by
  simpa only [upperHessenbergSeminorm_eq_mask] using norm_maskMatrix_congr _ h
/-- `upperTriangularSeminorm` depends only on entries `(i, j)` with `(i : ℕ) ≤ (j : ℕ)`. -/
theorem upperTriangularSeminorm_congr {A B : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ i j : Fin n, (i : ℕ) ≤ (j : ℕ) → A i j = B i j) :
    upperTriangularSeminorm A = upperTriangularSeminorm B := by
  simpa only [upperTriangularSeminorm_eq_mask] using norm_maskMatrix_congr _ h
/-- If strictly lower entries satisfy `X i j = star (X j i)`, then `‖X‖ ≤ √2 * ‖X‖_T`. -/
theorem frobenius_norm_le_sqrt_two_mul_upperTriangularSeminorm {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : ∀ i j : Fin n, (j : ℕ) < (i : ℕ) → X i j = star (X j i)) :
    ‖X‖ ≤ Real.sqrt 2 * upperTriangularSeminorm X := by
  have h0 : 0 ≤ Real.sqrt 2 * upperTriangularSeminorm X :=
    mul_nonneg (Real.sqrt_nonneg 2) (upperTriangularSeminorm_nonneg X)
  rw [← sq_le_sq₀ (norm_nonneg X) h0, mul_pow, Real.sq_sqrt (by norm_num),
    sq_upperTriangularSeminorm, sq_frobenius_norm_eq]
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, ‖X i j‖ ^ 2) =
      (∑ ij : Fin n × Fin n, if (ij.1 : ℕ) ≤ (ij.2 : ℕ) then ‖X ij.1 ij.2‖ ^ 2 else 0) +
      (∑ ij : Fin n × Fin n, if (ij.2 : ℕ) < (ij.1 : ℕ) then ‖X ij.1 ij.2‖ ^ 2 else 0) := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    by_cases hij : (ij.1 : ℕ) ≤ (ij.2 : ℕ)
    · rw [ite_eq_left hij, ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right hij, ite_eq_left (by omega), zero_add]
  have hlow : (∑ ij : Fin n × Fin n, if (ij.2 : ℕ) < (ij.1 : ℕ) then ‖X ij.1 ij.2‖ ^ 2 else 0) ≤
      ∑ ij : Fin n × Fin n, if (ij.1 : ℕ) ≤ (ij.2 : ℕ) then ‖X ij.1 ij.2‖ ^ 2 else 0 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    by_cases h1 : (i : ℕ) < (j : ℕ)
    · rw [ite_eq_left h1, ite_eq_left (Nat.le_of_lt h1), hX j i h1, norm_star]
    · rw [ite_eq_right h1]; split_ifs <;> positivity
  linarith
/-- For a Hermitian matrix `X`, `‖X‖ ≤ √2 * ‖X‖_T`. -/
theorem frobenius_norm_le_sqrt_two_mul_upperTriangularSeminorm_of_isHermitian
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsHermitian) :
    ‖X‖ ≤ Real.sqrt 2 * upperTriangularSeminorm X :=
  frobenius_norm_le_sqrt_two_mul_upperTriangularSeminorm fun i j _ ↦ by
    simpa only [conjTranspose_apply] using congr_fun (congr_fun hX.symm i) j
end Seminorms

/-! ### 5. Adjacent-plane matrices and right-sweep invariance/contraction -/
section AdjacentSweep
variable {n : ℕ}
/-- Predicate characterizing an $n \times n$ matrix `P` acting only in the `(k, k + 1)`-plane. -/
def IsAdjacentPlaneMatrix (k : Fin (n - 1)) (P : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ M : Matrix (Fin 2) (Fin 2) ℂ, P = planeEmbed k M
theorem isAdjacentPlaneMatrix_def (k : Fin (n - 1)) (P : Matrix (Fin n) (Fin n) ℂ) :
    IsAdjacentPlaneMatrix k P ↔ ∃ M : Matrix (Fin 2) (Fin 2) ℂ, P = planeEmbed k M := by rfl
theorem isAdjacentPlaneMatrix_planeEmbed (k : Fin (n - 1)) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    IsAdjacentPlaneMatrix k (planeEmbed k M) := ⟨M, rfl⟩
/-- Extracts the principal $2 \times 2$ block of `P` on coordinates `(k, k + 1)`. -/
def planeExtract (k : Fin (n - 1)) (P : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b ↦
    P (if a = 0 then ⟨k.1, by omega⟩ else ⟨k.1 + 1, by omega⟩)
      (if b = 0 then ⟨k.1, by omega⟩ else ⟨k.1 + 1, by omega⟩)
@[simp] theorem planeExtract_planeEmbed (k : Fin (n - 1)) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    planeExtract k (planeEmbed k M) = M := by
  have hne : (⟨k.1 + 1, by omega⟩ : Fin n) ≠ ⟨k.1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  ext a b; fin_cases a <;> fin_cases b <;> simp [planeExtract, planeEmbed_def, hne]
theorem planeEmbed_injective (k : Fin (n - 1)) : Function.Injective (planeEmbed k) :=
  fun _ _ h ↦ by simpa using congr_arg (planeExtract k) h
theorem planeEmbed_planeExtract {k : Fin (n - 1)} {P : Matrix (Fin n) (Fin n) ℂ}
    (hP : IsAdjacentPlaneMatrix k P) : planeEmbed k (planeExtract k P) = P := by
  rcases hP with ⟨M, rfl⟩; simp
@[simp] theorem planeEmbed_mem_unitaryGroup_iff (k : Fin (n - 1)) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    planeEmbed k M ∈ Matrix.unitaryGroup (Fin n) ℂ ↔ M ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  refine ⟨fun h ↦ ?_, planeEmbed_mem_unitaryGroup k⟩
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at h ⊢; apply planeEmbed_injective k
  rw [planeEmbed_mul, ← planeEmbed_conjTranspose, h, planeEmbed_one]
/-- Entrywise characterization of `IsAdjacentPlaneMatrix k P` outside the `(k, k + 1)` block. -/
theorem isAdjacentPlaneMatrix_iff_apply (k : Fin (n - 1)) (P : Matrix (Fin n) (Fin n) ℂ) :
    IsAdjacentPlaneMatrix k P ↔ ∀ i j : Fin n,
      ((i : ℕ) ≠ k.1 ∧ (i : ℕ) ≠ k.1 + 1) ∨ ((j : ℕ) ≠ k.1 ∧ (j : ℕ) ≠ k.1 + 1) →
        P i j = if i = j then 1 else 0 := by
  let k₀ : Fin n := ⟨k.1, by omega⟩; let k₁ : Fin n := ⟨k.1 + 1, by omega⟩
  have hne10 : k₁ ≠ k₀ := Fin.ne_of_val_ne (by dsimp [k₀, k₁]; omega)
  refine ⟨?_, fun h ↦ ⟨planeExtract k P, ?_⟩⟩
  · rintro ⟨M, rfl⟩ i j (⟨hi0, hi1⟩ | ⟨hj0, hj1⟩)
    · exact planeEmbed_apply_of_ne_row k M (Fin.ne_of_val_ne hi0) (Fin.ne_of_val_ne hi1) j
    · exact planeEmbed_apply_of_ne_col k M i (Fin.ne_of_val_ne hj0) (Fin.ne_of_val_ne hj1)
  · ext i j; rcases eq_or_ne i k₀ with rfl | hi0
    · rcases eq_or_ne j k₀ with rfl | hj0; · simp [planeEmbed_def, planeExtract, k₀]
      rcases eq_or_ne j k₁ with rfl | hj1; · simp [planeEmbed_def, planeExtract, k₀, k₁, hne10]
      rw [h k₀ j (Or.inr ⟨Fin.val_ne_of_ne hj0, Fin.val_ne_of_ne hj1⟩),
        planeEmbed_apply_of_ne_col k _ k₀ hj0 hj1]
    · rcases eq_or_ne i k₁ with rfl | hi1
      · rcases eq_or_ne j k₀ with rfl | hj0; · simp [planeEmbed_def, planeExtract, k₀, k₁, hne10]
        rcases eq_or_ne j k₁ with rfl | hj1; · simp [planeEmbed_def, planeExtract, k₀, k₁, hne10]
        rw [h k₁ j (Or.inr ⟨Fin.val_ne_of_ne hj0, Fin.val_ne_of_ne hj1⟩),
          planeEmbed_apply_of_ne_col k _ k₁ hj0 hj1]
      · rw [h i j (Or.inl ⟨Fin.val_ne_of_ne hi0, Fin.val_ne_of_ne hi1⟩),
          planeEmbed_apply_of_ne_row k _ hi0 hi1]

private def hesstriActive (s : ℕ) (i j : Fin n) : Prop :=
  (i : ℕ) ≤ (j : ℕ) ∨ ((i : ℕ) = (j : ℕ) + 1 ∧ (j : ℕ) < s)
private instance instDecidableHesstriActive (s : ℕ) (i j : Fin n) :
    Decidable (hesstriActive s i j) := by unfold hesstriActive; infer_instance
private lemma ite_active_pos {s : ℕ} {i j : Fin n} (h : hesstriActive s i j) (x : ℝ) :
    (if hesstriActive s i j then x else 0) = x := ite_eq_left h
private lemma ite_active_neg {s : ℕ} {i j : Fin n} (h : ¬hesstriActive s i j) (x : ℝ) :
    (if hesstriActive s i j then x else 0) = 0 := ite_eq_right h

private lemma hesstri_step_eq (k : Fin (n - 1)) (M : Matrix (Fin 2) (Fin 2) ℂ)
    {B₁ B₂ : Matrix (Fin n) (Fin n) ℂ}
    (hB : ∀ i j : Fin n, hesstriActive (k.1 + 1) i j → B₁ i j = B₂ i j)
    {i j : Fin n} (hij : hesstriActive k.1 i j) :
    (B₁ * (planeEmbed k M)ᴴ) i j = (B₂ * (planeEmbed k M)ᴴ) i j := by
  rcases eq_or_ne j ⟨k.1, by omega⟩ with rfl | hj0
  · have hi : (i : ℕ) ≤ k.1 := by rcases hij with hle | ⟨_, hlt⟩ <;> dsimp at * <;> omega
    rw [mul_planeEmbed_conjTranspose_apply_k0, mul_planeEmbed_conjTranspose_apply_k0,
      hB i ⟨k.1, by omega⟩ (Or.inl hi), hB i ⟨k.1 + 1, by omega⟩ (Or.inl (by dsimp; omega))]
  · rcases eq_or_ne j ⟨k.1 + 1, by omega⟩ with rfl | hj1
    · have hi : (i : ℕ) ≤ k.1 + 1 := by rcases hij with hle | ⟨_, hlt⟩ <;> dsimp at * <;> omega
      rw [mul_planeEmbed_conjTranspose_apply_k1, mul_planeEmbed_conjTranspose_apply_k1,
        hB i ⟨k.1, by omega⟩ (by dsimp [hesstriActive]; omega),
        hB i ⟨k.1 + 1, by omega⟩ (Or.inl hi)]
    · rw [mul_planeEmbed_conjTranspose_apply_of_ne k M B₁ i hj0 hj1,
        mul_planeEmbed_conjTranspose_apply_of_ne k M B₂ i hj0 hj1]
      exact hB i j (by dsimp [hesstriActive] at hij ⊢; omega)

private lemma sum_le_sum_of_eq_off_pair (k : Fin (n - 1)) (f g : Fin n → ℝ)
    (hoff : ∀ j : Fin n, j ≠ ⟨k.1, by omega⟩ → j ≠ ⟨k.1 + 1, by omega⟩ → f j = g j)
    (hpair : f ⟨k.1, by omega⟩ + f ⟨k.1 + 1, by omega⟩ ≤
      g ⟨k.1, by omega⟩ + g ⟨k.1 + 1, by omega⟩) : ∑ j : Fin n, f j ≤ ∑ j : Fin n, g j := by
  let k₀ : Fin n := ⟨k.1, by omega⟩; let k₁ : Fin n := ⟨k.1 + 1, by omega⟩
  have hk₁ : k₁ ∈ Finset.univ.erase k₀ :=
    Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [k₀, k₁]; omega), Finset.mem_univ k₁⟩
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ k₀), ← Finset.add_sum_erase _ f hk₁,
    ← Finset.add_sum_erase _ g (Finset.mem_univ k₀), ← Finset.add_sum_erase _ g hk₁,
    Finset.sum_congr rfl fun j hj ↦ hoff j (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
      (Finset.mem_erase.mp hj).1]
  linarith

private lemma hesstri_step_norm_sq_le (k : Fin (n - 1)) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    (∑ i : Fin n, ∑ j : Fin n,
        if hesstriActive k.1 i j then ‖(B * (planeEmbed k M)ᴴ) i j‖ ^ 2 else 0) ≤
      ∑ i : Fin n, ∑ j : Fin n,
        if hesstriActive (k.1 + 1) i j then ‖B i j‖ ^ 2 else 0 := by
  refine Finset.sum_le_sum fun i _ ↦ sum_le_sum_of_eq_off_pair k _ _ ?_ ?_
  · intro j hj0 hj1; have hj0' : (j : ℕ) ≠ k.1 := Fin.val_ne_of_ne hj0
    have hact : hesstriActive k.1 i j ↔ hesstriActive (k.1 + 1) i j := by
      dsimp [hesstriActive]; omega
    rw [mul_planeEmbed_conjTranspose_apply_of_ne k M B i hj0 hj1]
    by_cases ha : hesstriActive k.1 i j
    · rw [ite_eq_left ha, ite_eq_left (hact.mp ha)]
    · rw [ite_eq_right ha, ite_eq_right (mt hact.mpr ha)]
  · set v : Fin 2 → ℂ := ![B i ⟨k.1, by omega⟩, B i ⟨k.1 + 1, by omega⟩]
    have hrot : ‖(M.map star *ᵥ v) 0‖ ^ 2 + ‖(M.map star *ᵥ v) 1‖ ^ 2 =
        ‖B i ⟨k.1, by omega⟩‖ ^ 2 + ‖B i ⟨k.1 + 1, by omega⟩‖ ^ 2 := by
      have hlp := congr_arg (· ^ 2) (norm_toLp_unitary_mulVec (map_star_mem_unitaryGroup hM) v)
      simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, v] using hlp
    have hk0 : (B * (planeEmbed k M)ᴴ) i ⟨k.1, by omega⟩ = (M.map star *ᵥ v) 0 :=
      mul_planeEmbed_conjTranspose_apply_k0 k M B i
    have hk1 : (B * (planeEmbed k M)ᴴ) i ⟨k.1 + 1, by omega⟩ = (M.map star *ᵥ v) 1 :=
      mul_planeEmbed_conjTranspose_apply_k1 k M B i
    by_cases hi1 : (i : ℕ) ≤ k.1
    · rw [ite_active_pos (Or.inl hi1), ite_active_pos (Or.inl (by dsimp; omega)),
        ite_active_pos (Or.inl hi1), ite_active_pos (Or.inl (by dsimp; omega)), hk0, hk1, hrot]
    · by_cases hi2 : (i : ℕ) = k.1 + 1
      · have hp : ∀ {j : Fin n}, k.1 ≤ (j : ℕ) → hesstriActive (k.1 + 1) i j := fun _ ↦ by
          dsimp [hesstriActive]; omega
        rw [ite_active_neg (by dsimp [hesstriActive]; omega),
          ite_active_pos (Or.inl (by dsimp; omega)), ite_active_pos (hp le_rfl),
          ite_active_pos (hp (by dsimp; omega)), zero_add, hk1, ← hrot]
        linarith [sq_nonneg ‖(M.map star *ᵥ v) 0‖]
      · have hn : ∀ s' (j : Fin n), s' ≤ k.1 + 1 → (j : ℕ) ≤ k.1 + 1 → ¬hesstriActive s' i j :=
          fun _ _ _ _ ↦ by dsimp [hesstriActive]; omega
        rw [ite_active_neg (hn _ _ (by omega) (by dsimp; omega)),
          ite_active_neg (hn _ _ (by omega) (by dsimp; omega)),
          ite_active_neg (hn _ _ le_rfl (by dsimp; omega)),
          ite_active_neg (hn _ _ le_rfl (by dsimp; omega))]

private lemma lem_hesstri_suffix (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) (s : ℕ) :
    (∀ B₁ B₂ : Matrix (Fin n) (Fin n) ℂ,
      (∀ i j : Fin n, (i : ℕ) ≤ (j : ℕ) + 1 → B₁ i j = B₂ i j) →
      ∀ i j : Fin n, hesstriActive s i j →
        (B₁ * (planeSweepSuffix Q s)ᴴ) i j = (B₂ * (planeSweepSuffix Q s)ᴴ) i j) ∧
    ((∀ k : Fin (n - 1), Q k ∈ Matrix.unitaryGroup (Fin 2) ℂ) →
      ∀ B : Matrix (Fin n) (Fin n) ℂ,
        (∑ i : Fin n, ∑ j : Fin n,
            if hesstriActive s i j then ‖(B * (planeSweepSuffix Q s)ᴴ) i j‖ ^ 2 else 0) ≤
          ∑ i : Fin n, ∑ j : Fin n, if (i : ℕ) ≤ (j : ℕ) + 1 then ‖B i j‖ ^ 2 else 0) := by
  generalize ht : (n - 1) - s = t; induction t generalizing s with
  | zero =>
    have hs : n - 1 ≤ s := by omega
    refine ⟨fun B₁ B₂ hB i j hij ↦ ?_, fun _ B ↦ ?_⟩
    · rw [planeSweepSuffix_of_ge Q hs, conjTranspose_one, Matrix.mul_one, Matrix.mul_one]
      exact hB i j (by dsimp [hesstriActive] at hij; omega)
    · rw [planeSweepSuffix_of_ge Q hs, conjTranspose_one, Matrix.mul_one]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      by_cases h1 : hesstriActive s i j
      · rw [ite_eq_left h1, ite_eq_left (by dsimp [hesstriActive] at h1; omega)]
      · rw [ite_eq_right h1]; split_ifs <;> positivity
  | succ m ih =>
    let k : Fin (n - 1) := ⟨s, by omega⟩
    obtain ⟨ih_eq, ih_norm⟩ := ih (s + 1) (by omega)
    have hmul (X : Matrix (Fin n) (Fin n) ℂ) :
        X * (planeSweepSuffix Q s)ᴴ =
          (X * (planeSweepSuffix Q (s + 1))ᴴ) * (planeEmbed k (Q k))ᴴ := by
      change X * (planeSweepSuffix Q k.1)ᴴ = _
      rw [planeSweepSuffix_step Q k, conjTranspose_mul, Matrix.mul_assoc]
    refine ⟨fun B₁ B₂ hB i j hij ↦ ?_, fun hQ B ↦ ?_⟩
    · rw [hmul B₁, hmul B₂]; exact hesstri_step_eq k (Q k) (ih_eq B₁ B₂ hB) hij
    · simp_rw [hmul B]
      exact (hesstri_step_norm_sq_le k (hQ k) (B * (planeSweepSuffix Q (s + 1))ᴴ)).trans
        (ih_norm hQ B)

/-- The upper-triangular part `(i : ℕ) ≤ (j : ℕ)` of `B * (planeSweepProd Q)ᴴ` depends only on the
upper-Hessenberg part `(i : ℕ) ≤ (j : ℕ) + 1` of `B`. -/
theorem lem_hesstri_eq (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ)
    {B₁ B₂ : Matrix (Fin n) (Fin n) ℂ}
    (hB : ∀ i j : Fin n, (i : ℕ) ≤ (j : ℕ) + 1 → B₁ i j = B₂ i j)
    {i j : Fin n} (hij : (i : ℕ) ≤ (j : ℕ)) :
    (B₁ * (planeSweepProd Q)ᴴ) i j = (B₂ * (planeSweepProd Q)ᴴ) i j := by
  rw [← planeSweepSuffix_zero]; exact (lem_hesstri_suffix Q 0).1 B₁ B₂ hB i j (Or.inl hij)
/-- Congruence of `upperTriangularSeminorm (B * (planeSweepProd Q)ᴴ)` from upper-Hessenberg
agreement of `B₁` and `B₂`. -/
theorem upperTriangularSeminorm_mul_planeSweepProd_conjTranspose_congr
    (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) {B₁ B₂ : Matrix (Fin n) (Fin n) ℂ}
    (hB : ∀ i j : Fin n, (i : ℕ) ≤ (j : ℕ) + 1 → B₁ i j = B₂ i j) :
    upperTriangularSeminorm (B₁ * (planeSweepProd Q)ᴴ) =
      upperTriangularSeminorm (B₂ * (planeSweepProd Q)ᴴ) :=
  upperTriangularSeminorm_congr fun _ _ hij ↦ lem_hesstri_eq Q hB hij
/-- Unitary plane-sweep contraction `‖B * (planeSweepProd Q)ᴴ‖_T ≤ ‖B‖_H`. -/
theorem lem_hesstri_norm_le {Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ}
    (hQ : ∀ k : Fin (n - 1), Q k ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    upperTriangularSeminorm (B * (planeSweepProd Q)ᴴ) ≤ upperHessenbergSeminorm B := by
  refine Real.sqrt_le_sqrt ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← planeSweepSuffix_zero]
  have h0 : ∀ i j : Fin n, hesstriActive 0 i j ↔ (i : ℕ) ≤ (j : ℕ) := fun i j ↦ by
    dsimp [hesstriActive]; omega
  simpa only [h0] using (lem_hesstri_suffix Q 0).2 hQ B
private lemma list_prod_eq_planeSweepProd {P_fam : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ}
    (hP : ∀ k : Fin (n - 1), IsAdjacentPlaneMatrix k (P_fam k)) :
    (List.ofFn P_fam).prod = planeSweepProd (fun k ↦ planeExtract k (P_fam k)) := by
  rw [planeSweepProd_def]; congr 2; funext k; exact (planeEmbed_planeExtract (hP k)).symm
/-- Upper-triangular determination of `B * Pᴴ` for a family `P_fam` of adjacent-plane matrices. -/
theorem lem_hesstri_adjacent_eq {P_fam : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ}
    (hP : ∀ k : Fin (n - 1), IsAdjacentPlaneMatrix k (P_fam k))
    {B₁ B₂ : Matrix (Fin n) (Fin n) ℂ}
    (hB : ∀ i j : Fin n, (i : ℕ) ≤ (j : ℕ) + 1 → B₁ i j = B₂ i j)
    {i j : Fin n} (hij : (i : ℕ) ≤ (j : ℕ)) :
    (B₁ * (List.ofFn P_fam).prodᴴ) i j = (B₂ * (List.ofFn P_fam).prodᴴ) i j := by
  rw [list_prod_eq_planeSweepProd hP]; exact lem_hesstri_eq _ hB hij
/-- Unitary contraction `‖B * Pᴴ‖_T ≤ ‖B‖_H` for a family `P_fam` of adjacent-plane matrices. -/
theorem lem_hesstri_adjacent_norm_le {P_fam : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ}
    (hP : ∀ k : Fin (n - 1), IsAdjacentPlaneMatrix k (P_fam k))
    (hU : ∀ k : Fin (n - 1), P_fam k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    upperTriangularSeminorm (B * (List.ofFn P_fam).prodᴴ) ≤ upperHessenbergSeminorm B := by
  rw [list_prod_eq_planeSweepProd hP]; refine lem_hesstri_norm_le (fun k ↦ ?_) B
  rw [← planeEmbed_mem_unitaryGroup_iff k, planeEmbed_planeExtract (hP k)]; exact hU k
/-- Combined upper-triangular determination and unitary seminorm contraction for `P = P_2 ⋯ P_n`. -/
theorem lem_hesstri {P_fam : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ}
    (hP : ∀ k : Fin (n - 1), IsAdjacentPlaneMatrix k (P_fam k)) :
    let P := (List.ofFn P_fam).prod
    (∀ ⦃B₁ B₂ : Matrix (Fin n) (Fin n) ℂ⦄,
      (∀ i j : Fin n, (i : ℕ) ≤ (j : ℕ) + 1 → B₁ i j = B₂ i j) →
      ∀ i j : Fin n, (i : ℕ) ≤ (j : ℕ) → (B₁ * Pᴴ) i j = (B₂ * Pᴴ) i j) ∧
    ((∀ k : Fin (n - 1), P_fam k ∈ Matrix.unitaryGroup (Fin n) ℂ) →
      ∀ B : Matrix (Fin n) (Fin n) ℂ,
        upperTriangularSeminorm (B * Pᴴ) ≤ upperHessenbergSeminorm B) :=
  ⟨fun _ _ hB _ _ hij ↦ lem_hesstri_adjacent_eq hP hB hij,
    fun hU B ↦ lem_hesstri_adjacent_norm_le hP hU B⟩
end AdjacentSweep
end Papers.arxiv_2102_12186
