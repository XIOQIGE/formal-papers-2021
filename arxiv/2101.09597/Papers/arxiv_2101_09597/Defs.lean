module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadi, Giorgis Petridis, "Almost
   orthogonal subsets of vector spaces over finite fields", arXiv:2101.09597,
   https://arxiv.org/abs/2101.09597, DOI: https://doi.org/10.1016/j.ejc.2022.103515. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.BilinearForm.CharTwo
public import Mathlib.Algebra.Group.Even
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.LinearAlgebra.BilinearForm.Isometry

/-!
# Core Definitions for Almost Orthogonal Subsets over Finite Fields

This module formalizes the foundational definitions, bilinear form invariants, canonical normal
forms, orthogonality predicates, extremal quantities, neighbourhood decompositions, and the
non-orthogonality graph from `arXiv:2101.09597` (Ali Mohammadi and Giorgis Petridis, *Almost
orthogonal subsets of vector spaces over finite fields*).

## Main declarations

* `Papers.arxiv_2101_09597.IsMatrixCongruent`: congruence equivalence $A = M^T B M$ of square
  matrices with invertible $M$.
* `Papers.arxiv_2101_09597.matrixDirectSum`: block-diagonal direct sum $M_1 \oplus M_2$ of
  square matrices.
* `Papers.arxiv_2101_09597.epsilon` and `Papers.arxiv_2101_09597.subspaceEpsilon`: the
  discriminant-type invariant $\varepsilon(\mathcal{B}) \in \{0, 1, \gamma\}$ of a bilinear form.
* `Papers.arxiv_2101_09597.oddNormalForm`, `Papers.arxiv_2101_09597.evenNormalForm`,
  `Papers.arxiv_2101_09597.dotProductForm`: canonical normal-form bilinear forms on $F^n$
  (complementing `Matrix.blockHyperbolic` from `PaperLib.LinearAlgebra.BilinearForm.CharTwo`).
* `Papers.arxiv_2101_09597.IsMutuallyOrthogonal`, `Papers.arxiv_2101_09597.IsSelfOrthogonal`,
  `Papers.arxiv_2101_09597.IsOrthogonalSet`, `Papers.arxiv_2101_09597.IsKLOrthogonal`,
  `Papers.arxiv_2101_09597.IsOrthogonalSubspace`: orthogonality notions on $V \setminus \{0\}$.
* `Papers.arxiv_2101_09597.maxKLOrthogonalCard` and
  `Papers.arxiv_2101_09597.maxOrthogonalDim`: the extremal size $\mathcal{S}_{k,l}$ and maximum
  isotropic subspace dimension $d_n$.
* `Papers.arxiv_2101_09597.subsetOrthogonal`, `Papers.arxiv_2101_09597.nonOrthNeigh`,
  `Papers.arxiv_2101_09597.selfOrthNeigh`, `Papers.arxiv_2101_09597.nonSelfOrthNeigh`,
  `Papers.arxiv_2101_09597.selfOrthSpan`, `Papers.arxiv_2101_09597.pairOrthSubset`,
  `Papers.arxiv_2101_09597.nonSelfOrthSubset`, `Papers.arxiv_2101_09597.nonOrthGraph`:
  orthogonal complements, neighbourhood decompositions $S_{\bm{s}} = R_{\bm{s}} \sqcup T_{\bm{s}}$,
  $V_{\bm{s}} = \langle R_{\bm{s}} \rangle$, $S_{\bm{x}\bm{y}}$, $D$, and the non-orthogonality
  simple graph.

## Source correspondence

* Section 1.2 (`main.tex` lines 95–141): bilinear forms, congruence equivalence,
  $\varepsilon(\mathcal{B})$, normal forms ``, ``, hyperbolic
  form `` (via `Matrix.blockHyperbolic`), ``, and
  $X^\perp$.
* Section 2 & 3.1 (`main.tex` lines 340–345, 407–419, 512, 542–548, 590–595): $d_n$,
  ``, `` ($S_{\bm{s}}, R_{\bm{s}}, T_{\bm{s}}, V_{\bm{s}}$),
  $S_{\bm{x}\bm{y}}$, $D$, and the non-orthogonality graph $G$.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2101_09597

open LinearMap (BilinForm)
open scoped Matrix

/-! ### Matrix congruence, direct sums, and standard bilinear forms -/

section MatrixForms

variable {F : Type*} [CommRing F]

/-- Two $n \times n$ matrices $A, B$ over $F$ are congruent if $A = M^T B M$ for some matrix $M$
with invertible determinant. -/
def IsMatrixCongruent {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ M : Matrix (Fin n) (Fin n) F, IsUnit M.det ∧ A = Mᵀ * B * M

lemma isMatrixCongruent_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) :
    IsMatrixCongruent A B = ∃ M : Matrix (Fin n) (Fin n) F, IsUnit M.det ∧ A = Mᵀ * B * M := by
  rfl

@[simp]
lemma isMatrixCongruent_iff {n : ℕ} {A B : Matrix (Fin n) (Fin n) F} :
    IsMatrixCongruent A B ↔ ∃ M : Matrix (Fin n) (Fin n) F, IsUnit M.det ∧ A = Mᵀ * B * M := by
  rfl

/-- Block-diagonal direct sum $M_1 \oplus M_2$ of an $n_1 \times n_1$ matrix and an
$n_2 \times n_2$ matrix, indexed by `Fin (n₁ + n₂)` via `finSumFinEquiv`. -/
def matrixDirectSum {n₁ n₂ : ℕ} (M₁ : Matrix (Fin n₁) (Fin n₁) F)
    (M₂ : Matrix (Fin n₂) (Fin n₂) F) : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) F :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₁ 0 0 M₂)

lemma matrixDirectSum_def {n₁ n₂ : ℕ} (M₁ : Matrix (Fin n₁) (Fin n₁) F)
    (M₂ : Matrix (Fin n₂) (Fin n₂) F) :
    matrixDirectSum M₁ M₂ =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₁ 0 0 M₂) := by
  rfl

@[simp]
lemma det_matrixDirectSum {n₁ n₂ : ℕ} (M₁ : Matrix (Fin n₁) (Fin n₁) F)
    (M₂ : Matrix (Fin n₂) (Fin n₂) F) :
    (matrixDirectSum M₁ M₂).det = M₁.det * M₂.det := by
  simp [matrixDirectSum_def, Matrix.det_fromBlocks_zero₂₁]

variable (F) in
/-- Standard dot-product bilinear form $(x, y) \mapsto \sum_i x_i y_i$ on $F^n$. -/
def dotProductForm (n : ℕ) : BilinForm F (Fin n → F) :=
  Matrix.toBilin' (1 : Matrix (Fin n) (Fin n) F)

variable (F) in
lemma dotProductForm_def (n : ℕ) :
    dotProductForm F n = Matrix.toBilin' (1 : Matrix (Fin n) (Fin n) F) := by
  rfl

@[simp]
lemma dotProductForm_apply {n : ℕ} (x y : Fin n → F) :
    dotProductForm F n x y = ∑ i : Fin n, x i * y i := by
  simp [dotProductForm_def, Matrix.toBilin'_apply, Matrix.one_apply]

@[simp]
lemma toMatrix'_dotProductForm (n : ℕ) :
    BilinForm.toMatrix' (dotProductForm F n) = (1 : Matrix (Fin n) (Fin n) F) := by
  simp [dotProductForm_def]

lemma isSymm_dotProductForm (n : ℕ) : (dotProductForm F n).IsSymm :=
  ⟨fun x y ↦ by simp [mul_comm]⟩

variable (F) in
/-- `dotProductForm F n` is non-degenerate over any commutative ring $F$. -/
theorem nondegenerate_dotProductForm (n : ℕ) : (dotProductForm F n).Nondegenerate := by
  have hleft : ∀ x : Fin n → F, (∀ y : Fin n → F, dotProductForm F n x y = 0) → x = 0 := by
    intro x hx; ext i
    have hi := hx (Pi.single i 1)
    rw [dotProductForm_apply, Finset.sum_eq_single i] at hi
    exacts [by simpa using hi, fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji],
      fun hmem ↦ absurd (Finset.mem_univ i) hmem]
  exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ by rw [(isSymm_dotProductForm n).eq]; exact hy x⟩

/-- Odd-dimension canonical normal-form bilinear form
$(x, y) \mapsto x_1 y_1 - x_2 y_2 + \dots - x_{n-1} y_{n-1} + e x_n y_n$ on $F^n$. -/
def oddNormalForm (n : ℕ) (e : F) : BilinForm F (Fin n → F) :=
  Matrix.toBilin' (Matrix.diagonal fun i : Fin n ↦
    if (i : ℕ) + 1 = n then e else (-1 : F) ^ (i : ℕ))

lemma oddNormalForm_def (n : ℕ) (e : F) :
    oddNormalForm n e = Matrix.toBilin' (Matrix.diagonal fun i : Fin n ↦
      if (i : ℕ) + 1 = n then e else (-1 : F) ^ (i : ℕ)) := by
  rfl

@[simp]
lemma toMatrix'_oddNormalForm (n : ℕ) (e : F) :
    BilinForm.toMatrix' (oddNormalForm n e) =
      Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) + 1 = n then e else (-1 : F) ^ (i : ℕ) := by
  simp [oddNormalForm_def]

@[simp]
lemma oddNormalForm_apply {n : ℕ} (e : F) (x y : Fin n → F) :
    oddNormalForm n e x y =
      ∑ i : Fin n, (if (i : ℕ) + 1 = n then e else (-1 : F) ^ (i : ℕ)) * (x i * y i) := by
  rw [oddNormalForm_def, Matrix.toBilin'_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq]
    ring
  · intro j _ hji
    simp [Matrix.diagonal_apply_ne' _ hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma isSymm_oddNormalForm (n : ℕ) (e : F) : (oddNormalForm n e).IsSymm :=
  ⟨fun x y ↦ by simp [mul_comm]⟩

/-- Even-dimension canonical normal-form bilinear form
$(x, y) \mapsto x_1 y_1 - x_2 y_2 + \dots + x_{n-1} y_{n-1} - e x_n y_n$ on $F^n$. -/
def evenNormalForm (n : ℕ) (e : F) : BilinForm F (Fin n → F) :=
  Matrix.toBilin' (Matrix.diagonal fun i : Fin n ↦
    if (i : ℕ) + 1 = n then -e else (-1 : F) ^ (i : ℕ))

lemma evenNormalForm_def (n : ℕ) (e : F) :
    evenNormalForm n e = Matrix.toBilin' (Matrix.diagonal fun i : Fin n ↦
      if (i : ℕ) + 1 = n then -e else (-1 : F) ^ (i : ℕ)) := by
  rfl

@[simp]
lemma toMatrix'_evenNormalForm (n : ℕ) (e : F) :
    BilinForm.toMatrix' (evenNormalForm n e) =
      Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) + 1 = n then -e else (-1 : F) ^ (i : ℕ) := by
  simp [evenNormalForm_def]

@[simp]
lemma evenNormalForm_apply {n : ℕ} (e : F) (x y : Fin n → F) :
    evenNormalForm n e x y =
      ∑ i : Fin n, (if (i : ℕ) + 1 = n then -e else (-1 : F) ^ (i : ℕ)) * (x i * y i) := by
  rw [evenNormalForm_def, Matrix.toBilin'_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq]
    ring
  · intro j _ hji
    simp [Matrix.diagonal_apply_ne' _ hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma isSymm_evenNormalForm (n : ℕ) (e : F) : (evenNormalForm n e).IsSymm :=
  ⟨fun x y ↦ by simp [mul_comm]⟩

end MatrixForms

/-! ### The discriminant-type invariant $\varepsilon(\mathcal{B})$ -/

section Epsilon

variable {F : Type*} [Field F]

private lemma toMatrix_pi_basisFun_eq_toMatrix' {n : ℕ} (B : BilinForm F (Fin n → F)) :
    BilinForm.toMatrix (Pi.basisFun F (Fin n)) B = BilinForm.toMatrix' B := by
  ext i j
  simp [BilinForm.toMatrix_apply, BilinForm.toMatrix'_apply]

/-- The invariant $\varepsilon(\mathcal{B}) \in \{0, 1, \gamma\}$ of a bilinear form $\mathcal{B}$
on $F^n$ with associated matrix $A$ and chosen non-square parameter $\gamma \in F$:
$0$ when $\det A = 0$; $1$ when $\det A \neq 0$ and $(-1)^{\lfloor n/2 \rfloor} \det A$ is a
square; and $\gamma$ otherwise. -/
noncomputable def epsilon {n : ℕ} (γ : F) (B : BilinForm F (Fin n → F)) : F := by
  classical
  let A := BilinForm.toMatrix' B
  let k := n / 2
  exact if A.det = 0 then 0
    else if (Even k ∧ IsSquare A.det) ∨ (Odd k ∧ IsSquare (-A.det)) then 1
    else γ

lemma epsilon_def {n : ℕ} (γ : F) (B : BilinForm F (Fin n → F)) :
    epsilon γ B = by
      classical
      let A := BilinForm.toMatrix' B
      let k := n / 2
      exact if A.det = 0 then 0
        else if (Even k ∧ IsSquare A.det) ∨ (Odd k ∧ IsSquare (-A.det)) then 1
        else γ := by
  rfl

private lemma even_or_odd_isSquare_iff {a : F} (k : ℕ) :
    ((Even k ∧ IsSquare a) ∨ (Odd k ∧ IsSquare (-a))) ↔ IsSquare ((-1 : F) ^ k * a) := by
  rcases Nat.even_or_odd k with hk | hk
  · have hno : ¬ Odd k := Nat.not_odd_iff_even.mpr hk
    simp [hk, hno, hk.neg_one_pow]
  · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr hk
    simp [hk, hne, hk.neg_one_pow]

lemma epsilon_eq_ite_signed_det {n : ℕ} (γ : F) (B : BilinForm F (Fin n → F)) :
    epsilon γ B = by
      classical
      exact if (BilinForm.toMatrix' B).det = 0 then 0
        else if IsSquare ((-1 : F) ^ (n / 2) * (BilinForm.toMatrix' B).det) then 1
        else γ := by
  classical
  simp only [epsilon_def, even_or_odd_isSquare_iff]

@[simp]
lemma epsilon_of_not_nondegenerate {n : ℕ} (γ : F) {B : BilinForm F (Fin n → F)}
    (hB : ¬ B.Nondegenerate) : epsilon γ B = 0 := by
  have hdet : (BilinForm.toMatrix' B).det = 0 := by
    rw [BilinForm.nondegenerate_iff_det_ne_zero (Pi.basisFun F (Fin n)),
      toMatrix_pi_basisFun_eq_toMatrix'] at hB
    exact not_not.mp hB
  rw [epsilon_eq_ite_signed_det]
  simp [hdet]

private lemma det_toMatrix'_ne_zero_of_nondegenerate {n : ℕ} {B : BilinForm F (Fin n → F)}
    (hB : B.Nondegenerate) : (BilinForm.toMatrix' B).det ≠ 0 := by
  rwa [BilinForm.nondegenerate_iff_det_ne_zero (Pi.basisFun F (Fin n)),
    toMatrix_pi_basisFun_eq_toMatrix'] at hB

lemma epsilon_eq_one_or_gamma {n : ℕ} (γ : F) {B : BilinForm F (Fin n → F)}
    (hB : B.Nondegenerate) : epsilon γ B = 1 ∨ epsilon γ B = γ := by
  have hdet := det_toMatrix'_ne_zero_of_nondegenerate hB
  rw [epsilon_eq_ite_signed_det]
  classical
  simp only [hdet, ↓reduceIte]
  split_ifs <;> simp

lemma epsilon_eq_one_iff {n : ℕ} {γ : F} (hγ : γ ≠ 1) {B : BilinForm F (Fin n → F)}
    (hB : B.Nondegenerate) :
    epsilon γ B = 1 ↔ IsSquare ((-1 : F) ^ (n / 2) * (BilinForm.toMatrix' B).det) := by
  have hdet := det_toMatrix'_ne_zero_of_nondegenerate hB
  rw [epsilon_eq_ite_signed_det]
  classical
  simp only [hdet, ↓reduceIte]
  split_ifs with hsq
  · simp [hsq]
  · simp [hγ, hsq]

lemma epsilon_eq_gamma_iff {n : ℕ} {γ : F} (hγ : γ ≠ 1) {B : BilinForm F (Fin n → F)}
    (hB : B.Nondegenerate) :
    epsilon γ B = γ ↔ ¬ IsSquare ((-1 : F) ^ (n / 2) * (BilinForm.toMatrix' B).det) := by
  have hdet := det_toMatrix'_ne_zero_of_nondegenerate hB
  rw [epsilon_eq_ite_signed_det]
  classical
  simp only [hdet, ↓reduceIte]
  split_ifs with hsq
  · simp [hγ.symm, hsq]
  · simp [hsq]

/-- Basis-independent extension of $\varepsilon(\mathcal{B})$ to any finite-dimensional vector
space $V$ over $F$, agreeing with `epsilon` on $F^n$ and invariant under bilinear isometries. -/
noncomputable def subspaceEpsilon {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (γ : F) (B : BilinForm F V) : F := by
  classical
  let b := Module.finBasis F V
  let A := BilinForm.toMatrix b B
  exact if A.det = 0 then 0
    else if IsSquare ((-1 : F) ^ (Module.finrank F V / 2) * A.det) then 1
    else γ

lemma subspaceEpsilon_def {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (γ : F) (B : BilinForm F V) :
    subspaceEpsilon γ B = by
      classical
      let b := Module.finBasis F V
      let A := BilinForm.toMatrix b B
      exact if A.det = 0 then 0
        else if IsSquare ((-1 : F) ^ (Module.finrank F V / 2) * A.det) then 1
        else γ := by
  rfl

private lemma isSquare_mul_sq_iff {a u : F} (hu : u ≠ 0) :
    IsSquare (a * u ^ 2) ↔ IsSquare a := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r / u, ?_⟩
    have : (r / u) * (r / u) = r * r / (u ^ 2) := by ring
    rw [this, ← hr, mul_div_cancel_right₀ a (pow_ne_zero 2 hu)]
  · rintro ⟨r, rfl⟩
    exact ⟨r * u, by ring⟩

/-- For any basis $b$ of $V$, `subspaceEpsilon γ B` is computed by the determinant of
`BilinForm.toMatrix b B`. -/
theorem subspaceEpsilon_eq_of_basis {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {m : ℕ} (b : Module.Basis (Fin m) F V) (γ : F) (B : BilinForm F V) :
    subspaceEpsilon γ B = by
      classical
      let A := BilinForm.toMatrix b B
      exact if A.det = 0 then 0
        else if IsSquare ((-1 : F) ^ (m / 2) * A.det) then 1
        else γ := by
  classical
  have hm : Module.finrank F V = m := by
    simpa using Module.finrank_eq_card_basis b
  subst hm
  have hcomp := BilinForm.toMatrix_comp (Module.finBasis F V) b B LinearMap.id LinearMap.id
  simp only [BilinForm.comp_id_id, LinearMap.toMatrix_id_eq_basis_toMatrix] at hcomp
  have hunit : IsUnit ((Module.finBasis F V).toMatrix b).det :=
    (Module.finBasis F V).isUnit_det b
  have hne : ((Module.finBasis F V).toMatrix b).det ≠ 0 := hunit.ne_zero
  have hdet : (BilinForm.toMatrix b B).det =
      (BilinForm.toMatrix (Module.finBasis F V) B).det *
        ((Module.finBasis F V).toMatrix b).det ^ 2 := by
    rw [hcomp, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hdet0 : (BilinForm.toMatrix b B).det = 0 ↔
      (BilinForm.toMatrix (Module.finBasis F V) B).det = 0 := by
    rw [hdet, mul_eq_zero, sq_eq_zero_iff]
    simp [hne]
  have hsq : IsSquare ((-1 : F) ^ (Module.finrank F V / 2) * (BilinForm.toMatrix b B).det) ↔
      IsSquare ((-1 : F) ^ (Module.finrank F V / 2) *
        (BilinForm.toMatrix (Module.finBasis F V) B).det) := by
    rw [hdet, ← mul_assoc, isSquare_mul_sq_iff hne]
  rw [subspaceEpsilon_def]
  change (if (BilinForm.toMatrix (Module.finBasis F V) B).det = 0 then 0
      else if IsSquare ((-1 : F) ^ (Module.finrank F V / 2) *
        (BilinForm.toMatrix (Module.finBasis F V) B).det) then 1 else γ) =
    (if (BilinForm.toMatrix b B).det = 0 then 0
      else if IsSquare ((-1 : F) ^ (Module.finrank F V / 2) *
        (BilinForm.toMatrix b B).det) then 1 else γ)
  by_cases h0 : (BilinForm.toMatrix (Module.finBasis F V) B).det = 0
  · have h0' : (BilinForm.toMatrix b B).det = 0 := hdet0.mpr h0
    simp [h0, h0']
  · have h0' : (BilinForm.toMatrix b B).det ≠ 0 := mt hdet0.mp h0
    simp only [h0, h0', ↓reduceIte]
    by_cases hs :
        IsSquare ((-1 : F) ^ (Module.finrank F V / 2) *
          (BilinForm.toMatrix (Module.finBasis F V) B).det)
    · simp [hs, hsq.mpr hs]
    · have hs' :
        ¬ IsSquare ((-1 : F) ^ (Module.finrank F V / 2) * (BilinForm.toMatrix b B).det) :=
          mt hsq.mp hs
      simp [hs, hs']

@[simp]
theorem subspaceEpsilon_pi_eq_epsilon {n : ℕ} (γ : F) (B : BilinForm F (Fin n → F)) :
    subspaceEpsilon γ B = epsilon γ B := by
  rw [subspaceEpsilon_eq_of_basis (Pi.basisFun F (Fin n)), epsilon_eq_ite_signed_det]
  classical
  change (if (BilinForm.toMatrix (Pi.basisFun F (Fin n)) B).det = 0 then 0
      else if IsSquare ((-1 : F) ^ (n / 2) *
        (BilinForm.toMatrix (Pi.basisFun F (Fin n)) B).det) then 1 else γ) =
    (if (BilinForm.toMatrix' B).det = 0 then 0
      else if IsSquare ((-1 : F) ^ (n / 2) * (BilinForm.toMatrix' B).det) then 1 else γ)
  rw [toMatrix_pi_basisFun_eq_toMatrix']

/-- Isometric bilinear forms have equal `subspaceEpsilon`. -/
theorem subspaceEpsilon_eq_of_isometryEquiv {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁]
    [FiniteDimensional F V₁] [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂]
    {B₁ : BilinForm F V₁} {B₂ : BilinForm F V₂} (e : B₁.IsometryEquiv B₂) (γ : F) :
    subspaceEpsilon γ B₁ = subspaceEpsilon γ B₂ := by
  let b₁ := Module.finBasis F V₁
  let b₂ : Module.Basis (Fin (Module.finrank F V₁)) F V₂ := b₁.map e.toLinearEquiv
  rw [subspaceEpsilon_eq_of_basis b₁, subspaceEpsilon_eq_of_basis b₂]
  have hmat : BilinForm.toMatrix b₁ B₁ = BilinForm.toMatrix b₂ B₂ := by
    ext i j
    simp [BilinForm.toMatrix_apply, b₂, e.map_app]
  rw [hmat]

/-- Equivalent bilinear forms on $F^n$ have equal `epsilon`. -/
theorem epsilon_eq_of_equivalent {n : ℕ} {B₁ B₂ : BilinForm F (Fin n → F)}
    (h : B₁.Equivalent B₂) (γ : F) : epsilon γ B₁ = epsilon γ B₂ := by
  obtain ⟨e⟩ := h
  simpa using subspaceEpsilon_eq_of_isometryEquiv e γ

end Epsilon

/-! ### Orthogonality predicates, extremal quantities, and neighbourhoods -/

section Orthogonality

variable {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]

/-- Two non-zero vectors $v_1, v_2 \in V \setminus \{0\}$ are mutually orthogonal with respect to
$B$ if $B(v_1, v_2) = 0$. -/
def IsMutuallyOrthogonal (B : BilinForm F V) (v₁ v₂ : V) : Prop :=
  v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ B v₁ v₂ = 0

lemma isMutuallyOrthogonal_def (B : BilinForm F V) (v₁ v₂ : V) :
    IsMutuallyOrthogonal B v₁ v₂ = (v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ B v₁ v₂ = 0) := by
  rfl

@[simp]
lemma isMutuallyOrthogonal_iff {B : BilinForm F V} {v₁ v₂ : V} :
    IsMutuallyOrthogonal B v₁ v₂ ↔ v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ B v₁ v₂ = 0 := by
  rfl

/-- A vector $v \in V \setminus \{0\}$ is self-orthogonal with respect to $B$ if $B(v, v) = 0$. -/
def IsSelfOrthogonal (B : BilinForm F V) (v : V) : Prop :=
  v ≠ 0 ∧ B v v = 0

lemma isSelfOrthogonal_def (B : BilinForm F V) (v : V) :
    IsSelfOrthogonal B v = (v ≠ 0 ∧ B v v = 0) := by
  rfl

@[simp]
lemma isSelfOrthogonal_iff {B : BilinForm F V} {v : V} :
    IsSelfOrthogonal B v ↔ v ≠ 0 ∧ B v v = 0 := by
  rfl

/-- A subset $S \subseteq V \setminus \{0\}$ is an orthogonal set with respect to $B$ if every
distinct pair of elements in $S$ satisfies $B(x, y) = 0$. -/
def IsOrthogonalSet (B : BilinForm F V) (S : Set V) : Prop :=
  (∀ v ∈ S, v ≠ 0) ∧ S.Pairwise fun x y ↦ B x y = 0

lemma isOrthogonalSet_def (B : BilinForm F V) (S : Set V) :
    IsOrthogonalSet B S = ((∀ v ∈ S, v ≠ 0) ∧ S.Pairwise fun x y ↦ B x y = 0) := by
  rfl

@[simp]
lemma isOrthogonalSet_iff {B : BilinForm F V} {S : Set V} :
    IsOrthogonalSet B S ↔ (∀ v ∈ S, v ≠ 0) ∧ S.Pairwise fun x y ↦ B x y = 0 := by
  rfl

lemma IsOrthogonalSet.mono {B : BilinForm F V} {S T : Set V} (hS : IsOrthogonalSet B S)
    (hTS : T ⊆ S) : IsOrthogonalSet B T :=
  ⟨fun v hv ↦ hS.1 v (hTS hv), hS.2.mono hTS⟩

/-- A subset $S \subseteq V \setminus \{0\}$ is $(k, l)$-orthogonal with respect to $B$ if among
every $k$ distinct vectors in $S$, at least $l$ are pairwise mutually orthogonal. -/
def IsKLOrthogonal (B : BilinForm F V) (k l : ℕ) (S : Set V) : Prop :=
  (∀ v ∈ S, v ≠ 0) ∧
    ∀ T : Finset V, (T : Set V) ⊆ S → T.card = k →
      ∃ U ⊆ T, U.card = l ∧ (U : Set V).Pairwise fun x y ↦ B x y = 0

lemma isKLOrthogonal_def (B : BilinForm F V) (k l : ℕ) (S : Set V) :
    IsKLOrthogonal B k l S =
      ((∀ v ∈ S, v ≠ 0) ∧
        ∀ T : Finset V, (T : Set V) ⊆ S → T.card = k →
          ∃ U ⊆ T, U.card = l ∧ (U : Set V).Pairwise fun x y ↦ B x y = 0) := by
  rfl

@[simp]
lemma isKLOrthogonal_iff {B : BilinForm F V} {k l : ℕ} {S : Set V} :
    IsKLOrthogonal B k l S ↔
      (∀ v ∈ S, v ≠ 0) ∧
        ∀ T : Finset V, (T : Set V) ⊆ S → T.card = k →
          ∃ U ⊆ T, U.card = l ∧ (U : Set V).Pairwise fun x y ↦ B x y = 0 := by
  rfl

lemma IsKLOrthogonal.mono {B : BilinForm F V} {k l : ℕ} {S T : Set V}
    (hS : IsKLOrthogonal B k l S) (hTS : T ⊆ S) : IsKLOrthogonal B k l T :=
  ⟨fun v hv ↦ hS.1 v (hTS hv), fun A hAT hA ↦ hS.2 A (hAT.trans hTS) hA⟩

lemma isKLOrthogonal_two_two_iff {B : BilinForm F V} {S : Set V} :
    IsKLOrthogonal B 2 2 S ↔ IsOrthogonalSet B S := by
  classical
  constructor
  · rintro ⟨hne0, hpair⟩
    refine ⟨hne0, fun x hx y hy hxy ↦ ?_⟩
    have hcard : ({x, y} : Finset V).card = 2 := Finset.card_pair hxy
    have hsub : (({x, y} : Finset V) : Set V) ⊆ S := by
      intro z hz
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> assumption
    obtain ⟨U, hUT, hUcard, hUpair⟩ := hpair {x, y} hsub hcard
    have hUeq : U = {x, y} := Finset.eq_of_subset_of_card_le hUT (by omega)
    subst hUeq
    exact hUpair (by simp) (by simp) hxy
  · rintro ⟨hne0, hpair⟩
    exact ⟨hne0, fun T hTS hT ↦ ⟨T, Finset.Subset.refl T, hT, hpair.mono hTS⟩⟩

/-- A submodule $W \le V$ is an orthogonal subspace if $W \setminus \{0\}$ is an orthogonal set. -/
def IsOrthogonalSubspace (B : BilinForm F V) (W : Submodule F V) : Prop :=
  IsOrthogonalSet B ((W : Set V) \ {0})

lemma isOrthogonalSubspace_def (B : BilinForm F V) (W : Submodule F V) :
    IsOrthogonalSubspace B W = IsOrthogonalSet B ((W : Set V) \ {0}) := by
  rfl

@[simp]
lemma isOrthogonalSubspace_iff {B : BilinForm F V} {W : Submodule F V} :
    IsOrthogonalSubspace B W ↔
      ((W : Set V) \ {0}).Pairwise fun x y ↦ B x y = 0 := by
  rw [isOrthogonalSubspace_def, isOrthogonalSet_iff]
  constructor
  · exact And.right
  · intro h
    exact ⟨fun _ hv ↦ hv.2, h⟩

/-- The extremal quantity $\mathcal{S}_{k,l}(B)$: the maximum cardinality of a finite
$(k, l)$-orthogonal subset of $V$ with respect to $B$. -/
noncomputable def maxKLOrthogonalCard (B : BilinForm F V) (k l : ℕ) : ℕ :=
  sSup { c : ℕ | ∃ S : Finset V, IsKLOrthogonal B k l (S : Set V) ∧ S.card = c }

lemma maxKLOrthogonalCard_def (B : BilinForm F V) (k l : ℕ) :
    maxKLOrthogonalCard B k l =
      sSup { c : ℕ | ∃ S : Finset V, IsKLOrthogonal B k l (S : Set V) ∧ S.card = c } := by
  rfl

lemma card_le_maxKLOrthogonalCard [Finite V] {B : BilinForm F V} {k l : ℕ} {S : Finset V}
    (hS : IsKLOrthogonal B k l (S : Set V)) :
    S.card ≤ maxKLOrthogonalCard B k l := by
  let _ := Fintype.ofFinite V
  apply le_csSup
  · refine ⟨Fintype.card V, ?_⟩
    rintro _ ⟨T, -, rfl⟩
    exact T.card_le_univ
  · exact ⟨S, hS, rfl⟩

lemma maxKLOrthogonalCard_le_iff [Finite V] {B : BilinForm F V} {k l m : ℕ} (hk : 1 ≤ k) :
    maxKLOrthogonalCard B k l ≤ m ↔
      ∀ S : Finset V, IsKLOrthogonal B k l (S : Set V) → S.card ≤ m := by
  let _ := Fintype.ofFinite V
  rw [maxKLOrthogonalCard_def, csSup_le_iff]
  · constructor
    · intro h S hS
      exact h S.card ⟨S, hS, rfl⟩
    · rintro h _ ⟨S, hS, rfl⟩
      exact h S hS
  · refine ⟨Fintype.card V, ?_⟩
    rintro _ ⟨T, -, rfl⟩
    exact T.card_le_univ
  · refine ⟨0, ∅, ?_, rfl⟩
    refine ⟨by simp, fun T hT hcard ↦ ?_⟩
    have hTeq : T = ∅ := by
      rw [← Finset.coe_eq_empty]
      exact Set.Subset.antisymm (by simpa using hT) (Set.empty_subset _)
    subst hTeq
    simp at hcard
    omega

/-- The maximum dimension $d_n(B)$ of an orthogonal subspace of $V$ with respect to $B$. -/
noncomputable def maxOrthogonalDim {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (B : BilinForm K W) : ℕ :=
  sSup { d : ℕ | ∃ U : Submodule K W, IsOrthogonalSubspace B U ∧ Module.finrank K U = d }

lemma maxOrthogonalDim_def {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (B : BilinForm K W) :
    maxOrthogonalDim B =
      sSup { d : ℕ | ∃ U : Submodule K W, IsOrthogonalSubspace B U ∧ Module.finrank K U = d } := by
  rfl

lemma finrank_le_maxOrthogonalDim {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {B : BilinForm K W} {U : Submodule K W}
    (hU : IsOrthogonalSubspace B U) :
    Module.finrank K U ≤ maxOrthogonalDim B := by
  apply le_csSup
  · refine ⟨Module.finrank K W, ?_⟩
    rintro _ ⟨U', -, rfl⟩
    exact Submodule.finrank_le U'
  · exact ⟨U, hU, rfl⟩

/-- Right orthogonal complement $X^\perp = \{v \in V : \forall x \in X, B(v, x) = 0\}$ of a subset
$X \subseteq V$. -/
def subsetOrthogonal (B : BilinForm F V) (X : Set V) : Submodule F V where
  carrier := { v : V | ∀ x ∈ X, B v x = 0 }
  add_mem' ha hb x hx := by simp [ha x hx, hb x hx]
  zero_mem' x _ := by simp
  smul_mem' c a ha x hx := by simp [ha x hx]

lemma subsetOrthogonal_def (B : BilinForm F V) (X : Set V) :
    (subsetOrthogonal B X : Set V) = { v : V | ∀ x ∈ X, B v x = 0 } := by
  rfl

@[simp]
lemma mem_subsetOrthogonal_iff {B : BilinForm F V} {X : Set V} {v : V} :
    v ∈ subsetOrthogonal B X ↔ ∀ x ∈ X, B v x = 0 := by
  rfl

lemma subsetOrthogonal_eq_orthogonal_span {B : BilinForm F V} (hB : B.IsSymm) (X : Set V) :
    subsetOrthogonal B X = B.orthogonal (Submodule.span F X) := by
  ext v
  simp only [mem_subsetOrthogonal_iff, BilinForm.mem_orthogonal_iff]
  constructor
  · intro hv u hu
    rw [hB.eq]
    induction hu using Submodule.span_induction with
    | mem x hx => exact hv x hx
    | zero => simp
    | add x y _ _ ihx ihy => simp [ihx, ihy]
    | smul c x _ ihx => simp [ihx]
  · intro hv x hx
    rw [hB.eq]
    exact hv x (Submodule.subset_span hx)

/-- The non-orthogonal neighbourhood $S_{\bm{s}} = \{x \in S \setminus \{s\} : B(x, s) \neq 0\}$. -/
noncomputable def nonOrthNeigh (B : BilinForm F V) (S : Finset V) (s : V) : Finset V := by
  classical
  exact (S.erase s).filter fun x ↦ B x s ≠ 0

lemma nonOrthNeigh_def (B : BilinForm F V) (S : Finset V) (s : V) :
    nonOrthNeigh B S s = by classical exact (S.erase s).filter fun x ↦ B x s ≠ 0 := by
  rfl

@[simp]
lemma mem_nonOrthNeigh_iff {B : BilinForm F V} {S : Finset V} {s x : V} :
    x ∈ nonOrthNeigh B S s ↔ x ∈ S ∧ x ≠ s ∧ B x s ≠ 0 := by
  classical
  simp [nonOrthNeigh_def, and_left_comm, and_assoc]

/-- Self-orthogonal part $R_{\bm{s}} = \{x \in S_{\bm{s}} : B(x, x) = 0\}$ of $S_{\bm{s}}$. -/
noncomputable def selfOrthNeigh (B : BilinForm F V) (S : Finset V) (s : V) : Finset V := by
  classical
  exact (nonOrthNeigh B S s).filter fun x ↦ B x x = 0

lemma selfOrthNeigh_def (B : BilinForm F V) (S : Finset V) (s : V) :
    selfOrthNeigh B S s = by classical exact (nonOrthNeigh B S s).filter fun x ↦ B x x = 0 := by
  rfl

@[simp]
lemma mem_selfOrthNeigh_iff {B : BilinForm F V} {S : Finset V} {s x : V} :
    x ∈ selfOrthNeigh B S s ↔ x ∈ S ∧ x ≠ s ∧ B x s ≠ 0 ∧ B x x = 0 := by
  classical
  simp [selfOrthNeigh_def, and_assoc]

/-- Non-self-orthogonal part $T_{\bm{s}} = \{x \in S_{\bm{s}} : B(x, x) \neq 0\}$ of
$S_{\bm{s}}$. -/
noncomputable def nonSelfOrthNeigh (B : BilinForm F V) (S : Finset V) (s : V) : Finset V := by
  classical
  exact (nonOrthNeigh B S s).filter fun x ↦ B x x ≠ 0

lemma nonSelfOrthNeigh_def (B : BilinForm F V) (S : Finset V) (s : V) :
    nonSelfOrthNeigh B S s =
      by classical exact (nonOrthNeigh B S s).filter fun x ↦ B x x ≠ 0 := by
  rfl

@[simp]
lemma mem_nonSelfOrthNeigh_iff {B : BilinForm F V} {S : Finset V} {s x : V} :
    x ∈ nonSelfOrthNeigh B S s ↔ x ∈ S ∧ x ≠ s ∧ B x s ≠ 0 ∧ B x x ≠ 0 := by
  classical
  simp [nonSelfOrthNeigh_def, and_assoc]

/-- The subspace $V_{\bm{s}} = \langle R_{\bm{s}} \rangle$ spanned by `selfOrthNeigh B S s`. -/
noncomputable def selfOrthSpan (B : BilinForm F V) (S : Finset V) (s : V) : Submodule F V :=
  Submodule.span F (selfOrthNeigh B S s : Set V)

lemma selfOrthSpan_def (B : BilinForm F V) (S : Finset V) (s : V) :
    selfOrthSpan B S s = Submodule.span F (selfOrthNeigh B S s : Set V) := by
  rfl

/-- Subset $S_{\bm{x}\bm{y}} = S \cap \{x, y\}^\perp$ of elements in $S$ orthogonal to both $x$
and $y$. -/
noncomputable def pairOrthSubset (B : BilinForm F V) (S : Finset V) (x y : V) : Finset V := by
  classical
  exact S.filter fun z ↦ B z x = 0 ∧ B z y = 0

lemma pairOrthSubset_def (B : BilinForm F V) (S : Finset V) (x y : V) :
    pairOrthSubset B S x y = by classical exact S.filter fun z ↦ B z x = 0 ∧ B z y = 0 := by
  rfl

@[simp]
lemma mem_pairOrthSubset_iff {B : BilinForm F V} {S : Finset V} {x y z : V} :
    z ∈ pairOrthSubset B S x y ↔ z ∈ S ∧ B z x = 0 ∧ B z y = 0 := by
  classical
  simp [pairOrthSubset_def]

/-- Subset $D = \{x \in S : B(x, x) \neq 0\}$ of non-self-orthogonal elements of $S$. -/
noncomputable def nonSelfOrthSubset (B : BilinForm F V) (S : Finset V) : Finset V := by
  classical
  exact S.filter fun x ↦ B x x ≠ 0

lemma nonSelfOrthSubset_def (B : BilinForm F V) (S : Finset V) :
    nonSelfOrthSubset B S = by classical exact S.filter fun x ↦ B x x ≠ 0 := by
  rfl

@[simp]
lemma mem_nonSelfOrthSubset_iff {B : BilinForm F V} {S : Finset V} {x : V} :
    x ∈ nonSelfOrthSubset B S ↔ x ∈ S ∧ B x x ≠ 0 := by
  classical
  simp [nonSelfOrthSubset_def]

/-- Simple graph on $S$ whose edges connect distinct elements $x, y \in S$ that fail to be mutually
orthogonal. -/
def nonOrthGraph (B : BilinForm F V) (S : Finset V) : SimpleGraph S where
  Adj x y := x ≠ y ∧ (B x y ≠ 0 ∨ B y x ≠ 0)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
lemma nonOrthGraph_adj_iff {B : BilinForm F V} (hB : B.IsSymm) {S : Finset V} {x y : S} :
    (nonOrthGraph B S).Adj x y ↔ x ≠ y ∧ B x y ≠ 0 := by
  change (x ≠ y ∧ (B x y ≠ 0 ∨ B y x ≠ 0)) ↔ x ≠ y ∧ B x y ≠ 0
  rw [hB.eq (x : V) (y : V), or_self]

/-! ### Invariance under bilinear isometries -/

section IsometryInvariance

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]

lemma isOrthogonalSet_image_iff_of_isometryEquiv {B₁ : BilinForm F V₁} {B₂ : BilinForm F V₂}
    (e : B₁.IsometryEquiv B₂) {S : Set V₁} :
    IsOrthogonalSet B₂ (e '' S) ↔ IsOrthogonalSet B₁ S := by
  constructor
  · rintro ⟨hne0, hpair⟩
    refine ⟨fun v hv hv0 ↦ hne0 (e v) ⟨v, hv, rfl⟩ (by simp [hv0]), fun x hx y hy hxy ↦ ?_⟩
    change B₁ x y = 0
    rw [← e.map_app]
    exact hpair ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (e.injective.ne hxy)
  · rintro ⟨hne0, hpair⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩ hev
      exact hne0 v hv (e.toLinearEquiv.map_eq_zero_iff.mp hev)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      change B₂ (e x) (e y) = 0
      rw [e.map_app]
      exact hpair hx hy (ne_of_apply_ne e hne)

lemma isKLOrthogonal_map_iff_of_isometryEquiv {B₁ : BilinForm F V₁} {B₂ : BilinForm F V₂}
    (e : B₁.IsometryEquiv B₂) {k l : ℕ} {S : Finset V₁} :
    IsKLOrthogonal B₂ k l ((S.map e.toLinearEquiv.toEmbedding : Finset V₂) : Set V₂) ↔
      IsKLOrthogonal B₁ k l (S : Set V₁) := by
  constructor
  · rintro ⟨hne0, hkl⟩
    refine ⟨fun v hv hv0 ↦ ?_, fun T hTS hT ↦ ?_⟩
    · have : e v ∈ (S.map e.toLinearEquiv.toEmbedding : Finset V₂) :=
        Finset.mem_map.mpr ⟨v, hv, rfl⟩
      exact hne0 (e v) this (by simp [hv0])
    · let T' : Finset V₂ := T.map e.toLinearEquiv.toEmbedding
      have hT'sub : (T' : Set V₂) ⊆ (S.map e.toLinearEquiv.toEmbedding : Finset V₂) := by
        intro w hw
        rcases Finset.mem_map.mp hw with ⟨v, hv, rfl⟩
        exact Finset.mem_map.mpr ⟨v, hTS hv, rfl⟩
      obtain ⟨U', hU'T', hU'card, hU'pair⟩ := hkl T' hT'sub (by simp [T', hT])
      let U : Finset V₁ := U'.map e.symm.toLinearEquiv.toEmbedding
      refine ⟨U, ?_, by simp [U, hU'card], ?_⟩
      · intro v hv
        rcases Finset.mem_map.mp hv with ⟨w, hw, rfl⟩
        rcases Finset.mem_map.mp (hU'T' hw) with ⟨u, hu, rfl⟩
        simpa using hu
      · intro x hx y hy hxy
        rcases Finset.mem_map.mp hx with ⟨wx, hwx, rfl⟩
        rcases Finset.mem_map.mp hy with ⟨wy, hwy, rfl⟩
        have hwne : wx ≠ wy := ne_of_apply_ne e.symm hxy
        simpa [e.symm.map_app] using hU'pair hwx hwy hwne
  · rintro ⟨hne0, hkl⟩
    refine ⟨?_, fun T' hT'S hT' ↦ ?_⟩
    · intro w hw hw0
      rcases Finset.mem_map.mp hw with ⟨v, hv, rfl⟩
      exact hne0 v hv (e.toLinearEquiv.map_eq_zero_iff.mp hw0)
    · let T : Finset V₁ := T'.map e.symm.toLinearEquiv.toEmbedding
      have hTsub : (T : Set V₁) ⊆ S := by
        intro v hv
        rcases Finset.mem_map.mp hv with ⟨w, hw, rfl⟩
        rcases Finset.mem_map.mp (hT'S hw) with ⟨u, hu, rfl⟩
        simpa using hu
      obtain ⟨U, hUT, hUcard, hUpair⟩ := hkl T hTsub (by simp [T, hT'])
      let U' : Finset V₂ := U.map e.toLinearEquiv.toEmbedding
      refine ⟨U', ?_, by simp [U', hUcard], ?_⟩
      · intro w hw
        rcases Finset.mem_map.mp hw with ⟨v, hv, rfl⟩
        rcases Finset.mem_map.mp (hUT hv) with ⟨u, hu, rfl⟩
        simpa using hu
      · intro x hx y hy hxy
        rcases Finset.mem_map.mp hx with ⟨vx, hvx, rfl⟩
        rcases Finset.mem_map.mp hy with ⟨vy, hvy, rfl⟩
        have hvne : vx ≠ vy := ne_of_apply_ne e hxy
        simpa [e.map_app] using hUpair hvx hvy hvne

/-- Isometric bilinear forms have equal extremal $(k, l)$-orthogonal set cardinalities. -/
theorem maxKLOrthogonalCard_eq_of_isometryEquiv {B₁ : BilinForm F V₁} {B₂ : BilinForm F V₂}
    (e : B₁.IsometryEquiv B₂) (k l : ℕ) :
    maxKLOrthogonalCard B₁ k l = maxKLOrthogonalCard B₂ k l := by
  simp only [maxKLOrthogonalCard_def]
  congr 1
  ext c
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact ⟨S.map e.toLinearEquiv.toEmbedding,
      (isKLOrthogonal_map_iff_of_isometryEquiv e).mpr hS, by simp⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨S.map e.symm.toLinearEquiv.toEmbedding,
      (isKLOrthogonal_map_iff_of_isometryEquiv e.symm).mpr hS, by simp⟩

/-- Isometric bilinear forms have equal maximum orthogonal subspace dimensions. -/
theorem maxOrthogonalDim_eq_of_isometryEquiv {K W₁ W₂ : Type*} [Field K] [AddCommGroup W₁]
    [Module K W₁] [AddCommGroup W₂] [Module K W₂] {B₁ : BilinForm K W₁} {B₂ : BilinForm K W₂}
    (e : B₁.IsometryEquiv B₂) :
    maxOrthogonalDim B₁ = maxOrthogonalDim B₂ := by
  simp only [maxOrthogonalDim_def]
  congr 1
  ext d
  constructor
  · rintro ⟨U, hU, rfl⟩
    refine ⟨U.map e.toLinearEquiv.toLinearMap, ?_, LinearEquiv.finrank_map_eq e.toLinearEquiv U⟩
    rw [isOrthogonalSubspace_def]
    have himg : ((U.map e.toLinearEquiv.toLinearMap : Submodule K W₂) : Set W₂) \ {0} =
        e '' ((U : Set W₁) \ {0}) := by
      ext w
      simp only [Set.mem_sdiff, SetLike.mem_coe, Submodule.mem_map, Set.mem_singleton_iff,
        Set.mem_image]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hw0⟩
        exact ⟨u, ⟨hu, fun hu0 ↦ hw0 (by simp [hu0])⟩, rfl⟩
      · rintro ⟨u, ⟨hu, hu0⟩, rfl⟩
        exact ⟨⟨u, hu, rfl⟩, fun hw0 ↦ hu0 (e.toLinearEquiv.map_eq_zero_iff.mp hw0)⟩
    rw [himg]
    exact (isOrthogonalSet_image_iff_of_isometryEquiv e).mpr hU
  · rintro ⟨U, hU, rfl⟩
    refine ⟨U.map e.symm.toLinearEquiv.toLinearMap, ?_,
      LinearEquiv.finrank_map_eq e.symm.toLinearEquiv U⟩
    rw [isOrthogonalSubspace_def]
    have himg : ((U.map e.symm.toLinearEquiv.toLinearMap : Submodule K W₁) : Set W₁) \ {0} =
        e.symm '' ((U : Set W₂) \ {0}) := by
      ext w
      simp only [Set.mem_sdiff, SetLike.mem_coe, Submodule.mem_map, Set.mem_singleton_iff,
        Set.mem_image]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hw0⟩
        exact ⟨u, ⟨hu, fun hu0 ↦ hw0 (by simp [hu0])⟩, rfl⟩
      · rintro ⟨u, ⟨hu, hu0⟩, rfl⟩
        exact ⟨⟨u, hu, rfl⟩, fun hw0 ↦ hu0 (e.symm.toLinearEquiv.map_eq_zero_iff.mp hw0)⟩
    rw [himg]
    exact (isOrthogonalSet_image_iff_of_isometryEquiv e.symm).mpr hU

end IsometryInvariance

end Orthogonality

end Papers.arxiv_2101_09597
