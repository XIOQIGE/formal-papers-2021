module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Wodraszka, Tucker Carrington Jr.,
   "Efficiently transforming from values of a function on a sparse grid to basis coefficients",
   arXiv:2110.00856v1, https://arxiv.org/abs/2110.00856v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00856.ZAPPLBasis

import Mathlib.Data.Fintype.BigOperators

/-!
# Sparse-Grid Collocation Matrices, Kronecker Products, and Chopping-Inversion Commutation

This module formalizes Sections 3.1, 3.2 (first half), and 5 of Wodraszka and Carrington Jr.
(`arXiv:2110.00856v1`, `sga.tex`):

- Product basis functions `prodBasis`, general basis expansions `tensorInterp` (Eq. (1)),
  and the simplicial sparse-grid index set `sparseGridSet D b` (`‖i - 1‖₁ ≤ b`).
- The sparse-grid collocation matrix `sparseCollocMatrix` (Eq. (9)) and equivalence
  between nodal interpolation and solving the linear system `B C = f` (Eqs. (7)–(8)).
- Multi-dimensional Kronecker product matrices `kronMatrix` (Eq. (11)), multiplicativity
  `kronMatrix_mul`, and Kronecker inversion `kronMatrix_inv` (Eq. (12)).
- The column-selection ("chopping") matrix `choppingMatrix` (Eqs. (16)–(17)) and the general
  retained/discarded block theorem `inv_transpose_choppingMatrix_mul_mul_choppingMatrix`
  (Eq. (18)), proving `(Cᵀ M C)⁻¹ = Cᵀ M⁻¹ C` whenever discarded basis functions vanish
  at all retained points.
- Application to 1-D ZAPPL bases under general monotone pruning conditions
  `monotonePrunedSet g b` (Section 5) and under `sparseGridSet D b`, yielding the exact entrywise
  inverse formula `(B⁻¹)_{i, a} = ∏_{k=1}^D [(B^{(k)})⁻¹]_{i_k, a_k}`.

## Main declarations

- `prodBasis`, `tensorInterp`, `sparseGridSet`, `mem_sparseGridSet_iff`,
  `sparseGridSet_downward_closed`.
- `sparseCollocMatrix`, `sparseCollocMatrix_mulVec_eq_tensorInterp`,
  `tensorInterp_eq_iff_eq_inv_mulVec`.
- `kronMatrix`, `kronMatrix_mul`, `kronMatrix_one`, `invertibleKronMatrix`, `kronMatrix_inv`.
- `choppingMatrix`, `transpose_choppingMatrix_mul_mul_choppingMatrix`,
  `sparseCollocMatrix_eq_chopping`, `invertible_chopping_of_discarded_vanish`,
  `inv_transpose_choppingMatrix_mul_mul_choppingMatrix`.
- `monotonePrunedSet`, `kronMatrix_evalMatrix1D_eq_zero_of_isZAPPL_of_monotone`,
  `invertibleSparseCollocMatrix_of_isZAPPL`, `sparseCollocMatrix_inv_eq_chopping`,
  `sparseCollocMatrix_inv_apply`.

## Source correspondence

- `sga.tex`, Section 1 (Eq. (1)), Section 3.1 (Eqs. (7)–(9), (11)–(12)), Section 3.2
  (Eqs. (16)–(18)), and Section 5.
-/

@[expose] public section

namespace Papers.arxiv_2110_00856

open scoped BigOperators Matrix

/-! ### 1. Product Basis Expansions and Sparse-Grid Index Sets -/

/-- Multivariate product basis function `∏_{k=0}^{D-1} φ^{(k)}_{i_k}(x_k)`. -/
def prodBasis {D : ℕ} {n : Fin D → ℕ} {X : Fin D → Type*} {R : Type*} [CommMonoid R]
    (φ : ∀ k : Fin D, Fin (n k) → X k → R) (i : ∀ k : Fin D, Fin (n k))
    (x : ∀ k : Fin D, X k) : R :=
  ∏ k : Fin D, φ k (i k) (x k)

/-- General sparse or pruned multivariate basis expansion
`∑_{i ∈ S} C_i ∏_{k=0}^{D-1} φ^{(k)}_{i_k}(x_k)` (Eq. (1)). -/
def tensorInterp {D : ℕ} {n : Fin D → ℕ} {X : Fin D → Type*} {R : Type*} [CommSemiring R]
    (φ : ∀ k : Fin D, Fin (n k) → X k → R) (S : Finset (∀ k : Fin D, Fin (n k)))
    (C : (∀ k : Fin D, Fin (n k)) → R) (x : ∀ k : Fin D, X k) : R :=
  ∑ i ∈ S, C i * prodBasis φ i x

/-- The `D`-dimensional simplicial sparse-grid multi-index set
`{i ∈ {0, ..., b}^D | ∑_{k=0}^{D-1} i_k ≤ b}` (corresponding to `‖i - 1‖₁ ≤ b` in 1-based
indexing). -/
def sparseGridSet (D b : ℕ) : Finset (Fin D → Fin (b + 1)) :=
  Finset.univ.filter fun i ↦ ∑ k : Fin D, (i k : ℕ) ≤ b

section SparseGridSet

/-- Definitional unfolding of `sparseGridSet`. -/
theorem sparseGridSet_def (D b : ℕ) :
    sparseGridSet D b = Finset.univ.filter fun i ↦ ∑ k : Fin D, (i k : ℕ) ≤ b :=
  rfl

/-- Membership characterization for `sparseGridSet D b`. -/
@[simp, grind =]
theorem mem_sparseGridSet_iff {D b : ℕ} (i : Fin D → Fin (b + 1)) :
    i ∈ sparseGridSet D b ↔ ∑ k : Fin D, (i k : ℕ) ≤ b := by
  simp [sparseGridSet]

/-- The zero multi-index belongs to `sparseGridSet D b`. -/
theorem zero_mem_sparseGridSet (D b : ℕ) :
    (fun _ : Fin D ↦ (0 : Fin (b + 1))) ∈ sparseGridSet D b := by
  simp

/-- `sparseGridSet D b` is downward closed: if `i ∈ sparseGridSet D b` and `a k ≤ i k` for all
`k`, then `a ∈ sparseGridSet D b`. -/
theorem sparseGridSet_downward_closed {D b : ℕ} {i a : Fin D → Fin (b + 1)}
    (hi : i ∈ sparseGridSet D b) (hai : ∀ k : Fin D, a k ≤ i k) :
    a ∈ sparseGridSet D b := by
  rw [mem_sparseGridSet_iff] at hi ⊢
  exact le_trans (Finset.sum_le_sum fun k _ ↦ hai k) hi

end SparseGridSet

/-! ### 2. Sparse-Grid Collocation Matrix and Linear System -/

/-- The sparse-grid collocation matrix `B_{a, i} = ∏_{k=0}^{D-1} φ^{(k)}_{i_k}(r^{(k)}_{a_k})`
indexed by `a, i ∈ sparseGridSet D b` (Eq. (9)). -/
def sparseCollocMatrix {D b : ℕ} {X : Fin D → Type*} {R : Type*} [CommMonoid R]
    (φ : ∀ k : Fin D, Fin (b + 1) → X k → R) (r : ∀ k : Fin D, Fin (b + 1) → X k) :
    Matrix (sparseGridSet D b) (sparseGridSet D b) R :=
  Matrix.of fun a i ↦ prodBasis φ i.1 (fun k ↦ r k (a.1 k))

section SparseCollocMatrix

variable {D b : ℕ} {X : Fin D → Type*} {R : Type*} [CommRing R]

/-- Entry `(a, i)` of `sparseCollocMatrix φ r` is `∏ k, φ k (i.1 k) (r k (a.1 k))`. -/
@[simp, grind =]
theorem sparseCollocMatrix_apply (φ : ∀ k : Fin D, Fin (b + 1) → X k → R)
    (r : ∀ k : Fin D, Fin (b + 1) → X k) (a i : sparseGridSet D b) :
    sparseCollocMatrix φ r a i = ∏ k : Fin D, φ k (i.1 k) (r k (a.1 k)) :=
  rfl

/-- Multiplying `sparseCollocMatrix φ r` by a coefficient vector `c` evaluates the sparse-grid
interpolant at the grid point `r_a`. -/
theorem sparseCollocMatrix_mulVec_eq_tensorInterp
    (φ : ∀ k : Fin D, Fin (b + 1) → X k → R) (r : ∀ k : Fin D, Fin (b + 1) → X k)
    (C : (Fin D → Fin (b + 1)) → R) (a : sparseGridSet D b) :
    (sparseCollocMatrix φ r *ᵥ fun i : sparseGridSet D b ↦ C i.1) a =
      tensorInterp φ (sparseGridSet D b) C (fun k ↦ r k (a.1 k)) := by
  simp only [Matrix.mulVec, dotProduct, sparseCollocMatrix_apply, tensorInterp, prodBasis]
  rw [← Finset.sum_coe_sort (sparseGridSet D b)]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- **Sparse-grid interpolation linear system (Eqs. (7)–(8))**: when `sparseCollocMatrix φ r`
is invertible, a coefficient family `C` interpolates `f` on `sparseGridSet D b` if and only if
`C = B⁻¹ f_S` on `sparseGridSet D b`. -/
theorem tensorInterp_eq_iff_eq_inv_mulVec
    (φ : ∀ k : Fin D, Fin (b + 1) → X k → R) (r : ∀ k : Fin D, Fin (b + 1) → X k)
    [Invertible (sparseCollocMatrix φ r)]
    (C : (Fin D → Fin (b + 1)) → R) (f : (∀ k : Fin D, X k) → R) :
    (∀ a ∈ sparseGridSet D b,
      tensorInterp φ (sparseGridSet D b) C (fun k ↦ r k (a k)) = f (fun k ↦ r k (a k))) ↔
      (∀ i : sparseGridSet D b,
        C i.1 =
          ((sparseCollocMatrix φ r)⁻¹ *ᵥ
            fun a : sparseGridSet D b ↦ f (fun k ↦ r k (a.1 k))) i) := by
  let B := sparseCollocMatrix φ r
  let cVec : sparseGridSet D b → R := fun i ↦ C i.1
  let fVec : sparseGridSet D b → R := fun a ↦ f (fun k ↦ r k (a.1 k))
  have hcol : (∀ a ∈ sparseGridSet D b,
      tensorInterp φ (sparseGridSet D b) C (fun k ↦ r k (a k)) = f (fun k ↦ r k (a k))) ↔
      B *ᵥ cVec = fVec := by
    constructor
    · intro h
      ext a
      rw [sparseCollocMatrix_mulVec_eq_tensorInterp]
      exact h a.1 a.2
    · intro h a ha
      have ha' := congrFun h ⟨a, ha⟩
      simpa [B, cVec, fVec, sparseCollocMatrix_mulVec_eq_tensorInterp] using ha'
  rw [hcol]
  constructor
  · intro h i
    have hinv : B⁻¹ *ᵥ (B *ᵥ cVec) = B⁻¹ *ᵥ fVec := congrArg (B⁻¹ *ᵥ ·) h
    rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec] at hinv
    exact congrFun hinv i
  · intro h
    have hc : cVec = B⁻¹ *ᵥ fVec := funext h
    rw [hc, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]

end SparseCollocMatrix

/-! ### 3. Multi-Dimensional Kronecker Product Matrices -/

/-- The `D`-fold Kronecker product matrix `⊗_{k=0}^{D-1} B^{(k)}` (Eq. (11)) with entry
`(a, i) ↦ ∏_{k=0}^{D-1} B^{(k)}_{a_k, i_k}`. -/
def kronMatrix {D : ℕ} {m n : Fin D → ℕ} {R : Type*} [CommMonoid R]
    (B : ∀ k : Fin D, Matrix (Fin (m k)) (Fin (n k)) R) :
    Matrix (∀ k : Fin D, Fin (m k)) (∀ k : Fin D, Fin (n k)) R :=
  Matrix.of fun a i ↦ ∏ k : Fin D, B k (a k) (i k)

section KronMatrix

variable {D : ℕ} {l m n : Fin D → ℕ} {R : Type*}

/-- Definitional unfolding of `kronMatrix`. -/
theorem kronMatrix_def [CommMonoid R] (B : ∀ k : Fin D, Matrix (Fin (m k)) (Fin (n k)) R) :
    kronMatrix B = Matrix.of fun a i ↦ ∏ k : Fin D, B k (a k) (i k) :=
  rfl

/-- Entry `(a, i)` of `kronMatrix B` is `∏ k, B k (a k) (i k)`. -/
@[simp, grind =]
theorem kronMatrix_apply [CommMonoid R] (B : ∀ k : Fin D, Matrix (Fin (m k)) (Fin (n k)) R)
    (a : ∀ k : Fin D, Fin (m k)) (i : ∀ k : Fin D, Fin (n k)) :
    kronMatrix B a i = ∏ k : Fin D, B k (a k) (i k) :=
  rfl

/-- The Kronecker product of identity matrices is the identity matrix. -/
@[simp]
theorem kronMatrix_one [CommSemiring R] :
    kronMatrix (fun k : Fin D ↦ (1 : Matrix (Fin (n k)) (Fin (n k)) R)) = 1 := by
  ext a i
  simp only [kronMatrix_apply, Matrix.one_apply, Fintype.prod_ite_zero, Finset.prod_const_one,
    funext_iff]

/-- **Mixed-product property for multi-dimensional Kronecker products**:
`(⊗_k A_k) * (⊗_k B_k) = ⊗_k (A_k * B_k)`. -/
theorem kronMatrix_mul [CommSemiring R]
    (A : ∀ k : Fin D, Matrix (Fin (l k)) (Fin (m k)) R)
    (B : ∀ k : Fin D, Matrix (Fin (m k)) (Fin (n k)) R) :
    kronMatrix A * kronMatrix B = kronMatrix (fun k ↦ A k * B k) := by
  ext a i
  simp only [Matrix.mul_apply, kronMatrix_apply, Fintype.prod_sum, ← Finset.prod_mul_distrib]

/-- If every factor `B^{(k)}` is invertible, then `kronMatrix B` is invertible with inverse
`kronMatrix (fun k ↦ ⅟(B k))`. -/
@[instance_reducible]
def invertibleKronMatrix [CommRing R]
    (B : ∀ k : Fin D, Matrix (Fin (n k)) (Fin (n k)) R)
    [∀ k, Invertible (B k)] :
    Invertible (kronMatrix B) where
  invOf := kronMatrix fun k ↦ ⅟(B k)
  invOf_mul_self := by
    rw [kronMatrix_mul]
    simp only [invOf_mul_self]
    exact kronMatrix_one
  mul_invOf_self := by
    rw [kronMatrix_mul]
    simp only [mul_invOf_self]
    exact kronMatrix_one

/-- **Kronecker inverse formula (Eq. (12))**: when each `B^{(k)}` is invertible,
`(⊗_{k=0}^{D-1} B^{(k)})⁻¹ = ⊗_{k=0}^{D-1} (B^{(k)})⁻¹`. -/
theorem kronMatrix_inv [CommRing R]
    (B : ∀ k : Fin D, Matrix (Fin (n k)) (Fin (n k)) R)
    [∀ k, Invertible (B k)] :
    (kronMatrix B)⁻¹ = kronMatrix fun k ↦ (B k)⁻¹ := by
  let _ := invertibleKronMatrix B
  have h1 : (kronMatrix B)⁻¹ = ⅟(kronMatrix B) :=
    (Matrix.invOf_eq_nonsing_inv (kronMatrix B)).symm
  have h2 : ⅟(kronMatrix B) = kronMatrix fun k ↦ ⅟(B k) := by
    calc ⅟(kronMatrix B) = ⅟(kronMatrix B) * (kronMatrix B * kronMatrix fun k ↦ ⅟(B k)) := by
          rw [kronMatrix_mul]
          simp only [mul_invOf_self]
          rw [kronMatrix_one, mul_one]
      _ = kronMatrix fun k ↦ ⅟(B k) := by
          rw [← Matrix.mul_assoc, invOf_mul_self, one_mul]
  rw [h1, h2]
  congr 1
  funext k
  exact Matrix.invOf_eq_nonsing_inv (B k)

end KronMatrix

/-! ### 4. Chopping Matrix and Commuting Chopping with Matrix Inversion -/

/-- The column-selection ("chopping") matrix `C : Matrix ι S R` (Eqs. (16)–(17)) obtained from
the `ι × ι` identity matrix by retaining only columns in `S : Finset ι`. -/
def choppingMatrix {ι R : Type*} [DecidableEq ι] [Zero R] [One R] (S : Finset ι) :
    Matrix ι S R :=
  Matrix.of fun j i ↦ if j = i.1 then 1 else 0

section ChoppingMatrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- Entry `(j, i)` of `choppingMatrix S` is `1` if `j = i.1` and `0` otherwise. -/
@[simp, grind =]
theorem choppingMatrix_apply [Zero R] [One R] (S : Finset ι) (j : ι) (i : S) :
    choppingMatrix S j i = if j = i.1 then (1 : R) else 0 :=
  rfl

/-- Sandwiching a matrix `M : Matrix ι ι R` between `(choppingMatrix S)ᵀ` and `choppingMatrix S`
extracts the principal submatrix `M.submatrix Subtype.val Subtype.val`. -/
theorem transpose_choppingMatrix_mul_mul_choppingMatrix [NonAssocSemiring R]
    (S : Finset ι) (M : Matrix ι ι R) :
    (choppingMatrix S)ᵀ * M * choppingMatrix S = M.submatrix Subtype.val Subtype.val := by
  ext a i
  simp [Matrix.mul_apply, choppingMatrix]

/-- The sparse-grid collocation matrix `sparseCollocMatrix φ r` equals the chopped Kronecker
product of the 1-D evaluation matrices (Eqs. (16)–(17)). -/
theorem sparseCollocMatrix_eq_chopping {D b : ℕ} {X : Fin D → Type*} [CommRing R]
    (φ : ∀ k : Fin D, Fin (b + 1) → X k → R) (r : ∀ k : Fin D, Fin (b + 1) → X k) :
    sparseCollocMatrix φ r =
      (choppingMatrix (sparseGridSet D b))ᵀ *
        kronMatrix (fun k ↦ evalMatrix1D (φ k) (r k)) *
        choppingMatrix (sparseGridSet D b) := by
  rw [transpose_choppingMatrix_mul_mul_choppingMatrix]
  ext a i
  rfl

/-- Right-inverse identity `(Cᵀ M C) * (Cᵀ M⁻¹ C) = 1` when discarded basis functions vanish
at all retained points. -/
theorem chopping_mul_inv_chopping_eq_one [CommRing R]
    {S : Finset ι} {M : Matrix ι ι R} [Invertible M]
    (hVanish : ∀ a ∈ S, ∀ i ∉ S, M a i = 0) :
    ((choppingMatrix S)ᵀ * M * choppingMatrix S) *
      ((choppingMatrix S)ᵀ * M⁻¹ * choppingMatrix S) = (1 : Matrix S S R) := by
  ext a i
  rw [transpose_choppingMatrix_mul_mul_choppingMatrix,
    transpose_choppingMatrix_mul_mul_choppingMatrix, Matrix.mul_apply]
  simp only [Matrix.submatrix_apply]
  have hcoe : (∑ j : S, M a.1 j.1 * M⁻¹ j.1 i.1) = ∑ k ∈ S, M a.1 k * M⁻¹ k i.1 :=
    Finset.sum_coe_sort S (fun k ↦ M a.1 k * M⁻¹ k i.1)
  rw [hcoe]
  have hsum : (∑ k ∈ S, M a.1 k * M⁻¹ k i.1) = ∑ k : ι, M a.1 k * M⁻¹ k i.1 := by
    refine Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ ?_
    rw [hVanish a.1 a.2 k hk, zero_mul]
  rw [hsum]
  have hmul : (M * M⁻¹) a.1 i.1 = (1 : Matrix ι ι R) a.1 i.1 := by
    rw [Matrix.mul_inv_of_invertible]
  simpa [Matrix.mul_apply, Matrix.one_apply] using hmul

/-- If `M : Matrix ι ι R` is invertible and discarded basis functions vanish at all retained
points (`∀ a ∈ S, ∀ i ∉ S, M a i = 0`), then the chopped principal submatrix
`(choppingMatrix S)ᵀ * M * choppingMatrix S` is invertible. -/
@[instance_reducible]
noncomputable def invertible_chopping_of_discarded_vanish [CommRing R]
    {S : Finset ι} {M : Matrix ι ι R}
    [Invertible M] (hVanish : ∀ a ∈ S, ∀ i ∉ S, M a i = 0) :
    Invertible ((choppingMatrix S)ᵀ * M * choppingMatrix S) := by
  let _ := Matrix.detInvertibleOfRightInverse _ _ (chopping_mul_inv_chopping_eq_one hVanish)
  exact Matrix.invertibleOfDetInvertible _

/-- **Chopping-inversion commutation theorem (Eq. (18))**: if `M` is invertible and
discarded basis functions vanish at all retained points (`∀ a ∈ S, ∀ i ∉ S, M a i = 0`), then
`((Cᵀ M C))⁻¹ = Cᵀ M⁻¹ C`. -/
theorem inv_transpose_choppingMatrix_mul_mul_choppingMatrix [CommRing R]
    {S : Finset ι} {M : Matrix ι ι R} [Invertible M]
    (hVanish : ∀ a ∈ S, ∀ i ∉ S, M a i = 0) :
    ((choppingMatrix S)ᵀ * M * choppingMatrix S)⁻¹ =
      (choppingMatrix S)ᵀ * M⁻¹ * choppingMatrix S :=
  Matrix.inv_eq_right_inv (chopping_mul_inv_chopping_eq_one hVanish)

end ChoppingMatrix

/-! ### 5. ZAPPL Bases under Monotone and Simplicial Pruning Conditions -/

/-- General monotone-weight pruned multi-index set
`{i | ∑_{k=0}^{D-1} g_k(i_k) ≤ b}` (Section 5 of `arXiv:2110.00856v1`). -/
def monotonePrunedSet {D : ℕ} {n : Fin D → ℕ} (g : Fin D → ℕ → ℕ) (b : ℕ) :
    Finset (∀ k : Fin D, Fin (n k)) :=
  Finset.univ.filter fun i ↦ ∑ k : Fin D, g k (i k) ≤ b

section ZAPPLPruning

variable {D : ℕ} {X : Fin D → Type*} {R : Type*}

/-- **Vanishing of discarded ZAPPL basis functions under general monotone pruning (Section 5)**:
when each 1-D basis satisfies `IsZAPPL (φ k) (r k)` and each weight function `g k` is monotone,
every discarded multi-index `i ∉ monotonePrunedSet g b` vanishes at every retained point
`a ∈ monotonePrunedSet g b`. -/
theorem kronMatrix_evalMatrix1D_eq_zero_of_isZAPPL_of_monotone [CommRing R] {n : Fin D → ℕ}
    (φ : ∀ k : Fin D, Fin (n k) → X k → R) (r : ∀ k : Fin D, Fin (n k) → X k)
    (hZAPPL : ∀ k : Fin D, IsZAPPL (φ k) (r k))
    (g : Fin D → ℕ → ℕ) (hg : ∀ k : Fin D, Monotone (g k)) (b : ℕ)
    {a i : ∀ k : Fin D, Fin (n k)}
    (ha : a ∈ monotonePrunedSet g b) (hi : i ∉ monotonePrunedSet g b) :
    kronMatrix (fun k ↦ evalMatrix1D (φ k) (r k)) a i = 0 := by
  simp only [monotonePrunedSet, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ha hi
  have hex : ∃ k : Fin D, a k < i k := by
    by_contra hnot
    push Not at hnot
    have hle : ∑ k : Fin D, g k (i k) ≤ ∑ k : Fin D, g k (a k) :=
      Finset.sum_le_sum fun k _ ↦ hg k (hnot k)
    omega
  obtain ⟨k₀, hk₀⟩ := hex
  rw [kronMatrix_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
  rw [evalMatrix1D_apply]
  exact hZAPPL k₀ (i k₀) (a k₀) hk₀

/-- Specialization to the simplicial sparse grid `sparseGridSet D b`: every discarded ZAPPL
basis function `i ∉ sparseGridSet D b` vanishes at every retained point `a ∈ sparseGridSet D b`. -/
theorem kronMatrix_evalMatrix1D_eq_zero_of_isZAPPL [CommRing R] {b : ℕ}
    (φ : ∀ k : Fin D, Fin (b + 1) → X k → R) (r : ∀ k : Fin D, Fin (b + 1) → X k)
    (hZAPPL : ∀ k : Fin D, IsZAPPL (φ k) (r k))
    {a i : Fin D → Fin (b + 1)}
    (ha : a ∈ sparseGridSet D b) (hi : i ∉ sparseGridSet D b) :
    kronMatrix (fun k ↦ evalMatrix1D (φ k) (r k)) a i = 0 := by
  have hsame : sparseGridSet D b = monotonePrunedSet (n := fun _ ↦ b + 1) (fun _ m ↦ m) b := rfl
  rw [hsame] at ha hi
  exact kronMatrix_evalMatrix1D_eq_zero_of_isZAPPL_of_monotone φ r hZAPPL
    (fun _ m ↦ m) (fun _ ↦ monotone_id) b ha hi

/-- When every univariate basis satisfies `IsZAPPL (φ k) (r k)` and has invertible evaluation
matrix `evalMatrix1D (φ k) (r k)`, the sparse-grid collocation matrix `sparseCollocMatrix φ r`
is invertible. -/
@[instance_reducible]
noncomputable def invertibleSparseCollocMatrix_of_isZAPPL [CommRing R] {b : ℕ}
    (φ : ∀ k : Fin D, Fin (b + 1) → X k → R) (r : ∀ k : Fin D, Fin (b + 1) → X k)
    (hZAPPL : ∀ k : Fin D, IsZAPPL (φ k) (r k))
    [∀ k, Invertible (evalMatrix1D (φ k) (r k))] :
    Invertible (sparseCollocMatrix φ r) := by
  let _ := invertibleKronMatrix (fun k ↦ evalMatrix1D (φ k) (r k))
  rw [sparseCollocMatrix_eq_chopping]
  exact invertible_chopping_of_discarded_vanish
    (fun _ ha _ hi ↦ kronMatrix_evalMatrix1D_eq_zero_of_isZAPPL φ r hZAPPL ha hi)

/-- **Sparse-grid inverse chopping identity for ZAPPL bases (Eq. (18))**:
`(sparseCollocMatrix φ r)⁻¹ = Cᵀ (⊗_k B^{(k)})⁻¹ C`. -/
theorem sparseCollocMatrix_inv_eq_chopping [CommRing R] {b : ℕ}
    (φ : ∀ k : Fin D, Fin (b + 1) → X k → R) (r : ∀ k : Fin D, Fin (b + 1) → X k)
    (hZAPPL : ∀ k : Fin D, IsZAPPL (φ k) (r k))
    [∀ k, Invertible (evalMatrix1D (φ k) (r k))] :
    (sparseCollocMatrix φ r)⁻¹ =
      (choppingMatrix (sparseGridSet D b))ᵀ *
        (kronMatrix (fun k ↦ evalMatrix1D (φ k) (r k)))⁻¹ *
        choppingMatrix (sparseGridSet D b) := by
  let _ := invertibleKronMatrix (fun k ↦ evalMatrix1D (φ k) (r k))
  have h1 : (sparseCollocMatrix φ r)⁻¹ =
      ((choppingMatrix (sparseGridSet D b))ᵀ *
        kronMatrix (fun k ↦ evalMatrix1D (φ k) (r k)) *
        choppingMatrix (sparseGridSet D b))⁻¹ := by
    congr 1
    exact sparseCollocMatrix_eq_chopping φ r
  rw [h1]
  exact inv_transpose_choppingMatrix_mul_mul_choppingMatrix
    (fun _ ha _ hi ↦ kronMatrix_evalMatrix1D_eq_zero_of_isZAPPL φ r hZAPPL ha hi)

/-- **Entrywise inverse formula for ZAPPL sparse-grid collocation (Eq. (18) + Eq. (12))**:
for `i, a ∈ sparseGridSet D b`,
`(sparseCollocMatrix φ r)⁻¹ i a = ∏_{k=0}^{D-1} [(evalMatrix1D φ^{(k)} r^{(k)})⁻¹]_{i_k, a_k}`. -/
theorem sparseCollocMatrix_inv_apply [CommRing R] {b : ℕ}
    (φ : ∀ k : Fin D, Fin (b + 1) → X k → R) (r : ∀ k : Fin D, Fin (b + 1) → X k)
    (hZAPPL : ∀ k : Fin D, IsZAPPL (φ k) (r k))
    [∀ k, Invertible (evalMatrix1D (φ k) (r k))]
    (i a : sparseGridSet D b) :
    (sparseCollocMatrix φ r)⁻¹ i a =
      ∏ k : Fin D, (evalMatrix1D (φ k) (r k))⁻¹ (i.1 k) (a.1 k) := by
  let _ := invertibleKronMatrix (fun k ↦ evalMatrix1D (φ k) (r k))
  rw [sparseCollocMatrix_inv_eq_chopping φ r hZAPPL,
    transpose_choppingMatrix_mul_mul_choppingMatrix,
    Matrix.submatrix_apply, kronMatrix_inv, kronMatrix_apply]

end ZAPPLPruning

end Papers.arxiv_2110_00856
