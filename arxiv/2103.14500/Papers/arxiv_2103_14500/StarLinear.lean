module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanne ter Horst and Alma Naudé, "Hill representations for *-linear matrix maps", arXiv:2103.14500
(v1), https://arxiv.org/abs/2103.14500. Original paper copyright (c) 2021 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2103_14500.Reordering

/-!
# Linear and `*`-Linear Matrix Maps, Matricization, and the Choi Matrix

This module formalizes Section 4 of ter Horst and Naudé, *Hill representations for `*`-linear
matrix maps* (`arXiv:2103.14500v1`), under standard Lean axioms.

Given a linear map `cL : Matrix q r R →ₗ[R] Matrix n p R` between spaces of rectangular matrices:
* its **matricization** `matricization cL : Matrix (p × n) (r × q) R` is the unique matrix `L`
  satisfying `L *ᵥ V.vec = (cL V).vec` for all `V : Matrix q r R`;
* its **Choi matrix** `choiMatrix cL : Matrix (q × n) (r × p) R` has `(i, j)`-block
  `kroneckerBlock (choiMatrix cL) i j = cL (Matrix.single i j 1)`;
* `choiMatrix cL = matrixReorder (matricization cL)` and
  `matricization cL = matrixReorder (choiMatrix cL)`.

For square matrix maps `cL : Matrix q q R →ₗ[R] Matrix n n R`, `IsStarLinearMatrixMap cL`
(`∀ V, cL Vᴴ = (cL V)ᴴ`) is equivalent to `(choiMatrix cL).IsHermitian` and to the canonical
shuffle identity `(matricization cL).map star = kroneckerComm R n n * matricization cL *
kroneckerComm R q q`. Every `*`-linear map is Hermitian-preserving; the converse holds over `ℂ`
and fails over `ℝ` as witnessed by a concrete linear map `ℝ^{2×2} → ℝ^{3×3}`.

## Main declarations

* `Papers.arxiv_2103_14500.matricization`,
  `Papers.arxiv_2103_14500.matricizationLinearEquiv`: matricization `L` of a linear matrix map,
  its vectorization identity `matricization_mulVec_vec`, similarity with `cL`, and bijectivity
  criterion `bijective_iff_isUnit_matricization`.
* `Papers.arxiv_2103_14500.choiMatrix`, `Papers.arxiv_2103_14500.choiMatrixLinearEquiv`:
  flattened `(q × n) × (r × p)` Choi matrix `𝕃` of a rectangular linear matrix map, with block
  evaluation and Hadamard reconstruction formulas.
* `Papers.arxiv_2103_14500.choiMatrix_eq_matrixReorder_matricization`,
  `Papers.arxiv_2103_14500.matricization_eq_matrixReorder_choiMatrix`: reordering duality between
  `matricization cL` and `choiMatrix cL`.
* `Papers.arxiv_2103_14500.IsStarLinearMatrixMap`,
  `Papers.arxiv_2103_14500.IsHermitianPreservingMatrixMap`,
  `Papers.arxiv_2103_14500.isStarLinearMatrixMap_tfae`,
  `Papers.arxiv_2103_14500.IsHermitianPreservingMatrixMap.isStarLinearMatrixMap_complex`:
  characterizations of `*`-linear matrix maps and equivalence with Hermitian preservation over `ℂ`.
* `Papers.arxiv_2103_14500.symmetricPreservingCounterexampleMap`,
  `Papers.arxiv_2103_14500.not_isStarLinear_symmetricPreservingCounterexampleMap`: real
  `2 × 2 → 3 × 3` symmetric-preserving linear map whose Choi matrix is non-symmetric.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2103.14500v1`), Section 4
(`\label{S:Linear}`):
* `\label{Ldef}`, `\label{Linv}`, and similarity/invertibility (lines 670–681):
  `matricization`, `matricization_mulVec_vec`, `eq_matricization_iff_mulVec_vec`,
  `apply_eq_vecLinearEquiv_symm_matricization_mulVec_vec`, `mapFromMatricization`,
  `matricizationLinearEquiv`, `vecLinearEquiv_conj_eq_matricization`,
  `bijective_iff_isUnit_matricization`.
* `\label{BLdef}`, `\label{BL to cL1}`, `\label{BL to cL2}` (lines 683–696):
  `choiMatrix`, `kroneckerBlock_choiMatrix`, `apply_eq_sum_kroneckerBlock_choiMatrix`,
  `apply_eq_transpose_oneVecKroneckerId_mul_choiMatrix_hadamard`, `mapFromChoiMatrix`,
  `choiMatrixLinearEquiv`.
* `\label{P:L-BLrel}` (Proposition 4.1, lines 700–710):
  `choiMatrix_eq_matrixReorder_matricization`, `matricization_eq_matrixReorder_choiMatrix`.
* `\label{T:*-linear}` (Theorem 4.2 and line 754 remark, lines 719–755):
  `IsStarLinearMatrixMap`, `IsHermitianPreservingMatrixMap`,
  `isStarLinearMatrixMap_iff_isHermitian_choiMatrix`,
  `isStarLinearMatrixMap_iff_map_star_matricization`,
  `isStarLinearMatrixMap_iff_kroneckerBlock_matricization`,
  `isStarLinearMatrixMap_tfae`, `IsStarLinearMatrixMap.isHermitianPreservingMatrixMap`,
  `IsHermitianPreservingMatrixMap.isStarLinearMatrixMap_complex`,
  `isHermitianPreservingMatrixMap_complex_tfae`,
  `IsHermitianPreservingMatrixMap.isHermitian_kroneckerBlock_choiMatrix_diag`.
* `\label{E:StoSnotenough}` (Example 4.3, lines 756–772):
  `symmetricPreservingCounterexampleMap`, `isSymm_symmetricPreservingCounterexampleMap_apply`,
  `isHermitianPreserving_symmetricPreservingCounterexampleMap`,
  `not_isHermitian_choiMatrix_symmetricPreservingCounterexampleMap`,
  `not_isStarLinear_symmetricPreservingCounterexampleMap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_14500

open Matrix
open scoped Kronecker

/-! ### 1. Matricization of a rectangular linear matrix map -/

/-- The matricization `L : Matrix (p × n) (r × q) R` of a linear map
`cL : Matrix q r R →ₗ[R] Matrix n p R`, representing `cL` with respect to column-stacking
vectorization `Matrix.vec`. -/
def matricization {R q r n p : Type*} [Semiring R] [DecidableEq q] [DecidableEq r]
    (cL : Matrix q r R →ₗ[R] Matrix n p R) : Matrix (p × n) (r × q) R :=
  Matrix.of fun ka ji ↦ cL (Matrix.single ji.2 ji.1 1) ka.2 ka.1

/-- Linear matrix map `Matrix q r R →ₗ[R] Matrix n p R` induced by a matrix
`L : Matrix (p × n) (r × q) R` via `V ↦ (vecLinearEquiv R n p).symm (L *ᵥ V.vec)`. -/
def mapFromMatricization {R q r n p : Type*} [CommSemiring R] [Fintype q] [Fintype r]
    (L : Matrix (p × n) (r × q) R) : Matrix q r R →ₗ[R] Matrix n p R :=
  (vecLinearEquiv R n p).symm.toLinearMap ∘ₗ L.mulVecLin ∘ₗ (vecLinearEquiv R q r).toLinearMap

section MatricizationAPI

/-- Definitional expansion of `matricization`. -/
theorem matricization_def {R q r n p : Type*} [Semiring R] [DecidableEq q] [DecidableEq r]
    (cL : Matrix q r R →ₗ[R] Matrix n p R) :
    matricization cL = Matrix.of fun ka ji ↦ cL (Matrix.single ji.2 ji.1 1) ka.2 ka.1 := by rfl

@[simp, grind =]
theorem matricization_apply {R q r n p : Type*} [Semiring R] [DecidableEq q] [DecidableEq r]
    (cL : Matrix q r R →ₗ[R] Matrix n p R) (ka : p × n) (ji : r × q) :
    matricization cL ka ji = cL (Matrix.single ji.2 ji.1 1) ka.2 ka.1 := by rfl

/-- Definitional expansion of `mapFromMatricization`. -/
theorem mapFromMatricization_def {R q r n p : Type*} [CommSemiring R] [Fintype q] [Fintype r]
    (L : Matrix (p × n) (r × q) R) :
    mapFromMatricization L =
      (vecLinearEquiv R n p).symm.toLinearMap ∘ₗ L.mulVecLin ∘ₗ
        (vecLinearEquiv R q r).toLinearMap := by rfl

@[simp, grind =]
theorem mapFromMatricization_apply {R q r n p : Type*} [CommSemiring R] [Fintype q] [Fintype r]
    (L : Matrix (p × n) (r × q) R) (V : Matrix q r R) :
    mapFromMatricization L V = (vecLinearEquiv R n p).symm (L *ᵥ V.vec) := by
  simp [mapFromMatricization_def, coe_vecLinearEquiv]

private lemma map_eq_sum_single {R q r n p : Type*} [Semiring R]
    [Fintype q] [Fintype r] [DecidableEq q] [DecidableEq r]
    (cL : Matrix q r R →ₗ[R] Matrix n p R) (V : Matrix q r R) :
    cL V = ∑ i : q, ∑ j : r, V i j • cL (Matrix.single i j 1) := by
  conv_lhs => rw [matrix_eq_sum_single V]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hs : Matrix.single i j (V i j) = V i j • Matrix.single i j (1 : R) := by
    ext a b; simp [Matrix.single_apply]
  rw [hs, map_smul]

/-- Defining vectorization identity `matricization cL *ᵥ V.vec = (cL V).vec` for all
`V : Matrix q r R`. -/
@[simp, grind =]
theorem matricization_mulVec_vec {R q r n p : Type*} [CommSemiring R]
    [Fintype q] [Fintype r] [DecidableEq q] [DecidableEq r]
    (cL : Matrix q r R →ₗ[R] Matrix n p R) (V : Matrix q r R) :
    matricization cL *ᵥ V.vec = (cL V).vec := by
  ext ⟨a, k⟩
  rw [map_eq_sum_single cL V]
  simp only [mulVec, dotProduct, matricization_apply, vec, Fintype.sum_prod_type, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `matricization cL` equals `LinearMap.toMatrix'` of the vectorization-conjugated map
`(vecLinearEquiv R n p) ∘ₗ cL ∘ₗ (vecLinearEquiv R q r).symm`. -/
theorem matricization_eq_toMatrix' {R q r n p : Type*} [CommSemiring R]
    [Fintype q] [Fintype r] [DecidableEq q] [DecidableEq r]
    (cL : Matrix q r R →ₗ[R] Matrix n p R) :
    matricization cL =
      LinearMap.toMatrix'
        ((vecLinearEquiv R n p).toLinearMap ∘ₗ cL ∘ₗ (vecLinearEquiv R q r).symm.toLinearMap) := by
  ext ⟨a, k⟩ ⟨j, i⟩
  simp only [matricization_apply, LinearMap.toMatrix'_apply, LinearMap.coe_comp,
    LinearEquiv.coe_coe, Function.comp_apply, vecLinearEquiv_apply]
  have hsingle : (vecLinearEquiv R q r).symm (Pi.single (j, i) 1) = Matrix.single i j (1 : R) := by
    rw [← vec_single i j (1 : R), vecLinearEquiv_symm_vec]
  rw [hsingle]

/-- Uniqueness characterization of `matricization cL`: a matrix `M : Matrix (p × n) (r × q) R`
equals `matricization cL` if and only if `M *ᵥ V.vec = (cL V).vec` for all `V : Matrix q r R`. -/
theorem eq_matricization_iff_mulVec_vec {R q r n p : Type*} [CommSemiring R]
    [Fintype q] [Fintype r] [DecidableEq q] [DecidableEq r]
    (cL : Matrix q r R →ₗ[R] Matrix n p R) (M : Matrix (p × n) (r × q) R) :
    M = matricization cL ↔ ∀ V : Matrix q r R, M *ᵥ V.vec = (cL V).vec := by
  constructor
  · rintro rfl V
    exact matricization_mulVec_vec cL V
  · intro h
    ext ⟨a, k⟩ ⟨j, i⟩
    have hij := congr_fun (h (Matrix.single i j 1)) (a, k)
    simpa [vec_single, mulVec_single_one] using hij

/-- Reconstructing `cL V` from `matricization cL` via inverse vectorization:
`cL V = (vecLinearEquiv R n p).symm (matricization cL *ᵥ V.vec)`. -/
theorem apply_eq_vecLinearEquiv_symm_matricization_mulVec_vec {R q r n p : Type*} [CommSemiring R]
    [Fintype q] [Fintype r] [DecidableEq q] [DecidableEq r]
    (cL : Matrix q r R →ₗ[R] Matrix n p R) (V : Matrix q r R) :
    cL V = (vecLinearEquiv R n p).symm (matricization cL *ᵥ V.vec) := by
  rw [matricization_mulVec_vec, vecLinearEquiv_symm_vec]

@[simp, grind =]
theorem mapFromMatricization_matricization {R q r n p : Type*} [CommSemiring R]
    [Fintype q] [Fintype r] [DecidableEq q] [DecidableEq r]
    (cL : Matrix q r R →ₗ[R] Matrix n p R) :
    mapFromMatricization (matricization cL) = cL := by
  refine LinearMap.ext fun V ↦ ?_
  rw [mapFromMatricization_apply, ← apply_eq_vecLinearEquiv_symm_matricization_mulVec_vec]

@[simp, grind =]
theorem matricization_mapFromMatricization {R q r n p : Type*} [CommSemiring R]
    [Fintype q] [Fintype r] [DecidableEq q] [DecidableEq r]
    (L : Matrix (p × n) (r × q) R) :
    matricization (mapFromMatricization L) = L := by
  symm
  rw [eq_matricization_iff_mulVec_vec]
  intro V
  rw [mapFromMatricization_apply, ← coe_vecLinearEquiv (R := R) (m := n) (n := p),
    LinearEquiv.apply_symm_apply]

end MatricizationAPI

/-- `R`-linear equivalence `(Matrix q r R →ₗ[R] Matrix n p R) ≃ₗ[R] Matrix (p × n) (r × q) R`
given by `matricization` and `mapFromMatricization`. -/
def matricizationLinearEquiv (R q r n p : Type*) [CommSemiring R]
    [Fintype q] [Fintype r] [DecidableEq q] [DecidableEq r] :
    (Matrix q r R →ₗ[R] Matrix n p R) ≃ₗ[R] Matrix (p × n) (r × q) R where
  toFun := matricization
  invFun := mapFromMatricization
  map_add' cL₁ cL₂ := by ext ka ji; simp
  map_smul' c cL := by ext ka ji; simp
  left_inv := mapFromMatricization_matricization
  right_inv := matricization_mapFromMatricization

section MatricizationEquivAndSimilarity

/-- Definitional expansion of `matricizationLinearEquiv`. -/
theorem matricizationLinearEquiv_def (R q r n p : Type*) [CommSemiring R]
    [Fintype q] [Fintype r] [DecidableEq q] [DecidableEq r] :
    (matricizationLinearEquiv R q r n p).toFun = matricization := by rfl

@[simp, grind =]
theorem matricizationLinearEquiv_apply {R q r n p : Type*} [CommSemiring R]
    [Fintype q] [Fintype r] [DecidableEq q] [DecidableEq r]
    (cL : Matrix q r R →ₗ[R] Matrix n p R) :
    matricizationLinearEquiv R q r n p cL = matricization cL := by rfl

@[simp, grind =]
theorem matricizationLinearEquiv_symm_apply {R q r n p : Type*} [CommSemiring R]
    [Fintype q] [Fintype r] [DecidableEq q] [DecidableEq r]
    (L : Matrix (p × n) (r × q) R) :
    (matricizationLinearEquiv R q r n p).symm L = mapFromMatricization L := by rfl

/-- Conjugating an endomorphism `cL : Matrix q r R →ₗ[R] Matrix q r R` by `vecLinearEquiv R q r`
produces `(matricization cL).mulVecLin`. -/
theorem vecLinearEquiv_conj_eq_matricization {R q r : Type*} [CommSemiring R]
    [Fintype q] [Fintype r] [DecidableEq q] [DecidableEq r]
    (cL : Matrix q r R →ₗ[R] Matrix q r R) :
    (vecLinearEquiv R q r).conj cL = (matricization cL).mulVecLin := by
  refine LinearMap.ext fun v ↦ ?_
  simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    mulVecLin_apply, coe_vecLinearEquiv]
  rw [← matricization_mulVec_vec, ← coe_vecLinearEquiv, LinearEquiv.apply_symm_apply]

/-- An endomorphism `cL : Matrix q r R →ₗ[R] Matrix q r R` over a commutative ring is bijective if
and only if its matricization `matricization cL` is invertible (`IsUnit`). -/
theorem bijective_iff_isUnit_matricization {R q r : Type*} [CommRing R]
    [Fintype q] [Fintype r] [DecidableEq q] [DecidableEq r]
    (cL : Matrix q r R →ₗ[R] Matrix q r R) :
    Function.Bijective cL ↔ IsUnit (matricization cL) := by
  have hbij : Function.Bijective cL ↔ Function.Bijective ((vecLinearEquiv R q r).conj cL) := by
    constructor
    · intro h
      exact (vecLinearEquiv R q r).bijective.comp (h.comp (vecLinearEquiv R q r).symm.bijective)
    · intro h
      have h' : Function.Bijective
          (⇑(vecLinearEquiv R q r) ∘ ⇑cL ∘ ⇑(vecLinearEquiv R q r).symm) := h
      rw [Function.Bijective.of_comp_iff' (vecLinearEquiv R q r).bijective,
        Function.Bijective.of_comp_iff _ (vecLinearEquiv R q r).symm.bijective] at h'
      exact h'
  rw [hbij, vecLinearEquiv_conj_eq_matricization, ← Module.End.isUnit_iff]
  have halg : LinearMap.toMatrixAlgEquiv' (matricization cL).mulVecLin = matricization cL := by
    ext i j
    simp [LinearMap.toMatrixAlgEquiv'_apply]
  conv_rhs => rw [← halg]
  exact (MulEquiv.isUnit_map (LinearMap.toMatrixAlgEquiv' (R := R) (n := r × q)).toMulEquiv).symm

end MatricizationEquivAndSimilarity

/-! ### 2. The Choi matrix of a rectangular linear matrix map and reordering duality -/

/-- The flattened Choi matrix `𝕃 : Matrix (q × n) (r × p) R` of a rectangular linear matrix map
`cL : Matrix q r R →ₗ[R] Matrix n p R`, with `(i, j)`-block
`kroneckerBlock (choiMatrix cL) i j = cL (Matrix.single i j 1)`. -/
def choiMatrix {R q r n p : Type*} [Semiring R] [DecidableEq q] [DecidableEq r]
    (cL : Matrix q r R →ₗ[R] Matrix n p R) : Matrix (q × n) (r × p) R :=
  Matrix.of fun ia jk ↦ cL (Matrix.single ia.1 jk.1 1) ia.2 jk.2

/-- Linear matrix map `Matrix q r R →ₗ[R] Matrix n p R` reconstructed from a block matrix
`BL : Matrix (q × n) (r × p) R` via `V ↦ ∑ i, ∑ j, V i j • kroneckerBlock BL i j`. -/
def mapFromChoiMatrix {R q r n p : Type*} [CommSemiring R] [Fintype q] [Fintype r]
    (BL : Matrix (q × n) (r × p) R) : Matrix q r R →ₗ[R] Matrix n p R where
  toFun V := ∑ i : q, ∑ j : r, V i j • kroneckerBlock BL i j
  map_add' V₁ V₂ := by
    simp_rw [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c V := by
    simp_rw [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]

section ChoiMatrixAPI

/-- Definitional expansion of `choiMatrix`. -/
theorem choiMatrix_def {R q r n p : Type*} [Semiring R] [DecidableEq q] [DecidableEq r]
    (cL : Matrix q r R →ₗ[R] Matrix n p R) :
    choiMatrix cL = Matrix.of fun ia jk ↦ cL (Matrix.single ia.1 jk.1 1) ia.2 jk.2 := by rfl

@[simp, grind =]
theorem choiMatrix_apply {R q r n p : Type*} [Semiring R] [DecidableEq q] [DecidableEq r]
    (cL : Matrix q r R →ₗ[R] Matrix n p R) (ia : q × n) (jk : r × p) :
    choiMatrix cL ia jk = cL (Matrix.single ia.1 jk.1 1) ia.2 jk.2 := by rfl

/-- The `(i, j)`-block of `choiMatrix cL` is `cL (Matrix.single i j 1)`. -/
@[simp, grind =]
theorem kroneckerBlock_choiMatrix {R q r n p : Type*} [Semiring R]
    [DecidableEq q] [DecidableEq r]
    (cL : Matrix q r R →ₗ[R] Matrix n p R) (i : q) (j : r) :
    kroneckerBlock (choiMatrix cL) i j = cL (Matrix.single i j 1) := by
  ext a k; simp

/-- Definitional expansion of `mapFromChoiMatrix`. -/
theorem mapFromChoiMatrix_def {R q r n p : Type*} [CommSemiring R] [Fintype q] [Fintype r]
    (BL : Matrix (q × n) (r × p) R) (V : Matrix q r R) :
    mapFromChoiMatrix BL V = ∑ i : q, ∑ j : r, V i j • kroneckerBlock BL i j := by rfl

@[simp, grind =]
theorem mapFromChoiMatrix_apply {R q r n p : Type*} [CommSemiring R] [Fintype q] [Fintype r]
    (BL : Matrix (q × n) (r × p) R) (V : Matrix q r R) :
    mapFromChoiMatrix BL V = ∑ i : q, ∑ j : r, V i j • kroneckerBlock BL i j := by rfl

/-- Choi-block expansion `cL V = ∑ i, ∑ j, V i j • kroneckerBlock (choiMatrix cL) i j` for any
linear matrix map `cL : Matrix q r R →ₗ[R] Matrix n p R`. -/
theorem apply_eq_sum_kroneckerBlock_choiMatrix {R q r n p : Type*} [Semiring R]
    [Fintype q] [Fintype r] [DecidableEq q] [DecidableEq r]
    (cL : Matrix q r R →ₗ[R] Matrix n p R) (V : Matrix q r R) :
    cL V = ∑ i : q, ∑ j : r, V i j • kroneckerBlock (choiMatrix cL) i j := by
  simpa only [kroneckerBlock_choiMatrix] using map_eq_sum_single cL V

/-- Hadamard block-compression representation
`cL V = (1_q ⊗ I_n)ᵀ * (choiMatrix cL ⊙ (V ⊗ₖ 1_{n × p})) * (1_r ⊗ I_p)` of `cL V`. -/
theorem apply_eq_transpose_oneVecKroneckerId_mul_choiMatrix_hadamard
    {R q r n p : Type*} [CommSemiring R]
    [Fintype q] [Fintype r] [Fintype n] [Fintype p]
    [DecidableEq q] [DecidableEq r] [DecidableEq n] [DecidableEq p]
    (cL : Matrix q r R →ₗ[R] Matrix n p R) (V : Matrix q r R) :
    cL V =
      (oneVecKroneckerId R q n)ᵀ * (choiMatrix cL ⊙ (V ⊗ₖ Matrix.of (1 : n → p → R))) *
        oneVecKroneckerId R r p := by
  rw [transpose_oneVecKroneckerId_mul_hadamard_right_mul_oneVecKroneckerId,
    ← apply_eq_sum_kroneckerBlock_choiMatrix]

@[simp, grind =]
theorem mapFromChoiMatrix_choiMatrix {R q r n p : Type*} [CommSemiring R]
    [Fintype q] [Fintype r] [DecidableEq q] [DecidableEq r]
    (cL : Matrix q r R →ₗ[R] Matrix n p R) :
    mapFromChoiMatrix (choiMatrix cL) = cL := by
  refine LinearMap.ext fun V ↦ ?_
  rw [mapFromChoiMatrix_apply, ← apply_eq_sum_kroneckerBlock_choiMatrix]

@[simp, grind =]
theorem choiMatrix_mapFromChoiMatrix {R q r n p : Type*} [CommSemiring R]
    [Fintype q] [Fintype r] [DecidableEq q] [DecidableEq r]
    (BL : Matrix (q × n) (r × p) R) :
    choiMatrix (mapFromChoiMatrix BL) = BL := by
  ext ⟨i₀, a⟩ ⟨j₀, k⟩
  simp [Matrix.sum_apply, Matrix.single_apply, ite_and, apply_ite (fun M : Matrix n p R ↦ M a k)]

/-- **Choi–matricization reordering relation**: for any rectangular linear matrix map
`cL : Matrix q r R →ₗ[R] Matrix n p R`, `choiMatrix cL = matrixReorder (matricization cL)`. -/
theorem choiMatrix_eq_matrixReorder_matricization {R q r n p : Type*} [Semiring R]
    [DecidableEq q] [DecidableEq r] (cL : Matrix q r R →ₗ[R] Matrix n p R) :
    choiMatrix cL = matrixReorder (matricization cL) := by
  ext ⟨i, a⟩ ⟨j, k⟩; simp

/-- Inverse reordering relation `matricization cL = matrixReorder (choiMatrix cL)`. -/
theorem matricization_eq_matrixReorder_choiMatrix {R q r n p : Type*} [Semiring R]
    [DecidableEq q] [DecidableEq r] (cL : Matrix q r R →ₗ[R] Matrix n p R) :
    matricization cL = matrixReorder (choiMatrix cL) := by
  rw [choiMatrix_eq_matrixReorder_matricization, matrixReorder_matrixReorder]

end ChoiMatrixAPI

/-- `R`-linear equivalence `(Matrix q r R →ₗ[R] Matrix n p R) ≃ₗ[R] Matrix (q × n) (r × p) R`
given by `choiMatrix` and `mapFromChoiMatrix`. -/
def choiMatrixLinearEquiv (R q r n p : Type*) [CommSemiring R]
    [Fintype q] [Fintype r] [DecidableEq q] [DecidableEq r] :
    (Matrix q r R →ₗ[R] Matrix n p R) ≃ₗ[R] Matrix (q × n) (r × p) R where
  toFun := choiMatrix
  invFun := mapFromChoiMatrix
  map_add' cL₁ cL₂ := by ext ia jk; simp
  map_smul' c cL := by ext ia jk; simp
  left_inv := mapFromChoiMatrix_choiMatrix
  right_inv := choiMatrix_mapFromChoiMatrix

@[simp, grind =]
theorem choiMatrixLinearEquiv_apply {R q r n p : Type*} [CommSemiring R]
    [Fintype q] [Fintype r] [DecidableEq q] [DecidableEq r]
    (cL : Matrix q r R →ₗ[R] Matrix n p R) :
    choiMatrixLinearEquiv R q r n p cL = choiMatrix cL := by rfl

@[simp, grind =]
theorem choiMatrixLinearEquiv_symm_apply {R q r n p : Type*} [CommSemiring R]
    [Fintype q] [Fintype r] [DecidableEq q] [DecidableEq r]
    (BL : Matrix (q × n) (r × p) R) :
    (choiMatrixLinearEquiv R q r n p).symm BL = mapFromChoiMatrix BL := by rfl

/-! ### 3. `*`-linear and Hermitian-preserving matrix maps -/

/-- A linear matrix map `cL : Matrix q q R →ₗ[R] Matrix n n R` is `*`-linear if it commutes with
conjugate transposition: `cL Vᴴ = (cL V)ᴴ` for every `V : Matrix q q R`. -/
def IsStarLinearMatrixMap {R q n : Type*} [Semiring R] [Star R]
    (cL : Matrix q q R →ₗ[R] Matrix n n R) : Prop :=
  ∀ V : Matrix q q R, cL Vᴴ = (cL V)ᴴ

/-- A linear matrix map `cL : Matrix q q R →ₗ[R] Matrix n n R` is Hermitian-preserving if it maps
every Hermitian matrix in `Matrix q q R` to a Hermitian matrix in `Matrix n n R`. -/
def IsHermitianPreservingMatrixMap {R q n : Type*} [Semiring R] [Star R]
    (cL : Matrix q q R →ₗ[R] Matrix n n R) : Prop :=
  ∀ ⦃V : Matrix q q R⦄, V.IsHermitian → (cL V).IsHermitian

section StarLinearCharacterizations

/-- Definitional expansion of `IsStarLinearMatrixMap`. -/
theorem isStarLinearMatrixMap_def {R q n : Type*} [Semiring R] [Star R]
    (cL : Matrix q q R →ₗ[R] Matrix n n R) :
    IsStarLinearMatrixMap cL ↔ ∀ V : Matrix q q R, cL Vᴴ = (cL V)ᴴ := by rfl

@[simp, grind =]
theorem isStarLinearMatrixMap_iff_map_star {R q n : Type*} [Semiring R] [Star R]
    (cL : Matrix q q R →ₗ[R] Matrix n n R) :
    IsStarLinearMatrixMap cL ↔ ∀ V : Matrix q q R, cL (star V) = star (cL V) := by rfl

/-- Applying a `*`-linear matrix map to `Vᴴ` gives `(cL V)ᴴ`. -/
theorem IsStarLinearMatrixMap.map_conjTranspose {R q n : Type*} [Semiring R] [Star R]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} (h : IsStarLinearMatrixMap cL) (V : Matrix q q R) :
    cL Vᴴ = (cL V)ᴴ := h V

/-- Definitional expansion of `IsHermitianPreservingMatrixMap`. -/
theorem isHermitianPreservingMatrixMap_def {R q n : Type*} [Semiring R] [Star R]
    (cL : Matrix q q R →ₗ[R] Matrix n n R) :
    IsHermitianPreservingMatrixMap cL ↔
      ∀ ⦃V : Matrix q q R⦄, V.IsHermitian → (cL V).IsHermitian := by rfl

/-- `IsHermitianPreservingMatrixMap cL` is equivalent to `cL '' {V | V.IsHermitian} ⊆
{W | W.IsHermitian}`. -/
theorem image_isHermitian_subset_iff {R q n : Type*} [Semiring R] [Star R]
    (cL : Matrix q q R →ₗ[R] Matrix n n R) :
    cL '' {V : Matrix q q R | V.IsHermitian} ⊆ {W : Matrix n n R | W.IsHermitian} ↔
      IsHermitianPreservingMatrixMap cL := by
  rw [isHermitianPreservingMatrixMap_def, Set.image_subset_iff]
  rfl

/-- Every `*`-linear matrix map preserves Hermitian matrices. -/
theorem IsStarLinearMatrixMap.isHermitianPreservingMatrixMap {R q n : Type*} [Semiring R] [Star R]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} (h : IsStarLinearMatrixMap cL) :
    IsHermitianPreservingMatrixMap cL := by
  intro V hV
  rw [IsHermitian, ← h.map_conjTranspose, hV.eq]

/-- A linear matrix map `cL : Matrix q q R →ₗ[R] Matrix n n R` over a star-commutative semiring is
`*`-linear if and only if its Choi matrix `choiMatrix cL` is Hermitian. -/
theorem isStarLinearMatrixMap_iff_isHermitian_choiMatrix {R q n : Type*}
    [CommSemiring R] [StarRing R] [Finite q] [DecidableEq q]
    (cL : Matrix q q R →ₗ[R] Matrix n n R) :
    IsStarLinearMatrixMap cL ↔ (choiMatrix cL).IsHermitian := by
  cases nonempty_fintype q
  rw [isStarLinearMatrixMap_def]
  constructor
  · intro h
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [conjTranspose_apply, choiMatrix_apply]
    have hij := congr_fun₂ (h (Matrix.single j i 1)) a b
    rw [conjTranspose_single, star_one] at hij
    exact hij.symm
  · intro hH V
    have hblk : ∀ i j : q, (kroneckerBlock (choiMatrix cL) j i)ᴴ =
        kroneckerBlock (choiMatrix cL) i j := by
      intro i j
      rw [conjTranspose_kroneckerBlock, hH.eq]
    rw [apply_eq_sum_kroneckerBlock_choiMatrix cL Vᴴ,
      apply_eq_sum_kroneckerBlock_choiMatrix cL V, conjTranspose_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [conjTranspose_smul, conjTranspose_apply, hblk i j]

/-- A linear matrix map `cL : Matrix q q R →ₗ[R] Matrix n n R` is `*`-linear if and only if its
matricization satisfies `(matricization cL).map star = kroneckerComm R n n * matricization cL *
kroneckerComm R q q`. -/
theorem isStarLinearMatrixMap_iff_map_star_matricization {R q n : Type*}
    [CommSemiring R] [StarRing R] [Fintype q] [DecidableEq q] [Fintype n] [DecidableEq n]
    (cL : Matrix q q R →ₗ[R] Matrix n n R) :
    IsStarLinearMatrixMap cL ↔
      (matricization cL).map star = kroneckerComm R n n * matricization cL * kroneckerComm R q q :=
  (isStarLinearMatrixMap_iff_isHermitian_choiMatrix cL).trans <| by
    rw [choiMatrix_eq_matrixReorder_matricization,
      isHermitian_matrixReorder_iff_map_star_eq_kroneckerComm_mul]

/-- Entrywise matricization-block characterization of `*`-linearity:
`kroneckerBlock (matricization cL) i j k l = star (kroneckerBlock (matricization cL) k l i j)`. -/
theorem isStarLinearMatrixMap_iff_kroneckerBlock_matricization {R q n : Type*}
    [CommSemiring R] [StarRing R] [Finite q] [DecidableEq q]
    (cL : Matrix q q R →ₗ[R] Matrix n n R) :
    IsStarLinearMatrixMap cL ↔
      ∀ (i k : n) (j l : q),
        kroneckerBlock (matricization cL) i j k l =
          star (kroneckerBlock (matricization cL) k l i j) :=
  (isStarLinearMatrixMap_iff_isHermitian_choiMatrix cL).trans <| by
    rw [choiMatrix_eq_matrixReorder_matricization, isHermitian_matrixReorder_iff_kroneckerBlock]

/-- **Characterization of `*`-linear matrix maps** (`List.TFAE`): for any linear map
`cL : Matrix q q R →ₗ[R] Matrix n n R`, the following are equivalent:
1. `cL` is `*`-linear (`∀ V, cL Vᴴ = (cL V)ᴴ`);
2. the Choi matrix `choiMatrix cL` is Hermitian;
3. `(matricization cL).map star = kroneckerComm R n n * matricization cL * kroneckerComm R q q`. -/
theorem isStarLinearMatrixMap_tfae {R q n : Type*}
    [CommSemiring R] [StarRing R] [Fintype q] [DecidableEq q] [Fintype n] [DecidableEq n]
    (cL : Matrix q q R →ₗ[R] Matrix n n R) :
    [IsStarLinearMatrixMap cL,
      (choiMatrix cL).IsHermitian,
      (matricization cL).map star =
        kroneckerComm R n n * matricization cL * kroneckerComm R q q].TFAE := by
  tfae_have 1 ↔ 2 := isStarLinearMatrixMap_iff_isHermitian_choiMatrix cL
  tfae_have 1 ↔ 3 := isStarLinearMatrixMap_iff_map_star_matricization cL
  tfae_finish

/-- Over `ℂ`, every Hermitian-preserving linear matrix map is `*`-linear. -/
theorem IsHermitianPreservingMatrixMap.isStarLinearMatrixMap_complex {q n : Type*}
    [Finite q]
    {cL : Matrix q q ℂ →ₗ[ℂ] Matrix n n ℂ} (h : IsHermitianPreservingMatrixMap cL) :
    IsStarLinearMatrixMap cL := by
  classical
  rw [isStarLinearMatrixMap_iff_isHermitian_choiMatrix]
  rw [isHermitianPreservingMatrixMap_def] at h
  have hblk : ∀ i j : q, kroneckerBlock (choiMatrix cL) i j =
      (kroneckerBlock (choiMatrix cL) j i)ᴴ := by
    intro i j
    have hsum_herm : (Matrix.single i j (1 : ℂ) + Matrix.single j i 1).IsHermitian := by
      rw [IsHermitian, conjTranspose_add, conjTranspose_single, conjTranspose_single, star_one,
        add_comm]
    have hskew_herm :
        (Complex.I • Matrix.single i j (1 : ℂ) - Complex.I • Matrix.single j i 1).IsHermitian := by
      rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul,
        conjTranspose_single, conjTranspose_single, star_one]
      ext a b
      simp [Complex.conj_I]
      ring
    have eq1 : kroneckerBlock (choiMatrix cL) i j + kroneckerBlock (choiMatrix cL) j i =
        (kroneckerBlock (choiMatrix cL) i j)ᴴ + (kroneckerBlock (choiMatrix cL) j i)ᴴ := by
      have h1 := (h hsum_herm).eq.symm
      simpa [map_add, conjTranspose_add] using h1
    have eq2 : kroneckerBlock (choiMatrix cL) i j - kroneckerBlock (choiMatrix cL) j i =
        -(kroneckerBlock (choiMatrix cL) i j)ᴴ + (kroneckerBlock (choiMatrix cL) j i)ᴴ := by
      have h2 := (h hskew_herm).eq.symm
      rw [map_sub, map_smul, map_smul, conjTranspose_sub, conjTranspose_smul,
        conjTranspose_smul] at h2
      ext a b
      have hab := congr_fun₂ h2 a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul, Complex.star_def, Complex.conj_I, kroneckerBlock_choiMatrix] at hab ⊢
      apply mul_left_cancel₀ Complex.I_ne_zero
      linear_combination hab
    ext a b
    have e1 := congr_fun₂ eq1 a b
    have e2 := congr_fun₂ eq2 a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply] at e1 e2
    linear_combination (e1 + e2) / 2
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [conjTranspose_apply]
  have hij := congr_fun₂ (hblk i j) a b
  simpa [conjTranspose_apply] using hij.symm

/-- Four-way equivalence (`List.TFAE`) over `ℂ` adding `IsHermitianPreservingMatrixMap cL` to the
three conditions of `isStarLinearMatrixMap_tfae`. -/
theorem isHermitianPreservingMatrixMap_complex_tfae {q n : Type*}
    [Fintype q] [DecidableEq q] [Fintype n] [DecidableEq n]
    (cL : Matrix q q ℂ →ₗ[ℂ] Matrix n n ℂ) :
    [IsStarLinearMatrixMap cL,
      (choiMatrix cL).IsHermitian,
      (matricization cL).map star =
        kroneckerComm ℂ n n * matricization cL * kroneckerComm ℂ q q,
      IsHermitianPreservingMatrixMap cL].TFAE := by
  tfae_have 1 ↔ 2 := isStarLinearMatrixMap_iff_isHermitian_choiMatrix cL
  tfae_have 1 ↔ 3 := isStarLinearMatrixMap_iff_map_star_matricization cL
  tfae_have 1 → 4 := IsStarLinearMatrixMap.isHermitianPreservingMatrixMap
  tfae_have 4 → 1 := IsHermitianPreservingMatrixMap.isStarLinearMatrixMap_complex
  tfae_finish

/-- For any Hermitian-preserving linear matrix map (including over `ℝ`), every diagonal block
`kroneckerBlock (choiMatrix cL) i i` of the Choi matrix is Hermitian. -/
theorem IsHermitianPreservingMatrixMap.isHermitian_kroneckerBlock_choiMatrix_diag {R q n : Type*}
    [Semiring R] [StarRing R] [DecidableEq q]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} (h : IsHermitianPreservingMatrixMap cL) (i : q) :
    (kroneckerBlock (choiMatrix cL) i i).IsHermitian := by
  rw [kroneckerBlock_choiMatrix]
  apply h
  rw [IsHermitian, conjTranspose_single, star_one]

end StarLinearCharacterizations

/-! ### 4. Real symmetric-preserving linear map that is not `*`-linear -/

/-- The real linear map `ℝ^{2×2} → ℝ^{3×3}` sending `K` to `diag(K₀₀ + K₀₁, K₁₀ + K₁₁, 0)`, which
maps every `2 × 2` real matrix to a `3 × 3` symmetric matrix yet fails to be `*`-linear. -/
def symmetricPreservingCounterexampleMap :
    Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun K := Matrix.diagonal ![K 0 0 + K 0 1, K 1 0 + K 1 1, 0]
  map_add' K₁ K₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c K := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_add]

section SymmetricPreservingCounterexample

/-- Definitional expansion of `symmetricPreservingCounterexampleMap`. -/
theorem symmetricPreservingCounterexampleMap_def (K : Matrix (Fin 2) (Fin 2) ℝ) :
    symmetricPreservingCounterexampleMap K =
      Matrix.diagonal ![K 0 0 + K 0 1, K 1 0 + K 1 1, 0] := by rfl

@[simp, grind =]
theorem symmetricPreservingCounterexampleMap_apply (K : Matrix (Fin 2) (Fin 2) ℝ) :
    symmetricPreservingCounterexampleMap K =
      Matrix.diagonal ![K 0 0 + K 0 1, K 1 0 + K 1 1, 0] := by rfl

/-- `symmetricPreservingCounterexampleMap` maps every `2 × 2` real matrix into the symmetric `3 × 3`
matrices `𝒮₃`. -/
theorem isSymm_symmetricPreservingCounterexampleMap_apply (K : Matrix (Fin 2) (Fin 2) ℝ) :
    (symmetricPreservingCounterexampleMap K).IsSymm := by
  rw [symmetricPreservingCounterexampleMap_apply]
  exact isSymm_diagonal _

/-- `symmetricPreservingCounterexampleMap` is Hermitian-preserving (symmetric-preserving over `ℝ`).
-/
theorem isHermitianPreserving_symmetricPreservingCounterexampleMap :
    IsHermitianPreservingMatrixMap symmetricPreservingCounterexampleMap := by
  intro K _
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact isSymm_symmetricPreservingCounterexampleMap_apply K

/-- Explicit Choi blocks of `symmetricPreservingCounterexampleMap`: blocks `(0, 0)` and `(0, 1)`
equal `single 0 0 1`, and blocks `(1, 0)` and `(1, 1)` equal `single 1 1 1`. -/
theorem kroneckerBlock_choiMatrix_symmetricPreservingCounterexampleMap :
    kroneckerBlock (choiMatrix symmetricPreservingCounterexampleMap) 0 0 =
        Matrix.single 0 0 (1 : ℝ) ∧
      kroneckerBlock (choiMatrix symmetricPreservingCounterexampleMap) 0 1 =
        Matrix.single 0 0 (1 : ℝ) ∧
      kroneckerBlock (choiMatrix symmetricPreservingCounterexampleMap) 1 0 =
        Matrix.single 1 1 (1 : ℝ) ∧
      kroneckerBlock (choiMatrix symmetricPreservingCounterexampleMap) 1 1 =
        Matrix.single 1 1 (1 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.single])

/-- The Choi matrix of `symmetricPreservingCounterexampleMap` is not symmetric (`𝕃 ≠ 𝕃ᵀ`), hence
not Hermitian. -/
theorem not_isHermitian_choiMatrix_symmetricPreservingCounterexampleMap :
    ¬ (choiMatrix symmetricPreservingCounterexampleMap).IsHermitian := by
  intro hH
  have h01 := congr_fun₂ hH.eq (0, 0) (1, 0)
  simp [conjTranspose_apply] at h01

/-- `symmetricPreservingCounterexampleMap` is not `*`-linear despite mapping `𝒮₂` (and all of
`ℝ^{2×2}`) into `𝒮₃`. -/
theorem not_isStarLinear_symmetricPreservingCounterexampleMap :
    ¬ IsStarLinearMatrixMap symmetricPreservingCounterexampleMap := by
  rw [isStarLinearMatrixMap_iff_isHermitian_choiMatrix]
  exact not_isHermitian_choiMatrix_symmetricPreservingCounterexampleMap

end SymmetricPreservingCounterexample

end Papers.arxiv_2103_14500
