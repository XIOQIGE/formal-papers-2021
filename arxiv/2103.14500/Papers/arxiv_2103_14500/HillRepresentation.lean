module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanne ter Horst and Alma Naudé, "Hill representations for *-linear matrix maps", arXiv:2103.14500
(v1), https://arxiv.org/abs/2103.14500. Original paper copyright (c) 2021 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2103_14500.StarLinear

/-!
# Hill Representations of `*`-Linear Matrix Maps

This module formalizes the core existence, minimality, and factorization theory of Hill
representations from Section 5 of ter Horst and Naudé, *Hill representations for `*`-linear matrix
maps* (`arXiv:2103.14500v1`, lines 776–978 and 1146–1159), under standard Lean axioms.

Given matrices `A : ι → Matrix n q R` and a coefficient matrix `H : Matrix ι ι R`, the associated
**Hill operator** `hillMap A H : Matrix q q R →ₗ[R] Matrix n n R` sends `V` to
`∑ k, ∑ l, H k l • (A l * V * (A k)ᴴ)`. For any linear map `cL : Matrix q q K →ₗ[K] Matrix n n K`
over a field `K` with a compatible star ring structure:
* the rank of `choiMatrix cL` coincides with `Module.finrank K (matricizationBlockSpan cL)`, the
  dimension of the span of all `(i, j)`-blocks of `matricization cL`;
* any basis `L_fam` of `matricizationBlockSpan cL` determines a unique dual coefficient family
  `dualBlockMatrix cL L_fam` and, when `cL` is `*`-linear, a canonical Hermitian invertible Hill
  matrix `hillMatrix cL L_fam` giving a Hill representation of `cL` of size `(choiMatrix cL).rank`;
* `(choiMatrix cL).rank` is the minimum size among all Hill representations of a `*`-linear `cL`,
  and every minimal Hill representation `(A, H)` has linearly independent `A`, Hermitian invertible
  `H`, and `ker (hatMatrix A) = ker (choiMatrix cL)`.

## Main declarations

* `Papers.arxiv_2103_14500.hillMap`, `Papers.arxiv_2103_14500.IsHillRep`,
  `Papers.arxiv_2103_14500.IsMinimalHillRep`: Hill representation operator and minimality
  predicates, with matricization and Choi-matrix expansion formulas.
* `Papers.arxiv_2103_14500.tildeMatrix`, `Papers.arxiv_2103_14500.hatMatrix`: stacked block
  column matrix `\widetilde{K}` and vectorized conjugate row matrix `\widehat{K}`, with Kronecker
  action, full row rank, and operator-vector intertwining identities.
* `Papers.arxiv_2103_14500.matricizationBlockSpan`,
  `Papers.arxiv_2103_14500.rank_choiMatrix_eq_finrank_matricizationBlockSpan`: span of the
  `(i, j)`-blocks of `matricization cL` and equality of its dimension with `(choiMatrix cL).rank`.
* `Papers.arxiv_2103_14500.traceInnerMatrix`, `Papers.arxiv_2103_14500.IsDualBlockFamily`,
  `Papers.arxiv_2103_14500.IsBlockCoeffFamily`, `Papers.arxiv_2103_14500.dualBlockMatrix`,
  `Papers.arxiv_2103_14500.blockCoeffMatrix`, `Papers.arxiv_2103_14500.hillMatrix`:
  Hadamard-trace Gram matrix (bridged to matrix trace and the Frobenius inner product), dual and
  block-expansion predicates, canonical dual matrices `A_k`, coefficient matrices `B_k`, and the
  associated Hill matrix `\mathbb{H}(\mathcal{L}; L_1, \dots, L_m)`.
* `Papers.arxiv_2103_14500.traceInnerMatrix_eq_one_of_isBlockCoeff_isDualBlock`,
  `Papers.arxiv_2103_14500.isStarLinearMatrixMap_char_tfae`,
  `Papers.arxiv_2103_14500.span_eq_matricizationBlockSpan_of_isDualBlockFamily`,
  `Papers.arxiv_2103_14500.isHillRep_dualBlockMatrix_hillMatrix`,
  `Papers.arxiv_2103_14500.isMinimalHillRep_iff_eq_rank`,
  `Papers.arxiv_2103_14500.ker_hatMatrix_eq_ker_choiMatrix`: biorthogonality of `(B, A)`,
  three-way `*`-linearity characterization, span invariance, main Hill representation existence and
  invertibility theorem, minimality characterization, and kernel equality.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2103.14500v1`), Section 5
(`\label{S:HillReps}`, lines 776–978 and 1146–1159):
* `\label{HillRep}` (lines 780–784): `hillMap`, `matricization_hillMap`, `choiMatrix_hillMap`,
  `choiMatrix_hillMap_eq_mul`, `IsHillRep`, `IsMinimalHillRep`.
* `\label{mAlt}`, `\label{LkCond}` (lines 787–802): `matricizationBlockSpan`,
  `rank_choiMatrix_eq_finrank_matricizationBlockSpan`,
  `linearIndependent_of_span_eq_matricizationBlockSpan`,
  `card_eq_rank_choiMatrix_of_linearIndependent_of_span_eq`.
* `\label{LkLij}`, `\label{AkBk}`, `\label{LLk}`, `\label{Hill}`, and lines 1146–1159:
  `traceInnerMatrix`, `traceInnerMatrix_apply_eq_trace`,
  `traceInnerMatrix_apply_eq_frobenius_inner`, `IsDualBlockFamily`, `IsBlockCoeffFamily`,
  `matricization_eq_sum_map_star_kronecker`,
  `eq_conjTranspose_oneVecKroneckerId_mul_hadamard_matricization`, `dualBlockMatrix`,
  `blockCoeffMatrix`, `hillMatrix`.
* `\label{AkBkRel}` (Lemma 5.2, lines 838–855):
  `traceInnerMatrix_apply_of_isBlockCoeff_isDualBlock`,
  `traceInnerMatrix_eq_one_of_isBlockCoeff_isDualBlock`,
  `linearIndependent_of_isDualBlockFamily`.
* `\label{P:*linearChar}`, `\label{SelfAdjId}` (Proposition 5.3, lines 857–906):
  `isStarLinearMatrixMap_char_tfae`, `traceInnerMatrix_selfAdjId`,
  `isHermitian_traceInnerMatrix_of_isStarLinear`,
  `hillMatrix_eq_traceInnerMatrix_of_isBlockCoeffFamily`.
* `\label{C:spanA1Am}` (Corollary 5.4, lines 911–917):
  `span_eq_span_of_isDualBlockFamily`, `span_eq_matricizationBlockSpan_of_isDualBlockFamily`,
  `span_dualBlockMatrix_eq_matricizationBlockSpan`.
* `\label{L:MatTrans}`, `\label{MatTrans}`, `\label{KtilKhatRel}` (Lemma 5.5, lines 919–943):
  `tildeMatrix`, `hatMatrix`, `transpose_idKroneckerVec_mul_tildeMatrix`,
  `linearIndependent_row_hatMatrix`, `vecMul_hatMatrix_injective`, `rank_hatMatrix_eq_card`,
  `mulVec_hatMatrix_surjective`, `mulVec_conjTranspose_hatMatrix_injective`.
* `\label{T:HillRep}`, `\label{cLLBL2}`, `\label{cLLBL1}` (Theorem 5.1, lines 816–832, 945–961):
  `isHillRep_dualBlockMatrix_hillMatrix`, `matricization_eq_hillMatrix_sum`,
  `choiMatrix_eq_hillMatrix_sum`,
  `choiMatrix_eq_conjTranspose_hatMatrix_mul_transpose_hillMatrix`, `isHermitian_hillMatrix`,
  `rank_hillMatrix_eq`, `isUnit_hillMatrix`, `hillMap_eq_hadamard_blockSum`,
  `matricization_hillMap_eq_hadamard_blockSum`, `choiMatrix_hillMap_eq_hadamard_blockSum`,
  `apply_eq_hadamard_hillMatrix`, `matricization_eq_hadamard_hillMatrix`,
  `choiMatrix_eq_hadamard_hillMatrix`.
* `\label{C:minimal}` (Corollary 5.6, lines 965–969): `rank_choiMatrix_le_of_isHillRep`,
  `isLeast_hillRep_card`, `isMinimalHillRep_iff_eq_rank`,
  `IsMinimalHillRep.linearIndependent`, `IsMinimalHillRep.isUnit`,
  `IsMinimalHillRep.isHermitian`.
* `\label{C:BLform}` (Corollary 5.7, lines 974–977):
  `choiMatrix_eq_conjTranspose_hatMatrix_mul_map_star_hillMatrix`,
  `rank_hatMatrix_dualBlockMatrix`, `ker_hatMatrix_eq_ker_choiMatrix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_14500

open Matrix
open scoped Kronecker

/-! ### 1. Hill representation operators, `tildeMatrix`, `hatMatrix`, and predicates -/

/-- The Hill representation linear map `Matrix q q R →ₗ[R] Matrix n n R` associated with a family
`A : ι → Matrix n q R` and a coefficient matrix `H : Matrix ι ι R`, sending `V` to
`∑ k, ∑ l, H k l • (A l * V * (A k)ᴴ)`. -/
def hillMap {R q n ι : Type*} [CommSemiring R] [StarRing R] [Fintype q] [Fintype ι]
    (A : ι → Matrix n q R) (H : Matrix ι ι R) : Matrix q q R →ₗ[R] Matrix n n R where
  toFun V := ∑ k : ι, ∑ l : ι, H k l • (A l * V * (A k)ᴴ)
  map_add' V₁ V₂ := by
    simp_rw [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' c V := by
    simp_rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm _ c, ← Finset.smul_sum, RingHom.id_apply]

/-- Vertical block-stacking matrix `\widetilde{K} : Matrix (ι × n) q R` of a family
`K_fam : ι → Matrix n q R`, sending `((k, i), j)` to `K_fam k i j`. -/
def tildeMatrix {R ι n q : Type*} (K_fam : ι → Matrix n q R) : Matrix (ι × n) q R :=
  Matrix.of fun ki j ↦ K_fam ki.1 ki.2 j

/-- Vectorized conjugate row-stacking matrix `\widehat{K} : Matrix ι (q × n) R` of a family
`K_fam : ι → Matrix n q R`, whose `l`-th row is `((K_fam l).map star).vec`. -/
def hatMatrix {R ι n q : Type*} [Star R] (K_fam : ι → Matrix n q R) : Matrix ι (q × n) R :=
  Matrix.of fun l ji ↦ star (K_fam l ji.2 ji.1)

/-- Predicate asserting that `(A, H)` is a Hill representation of the linear matrix map `cL`,
meaning `cL = hillMap A H`. -/
def IsHillRep {R q n ι : Type*} [CommSemiring R] [StarRing R] [Fintype q] [Fintype ι]
    (cL : Matrix q q R →ₗ[R] Matrix n n R) (A : ι → Matrix n q R) (H : Matrix ι ι R) : Prop :=
  cL = hillMap A H

/-- Predicate asserting that `(A, H)` indexed by `Fin m` is a minimal Hill representation of `cL`,
meaning `IsHillRep cL A H` and `m ≤ r` for every `r : ℕ` admitting a `Fin r`-indexed Hill
representation of `cL`. -/
def IsMinimalHillRep {R q n : Type*} {m : ℕ} [CommSemiring R] [StarRing R] [Fintype q]
    (cL : Matrix q q R →ₗ[R] Matrix n n R) (A : Fin m → Matrix n q R)
    (H : Matrix (Fin m) (Fin m) R) : Prop :=
  IsHillRep cL A H ∧
    ∀ r : ℕ, (∃ (A' : Fin r → Matrix n q R) (H' : Matrix (Fin r) (Fin r) R),
      IsHillRep cL A' H') → m ≤ r

section HillMapAndStackingAPI

/-- Definitional expansion of `hillMap`. -/
theorem hillMap_def {R q n ι : Type*} [CommSemiring R] [StarRing R] [Fintype q] [Fintype ι]
    (A : ι → Matrix n q R) (H : Matrix ι ι R) (V : Matrix q q R) :
    hillMap A H V = ∑ k : ι, ∑ l : ι, H k l • (A l * V * (A k)ᴴ) := by rfl

@[simp, grind =]
theorem hillMap_apply {R q n ι : Type*} [CommSemiring R] [StarRing R] [Fintype q] [Fintype ι]
    (A : ι → Matrix n q R) (H : Matrix ι ι R) (V : Matrix q q R) :
    hillMap A H V = ∑ k : ι, ∑ l : ι, H k l • (A l * V * (A k)ᴴ) := by rfl

/-- When `H` is Hermitian, `hillMap A H` is `*`-linear. -/
theorem isStarLinearMatrixMap_hillMap {R q n ι : Type*} [CommSemiring R] [StarRing R]
    [Fintype q] [Fintype ι] (A : ι → Matrix n q R) {H : Matrix ι ι R} (hH : H.IsHermitian) :
    IsStarLinearMatrixMap (hillMap A H) := by
  rw [isStarLinearMatrixMap_def]
  intro V
  simp only [hillMap_apply, conjTranspose_sum, conjTranspose_smul, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hlk : star (H l k) = H k l := by simpa [conjTranspose_apply] using congr_fun₂ hH.eq k l
  rw [hlk]

/-- Definitional expansion of `tildeMatrix`. -/
theorem tildeMatrix_def {R ι n q : Type*} (K_fam : ι → Matrix n q R) :
    tildeMatrix K_fam = Matrix.of fun ki j ↦ K_fam ki.1 ki.2 j := by rfl

@[simp, grind =]
theorem tildeMatrix_apply {R ι n q : Type*} (K_fam : ι → Matrix n q R) (ki : ι × n) (j : q) :
    tildeMatrix K_fam ki j = K_fam ki.1 ki.2 j := by rfl

/-- Extracting the `k`-th `n × q` slice of `tildeMatrix K_fam` recovers `K_fam k`. -/
theorem of_tildeMatrix_apply {R ι n q : Type*} (K_fam : ι → Matrix n q R) (k : ι) :
    Matrix.of (fun i j ↦ tildeMatrix K_fam (k, i) j) = K_fam k := by
  ext i j; rfl

@[simp]
theorem tildeMatrix_inj {R ι n q : Type*} {K₁ K₂ : ι → Matrix n q R} :
    tildeMatrix K₁ = tildeMatrix K₂ ↔ K₁ = K₂ := by
  constructor
  · intro h
    ext k i j
    exact congr_fun₂ h (k, i) j
  · rintro rfl; rfl

/-- Left multiplication of `tildeMatrix K_fam` by `M ⊗ₖ 1` forms linear combinations of the blocks
`K_fam l` with coefficients `M k l`. -/
theorem kronecker_one_mul_tildeMatrix {R ι ι' n q : Type*} [Semiring R] [Fintype ι] [Fintype n]
    [DecidableEq n] (M : Matrix ι' ι R) (K_fam : ι → Matrix n q R) :
    (M ⊗ₖ (1 : Matrix n n R)) * tildeMatrix K_fam =
      tildeMatrix (fun k ↦ ∑ l : ι, M k l • K_fam l) := by
  ext ⟨k, i⟩ j
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Matrix.sum_apply, smul_eq_mul]

/-- Definitional expansion of `hatMatrix`. -/
theorem hatMatrix_def {R ι n q : Type*} [Star R] (K_fam : ι → Matrix n q R) :
    hatMatrix K_fam = Matrix.of fun l ji ↦ star (K_fam l ji.2 ji.1) := by rfl

@[simp, grind =]
theorem hatMatrix_apply {R ι n q : Type*} [Star R] (K_fam : ι → Matrix n q R)
    (l : ι) (ji : q × n) : hatMatrix K_fam l ji = star (K_fam l ji.2 ji.1) := by rfl

@[simp, grind =]
theorem row_hatMatrix {R ι n q : Type*} [Star R] (K_fam : ι → Matrix n q R) (l : ι) :
    (hatMatrix K_fam).row l = ((K_fam l).map star).vec := by
  ext ⟨j, i⟩; rfl

@[simp, grind =]
theorem col_conjTranspose_hatMatrix {R ι n q : Type*} [InvolutiveStar R]
    (K_fam : ι → Matrix n q R) (l : ι) :
    (hatMatrix K_fam)ᴴ.col l = (K_fam l).vec := by
  ext ⟨j, i⟩; simp [vec]

@[simp]
theorem hatMatrix_inj {R ι n q : Type*} [InvolutiveStar R] {K₁ K₂ : ι → Matrix n q R} :
    hatMatrix K₁ = hatMatrix K₂ ↔ K₁ = K₂ := by
  constructor
  · intro h
    ext l i j
    exact star_injective (congr_fun₂ h l (j, i))
  · rintro rfl; rfl

/-- Left multiplication of `hatMatrix K_fam` by `M.map star` produces `hatMatrix` of the linear
combinations `fun k ↦ ∑ l, M k l • K_fam l`. -/
theorem map_star_mul_hatMatrix_eq_hatMatrix {R ι ι' n q : Type*} [CommSemiring R] [StarRing R]
    [Fintype ι] (M : Matrix ι' ι R) (K_fam : ι → Matrix n q R) :
    M.map star * hatMatrix K_fam = hatMatrix (fun k ↦ ∑ l : ι, M k l • K_fam l) := by
  ext k ⟨j, i⟩
  simp [Matrix.mul_apply, Matrix.sum_apply, smul_eq_mul]

/-- Matricization of any Hill operator `hillMap A H` as the Kronecker sum
`∑ k, ∑ l, H k l • ((A k).map star ⊗ₖ A l)`. -/
theorem matricization_hillMap {R q n ι : Type*} [CommSemiring R] [StarRing R]
    [Fintype q] [DecidableEq q] [Fintype ι]
    (A : ι → Matrix n q R) (H : Matrix ι ι R) :
    matricization (hillMap A H) = ∑ k : ι, ∑ l : ι, H k l • ((A k).map star ⊗ₖ A l) := by
  symm
  rw [eq_matricization_iff_mulVec_vec]
  intro V
  simp only [hillMap_apply, sum_mulVec, smul_mulVec, kronecker_mulVec_vec, vec_sum, vec_smul]
  rfl

/-- Choi matrix of any Hill operator `hillMap A H` as the sum of rank-one outer products
`∑ k, ∑ l, H k l • vecMulVec (A l).vec ((A k).map star).vec`. -/
theorem choiMatrix_hillMap {R q n ι : Type*} [CommSemiring R] [StarRing R]
    [Fintype q] [DecidableEq q] [Fintype ι]
    (A : ι → Matrix n q R) (H : Matrix ι ι R) :
    choiMatrix (hillMap A H) =
      ∑ k : ι, ∑ l : ι, H k l • vecMulVec (A l).vec ((A k).map star).vec := by
  rw [choiMatrix_eq_matrixReorder_matricization, matricization_hillMap, matrixReorder_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [matrixReorder_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [matrixReorder_smul, matrixReorder_kronecker]

/-- Factorization `choiMatrix (hillMap A H) = (hatMatrix A)ᴴ * Hᵀ * hatMatrix A` for any family `A`
and coefficient matrix `H`. -/
theorem choiMatrix_hillMap_eq_mul {R q n ι : Type*} [CommSemiring R] [StarRing R]
    [Fintype q] [DecidableEq q] [Fintype ι]
    (A : ι → Matrix n q R) (H : Matrix ι ι R) :
    choiMatrix (hillMap A H) = (hatMatrix A)ᴴ * Hᵀ * hatMatrix A := by
  rw [choiMatrix_hillMap]
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, vec, map_apply, smul_eq_mul,
    Matrix.mul_apply, conjTranspose_apply, hatMatrix_apply, star_star, transpose_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Definitional expansion of `IsHillRep`. -/
theorem isHillRep_def {R q n ι : Type*} [CommSemiring R] [StarRing R] [Fintype q] [Fintype ι]
    (cL : Matrix q q R →ₗ[R] Matrix n n R) (A : ι → Matrix n q R) (H : Matrix ι ι R) :
    IsHillRep cL A H ↔ cL = hillMap A H := by rfl

@[simp, grind =]
theorem isHillRep_iff {R q n ι : Type*} [CommSemiring R] [StarRing R] [Fintype q] [Fintype ι]
    (cL : Matrix q q R →ₗ[R] Matrix n n R) (A : ι → Matrix n q R) (H : Matrix ι ι R) :
    IsHillRep cL A H ↔ ∀ V : Matrix q q R, cL V = ∑ k : ι, ∑ l : ι, H k l • (A l * V * (A k)ᴴ) :=
  LinearMap.ext_iff

/-- Definitional expansion of `IsMinimalHillRep`. -/
theorem isMinimalHillRep_def {R q n : Type*} {m : ℕ} [CommSemiring R] [StarRing R] [Fintype q]
    (cL : Matrix q q R →ₗ[R] Matrix n n R) (A : Fin m → Matrix n q R)
    (H : Matrix (Fin m) (Fin m) R) :
    IsMinimalHillRep cL A H ↔
      IsHillRep cL A H ∧
        ∀ r : ℕ, (∃ (A' : Fin r → Matrix n q R) (H' : Matrix (Fin r) (Fin r) R),
          IsHillRep cL A' H') → m ≤ r := by rfl

end HillMapAndStackingAPI

/-! ### 2. Matricization block span and Choi rank -/

/-- The `R`-submodule of `Matrix n q R` spanned by all `(i, j)`-blocks
`kroneckerBlock (matricization cL) i j` (`i : n`, `j : q`) of the matricization of `cL`. -/
def matricizationBlockSpan {R q n : Type*} [Semiring R] [DecidableEq q]
    (cL : Matrix q q R →ₗ[R] Matrix n n R) : Submodule R (Matrix n q R) :=
  Submodule.span R {M | ∃ (i : n) (j : q), kroneckerBlock (matricization cL) i j = M}

section MatricizationBlockSpan

/-- Definitional expansion of `matricizationBlockSpan`. -/
theorem matricizationBlockSpan_def {R q n : Type*} [Semiring R] [DecidableEq q]
    (cL : Matrix q q R →ₗ[R] Matrix n n R) :
    matricizationBlockSpan cL =
      Submodule.span R {M | ∃ (i : n) (j : q), kroneckerBlock (matricization cL) i j = M} := by
  rfl

/-- Every `(i, j)`-block of `matricization cL` lies in `matricizationBlockSpan cL`. -/
theorem kroneckerBlock_matricization_mem_matricizationBlockSpan {R q n : Type*} [Semiring R]
    [DecidableEq q] (cL : Matrix q q R →ₗ[R] Matrix n n R) (i : n) (j : q) :
    kroneckerBlock (matricization cL) i j ∈ matricizationBlockSpan cL :=
  Submodule.subset_span ⟨i, j, rfl⟩

@[simp, grind =]
theorem matricizationBlockSpan_le_iff {R q n : Type*} [Semiring R] [DecidableEq q]
    (cL : Matrix q q R →ₗ[R] Matrix n n R) (S : Submodule R (Matrix n q R)) :
    matricizationBlockSpan cL ≤ S ↔
      ∀ (i : n) (j : q), kroneckerBlock (matricization cL) i j ∈ S := by
  rw [matricizationBlockSpan_def, Submodule.span_le]
  constructor
  · intro h i j
    exact h ⟨i, j, rfl⟩
  · rintro h _ ⟨i, j, rfl⟩
    exact h i j

/-- Over a field, the rank of the Choi matrix `choiMatrix cL` equals the dimension of
`matricizationBlockSpan cL`. -/
theorem rank_choiMatrix_eq_finrank_matricizationBlockSpan {K q n : Type*} [Field K]
    [Fintype q] [Fintype n] [DecidableEq q] (cL : Matrix q q K →ₗ[K] Matrix n n K) :
    (choiMatrix cL).rank = Module.finrank K (matricizationBlockSpan cL) := by
  have hmap : Submodule.map (vecLinearEquiv K n q).toLinearMap (matricizationBlockSpan cL) =
      LinearMap.range (choiMatrix cL).mulVecLin := by
    rw [matricizationBlockSpan_def, Submodule.map_span, range_mulVecLin,
      choiMatrix_eq_matrixReorder_matricization]
    congr 1
    ext v
    simp only [Set.mem_image, Set.mem_range, Prod.exists]
    constructor
    · rintro ⟨_, ⟨i, j, rfl⟩, rfl⟩
      exact ⟨j, i, by simp [coe_vecLinearEquiv]⟩
    · rintro ⟨j, i, rfl⟩
      exact ⟨kroneckerBlock (matricization cL) i j, ⟨i, j, rfl⟩, by simp [coe_vecLinearEquiv]⟩
  rw [Matrix.rank, ← hmap, LinearEquiv.finrank_map_eq]

/-- Any family `L_fam : ι → Matrix n q K` of cardinality `(choiMatrix cL).rank` spanning
`matricizationBlockSpan cL` is linearly independent. -/
theorem linearIndependent_of_span_eq_matricizationBlockSpan {K q n ι : Type*} [Field K]
    [Fintype q] [Fintype n] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam : ι → Matrix n q K}
    (hcard : Fintype.card ι = (choiMatrix cL).rank)
    (hspan : Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL) :
    LinearIndependent K L_fam := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hspan,
    ← rank_choiMatrix_eq_finrank_matricizationBlockSpan, hcard]

/-- Conversely, any linearly independent family `L_fam : ι → Matrix n q K` spanning
`matricizationBlockSpan cL` has cardinality `(choiMatrix cL).rank`. -/
theorem card_eq_rank_choiMatrix_of_linearIndependent_of_span_eq {K q n ι : Type*} [Field K]
    [Fintype q] [Fintype n] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam : ι → Matrix n q K}
    (hli : LinearIndependent K L_fam)
    (hspan : Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL) :
    Fintype.card ι = (choiMatrix cL).rank := by
  rw [rank_choiMatrix_eq_finrank_matricizationBlockSpan, ← hspan, finrank_span_eq_card hli]

/-- If `L_fam : ι → Matrix n q K` is linearly independent inside `matricizationBlockSpan cL` with
`Fintype.card ι = (choiMatrix cL).rank`, then `L_fam` spans `matricizationBlockSpan cL`. -/
theorem span_eq_matricizationBlockSpan_of_linearIndependent_of_card_eq {K q n ι : Type*} [Field K]
    [Fintype q] [Fintype n] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam : ι → Matrix n q K}
    (hli : LinearIndependent K L_fam)
    (hle : Submodule.span K (Set.range L_fam) ≤ matricizationBlockSpan cL)
    (hcard : Fintype.card ι = (choiMatrix cL).rank) :
    Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL := by
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [finrank_span_eq_card hli, hcard, rank_choiMatrix_eq_finrank_matricizationBlockSpan]

/-- Existence of a `Fin (choiMatrix cL).rank`-indexed basis of `matricizationBlockSpan cL`. -/
theorem exists_fin_span_eq_matricizationBlockSpan {K q n : Type*} [Field K]
    [Fintype q] [Fintype n] [DecidableEq q] (cL : Matrix q q K →ₗ[K] Matrix n n K) :
    ∃ L_fam : Fin (choiMatrix cL).rank → Matrix n q K,
      LinearIndependent K L_fam ∧
        Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL := by
  let b := (Module.finBasis K (matricizationBlockSpan cL)).reindex
    (finCongr (rank_choiMatrix_eq_finrank_matricizationBlockSpan cL).symm)
  refine ⟨fun k ↦ (b k : Matrix n q K), ?_, ?_⟩
  · exact b.linearIndependent.map' (matricizationBlockSpan cL).subtype (Submodule.ker_subtype _)
  · have htop : Submodule.span K (Set.range b) = ⊤ := b.span_eq
    have hmap := congr_arg (Submodule.map (matricizationBlockSpan cL).subtype) htop
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at hmap
    exact hmap

end MatricizationBlockSpan

/-! ### 3. Hadamard-trace Gram matrix, Frobenius bridge, and canonical `A_k`, `B_k`, `ℍ` -/

/-- The `ι × ι'` Hadamard-trace matrix whose `(k, l)`-entry is
`star 1 ᵥ* (M k ⊙ (N l).map star) ⬝ᵥ 1`. -/
def traceInnerMatrix {R ι ι' n q : Type*} [Semiring R] [StarRing R] [Fintype n] [Fintype q]
    (M : ι → Matrix n q R) (N : ι' → Matrix n q R) : Matrix ι ι' R :=
  Matrix.of fun k l ↦ star (1 : n → R) ᵥ* (M k ⊙ (N l).map star) ⬝ᵥ (1 : q → R)

/-- Relational predicate for dual matrices `A : ι → Matrix n q R` expanding every `(i, j)`-block of
`matricization cL` as `∑ k, star (A k i j) • L_fam k`. -/
def IsDualBlockFamily {R q n ι : Type*} [Semiring R] [Star R] [DecidableEq q] [Fintype ι]
    (cL : Matrix q q R →ₗ[R] Matrix n n R) (L_fam A : ι → Matrix n q R) : Prop :=
  ∀ (i : n) (j : q), kroneckerBlock (matricization cL) i j = ∑ k : ι, star (A k i j) • L_fam k

/-- Relational predicate for block-expansion coefficient matrices `B : ι → Matrix n q R` expressing
each `L_fam k` as `∑ i, ∑ j, B k i j • kroneckerBlock (matricization cL) i j`. -/
def IsBlockCoeffFamily {R q n ι : Type*} [Semiring R] [Fintype n] [Fintype q] [DecidableEq q]
    (cL : Matrix q q R →ₗ[R] Matrix n n R) (L_fam B : ι → Matrix n q R) : Prop :=
  ∀ k : ι, L_fam k = ∑ i : n, ∑ j : q, B k i j • kroneckerBlock (matricization cL) i j

/-- Canonical dual matrix family `A : ι → Matrix n q R` satisfying `IsDualBlockFamily cL L_fam A`
whenever one exists, and `0` otherwise. -/
noncomputable def dualBlockMatrix {R q n ι : Type*} [Semiring R] [Star R] [DecidableEq q]
    [Fintype ι] (cL : Matrix q q R →ₗ[R] Matrix n n R) (L_fam : ι → Matrix n q R) :
    ι → Matrix n q R :=
  @dite _ (∃ A, IsDualBlockFamily cL L_fam A) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Canonical block-expansion coefficient family `B : ι → Matrix n q R` satisfying
`IsBlockCoeffFamily cL L_fam B` whenever one exists, and `0` otherwise. -/
noncomputable def blockCoeffMatrix {R q n ι : Type*} [Semiring R] [Fintype n] [Fintype q]
    [DecidableEq q] (cL : Matrix q q R →ₗ[R] Matrix n n R) (L_fam : ι → Matrix n q R) :
    ι → Matrix n q R :=
  @dite _ (∃ B, IsBlockCoeffFamily cL L_fam B) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

/-- The Hill matrix `\mathbb{H}(\mathcal{L}; L_1, \dots, L_m)` associated with `cL` and `L_fam`,
defined as `traceInnerMatrix (blockCoeffMatrix cL L_fam) L_fam`. -/
noncomputable def hillMatrix {R q n ι : Type*} [Semiring R] [StarRing R] [Fintype n] [Fintype q]
    [DecidableEq q] (cL : Matrix q q R →ₗ[R] Matrix n n R) (L_fam : ι → Matrix n q R) :
    Matrix ι ι R :=
  traceInnerMatrix (blockCoeffMatrix cL L_fam) L_fam

section TraceInnerAndCanonicalAPI

/-- Definitional expansion of `traceInnerMatrix`. -/
theorem traceInnerMatrix_def {R ι ι' n q : Type*} [Semiring R] [StarRing R] [Fintype n] [Fintype q]
    (M : ι → Matrix n q R) (N : ι' → Matrix n q R) :
    traceInnerMatrix M N =
      Matrix.of fun k l ↦ star (1 : n → R) ᵥ* (M k ⊙ (N l).map star) ⬝ᵥ (1 : q → R) := by rfl

@[simp, grind =]
theorem traceInnerMatrix_apply {R ι ι' n q : Type*} [Semiring R] [StarRing R]
    [Fintype n] [Fintype q] (M : ι → Matrix n q R) (N : ι' → Matrix n q R) (k : ι) (l : ι') :
    traceInnerMatrix M N k l =
      star (1 : n → R) ᵥ* (M k ⊙ (N l).map star) ⬝ᵥ (1 : q → R) := by rfl

/-- Entrywise expansion of `traceInnerMatrix M N k l` as `∑ i, ∑ j, M k i j * star (N l i j)`. -/
theorem traceInnerMatrix_apply_eq_sum {R ι ι' n q : Type*} [Semiring R] [StarRing R]
    [Fintype n] [Fintype q] (M : ι → Matrix n q R) (N : ι' → Matrix n q R) (k : ι) (l : ι') :
    traceInnerMatrix M N k l = ∑ i : n, ∑ j : q, M k i j * star (N l i j) := by
  rw [traceInnerMatrix_apply, ← trace_mul_conjTranspose_eq_star_one_vecMul_hadamard]
  simp [trace, diag, Matrix.mul_apply]

/-- Each entry `traceInnerMatrix M N k l` equals the matrix trace `(M k * (N l)ᴴ).trace`. -/
theorem traceInnerMatrix_apply_eq_trace {R ι ι' n q : Type*} [Semiring R] [StarRing R]
    [Fintype n] [Fintype q] (M : ι → Matrix n q R) (N : ι' → Matrix n q R) (k : ι) (l : ι') :
    traceInnerMatrix M N k l = (M k * (N l)ᴴ).trace :=
  (trace_mul_conjTranspose_eq_star_one_vecMul_hadamard (M k) (N l)).symm

section FrobeniusBridge
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-- Over `𝕜` (`[RCLike 𝕜]`), `traceInnerMatrix M N k l` equals `(M k * (N l)ᴴ).trace`,
`((N l)ᴴ * M k).trace`, and the Frobenius inner product `⟪N l, M k⟫_𝕜` (note that `⟪·, ·⟫_𝕜` is
conjugate-linear in its first argument and linear in its second). -/
theorem traceInnerMatrix_apply_eq_frobenius_inner {𝕜 ι ι' n q : Type*} [RCLike 𝕜]
    [Fintype n] [Fintype q] (M : ι → Matrix n q 𝕜) (N : ι' → Matrix n q 𝕜) (k : ι) (l : ι') :
    traceInnerMatrix M N k l = ⟪N l, M k⟫_𝕜 ∧
      (M k * (N l)ᴴ).trace = ((N l)ᴴ * M k).trace ∧
      ((N l)ᴴ * M k).trace = ⟪N l, M k⟫_𝕜 := by
  have htr : (M k * (N l)ᴴ).trace = ((N l)ᴴ * M k).trace := trace_mul_comm (M k) (N l)ᴴ
  have hfr : ((N l)ᴴ * M k).trace = ⟪N l, M k⟫_𝕜 :=
    (frobenius_inner_eq_trace_conjTranspose_mul (N l) (M k)).symm
  exact ⟨(traceInnerMatrix_apply_eq_trace M N k l).trans (htr.trans hfr), htr, hfr⟩

end FrobeniusBridge

/-- Definitional expansion of `IsDualBlockFamily`. -/
theorem isDualBlockFamily_def {R q n ι : Type*} [Semiring R] [Star R] [DecidableEq q] [Fintype ι]
    (cL : Matrix q q R →ₗ[R] Matrix n n R) (L_fam A : ι → Matrix n q R) :
    IsDualBlockFamily cL L_fam A ↔
      ∀ (i : n) (j : q),
        kroneckerBlock (matricization cL) i j = ∑ k : ι, star (A k i j) • L_fam k := by rfl

@[simp, grind =]
theorem isDualBlockFamily_iff {R q n ι : Type*} [Semiring R] [Star R] [DecidableEq q] [Fintype ι]
    (cL : Matrix q q R →ₗ[R] Matrix n n R) (L_fam A : ι → Matrix n q R) :
    IsDualBlockFamily cL L_fam A ↔
      ∀ (i : n) (j : q),
        kroneckerBlock (matricization cL) i j = ∑ k : ι, star (A k i j) • L_fam k := by rfl

/-- Definitional expansion of `IsBlockCoeffFamily`. -/
theorem isBlockCoeffFamily_def {R q n ι : Type*} [Semiring R] [Fintype n] [Fintype q]
    [DecidableEq q] (cL : Matrix q q R →ₗ[R] Matrix n n R) (L_fam B : ι → Matrix n q R) :
    IsBlockCoeffFamily cL L_fam B ↔
      ∀ k : ι, L_fam k = ∑ i : n, ∑ j : q, B k i j • kroneckerBlock (matricization cL) i j := by rfl

@[simp, grind =]
theorem isBlockCoeffFamily_iff {R q n ι : Type*} [Semiring R] [Fintype n] [Fintype q]
    [DecidableEq q] (cL : Matrix q q R →ₗ[R] Matrix n n R) (L_fam B : ι → Matrix n q R) :
    IsBlockCoeffFamily cL L_fam B ↔
      ∀ k : ι, L_fam k = ∑ i : n, ∑ j : q, B k i j • kroneckerBlock (matricization cL) i j := by rfl

/-- Kronecker expansion equivalence `IsDualBlockFamily cL L_fam A ↔
matricization cL = ∑ k, (A k).map star ⊗ₖ L_fam k`. -/
theorem matricization_eq_sum_map_star_kronecker {R q n ι : Type*} [Semiring R] [Star R]
    [DecidableEq q] [Fintype ι]
    (cL : Matrix q q R →ₗ[R] Matrix n n R) (L_fam A : ι → Matrix n q R) :
    IsDualBlockFamily cL L_fam A ↔ matricization cL = ∑ k : ι, (A k).map star ⊗ₖ L_fam k := by
  rw [← kroneckerBlock_inj, isDualBlockFamily_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [kroneckerBlock_sum]
  simp [kroneckerBlock_kronecker]

/-- Hadamard block-compression representation
`L_fam k = (1_n ⊗ I_n)ᴴ * ((B k ⊗ₖ Matrix.of 1) ⊙ matricization cL) * (1_q ⊗ I_q)` for any
`B` satisfying `IsBlockCoeffFamily cL L_fam B`. -/
theorem eq_conjTranspose_oneVecKroneckerId_mul_hadamard_matricization
    {R q n ι : Type*} [Semiring R] [StarRing R] [Fintype n] [Fintype q]
    [DecidableEq n] [DecidableEq q]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} {L_fam B : ι → Matrix n q R}
    (hB : IsBlockCoeffFamily cL L_fam B) (k : ι) :
    L_fam k =
      (oneVecKroneckerId R n n)ᴴ * ((B k ⊗ₖ Matrix.of (1 : n → q → R)) ⊙ matricization cL) *
        oneVecKroneckerId R q q := by
  rw [conjTranspose_oneVecKroneckerId_mul_hadamard_mul_oneVecKroneckerId, ← hB k]

private lemma isDualBlockFamily_dualBlockMatrix_of_exists {R q n ι : Type*} [Semiring R] [Star R]
    [DecidableEq q] [Fintype ι] {cL : Matrix q q R →ₗ[R] Matrix n n R} {L_fam : ι → Matrix n q R}
    (hex : ∃ A, IsDualBlockFamily cL L_fam A) :
    IsDualBlockFamily cL L_fam (dualBlockMatrix cL L_fam) := by
  simp only [dualBlockMatrix, hex, ↓reduceDIte]
  exact hex.choose_spec

/-- Whenever `matricizationBlockSpan cL ≤ Submodule.span R (Set.range L_fam)`, the canonical family
`dualBlockMatrix cL L_fam` satisfies `IsDualBlockFamily cL L_fam (dualBlockMatrix cL L_fam)`. -/
theorem isDualBlockFamily_dualBlockMatrix {R q n ι : Type*} [Semiring R] [InvolutiveStar R]
    [DecidableEq q] [Fintype ι] {cL : Matrix q q R →ₗ[R] Matrix n n R} {L_fam : ι → Matrix n q R}
    (hspan : matricizationBlockSpan cL ≤ Submodule.span R (Set.range L_fam)) :
    IsDualBlockFamily cL L_fam (dualBlockMatrix cL L_fam) := by
  apply isDualBlockFamily_dualBlockMatrix_of_exists
  have hmem : ∀ (i : n) (j : q), ∃ α : ι → R,
      ∑ k : ι, α k • L_fam k = kroneckerBlock (matricization cL) i j := fun i j ↦ by
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (hspan (kroneckerBlock_matricization_mem_matricizationBlockSpan cL i j))
    refine ⟨c, ?_⟩
    rw [← hc, Finsupp.sum_fintype]
    intro
    exact zero_smul R _
  choose α hα using hmem
  refine ⟨fun k ↦ Matrix.of fun i j ↦ star (α i j k), fun i j ↦ ?_⟩
  simpa [star_star] using (hα i j).symm

/-- When `L_fam` is linearly independent, `dualBlockMatrix cL L_fam` is the unique family `A`
satisfying `IsDualBlockFamily cL L_fam A`. -/
theorem eq_dualBlockMatrix_of_isDualBlockFamily {R q n ι : Type*} [Ring R] [InvolutiveStar R]
    [DecidableEq q] [Fintype ι] {cL : Matrix q q R →ₗ[R] Matrix n n R} {L_fam A : ι → Matrix n q R}
    (hli : LinearIndependent R L_fam) (hA : IsDualBlockFamily cL L_fam A) :
    A = dualBlockMatrix cL L_fam := by
  have hA₀ := isDualBlockFamily_dualBlockMatrix_of_exists ⟨A, hA⟩
  ext k i j
  apply star_injective
  have heq : ∑ l : ι, star (A l i j) • L_fam l =
      ∑ l : ι, star (dualBlockMatrix cL L_fam l i j) • L_fam l :=
    (hA i j).symm.trans (hA₀ i j)
  exact Fintype.linearIndependent_iff.mp hli
    (fun l ↦ star (A l i j) - star (dualBlockMatrix cL L_fam l i j))
    (by simp_rw [sub_smul, Finset.sum_sub_distrib, heq, sub_self]) k |> sub_eq_zero.mp

/-- Whenever `Submodule.span R (Set.range L_fam) ≤ matricizationBlockSpan cL`, the canonical family
`blockCoeffMatrix cL L_fam` satisfies `IsBlockCoeffFamily cL L_fam (blockCoeffMatrix cL L_fam)`. -/
theorem isBlockCoeffFamily_blockCoeffMatrix {R q n ι : Type*} [Semiring R] [Fintype n] [Fintype q]
    [DecidableEq q] {cL : Matrix q q R →ₗ[R] Matrix n n R} {L_fam : ι → Matrix n q R}
    (hspan : Submodule.span R (Set.range L_fam) ≤ matricizationBlockSpan cL) :
    IsBlockCoeffFamily cL L_fam (blockCoeffMatrix cL L_fam) := by
  have hset : {M | ∃ (i : n) (j : q), kroneckerBlock (matricization cL) i j = M} =
      Set.range (fun p : n × q ↦ kroneckerBlock (matricization cL) p.1 p.2) := by
    ext M; simp [Prod.exists]
  have hmem : ∀ k : ι, ∃ β : n × q → R,
      ∑ p : n × q, β p • kroneckerBlock (matricization cL) p.1 p.2 = L_fam k := fun k ↦ by
    have hk : L_fam k ∈ matricizationBlockSpan cL :=
      hspan (Submodule.subset_span ⟨k, rfl⟩)
    rw [matricizationBlockSpan_def, hset] at hk
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hk
    refine ⟨c, ?_⟩
    rw [← hc, Finsupp.sum_fintype]
    intro
    exact zero_smul R _
  choose β hβ using hmem
  have hex : ∃ B, IsBlockCoeffFamily cL L_fam B := by
    refine ⟨fun k ↦ Matrix.of fun i j ↦ β k (i, j), fun k ↦ ?_⟩
    simpa [Fintype.sum_prod_type] using (hβ k).symm
  simp only [blockCoeffMatrix, hex, ↓reduceDIte]
  exact hex.choose_spec

/-- Definitional expansion of `hillMatrix`. -/
theorem hillMatrix_def {R q n ι : Type*} [Semiring R] [StarRing R] [Fintype n] [Fintype q]
    [DecidableEq q] (cL : Matrix q q R →ₗ[R] Matrix n n R) (L_fam : ι → Matrix n q R) :
    hillMatrix cL L_fam = traceInnerMatrix (blockCoeffMatrix cL L_fam) L_fam := by rfl

@[simp, grind =]
theorem hillMatrix_apply {R q n ι : Type*} [Semiring R] [StarRing R] [Fintype n] [Fintype q]
    [DecidableEq q] (cL : Matrix q q R →ₗ[R] Matrix n n R) (L_fam : ι → Matrix n q R)
    (k l : ι) :
    hillMatrix cL L_fam k l = traceInnerMatrix (blockCoeffMatrix cL L_fam) L_fam k l := by rfl

end TraceInnerAndCanonicalAPI

/-! ### 4. Biorthogonality, `*`-linearity characterization, span invariance, and `hatMatrix` rank -/

section BiorthogonalityAndStarChar

private lemma sum_comm_3 {α β γ M : Type*} [AddCommMonoid M] [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → M) :
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c) = ∑ c : γ, ∑ a : α, ∑ b : β, f a b c := by
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm]
  exact Finset.sum_comm

private lemma blockCoeff_sum_dual {R q n ι : Type*} [CommSemiring R] [StarRing R]
    [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} {L_fam M N : ι → Matrix n q R}
    {B : ι → Matrix n q R} (hB : IsBlockCoeffFamily cL L_fam B)
    (hMN : ∀ (i : n) (j : q), kroneckerBlock (matricization cL) i j =
      ∑ l : ι, star (N l i j) • M l) (k : ι) :
    L_fam k = ∑ l : ι, traceInnerMatrix B N k l • M l := by
  ext a b
  calc
    L_fam k a b
      = ∑ i : n, ∑ j : q, ∑ l : ι, B k i j * (star (N l i j) * M l a b) := by
          rw [hB k]
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hMN i j]
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    _ = ∑ l : ι, ∑ i : n, ∑ j : q, B k i j * (star (N l i j) * M l a b) := sum_comm_3 _
    _ = (∑ l : ι, traceInnerMatrix B N k l • M l) a b := by
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            traceInnerMatrix_apply_eq_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ by ring

/-- Entrywise biorthogonality of `B` and `A` (valid without `*`-linearity):
`traceInnerMatrix B A k k = 1` and `traceInnerMatrix B A k l = 0` for `l ≠ k`. -/
theorem traceInnerMatrix_apply_of_isBlockCoeff_isDualBlock {R q n ι : Type*} [CommRing R]
    [StarRing R] [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} {L_fam A B : ι → Matrix n q R}
    (hli : LinearIndependent R L_fam) (hA : IsDualBlockFamily cL L_fam A)
    (hB : IsBlockCoeffFamily cL L_fam B) :
    (∀ k : ι, traceInnerMatrix B A k k = 1) ∧
      ∀ k l : ι, l ≠ k → traceInnerMatrix B A k l = 0 := by
  classical
  have hrel : ∀ k l : ι, traceInnerMatrix B A k l = if l = k then 1 else 0 := fun k l ↦ by
    have hk := blockCoeff_sum_dual hB hA k
    have hk' : L_fam k = ∑ r : ι, (if r = k then (1 : R) else 0) • L_fam r := by simp
    have hdiff : ∑ r : ι, (traceInnerMatrix B A k r - if r = k then 1 else 0) • L_fam r = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← hk, ← hk', sub_self]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hdiff l)
  exact ⟨fun k ↦ by rw [hrel k k]; simp, fun k l hne ↦ by rw [hrel k l]; simp [hne]⟩

/-- Matrix form `traceInnerMatrix B A = 1` of the `(B, A)` biorthogonality identity. -/
theorem traceInnerMatrix_eq_one_of_isBlockCoeff_isDualBlock {R q n ι : Type*} [CommRing R]
    [StarRing R] [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι] [DecidableEq ι]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} {L_fam A B : ι → Matrix n q R}
    (hli : LinearIndependent R L_fam) (hA : IsDualBlockFamily cL L_fam A)
    (hB : IsBlockCoeffFamily cL L_fam B) :
    traceInnerMatrix B A = 1 := by
  obtain ⟨hdiag, hoff⟩ := traceInnerMatrix_apply_of_isBlockCoeff_isDualBlock hli hA hB
  ext k l
  obtain rfl | hne := eq_or_ne l k
  · rw [hdiag l, Matrix.one_apply_eq]
  · rw [hoff k l hne, Matrix.one_apply_ne hne.symm]

/-- Linear independence of the dual family `A` (valid without `*`-linearity). -/
theorem linearIndependent_of_isDualBlockFamily {R q n ι : Type*} [CommRing R] [StarRing R]
    [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} {L_fam A B : ι → Matrix n q R}
    (hli : LinearIndependent R L_fam) (hA : IsDualBlockFamily cL L_fam A)
    (hB : IsBlockCoeffFamily cL L_fam B) :
    LinearIndependent R A := by
  classical
  have hBA := traceInnerMatrix_eq_one_of_isBlockCoeff_isDualBlock hli hA hB
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  apply star_injective
  rw [star_zero]
  have hsum : ∑ l : ι, traceInnerMatrix B A k l * star (c l) = 0 := by
    calc
      ∑ l : ι, traceInnerMatrix B A k l * star (c l)
        = ∑ i : n, ∑ j : q, B k i j * star ((∑ l : ι, c l • A l) i j) := by
            simp_rw [traceInnerMatrix_apply_eq_sum, Finset.sum_mul, Matrix.sum_apply,
              Matrix.smul_apply, smul_eq_mul, star_sum, star_mul, Finset.mul_sum]
            exact (sum_comm_3 _).symm.trans (Finset.sum_congr rfl fun i _ ↦
              Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring)
      _ = 0 := by rw [hc]; simp
  rw [hBA] at hsum
  simpa [Matrix.one_apply] using hsum

private lemma star_one_vecMul_hadamard_dotProduct_one {R n q : Type*} [Semiring R] [StarRing R]
    [Fintype n] [Fintype q] (X Y : Matrix n q R) :
    star (1 : n → R) ᵥ* (X ⊙ Y) ⬝ᵥ (1 : q → R) = ∑ i : n, ∑ j : q, X i j * Y i j := by
  simp only [dotProduct, vecMul, hadamard_apply, star_one, Pi.one_apply, one_mul, mul_one]
  exact Finset.sum_comm

private lemma selfAdj_of_sum_eq {R q n ι : Type*} [CommRing R] [StarRing R]
    [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} {L_fam A B : ι → Matrix n q R}
    (hli : LinearIndependent R L_fam) (hA : IsDualBlockFamily cL L_fam A)
    (hB : IsBlockCoeffFamily cL L_fam B)
    (hiii : ∀ k : ι, L_fam k = ∑ l : ι, traceInnerMatrix B L_fam k l • A l) (k l : ι) :
    star (1 : n → R) ᵥ* (B k ⊙ (L_fam l).map star) ⬝ᵥ (1 : q → R) =
      star (1 : n → R) ᵥ* ((B l).map star ⊙ L_fam k) ⬝ᵥ (1 : q → R) := by
  classical
  have hBA := traceInnerMatrix_eq_one_of_isBlockCoeff_isDualBlock hli hA hB
  symm
  calc
    star (1 : n → R) ᵥ* ((B l).map star ⊙ L_fam k) ⬝ᵥ (1 : q → R)
      = ∑ i : n, ∑ j : q, ∑ r : ι, star (B l i j) * (traceInnerMatrix B L_fam k r * A r i j) := by
          rw [star_one_vecMul_hadamard_dotProduct_one, hiii k]
          simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    _ = ∑ r : ι, ∑ i : n, ∑ j : q, star (B l i j) * (traceInnerMatrix B L_fam k r * A r i j) :=
          sum_comm_3 _
    _ = ∑ r : ι, star (traceInnerMatrix B A l r) * traceInnerMatrix B L_fam k r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [traceInnerMatrix_apply_eq_sum B A l r, star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [star_mul, star_star]
          ring
    _ = traceInnerMatrix B L_fam k l := by
          rw [hBA]
          simp only [Matrix.one_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul,
            zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    _ = star (1 : n → R) ᵥ* (B k ⊙ (L_fam l).map star) ⬝ᵥ (1 : q → R) := rfl

/-- Three-way characterization of `*`-linearity in terms of `L_fam`, `A`, and `B`:
1. `IsStarLinearMatrixMap cL`;
2. `matricization cL = ∑ k, (L_fam k).map star ⊗ₖ A k`;
3. `∀ k, L_fam k = ∑ l, traceInnerMatrix B L_fam k l • A l`. -/
theorem isStarLinearMatrixMap_char_tfae {R q n ι : Type*} [CommRing R] [StarRing R]
    [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} {L_fam A B : ι → Matrix n q R}
    (hli : LinearIndependent R L_fam) (hA : IsDualBlockFamily cL L_fam A)
    (hB : IsBlockCoeffFamily cL L_fam B) :
    [IsStarLinearMatrixMap cL,
      matricization cL = ∑ k : ι, (L_fam k).map star ⊗ₖ A k,
      ∀ k : ι, L_fam k = ∑ l : ι, traceInnerMatrix B L_fam k l • A l].TFAE := by
  classical
  have hL : matricization cL = ∑ k : ι, (A k).map star ⊗ₖ L_fam k :=
    (matricization_eq_sum_map_star_kronecker cL L_fam A).mp hA
  tfae_have 1 ↔ 2 := by
    rw [isStarLinearMatrixMap_iff_map_star_matricization]
    have hcomm : kroneckerComm R n n * matricization cL * kroneckerComm R q q =
        ∑ k : ι, L_fam k ⊗ₖ (A k).map star := by
      rw [hL, Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ kroneckerComm_mul_kronecker_mul _ _
    rw [hcomm]
    constructor
    · intro h
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      have hij := congr_arg star (congr_fun₂ h (i₁, i₂) (j₁, j₂))
      simpa [Matrix.sum_apply, star_mul, mul_comm] using hij
    · intro h
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      have hij := congr_arg star (congr_fun₂ h (i₁, i₂) (j₁, j₂))
      simpa [Matrix.sum_apply, star_mul, mul_comm] using hij
  tfae_have 2 → 3 := fun hii k ↦ by
    have hLA : IsDualBlockFamily cL A L_fam :=
      (matricization_eq_sum_map_star_kronecker cL A L_fam).mpr hii
    exact blockCoeff_sum_dual hB hLA k
  tfae_have 3 → 2 := fun hiii ↦ by
    have hsa : ∀ k l : ι, traceInnerMatrix B L_fam k l = star (traceInnerMatrix B L_fam l k) := by
      intro k l
      rw [traceInnerMatrix_apply, selfAdj_of_sum_eq hli hA hB hiii k l,
        star_one_vecMul_hadamard_dotProduct_one, traceInnerMatrix_apply_eq_sum]
      simp [star_sum, star_mul, mul_comm]
    rw [hL]
    calc
      ∑ k : ι, (A k).map star ⊗ₖ L_fam k
        = ∑ k : ι, ∑ l : ι, traceInnerMatrix B L_fam k l • ((A k).map star ⊗ₖ A l) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hiii k]
            ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
            simp only [kroneckerMap_apply, map_apply, Matrix.sum_apply, Matrix.smul_apply,
              smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = ∑ l : ι, ∑ k : ι, star (traceInnerMatrix B L_fam l k) • ((A k).map star ⊗ₖ A l) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hsa k l]
      _ = ∑ l : ι, (L_fam l).map star ⊗ₖ A l := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            conv_rhs => rw [hiii l]
            ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
            simp only [kroneckerMap_apply, map_apply, Matrix.sum_apply, Matrix.smul_apply,
              smul_eq_mul, star_sum, star_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
  tfae_finish

/-- Self-adjointness Hadamard identity between `B_k`, `L_l` and `B_l`, `L_k` for any `*`-linear
`cL`. -/
theorem traceInnerMatrix_selfAdjId {R q n ι : Type*} [CommRing R] [StarRing R]
    [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} {L_fam A B : ι → Matrix n q R}
    (hstar : IsStarLinearMatrixMap cL) (hli : LinearIndependent R L_fam)
    (hA : IsDualBlockFamily cL L_fam A) (hB : IsBlockCoeffFamily cL L_fam B) (k l : ι) :
    star (1 : n → R) ᵥ* (B k ⊙ (L_fam l).map star) ⬝ᵥ (1 : q → R) =
      star (1 : n → R) ᵥ* ((B l).map star ⊙ L_fam k) ⬝ᵥ (1 : q → R) :=
  selfAdj_of_sum_eq hli hA hB
    (((isStarLinearMatrixMap_char_tfae hli hA hB).out 1 3).mp hstar) k l

/-- When `cL` is `*`-linear, `traceInnerMatrix B L_fam` is Hermitian. -/
theorem isHermitian_traceInnerMatrix_of_isStarLinear {R q n ι : Type*} [CommRing R] [StarRing R]
    [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} {L_fam A B : ι → Matrix n q R}
    (hstar : IsStarLinearMatrixMap cL) (hli : LinearIndependent R L_fam)
    (hA : IsDualBlockFamily cL L_fam A) (hB : IsBlockCoeffFamily cL L_fam B) :
    (traceInnerMatrix B L_fam).IsHermitian := by
  ext k l
  simp only [conjTranspose_apply, traceInnerMatrix_apply]
  rw [traceInnerMatrix_selfAdjId hstar hli hA hB l k, star_one_vecMul_hadamard_dotProduct_one,
    star_one_vecMul_hadamard_dotProduct_one]
  simp [star_sum, star_mul, mul_comm]

/-- For a `*`-linear `cL` and basis `L_fam` of `matricizationBlockSpan cL`, `hillMatrix cL L_fam`
agrees with `traceInnerMatrix B L_fam` for every `B` satisfying `IsBlockCoeffFamily cL L_fam B`. -/
theorem hillMatrix_eq_traceInnerMatrix_of_isBlockCoeffFamily {R q n ι : Type*} [CommRing R]
    [StarRing R] [Fintype n] [Fintype q] [DecidableEq q] [Finite ι]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} {L_fam B : ι → Matrix n q R}
    (hstar : IsStarLinearMatrixMap cL) (hli : LinearIndependent R L_fam)
    (hspan : Submodule.span R (Set.range L_fam) = matricizationBlockSpan cL)
    (hB : IsBlockCoeffFamily cL L_fam B) :
    hillMatrix cL L_fam = traceInnerMatrix B L_fam := by
  cases nonempty_fintype ι
  have hA := isDualBlockFamily_dualBlockMatrix hspan.ge
  have hB₀ := isBlockCoeffFamily_blockCoeffMatrix hspan.le
  have hliA := linearIndependent_of_isDualBlockFamily hli hA hB₀
  have h1 := ((isStarLinearMatrixMap_char_tfae hli hA hB₀).out 1 3).mp hstar
  have h2 := ((isStarLinearMatrixMap_char_tfae hli hA hB).out 1 3).mp hstar
  ext k l
  have hdiff : ∑ r : ι, (hillMatrix cL L_fam k r - traceInnerMatrix B L_fam k r) •
      dualBlockMatrix cL L_fam r = 0 := by
    simp_rw [hillMatrix_apply, sub_smul, Finset.sum_sub_distrib, ← h1 k, ← h2 k, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hliA _ hdiff l)

/-- When `cL` is `*`-linear, any dual family `A` has the same span as `L_fam`. -/
theorem span_eq_span_of_isDualBlockFamily {K q n ι : Type*} [Field K] [StarRing K]
    [Finite n] [Finite q] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam A : ι → Matrix n q K}
    (hstar : IsStarLinearMatrixMap cL) (hli : LinearIndependent K L_fam)
    (hspan : Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL)
    (hA : IsDualBlockFamily cL L_fam A) :
    Submodule.span K (Set.range A) = Submodule.span K (Set.range L_fam) := by
  cases nonempty_fintype n
  cases nonempty_fintype q
  have hB := isBlockCoeffFamily_blockCoeffMatrix hspan.le
  have hliA := linearIndependent_of_isDualBlockFamily hli hA hB
  have hiii := ((isStarLinearMatrixMap_char_tfae hli hA hB).out 1 3).mp hstar
  have hle : Submodule.span K (Set.range L_fam) ≤ Submodule.span K (Set.range A) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [hiii k]
    exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  exact (Submodule.eq_of_le_of_finrank_eq hle
    (by rw [finrank_span_eq_card hli, finrank_span_eq_card hliA])).symm

/-- When `cL` is `*`-linear, any dual family `A` spans `matricizationBlockSpan cL`. -/
theorem span_eq_matricizationBlockSpan_of_isDualBlockFamily {K q n ι : Type*} [Field K] [StarRing K]
    [Finite n] [Finite q] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam A : ι → Matrix n q K}
    (hstar : IsStarLinearMatrixMap cL) (hli : LinearIndependent K L_fam)
    (hspan : Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL)
    (hA : IsDualBlockFamily cL L_fam A) :
    Submodule.span K (Set.range A) = matricizationBlockSpan cL :=
  (span_eq_span_of_isDualBlockFamily hstar hli hspan hA).trans hspan

/-- Specialization of span invariance to `dualBlockMatrix cL L_fam`. -/
theorem span_dualBlockMatrix_eq_matricizationBlockSpan {K q n ι : Type*} [Field K] [StarRing K]
    [Finite n] [Finite q] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam : ι → Matrix n q K}
    (hstar : IsStarLinearMatrixMap cL) (hli : LinearIndependent K L_fam)
    (hspan : Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL) :
    Submodule.span K (Set.range (dualBlockMatrix cL L_fam)) = matricizationBlockSpan cL :=
  span_eq_matricizationBlockSpan_of_isDualBlockFamily hstar hli hspan
    (isDualBlockFamily_dualBlockMatrix hspan.ge)

end BiorthogonalityAndStarChar

section HatAndTildeRank

/-- Operator-vector intertwining identity `(I_ι ⊗ x)ᵀ * tildeMatrix K_fam =
(hatMatrix K_fam).map star * (I_q ⊗ x)` for all `x : n → R`. -/
theorem transpose_idKroneckerVec_mul_tildeMatrix {R ι n q : Type*} [CommSemiring R] [StarRing R]
    [Fintype ι] [Fintype n] [Fintype q] [DecidableEq ι] [DecidableEq q]
    (K_fam : ι → Matrix n q R) (x : n → R) :
    (idKroneckerVec ι x)ᵀ * tildeMatrix K_fam =
      (hatMatrix K_fam).map star * idKroneckerVec q x := by
  ext l j
  have hlhs : ((idKroneckerVec ι x)ᵀ * tildeMatrix K_fam) l j = ∑ i : n, x i * K_fam l i j := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type]
  have hrhs : ((hatMatrix K_fam).map star * idKroneckerVec q x) l j =
      ∑ i : n, K_fam l i j * x i := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [hlhs, hrhs]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (x i) (K_fam l i j)

/-- Linear independence of `K_fam : ι → Matrix n q R` transfers to the rows of `hatMatrix K_fam`. -/
theorem linearIndependent_row_hatMatrix {R ι n q : Type*} [CommRing R] [StarRing R]
    {K_fam : ι → Matrix n q R} (hli : LinearIndependent R K_fam) :
    LinearIndependent R (hatMatrix K_fam).row := by
  rw [linearIndependent_iff'] at hli ⊢
  intro s g hg l hl
  apply star_injective
  rw [star_zero]
  refine hli s (fun r ↦ star (g r)) ?_ l hl
  ext i j
  have hij := congr_fun hg (j, i)
  simp only [Finset.sum_apply, Pi.smul_apply, row_apply, hatMatrix_apply, smul_eq_mul,
    Pi.zero_apply] at hij
  simpa [Matrix.sum_apply, smul_eq_mul, mul_comm] using congr_arg star hij

/-- When `K_fam` is linearly independent, `(hatMatrix K_fam).vecMul` is injective. -/
theorem vecMul_hatMatrix_injective {R ι n q : Type*} [CommRing R] [StarRing R] [Fintype ι]
    {K_fam : ι → Matrix n q R} (hli : LinearIndependent R K_fam) :
    Function.Injective (hatMatrix K_fam).vecMul := by
  have hli' := Fintype.linearIndependent_iff.mp hli
  intro v₁ v₂ hv
  ext l
  apply sub_eq_zero.mp
  apply star_injective
  rw [star_zero]
  refine hli' (fun r ↦ star (v₁ r - v₂ r)) ?_ l
  ext i j
  have hji := sub_eq_zero.mpr (congr_fun hv (j, i))
  simp only [vecMul, dotProduct, hatMatrix_apply, ← Finset.sum_sub_distrib, ← sub_mul] at hji
  simpa [Matrix.sum_apply, smul_eq_mul, mul_comm] using congr_arg star hji

/-- Over a field, if `K_fam : ι → Matrix n q K` is linearly independent, `hatMatrix K_fam` has full
row rank `Fintype.card ι`. -/
theorem rank_hatMatrix_eq_card {K ι n q : Type*} [Field K] [StarRing K]
    [Fintype ι] [Fintype n] [Fintype q] {K_fam : ι → Matrix n q K}
    (hli : LinearIndependent K K_fam) :
    (hatMatrix K_fam).rank = Fintype.card ι :=
  (rank_eq_card_iff_vecMul_injective (hatMatrix K_fam)).mpr (vecMul_hatMatrix_injective hli)

/-- Over a field, if `K_fam : ι → Matrix n q K` is linearly independent, `(hatMatrix K_fam).mulVec`
is surjective. -/
theorem mulVec_hatMatrix_surjective {K ι n q : Type*} [Field K] [StarRing K]
    [Finite ι] [Fintype n] [Fintype q] {K_fam : ι → Matrix n q K}
    (hli : LinearIndependent K K_fam) :
    Function.Surjective (hatMatrix K_fam).mulVec := by
  cases nonempty_fintype ι
  have htop : LinearMap.range (hatMatrix K_fam).mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, rank_hatMatrix_eq_card hli, Module.finrank_pi]
  intro y
  obtain ⟨x, hx⟩ := LinearMap.mem_range.mp (htop.symm ▸ Submodule.mem_top : y ∈ _)
  exact ⟨x, hx⟩

/-- Over a field, if `K_fam : ι → Matrix n q K` is linearly independent,
`(hatMatrix K_fam)ᴴ.mulVec` is injective. -/
theorem mulVec_conjTranspose_hatMatrix_injective {K ι n q : Type*} [Field K] [StarRing K]
    [Fintype ι] [Finite n] [Finite q] {K_fam : ι → Matrix n q K}
    (hli : LinearIndependent K K_fam) :
    Function.Injective (hatMatrix K_fam)ᴴ.mulVec := by
  cases nonempty_fintype n
  cases nonempty_fintype q
  rw [← rank_eq_card_iff_mulVec_injective, rank_conjTranspose_of_field, rank_hatMatrix_eq_card hli]

end HatAndTildeRank

/-! ### 5. Main Hill representation theorem, minimality, and Choi kernel equality -/

section MainHillTheorem

/-- Matricization formula `matricization cL = ∑ k, ∑ l, hillMatrix cL L_fam k l •
((dualBlockMatrix cL L_fam k).map star ⊗ₖ dualBlockMatrix cL L_fam l)` for a `*`-linear `cL`. -/
theorem matricization_eq_hillMatrix_sum {K q n ι : Type*} [Field K] [StarRing K]
    [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam : ι → Matrix n q K}
    (hstar : IsStarLinearMatrixMap cL) (hli : LinearIndependent K L_fam)
    (hspan : Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL) :
    matricization cL =
      ∑ k : ι, ∑ l : ι, hillMatrix cL L_fam k l •
        ((dualBlockMatrix cL L_fam k).map star ⊗ₖ dualBlockMatrix cL L_fam l) := by
  have hA := isDualBlockFamily_dualBlockMatrix hspan.ge
  have hB := isBlockCoeffFamily_blockCoeffMatrix hspan.le
  have hiii := ((isStarLinearMatrixMap_char_tfae hli hA hB).out 1 3).mp hstar
  rw [(matricization_eq_sum_map_star_kronecker cL L_fam (dualBlockMatrix cL L_fam)).mp hA]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hiii k]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [kroneckerMap_apply, map_apply, Matrix.sum_apply, Matrix.smul_apply, hillMatrix_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- **Existence of Hill representations**: for any `*`-linear `cL` and basis `L_fam` of
`matricizationBlockSpan cL`, `(dualBlockMatrix cL L_fam, hillMatrix cL L_fam)` is a Hill
representation of `cL`. -/
theorem isHillRep_dualBlockMatrix_hillMatrix {K q n ι : Type*} [Field K] [StarRing K]
    [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam : ι → Matrix n q K}
    (hstar : IsStarLinearMatrixMap cL) (hli : LinearIndependent K L_fam)
    (hspan : Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL) :
    IsHillRep cL (dualBlockMatrix cL L_fam) (hillMatrix cL L_fam) := by
  rw [isHillRep_def]
  apply (matricizationLinearEquiv K q q n n).injective
  simp only [matricizationLinearEquiv_apply, matricization_hillMap]
  exact matricization_eq_hillMatrix_sum hstar hli hspan

/-- Choi-matrix outer-product expansion for `(dualBlockMatrix cL L_fam, hillMatrix cL L_fam)`. -/
theorem choiMatrix_eq_hillMatrix_sum {K q n ι : Type*} [Field K] [StarRing K]
    [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam : ι → Matrix n q K}
    (hstar : IsStarLinearMatrixMap cL) (hli : LinearIndependent K L_fam)
    (hspan : Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL) :
    choiMatrix cL =
      ∑ k : ι, ∑ l : ι, hillMatrix cL L_fam k l •
        vecMulVec (dualBlockMatrix cL L_fam l).vec
          ((dualBlockMatrix cL L_fam k).map star).vec := by
  conv_lhs => rw [(isHillRep_dualBlockMatrix_hillMatrix hstar hli hspan : cL = _)]
  exact choiMatrix_hillMap _ _

/-- Choi-matrix factorization `choiMatrix cL = (hatMatrix A)ᴴ * Hᵀ * hatMatrix A` for
`A = dualBlockMatrix cL L_fam` and `H = hillMatrix cL L_fam`. -/
theorem choiMatrix_eq_conjTranspose_hatMatrix_mul_transpose_hillMatrix {K q n ι : Type*}
    [Field K] [StarRing K] [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam : ι → Matrix n q K}
    (hstar : IsStarLinearMatrixMap cL) (hli : LinearIndependent K L_fam)
    (hspan : Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL) :
    choiMatrix cL =
      (hatMatrix (dualBlockMatrix cL L_fam))ᴴ * (hillMatrix cL L_fam)ᵀ *
        hatMatrix (dualBlockMatrix cL L_fam) := by
  conv_lhs => rw [(isHillRep_dualBlockMatrix_hillMatrix hstar hli hspan : cL = _)]
  exact choiMatrix_hillMap_eq_mul _ _

/-- The canonical Hill matrix `hillMatrix cL L_fam` of a `*`-linear `cL` is Hermitian. -/
theorem isHermitian_hillMatrix {K q n ι : Type*} [Field K] [StarRing K]
    [Fintype n] [Fintype q] [DecidableEq q] [Finite ι]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam : ι → Matrix n q K}
    (hstar : IsStarLinearMatrixMap cL) (hli : LinearIndependent K L_fam)
    (hspan : Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL) :
    (hillMatrix cL L_fam).IsHermitian := by
  cases nonempty_fintype ι
  exact isHermitian_traceInnerMatrix_of_isStarLinear hstar hli
    (isDualBlockFamily_dualBlockMatrix hspan.ge) (isBlockCoeffFamily_blockCoeffMatrix hspan.le)

/-- The canonical Hill matrix `hillMatrix cL L_fam` has full rank `Fintype.card ι`
(`= (choiMatrix cL).rank`). -/
theorem rank_hillMatrix_eq {K q n ι : Type*} [Field K] [StarRing K]
    [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam : ι → Matrix n q K}
    (hstar : IsStarLinearMatrixMap cL) (hli : LinearIndependent K L_fam)
    (hspan : Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL) :
    (hillMatrix cL L_fam).rank = Fintype.card ι := by
  have hcard := card_eq_rank_choiMatrix_of_linearIndependent_of_span_eq hli hspan
  have hfac := choiMatrix_eq_conjTranspose_hatMatrix_mul_transpose_hillMatrix hstar hli hspan
  have hle1 : (choiMatrix cL).rank ≤ (hillMatrix cL L_fam).rank := by
    calc
      (choiMatrix cL).rank ≤
          ((hatMatrix (dualBlockMatrix cL L_fam))ᴴ * (hillMatrix cL L_fam)ᵀ).rank := by
        rw [hfac]; exact rank_mul_le_left _ _
      _ ≤ (hillMatrix cL L_fam)ᵀ.rank := rank_mul_le_right _ _
      _ = (hillMatrix cL L_fam).rank := rank_transpose _
  have hle2 : (hillMatrix cL L_fam).rank ≤ Fintype.card ι := rank_le_card_height _
  omega

/-- The canonical Hill matrix `hillMatrix cL L_fam` is invertible (`IsUnit`). -/
theorem isUnit_hillMatrix {K q n ι : Type*} [Field K] [StarRing K]
    [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι] [DecidableEq ι]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam : ι → Matrix n q K}
    (hstar : IsStarLinearMatrixMap cL) (hli : LinearIndependent K L_fam)
    (hspan : Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL) :
    IsUnit (hillMatrix cL L_fam) := by
  rw [← mulVec_injective_iff_isUnit, ← rank_eq_card_iff_mulVec_injective]
  exact rank_hillMatrix_eq hstar hli hspan

/-- Hadamard block-compression representation of `hillMap A H V`. -/
theorem hillMap_eq_hadamard_blockSum {R q n ι : Type*} [CommSemiring R] [StarRing R]
    [Fintype q] [Fintype n] [DecidableEq n] [Fintype ι]
    (A : ι → Matrix n q R) (H : Matrix ι ι R) (V : Matrix q q R) :
    hillMap A H V =
      (oneVecKroneckerId R ι n)ᴴ *
        ((H ⊗ₖ Matrix.of (1 : n → n → R)) ⊙
          Matrix.of fun (k, a) (l, b) ↦ (A l * V * (A k)ᴴ) a b) *
        oneVecKroneckerId R ι n := by
  rw [hillMap_apply, sum_smul_eq_conjTranspose_oneVecKroneckerId_mul_hadamard_sq]

/-- Hadamard block-compression representation of `matricization (hillMap A H)`. -/
theorem matricization_hillMap_eq_hadamard_blockSum {R q n ι : Type*} [CommSemiring R] [StarRing R]
    [Fintype q] [Fintype n] [DecidableEq q] [DecidableEq n] [Fintype ι]
    (A : ι → Matrix n q R) (H : Matrix ι ι R) :
    matricization (hillMap A H) =
      (oneVecKroneckerId R ι (n × n))ᴴ *
        ((H ⊗ₖ Matrix.of (1 : (n × n) → (q × q) → R)) ⊙
          Matrix.of fun (k, a) (l, b) ↦ ((A k).map star ⊗ₖ A l) a b) *
        oneVecKroneckerId R ι (q × q) := by
  rw [matricization_hillMap, sum_smul_eq_conjTranspose_oneVecKroneckerId_mul_hadamard]

/-- Hadamard block-compression representation of `choiMatrix (hillMap A H)`. -/
theorem choiMatrix_hillMap_eq_hadamard_blockSum {R q n ι : Type*} [CommSemiring R] [StarRing R]
    [Fintype q] [Fintype n] [DecidableEq q] [DecidableEq n] [Fintype ι]
    (A : ι → Matrix n q R) (H : Matrix ι ι R) :
    choiMatrix (hillMap A H) =
      (oneVecKroneckerId R ι (q × n))ᴴ *
        ((H ⊗ₖ Matrix.of (1 : (q × n) → (q × n) → R)) ⊙
          Matrix.of fun (k, a) (l, b) ↦ vecMulVec (A l).vec ((A k).map star).vec a b) *
        oneVecKroneckerId R ι (q × n) := by
  rw [choiMatrix_hillMap, sum_smul_eq_conjTranspose_oneVecKroneckerId_mul_hadamard_sq]

/-- Specialization of the Hadamard operator identity to `(dualBlockMatrix cL L_fam,
hillMatrix cL L_fam)`. -/
theorem apply_eq_hadamard_hillMatrix {K q n ι : Type*} [Field K] [StarRing K]
    [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam : ι → Matrix n q K}
    (hstar : IsStarLinearMatrixMap cL) (hli : LinearIndependent K L_fam)
    (hspan : Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL)
    (V : Matrix q q K) :
    cL V =
      (oneVecKroneckerId K ι n)ᴴ *
        ((hillMatrix cL L_fam ⊗ₖ Matrix.of (1 : n → n → K)) ⊙
          Matrix.of fun (k, a) (l, b) ↦
            (dualBlockMatrix cL L_fam l * V * (dualBlockMatrix cL L_fam k)ᴴ) a b) *
        oneVecKroneckerId K ι n := by
  conv_lhs => rw [(isHillRep_dualBlockMatrix_hillMatrix hstar hli hspan : cL = _)]
  exact hillMap_eq_hadamard_blockSum _ _ V

/-- Specialization of the Hadamard matricization identity to `(dualBlockMatrix cL L_fam,
hillMatrix cL L_fam)`. -/
theorem matricization_eq_hadamard_hillMatrix {K q n ι : Type*} [Field K] [StarRing K]
    [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam : ι → Matrix n q K}
    (hstar : IsStarLinearMatrixMap cL) (hli : LinearIndependent K L_fam)
    (hspan : Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL) :
    matricization cL =
      (oneVecKroneckerId K ι (n × n))ᴴ *
        ((hillMatrix cL L_fam ⊗ₖ Matrix.of (1 : (n × n) → (q × q) → K)) ⊙
          Matrix.of fun (k, a) (l, b) ↦
            ((dualBlockMatrix cL L_fam k).map star ⊗ₖ dualBlockMatrix cL L_fam l) a b) *
        oneVecKroneckerId K ι (q × q) := by
  conv_lhs => rw [(isHillRep_dualBlockMatrix_hillMatrix hstar hli hspan : cL = _)]
  exact matricization_hillMap_eq_hadamard_blockSum _ _

/-- Specialization of the Hadamard Choi-matrix identity to `(dualBlockMatrix cL L_fam,
hillMatrix cL L_fam)`. -/
theorem choiMatrix_eq_hadamard_hillMatrix {K q n ι : Type*} [Field K] [StarRing K]
    [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam : ι → Matrix n q K}
    (hstar : IsStarLinearMatrixMap cL) (hli : LinearIndependent K L_fam)
    (hspan : Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL) :
    choiMatrix cL =
      (oneVecKroneckerId K ι (q × n))ᴴ *
        ((hillMatrix cL L_fam ⊗ₖ Matrix.of (1 : (q × n) → (q × n) → K)) ⊙
          Matrix.of fun (k, a) (l, b) ↦
            vecMulVec (dualBlockMatrix cL L_fam l).vec
              ((dualBlockMatrix cL L_fam k).map star).vec a b) *
        oneVecKroneckerId K ι (q × n) := by
  conv_lhs => rw [(isHillRep_dualBlockMatrix_hillMatrix hstar hli hspan : cL = _)]
  exact choiMatrix_hillMap_eq_hadamard_blockSum _ _

end MainHillTheorem

section MinimalityAndKernel

/-- Every `ι`-indexed Hill representation of `cL` has size at least `(choiMatrix cL).rank`. -/
theorem rank_choiMatrix_le_of_isHillRep {K q n ι : Type*} [Field K] [StarRing K]
    [Fintype q] [Fintype n] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {A' : ι → Matrix n q K} {H' : Matrix ι ι K}
    (hrep : IsHillRep cL A' H') :
    (choiMatrix cL).rank ≤ Fintype.card ι := by
  rw [(hrep : cL = hillMap A' H'), choiMatrix_hillMap_eq_mul]
  exact (rank_mul_le_right _ _).trans (rank_le_card_height _)

/-- For any `*`-linear map `cL`, `(choiMatrix cL).rank` is the least size `r : ℕ` for which `cL`
admits a `Fin r`-indexed Hill representation. -/
theorem isLeast_hillRep_card {K q n : Type*} [Field K] [StarRing K]
    [Fintype q] [Fintype n] [DecidableEq q]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} (hstar : IsStarLinearMatrixMap cL) :
    IsLeast {r : ℕ | ∃ (A : Fin r → Matrix n q K) (H : Matrix (Fin r) (Fin r) K),
      IsHillRep cL A H} (choiMatrix cL).rank := by
  constructor
  · obtain ⟨L_fam, hli, hspan⟩ := exists_fin_span_eq_matricizationBlockSpan cL
    exact ⟨dualBlockMatrix cL L_fam, hillMatrix cL L_fam,
      isHillRep_dualBlockMatrix_hillMatrix hstar hli hspan⟩
  · rintro r ⟨A', H', hrep⟩
    simpa using rank_choiMatrix_le_of_isHillRep hrep

/-- Characterization of minimal Hill representations: `(A, H)` indexed by `Fin m` is minimal for a
`*`-linear `cL` if and only if `IsHillRep cL A H` and `m = (choiMatrix cL).rank`. -/
theorem isMinimalHillRep_iff_eq_rank {K q n : Type*} {m : ℕ} [Field K] [StarRing K]
    [Fintype q] [Fintype n] [DecidableEq q]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} (hstar : IsStarLinearMatrixMap cL)
    (A : Fin m → Matrix n q K) (H : Matrix (Fin m) (Fin m) K) :
    IsMinimalHillRep cL A H ↔ IsHillRep cL A H ∧ m = (choiMatrix cL).rank := by
  obtain ⟨hex, hlb⟩ := isLeast_hillRep_card hstar
  rw [isMinimalHillRep_def]
  constructor
  · rintro ⟨hrep, hmin⟩
    exact ⟨hrep, le_antisymm (hmin _ hex) (hlb ⟨A, H, hrep⟩)⟩
  · rintro ⟨hrep, rfl⟩
    exact ⟨hrep, fun r hr ↦ hlb hr⟩

/-- In any minimal Hill representation `(A, H)` of a `*`-linear `cL`, the matrices `A` are linearly
independent. -/
theorem IsMinimalHillRep.linearIndependent {K q n : Type*} {m : ℕ} [Field K] [StarRing K]
    [Fintype q] [Finite n]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {A : Fin m → Matrix n q K}
    {H : Matrix (Fin m) (Fin m) K} (hstar : IsStarLinearMatrixMap cL)
    (hmin : IsMinimalHillRep cL A H) :
    LinearIndependent K A := by
  classical
  cases nonempty_fintype n
  obtain ⟨hrep, hm⟩ := (isMinimalHillRep_iff_eq_rank hstar A H).mp hmin
  have hrank : (hatMatrix A).rank = Fintype.card (Fin m) := by
    apply le_antisymm (rank_le_card_height _)
    calc
      Fintype.card (Fin m) = m := Fintype.card_fin m
      _ = (choiMatrix cL).rank := hm
      _ = ((hatMatrix A)ᴴ * Hᵀ * hatMatrix A).rank := by
            rw [(hrep : cL = hillMap A H), choiMatrix_hillMap_eq_mul]
      _ ≤ (hatMatrix A).rank := rank_mul_le_right _ _
  have hinj := (rank_eq_card_iff_vecMul_injective (hatMatrix A)).mp hrank
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  apply star_injective
  rw [star_zero]
  have hvec : (fun l ↦ star (c l)) ᵥ* hatMatrix A = 0 ᵥ* hatMatrix A := by
    ext ⟨j, i⟩
    have hij := congr_fun₂ hc i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij
    simpa [vecMul, dotProduct, star_sum, star_mul, mul_comm] using congr_arg star hij
  exact congr_fun (hinj hvec) k

/-- In any minimal Hill representation `(A, H)` of a `*`-linear `cL`, the Hill matrix `H` is
invertible (`IsUnit`). -/
theorem IsMinimalHillRep.isUnit {K q n : Type*} {m : ℕ} [Field K] [StarRing K]
    [Fintype q] [Finite n]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {A : Fin m → Matrix n q K}
    {H : Matrix (Fin m) (Fin m) K} (hstar : IsStarLinearMatrixMap cL)
    (hmin : IsMinimalHillRep cL A H) :
    IsUnit H := by
  classical
  cases nonempty_fintype n
  obtain ⟨hrep, hm⟩ := (isMinimalHillRep_iff_eq_rank hstar A H).mp hmin
  rw [← mulVec_injective_iff_isUnit, ← rank_eq_card_iff_mulVec_injective]
  apply le_antisymm (rank_le_card_height _)
  calc
    Fintype.card (Fin m) = m := Fintype.card_fin m
    _ = (choiMatrix cL).rank := hm
    _ = ((hatMatrix A)ᴴ * Hᵀ * hatMatrix A).rank := by
          rw [(hrep : cL = hillMap A H), choiMatrix_hillMap_eq_mul]
    _ ≤ ((hatMatrix A)ᴴ * Hᵀ).rank := rank_mul_le_left _ _
    _ ≤ Hᵀ.rank := rank_mul_le_right _ _
    _ = H.rank := rank_transpose H

/-- In any minimal Hill representation `(A, H)` of a `*`-linear `cL`, the Hill matrix `H` is
Hermitian. -/
theorem IsMinimalHillRep.isHermitian {K q n : Type*} {m : ℕ} [Field K] [StarRing K]
    [Fintype q] [Finite n]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {A : Fin m → Matrix n q K}
    {H : Matrix (Fin m) (Fin m) K} (hstar : IsStarLinearMatrixMap cL)
    (hmin : IsMinimalHillRep cL A H) :
    H.IsHermitian := by
  classical
  cases nonempty_fintype n
  have hliA := hmin.linearIndependent hstar
  have hsurj := mulVec_hatMatrix_surjective hliA
  have hinj := mulVec_conjTranspose_hatMatrix_injective hliA
  have hBL : (choiMatrix cL).IsHermitian :=
    (isStarLinearMatrixMap_iff_isHermitian_choiMatrix cL).mp hstar
  have hfac : choiMatrix cL = (hatMatrix A)ᴴ * Hᵀ * hatMatrix A := by
    rw [(hmin.1 : cL = hillMap A H), choiMatrix_hillMap_eq_mul]
  have hHT : (Hᵀ)ᴴ = H.map star := by ext i j; rfl
  have heq : (hatMatrix A)ᴴ * H.map star * hatMatrix A = (hatMatrix A)ᴴ * Hᵀ * hatMatrix A := by
    calc
      (hatMatrix A)ᴴ * H.map star * hatMatrix A
        = ((hatMatrix A)ᴴ * Hᵀ * hatMatrix A)ᴴ := by
            simp [conjTranspose_mul, Matrix.mul_assoc, hHT]
      _ = choiMatrix cL := by rw [← hfac, hBL.eq]
      _ = (hatMatrix A)ᴴ * Hᵀ * hatMatrix A := hfac
  have hmv : ∀ v : Fin m → K, H.map star *ᵥ v = Hᵀ *ᵥ v := fun v ↦ by
    obtain ⟨u, rfl⟩ := hsurj v
    apply hinj
    simpa only [← mulVec_mulVec, Matrix.mul_assoc] using congr_arg (· *ᵥ u) heq
  have hmat : H.map star = Hᵀ := by
    ext k l
    simpa [mulVec_single_one] using congr_fun (hmv (Pi.single l 1)) k
  ext k l
  simpa [conjTranspose_apply] using congr_fun₂ hmat l k

/-- Conjugate-matrix Choi factorization `choiMatrix cL = (hatMatrix A)ᴴ * H.map star * hatMatrix A`
for `A = dualBlockMatrix cL L_fam` and `H = hillMatrix cL L_fam`. -/
theorem choiMatrix_eq_conjTranspose_hatMatrix_mul_map_star_hillMatrix {K q n ι : Type*}
    [Field K] [StarRing K] [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam : ι → Matrix n q K}
    (hstar : IsStarLinearMatrixMap cL) (hli : LinearIndependent K L_fam)
    (hspan : Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL) :
    choiMatrix cL =
      (hatMatrix (dualBlockMatrix cL L_fam))ᴴ * (hillMatrix cL L_fam).map star *
        hatMatrix (dualBlockMatrix cL L_fam) := by
  have hH := isHermitian_hillMatrix hstar hli hspan
  have htr : (hillMatrix cL L_fam)ᵀ = (hillMatrix cL L_fam).map star := by
    ext k l
    simpa [conjTranspose_apply] using (congr_fun₂ hH.eq l k).symm
  rw [choiMatrix_eq_conjTranspose_hatMatrix_mul_transpose_hillMatrix hstar hli hspan, htr]

/-- Full row rank `(hatMatrix (dualBlockMatrix cL L_fam)).rank = Fintype.card ι` for the canonical
dual family of a basis `L_fam` of `matricizationBlockSpan cL`. -/
theorem rank_hatMatrix_dualBlockMatrix {K q n ι : Type*} [Field K] [StarRing K]
    [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam : ι → Matrix n q K}
    (hli : LinearIndependent K L_fam)
    (hspan : Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL) :
    (hatMatrix (dualBlockMatrix cL L_fam)).rank = Fintype.card ι :=
  rank_hatMatrix_eq_card (linearIndependent_of_isDualBlockFamily hli
    (isDualBlockFamily_dualBlockMatrix hspan.ge) (isBlockCoeffFamily_blockCoeffMatrix hspan.le))

/-- Kernel equality `ker (hatMatrix (dualBlockMatrix cL L_fam)).mulVecLin =
ker (choiMatrix cL).mulVecLin` for any `*`-linear `cL` and basis `L_fam` of
`matricizationBlockSpan cL`. -/
theorem ker_hatMatrix_eq_ker_choiMatrix {K q n ι : Type*} [Field K] [StarRing K]
    [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι]
    {cL : Matrix q q K →ₗ[K] Matrix n n K} {L_fam : ι → Matrix n q K}
    (hstar : IsStarLinearMatrixMap cL) (hli : LinearIndependent K L_fam)
    (hspan : Submodule.span K (Set.range L_fam) = matricizationBlockSpan cL) :
    LinearMap.ker (hatMatrix (dualBlockMatrix cL L_fam)).mulVecLin =
      LinearMap.ker (choiMatrix cL).mulVecLin := by
  have hliA := linearIndependent_of_isDualBlockFamily hli
    (isDualBlockFamily_dualBlockMatrix hspan.ge) (isBlockCoeffFamily_blockCoeffMatrix hspan.le)
  have hinjA := mulVec_conjTranspose_hatMatrix_injective hliA
  have hinjH : Function.Injective (hillMatrix cL L_fam)ᵀ.mulVec := by
    rw [← rank_eq_card_iff_mulVec_injective, rank_transpose]
    exact rank_hillMatrix_eq hstar hli hspan
  have hfac := choiMatrix_eq_conjTranspose_hatMatrix_mul_transpose_hillMatrix hstar hli hspan
  ext x
  simp only [LinearMap.mem_ker, mulVecLin_apply]
  constructor
  · intro hx
    rw [hfac, ← mulVec_mulVec, hx, mulVec_zero]
  · intro hx
    rw [hfac, ← mulVec_mulVec, ← mulVec_mulVec] at hx
    have h0 : (hatMatrix (dualBlockMatrix cL L_fam))ᴴ *ᵥ
        ((hillMatrix cL L_fam)ᵀ *ᵥ (hatMatrix (dualBlockMatrix cL L_fam) *ᵥ x)) =
        (hatMatrix (dualBlockMatrix cL L_fam))ᴴ *ᵥ 0 := by
      simpa using hx
    have h1 : (hillMatrix cL L_fam)ᵀ *ᵥ (hatMatrix (dualBlockMatrix cL L_fam) *ᵥ x) =
        (hillMatrix cL L_fam)ᵀ *ᵥ 0 := by
      simpa using hinjA h0
    exact hinjH h1

end MinimalityAndKernel

end Papers.arxiv_2103_14500
