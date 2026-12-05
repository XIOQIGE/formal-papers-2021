module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanne ter Horst and Alma Naudé, "Hill representations for *-linear matrix maps", arXiv:2103.14500
(v1), https://arxiv.org/abs/2103.14500. Original paper copyright (c) 2021 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Swap
public import Papers.arxiv_2103_14500.Preliminaries

/-!
# The Rectangular Matrix Reordering Operator

This module formalizes the rectangular Poluikis–Hill / Oxenrider–Hill matrix reordering operator
`Λ_{(n,q)}^{(p,r)}` of ter Horst and Naudé, *Hill representations for `*`-linear matrix maps*
(`arXiv:2103.14500v1`, Section 3), under standard Lean axioms.

Given a block matrix `S : Matrix (p × n) (r × q) R` with `(i, j)`-blocks
`kroneckerBlock S i j : Matrix n q R`, the matrix reordering
`matrixReorder S : Matrix (q × n) (r × p) R` places `(kroneckerBlock S i j).vec` in column
`(j, i)`, i.e., `matrixReorder S lk ji = S (ji.2, lk.2) (ji.1, lk.1)`.

## Main declarations

* `Papers.arxiv_2103_14500.matrixReorder`,
  `Papers.arxiv_2103_14500.matrixReorderLinearEquiv`: the rectangular matrix reordering
  `Λ_{(n,q)}^{(p,r)}` and its `R`-linear equivalence, with inverse law
  `(matrixReorderLinearEquiv R p n r q).symm = matrixReorderLinearEquiv R q n r p` and involution
  law when `p = q`.
* `Papers.arxiv_2103_14500.matrixReorder_vecMulVec_vec`,
  `Papers.arxiv_2103_14500.matrixReorder_kronecker`: duality between rank-one vectorized outer
  products and Kronecker products under `matrixReorder`.
* `Papers.arxiv_2103_14500.kroneckerVec_dotProduct_matrixReorder_mulVec`,
  `Papers.arxiv_2103_14500.transpose_vecKroneckerId_mul_matrixReorder_mul_idKroneckerVec`,
  `Papers.arxiv_2103_14500.eq_matrixReorder_iff_kroneckerBlock`: pure-tensor bilinear exchange,
  operator-block exchange, and entrywise block characterizations.
* `Papers.arxiv_2103_14500.isHermitian_matrixReorder_iff_kroneckerBlock`,
  `Papers.arxiv_2103_14500.isHermitian_matrixReorder_iff_map_star_eq_kroneckerComm_mul`,
  `Papers.arxiv_2103_14500.isHermitian_matrixReorder_tfae`: characterizations of when
  `matrixReorder S` is Hermitian via entrywise symmetry and canonical-shuffle conjugation.
* `Papers.arxiv_2103_14500.matrixReorder_kronecker_mul_kronecker`,
  `Papers.arxiv_2103_14500.matrixReorder_swap_kronecker_mul`,
  `Papers.arxiv_2103_14500.exists_counterexample_blockPerms_literal_complex`,
  `Papers.arxiv_2103_14500.exists_counterexample_blockPerms_literal_real`,
  `Papers.arxiv_2103_14500.isHermitian_matrixReorder_swap_iff`,
  `Papers.arxiv_2103_14500.posSemidef_matrixReorder_swap_iff`: two-sided Kronecker / swap
  laws, `Fin 2` counterexamples to the unswapped Kronecker order, and swap-invariance corollaries.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2103.14500v1`), Section 3
(`\label{S:Invol}`):
* `\label{Lambda}`: `matrixReorder`, `matrixReorderLinearEquiv`,
  `matrixReorder_mulVec_kroneckerVec`, `matrixReorder_mulVec_kroneckerVec_eq_vec`,
  `matrixReorder_mulVec_kroneckerVec_single`.
* `\label{LambdaInv}` and Proposition 3.1 (lines 485–519): `matrixReorder_matrixReorder`,
  `matrixReorderLinearEquiv_symm`, `kroneckerBlock_matrixReorder`,
  `kroneckerBlock_matrixReorder_symm`, `matrixReorder_involutive`.
* `\label{L:DiadTens}` / `\label{InvolId1}`: `matrixReorder_vecMulVec_vec`,
  `matrixReorder_kronecker`.
* `\label{L:InvolId}` / `\label{InvolId3}` / `\label{InvolId4}`:
  `kroneckerVec_dotProduct_matrixReorder_mulVec`,
  `transpose_vecKroneckerId_mul_matrixReorder_mul_idKroneckerVec`.
* `\label{C:EntryDescr}`: `eq_matrixReorder_iff_kroneckerBlock`.
* `\label{P:Herm}` / `\label{HermChar1}` / `\label{HermChar2}`:
  `isHermitian_matrixReorder_iff_kroneckerBlock`,
  `map_star_eq_kroneckerComm_mul_iff_kroneckerBlock`,
  `isHermitian_matrixReorder_iff_map_star_eq_kroneckerComm_mul`,
  `isHermitian_matrixReorder_tfae`.
* `\label{L:BlockPerms}`: `matrixReorder_kronecker_mul_kronecker`,
  `matrixReorder_swap_kronecker_mul`, `matrixReorder_swap_kronecker_literal_ne`,
  `exists_counterexample_blockPerms_literal`,
  `exists_counterexample_blockPerms_literal_complex`,
  `exists_counterexample_blockPerms_literal_real`.
* `\label{C:BlockPerms}`: `isHermitian_matrixReorder_swap_iff`,
  `posSemidef_matrixReorder_swap_iff`.

## Formalization Notes

* **Statement discrepancy: Kronecker factor order in `\label{L:BlockPerms}` (Lemma 3.6, line 642 of
  `arXiv:2103.14500v1`).** For a `p × r` block matrix `S = [S_{kl}] ∈ 𝔽^{np × qr}` with blocks
  `S_{kl} ∈ 𝔽^{n × q}` (`1 ≤ k ≤ p`, `1 ≤ l ≤ r`), under `A ⊗ B = [a_{ij} B]` (`\label{S:Pre}`,
  line 419) the outer Kronecker factor acts on the block indices (`p` and `r`) and the inner
  Kronecker factor acts on the within-block indices (`n` and `q`), whereas in
  `Λ_{(n,q)}^{(p,r)}(S) ∈ 𝔽^{nq × pr}` the outer factors act on `q` and `r` and the inner factors
  act on `n` and `p`. Line 642 writes `(P_{i₁,i₂} ⊗ P_{k₁,k₂}) S (P_{j₁,j₂} ⊗ P_{l₁,l₂})` on the
  left and `(P_{i₁,i₂} ⊗ P_{j₁,j₂}) Λ_{(n,q)}^{(p,r)}(S) (P_{k₁,k₂} ⊗ P_{l₁,l₂})` on the right,
  reversing each Kronecker pair; that literal formula fails already for `n = p = q = r = 2` over
  `ℂ` and `ℝ` (`exists_counterexample_blockPerms_literal_complex`,
  `exists_counterexample_blockPerms_literal_real`). Reversing each Kronecker pair yields the
  repaired identity `matrixReorder_swap_kronecker_mul`, and `\label{C:BlockPerms}` (Corollary 3.7)
  holds unchanged because `p = n`, `r = q`, `k_s = i_s`, and `l_s = j_s`.
-/

public section

namespace Papers.arxiv_2103_14500

open Matrix
open scoped Kronecker

/-! ### 1. The matrix reordering operator `matrixReorder` (`Λ_{(n,q)}^{(p,r)}`) -/

/-- The rectangular matrix reordering operator `Λ_{(n,q)}^{(p,r)}` sending a block matrix
`S : Matrix (p × n) (r × q) R` to `Matrix (q × n) (r × p) R` whose `(j, i)`-th column is the
column-stacking vectorization `(kroneckerBlock S i j).vec`, i.e.,
`lk, ji ↦ S (ji.2, lk.2) (ji.1, lk.1)`. -/
def matrixReorder {p n r q R : Type*} (S : Matrix (p × n) (r × q) R) : Matrix (q × n) (r × p) R :=
  Matrix.of fun lk ji ↦ S (ji.2, lk.2) (ji.1, lk.1)

section MatrixReorderBasic
variable {p n r q R S₀ : Type*}

/-- Definitional expansion of `matrixReorder`. -/
theorem matrixReorder_def (S : Matrix (p × n) (r × q) R) :
    matrixReorder S = Matrix.of fun lk ji ↦ S (ji.2, lk.2) (ji.1, lk.1) := by rfl

@[simp, grind =] theorem matrixReorder_apply (S : Matrix (p × n) (r × q) R) (lk : q × n)
    (ji : r × p) : matrixReorder S lk ji = S (ji.2, lk.2) (ji.1, lk.1) := by rfl

/-- Applying `matrixReorder` twice returns the original matrix:
`Λ_{(n,p)}^{(q,r)} (Λ_{(n,q)}^{(p,r)} S) = S`. -/
@[simp, grind =] theorem matrixReorder_matrixReorder (S : Matrix (p × n) (r × q) R) :
    matrixReorder (matrixReorder S) = S := by ext ⟨i, k⟩ ⟨j, l⟩; rfl

/-- `matrixReorder` is bijective between `Matrix (p × n) (r × q) R` and
`Matrix (q × n) (r × p) R`. -/
theorem matrixReorder_bijective :
    Function.Bijective (matrixReorder : Matrix (p × n) (r × q) R → Matrix (q × n) (r × p) R) :=
  ⟨fun S₁ S₂ h ↦ by rw [← matrixReorder_matrixReorder S₁, h, matrixReorder_matrixReorder],
    fun R_mat ↦ ⟨matrixReorder R_mat, matrixReorder_matrixReorder R_mat⟩⟩

@[simp] theorem matrixReorder_inj {S₁ S₂ : Matrix (p × n) (r × q) R} :
    matrixReorder S₁ = matrixReorder S₂ ↔ S₁ = S₂ := matrixReorder_bijective.injective.eq_iff

/-- When `p = q` (in particular when `n = p = q = r`), `matrixReorder` is an involution on
`Matrix (p × n) (r × p) R`. -/
theorem matrixReorder_involutive :
    Function.Involutive (matrixReorder : Matrix (p × n) (r × p) R → Matrix (p × n) (r × p) R) :=
  matrixReorder_matrixReorder

@[simp, grind =] theorem matrixReorder_zero [Zero R] :
    matrixReorder (0 : Matrix (p × n) (r × q) R) = 0 := by ext lk ji; rfl

@[simp, grind =] theorem matrixReorder_add [Add R] (S₁ S₂ : Matrix (p × n) (r × q) R) :
    matrixReorder (S₁ + S₂) = matrixReorder S₁ + matrixReorder S₂ := by ext lk ji; rfl

@[simp, grind =] theorem matrixReorder_sub [Sub R] (S₁ S₂ : Matrix (p × n) (r × q) R) :
    matrixReorder (S₁ - S₂) = matrixReorder S₁ - matrixReorder S₂ := by ext lk ji; rfl

@[simp, grind =] theorem matrixReorder_neg [Neg R] (S : Matrix (p × n) (r × q) R) :
    matrixReorder (-S) = -matrixReorder S := by ext lk ji; rfl

@[simp, grind =] theorem matrixReorder_smul [SMul S₀ R] (c : S₀)
    (S : Matrix (p × n) (r × q) R) : matrixReorder (c • S) = c • matrixReorder S := by
  ext lk ji; rfl

/-- `matrixReorder` commutes with finite sums. -/
theorem matrixReorder_sum {ι : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → Matrix (p × n) (r × q) R) :
    matrixReorder (∑ a ∈ s, f a) = ∑ a ∈ s, matrixReorder (f a) := by
  ext lk ji; simp [Matrix.sum_apply]

/-- `matrixReorder` commutes with entrywise `Matrix.map`. -/
theorem matrixReorder_map (S : Matrix (p × n) (r × q) R) (f : R → S₀) :
    matrixReorder (S.map f) = (matrixReorder S).map f := by ext lk ji; rfl

/-- Column `(j, i)` of `matrixReorder S` is the column-stacking vectorization
`(kroneckerBlock S i j).vec`. -/
@[simp, grind =]
theorem col_matrixReorder (S : Matrix (p × n) (r × q) R) (ji : r × p) :
    (matrixReorder S).col ji = (kroneckerBlock S ji.2 ji.1).vec := by
  ext ⟨l, k⟩; simp [vec]

end MatrixReorderBasic

/-- The matrix reordering `matrixReorder` bundled as an `R`-linear equivalence
`Matrix (p × n) (r × q) R ≃ₗ[R] Matrix (q × n) (r × p) R`. -/
def matrixReorderLinearEquiv (R p n r q : Type*) [Semiring R] :
    Matrix (p × n) (r × q) R ≃ₗ[R] Matrix (q × n) (r × p) R where
  toFun := matrixReorder
  invFun := matrixReorder
  map_add' := matrixReorder_add
  map_smul' := matrixReorder_smul
  left_inv := matrixReorder_matrixReorder
  right_inv := matrixReorder_matrixReorder

section MatrixReorderEquiv
variable {R p n r q : Type*} [Semiring R]

/-- Definitional expansion of `matrixReorderLinearEquiv`. -/
theorem matrixReorderLinearEquiv_def :
    matrixReorderLinearEquiv R p n r q =
      { toFun := matrixReorder, invFun := matrixReorder,
        map_add' := matrixReorder_add, map_smul' := matrixReorder_smul,
        left_inv := matrixReorder_matrixReorder,
        right_inv := matrixReorder_matrixReorder } := by rfl

/-- The underlying map of `matrixReorderLinearEquiv R p n r q` is `matrixReorder`. -/
theorem coe_matrixReorderLinearEquiv :
    ⇑(matrixReorderLinearEquiv R p n r q) = matrixReorder := by rfl

@[simp, grind =] theorem matrixReorderLinearEquiv_apply (S : Matrix (p × n) (r × q) R) :
    matrixReorderLinearEquiv R p n r q S = matrixReorder S := by rfl

@[simp, grind =] theorem matrixReorderLinearEquiv_symm_apply (R_mat : Matrix (q × n) (r × p) R) :
    (matrixReorderLinearEquiv R p n r q).symm R_mat = matrixReorder R_mat := by rfl

/-- The inverse of the linear equivalence `Λ_{(n,q)}^{(p,r)}` is `Λ_{(n,p)}^{(q,r)}`, i.e.,
`(matrixReorderLinearEquiv R p n r q).symm = matrixReorderLinearEquiv R q n r p`. -/
theorem matrixReorderLinearEquiv_symm :
    (matrixReorderLinearEquiv R p n r q).symm = matrixReorderLinearEquiv R q n r p := by rfl

/-- Defining action of `matrixReorder S` on a basis pure tensor
`kroneckerVec (Pi.single j 1) (Pi.single i 1)`: returns `(kroneckerBlock S i j).vec`. -/
@[grind =]
theorem matrixReorder_mulVec_kroneckerVec_single [Fintype r] [Fintype p]
    [DecidableEq r] [DecidableEq p] (S : Matrix (p × n) (r × q) R) (i : p) (j : r) :
    matrixReorder S *ᵥ kroneckerVec (Pi.single j 1) (Pi.single i 1) =
      (kroneckerBlock S i j).vec := by
  rw [kroneckerVec_single_one_single_one, mulVec_single_one, col_matrixReorder]

/-- Recovering the `(i, j)`-block of `matrixReorder R_mat` via inverse vectorization of
`R_mat *ᵥ kroneckerVec (Pi.single j 1) (Pi.single i 1)`. -/
theorem kroneckerBlock_matrixReorder [Fintype r] [Fintype p] [DecidableEq r] [DecidableEq p]
    (R_mat : Matrix (q × n) (r × p) R) (i : p) (j : r) :
    kroneckerBlock (matrixReorder R_mat) i j =
      (vecLinearEquiv R n q).symm (R_mat *ᵥ kroneckerVec (Pi.single j 1) (Pi.single i 1)) := by
  have h := matrixReorder_mulVec_kroneckerVec_single (matrixReorder R_mat) i j
  rw [matrixReorder_matrixReorder] at h
  rw [h, vecLinearEquiv_symm_vec]

/-- Inverse block-recovery formula for `(matrixReorderLinearEquiv R p n r q).symm R_mat`: its
`(i, j)`-block is `(vecLinearEquiv R n q).symm (R_mat *ᵥ (e_j ⊗ e_i))`. -/
theorem kroneckerBlock_matrixReorder_symm [Fintype r] [Fintype p] [DecidableEq r] [DecidableEq p]
    (R_mat : Matrix (q × n) (r × p) R) (i : p) (j : r) :
    kroneckerBlock ((matrixReorderLinearEquiv R p n r q).symm R_mat) i j =
      (vecLinearEquiv R n q).symm (R_mat *ᵥ kroneckerVec (Pi.single j 1) (Pi.single i 1)) :=
  kroneckerBlock_matrixReorder R_mat i j

end MatrixReorderEquiv

section MatrixReorderAction
variable {R p n r q : Type*} [CommSemiring R] [Fintype p] [Fintype r]

/-- Action of `matrixReorder S` on a pure tensor vector `kroneckerVec z x` as the vectorization of
`∑ i, ∑ j, (x i * z j) • kroneckerBlock S i j`. -/
theorem matrixReorder_mulVec_kroneckerVec (S : Matrix (p × n) (r × q) R)
    (z : r → R) (x : p → R) :
    matrixReorder S *ᵥ kroneckerVec z x =
      (∑ i : p, ∑ j : r, (x i * z j) • kroneckerBlock S i j).vec := by
  ext ⟨l, k⟩
  simp only [mulVec, dotProduct, matrixReorder_apply, kroneckerVec_apply, Fintype.sum_prod_type,
    vec, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kroneckerBlock_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Action of `matrixReorder S` on `kroneckerVec z x` expressed via `vecKroneckerId`:
`matrixReorder S *ᵥ kroneckerVec z x = ((vecKroneckerId n x)ᵀ * S * vecKroneckerId q z).vec`. -/
theorem matrixReorder_mulVec_kroneckerVec_eq_vec [Fintype n] [Fintype q]
    [DecidableEq n] [DecidableEq q]
    (S : Matrix (p × n) (r × q) R) (z : r → R) (x : p → R) :
    matrixReorder S *ᵥ kroneckerVec z x =
      ((vecKroneckerId n x)ᵀ * S * vecKroneckerId q z).vec := by
  rw [matrixReorder_mulVec_kroneckerVec, transpose_vecKroneckerId_mul_mul_vecKroneckerId]

end MatrixReorderAction

/-! ### 2. Outer-product / Kronecker duality, bilinear identities, and entrywise / Hermitian laws -/

section DiadAndBilinear

/-- Reordering the outer product `vecMulVec B.vec A.vec` of vectorized matrices `B : Matrix n p R`
and `A : Matrix q r R` over a commutative magma produces `A ⊗ₖ B`. -/
@[simp, grind =]
theorem matrixReorder_vecMulVec_vec {R p n r q : Type*} [CommMagma R]
    (A : Matrix q r R) (B : Matrix n p R) :
    matrixReorder (vecMulVec B.vec A.vec) = A ⊗ₖ B := by
  ext ⟨l, k⟩ ⟨j, i⟩
  exact mul_comm (B k i) (A l j)

/-- Reordering a Kronecker product `A ⊗ₖ B` for `A : Matrix p r R` and `B : Matrix n q R` over a
commutative magma produces the outer product `vecMulVec B.vec A.vec`. -/
@[simp, grind =]
theorem matrixReorder_kronecker {R p n r q : Type*} [CommMagma R]
    (A : Matrix p r R) (B : Matrix n q R) :
    matrixReorder (A ⊗ₖ B) = vecMulVec B.vec A.vec := by
  ext ⟨l, k⟩ ⟨j, i⟩
  exact mul_comm (A i j) (B k l)

/-- Pure-tensor bilinear exchange identity for `matrixReorder`:
`(z' ⊗ x') ⬝ᵥ (matrixReorder S *ᵥ (z ⊗ x)) = (x ⊗ x') ⬝ᵥ (S *ᵥ (z ⊗ z'))`. -/
theorem kroneckerVec_dotProduct_matrixReorder_mulVec {R p n r q : Type*} [CommSemiring R]
    [Fintype p] [Fintype n] [Fintype r] [Fintype q]
    (S : Matrix (p × n) (r × q) R) (z : r → R) (z' : q → R) (x : p → R) (x' : n → R) :
    kroneckerVec z' x' ⬝ᵥ (matrixReorder S *ᵥ kroneckerVec z x) =
      kroneckerVec x x' ⬝ᵥ (S *ᵥ kroneckerVec z z') := by
  simp only [dotProduct, mulVec, matrixReorder_apply, kroneckerVec_apply, Fintype.sum_prod_type,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

private lemma kroneckerVec_single_dotProduct_mulVec_single
    {R α β n r : Type*} [CommSemiring R] [Fintype α] [Fintype β] [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r]
    (M : Matrix (α × n) (r × β) R) (u : α → R) (v : β → R) (k : n) (j : r) :
    kroneckerVec u (Pi.single k 1) ⬝ᵥ (M *ᵥ kroneckerVec (Pi.single j 1) v) =
      ((vecKroneckerId n u)ᵀ * M * idKroneckerVec r v) k j := by
  rw [← vecKroneckerId_mulVec, ← idKroneckerVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec,
    mulVec_mulVec, mulVec_mulVec, mulVec_single_one, single_dotProduct, one_mul]
  rfl

/-- Operator-block exchange identity for `matrixReorder`:
`(z' ⊗ I_n)ᵀ * matrixReorder S * (I_r ⊗ x) = (x ⊗ I_n)ᵀ * S * (I_r ⊗ z')`. -/
theorem transpose_vecKroneckerId_mul_matrixReorder_mul_idKroneckerVec
    {R p n r q : Type*} [CommSemiring R] [Fintype p] [Fintype n] [Fintype r] [Fintype q]
    [DecidableEq n] [DecidableEq r]
    (S : Matrix (p × n) (r × q) R) (z' : q → R) (x : p → R) :
    (vecKroneckerId n z')ᵀ * matrixReorder S * idKroneckerVec r x =
      (vecKroneckerId n x)ᵀ * S * idKroneckerVec r z' := by
  ext k j
  rw [← kroneckerVec_single_dotProduct_mulVec_single,
    ← kroneckerVec_single_dotProduct_mulVec_single]
  exact kroneckerVec_dotProduct_matrixReorder_mulVec S (Pi.single j 1) z' x (Pi.single k 1)

/-- Entrywise block characterization of `R_mat = matrixReorder S`: holds if and only if
`kroneckerBlock S i j k l = kroneckerBlock R_mat l j k i` for all `i`, `j`, `k`, `l`. -/
theorem eq_matrixReorder_iff_kroneckerBlock {p n r q R : Type*}
    (S : Matrix (p × n) (r × q) R) (R_mat : Matrix (q × n) (r × p) R) :
    R_mat = matrixReorder S ↔
      ∀ (i : p) (j : r) (k : n) (l : q),
        kroneckerBlock S i j k l = kroneckerBlock R_mat l j k i := by
  constructor
  · rintro rfl i j k l
    simp
  · intro h
    ext ⟨l, k⟩ ⟨j, i⟩
    simpa using (h i j k l).symm

end DiadAndBilinear

section HermitianCharacterization

/-- Entrywise characterization of when `matrixReorder S : Matrix (q × n) (q × n) R` is Hermitian
for `S : Matrix (n × n) (q × q) R`: holds if and only if
`kroneckerBlock S i j k l = star (kroneckerBlock S k l i j)` for all `i, k : n` and `j, l : q`. -/
theorem isHermitian_matrixReorder_iff_kroneckerBlock {n q R : Type*} [Star R]
    (S : Matrix (n × n) (q × q) R) :
    (matrixReorder S).IsHermitian ↔
      ∀ (i k : n) (j l : q), kroneckerBlock S i j k l = star (kroneckerBlock S k l i j) := by
  rw [IsHermitian.ext_iff]
  constructor
  · intro h i k j l
    simpa using (h (l, k) (j, i)).symm
  · intro h ⟨l, k⟩ ⟨j, i⟩
    simpa using (h i k j l).symm

/-- Entrywise characterization of the canonical-shuffle conjugation identity
`S.map star = kroneckerComm R n n * S * kroneckerComm R q q`. -/
theorem map_star_eq_kroneckerComm_mul_iff_kroneckerBlock {n q R : Type*} [Semiring R] [Star R]
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    (S : Matrix (n × n) (q × q) R) :
    S.map star = kroneckerComm R n n * S * kroneckerComm R q q ↔
      ∀ (i k : n) (j l : q), kroneckerBlock S i j k l = star (kroneckerBlock S k l i j) := by
  rw [kroneckerComm_mul_mul_kroneckerComm]
  constructor
  · intro h i k j l
    simpa using (congr_fun₂ h (k, i) (l, j)).symm
  · intro h
    ext ⟨k, i⟩ ⟨l, j⟩
    simpa using (h i k j l).symm

/-- `matrixReorder S` is Hermitian if and only if
`S.map star = kroneckerComm R n n * S * kroneckerComm R q q`. -/
theorem isHermitian_matrixReorder_iff_map_star_eq_kroneckerComm_mul {n q R : Type*}
    [Semiring R] [Star R] [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    (S : Matrix (n × n) (q × q) R) :
    (matrixReorder S).IsHermitian ↔
      S.map star = kroneckerComm R n n * S * kroneckerComm R q q :=
  (isHermitian_matrixReorder_iff_kroneckerBlock S).trans
    (map_star_eq_kroneckerComm_mul_iff_kroneckerBlock S).symm

/-- Equivalence (`List.TFAE`) of `(matrixReorder S).IsHermitian`, the canonical-shuffle equation
`S.map star = kroneckerComm R n n * S * kroneckerComm R q q`, and the entrywise block symmetry
`∀ i k j l, kroneckerBlock S i j k l = star (kroneckerBlock S k l i j)`. -/
theorem isHermitian_matrixReorder_tfae {n q R : Type*} [Semiring R] [Star R]
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    (S : Matrix (n × n) (q × q) R) :
    [(matrixReorder S).IsHermitian,
      S.map star = kroneckerComm R n n * S * kroneckerComm R q q,
      ∀ (i k : n) (j l : q),
        kroneckerBlock S i j k l = star (kroneckerBlock S k l i j)].TFAE := by
  tfae_have 1 ↔ 3 := isHermitian_matrixReorder_iff_kroneckerBlock S
  tfae_have 2 ↔ 3 := map_star_eq_kroneckerComm_mul_iff_kroneckerBlock S
  tfae_finish

end HermitianCharacterization

/-! ### 3. Two-sided Kronecker multiplication, swap permutations, and discrepancy counterexample -/

section KroneckerAndSwapPermutations

/-- General rectangular two-sided Kronecker multiplication law for `matrixReorder`:
`matrixReorder ((A ⊗ₖ B) * S * (C ⊗ₖ D)) = (Dᵀ ⊗ₖ B) * matrixReorder S * (C ⊗ₖ Aᵀ)`. -/
theorem matrixReorder_kronecker_mul_kronecker {R p p' n n' r r' q q' : Type*} [CommSemiring R]
    [Fintype p] [Fintype n] [Fintype r] [Fintype q]
    (A : Matrix p' p R) (B : Matrix n' n R) (C : Matrix r r' R) (D : Matrix q q' R)
    (S : Matrix (p × n) (r × q) R) :
    matrixReorder ((A ⊗ₖ B) * S * (C ⊗ₖ D)) =
      (Dᵀ ⊗ₖ B) * matrixReorder S * (C ⊗ₖ Aᵀ) := by
  ext ⟨l', k'⟩ ⟨j', i'⟩
  simp only [matrixReorder_apply, Matrix.mul_apply, kronecker_apply, transpose_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma swap_apply_eq_ite {R α : Type*} [Zero R] [One R] [DecidableEq α]
    (a b x y : α) :
    swap R a b x y = if Equiv.swap a b x = y then 1 else 0 := by
  simp [swap, Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv_apply]

private lemma swap_kronecker_swap_eq_toMatrix {R α β : Type*} [MulZeroOneClass R]
    [DecidableEq α] [DecidableEq β] (a₁ a₂ : α) (b₁ b₂ : β) :
    swap R a₁ a₂ ⊗ₖ swap R b₁ b₂ =
      ((Equiv.swap a₁ a₂).prodCongr (Equiv.swap b₁ b₂)).toPEquiv.toMatrix := by
  ext ⟨x, u⟩ ⟨y, v⟩
  simp only [kronecker_apply, swap_apply_eq_ite, PEquiv.toMatrix, Equiv.toPEquiv_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Option.mem_def, Option.some.injEq, Prod.mk.injEq,
    of_apply]
  by_cases h : Equiv.swap a₁ a₂ x = y <;> simp [h]

private lemma swap_kronecker_swap_mul_mul_swap_kronecker_swap
    {R α β γ δ : Type*} [Semiring R] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (a₁ a₂ : α) (b₁ b₂ : β) (c₁ c₂ : γ) (d₁ d₂ : δ) (M : Matrix (α × β) (γ × δ) R) :
    (swap R a₁ a₂ ⊗ₖ swap R b₁ b₂) * M * (swap R c₁ c₂ ⊗ₖ swap R d₁ d₂) =
      M.submatrix ((Equiv.swap a₁ a₂).prodCongr (Equiv.swap b₁ b₂))
        ((Equiv.swap c₁ c₂).prodCongr (Equiv.swap d₁ d₂)) := by
  have hsymm :
      ((Equiv.swap c₁ c₂).prodCongr (Equiv.swap d₁ d₂)).symm =
        (Equiv.swap c₁ c₂).prodCongr (Equiv.swap d₁ d₂) := by
    ext ⟨x, y⟩ <;> simp
  rw [swap_kronecker_swap_eq_toMatrix, swap_kronecker_swap_eq_toMatrix,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, hsymm, submatrix_submatrix,
    Function.id_comp, Function.comp_id]

/-- Repaired block/within-block swap permutation law for `matrixReorder`: swapping block
rows `k₁, k₂ : p`, within-block rows `i₁, i₂ : n`, block columns `l₁, l₂ : r`, and within-block
columns `j₁, j₂ : q` transforms `matrixReorder S` by `swap R j₁ j₂ ⊗ₖ swap R i₁ i₂` on the left
and `swap R l₁ l₂ ⊗ₖ swap R k₁ k₂` on the right. -/
theorem matrixReorder_swap_kronecker_mul {R p n r q : Type*} [Semiring R]
    [Fintype p] [Fintype n] [Fintype r] [Fintype q]
    [DecidableEq p] [DecidableEq n] [DecidableEq r] [DecidableEq q]
    (S : Matrix (p × n) (r × q) R) (i₁ i₂ : n) (j₁ j₂ : q) (k₁ k₂ : p) (l₁ l₂ : r) :
    matrixReorder ((swap R k₁ k₂ ⊗ₖ swap R i₁ i₂) * S * (swap R l₁ l₂ ⊗ₖ swap R j₁ j₂)) =
      (swap R j₁ j₂ ⊗ₖ swap R i₁ i₂) * matrixReorder S * (swap R l₁ l₂ ⊗ₖ swap R k₁ k₂) := by
  rw [swap_kronecker_swap_mul_mul_swap_kronecker_swap,
    swap_kronecker_swap_mul_mul_swap_kronecker_swap]
  ext ⟨l, k⟩ ⟨j, i⟩; rfl

/-- Explicit `Fin 2` witness over any nontrivial semiring `R` refuting the unswapped Kronecker
factor order `(swap R i₁ i₂ ⊗ₖ swap R k₁ k₂) * S * (swap R j₁ j₂ ⊗ₖ swap R l₁ l₂)` with
`S = single 0 0 1 ⊗ₖ single 0 0 1`, `i₁ = 0, i₂ = 1`, and `j₁ = j₂ = k₁ = k₂ = l₁ = l₂ = 0`. -/
theorem matrixReorder_swap_kronecker_literal_ne (R : Type*) [Semiring R] [Nontrivial R] :
    let S : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
      Matrix.single (0 : Fin 2) 0 (1 : R) ⊗ₖ Matrix.single (0 : Fin 2) 0 (1 : R)
    matrixReorder
        ((swap R (0 : Fin 2) 1 ⊗ₖ swap R (0 : Fin 2) 0) * S *
          (swap R (0 : Fin 2) 0 ⊗ₖ swap R (0 : Fin 2) 0)) ≠
      (swap R (0 : Fin 2) 1 ⊗ₖ swap R (0 : Fin 2) 0) * matrixReorder S *
        (swap R (0 : Fin 2) 0 ⊗ₖ swap R (0 : Fin 2) 0) := by
  intro S h
  rw [swap_kronecker_swap_mul_mul_swap_kronecker_swap,
    swap_kronecker_swap_mul_mul_swap_kronecker_swap] at h
  have h01 := congr_fun₂ h ((0 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (1 : Fin 2))
  simp only [S, matrixReorder_apply, submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.swap_self, Equiv.refl_apply, single_kronecker_single, mul_one] at h01
  have hswap1 : Equiv.swap (0 : Fin 2) 1 1 = 0 := Equiv.swap_apply_right 0 1
  have hswap0 : Equiv.swap (0 : Fin 2) 1 0 = 1 := Equiv.swap_apply_left 0 1
  rw [hswap1, hswap0, single_apply_same] at h01
  have hne : ((0 : Fin 2), (0 : Fin 2)) ≠ ((1 : Fin 2), (0 : Fin 2)) := by decide
  rw [single_apply_of_row_ne hne] at h01
  exact one_ne_zero h01

/-- Over any nontrivial semiring `R`, there exist `S : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R`
and indices `i₁, i₂, j₁, j₂, k₁, k₂, l₁, l₂ : Fin 2` for which the unswapped Kronecker permutation
formula fails. -/
theorem exists_counterexample_blockPerms_literal (R : Type*) [Semiring R] [Nontrivial R] :
    ∃ (S : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) (i₁ i₂ j₁ j₂ k₁ k₂ l₁ l₂ : Fin 2),
      matrixReorder ((swap R i₁ i₂ ⊗ₖ swap R k₁ k₂) * S * (swap R j₁ j₂ ⊗ₖ swap R l₁ l₂)) ≠
        (swap R i₁ i₂ ⊗ₖ swap R j₁ j₂) * matrixReorder S * (swap R k₁ k₂ ⊗ₖ swap R l₁ l₂) :=
  ⟨Matrix.single 0 0 1 ⊗ₖ Matrix.single 0 0 1, 0, 1, 0, 0, 0, 0, 0, 0,
    matrixReorder_swap_kronecker_literal_ne R⟩

/-- Concrete `Fin 2` counterexample over `ℂ` to the unswapped Kronecker factor order in the
block-permutation formula. -/
theorem exists_counterexample_blockPerms_literal_complex :
    ∃ (S : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (i₁ i₂ j₁ j₂ k₁ k₂ l₁ l₂ : Fin 2),
      matrixReorder ((swap ℂ i₁ i₂ ⊗ₖ swap ℂ k₁ k₂) * S * (swap ℂ j₁ j₂ ⊗ₖ swap ℂ l₁ l₂)) ≠
        (swap ℂ i₁ i₂ ⊗ₖ swap ℂ j₁ j₂) * matrixReorder S * (swap ℂ k₁ k₂ ⊗ₖ swap ℂ l₁ l₂) :=
  exists_counterexample_blockPerms_literal ℂ

/-- Concrete `Fin 2` counterexample over `ℝ` to the unswapped Kronecker factor order in the
block-permutation formula. -/
theorem exists_counterexample_blockPerms_literal_real :
    ∃ (S : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) (i₁ i₂ j₁ j₂ k₁ k₂ l₁ l₂ : Fin 2),
      matrixReorder ((swap ℝ i₁ i₂ ⊗ₖ swap ℝ k₁ k₂) * S * (swap ℝ j₁ j₂ ⊗ₖ swap ℝ l₁ l₂)) ≠
        (swap ℝ i₁ i₂ ⊗ₖ swap ℝ j₁ j₂) * matrixReorder S * (swap ℝ k₁ k₂ ⊗ₖ swap ℝ l₁ l₂) :=
  exists_counterexample_blockPerms_literal ℝ

/-- Simultaneous block/within-block row swap `swap R i₁ i₂ ⊗ₖ swap R i₁ i₂` and column swap
`swap R j₁ j₂ ⊗ₖ swap R j₁ j₂` on `S : Matrix (n × n) (q × q) R` preserves Hermitianness of
`matrixReorder S`. -/
theorem isHermitian_matrixReorder_swap_iff {R n q : Type*} [Semiring R] [Star R]
    [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q]
    (S : Matrix (n × n) (q × q) R) (i₁ i₂ : n) (j₁ j₂ : q) :
    (matrixReorder S).IsHermitian ↔
      (matrixReorder
        ((swap R i₁ i₂ ⊗ₖ swap R i₁ i₂) * S * (swap R j₁ j₂ ⊗ₖ swap R j₁ j₂))).IsHermitian := by
  rw [matrixReorder_swap_kronecker_mul, swap_kronecker_swap_mul_mul_swap_kronecker_swap,
    isHermitian_submatrix_equiv]

/-- Simultaneous block/within-block row swap `swap R i₁ i₂ ⊗ₖ swap R i₁ i₂` and column swap
`swap R j₁ j₂ ⊗ₖ swap R j₁ j₂` on `S : Matrix (n × n) (q × q) R` preserves positive
semidefiniteness of `matrixReorder S`. -/
theorem posSemidef_matrixReorder_swap_iff {R n q : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q]
    (S : Matrix (n × n) (q × q) R) (i₁ i₂ : n) (j₁ j₂ : q) :
    (matrixReorder S).PosSemidef ↔
      (matrixReorder
        ((swap R i₁ i₂ ⊗ₖ swap R i₁ i₂) * S * (swap R j₁ j₂ ⊗ₖ swap R j₁ j₂))).PosSemidef := by
  rw [matrixReorder_swap_kronecker_mul, swap_kronecker_swap_mul_mul_swap_kronecker_swap,
    posSemidef_submatrix_equiv]

end KroneckerAndSwapPermutations

end Papers.arxiv_2103_14500
