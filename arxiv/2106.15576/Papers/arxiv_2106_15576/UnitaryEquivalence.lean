module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard A. Blair, H Shelton Jacinto, Paul M.
   Alsing, "Interaction of Multiple Tensor Product Operators of the Same Type: an Introduction",
   arXiv:2106.15576 (v1), https://arxiv.org/abs/2106.15576. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2106_15576.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Ordered-Basis Tensor Product Operators, Unitary Equivalence, and Localizability

This module formalizes the general structural results of Sections 2.2, 3, and 4 of Blair,
Jacinto, and Alsing (`arXiv:2106.15576v1`) under standard Lean axioms:

1. **Ordered orthonormal basis construction (Section 2.2)**: constructing a Hilbert-space tensor
   product operator `basisTensorProductOp b₁ b₂ b γ` from ordered orthonormal bases of $H_1, H_2,
   H$ and a lexicographic order isomorphism $\gamma : (\iota_1 \times_{\mathrm{lex}} \iota_2)
   \simeq_o \iota$, proving the multiplicative dimension constraint, establishing the bijection
   `orthonormalBasisEquivHilbertTensorProductOp` between ordered orthonormal bases of $H$ and
   Hilbert-space tensor product operators for fixed $b_1, b_2, \gamma$, and deriving the Kronecker
   product matrix representation of `opTensor`.
2. **Unitary relationship and circuit equivalence (Section 3)**: proving existence, uniqueness,
   basis determination, and Kronecker conjugation for the unitary transition operator relating two
   tensor product operators of the same type, together with the equivalence between changing tensor
   product operators and applying unitary similarity transformations across single operators and
   multi-gate quantum circuits (`evolveCircuit`).
3. **Localizability invariance and non-localizability criterion (Section 4)**: proving that
   `IsLocalizableOp t A` is equivalent to locality with respect to some Hilbert-space tensor
   product operator $t'$ of the same type (hence independent of $t$), establishing trace
   multiplicativity `trace_opTensor`, and proving that no trace-$2$ involution on a $2 \times 2$
   bipartite system is localizable (`not_isLocalizableOp_of_sq_eq_id_of_trace_eq_two`).

## Main declarations

* `Papers.arxiv_2106_15576.basisTensorProductOp`: bilinear tensor product operator induced by
  ordered orthonormal bases `b₁`, `b₂`, `b` and a lexicographic order isomorphism `γ`.
* `Papers.arxiv_2106_15576.isHilbertTensorProductOp_basisTensorProductOp`: proof that
  `basisTensorProductOp b₁ b₂ b γ` satisfies the basis-independent `IsHilbertTensorProductOp`
  axioms.
* `Papers.arxiv_2106_15576.orthonormalBasisEquivHilbertTensorProductOp`: bijection between
  ordered orthonormal bases of $H$ and Hilbert-space tensor product operators $H_1 \times H_2 \to
  H$ for fixed $b_1, b_2, \gamma$.
* `Papers.arxiv_2106_15576.toMatrix_opTensor_basisTensorProductOp`: Kronecker matrix
  representation of `opTensor (basisTensorProductOp b₁ b₂ b γ) L₁ L₂` in the basis `b`.
* `Papers.arxiv_2106_15576.existsUnique_isometryEquiv_comp`,
  `Papers.arxiv_2106_15576.lem1_existsUnique_unitary`,
  `Papers.arxiv_2106_15576.lem1_unique_on_basis`,
  `Papers.arxiv_2106_15576.lem1_opTensor_unitary_conj`: unitary transition existence,
  uniqueness, basis characterization, and operator conjugation.
* `Papers.arxiv_2106_15576.cor_lem1_local_iff`,
  `Papers.arxiv_2106_15576.cor_lem1_conj_apply`,
  `Papers.arxiv_2106_15576.evolveCircuit_map_unitary_conj`: equivalence between tensor product
  operator change and unitary similarity for operators and gate sequences.
* `Papers.arxiv_2106_15576.isLocalizableOp_iff_exists_hilbertTensorProductOp`,
  `Papers.arxiv_2106_15576.isLocalizableOp_iff_of_hilbertTensorProductOp`,
  `Papers.arxiv_2106_15576.trace_opTensor`,
  `Papers.arxiv_2106_15576.not_isLocalizableOp_of_sq_eq_id_of_trace_eq_two`: localizability
  invariance and trace-$2$ involution non-localizability on two-qubit-sized factors.

## Source correspondence

* `MultipleTensorProductOps.tex`, Section 2.2 (``, lines 218–220 and 319):
  `basisTensorProductOp`, `card_eq_mul_of_lexOrderIso`,
  `finrank_eq_mul_of_isVectorTensorProductOp`, `isHilbertTensorProductOp_basisTensorProductOp`,
  `orthonormalBasisOfHilbertTensorProductOp`, `orthonormalBasisEquivHilbertTensorProductOp`,
  `toMatrix_opTensor_basisTensorProductOp`.
* `MultipleTensorProductOps.tex`, Section 3 (``, ``, ``,
  ``, ``, ``, ``, lines 353–408):
  `existsUnique_isometryEquiv_comp`, `lem1_existsUnique_unitary`, `lem1_unique_on_basis`,
  `transitionIsometryEquiv_conj_opTensor`, `lem1_opTensor_unitary_conj`, `cor_lem1_local_iff`,
  `cor_lem1_conj_apply`, `evolveCircuit`, `evolveCircuit_map_unitary_conj`.
* `MultipleTensorProductOps.tex`, Section 4 (``, lines 441–458):
  `isLocalizableOp_iff_exists_hilbertTensorProductOp`,
  `isLocalizableOp_iff_of_hilbertTensorProductOp`, `trace_opTensor`,
  `not_isLocalizableOp_of_sq_eq_id_of_trace_eq_two`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section 4.1 notes.
-/

public section

namespace Papers.arxiv_2106_15576

open scoped TensorProduct InnerProductSpace

universe u₁ u₂ u v₁ v₂ v

/-! ### Matrix Entry Helper for Orthonormal Bases -/

private lemma toMatrix_orthonormalBasis_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : OrthonormalBasis ι ℂ E) (f : E →ₗ[ℂ] E) (i j : ι) :
    LinearMap.toMatrix b.toBasis b.toBasis f i j = ⟪b i, f (b j)⟫_ℂ := by
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply]

/-! ### Ordered Orthonormal Basis Construction and Correspondence -/

section OrderedBasisConstruction

/-- Target finite-dimensionality induced by a vector-space tensor product operator out of
finite-dimensional complex vector spaces. -/
theorem IsVectorTensorProductOp.finiteDimensional
    {V₁ : Type u₁} {V₂ : Type u₂} {V : Type u}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V₁] [FiniteDimensional ℂ V₂]
    {t : V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] V} (ht : IsVectorTensorProductOp ℂ t) :
    FiniteDimensional ℂ V :=
  Module.Finite.equiv ht.tensorEquiv

/-- Multiplicative dimension constraint for any complex vector-space tensor product operator out
of finite-dimensional spaces. -/
theorem finrank_eq_mul_of_isVectorTensorProductOp
    {V₁ : Type u₁} {V₂ : Type u₂} {V : Type u}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V₁] [FiniteDimensional ℂ V₂]
    {t : V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] V} (ht : IsVectorTensorProductOp ℂ t) :
    Module.finrank ℂ V = Module.finrank ℂ V₁ * Module.finrank ℂ V₂ := by
  let b := ((Module.finBasis ℂ V₁).tensorProduct (Module.finBasis ℂ V₂)).map ht.tensorEquiv
  rw [Module.finrank_eq_card_basis b, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

variable {H₁ : Type u₁} {H₂ : Type u₂} {H : Type u}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι₁ : Type v₁} {ι₂ : Type v₂} {ι : Type v}
variable [Fintype ι₁] [Fintype ι₂] [Fintype ι]
variable [LinearOrder ι₁] [LinearOrder ι₂] [LinearOrder ι]

/-- Existence of a lexicographic order isomorphism `γ : (ι₁ ×ₗ ι₂) ≃o ι` forces the cardinality
of `ι` to equal the product of the cardinalities of `ι₁` and `ι₂`. -/
theorem card_eq_mul_of_lexOrderIso (γ : (ι₁ ×ₗ ι₂) ≃o ι) :
    Fintype.card ι = Fintype.card ι₁ * Fintype.card ι₂ :=
  (Fintype.card_congr (toLex.trans γ.toEquiv).symm).trans (Fintype.card_prod ι₁ ι₂)

/-- The bilinear operator `H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H` constructed from ordered orthonormal bases
`b₁, b₂, b` and a lexicographic order isomorphism `γ : (ι₁ ×ₗ ι₂) ≃o ι` by bilinear extension of
`(b₁ i, b₂ j) ↦ b (γ (toLex (i, j)))`. -/
noncomputable def basisTensorProductOp
    (b₁ : OrthonormalBasis ι₁ ℂ H₁) (b₂ : OrthonormalBasis ι₂ ℂ H₂)
    (b : OrthonormalBasis ι ℂ H) (γ : (ι₁ ×ₗ ι₂) ≃o ι) :
    H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H :=
  b₁.toBasis.constr ℂ fun i ↦ b₂.toBasis.constr ℂ fun j ↦ b (γ (toLex (i, j)))

lemma basisTensorProductOp_def
    (b₁ : OrthonormalBasis ι₁ ℂ H₁) (b₂ : OrthonormalBasis ι₂ ℂ H₂)
    (b : OrthonormalBasis ι ℂ H) (γ : (ι₁ ×ₗ ι₂) ≃o ι) :
    basisTensorProductOp b₁ b₂ b γ =
      b₁.toBasis.constr ℂ fun i ↦ b₂.toBasis.constr ℂ fun j ↦ b (γ (toLex (i, j))) := by
  rfl

@[simp]
lemma basisTensorProductOp_apply_basis
    (b₁ : OrthonormalBasis ι₁ ℂ H₁) (b₂ : OrthonormalBasis ι₂ ℂ H₂)
    (b : OrthonormalBasis ι ℂ H) (γ : (ι₁ ×ₗ ι₂) ≃o ι) (i : ι₁) (j : ι₂) :
    basisTensorProductOp b₁ b₂ b γ (b₁ i) (b₂ j) = b (γ (toLex (i, j))) := by
  have hi : b₁ i = b₁.toBasis i := (OrthonormalBasis.coe_toBasis b₁).symm ▸ rfl
  have hj : b₂ j = b₂.toBasis j := (OrthonormalBasis.coe_toBasis b₂).symm ▸ rfl
  rw [basisTensorProductOp_def, hi, hj, Module.Basis.constr_basis, Module.Basis.constr_basis]

/-- Uniqueness of the bilinear extension of `(b₁ i, b₂ j) ↦ b (γ (toLex (i, j)))`. -/
theorem eq_basisTensorProductOp_of_basis
    (b₁ : OrthonormalBasis ι₁ ℂ H₁) (b₂ : OrthonormalBasis ι₂ ℂ H₂)
    (b : OrthonormalBasis ι ℂ H) (γ : (ι₁ ×ₗ ι₂) ≃o ι)
    {t : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (ht : ∀ (i : ι₁) (j : ι₂), t (b₁ i) (b₂ j) = b (γ (toLex (i, j)))) :
    t = basisTensorProductOp b₁ b₂ b γ := by
  refine b₁.toBasis.ext fun i ↦ b₂.toBasis.ext fun j ↦ ?_
  simp [OrthonormalBasis.coe_toBasis, ht i j]

/-- Every operator constructed via `basisTensorProductOp` from ordered orthonormal bases and a
lexicographic order isomorphism satisfies the basis-independent `IsHilbertTensorProductOp`
axioms. -/
theorem isHilbertTensorProductOp_basisTensorProductOp
    (b₁ : OrthonormalBasis ι₁ ℂ H₁) (b₂ : OrthonormalBasis ι₂ ℂ H₂)
    (b : OrthonormalBasis ι ℂ H) (γ : (ι₁ ×ₗ ι₂) ≃o ι) :
    IsHilbertTensorProductOp (basisTensorProductOp b₁ b₂ b γ) := by
  let bTP : OrthonormalBasis ι ℂ (H₁ ⊗[ℂ] H₂) :=
    (b₁.tensorProduct b₂).reindex (toLex.trans γ.toEquiv)
  let e : (H₁ ⊗[ℂ] H₂) ≃ₗᵢ[ℂ] H := bTP.equiv b (Equiv.refl ι)
  let t' : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H := (TensorProduct.mk ℂ H₁ H₂).compr₂ e.toLinearEquiv.toLinearMap
  have ht' : t' = basisTensorProductOp b₁ b₂ b γ := by
    refine eq_basisTensorProductOp_of_basis b₁ b₂ b γ fun i j ↦ ?_
    have hbTP : bTP (γ (toLex (i, j))) = b₁ i ⊗ₜ[ℂ] b₂ j := by simp [bTP]
    calc
      t' (b₁ i) (b₂ j) = e (b₁ i ⊗ₜ[ℂ] b₂ j) := rfl
      _ = e (bTP (γ (toLex (i, j)))) := by rw [hbTP]
      _ = b (γ (toLex (i, j))) := by simp [e]
  refine isHilbertTensorProductOp_iff_exists_linearIsometryEquiv.mpr ⟨e, fun x y ↦ ?_⟩
  rw [← ht']
  rfl

/-- The ordered orthonormal basis of `H` associated with a Hilbert-space tensor product operator
`t : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H` relative to fixed ordered orthonormal bases `b₁, b₂` and lexicographic
order isomorphism `γ`. -/
noncomputable def orthonormalBasisOfHilbertTensorProductOp
    (b₁ : OrthonormalBasis ι₁ ℂ H₁) (b₂ : OrthonormalBasis ι₂ ℂ H₂)
    (γ : (ι₁ ×ₗ ι₂) ≃o ι) {t : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H} (ht : IsHilbertTensorProductOp t) :
    OrthonormalBasis ι ℂ H :=
  ((b₁.tensorProduct b₂).reindex (toLex.trans γ.toEquiv)).map ht.tensorIsometryEquiv

@[simp]
lemma orthonormalBasisOfHilbertTensorProductOp_apply
    (b₁ : OrthonormalBasis ι₁ ℂ H₁) (b₂ : OrthonormalBasis ι₂ ℂ H₂)
    (γ : (ι₁ ×ₗ ι₂) ≃o ι) {t : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (ht : IsHilbertTensorProductOp t) (k : ι) :
    orthonormalBasisOfHilbertTensorProductOp b₁ b₂ γ ht k =
      t (b₁ (ofLex (γ.symm k)).1) (b₂ (ofLex (γ.symm k)).2) := by
  simp [orthonormalBasisOfHilbertTensorProductOp, OrthonormalBasis.tensorProduct_apply']

lemma orthonormalBasisOfHilbertTensorProductOp_apply_lex
    (b₁ : OrthonormalBasis ι₁ ℂ H₁) (b₂ : OrthonormalBasis ι₂ ℂ H₂)
    (γ : (ι₁ ×ₗ ι₂) ≃o ι) {t : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (ht : IsHilbertTensorProductOp t) (i : ι₁) (j : ι₂) :
    orthonormalBasisOfHilbertTensorProductOp b₁ b₂ γ ht (γ (toLex (i, j))) = t (b₁ i) (b₂ j) := by
  simp

@[simp]
lemma basisTensorProductOp_orthonormalBasisOfHilbertTensorProductOp
    (b₁ : OrthonormalBasis ι₁ ℂ H₁) (b₂ : OrthonormalBasis ι₂ ℂ H₂)
    (γ : (ι₁ ×ₗ ι₂) ≃o ι) {t : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H} (ht : IsHilbertTensorProductOp t) :
    basisTensorProductOp b₁ b₂ (orthonormalBasisOfHilbertTensorProductOp b₁ b₂ γ ht) γ = t :=
  (eq_basisTensorProductOp_of_basis b₁ b₂
    (orthonormalBasisOfHilbertTensorProductOp b₁ b₂ γ ht) γ fun i j ↦ by simp).symm

@[simp]
lemma orthonormalBasisOfHilbertTensorProductOp_basisTensorProductOp
    (b₁ : OrthonormalBasis ι₁ ℂ H₁) (b₂ : OrthonormalBasis ι₂ ℂ H₂)
    (b : OrthonormalBasis ι ℂ H) (γ : (ι₁ ×ₗ ι₂) ≃o ι) :
    orthonormalBasisOfHilbertTensorProductOp b₁ b₂ γ
      (isHilbertTensorProductOp_basisTensorProductOp b₁ b₂ b γ) = b := by
  apply OrthonormalBasis.repr_injective
  ext v k
  have hk : γ (toLex ((ofLex (γ.symm k)).1, (ofLex (γ.symm k)).2)) = k := by simp
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
    orthonormalBasisOfHilbertTensorProductOp_apply, basisTensorProductOp_apply_basis, hk]

/-- For fixed ordered orthonormal bases `b₁` of `H₁` and `b₂` of `H₂` and a fixed lexicographic
order isomorphism `γ : (ι₁ ×ₗ ι₂) ≃o ι`, ordered orthonormal bases of `H` stand in bijection with
Hilbert-space tensor product operators `H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H`. -/
noncomputable def orthonormalBasisEquivHilbertTensorProductOp
    (b₁ : OrthonormalBasis ι₁ ℂ H₁) (b₂ : OrthonormalBasis ι₂ ℂ H₂) (γ : (ι₁ ×ₗ ι₂) ≃o ι) :
    OrthonormalBasis ι ℂ H ≃ { t : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H // IsHilbertTensorProductOp t } where
  toFun b := ⟨basisTensorProductOp b₁ b₂ b γ,
    isHilbertTensorProductOp_basisTensorProductOp b₁ b₂ b γ⟩
  invFun t := orthonormalBasisOfHilbertTensorProductOp b₁ b₂ γ t.2
  left_inv b := orthonormalBasisOfHilbertTensorProductOp_basisTensorProductOp b₁ b₂ b γ
  right_inv t := Subtype.ext
    (basisTensorProductOp_orthonormalBasisOfHilbertTensorProductOp b₁ b₂ γ t.2)

@[simp]
lemma orthonormalBasisEquivHilbertTensorProductOp_apply
    (b₁ : OrthonormalBasis ι₁ ℂ H₁) (b₂ : OrthonormalBasis ι₂ ℂ H₂)
    (γ : (ι₁ ×ₗ ι₂) ≃o ι) (b : OrthonormalBasis ι ℂ H) :
    (orthonormalBasisEquivHilbertTensorProductOp b₁ b₂ γ b : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H) =
      basisTensorProductOp b₁ b₂ b γ := by
  rfl

@[simp]
lemma orthonormalBasisEquivHilbertTensorProductOp_symm_apply
    (b₁ : OrthonormalBasis ι₁ ℂ H₁) (b₂ : OrthonormalBasis ι₂ ℂ H₂) (γ : (ι₁ ×ₗ ι₂) ≃o ι)
    (t : { t : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H // IsHilbertTensorProductOp t }) :
    (orthonormalBasisEquivHilbertTensorProductOp b₁ b₂ γ).symm t =
      orthonormalBasisOfHilbertTensorProductOp b₁ b₂ γ t.2 := by
  rfl

/-- Matrix representation of `opTensor (basisTensorProductOp b₁ b₂ b γ) L₁ L₂` in the ordered
orthonormal basis `b`: it coincides with the Kronecker product of the matrices of `L₁` in `b₁`
and `L₂` in `b₂`, reindexed along `ofLex ∘ γ.symm`. -/
theorem toMatrix_opTensor_basisTensorProductOp
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι]
    (b₁ : OrthonormalBasis ι₁ ℂ H₁) (b₂ : OrthonormalBasis ι₂ ℂ H₂)
    (b : OrthonormalBasis ι ℂ H) (γ : (ι₁ ×ₗ ι₂) ≃o ι)
    (L₁ : H₁ →ₗ[ℂ] H₁) (L₂ : H₂ →ₗ[ℂ] H₂) :
    LinearMap.toMatrix b.toBasis b.toBasis
        (opTensor (basisTensorProductOp b₁ b₂ b γ) L₁ L₂) =
      Matrix.submatrix
        (Matrix.kroneckerMap (· * ·)
          (LinearMap.toMatrix b₁.toBasis b₁.toBasis L₁)
          (LinearMap.toMatrix b₂.toBasis b₂.toBasis L₂))
        (ofLex ∘ γ.symm) (ofLex ∘ γ.symm) := by
  let t := basisTensorProductOp b₁ b₂ b γ
  have ht : IsHilbertTensorProductOp t := isHilbertTensorProductOp_basisTensorProductOp b₁ b₂ b γ
  ext r c
  let p := ofLex (γ.symm r)
  let q := ofLex (γ.symm c)
  have hr : b r = t (b₁ p.1) (b₂ p.2) := by
    have hγr : γ (toLex (p.1, p.2)) = r := by simp [p]
    simp [t, ← hγr]
  have hc : b c = t (b₁ q.1) (b₂ q.2) := by
    have hγc : γ (toLex (q.1, q.2)) = c := by simp [q]
    simp [t, ← hγc]
  rw [toMatrix_orthonormalBasis_apply, Matrix.submatrix_apply, Function.comp_apply,
    Function.comp_apply, Matrix.kroneckerMap_apply, toMatrix_orthonormalBasis_apply,
    toMatrix_orthonormalBasis_apply]
  change ⟪b r, opTensor t L₁ L₂ (b c)⟫_ℂ = ⟪b₁ p.1, L₁ (b₁ q.1)⟫_ℂ * ⟪b₂ p.2, L₂ (b₂ q.2)⟫_ℂ
  rw [hr, hc, opTensor_tmul ht.vectorOp, ht.inner_tmul]

end OrderedBasisConstruction

/-! ### Unitary Relationship Between Tensor Product Operators and Circuit Equivalence -/

section UnitaryRelationshipAndEquivalence

variable {H₁ : Type u₁} {H₂ : Type u₂} {H : Type u}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι₁ : Type v₁} {ι₂ : Type v₂}

/-- Existence and uniqueness of the linear isometric equivalence `W : H ≃ₗᵢ[ℂ] H` relating any two
Hilbert-space tensor product operators `tₐ, t_b` of the same type via `t_b x y = W (tₐ x y)`. -/
theorem existsUnique_isometryEquiv_comp
    {tₐ t_b : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (htₐ : IsHilbertTensorProductOp tₐ) (ht_b : IsHilbertTensorProductOp t_b) :
    ∃! W : H ≃ₗᵢ[ℂ] H, ∀ (x : H₁) (y : H₂), t_b x y = W (tₐ x y) := by
  refine ⟨htₐ.transitionIsometryEquiv ht_b,
    fun x y ↦ (htₐ.transitionIsometryEquiv_tmul ht_b x y).symm, ?_⟩
  intro W' hW'
  apply LinearIsometryEquiv.toLinearEquiv_injective
  apply LinearEquiv.toLinearMap_injective
  refine htₐ.vectorOp.ext fun x y ↦ ?_
  change W' (tₐ x y) = htₐ.transitionIsometryEquiv ht_b (tₐ x y)
  rw [← hW' x y, htₐ.transitionIsometryEquiv_tmul]

/-- Finite-dimensional unitary formulation of existence and uniqueness: for any two Hilbert-space
tensor product operators `tₐ, t_b` into a finite-dimensional target space `H`, there exists a
unique `W : unitary (H →ₗ[ℂ] H)` satisfying `t_b x y = W (tₐ x y)` for all `x, y`. -/
theorem lem1_existsUnique_unitary [FiniteDimensional ℂ H]
    {tₐ t_b : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (htₐ : IsHilbertTensorProductOp tₐ) (ht_b : IsHilbertTensorProductOp t_b) :
    ∃! W : unitary (H →ₗ[ℂ] H), ∀ (x : H₁) (y : H₂), t_b x y = W.1 (tₐ x y) := by
  refine ⟨unitaryOfIsometryEquiv (htₐ.transitionIsometryEquiv ht_b),
    fun x y ↦ by simp, ?_⟩
  intro W' hW'
  apply Subtype.ext
  refine htₐ.vectorOp.ext fun x y ↦ ?_
  rw [← hW' x y, coe_unitaryOfIsometryEquiv]
  exact (htₐ.transitionIsometryEquiv_tmul ht_b x y).symm

/-- Two linear maps out of `H` coincide if they agree on all basis pure tensors `tₐ (b₁ i) (b₂ j)`
for orthonormal bases `b₁` of `H₁` and `b₂` of `H₂`. -/
private lemma linearMap_ext_on_basis_tmul [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℂ H₁) (b₂ : OrthonormalBasis ι₂ ℂ H₂)
    {tₐ : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H} (htₐ : IsHilbertTensorProductOp tₐ)
    {E : Type*} [AddCommMonoid E] [Module ℂ E]
    {f g : H →ₗ[ℂ] E}
    (hfg : ∀ (i : ι₁) (j : ι₂), f (tₐ (b₁ i) (b₂ j)) = g (tₐ (b₁ i) (b₂ j))) :
    f = g := by
  have hbilin : tₐ.compr₂ f = tₐ.compr₂ g := by
    refine b₁.toBasis.ext fun i ↦ b₂.toBasis.ext fun j ↦ ?_
    simpa [OrthonormalBasis.coe_toBasis] using hfg i j
  refine htₐ.vectorOp.ext fun x y ↦ ?_
  exact LinearMap.congr_fun (LinearMap.congr_fun hbilin x) y

/-- Any linear endomorphism `W' : H →ₗ[ℂ] H` sending `tₐ (b₁ i) (b₂ j)` to `t_b (b₁ i) (b₂ j)` for
all basis pairs `(b₁ i, b₂ j)` coincides with `(htₐ.transitionIsometryEquiv ht_b).toLinearMap`. -/
theorem lem1_unique_linearMap_on_basis [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℂ H₁) (b₂ : OrthonormalBasis ι₂ ℂ H₂)
    {tₐ t_b : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (htₐ : IsHilbertTensorProductOp tₐ) (ht_b : IsHilbertTensorProductOp t_b)
    {W' : H →ₗ[ℂ] H}
    (hW' : ∀ (i : ι₁) (j : ι₂), W' (tₐ (b₁ i) (b₂ j)) = t_b (b₁ i) (b₂ j)) :
    W' = (htₐ.transitionIsometryEquiv ht_b).toLinearMap := by
  refine linearMap_ext_on_basis_tmul b₁ b₂ htₐ fun i j ↦ ?_
  rw [hW']
  exact (htₐ.transitionIsometryEquiv_tmul ht_b (b₁ i) (b₂ j)).symm

/-- Any linear isometric equivalence `W' : H ≃ₗᵢ[ℂ] H` sending `tₐ (b₁ i) (b₂ j)` to
`t_b (b₁ i) (b₂ j)` on orthonormal bases `b₁, b₂` equals `htₐ.transitionIsometryEquiv ht_b`. -/
theorem lem1_unique_isometryEquiv_on_basis [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℂ H₁) (b₂ : OrthonormalBasis ι₂ ℂ H₂)
    {tₐ t_b : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (htₐ : IsHilbertTensorProductOp tₐ) (ht_b : IsHilbertTensorProductOp t_b)
    {W' : H ≃ₗᵢ[ℂ] H}
    (hW' : ∀ (i : ι₁) (j : ι₂), W' (tₐ (b₁ i) (b₂ j)) = t_b (b₁ i) (b₂ j)) :
    W' = htₐ.transitionIsometryEquiv ht_b := by
  apply LinearIsometryEquiv.toLinearEquiv_injective
  apply LinearEquiv.toLinearMap_injective
  exact lem1_unique_linearMap_on_basis b₁ b₂ htₐ ht_b hW'

/-- Unitary basis determination: the unitary transition operator `W : unitary (H →ₗ[ℂ] H)` relating
`tₐ` and `t_b` is uniquely determined by its action `W (tₐ (b₁ i) (b₂ j)) = t_b (b₁ i) (b₂ j)` on
orthonormal bases `b₁` of `H₁` and `b₂` of `H₂`. -/
theorem lem1_unique_on_basis [FiniteDimensional ℂ H] [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℂ H₁) (b₂ : OrthonormalBasis ι₂ ℂ H₂)
    {tₐ t_b : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (htₐ : IsHilbertTensorProductOp tₐ) (ht_b : IsHilbertTensorProductOp t_b)
    {W' : unitary (H →ₗ[ℂ] H)}
    (hW' : ∀ (i : ι₁) (j : ι₂), W'.1 (tₐ (b₁ i) (b₂ j)) = t_b (b₁ i) (b₂ j)) :
    W' = unitaryOfIsometryEquiv (htₐ.transitionIsometryEquiv ht_b) := by
  apply Subtype.ext
  rw [coe_unitaryOfIsometryEquiv]
  exact lem1_unique_linearMap_on_basis b₁ b₂ htₐ ht_b hW'

/-- Conjugation of `opTensor` by the transition linear isometric equivalence between two
Hilbert-space tensor product operators `tₐ` and `t_b`. -/
theorem transitionIsometryEquiv_conj_opTensor
    {tₐ t_b : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (htₐ : IsHilbertTensorProductOp tₐ) (ht_b : IsHilbertTensorProductOp t_b)
    (L₁ : H₁ →ₗ[ℂ] H₁) (L₂ : H₂ →ₗ[ℂ] H₂) :
    (htₐ.transitionIsometryEquiv ht_b).toLinearMap ∘ₗ opTensor tₐ L₁ L₂ ∘ₗ
        (htₐ.transitionIsometryEquiv ht_b).symm.toLinearMap =
      opTensor t_b L₁ L₂ := by
  refine ht_b.vectorOp.ext fun x y ↦ ?_
  simp [LinearMap.comp_apply, opTensor_tmul htₐ.vectorOp, opTensor_tmul ht_b.vectorOp]

/-- Finite-dimensional unitary similarity between induced operator tensor products: if
`W : unitary (H →ₗ[ℂ] H)` satisfies `t_b x y = W (tₐ x y)` for all `x, y`, then
`L₁ ⊗_{t_b} L₂ = W (L₁ ⊗_{tₐ} L₂) W†`. -/
theorem lem1_opTensor_unitary_conj [FiniteDimensional ℂ H]
    {tₐ t_b : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (htₐ : IsHilbertTensorProductOp tₐ) (ht_b : IsHilbertTensorProductOp t_b)
    {W : unitary (H →ₗ[ℂ] H)} (hW : ∀ (x : H₁) (y : H₂), t_b x y = W.1 (tₐ x y))
    (L₁ : H₁ →ₗ[ℂ] H₁) (L₂ : H₂ →ₗ[ℂ] H₂) :
    opTensor t_b L₁ L₂ = W.1 ∘ₗ opTensor tₐ L₁ L₂ ∘ₗ LinearMap.adjoint W.1 := by
  have hW_adj_self : ∀ v : H, LinearMap.adjoint W.1 (W.1 v) = v := fun v ↦
    LinearMap.congr_fun (congr_arg Subtype.val (Unitary.star_mul_self W)) v
  refine ht_b.vectorOp.ext fun x y ↦ ?_
  calc
    opTensor t_b L₁ L₂ (t_b x y) = t_b (L₁ x) (L₂ y) := opTensor_tmul ht_b.vectorOp L₁ L₂ x y
    _ = W.1 (tₐ (L₁ x) (L₂ y)) := hW (L₁ x) (L₂ y)
    _ = W.1 (opTensor tₐ L₁ L₂ (tₐ x y)) := by rw [opTensor_tmul htₐ.vectorOp]
    _ = W.1 (opTensor tₐ L₁ L₂ (LinearMap.adjoint W.1 (W.1 (tₐ x y)))) := by rw [hW_adj_self]
    _ = (W.1 ∘ₗ opTensor tₐ L₁ L₂ ∘ₗ LinearMap.adjoint W.1) (t_b x y) := by rw [← hW x y]; rfl

/-- General linear-isometric equivalence between `W⁻¹ L W = L₁ ⊗_t L₂` and `L = L₁ ⊗_{t'} L₂` when
`t' = W ∘ t`. -/
theorem cor_lem1_local_iff_isometryEquiv
    {t t' : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (ht : IsHilbertTensorProductOp t) (ht' : IsHilbertTensorProductOp t')
    {W : H ≃ₗᵢ[ℂ] H} (hW : ∀ (x : H₁) (y : H₂), t' x y = W (t x y))
    (L : H →ₗ[ℂ] H) (L₁ : H₁ →ₗ[ℂ] H₁) (L₂ : H₂ →ₗ[ℂ] H₂) :
    W.symm.toLinearMap ∘ₗ L ∘ₗ W.toLinearMap = opTensor t L₁ L₂ ↔ L = opTensor t' L₁ L₂ := by
  have hWW : W = ht.transitionIsometryEquiv ht' :=
    ((existsUnique_isometryEquiv_comp ht ht').unique hW
      fun x y ↦ (ht.transitionIsometryEquiv_tmul ht' x y).symm)
  have hconj : W.toLinearMap ∘ₗ opTensor t L₁ L₂ ∘ₗ W.symm.toLinearMap = opTensor t' L₁ L₂ := by
    rw [hWW]
    exact transitionIsometryEquiv_conj_opTensor ht ht' L₁ L₂
  constructor
  · intro h
    calc
      L = W.toLinearMap ∘ₗ (W.symm.toLinearMap ∘ₗ L ∘ₗ W.toLinearMap) ∘ₗ W.symm.toLinearMap := by
        ext v
        simp
      _ = W.toLinearMap ∘ₗ opTensor t L₁ L₂ ∘ₗ W.symm.toLinearMap := by rw [h]
      _ = opTensor t' L₁ L₂ := hconj
  · rintro rfl
    rw [← hconj]
    ext v
    simp

/-- Equivalence between unitary similarity `W† L W = L₁ ⊗_t L₂` and factorizability
`L = L₁ ⊗_{t'} L₂` under a change of tensor product operator `t' = W ∘ t`. -/
theorem cor_lem1_local_iff [FiniteDimensional ℂ H]
    {t t' : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (ht : IsHilbertTensorProductOp t) (ht' : IsHilbertTensorProductOp t')
    {W : unitary (H →ₗ[ℂ] H)} (hW : ∀ (x : H₁) (y : H₂), t' x y = W.1 (t x y))
    (L : H →ₗ[ℂ] H) (L₁ : H₁ →ₗ[ℂ] H₁) (L₂ : H₂ →ₗ[ℂ] H₂) :
    LinearMap.adjoint W.1 ∘ₗ L ∘ₗ W.1 = opTensor t L₁ L₂ ↔ L = opTensor t' L₁ L₂ := by
  have h_adj_self : ∀ v : H, LinearMap.adjoint W.1 (W.1 v) = v := fun v ↦
    LinearMap.congr_fun (congr_arg Subtype.val (Unitary.star_mul_self W)) v
  have h_self_adj : ∀ v : H, W.1 (LinearMap.adjoint W.1 v) = v := fun v ↦
    LinearMap.congr_fun (congr_arg Subtype.val (Unitary.mul_star_self W)) v
  constructor
  · intro h
    calc
      L = W.1 ∘ₗ (LinearMap.adjoint W.1 ∘ₗ L ∘ₗ W.1) ∘ₗ LinearMap.adjoint W.1 := by
        ext v
        simp [LinearMap.comp_apply, h_self_adj]
      _ = W.1 ∘ₗ opTensor t L₁ L₂ ∘ₗ LinearMap.adjoint W.1 := by rw [h]
      _ = opTensor t' L₁ L₂ := (lem1_opTensor_unitary_conj ht ht' hW L₁ L₂).symm
  · rintro rfl
    rw [lem1_opTensor_unitary_conj ht ht' hW L₁ L₂]
    ext v
    simp [LinearMap.comp_apply, h_adj_self]

/-- Action of a conjugated operator `W ∘ L ∘ W⁻¹` on a transformed state `W x`. -/
private lemma cor_lem1_conj_apply_isometryEquiv (W : H ≃ₗᵢ[ℂ] H) (L : H →ₗ[ℂ] H) (x : H) :
    (W.toLinearMap ∘ₗ L ∘ₗ W.symm.toLinearMap) (W x) = W (L x) := by
  simp

/-- Action of a unitarily conjugated operator `W L W†` on a transformed state `W x`. -/
@[simp]
theorem cor_lem1_conj_apply [FiniteDimensional ℂ H]
    (W : unitary (H →ₗ[ℂ] H)) (L : H →ₗ[ℂ] H) (x : H) :
    (W.1 ∘ₗ L ∘ₗ LinearMap.adjoint W.1) (W.1 x) = W.1 (L x) := by
  have hx : LinearMap.adjoint W.1 (W.1 x) = x :=
    LinearMap.congr_fun (congr_arg Subtype.val (Unitary.star_mul_self W)) x
  simp [LinearMap.comp_apply, hx]

/-- Sequential state evolution of an initial vector `ψ` through a list of linear gates `gates`
applied in order from head to tail. -/
def evolveCircuit {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (gates : List (E →ₗ[ℂ] E)) (ψ : E) : E :=
  gates.foldl (fun φ G ↦ G φ) ψ

lemma evolveCircuit_def {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (gates : List (E →ₗ[ℂ] E)) (ψ : E) :
    evolveCircuit gates ψ = gates.foldl (fun φ G ↦ G φ) ψ := by
  rfl

@[simp]
lemma evolveCircuit_nil {E : Type*} [AddCommMonoid E] [Module ℂ E] (ψ : E) :
    evolveCircuit ([] : List (E →ₗ[ℂ] E)) ψ = ψ := by
  rfl

@[simp]
lemma evolveCircuit_cons {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (G : E →ₗ[ℂ] E) (gates : List (E →ₗ[ℂ] E)) (ψ : E) :
    evolveCircuit (G :: gates) ψ = evolveCircuit gates (G ψ) := by
  rfl

@[simp]
lemma evolveCircuit_append {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (gates₁ gates₂ : List (E →ₗ[ℂ] E)) (ψ : E) :
    evolveCircuit (gates₁ ++ gates₂) ψ = evolveCircuit gates₂ (evolveCircuit gates₁ ψ) := by
  simp [evolveCircuit_def]

/-- General linear-isometric circuit evolution covariance under `G ↦ W ∘ G ∘ W⁻¹`. -/
theorem evolveCircuit_map_isometryEquiv_conj
    (W : H ≃ₗᵢ[ℂ] H) (gates : List (H →ₗ[ℂ] H)) (ψ : H) :
    evolveCircuit (gates.map fun G ↦ W.toLinearMap ∘ₗ G ∘ₗ W.symm.toLinearMap) (W ψ) =
      W (evolveCircuit gates ψ) := by
  induction gates generalizing ψ with
  | nil => rfl
  | cons G gates ih =>
    rw [List.map_cons, evolveCircuit_cons, cor_lem1_conj_apply_isometryEquiv, ih,
      evolveCircuit_cons]

/-- Multi-gate circuit equivalence under unitary similarity: conjugating every gate in `gates` by
`W` evolves `W ψ` to `W (evolveCircuit gates ψ)`. -/
theorem evolveCircuit_map_unitary_conj [FiniteDimensional ℂ H]
    (W : unitary (H →ₗ[ℂ] H)) (gates : List (H →ₗ[ℂ] H)) (ψ : H) :
    evolveCircuit (gates.map fun G ↦ W.1 ∘ₗ G ∘ₗ LinearMap.adjoint W.1) (W.1 ψ) =
      W.1 (evolveCircuit gates ψ) := by
  induction gates generalizing ψ with
  | nil => rfl
  | cons G gates ih => simp [cor_lem1_conj_apply, ih]

end UnitaryRelationshipAndEquivalence

/-! ### Localizability Invariance and Trace-2 Involution Non-Localizability -/

section LocalizabilityAndTrace

variable {H₁ : Type u₁} {H₂ : Type u₂} {H : Type u}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An operator `A : H →ₗ[ℂ] H` is `t`-localizable (unitarily similar to a `t`-local operator) if
and only if `A` is directly local with respect to some Hilbert-space tensor product operator `t'`
of the same type `H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H`. -/
theorem isLocalizableOp_iff_exists_hilbertTensorProductOp [FiniteDimensional ℂ H]
    {t : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H} (ht : IsHilbertTensorProductOp t) (A : H →ₗ[ℂ] H) :
    IsLocalizableOp t A ↔
      ∃ t' : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H, IsHilbertTensorProductOp t' ∧ IsLocalOp t' A := by
  rw [isLocalizableOp_iff]
  constructor
  · rintro ⟨U, hLocal⟩
    rw [isLocalOp_iff] at hLocal
    rcases hLocal with ⟨L₁, L₂, hU⟩
    let t' : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H :=
      t.compr₂ (isometryEquivOfUnitary U).toLinearEquiv.toLinearMap
    have ht' : IsHilbertTensorProductOp t' :=
      ht.comp_linearIsometryEquiv (isometryEquivOfUnitary U)
    have hUt' : ∀ (x : H₁) (y : H₂), t' x y = U.1 (t x y) := fun x y ↦ by simp [t']
    have hAt' : A = opTensor t' L₁ L₂ := (cor_lem1_local_iff ht ht' hUt' A L₁ L₂).mp hU
    exact ⟨t', ht', isLocalOp_iff.mpr ⟨L₁, L₂, hAt'⟩⟩
  · rintro ⟨t', ht', hLocal⟩
    rw [isLocalOp_iff] at hLocal
    rcases hLocal with ⟨L₁, L₂, hA⟩
    let U : unitary (H →ₗ[ℂ] H) := unitaryOfIsometryEquiv (ht.transitionIsometryEquiv ht')
    have hU : ∀ (x : H₁) (y : H₂), t' x y = U.1 (t x y) := fun x y ↦ by simp [U]
    exact ⟨U, isLocalOp_iff.mpr ⟨L₁, L₂, (cor_lem1_local_iff ht ht' hU A L₁ L₂).mpr hA⟩⟩

/-- Localizability of `A : H →ₗ[ℂ] H` is invariant under changing between any two Hilbert-space
tensor product operators `t₁, t₂` of the same type. -/
theorem isLocalizableOp_iff_of_hilbertTensorProductOp [FiniteDimensional ℂ H]
    {t₁ t₂ : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (ht₁ : IsHilbertTensorProductOp t₁) (ht₂ : IsHilbertTensorProductOp t₂) (A : H →ₗ[ℂ] H) :
    IsLocalizableOp t₁ A ↔ IsLocalizableOp t₂ A :=
  (isLocalizableOp_iff_exists_hilbertTensorProductOp ht₁ A).trans
    (isLocalizableOp_iff_exists_hilbertTensorProductOp ht₂ A).symm

/-- Trace multiplicativity `Tr(L₁ ⊗_t L₂) = Tr(L₁) * Tr(L₂)` for a Hilbert-space tensor product
operator out of finite-dimensional complex Hilbert spaces. -/
theorem trace_opTensor
    [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
    {t : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H} (ht : IsHilbertTensorProductOp t)
    (L₁ : H₁ →ₗ[ℂ] H₁) (L₂ : H₂ →ₗ[ℂ] H₂) :
    LinearMap.trace ℂ H (opTensor t L₁ L₂) =
      LinearMap.trace ℂ H₁ L₁ * LinearMap.trace ℂ H₂ L₂ := by
  have hconj : opTensor t L₁ L₂ = ht.vectorOp.tensorEquiv.conj (TensorProduct.map L₁ L₂) := by
    refine ht.vectorOp.ext fun x y ↦ ?_
    simp [LinearEquiv.conj_apply, opTensor_tmul ht.vectorOp]
  rw [hconj, LinearMap.trace_conj', LinearMap.trace_tensorProduct']

/-- If a `2 × 2` complex matrix `M` with nonzero trace satisfies `M * M = c • 1`, then `M` is a
scalar multiple of `1` and `M.trace ^ 2 = 4 * c`. -/
private lemma trace_sq_eq_four_mul_of_mul_self_eq_smul_one
    {M : Matrix (Fin 2) (Fin 2) ℂ} {c : ℂ}
    (hM : M * M = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (htr : M.trace ≠ 0) :
    M.trace ^ 2 = 4 * c := by
  have htr_eq : M.trace = M 0 0 + M 1 1 := by
    simp [Matrix.trace, Fin.sum_univ_two]
  have h01_zero : (M * M) 0 1 = 0 := by rw [hM]; simp
  have h01_mul : (M * M) 0 1 = M.trace * M 0 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, htr_eq]; ring
  have hM01 : M 0 1 = 0 :=
    (mul_eq_zero.mp (h01_mul.symm.trans h01_zero)).resolve_left htr
  have h10_zero : (M * M) 1 0 = 0 := by rw [hM]; simp
  have h10_mul : (M * M) 1 0 = M.trace * M 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, htr_eq]; ring
  have hM10 : M 1 0 = 0 :=
    (mul_eq_zero.mp (h10_mul.symm.trans h10_zero)).resolve_left htr
  have h00 : M 0 0 ^ 2 = c := by
    have h := congr_fun (congr_fun hM 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hM01, hM10] at h
    linear_combination h
  have h11 : M 1 1 ^ 2 = c := by
    have h := congr_fun (congr_fun hM 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, hM01, hM10] at h
    linear_combination h
  have hdiff : (M 0 0 - M 1 1) * M.trace = 0 := by
    rw [htr_eq]
    linear_combination h00 - h11
  have hdiag : M 0 0 = M 1 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right htr)
  rw [htr_eq, ← hdiag]
  linear_combination 4 * h00

/-- Non-localizability of trace-`2` involutions on two-qubit-sized bipartite systems: if
`dim_ℂ H₁ = 2`, `dim_ℂ H₂ = 2`, `A ∘ₗ A = id`, and `Tr(A) = 2`, then `A` is not `t`-localizable
for any Hilbert-space tensor product operator `t : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H` (establishing in
particular that controlled-NOT `CX` and controlled-Z `CZ` are non-localizable). -/
theorem not_isLocalizableOp_of_sq_eq_id_of_trace_eq_two
    [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂] [FiniteDimensional ℂ H]
    (h₁ : Module.finrank ℂ H₁ = 2) (h₂ : Module.finrank ℂ H₂ = 2)
    {t : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H} (ht : IsHilbertTensorProductOp t)
    {A : H →ₗ[ℂ] H} (h_sq : A ∘ₗ A = LinearMap.id) (h_tr : LinearMap.trace ℂ H A = 2) :
    ¬ IsLocalizableOp t A := by
  intro hLoc
  rw [isLocalizableOp_iff] at hLoc
  rcases hLoc with ⟨U, hLocal⟩
  rw [isLocalOp_iff] at hLocal
  rcases hLocal with ⟨L₁, L₂, hB⟩
  let B : H →ₗ[ℂ] H := LinearMap.adjoint U.1 ∘ₗ A ∘ₗ U.1
  have hU_adj_self : ∀ v : H, LinearMap.adjoint U.1 (U.1 v) = v := fun v ↦
    LinearMap.congr_fun (congr_arg Subtype.val (Unitary.star_mul_self U)) v
  have hU_self_adj : ∀ v : H, U.1 (LinearMap.adjoint U.1 v) = v := fun v ↦
    LinearMap.congr_fun (congr_arg Subtype.val (Unitary.mul_star_self U)) v
  have hAA : ∀ v : H, A (A v) = v := fun v ↦ LinearMap.congr_fun h_sq v
  have hB_sq : opTensor t (L₁ ∘ₗ L₁) (L₂ ∘ₗ L₂) = LinearMap.id := by
    rw [← opTensor_comp ht.vectorOp, ← hB]
    ext v
    simp [LinearMap.comp_apply, hU_self_adj, hAA, hU_adj_self]
  have hB_conj : B = (isometryEquivOfUnitary U).symm.toLinearEquiv.conj A := by
    ext v
    simp [B, LinearEquiv.conj_apply]
  have hB_tr : LinearMap.trace ℂ H₁ L₁ * LinearMap.trace ℂ H₂ L₂ = 2 := by
    rw [← trace_opTensor ht L₁ L₂, ← hB]
    change LinearMap.trace ℂ H B = 2
    rw [hB_conj, LinearMap.trace_conj', h_tr]
  let b₁ : OrthonormalBasis (Fin 2) ℂ H₁ := (stdOrthonormalBasis ℂ H₁).reindex (finCongr h₁)
  let b₂ : OrthonormalBasis (Fin 2) ℂ H₂ := (stdOrthonormalBasis ℂ H₂).reindex (finCongr h₂)
  let M₁ : Matrix (Fin 2) (Fin 2) ℂ := LinearMap.toMatrix b₁.toBasis b₁.toBasis L₁
  let M₂ : Matrix (Fin 2) (Fin 2) ℂ := LinearMap.toMatrix b₂.toBasis b₂.toBasis L₂
  have htr_prod : M₁.trace * M₂.trace = 2 := by
    rwa [← LinearMap.trace_eq_matrix_trace ℂ b₁.toBasis L₁,
      ← LinearMap.trace_eq_matrix_trace ℂ b₂.toBasis L₂]
  have htr₁ : M₁.trace ≠ 0 := fun h0 ↦ by norm_num [h0] at htr_prod
  have htr₂ : M₂.trace ≠ 0 := fun h0 ↦ by norm_num [h0] at htr_prod
  have hentry : ∀ i j k l : Fin 2,
      (M₁ * M₁) i j * (M₂ * M₂) k l =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) i j * (1 : Matrix (Fin 2) (Fin 2) ℂ) k l := by
    intro i j k l
    have hM₁_sq : M₁ * M₁ = LinearMap.toMatrix b₁.toBasis b₁.toBasis (L₁ ∘ₗ L₁) :=
      (LinearMap.toMatrix_comp b₁.toBasis b₁.toBasis b₁.toBasis L₁ L₁).symm
    have hM₂_sq : M₂ * M₂ = LinearMap.toMatrix b₂.toBasis b₂.toBasis (L₂ ∘ₗ L₂) :=
      (LinearMap.toMatrix_comp b₂.toBasis b₂.toBasis b₂.toBasis L₂ L₂).symm
    rw [hM₁_sq, hM₂_sq, toMatrix_orthonormalBasis_apply, toMatrix_orthonormalBasis_apply,
      ← ht.inner_tmul, ← opTensor_tmul ht.vectorOp, hB_sq, LinearMap.id_apply, ht.inner_tmul,
      orthonormal_iff_ite.mp b₁.orthonormal, orthonormal_iff_ite.mp b₂.orthonormal,
      Matrix.one_apply, Matrix.one_apply]
  let α : ℂ := (M₁ * M₁) 0 0
  let β : ℂ := (M₂ * M₂) 0 0
  have hαβ : α * β = 1 := by simpa [α, β] using hentry 0 0 0 0
  have hM₁_smul : M₁ * M₁ = α • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    have hij := hentry i j 0 0
    simp only [Matrix.one_apply_eq, mul_one] at hij
    change (M₁ * M₁) i j * β = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j at hij
    calc
      (M₁ * M₁) i j = (M₁ * M₁) i j * (α * β) := by rw [hαβ, mul_one]
      _ = α * ((M₁ * M₁) i j * β) := by ring
      _ = (α • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j := by rw [hij, Matrix.smul_apply, smul_eq_mul]
  have hM₂_smul : M₂ * M₂ = β • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext k l
    have hkl := hentry 0 0 k l
    simp only [Matrix.one_apply_eq, one_mul] at hkl
    change α * (M₂ * M₂) k l = (1 : Matrix (Fin 2) (Fin 2) ℂ) k l at hkl
    calc
      (M₂ * M₂) k l = (α * β) * (M₂ * M₂) k l := by rw [hαβ, one_mul]
      _ = β * (α * (M₂ * M₂) k l) := by ring
      _ = (β • (1 : Matrix (Fin 2) (Fin 2) ℂ)) k l := by rw [hkl, Matrix.smul_apply, smul_eq_mul]
  have hsq₁ : M₁.trace ^ 2 = 4 * α :=
    trace_sq_eq_four_mul_of_mul_self_eq_smul_one hM₁_smul htr₁
  have hsq₂ : M₂.trace ^ 2 = 4 * β :=
    trace_sq_eq_four_mul_of_mul_self_eq_smul_one hM₂_smul htr₂
  have h4_eq_16 : (4 : ℂ) = 16 := by
    calc
      (4 : ℂ) = (2 : ℂ) ^ 2 := by norm_num
      _ = (M₁.trace * M₂.trace) ^ 2 := by rw [htr_prod]
      _ = M₁.trace ^ 2 * M₂.trace ^ 2 := by ring
      _ = (4 * α) * (4 * β) := by rw [hsq₁, hsq₂]
      _ = 16 * (α * β) := by ring
      _ = 16 := by rw [hαβ, mul_one]
  norm_num at h4_eq_16

end LocalizabilityAndTrace

end Papers.arxiv_2106_15576
