module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel D. Bustamante, Pauline Mellon, M.
   Victoria Velasco, "Determining when an algebra is an evolution algebra", arXiv:2102.04493
   (v1), https://arxiv.org/abs/2102.04493, DOI: https://doi.org/10.3390/math8081349. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import TauCeti.Analysis.Normed.Module.Complexification

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Determining When an Algebra Is an Evolution Algebra

Foundational constructions and algebraic API supporting the formalization of Bustamante, Mellon,
and Velasco (`arXiv:2102.04493v1`): multiplication structure matrices (m-structure matrices),
change-of-basis congruence formulas, complexification of real non-associative algebras built on
`TauCeti.Complexification`, quotients by two-sided ideal submodules (including the annihilator
quotient and preservation of the evolution-algebra property), baric algebras, and explicit
symmetric structure-matrix algebra models.

## Main declarations

- **Multiplication structure matrices**: `mStructMatrix`, `mStructMatrices`,
  `repr_mul_eq_dotProduct_mulVec`, `mul_eq_sum_mStructMatrix`, `sum_mul_sum_eq_sum_mStructMatrix`,
  `forall_isSymm_mStructMatrix_iff_comm`, `mStructMatrix_isSymm`, `basisOfUnit`,
  `repr_mul_basisOfUnit`, `exists_basisOfUnit_eq`, `isEvolutionAlgebra_iff_exists_basis_of_basis`,
  `isNaturalBasis_iff_forall_isDiag_mStructMatrix`,
  `isEvolutionAlgebra_iff_exists_basis_isDiag_mStructMatrix`.
- **Algebra complexification**: `AlgComplexification`,
  `AlgComplexification.toComplexificationEquiv`, `AlgComplexification.ofReal`,
  `AlgComplexification.ofRealHom`, `complexifyBasis`, `mStructMatrix_complexifyBasis`,
  `finrank_algComplexification`.
- **Two-sided ideal quotients**: `annihilator_isTwoSidedIdealSubmodule`, `IdealQuotient`,
  `IdealQuotient.mk`, `IdealQuotient.toSubmoduleQuotient`, `AnnihilatorQuotient`,
  `isEvolutionAlgebra_idealQuotient`.
- **Baric algebras and structure-matrix models**: `IsBaric`, `AlgOfSymmMStruct`,
  `AlgOfSymmMStruct.stdBasis`, `AlgOfSymmMStruct.mStructMatrix_stdBasis`,
  `AlgOfSymmMStruct.isBaric_of_weight`.

## Source correspondence

- `arXiv_Final_Revised_Version-MB-PM-VV-886888.tex`
  (`arXiv:2102.04493v1`):
  - Eqs. `\ref{eq:mult_table}`, `\ref{matriz}`, `\ref{eq:M_k}` & Def. ``:
    `mStructMatrix`, `mStructMatrices`, `repr_mul_eq_dotProduct_mulVec`,
    `mul_eq_sum_mStructMatrix`, `sum_mul_sum_eq_sum_mStructMatrix`,
    `forall_isSymm_mStructMatrix_iff_comm`, `mStructMatrix_isSymm`.
  - Prop. ``: `isNaturalBasis_iff_forall_isDiag_mStructMatrix`,
    `isEvolutionAlgebra_iff_exists_basis_isDiag_mStructMatrix`.
  - Eqs. `\ref{parti}`, `\ref{parti2}`: `basisOfUnit`, `repr_mul_basisOfUnit`,
    `exists_basisOfUnit_eq`.
  - Complexification (L400–411): `AlgComplexification`, `complexifyBasis`,
    `mStructMatrix_complexifyBasis`, `finrank_algComplexification`.
  - Annihilator & Remark `` (L580–585, L710–729):
    `annihilator_isTwoSidedIdealSubmodule`, `IdealQuotient`, `AnnihilatorQuotient`,
    `isEvolutionAlgebra_idealQuotient`.
  - Section 3 baric algebras & examples (L799–819): `IsBaric`, `AlgOfSymmMStruct`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_04493

open Matrix

/-! ### 1. Multiplication structure matrices -/

section MStructMatrices

variable {ι K A : Type*} [CommRing K] [NonUnitalNonAssocRing A] [Module K A]

/-- The `k`-th multiplication structure matrix (m-structure matrix) of `A` with respect to a basis
`b`, whose `(i, j)` entry is the `k`-th coordinate of `b i * b j`. -/
noncomputable def mStructMatrix (b : Module.Basis ι K A) (k : ι) : Matrix ι ι K :=
  Matrix.of fun i j ↦ b.repr (b i * b j) k

theorem mStructMatrix_def (b : Module.Basis ι K A) (k : ι) :
    mStructMatrix b k = Matrix.of fun i j ↦ b.repr (b i * b j) k := (rfl)

@[simp] theorem mStructMatrix_apply (b : Module.Basis ι K A) (k i j : ι) :
    mStructMatrix b k i j = b.repr (b i * b j) k := (rfl)

/-- The family of all multiplication structure matrices of `A` with respect to a basis `b`. -/
noncomputable def mStructMatrices (b : Module.Basis ι K A) : ι → Matrix ι ι K := mStructMatrix b

theorem mStructMatrices_def (b : Module.Basis ι K A) : mStructMatrices b = mStructMatrix b := (rfl)

@[simp] theorem mStructMatrices_apply (b : Module.Basis ι K A) (k : ι) :
    mStructMatrices b k = mStructMatrix b k := (rfl)

private lemma repr_sum_smul [Fintype ι] (b : Module.Basis ι K A) (α : ι → K) (k : ι) :
    b.repr (∑ i, α i • b i) k = α k := by
  classical
  change Finsupp.applyAddHom k (b.repr (∑ i, α i • b i)) = α k
  rw [map_sum, map_sum, Finset.sum_eq_single k]
  · simp [Finsupp.applyAddHom_apply, b.repr_self]
  · intro i _ hik; simp [Finsupp.applyAddHom_apply, b.repr_self, hik]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- Coordinate formula for the product of two algebra elements in terms of m-structure matrices. -/
theorem repr_mul_eq_dotProduct_mulVec [Fintype ι] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (x y : A) (k : ι) :
    b.repr (x * y) k = (fun i ↦ b.repr x i) ⬝ᵥ (mStructMatrix b k *ᵥ fun j ↦ b.repr y j) := by
  have hxy : x * y = ∑ i, ∑ j, (b.repr x i * b.repr y j) • (b i * b j) := by
    conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  change Finsupp.applyAddHom k (b.repr (x * y)) = _
  rw [hxy, map_sum, map_sum]
  simp only [map_sum, map_smul, Finsupp.applyAddHom_apply, Finsupp.smul_apply, smul_eq_mul,
    dotProduct, mulVec, mStructMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Expansion of a product `x * y` in a basis `b` via the m-structure matrices of `b`. -/
theorem mul_eq_sum_mStructMatrix [Fintype ι] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (x y : A) :
    x * y = ∑ k : ι,
      ((fun i ↦ b.repr x i) ⬝ᵥ (mStructMatrix b k *ᵥ fun j ↦ b.repr y j)) • b k := by
  conv_lhs => rw [← b.sum_repr (x * y)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [repr_mul_eq_dotProduct_mulVec]

/-- Product of two explicit linear combinations of basis vectors via m-structure matrices. -/
theorem sum_mul_sum_eq_sum_mStructMatrix [Fintype ι] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (α β : ι → K) :
    (∑ i, α i • b i) * (∑ j, β j • b j) = ∑ k, (α ⬝ᵥ (mStructMatrix b k *ᵥ β)) • b k := by
  rw [mul_eq_sum_mStructMatrix b]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [repr_sum_smul]

/-- The m-structure matrices of an algebra with respect to a basis `b` are all symmetric if and
only if the algebra is commutative. -/
theorem forall_isSymm_mStructMatrix_iff_comm [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) :
    (∀ k, (mStructMatrix b k).IsSymm) ↔ ∀ x y : A, x * y = y * x := by
  refine ⟨fun hsymm x y ↦ ?_, fun hcomm k ↦
    Matrix.IsSymm.ext fun i j ↦ by simp only [mStructMatrix_apply, hcomm (b j) (b i)]⟩
  have hbasis : ∀ i j : ι, b i * b j = b j * b i := fun i j ↦
    b.repr.injective <| Finsupp.ext fun k ↦ (hsymm k).apply j i
  have hx : x = ∑ i ∈ (b.repr x).support, b.repr x i • b i := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (b.linearCombination_repr x).symm
  have hy : y = ∑ j ∈ (b.repr y).support, b.repr y j • b j := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (b.linearCombination_repr y).symm
  conv_lhs => rw [hx, hy]
  conv_rhs => rw [hx, hy]
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [mul_comm (b.repr x i), hbasis i j]

/-- Change-of-basis construction: given a basis `b` and an invertible matrix `P`, produces the
new basis whose `i`-th vector is the `i`-th column of `P` in basis `b`. -/
noncomputable def basisOfUnit [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K A)
    (P : (Matrix ι ι K)ˣ) : Module.Basis ι K A :=
  b.map <| LinearEquiv.ofLinearMap (Matrix.toLin b b (P : Matrix ι ι K))
    (Matrix.toLin b b (↑P⁻¹ : Matrix ι ι K))
    (by rw [← Matrix.toLin_mul b b b, Units.mul_inv, Matrix.toLin_one])
    (by rw [← Matrix.toLin_mul b b b, Units.inv_mul, Matrix.toLin_one])

theorem basisOfUnit_def [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K A)
    (P : (Matrix ι ι K)ˣ) :
    basisOfUnit b P = b.map (LinearEquiv.ofLinearMap (Matrix.toLin b b (P : Matrix ι ι K))
      (Matrix.toLin b b (↑P⁻¹ : Matrix ι ι K))
      (by rw [← Matrix.toLin_mul b b b, Units.mul_inv, Matrix.toLin_one])
      (by rw [← Matrix.toLin_mul b b b, Units.inv_mul, Matrix.toLin_one])) := (rfl)

@[simp] theorem basisOfUnit_apply [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K A)
    (P : (Matrix ι ι K)ˣ) (i : ι) :
    basisOfUnit b P i = ∑ k, (P : Matrix ι ι K) k i • b k := by
  simp only [basisOfUnit, Module.Basis.map_apply, LinearEquiv.coe_ofLinearMap, Matrix.toLin_self]

/-- Coordinates in `b` of products of vectors from `basisOfUnit b P` are given by the congruence
`Pᵀ * mStructMatrix b k * P`. -/
theorem repr_mul_basisOfUnit [Fintype ι] [DecidableEq ι] [IsScalarTower K A A]
    [SMulCommClass K A A] (b : Module.Basis ι K A) (P : (Matrix ι ι K)ˣ) (i j k : ι) :
    b.repr (basisOfUnit b P i * basisOfUnit b P j) k =
      ((P : Matrix ι ι K)ᵀ * mStructMatrix b k * (P : Matrix ι ι K)) i j := by
  let Q : Matrix ι ι K := P
  rw [basisOfUnit_apply, basisOfUnit_apply, sum_mul_sum_eq_sum_mStructMatrix, repr_sum_smul]
  change (fun r ↦ Q r i) ⬝ᵥ (mStructMatrix b k *ᵥ fun s ↦ Q s j) =
    (Qᵀ * mStructMatrix b k * Q) i j
  simp only [dotProduct, mulVec, Matrix.mul_apply, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

/-- Any basis `b'` indexed by the same finite type as `b` is of the form `basisOfUnit b P` for an
invertible change-of-basis matrix `P`. -/
theorem exists_basisOfUnit_eq [Fintype ι] [DecidableEq ι] (b b' : Module.Basis ι K A) :
    ∃ P : (Matrix ι ι K)ˣ, basisOfUnit b P = b' := by
  refine ⟨⟨b.toMatrix b', b'.toMatrix b, b.toMatrix_mul_toMatrix_flip b',
    b'.toMatrix_mul_toMatrix_flip b⟩, ?_⟩
  ext i; rw [basisOfUnit_apply]; exact b.sum_toMatrix_smul_self b' i

/-- A basis `b` is a natural basis if and only if all of its m-structure matrices are diagonal. -/
theorem isNaturalBasis_iff_forall_isDiag_mStructMatrix (b : Module.Basis ι K A) :
    EvolutionAlgebra.IsNaturalBasis b ↔ ∀ k, (mStructMatrix b k).IsDiag := by
  simp only [EvolutionAlgebra.isNaturalBasis_iff, Matrix.IsDiag, Pairwise, mStructMatrix_apply]
  refine ⟨fun hb k i j hij ↦ by rw [hb i j hij, map_zero, Finsupp.zero_apply], fun h i j hij ↦ ?_⟩
  exact b.repr.injective <| Finsupp.ext fun k ↦ by rw [map_zero, Finsupp.zero_apply]; exact h k hij

end MStructMatrices

section MStructMatricesComm
variable {ι K A : Type*} [CommRing K] [NonUnitalNonAssocCommRing A] [Module K A]

/-- Every m-structure matrix of a commutative algebra is symmetric. -/
theorem mStructMatrix_isSymm (b : Module.Basis ι K A) (k : ι) : (mStructMatrix b k).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp only [mStructMatrix_apply, mul_comm]
end MStructMatricesComm

section MStructMatricesField
variable {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- Over a field, an algebra admitting a basis `b` indexed by `ι` is an evolution algebra if and
only if it admits a natural basis indexed by `ι`. -/
theorem isEvolutionAlgebra_iff_exists_basis_of_basis (b : Module.Basis ι K A) :
    EvolutionAlgebra.IsEvolutionAlgebra K A ↔
      ∃ b' : Module.Basis ι K A, EvolutionAlgebra.IsNaturalBasis b' := by
  refine ⟨fun ⟨s, b₀, hb₀⟩ ↦ ?_,
    fun ⟨b', hb'⟩ ↦ EvolutionAlgebra.IsEvolutionAlgebra.of_basis b' hb'⟩
  let e : s ≃ ι := b₀.indexEquiv b
  refine ⟨b₀.reindex e, fun i j hij ↦ ?_⟩
  simp only [Module.Basis.reindex_apply]; exact hb₀ _ _ (e.symm.injective.ne hij)

/-- Over a field, an algebra with basis `b` indexed by `ι` is an evolution algebra if and only if
it admits an `ι`-indexed basis whose m-structure matrices are all diagonal. -/
theorem isEvolutionAlgebra_iff_exists_basis_isDiag_mStructMatrix (b : Module.Basis ι K A) :
    EvolutionAlgebra.IsEvolutionAlgebra K A ↔
      ∃ b' : Module.Basis ι K A, ∀ k, (mStructMatrix b' k).IsDiag := by
  rw [isEvolutionAlgebra_iff_exists_basis_of_basis b]
  exact exists_congr fun b' ↦ isNaturalBasis_iff_forall_isDiag_mStructMatrix b'
end MStructMatricesField

/-! ### 2. Complexification of a real non-associative algebra -/

/-- The algebra complexification `A_ℂ = A ⊕ i A` of a real non-associative algebra `A`, carried
by `TauCeti.Complexification A`. -/
@[ext]
structure AlgComplexification (A : Type*) where
  /-- Underlying element of `TauCeti.Complexification A`. -/
  val : TauCeti.Complexification A

namespace AlgComplexification

section Basic
variable {A : Type*}

/-- The real part of an element of `AlgComplexification A`. -/
def re (z : AlgComplexification A) : A := z.val.re
/-- The imaginary part of an element of `AlgComplexification A`. -/
def im (z : AlgComplexification A) : A := z.val.im
/-- Construct `a + i b` in `AlgComplexification A`. -/
def mk' (a b : A) : AlgComplexification A := ⟨⟨a, b⟩⟩

theorem re_def (z : AlgComplexification A) : z.re = z.val.re := (rfl)
theorem im_def (z : AlgComplexification A) : z.im = z.val.im := (rfl)
theorem mk'_def (a b : A) : mk' a b = ⟨⟨a, b⟩⟩ := (rfl)
@[simp] theorem mk'_re (a b : A) : (mk' a b).re = a := (rfl)
@[simp] theorem mk'_im (a b : A) : (mk' a b).im = b := (rfl)

/-- Two elements of `AlgComplexification A` are equal iff their real and imaginary parts agree. -/
theorem ext_re_im {z w : AlgComplexification A} (hre : z.re = w.re) (him : z.im = w.im) :
    z = w := AlgComplexification.ext (TauCeti.Complexification.ext hre him)

/-- The canonical real embedding `a ↦ a + i 0` into `AlgComplexification A`. -/
noncomputable def ofReal [Zero A] (a : A) : AlgComplexification A :=
  ⟨TauCeti.Complexification.ofReal a⟩

theorem ofReal_def [Zero A] (a : A) : ofReal a = ⟨TauCeti.Complexification.ofReal a⟩ := (rfl)
@[simp] theorem ofReal_re [Zero A] (a : A) : (ofReal a).re = a :=
  TauCeti.Complexification.ofReal_re a
@[simp] theorem ofReal_im [Zero A] (a : A) : (ofReal a).im = 0 :=
  TauCeti.Complexification.ofReal_im a

/-- The real embedding `ofReal` is injective. -/
theorem ofReal_injective [Zero A] : Function.Injective (ofReal (A := A)) := fun _ _ h ↦ by
  simpa only [ofReal_re] using congrArg re h
end Basic

section ModuleStructure
variable {A : Type*} [AddCommGroup A]

/-- Componentwise additive commutative group structure on `AlgComplexification A`. -/
noncomputable instance instAddCommGroup : AddCommGroup (AlgComplexification A) where
  add z w := ⟨z.val + w.val⟩; zero := ⟨0⟩; neg z := ⟨-z.val⟩; sub z w := ⟨z.val - w.val⟩
  nsmul n z := ⟨n • z.val⟩; zsmul n z := ⟨n • z.val⟩
  add_assoc _ _ _ := AlgComplexification.ext (add_assoc _ _ _)
  zero_add _ := AlgComplexification.ext (zero_add _)
  add_zero _ := AlgComplexification.ext (add_zero _)
  nsmul_zero _ := AlgComplexification.ext (zero_nsmul _)
  nsmul_succ _ _ := AlgComplexification.ext (succ_nsmul _ _)
  neg_add_cancel _ := AlgComplexification.ext (neg_add_cancel _)
  add_comm _ _ := AlgComplexification.ext (add_comm _ _)
  sub_eq_add_neg _ _ := AlgComplexification.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := AlgComplexification.ext (SubNegMonoid.zsmul_zero' _)
  zsmul_succ' _ _ := AlgComplexification.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := AlgComplexification.ext (SubNegMonoid.zsmul_neg' _ _)

@[simp] theorem zero_re : (0 : AlgComplexification A).re = 0 := (rfl)
@[simp] theorem zero_im : (0 : AlgComplexification A).im = 0 := (rfl)
@[simp] theorem add_re (z w : AlgComplexification A) : (z + w).re = z.re + w.re := (rfl)
@[simp] theorem add_im (z w : AlgComplexification A) : (z + w).im = z.im + w.im := (rfl)
@[simp] theorem neg_re (z : AlgComplexification A) : (-z).re = -z.re := (rfl)
@[simp] theorem neg_im (z : AlgComplexification A) : (-z).im = -z.im := (rfl)
@[simp] theorem sub_re (z w : AlgComplexification A) : (z - w).re = z.re - w.re := (rfl)
@[simp] theorem sub_im (z w : AlgComplexification A) : (z - w).im = z.im - w.im := (rfl)
@[simp] theorem sum_re {ι : Type*} (s : Finset ι) (f : ι → AlgComplexification A) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum ({ toFun := re, map_zero' := zero_re, map_add' := add_re } : AlgComplexification A →+ A)
    f s
@[simp] theorem sum_im {ι : Type*} (s : Finset ι) (f : ι → AlgComplexification A) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im :=
  map_sum ({ toFun := im, map_zero' := zero_im, map_add' := add_im } : AlgComplexification A →+ A)
    f s
@[simp] theorem ofReal_zero : ofReal (0 : A) = 0 := ext_re_im (ofReal_re 0) (ofReal_im 0)
@[simp] theorem ofReal_add (a b : A) : ofReal (a + b) = ofReal a + ofReal b := by
  apply ext_re_im <;> simp
@[simp] theorem ofReal_neg (a : A) : ofReal (-a) = -ofReal a := by apply ext_re_im <;> simp
@[simp] theorem ofReal_sub (a b : A) : ofReal (a - b) = ofReal a - ofReal b := by
  apply ext_re_im <;> simp

variable [Module ℝ A]

/-- Complex scalar multiplication inherited from `TauCeti.Complexification A`. -/
noncomputable instance instModuleComplex : Module ℂ (AlgComplexification A) where
  smul c z := ⟨c • z.val⟩
  one_smul z := AlgComplexification.ext (one_smul ℂ z.val)
  mul_smul c d z := AlgComplexification.ext (mul_smul c d z.val)
  smul_zero c := AlgComplexification.ext (smul_zero c)
  smul_add c z w := AlgComplexification.ext (smul_add c z.val w.val)
  add_smul c d z := AlgComplexification.ext (add_smul c d z.val)
  zero_smul z := AlgComplexification.ext (zero_smul ℂ z.val)

@[simp] theorem smul_re (c : ℂ) (z : AlgComplexification A) :
    (c • z).re = c.re • z.re - c.im • z.im := (rfl)
@[simp] theorem smul_im (c : ℂ) (z : AlgComplexification A) :
    (c • z).im = c.im • z.re + c.re • z.im := (rfl)
@[simp] theorem real_smul_re (r : ℝ) (z : AlgComplexification A) : (r • z).re = r • z.re := by
  simp [← Complex.coe_smul]
@[simp] theorem real_smul_im (r : ℝ) (z : AlgComplexification A) : (r • z).im = r • z.im := by
  simp [← Complex.coe_smul]

/-- Real scalar multiplication commutes with `ofReal`. -/
theorem ofReal_smul (r : ℝ) (a : A) : ofReal (r • a) = (r : ℂ) • ofReal a := by
  apply ext_re_im <;> simp

/-- Every element of `AlgComplexification A` decomposes as `ofReal z.re + I • ofReal z.im`. -/
theorem re_add_I_smul_im (z : AlgComplexification A) :
    ofReal z.re + Complex.I • ofReal z.im = z := by apply ext_re_im <;> simp

/-- Canonical `ℂ`-linear equivalence identifying `AlgComplexification A` with
`TauCeti.Complexification A`. -/
noncomputable def toComplexificationEquiv :
    AlgComplexification A ≃ₗ[ℂ] TauCeti.Complexification A where
  toFun := AlgComplexification.val; invFun := AlgComplexification.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] theorem toComplexificationEquiv_apply (z : AlgComplexification A) :
    toComplexificationEquiv z = z.val := (rfl)
@[simp] theorem toComplexificationEquiv_symm_apply (z : TauCeti.Complexification A) :
    toComplexificationEquiv.symm z = ⟨z⟩ := (rfl)
end ModuleStructure

section RingStructure
variable {A : Type*} [NonUnitalNonAssocRing A]

/-- Non-unital non-associative ring structure on `AlgComplexification A` with product
`(a + i b)(c + i d) = (a c - b d) + i (a d + b c)`. -/
noncomputable instance instNonUnitalNonAssocRing :
    NonUnitalNonAssocRing (AlgComplexification A) where
  mul z w := ⟨⟨z.val.re * w.val.re - z.val.im * w.val.im,
    z.val.re * w.val.im + z.val.im * w.val.re⟩⟩
  left_distrib x y z := ext_re_im
    (by change x.re * (y.re + z.re) - x.im * (y.im + z.im) =
          (x.re * y.re - x.im * y.im) + (x.re * z.re - x.im * z.im)
        simp only [mul_add]; abel)
    (by change x.re * (y.im + z.im) + x.im * (y.re + z.re) =
          (x.re * y.im + x.im * y.re) + (x.re * z.im + x.im * z.re)
        simp only [mul_add]; abel)
  right_distrib x y z := ext_re_im
    (by change (x.re + y.re) * z.re - (x.im + y.im) * z.im =
          (x.re * z.re - x.im * z.im) + (y.re * z.re - y.im * z.im)
        simp only [add_mul]; abel)
    (by change (x.re + y.re) * z.im + (x.im + y.im) * z.re =
          (x.re * z.im + x.im * z.re) + (y.re * z.im + y.im * z.re)
        simp only [add_mul]; abel)
  zero_mul z := ext_re_im (by change 0 * z.re - 0 * z.im = 0; simp)
    (by change 0 * z.im + 0 * z.re = 0; simp)
  mul_zero z := ext_re_im (by change z.re * 0 - z.im * 0 = 0; simp)
    (by change z.re * 0 + z.im * 0 = 0; simp)

@[simp] theorem mul_re (z w : AlgComplexification A) :
    (z * w).re = z.re * w.re - z.im * w.im := (rfl)
@[simp] theorem mul_im (z w : AlgComplexification A) :
    (z * w).im = z.re * w.im + z.im * w.re := (rfl)
@[simp] theorem ofReal_mul (a b : A) : ofReal (a * b) = ofReal a * ofReal b := by
  apply ext_re_im <;> simp

/-- Left scalar-multiplication compatibility on `AlgComplexification A`. -/
instance instIsScalarTowerComplex [Module ℝ A] [IsScalarTower ℝ A A] :
    IsScalarTower ℂ (AlgComplexification A) (AlgComplexification A) where
  smul_assoc c z w := by
    change (c • z) * w = c • (z * w)
    apply ext_re_im <;>
      simp only [mul_re, mul_im, smul_re, smul_im, sub_mul, add_mul, smul_mul_assoc, smul_sub,
        smul_add] <;> abel

/-- Right scalar-multiplication commutativity on `AlgComplexification A`. -/
instance instSMulCommClassComplex [Module ℝ A] [SMulCommClass ℝ A A] :
    SMulCommClass ℂ (AlgComplexification A) (AlgComplexification A) where
  smul_comm c z w := by
    change c • (z * w) = z * (c • w)
    apply ext_re_im <;>
      simp only [mul_re, mul_im, smul_re, smul_im, mul_sub, mul_add, mul_smul_comm, smul_sub,
        smul_add] <;> abel

/-- The real embedding as a non-unital `ℝ`-algebra homomorphism `A →ₙₐ[ℝ] AlgComplexification A`. -/
noncomputable def ofRealHom [Module ℝ A] : A →ₙₐ[ℝ] AlgComplexification A where
  toFun := ofReal; map_zero' := ofReal_zero; map_add' := ofReal_add; map_mul' := ofReal_mul
  map_smul' r a := by apply ext_re_im <;> simp

@[simp] theorem ofRealHom_apply [Module ℝ A] (a : A) : ofRealHom a = ofReal a := (rfl)
end RingStructure

section CommRingStructure
variable {A : Type*} [NonUnitalNonAssocCommRing A]

/-- The complexification of a commutative non-associative algebra is commutative. -/
noncomputable instance instNonUnitalNonAssocCommRing :
    NonUnitalNonAssocCommRing (AlgComplexification A) where
  mul_comm z w := ext_re_im (by simp only [mul_re, mul_comm])
    (by simp only [mul_im, mul_comm, add_comm])
end CommRingStructure

end AlgComplexification

section ComplexifyBasis
variable {ι A : Type*} [AddCommGroup A] [Module ℝ A]

private noncomputable def complexifyReprEquiv (b : Module.Basis ι ℝ A) :
    AlgComplexification A ≃ₗ[ℂ] (ι →₀ ℂ) where
  toFun z :=
    (b.repr z.re).mapRange Complex.ofReal Complex.ofReal_zero +
      Complex.I • (b.repr z.im).mapRange Complex.ofReal Complex.ofReal_zero
  invFun f := AlgComplexification.mk'
    (b.repr.symm (f.mapRange Complex.re Complex.zero_re))
    (b.repr.symm (f.mapRange Complex.im Complex.zero_im))
  map_add' _ _ := Finsupp.ext fun _ ↦ Complex.ext (by simp) (by simp)
  map_smul' _ _ := Finsupp.ext fun _ ↦ Complex.ext (by simp [sub_eq_add_neg]) (by simp)
  left_inv z := by
    apply AlgComplexification.ext_re_im
    · simp only [AlgComplexification.mk'_re]
      convert b.repr.symm_apply_apply z.re using 2; ext i; simp
    · simp only [AlgComplexification.mk'_im]
      convert b.repr.symm_apply_apply z.im using 2; ext i; simp
  right_inv _ := Finsupp.ext fun _ ↦ Complex.ext (by simp) (by simp)

/-- Every real basis `b` of `A` extends to a `ℂ`-basis of `AlgComplexification A` sending `i` to
`AlgComplexification.ofReal (b i)`. -/
noncomputable def complexifyBasis (b : Module.Basis ι ℝ A) :
    Module.Basis ι ℂ (AlgComplexification A) := Module.Basis.ofRepr (complexifyReprEquiv b)

@[simp] theorem complexifyBasis_apply (b : Module.Basis ι ℝ A) (i : ι) :
    complexifyBasis b i = AlgComplexification.ofReal (b i) := by
  classical
  have hre : (Finsupp.single i (1 : ℂ)).mapRange Complex.re Complex.zero_re =
      Finsupp.single i (1 : ℝ) := by ext j; simp [Finsupp.single_apply]
  have him : (Finsupp.single i (1 : ℂ)).mapRange Complex.im Complex.zero_im = 0 := by
    ext j; simp
  apply AlgComplexification.ext_re_im
  · simp [complexifyBasis, complexifyReprEquiv, hre]
  · simp [complexifyBasis, complexifyReprEquiv, him]

@[simp] theorem complexifyBasis_repr_apply (b : Module.Basis ι ℝ A) (z : AlgComplexification A)
    (i : ι) : (complexifyBasis b).repr z i = ⟨b.repr z.re i, b.repr z.im i⟩ :=
  Complex.ext (by simp [complexifyBasis, complexifyReprEquiv])
    (by simp [complexifyBasis, complexifyReprEquiv])

/-- The complexification of a finite-dimensional real space is finite-dimensional over `ℂ`. -/
instance AlgComplexification.instFiniteDimensionalComplex [FiniteDimensional ℝ A] :
    FiniteDimensional ℂ (AlgComplexification A) :=
  Module.Finite.of_basis (complexifyBasis (Module.finBasis ℝ A))

/-- The complex dimension of `AlgComplexification A` equals the real dimension of `A`. -/
theorem finrank_algComplexification [FiniteDimensional ℝ A] :
    Module.finrank ℂ (AlgComplexification A) = Module.finrank ℝ A := by
  rw [Module.finrank_eq_card_basis (complexifyBasis (Module.finBasis ℝ A)), Fintype.card_fin]
end ComplexifyBasis

section ComplexifyMStruct
variable {ι A : Type*} [NonUnitalNonAssocRing A] [Module ℝ A]

/-- The m-structure matrices of `AlgComplexification A` with respect to `complexifyBasis b` are
obtained by coercing the entries of the real m-structure matrices of `b` into `ℂ`. -/
theorem mStructMatrix_complexifyBasis (b : Module.Basis ι ℝ A) (k : ι) :
    mStructMatrix (complexifyBasis b) k = (mStructMatrix b k).map Complex.ofReal := by
  ext i j; apply Complex.ext <;> simp [mStructMatrix_apply, ← AlgComplexification.ofReal_mul]
end ComplexifyMStruct

/-! ### 3. Quotient by a two-sided ideal submodule -/

section IdealQuotients

/-- The two-sided annihilator of a non-associative algebra is a two-sided ideal submodule. -/
theorem annihilator_isTwoSidedIdealSubmodule (K A : Type*) [CommRing K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule K (NonAssocAlgebra.annihilator K A) :=
  ⟨fun a _ hx ↦ by rw [(NonAssocAlgebra.mem_annihilator_iff.mp hx a).2]; exact Submodule.zero_mem _,
   fun _ hx a ↦ by rw [(NonAssocAlgebra.mem_annihilator_iff.mp hx a).1]; exact Submodule.zero_mem _⟩

/-- The quotient of a non-associative `K`-algebra `A` by a two-sided ideal submodule `I`. -/
@[ext]
structure IdealQuotient {K A : Type*} [CommRing K] [NonUnitalNonAssocRing A] [Module K A]
    (I : Submodule K A) (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I) where
  ofQuot ::
  /-- Underlying coset in the quotient module `A ⧸ I`. -/
  toQuot : A ⧸ I

namespace IdealQuotient

section RingQuotient
variable {K A : Type*} [CommRing K] [NonUnitalNonAssocRing A] [Module K A]
variable {I : Submodule K A} {hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I}

/-- Additive commutative group structure on `IdealQuotient I hI` inherited from `A ⧸ I`. -/
instance instAddCommGroup : AddCommGroup (IdealQuotient I hI) where
  add x y := ofQuot (x.toQuot + y.toQuot); zero := ofQuot 0
  neg x := ofQuot (-x.toQuot); sub x y := ofQuot (x.toQuot - y.toQuot)
  nsmul n x := ofQuot (n • x.toQuot); zsmul n x := ofQuot (n • x.toQuot)
  add_assoc _ _ _ := IdealQuotient.ext (add_assoc _ _ _)
  zero_add _ := IdealQuotient.ext (zero_add _)
  add_zero _ := IdealQuotient.ext (add_zero _)
  nsmul_zero _ := IdealQuotient.ext (zero_nsmul _)
  nsmul_succ _ _ := IdealQuotient.ext (succ_nsmul _ _)
  neg_add_cancel _ := IdealQuotient.ext (neg_add_cancel _)
  add_comm _ _ := IdealQuotient.ext (add_comm _ _)
  sub_eq_add_neg _ _ := IdealQuotient.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := IdealQuotient.ext (SubNegMonoid.zsmul_zero' _)
  zsmul_succ' _ _ := IdealQuotient.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := IdealQuotient.ext (SubNegMonoid.zsmul_neg' _ _)

/-- `K`-module structure on `IdealQuotient I hI` inherited from `A ⧸ I`. -/
instance instModule : Module K (IdealQuotient I hI) where
  smul r x := ofQuot (r • x.toQuot)
  one_smul _ := IdealQuotient.ext (one_smul K _)
  mul_smul _ _ _ := IdealQuotient.ext (mul_smul _ _ _)
  smul_zero _ := IdealQuotient.ext (smul_zero _)
  smul_add _ _ _ := IdealQuotient.ext (smul_add _ _ _)
  add_smul _ _ _ := IdealQuotient.ext (add_smul _ _ _)
  zero_smul _ := IdealQuotient.ext (zero_smul K _)

/-- Non-unital non-associative ring structure on `IdealQuotient I hI`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (IdealQuotient I hI) where
  mul x y := ofQuot <| Quotient.liftOn₂' x.toQuot y.toQuot
    (fun a b ↦ (Submodule.Quotient.mk (a * b) : A ⧸ I)) fun a₁ b₁ a₂ b₂ ha hb ↦ by
      rw [Submodule.Quotient.eq]; rw [Submodule.quotientRel_def] at ha hb
      have heq : a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) := by
        rw [sub_mul, mul_sub]; abel
      rw [heq]; exact I.add_mem (hI.2 (a₁ - a₂) ha b₁) (hI.1 a₂ (b₁ - b₂) hb)
  left_distrib := fun ⟨x⟩ ⟨y⟩ ⟨z⟩ ↦ Quotient.inductionOn₃' x y z fun a b c ↦
    IdealQuotient.ext (congrArg Submodule.Quotient.mk (mul_add a b c))
  right_distrib := fun ⟨x⟩ ⟨y⟩ ⟨z⟩ ↦ Quotient.inductionOn₃' x y z fun a b c ↦
    IdealQuotient.ext (congrArg Submodule.Quotient.mk (add_mul a b c))
  zero_mul := fun ⟨x⟩ ↦ Quotient.inductionOn' x fun a ↦
    IdealQuotient.ext (congrArg Submodule.Quotient.mk (zero_mul a))
  mul_zero := fun ⟨x⟩ ↦ Quotient.inductionOn' x fun a ↦
    IdealQuotient.ext (congrArg Submodule.Quotient.mk (mul_zero a))

/-- Left scalar-multiplication compatibility on `IdealQuotient I hI`. -/
instance instIsScalarTower [IsScalarTower K A A] :
    IsScalarTower K (IdealQuotient I hI) (IdealQuotient I hI) where
  smul_assoc r := fun ⟨x⟩ ⟨y⟩ ↦ Quotient.inductionOn₂' x y fun a b ↦
    IdealQuotient.ext (congrArg Submodule.Quotient.mk (smul_mul_assoc r a b))

/-- Right scalar-multiplication commutativity on `IdealQuotient I hI`. -/
instance instSMulCommClass [SMulCommClass K A A] :
    SMulCommClass K (IdealQuotient I hI) (IdealQuotient I hI) where
  smul_comm r := fun ⟨x⟩ ⟨y⟩ ↦ Quotient.inductionOn₂' x y fun a b ↦
    IdealQuotient.ext (congrArg Submodule.Quotient.mk (mul_smul_comm r a b).symm)

variable (I hI)

/-- The canonical quotient non-unital `K`-algebra homomorphism `A →ₙₐ[K] IdealQuotient I hI`. -/
def mk : A →ₙₐ[K] IdealQuotient I hI where
  toFun a := ofQuot (Submodule.Quotient.mk a)
  map_zero' := rfl; map_add' _ _ := rfl; map_mul' _ _ := rfl; map_smul' _ _ := rfl

/-- The quotient homomorphism `IdealQuotient.mk I hI` is surjective. -/
theorem mk_surjective : Function.Surjective (mk I hI) := fun ⟨q⟩ ↦
  Quotient.inductionOn' q fun a ↦ ⟨a, rfl⟩

/-- Induction principle on `IdealQuotient I hI` along `IdealQuotient.mk I hI`. -/
theorem inductionOn {p : IdealQuotient I hI → Prop} (q : IdealQuotient I hI)
    (h : ∀ a : A, p (mk I hI a)) : p q := by rcases mk_surjective I hI q with ⟨a, rfl⟩; exact h a

@[simp] theorem mk_toQuot (a : A) : (mk I hI a).toQuot = Submodule.Quotient.mk a := (rfl)

@[simp] theorem mk_eq_zero_iff (a : A) : mk I hI a = 0 ↔ a ∈ I :=
  ⟨fun h ↦ (Submodule.Quotient.mk_eq_zero I).mp (congrArg toQuot h),
   fun h ↦ IdealQuotient.ext ((Submodule.Quotient.mk_eq_zero I).mpr h)⟩

/-- Two elements have the same image under `IdealQuotient.mk I hI` iff their difference lies in
`I`. -/
theorem mk_eq_mk_iff (a b : A) : mk I hI a = mk I hI b ↔ a - b ∈ I := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]

/-- The canonical `K`-linear equivalence identifying `IdealQuotient I hI` with `A ⧸ I`. -/
def toSubmoduleQuotient : IdealQuotient I hI ≃ₗ[K] (A ⧸ I) where
  toFun := toQuot; invFun := ofQuot
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] theorem toSubmoduleQuotient_apply (q : IdealQuotient I hI) :
    toSubmoduleQuotient I hI q = q.toQuot := (rfl)
@[simp] theorem toSubmoduleQuotient_symm_apply (q : A ⧸ I) :
    (toSubmoduleQuotient I hI).symm q = ofQuot q := (rfl)
/-- `toSubmoduleQuotient` sends `IdealQuotient.mk I hI a` to `Submodule.Quotient.mk a`. -/
theorem toSubmoduleQuotient_mk (a : A) :
    toSubmoduleQuotient I hI (mk I hI a) = Submodule.Quotient.mk a := (rfl)
end RingQuotient

section CommRingQuotient
variable {K A : Type*} [CommRing K] [NonUnitalNonAssocCommRing A] [Module K A]
variable {I : Submodule K A} {hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I}

/-- The quotient of a commutative non-associative algebra by a two-sided ideal is commutative. -/
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing (IdealQuotient I hI) where
  mul_comm := fun ⟨x⟩ ⟨y⟩ ↦ Quotient.inductionOn₂' x y fun a b ↦
    IdealQuotient.ext (congrArg Submodule.Quotient.mk (mul_comm a b))
end CommRingQuotient

end IdealQuotient

/-- The quotient `A / Ann(A)` of a non-associative `K`-algebra `A` by its two-sided annihilator. -/
abbrev AnnihilatorQuotient (K A : Type*) [CommRing K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] :=
  IdealQuotient (NonAssocAlgebra.annihilator K A) (annihilator_isTwoSidedIdealSubmodule K A)

/-- Any quotient of an evolution algebra over a field by a two-sided ideal submodule is again an
evolution algebra (Cabrera–Siles–Velasco). -/
theorem isEvolutionAlgebra_idealQuotient {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] {I : Submodule K A} (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I)
    (hA : EvolutionAlgebra.IsEvolutionAlgebra K A) :
    EvolutionAlgebra.IsEvolutionAlgebra K (IdealQuotient I hI) := by
  rcases hA with ⟨s, b, hb⟩
  let q : A →ₙₐ[K] IdealQuotient I hI := IdealQuotient.mk I hI
  let qLin : A →ₗ[K] IdealQuotient I hI :=
    { toFun := q, map_add' := map_add q, map_smul' := map_smul q }
  let v : s → IdealQuotient I hI := fun i ↦ q (b i)
  obtain ⟨κ, a, ha_inj, hspan, hli⟩ := exists_linearIndependent' K v
  have hspan_v : Submodule.span K (Set.range v) = ⊤ := by
    have hrange : Set.range v = qLin '' Set.range b := by ext y; simp [v, qLin]
    rw [hrange, ← Submodule.map_span, b.span_eq, Submodule.map_top, LinearMap.range_eq_top]
    exact IdealQuotient.mk_surjective I hI
  let b' : Module.Basis κ K (IdealQuotient I hI) := Module.Basis.mk hli (by rw [hspan, hspan_v])
  refine EvolutionAlgebra.IsEvolutionAlgebra.of_basis b' fun i j hij ↦ ?_
  simp only [b', Module.Basis.coe_mk, Function.comp_apply, v]
  rw [← map_mul q, hb (a i) (a j) (ha_inj.ne hij), map_zero]

end IdealQuotients

/-! ### 4. Baric algebras and symmetric structure-matrix algebra models -/

section BaricAndMStructModels

/-- A `K`-algebra `A` is baric if it admits a nonzero non-unital `K`-algebra homomorphism
`ξ : A →ₙₐ[K] K` (a weight function). -/
def IsBaric (K A : Type*) [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A] : Prop :=
  ∃ ξ : A →ₙₐ[K] K, ξ ≠ 0

theorem isBaric_def (K A : Type*) [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A] :
    IsBaric K A = ∃ ξ : A →ₙₐ[K] K, ξ ≠ 0 := (rfl)

@[simp] theorem isBaric_iff (K A : Type*) [CommSemiring K] [NonUnitalNonAssocSemiring A]
    [Module K A] : IsBaric K A ↔ ∃ ξ : A →ₙₐ[K] K, ξ ≠ 0 := Iff.rfl

/-- Commutative non-associative `K`-algebra on `ι → K` defined by a family of symmetric
m-structure matrices `M : ι → Matrix ι ι K`, with `(x * y) k = x ⬝ᵥ (M k *ᵥ y)`. -/
@[ext]
structure AlgOfSymmMStruct {ι K : Type*} (M : ι → Matrix ι ι K) (hM : ∀ k, (M k).IsSymm) where
  /-- Coordinate function of an element in the standard basis. -/
  toFun : ι → K

namespace AlgOfSymmMStruct

variable {ι K : Type*} [CommRing K] {M : ι → Matrix ι ι K} {hM : ∀ k, (M k).IsSymm}

/-- Coordinatewise additive commutative group structure on `AlgOfSymmMStruct M hM`. -/
instance instAddCommGroup : AddCommGroup (AlgOfSymmMStruct M hM) where
  add x y := ⟨x.toFun + y.toFun⟩; zero := ⟨0⟩; neg x := ⟨-x.toFun⟩; sub x y := ⟨x.toFun - y.toFun⟩
  nsmul n x := ⟨n • x.toFun⟩; zsmul n x := ⟨n • x.toFun⟩
  add_assoc _ _ _ := AlgOfSymmMStruct.ext (add_assoc _ _ _)
  zero_add _ := AlgOfSymmMStruct.ext (zero_add _)
  add_zero _ := AlgOfSymmMStruct.ext (add_zero _)
  nsmul_zero _ := AlgOfSymmMStruct.ext (zero_nsmul _)
  nsmul_succ _ _ := AlgOfSymmMStruct.ext (succ_nsmul _ _)
  neg_add_cancel _ := AlgOfSymmMStruct.ext (neg_add_cancel _)
  add_comm _ _ := AlgOfSymmMStruct.ext (add_comm _ _)
  sub_eq_add_neg _ _ := AlgOfSymmMStruct.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := AlgOfSymmMStruct.ext (SubNegMonoid.zsmul_zero' _)
  zsmul_succ' _ _ := AlgOfSymmMStruct.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := AlgOfSymmMStruct.ext (SubNegMonoid.zsmul_neg' _ _)

/-- Coordinatewise `K`-module structure on `AlgOfSymmMStruct M hM`. -/
instance instModule : Module K (AlgOfSymmMStruct M hM) where
  smul r x := ⟨r • x.toFun⟩
  one_smul _ := AlgOfSymmMStruct.ext (one_smul K _)
  mul_smul _ _ _ := AlgOfSymmMStruct.ext (mul_smul _ _ _)
  smul_zero _ := AlgOfSymmMStruct.ext (smul_zero _)
  smul_add _ _ _ := AlgOfSymmMStruct.ext (smul_add _ _ _)
  add_smul _ _ _ := AlgOfSymmMStruct.ext (add_smul _ _ _)
  zero_smul _ := AlgOfSymmMStruct.ext (zero_smul K _)

@[simp] theorem zero_toFun (k : ι) : (0 : AlgOfSymmMStruct M hM).toFun k = 0 := (rfl)
@[simp] theorem add_toFun (x y : AlgOfSymmMStruct M hM) (k : ι) :
    (x + y).toFun k = x.toFun k + y.toFun k := (rfl)
@[simp] theorem neg_toFun (x : AlgOfSymmMStruct M hM) (k : ι) : (-x).toFun k = -x.toFun k := (rfl)
@[simp] theorem sub_toFun (x y : AlgOfSymmMStruct M hM) (k : ι) :
    (x - y).toFun k = x.toFun k - y.toFun k := (rfl)
@[simp] theorem smul_toFun (r : K) (x : AlgOfSymmMStruct M hM) (k : ι) :
    (r • x).toFun k = r * x.toFun k := (rfl)

/-- Non-unital non-associative commutative ring structure on `AlgOfSymmMStruct M hM`. -/
instance instNonUnitalNonAssocCommRing [Fintype ι] :
    NonUnitalNonAssocCommRing (AlgOfSymmMStruct M hM) where
  mul x y := ⟨fun k ↦ x.toFun ⬝ᵥ (M k *ᵥ y.toFun)⟩
  left_distrib x y z := by
    ext k; change x.toFun ⬝ᵥ (M k *ᵥ (y.toFun + z.toFun)) = _
    rw [Matrix.mulVec_add, dotProduct_add]; rfl
  right_distrib x y z := by
    ext k; change (x.toFun + y.toFun) ⬝ᵥ (M k *ᵥ z.toFun) = _
    rw [add_dotProduct]; rfl
  zero_mul x := by ext k; change (0 : ι → K) ⬝ᵥ (M k *ᵥ x.toFun) = 0; simp
  mul_zero x := by ext k; change x.toFun ⬝ᵥ (M k *ᵥ (0 : ι → K)) = 0; simp
  mul_comm x y := by
    ext k; change x.toFun ⬝ᵥ (M k *ᵥ y.toFun) = y.toFun ⬝ᵥ (M k *ᵥ x.toFun)
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (hM k).eq, dotProduct_comm]

@[simp] theorem mul_toFun [Fintype ι] (x y : AlgOfSymmMStruct M hM) (k : ι) :
    (x * y).toFun k = x.toFun ⬝ᵥ (M k *ᵥ y.toFun) := (rfl)

/-- Left scalar-multiplication compatibility on `AlgOfSymmMStruct M hM`. -/
instance instIsScalarTower [Fintype ι] :
    IsScalarTower K (AlgOfSymmMStruct M hM) (AlgOfSymmMStruct M hM) where
  smul_assoc r x y := by
    change (r • x) * y = r • (x * y); ext k
    change (r • x.toFun) ⬝ᵥ (M k *ᵥ y.toFun) = r * (x.toFun ⬝ᵥ (M k *ᵥ y.toFun))
    rw [smul_dotProduct, smul_eq_mul]

/-- Right scalar-multiplication commutativity on `AlgOfSymmMStruct M hM`. -/
instance instSMulCommClass [Fintype ι] :
    SMulCommClass K (AlgOfSymmMStruct M hM) (AlgOfSymmMStruct M hM) where
  smul_comm r x y := by
    change r • (x * y) = x * (r • y); ext k
    change r * (x.toFun ⬝ᵥ (M k *ᵥ y.toFun)) = x.toFun ⬝ᵥ (M k *ᵥ (r • y.toFun))
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- Canonical `K`-linear equivalence identifying `AlgOfSymmMStruct M hM` with `ι → K`. -/
def toFunEquiv (M : ι → Matrix ι ι K) (hM : ∀ k, (M k).IsSymm) :
    AlgOfSymmMStruct M hM ≃ₗ[K] (ι → K) where
  toFun := toFun; invFun := mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] theorem toFunEquiv_apply (M : ι → Matrix ι ι K) (hM : ∀ k, (M k).IsSymm)
    (x : AlgOfSymmMStruct M hM) : toFunEquiv M hM x = x.toFun := (rfl)
@[simp] theorem toFunEquiv_symm_apply (M : ι → Matrix ι ι K) (hM : ∀ k, (M k).IsSymm)
    (v : ι → K) : (toFunEquiv M hM).symm v = ⟨v⟩ := (rfl)

/-- The standard basis of `AlgOfSymmMStruct M hM`. -/
noncomputable def stdBasis [Fintype ι] (M : ι → Matrix ι ι K) (hM : ∀ k, (M k).IsSymm) :
    Module.Basis ι K (AlgOfSymmMStruct M hM) := (Pi.basisFun K ι).map (toFunEquiv M hM).symm

/-- `AlgOfSymmMStruct M hM` is a finite `K`-module whenever `ι` is finite. -/
instance instFinite [Fintype ι] : Module.Finite K (AlgOfSymmMStruct M hM) :=
  Module.Finite.of_basis (stdBasis M hM)

@[simp] theorem stdBasis_apply [Fintype ι] [DecidableEq ι] (i j : ι) :
    (stdBasis M hM i).toFun j = if j = i then 1 else 0 := by
  simp only [stdBasis, Module.Basis.map_apply, toFunEquiv_symm_apply, Pi.basisFun_apply,
    Pi.single_apply]

@[simp] theorem stdBasis_repr_apply [Fintype ι] (x : AlgOfSymmMStruct M hM) (i : ι) :
    (stdBasis M hM).repr x i = x.toFun i := (rfl)

@[simp] theorem mStructMatrix_stdBasis [Fintype ι] (k : ι) :
    mStructMatrix (stdBasis M hM) k = M k := by
  classical
  ext i j
  rw [mStructMatrix_apply, stdBasis_repr_apply, mul_toFun]
  have hi : (stdBasis M hM i).toFun = Pi.single i (1 : K) := by
    simp [stdBasis, toFunEquiv_symm_apply]
  have hj : (stdBasis M hM j).toFun = Pi.single j (1 : K) := by
    simp [stdBasis, toFunEquiv_symm_apply]
  rw [hi, hj, Matrix.mulVec_single_one, single_dotProduct, one_mul]; rfl

/-- A nonzero weight vector `w : ι → K` satisfying `∑ k, M k i j * w k = w i * w j` for all
`i, j` makes `AlgOfSymmMStruct M hM` a baric algebra. -/
theorem isBaric_of_weight [Fintype ι] (w : ι → K) (hw : ∃ i, w i ≠ 0)
    (hmul : ∀ i j, ∑ k, M k i j * w k = w i * w j) :
    IsBaric K (AlgOfSymmMStruct M hM) := by
  classical
  let ξ : AlgOfSymmMStruct M hM →ₙₐ[K] K :=
    { toFun := fun x ↦ ∑ k, x.toFun k * w k
      map_zero' := by simp
      map_add' := fun x y ↦ by simp only [add_toFun, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        simp only [smul_toFun, MonoidHom.id_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
      map_mul' := fun x y ↦ by
        simp only [mul_toFun, dotProduct, Matrix.mulVec]
        calc
          ∑ k, (∑ i, x.toFun i * ∑ j, M k i j * y.toFun j) * w k
              = ∑ i, ∑ j, ∑ k, x.toFun i * y.toFun j * (M k i j * w k) := by
                simp only [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
          _ = ∑ i, ∑ j, x.toFun i * y.toFun j * (w i * w j) := by
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                rw [← Finset.mul_sum, hmul i j]
          _ = (∑ i, x.toFun i * w i) * ∑ j, y.toFun j * w j := by
                symm; rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by ring }
  refine ⟨ξ, fun h0 ↦ ?_⟩
  rcases hw with ⟨i, hi⟩
  have hval := congrArg (fun f : AlgOfSymmMStruct M hM →ₙₐ[K] K ↦ f (stdBasis M hM i)) h0
  change (∑ k, (stdBasis M hM i).toFun k * w k) = 0 at hval
  simp only [stdBasis_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at hval
  exact hi hval

end AlgOfSymmMStruct

end BaricAndMStructModels

end Papers.arxiv_2102_04493
