module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarjick Bakshi, "Smooth torus quotients of
   Richardson varieties in the Grassmannian", arXiv:2112.08036,
   https://arxiv.org/abs/2112.08036, DOI: https://doi.org/10.1142/s0219498825501245. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_2112_08036.ChartMatrices
public import TauCeti.RingTheory.RegularLocalRing.Locus

import PaperLib.AlgebraicGeometry.RegularLocus.Basic
import PaperLib.AlgebraicGeometry.RegularLocus.Smooth
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import TauCeti.RingTheory.RegularLocalRing.Descent
import TauCeti.RingTheory.Smooth.Regular

/-!
# Affine Big-Cell Transversality and Product Regularity on Grassmannian Charts

Affine Billey--Coskun big-cell transversality and product-regularity theorem on a standard
Grassmannian affine chart `U_{I₀} = Spec(K[X])` over a perfect field `K`.

## Main declarations

- `ChartQuot`, `ChartQuotProd`, `BigCellProdBase`, `ParabolicProdBase`, `BigCellLoc`,
  `ParabolicLduLoc`, `ParabolicLoc`: affine chart quotient and localized big-cell/parabolic rings.
- `bigCellParabolicAlgEquiv`: explicit `K`-algebra isomorphism
  `BigCellLoc Jw Jv ≃ₐ[K] ParabolicLoc Jw Jv`.
- `mem_regularLocus_sup_iff_of_borel_invariance`: Billey--Coskun affine product-regularity criterion
  for `B`- and `B⁻`-invariant ideals.

## Source correspondence

- Sarjick Bakshi, *Smooth torus quotients of Richardson varieties in the Grassmannian*
  (`arXiv:2112.08036`), Section 3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_08036

open scoped TensorProduct Matrix
open OrderDual

universe u

/-! ### Explicit `K`-algebra isomorphism between localized big-cell and parabolic rings -/

section BigCellParabolicEquiv

variable {K : Type u} [CommRing K] {k n : ℕ} {I₀ : Set.powersetCard (Fin n) k}
variable {Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)}

/-- Coordinate ring of the affine chart slice `Spec(K[X] ⧸ J)`. -/
abbrev ChartQuot (J : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)) : Type u :=
  MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K ⧸ J

/-- Coordinate ring `BigCellRing K n ⊗[K] (K[X] ⧸ (Jw ⊔ Jv))` before chart-open localization. -/
abbrev BigCellProdBase
    (Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)) : Type u :=
  BigCellRing K n ⊗[K] ChartQuot (Jw ⊔ Jv)

/-- Product coordinate ring `(K[X] ⧸ Jw) ⊗[K] (K[X] ⧸ Jv)` of the two chart slices. -/
@[expose] def ChartQuotProd
    (Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)) : Type u :=
  ChartQuot Jw ⊗[K] ChartQuot Jv

noncomputable instance instCommRingChartQuotProd
    (Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)) :
    CommRing (ChartQuotProd Jw Jv) :=
  Algebra.TensorProduct.instCommRing

noncomputable instance instAlgebraChartQuotProd
    (Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)) :
    Algebra K (ChartQuotProd Jw Jv) :=
  Algebra.TensorProduct.instAlgebra

/-- Coordinate ring `((K[X] ⧸ Jw) ⊗[K] (K[X] ⧸ Jv)) ⊗[K] ParabolicRing K I₀`. -/
abbrev ParabolicProdBase
    (Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)) : Type u :=
  ChartQuotProd Jw Jv ⊗[K] ParabolicRing K I₀

/-- Universal chart coordinates in `BigCellProdBase Jw Jv`. -/
noncomputable def lhsCoords
    (Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K))
    (p : Module.Grassmannian.PluckerChartIdx I₀) : BigCellProdBase Jw Jv :=
  (1 : BigCellRing K n) ⊗ₜ[K] Ideal.Quotient.mk (Jw ⊔ Jv) (MvPolynomial.X p)

/-- Universal lower unitriangular matrix in `BigCellProdBase Jw Jv`. -/
noncomputable def lhsLower
    (Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)) :
    Matrix (Fin n) (Fin n) (BigCellProdBase Jw Jv) :=
  (univLower K n).map (Algebra.TensorProduct.includeLeft :
    BigCellRing K n →ₐ[K] BigCellProdBase Jw Jv)

/-- Universal invertible upper-triangular matrix in `BigCellProdBase Jw Jv`. -/
noncomputable def lhsUpper
    (Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)) :
    Matrix (Fin n) (Fin n) (BigCellProdBase Jw Jv) :=
  (univUpper K n).map (Algebra.TensorProduct.includeLeft :
    BigCellRing K n →ₐ[K] BigCellProdBase Jw Jv)

/-- Localization element on `BigCellProdBase Jw Jv`. -/
noncomputable def lhsLocElem
    (Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)) :
    BigCellProdBase Jw Jv :=
  (colBlock I₀ (chartMat I₀ (lhsCoords Jw Jv) * (lhsUpper Jw Jv)⁻¹ᵀ)).det *
    (colBlock I₀ (chartMat I₀ (lhsCoords Jw Jv) * (lhsLower Jw Jv)ᵀ)).det

/-- Localized big-cell coordinate ring `(U⁻ × B × U^v_w)_{lhsLocElem}`. -/
abbrev BigCellLoc (Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)) :
    Type u :=
  Localization.Away (lhsLocElem Jw Jv)

/-- Universal parabolic matrix in `ParabolicProdBase Jw Jv`. -/
noncomputable def rhsParabolic
    (Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)) :
    Matrix (Fin n) (Fin n) (ParabolicProdBase Jw Jv) :=
  (univParabolic K I₀).map (Algebra.TensorProduct.includeRight :
    ParabolicRing K I₀ →ₐ[K] ParabolicProdBase Jw Jv)

/-- Universal `U_w`-coordinates in `ParabolicProdBase Jw Jv`. -/
noncomputable def rhsCoordsW
    (Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K))
    (p : Module.Grassmannian.PluckerChartIdx I₀) : ParabolicProdBase Jw Jv :=
  (Ideal.Quotient.mk Jw (MvPolynomial.X p) ⊗ₜ[K] (1 : ChartQuot Jv) :
    ChartQuotProd Jw Jv) ⊗ₜ[K] 1

/-- Universal `U^v`-coordinates in `ParabolicProdBase Jw Jv`. -/
noncomputable def rhsCoordsV
    (Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K))
    (p : Module.Grassmannian.PluckerChartIdx I₀) : ParabolicProdBase Jw Jv :=
  ((1 : ChartQuot Jw) ⊗ₜ[K] Ideal.Quotient.mk Jv (MvPolynomial.X p) :
    ChartQuotProd Jw Jv) ⊗ₜ[K] 1

/-- The transported group element `g = (sectionMat I₀ (-M) * h * sectionMat I₀ N)ᵀ`. -/
noncomputable def rhsGroupMat
    (Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)) :
    Matrix (Fin n) (Fin n) (ParabolicProdBase Jw Jv) :=
  (sectionMat I₀ (-(rhsCoordsW Jw Jv)) * rhsParabolic Jw Jv *
    sectionMat I₀ (rhsCoordsV Jw Jv))ᵀ

/-- Leading principal minor product of `rhsGroupMat Jw Jv`. -/
noncomputable def rhsMinorProd
    (Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)) :
    ParabolicProdBase Jw Jv :=
  Matrix.leadingBlockMinorProduct (id : Fin n → Fin n) (rhsGroupMat Jw Jv)

/-- Intermediate localization inverting `rhsMinorProd Jw Jv`. -/
abbrev ParabolicLduLoc (Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)) :
    Type u :=
  Localization.Away (rhsMinorProd Jw Jv)

private theorem isUnit_leadingBlockMinors_rhsGroupMat
    (Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)) (i : Fin n) :
    IsUnit (((rhsGroupMat Jw Jv).map (algebraMap (ParabolicProdBase Jw Jv)
      (ParabolicLduLoc Jw Jv))).toSquareBlockProp (fun j ↦ id j ≤ id i)).det := by
  apply (Matrix.isUnit_leadingBlockMinorProduct_iff (id : Fin n → Fin n) _).mp _ i
  rw [Matrix.leadingBlockMinorProduct_map]
  exact IsLocalization.Away.algebraMap_isUnit (rhsMinorProd Jw Jv)

/-- The unique LDU factorization of `rhsGroupMat` over `ParabolicLduLoc Jw Jv`. -/
noncomputable def rhsLDU
    (Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)) :
    Matrix.BlockLDU (id : Fin n → Fin n)
      ((rhsGroupMat Jw Jv).map
        (algebraMap (ParabolicProdBase Jw Jv) (ParabolicLduLoc Jw Jv))) :=
  Matrix.BlockLDU.ofIsUnitLeadingBlockMinors (isUnit_leadingBlockMinors_rhsGroupMat Jw Jv)

/-- The upper-triangular factor `b = D * U` of `rhsLDU Jw Jv`. -/
noncomputable def rhsUpper
    (Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)) :
    Matrix (Fin n) (Fin n) (ParabolicLduLoc Jw Jv) :=
  (rhsLDU Jw Jv).middle * (rhsLDU Jw Jv).upper

/-- The chart-membership determinant `det((M * bᵀ)[:, I₀])` over `ParabolicLduLoc Jw Jv`. -/
noncomputable def rhsChartDet
    (Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)) :
    ParabolicLduLoc Jw Jv :=
  (colBlock I₀ ((chartMat I₀ (rhsCoordsW Jw Jv)).map
    (algebraMap (ParabolicProdBase Jw Jv) (ParabolicLduLoc Jw Jv)) * (rhsUpper Jw Jv)ᵀ)).det

/-- Fully localized parabolic coordinate ring `(P_{I₀} × U_w × U^v)_{rhsMinorProd, rhsChartDet}`. -/
abbrev ParabolicLoc (Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)) :
    Type u :=
  Localization.Away (rhsChartDet Jw Jv)

private theorem blockTriangular_inv_upper {R : Type*} [CommRing R] {b : Matrix (Fin n) (Fin n) R}
    (hb : b.BlockTriangular (id : Fin n → Fin n)) (hbdet : IsUnit b.det) :
    b⁻¹.BlockTriangular (id : Fin n → Fin n) := by
  let := b.invertibleOfIsUnitDet hbdet
  exact Matrix.blockTriangular_inv_of_blockTriangular hb

private theorem ker_aeval_quotient_mk
    (J : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K))
    {R : Type*} [CommRing R] [Algebra K R] (f : ChartQuot J →ₐ[K] R) :
    J ≤ RingHom.ker (MvPolynomial.aeval
      (fun p ↦ f (Ideal.Quotient.mk J (MvPolynomial.X p)))).toRingHom := by
  intro x hx
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hcomp : MvPolynomial.aeval (R := K) (fun p ↦ f (Ideal.Quotient.mk J (MvPolynomial.X p))) =
      f.comp (Ideal.Quotient.mkₐ K J) := by
    apply MvPolynomial.algHom_ext; intro p; simp
  rw [hcomp, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

private theorem ldu_of_lower_mul_upper {R : Type*} [CommRing R] {u b G : Matrix (Fin n) (Fin n) R}
    (hu : u.BlockUnitriangular (toDual ∘ (id : Fin n → Fin n)))
    (hb : b.BlockTriangular (id : Fin n → Fin n)) (hbdet : IsUnit b.det)
    (F : Matrix.BlockLDU (id : Fin n → Fin n) G) (hG : G = u * b) :
    F.lower = u ∧ F.middle * F.upper = b := by
  subst hG
  let D : Matrix (Fin n) (Fin n) R := Matrix.diagonal b.diag
  have hDdet : IsUnit D.det := by
    rw [Matrix.det_diagonal]
    have hdet : b.det = ∏ i : Fin n, b i i := Matrix.det_of_isUpperTriangular hb
    simpa [Matrix.diag_apply, ← hdet] using hbdet
  have hD₁ : D.BlockTriangular (id : Fin n → Fin n) := Matrix.blockTriangular_diagonal _
  have hD₂ : D.BlockTriangular (toDual ∘ (id : Fin n → Fin n)) := Matrix.blockTriangular_diagonal _
  let U : Matrix (Fin n) (Fin n) R := D⁻¹ * b
  have hU : U.BlockUnitriangular (id : Fin n → Fin n) := by
    have hDinv_tri : D⁻¹.BlockTriangular (id : Fin n → Fin n) :=
      blockTriangular_inv_upper hD₁ hDdet
    rw [Matrix.blockUnitriangular_iff]
    refine ⟨hDinv_tri.mul hb, fun i j hij ↦ ?_⟩
    have hij' : i = j := hij; subst hij'
    have hDinv_diag : ∀ r : Fin n, D⁻¹ r r * b r r = 1 := fun r ↦ by
      have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul D hDdet) r) r
      rw [Matrix.mul_apply, Finset.sum_eq_single r] at h1
      · simpa [D] using h1
      · intro t _ htr; simp [D, htr]
      · intro h; exact absurd (Finset.mem_univ _) h
    change (D⁻¹ * b) i i = (1 : Matrix (Fin n) (Fin n) R) i i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simpa using hDinv_diag i
    · intro t _ hti
      by_cases hlt : t < i
      · rw [hDinv_tri hlt, zero_mul]
      · rw [hb (lt_of_le_of_ne (not_lt.mp hlt) hti.symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  let G₀ : Matrix.BlockLDU (id : Fin n → Fin n) (u * b) :=
    { lower := u, middle := D, upper := U
      lower_unitriangular := hu, middle_triangular := hD₁,
      middle_triangular_toDual := hD₂, upper_unitriangular := hU,
      isUnit_det_middle := hDdet,
      mul_eq := by rw [Matrix.mul_assoc u D U, ← Matrix.mul_assoc D,
        Matrix.mul_nonsing_inv D hDdet, Matrix.one_mul] }
  have hFG : F = G₀ := Subsingleton.elim F G₀
  rw [hFG]
  exact ⟨rfl, by simp [G₀, U, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv D hDdet]⟩

/-- Canonical `K`-algebra map `ParabolicLduLoc Jw Jv →ₐ[K] ParabolicLoc Jw Jv`. -/
private noncomputable def lduToLoc
    (Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)) :
    ParabolicLduLoc Jw Jv →ₐ[K] ParabolicLoc Jw Jv :=
  IsScalarTower.toAlgHom K (ParabolicLduLoc Jw Jv) (ParabolicLoc Jw Jv)

/-- Canonical `K`-algebra map `ParabolicProdBase Jw Jv →ₐ[K] ParabolicLoc Jw Jv`. -/
private noncomputable def rhsToLoc
    (Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)) :
    ParabolicProdBase Jw Jv →ₐ[K] ParabolicLoc Jw Jv :=
  (lduToLoc Jw Jv).comp
    (IsScalarTower.toAlgHom K (ParabolicProdBase Jw Jv) (ParabolicLduLoc Jw Jv))

/-- Canonical `K`-algebra map `BigCellProdBase Jw Jv →ₐ[K] BigCellLoc Jw Jv`. -/
private noncomputable def lhsToLoc
    (Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)) :
    BigCellProdBase Jw Jv →ₐ[K] BigCellLoc Jw Jv :=
  IsScalarTower.toAlgHom K (BigCellProdBase Jw Jv) (BigCellLoc Jw Jv)

private theorem matrix_map_map_algHom {A B C : Type*} [Semiring A] [Semiring B] [Semiring C]
    [Algebra K A] [Algebra K B] [Algebra K C] {l m : Type*}
    (M : Matrix l m A) (φ : A →ₐ[K] B) (ψ : B →ₐ[K] C) :
    (M.map φ).map ψ = M.map (ψ.comp φ) := by
  ext i j; rfl

private theorem lhsLower_map_algHom {R : Type*} [Semiring R] [Algebra K R]
    (φ : BigCellProdBase Jw Jv →ₐ[K] R) :
    (lhsLower Jw Jv).map φ =
      (univLower K n).map (φ.comp (Algebra.TensorProduct.includeLeft :
        BigCellRing K n →ₐ[K] BigCellProdBase Jw Jv)) :=
  matrix_map_map_algHom (univLower K n) _ φ

private theorem lhsUpper_map_algHom {R : Type*} [Semiring R] [Algebra K R]
    (φ : BigCellProdBase Jw Jv →ₐ[K] R) :
    (lhsUpper Jw Jv).map φ =
      (univUpper K n).map (φ.comp (Algebra.TensorProduct.includeLeft :
        BigCellRing K n →ₐ[K] BigCellProdBase Jw Jv)) :=
  matrix_map_map_algHom (univUpper K n) _ φ

private theorem rhsParabolic_map_algHom {R : Type*} [Semiring R] [Algebra K R]
    (φ : ParabolicProdBase Jw Jv →ₐ[K] R) :
    (rhsParabolic Jw Jv).map φ =
      (univParabolic K I₀).map (φ.comp (Algebra.TensorProduct.includeRight :
        ParabolicRing K I₀ →ₐ[K] ParabolicProdBase Jw Jv)) :=
  matrix_map_map_algHom (univParabolic K I₀) _ φ

private theorem rhsLoc_identities
    (Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)) :
    let u := (rhsLDU Jw Jv).lower.map (lduToLoc Jw Jv)
    let b := (rhsUpper Jw Jv).map (lduToLoc Jw Jv)
    let h := (rhsParabolic Jw Jv).map (rhsToLoc Jw Jv)
    let φw := ⇑(rhsToLoc Jw Jv) ∘ rhsCoordsW Jw Jv
    let φv := ⇑(rhsToLoc Jw Jv) ∘ rhsCoordsV Jw Jv
    IsParabolic I₀ h ∧ IsUnit (parabolicTopBlock I₀ h).det ∧
      u * b = (sectionMat I₀ (-φw) * h * sectionMat I₀ φv)ᵀ ∧
      chartMat I₀ φw * (u * b)ᵀ = parabolicTopBlock I₀ h * chartMat I₀ φv ∧
      IsUnit (colBlock I₀ (chartMat I₀ φw * bᵀ)).det := by
  intro u b h φw φv
  let ι₁ := IsScalarTower.toAlgHom K (ParabolicProdBase Jw Jv) (ParabolicLduLoc Jw Jv)
  let ι₂ := lduToLoc Jw Jv
  have hh : IsParabolic I₀ h :=
    isParabolic_map_algHom I₀ (rhsToLoc Jw Jv)
      (isParabolic_map_algHom I₀ (Algebra.TensorProduct.includeRight :
        ParabolicRing K I₀ →ₐ[K] ParabolicProdBase Jw Jv) (isParabolic_univParabolic K I₀))
  have hhTop : IsUnit (parabolicTopBlock I₀ h).det := by
    have h1 : IsUnit (parabolicTopBlock I₀ (rhsParabolic Jw Jv)).det := by
      rw [rhsParabolic, parabolicTopBlock_map]
      exact isUnit_det_map_of_algHom (Algebra.TensorProduct.includeRight :
        ParabolicRing K I₀ →ₐ[K] ParabolicProdBase Jw Jv)
        (isUnit_det_parabolicTopBlock_univParabolic K I₀)
    rw [parabolicTopBlock_map]
    exact isUnit_det_map_of_algHom (rhsToLoc Jw Jv) h1
  have hub : u * b = (sectionMat I₀ (-φw) * h * sectionMat I₀ φv)ᵀ := by
    have h1 : u * b = ((rhsLDU Jw Jv).lower * rhsUpper Jw Jv).map ι₂ :=
      (matrix_map_mul_algHom ι₂ _ _).symm
    have h2 : (rhsLDU Jw Jv).lower * rhsUpper Jw Jv = (rhsGroupMat Jw Jv).map ι₁ := by
      rw [rhsUpper, ← Matrix.mul_assoc, (rhsLDU Jw Jv).mul_eq]; rfl
    rw [h1, h2, matrix_map_map_algHom]
    change (rhsGroupMat Jw Jv).map (rhsToLoc Jw Jv) = _
    rw [rhsGroupMat, Matrix.transpose_map, matrix_map_mul_algHom, matrix_map_mul_algHom,
      sectionMat_map_algHom, sectionMat_map_algHom]
    have hneg : ⇑(rhsToLoc Jw Jv) ∘ (-(rhsCoordsW Jw Jv)) = -φw := by ext p; simp [φw]
    rw [hneg]
  have htrans : chartMat I₀ φw * (u * b)ᵀ = parabolicTopBlock I₀ h * chartMat I₀ φv := by
    rw [hub, Matrix.transpose_transpose, ← selectorMat_mul_sectionMat I₀ φw]
    calc selectorMat I₀ (ParabolicLoc Jw Jv) * sectionMat I₀ φw *
            (sectionMat I₀ (-φw) * h * sectionMat I₀ φv)
        = selectorMat I₀ (ParabolicLoc Jw Jv) *
            ((sectionMat I₀ φw * sectionMat I₀ (-φw)) * h * sectionMat I₀ φv) := by
          simp only [Matrix.mul_assoc]
      _ = (selectorMat I₀ (ParabolicLoc Jw Jv) * h) * sectionMat I₀ φv := by
          rw [sectionMat_mul_neg, Matrix.one_mul, Matrix.mul_assoc]
      _ = parabolicTopBlock I₀ h * chartMat I₀ φv := by
          rw [selectorMat_mul_of_isParabolic I₀ hh, Matrix.mul_assoc, selectorMat_mul_sectionMat]
  have hAdet : IsUnit (colBlock I₀ (chartMat I₀ φw * bᵀ)).det := by
    have heq : colBlock I₀ (chartMat I₀ φw * bᵀ) =
        (colBlock I₀ ((chartMat I₀ (rhsCoordsW Jw Jv)).map ι₁ * (rhsUpper Jw Jv)ᵀ)).map ι₂ := by
      rw [← colBlock_map, matrix_map_mul_algHom, matrix_map_map_algHom, Matrix.transpose_map]
      have hch : (chartMat I₀ (rhsCoordsW Jw Jv)).map (rhsToLoc Jw Jv) = chartMat I₀ φw :=
        chartMat_map_algHom I₀ (rhsToLoc Jw Jv) (rhsCoordsW Jw Jv)
      rw [show ι₂.comp ι₁ = rhsToLoc Jw Jv from rfl, hch]
    rw [heq, ← map_det_of_algHom ι₂]
    exact IsLocalization.Away.algebraMap_isUnit (rhsChartDet Jw Jv)
  exact ⟨hh, hhTop, hub, htrans, hAdet⟩

private theorem isUnit_det_map_includeLeft {A C : Type u} [CommRing A] [CommRing C]
    [Algebra K A] [Algebra K C] {M : Matrix (Fin n) (Fin n) A} (hM : IsUnit M.det) :
    IsUnit (M.map (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] C)).det :=
  isUnit_det_map_of_algHom (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] C) hM

private theorem isUnit_det_map_toLoc {R : Type u} [CommRing R] [Algebra K R] (r : R)
    {M : Matrix (Fin n) (Fin n) R} (hM : IsUnit M.det) :
    IsUnit (M.map (IsScalarTower.toAlgHom K R (Localization.Away r))).det :=
  isUnit_det_map_of_algHom (IsScalarTower.toAlgHom K R (Localization.Away r)) hM

private theorem liftAlgHom_unit_comp {R S : Type u} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (r : R) (f : R →ₐ[K] S) (hf : IsUnit (f r)) :
    ∃ g : Localization.Away r →ₐ[K] S,
      g.comp (IsScalarTower.toAlgHom K R (Localization.Away r)) = f := by
  let g : Localization.Away r →ₐ[K] S := IsLocalization.Away.liftAlgHom r hf
  exact ⟨g, by ext x; exact IsLocalization.Away.lift_eq r hf x⟩

private theorem localization_away_algHom_ext {R S : Type u} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (r : R) {f₁ f₂ : Localization.Away r →ₐ[K] S}
    (h : f₁.comp (IsScalarTower.toAlgHom K R (Localization.Away r)) =
      f₂.comp (IsScalarTower.toAlgHom K R (Localization.Away r))) : f₁ = f₂ := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers r)
  exact congrArg AlgHom.toRingHom h

private theorem localization_away_algHom_ext_id {R : Type u} [CommRing R] [Algebra K R]
    (r : R) {f : Localization.Away r →ₐ[K] Localization.Away r}
    (h : f.comp (IsScalarTower.toAlgHom K R (Localization.Away r)) =
      IsScalarTower.toAlgHom K R (Localization.Away r)) :
    f = AlgHom.id K (Localization.Away r) :=
  localization_away_algHom_ext r h

private theorem localization_away₂_algHom_ext_id {R : Type u} [CommRing R] [Algebra K R]
    (r₁ : R) (r₂ : Localization.Away r₁)
    {f : Localization.Away r₂ →ₐ[K] Localization.Away r₂}
    (h : f.comp ((IsScalarTower.toAlgHom K (Localization.Away r₁) (Localization.Away r₂)).comp
      (IsScalarTower.toAlgHom K R (Localization.Away r₁))) =
      (IsScalarTower.toAlgHom K (Localization.Away r₁) (Localization.Away r₂)).comp
        (IsScalarTower.toAlgHom K R (Localization.Away r₁))) :
    f = AlgHom.id K (Localization.Away r₂) := by
  apply localization_away_algHom_ext_id r₂
  apply localization_away_algHom_ext r₁
  simpa [AlgHom.comp_assoc] using h

private theorem isUnit_det_lhsUpper
    (Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)) :
    IsUnit (lhsUpper Jw Jv).det :=
  isUnit_det_map_includeLeft (isUnit_det_univUpper K n)

private theorem isUnit_det_lhsUpper_loc
    (Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)) :
    IsUnit ((lhsUpper Jw Jv).map (lhsToLoc Jw Jv)).det :=
  isUnit_det_map_toLoc (lhsLocElem Jw Jv) (isUnit_det_lhsUpper Jw Jv)

private theorem lhsLoc_isUnit_dets
    (Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)) :
    IsUnit (colBlock I₀ (chartMat I₀ (⇑(lhsToLoc Jw Jv) ∘ lhsCoords Jw Jv) *
        ((lhsUpper Jw Jv).map (lhsToLoc Jw Jv))⁻¹ᵀ)).det ∧
      IsUnit (colBlock I₀ (chartMat I₀ (⇑(lhsToLoc Jw Jv) ∘ lhsCoords Jw Jv) *
        ((lhsLower Jw Jv).map (lhsToLoc Jw Jv))ᵀ)).det := by
  let j := lhsToLoc Jw Jv
  have hlocUnit : IsUnit (j (lhsLocElem Jw Jv)) := IsLocalization.Away.algebraMap_isUnit _
  have hUpperDet : IsUnit (lhsUpper Jw Jv).det := isUnit_det_lhsUpper Jw Jv
  refine ⟨?_, ?_⟩
  · have h1 : IsUnit (j (colBlock I₀ (chartMat I₀ (lhsCoords Jw Jv) *
        (lhsUpper Jw Jv)⁻¹ᵀ)).det) :=
      isUnit_of_mul_isUnit_left (by simpa [lhsLocElem, map_mul] using hlocUnit)
    rw [map_det_colBlock_chartMat_mul_inv_transpose I₀ j (lhsCoords Jw Jv) hUpperDet] at h1
    exact h1
  · have h2 : IsUnit (j (colBlock I₀ (chartMat I₀ (lhsCoords Jw Jv) *
        (lhsLower Jw Jv)ᵀ)).det) :=
      isUnit_of_mul_isUnit_right (by simpa [lhsLocElem, map_mul] using hlocUnit)
    rw [map_det_colBlock_chartMat_mul_transpose I₀ j (lhsCoords Jw Jv) (lhsLower Jw Jv)] at h2
    exact h2

private theorem isUnit_det_prod_from_trans {R : Type u} [CommRing R]
    {u b h : Matrix (Fin n) (Fin n) R}
    {φw φv : Module.Grassmannian.PluckerChartIdx I₀ → R}
    (hbdet : IsUnit b.det) (hhTop : IsUnit (parabolicTopBlock I₀ h).det)
    (htrans : chartMat I₀ φw * (u * b)ᵀ = parabolicTopBlock I₀ h * chartMat I₀ φv)
    (hAdet : IsUnit (colBlock I₀ (chartMat I₀ φw * bᵀ)).det) :
    let φ' := normalizeCoords I₀ (chartMat I₀ φw * bᵀ)
    IsUnit ((colBlock I₀ (chartMat I₀ φ' * b⁻¹ᵀ)).det *
      (colBlock I₀ (chartMat I₀ φ' * uᵀ)).det) := by
  intro φ'
  let A := colBlock I₀ (chartMat I₀ φw * bᵀ)
  have hchart' : chartMat I₀ φ' = A⁻¹ * (chartMat I₀ φw * bᵀ) := chartMat_normalizeCoords I₀ hAdet
  have hcol1 : colBlock I₀ (chartMat I₀ φ' * b⁻¹ᵀ) = A⁻¹ := by
    rw [hchart', Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul b hbdet, Matrix.transpose_one, Matrix.mul_one,
      colBlock_mul, colBlock_chartMat, Matrix.mul_one]
  have hcol2 : colBlock I₀ (chartMat I₀ φ' * uᵀ) = A⁻¹ * parabolicTopBlock I₀ h := by
    have hmul : chartMat I₀ φ' * uᵀ = A⁻¹ * (parabolicTopBlock I₀ h * chartMat I₀ φv) := by
      calc chartMat I₀ φ' * uᵀ
          = A⁻¹ * ((chartMat I₀ φw * bᵀ) * uᵀ) := by rw [hchart', Matrix.mul_assoc]
        _ = A⁻¹ * (chartMat I₀ φw * (u * b)ᵀ) := by rw [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = A⁻¹ * (parabolicTopBlock I₀ h * chartMat I₀ φv) := congrArg (A⁻¹ * ·) htrans
    rw [hmul, ← Matrix.mul_assoc, colBlock_mul, colBlock_chartMat, Matrix.mul_one]
  rw [hcol1, hcol2, Matrix.det_mul]
  exact (isUnit_det_inv_of_isUnit_det hAdet).mul
    ((isUnit_det_inv_of_isUnit_det hAdet).mul hhTop)

private theorem isParabolic_section_conjugate {R : Type u} [CommRing R]
    {u b : Matrix (Fin n) (Fin n) R}
    {φ' : Module.Grassmannian.PluckerChartIdx I₀ → R}
    (hbdet : IsUnit b.det)
    (hdetW : IsUnit (colBlock I₀ (chartMat I₀ φ' * b⁻¹ᵀ)).det)
    (hdetV : IsUnit (colBlock I₀ (chartMat I₀ φ' * uᵀ)).det) :
    let φw := normalizeCoords I₀ (chartMat I₀ φ' * b⁻¹ᵀ)
    let φv := normalizeCoords I₀ (chartMat I₀ φ' * uᵀ)
    IsParabolic I₀ (sectionMat I₀ φw * (u * b)ᵀ * sectionMat I₀ (-φv)) := by
  intro φw φv
  let A₁ := colBlock I₀ (chartMat I₀ φ' * b⁻¹ᵀ)
  let A₂ := colBlock I₀ (chartMat I₀ φ' * uᵀ)
  have hchartW : chartMat I₀ φw = A₁⁻¹ * (chartMat I₀ φ' * b⁻¹ᵀ) :=
    chartMat_normalizeCoords I₀ hdetW
  have hchartV : chartMat I₀ φv = A₂⁻¹ * (chartMat I₀ φ' * uᵀ) :=
    chartMat_normalizeCoords I₀ hdetV
  let h := sectionMat I₀ φw * (u * b)ᵀ * sectionMat I₀ (-φv)
  rw [isParabolic_iff]
  intro i c hi hc
  have hmem : ∃ s : Fin k, Set.powersetCard.ofFinEmbEquiv.symm I₀ s = i := by
    rw [Set.powersetCard.mem_coe_iff, ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
      at hi
    exact hi
  obtain ⟨s, rfl⟩ := hmem
  have hrow : selectorMat I₀ R * h = (A₁⁻¹ * A₂) * selectorMat I₀ R := by
    have hbb : b⁻¹ᵀ * bᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv b hbdet, Matrix.transpose_one]
    calc selectorMat I₀ R * h
        = (selectorMat I₀ R * sectionMat I₀ φw) * (u * b)ᵀ * sectionMat I₀ (-φv) := by
            simp only [h, Matrix.mul_assoc]
      _ = (A₁⁻¹ * (chartMat I₀ φ' * b⁻¹ᵀ)) * (bᵀ * uᵀ) * sectionMat I₀ (-φv) := by
            rw [selectorMat_mul_sectionMat, hchartW, Matrix.transpose_mul]
      _ = A₁⁻¹ * (chartMat I₀ φ' * uᵀ) * sectionMat I₀ (-φv) := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc b⁻¹ᵀ bᵀ, hbb, Matrix.one_mul]
      _ = A₁⁻¹ * (A₂ * chartMat I₀ φv) * sectionMat I₀ (-φv) := by
            rw [hchartV, ← Matrix.mul_assoc A₂, Matrix.mul_nonsing_inv A₂ hdetV, Matrix.one_mul]
      _ = (A₁⁻¹ * A₂) * selectorMat I₀ R := by
            rw [← selectorMat_mul_sectionMat I₀ φv]
            simp only [Matrix.mul_assoc, sectionMat_mul_neg, Matrix.mul_one]
  have hsc := congrFun (congrFun hrow s) c
  rw [selectorMat_mul_apply] at hsc
  refine hsc.trans ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  have htmem : Set.powersetCard.ofFinEmbEquiv.symm I₀ t ∈ (I₀ : Finset (Fin n)) := by
    rw [Set.powersetCard.mem_coe_iff, ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
    exact ⟨t, rfl⟩
  have hne : Set.powersetCard.ofFinEmbEquiv.symm I₀ t ≠ c := fun ht ↦ hc (ht ▸ htmem)
  simp [selectorMat_def, hne]

private theorem sectionMat_conjugate_cancel {R : Type u} [CommRing R]
    {u b h : Matrix (Fin n) (Fin n) R}
    {φw φv : Module.Grassmannian.PluckerChartIdx I₀ → R}
    (hub : u * b = (sectionMat I₀ (-φw) * h * sectionMat I₀ φv)ᵀ) :
    sectionMat I₀ φw * (u * b)ᵀ * sectionMat I₀ (-φv) = h := by
  rw [hub, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (sectionMat I₀ φw) (sectionMat I₀ (-φw)),
    sectionMat_mul_neg, Matrix.one_mul, sectionMat_mul_neg, Matrix.mul_one]

private theorem normalizeCoords_mul_inv_right_cancel {R : Type u} [CommRing R]
    {u b h : Matrix (Fin n) (Fin n) R}
    {φw φv : Module.Grassmannian.PluckerChartIdx I₀ → R}
    (hbdet : IsUnit b.det) (hhTop : IsUnit (parabolicTopBlock I₀ h).det)
    (htrans : chartMat I₀ φw * (u * b)ᵀ = parabolicTopBlock I₀ h * chartMat I₀ φv)
    (hAdet : IsUnit (colBlock I₀ (chartMat I₀ φw * bᵀ)).det) :
    let φ' := normalizeCoords I₀ (chartMat I₀ φw * bᵀ)
    normalizeCoords I₀ (chartMat I₀ φ' * b⁻¹ᵀ) = φw ∧
      normalizeCoords I₀ (chartMat I₀ φ' * uᵀ) = φv := by
  intro φ'
  have hchart' : chartMat I₀ φ' = (colBlock I₀ (chartMat I₀ φw * bᵀ))⁻¹ *
      (chartMat I₀ φw * bᵀ) := chartMat_normalizeCoords I₀ hAdet
  refine ⟨?_, ?_⟩
  · have h1 : chartMat I₀ φ' * b⁻¹ᵀ =
        (colBlock I₀ (chartMat I₀ φw * bᵀ))⁻¹ * chartMat I₀ φw := by
      rw [hchart', Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.transpose_mul,
        Matrix.nonsing_inv_mul b hbdet, Matrix.transpose_one, Matrix.mul_one]
    rw [h1, normalizeCoords_mul_left I₀ (isUnit_det_inv_of_isUnit_det hAdet),
      normalizeCoords_chartMat]
  · have h1 : chartMat I₀ φ' * uᵀ =
        ((colBlock I₀ (chartMat I₀ φw * bᵀ))⁻¹ * parabolicTopBlock I₀ h) * chartMat I₀ φv := by
      rw [hchart', Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.transpose_mul, htrans,
        ← Matrix.mul_assoc]
    have hunit : IsUnit ((colBlock I₀ (chartMat I₀ φw * bᵀ))⁻¹ *
        parabolicTopBlock I₀ h).det := by
      rw [Matrix.det_mul]; exact (isUnit_det_inv_of_isUnit_det hAdet).mul hhTop
    rw [h1, normalizeCoords_mul_left I₀ hunit, normalizeCoords_chartMat]

private theorem ker_chartMat_transform_v {R : Type u} [CommRing R] [Algebra K R]
    (hBv : IsLowerTriInvariant Jv)
    {u b h : Matrix (Fin n) (Fin n) R}
    {φw φv : Module.Grassmannian.PluckerChartIdx I₀ → R}
    (hu : u.BlockUnitriangular (toDual ∘ (id : Fin n → Fin n)))
    (hhTop : IsUnit (parabolicTopBlock I₀ h).det)
    (htrans : chartMat I₀ φw * (u * b)ᵀ = parabolicTopBlock I₀ h * chartMat I₀ φv)
    (hAdet : IsUnit (colBlock I₀ (chartMat I₀ φw * bᵀ)).det)
    (hker_φv : Jv ≤ RingHom.ker (MvPolynomial.aeval φv).toRingHom) :
    Jv ≤ RingHom.ker
      (MvPolynomial.aeval (normalizeCoords I₀ (chartMat I₀ φw * bᵀ))).toRingHom := by
  let A := colBlock I₀ (chartMat I₀ φw * bᵀ)
  let φ' := normalizeCoords I₀ (chartMat I₀ φw * bᵀ)
  have hchart' : chartMat I₀ φ' = A⁻¹ * (chartMat I₀ φw * bᵀ) := chartMat_normalizeCoords I₀ hAdet
  have hchart'_v : chartMat I₀ φv * u⁻¹ᵀ = (parabolicTopBlock I₀ h)⁻¹ * A * chartMat I₀ φ' := by
    have h1 : parabolicTopBlock I₀ h * chartMat I₀ φv = (chartMat I₀ φw * bᵀ) * uᵀ := by
      rw [← htrans, Matrix.transpose_mul, Matrix.mul_assoc]
    have h2 : chartMat I₀ φv = (parabolicTopBlock I₀ h)⁻¹ * (chartMat I₀ φw * bᵀ) * uᵀ := by
      calc chartMat I₀ φv
          = ((parabolicTopBlock I₀ h)⁻¹ * parabolicTopBlock I₀ h) * chartMat I₀ φv := by
            rw [Matrix.nonsing_inv_mul _ hhTop, Matrix.one_mul]
        _ = (parabolicTopBlock I₀ h)⁻¹ * ((chartMat I₀ φw * bᵀ) * uᵀ) := by
            rw [Matrix.mul_assoc, h1]
        _ = (parabolicTopBlock I₀ h)⁻¹ * (chartMat I₀ φw * bᵀ) * uᵀ := by
            rw [← Matrix.mul_assoc]
    rw [h2, Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul u hu.isUnit_det,
      Matrix.transpose_one, Matrix.mul_one, hchart', Matrix.mul_assoc (parabolicTopBlock I₀ h)⁻¹,
      ← Matrix.mul_assoc A, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mul]
  have hProdUnit : IsUnit ((parabolicTopBlock I₀ h)⁻¹ * A).det := by
    rw [Matrix.det_mul]; exact (isUnit_det_inv_of_isUnit_det hhTop).mul hAdet
  have hAvdet : IsUnit (colBlock I₀ (chartMat I₀ φv * u⁻¹ᵀ)).det := by
    rw [hchart'_v, colBlock_mul, colBlock_chartMat, Matrix.mul_one]; exact hProdUnit
  have hφ'_eq : φ' = normalizeCoords I₀ (chartMat I₀ φv * u⁻¹ᵀ) := by
    rw [hchart'_v, normalizeCoords_mul_left I₀ hProdUnit, normalizeCoords_chartMat]
  rw [show normalizeCoords I₀ (chartMat I₀ φw * bᵀ) = φ' from rfl, hφ'_eq]
  exact isLowerTriInvariant_iff.mp hBv R φv u⁻¹ hker_φv
    hu.inv.blockTriangular hu.inv.isUnit_det hAvdet

private theorem productLeftAlgHom_comp_includeLeft {A B C : Type u}
    [CommRing A] [CommRing B] [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C]
    (fA : A →ₐ[K] C) (fB : B →ₐ[K] C) :
    (Algebra.TensorProduct.productLeftAlgHom fA fB).comp
      (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] B) = fA := by
  ext x; simp

private theorem productLeftAlgHom_comp_includeRight {A B C : Type u}
    [CommRing A] [CommRing B] [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C]
    (fA : A →ₐ[K] C) (fB : B →ₐ[K] C) :
    (Algebra.TensorProduct.productLeftAlgHom fA fB).comp
      (Algebra.TensorProduct.includeRight : B →ₐ[K] A ⊗[K] B) = fB := by
  ext x; simp

private theorem exists_bigCellToParabolic (hBw : IsUpperTriInvariant Jw)
    (hBv : IsLowerTriInvariant Jv) :
    ∃ f : BigCellLoc Jw Jv →ₐ[K] ParabolicLoc Jw Jv,
      ((lhsLower Jw Jv).map (f.comp (lhsToLoc Jw Jv)) =
        (rhsLDU Jw Jv).lower.map (lduToLoc Jw Jv)) ∧
      ((lhsUpper Jw Jv).map (f.comp (lhsToLoc Jw Jv)) =
        (rhsUpper Jw Jv).map (lduToLoc Jw Jv)) ∧
      (∀ p, f (lhsToLoc Jw Jv (lhsCoords Jw Jv p)) =
        normalizeCoords I₀ (chartMat I₀ (⇑(rhsToLoc Jw Jv) ∘ rhsCoordsW Jw Jv) *
          ((rhsUpper Jw Jv).map (lduToLoc Jw Jv))ᵀ) p) := by
  obtain ⟨_, hhTop, _, htrans, hAdet⟩ := rhsLoc_identities Jw Jv
  have hu : ((rhsLDU Jw Jv).lower.map (lduToLoc Jw Jv)).BlockUnitriangular
      (toDual ∘ (id : Fin n → Fin n)) :=
    (rhsLDU Jw Jv).lower_unitriangular.map (lduToLoc Jw Jv)
  have hb : ((rhsUpper Jw Jv).map (lduToLoc Jw Jv)).BlockTriangular (id : Fin n → Fin n) :=
    ((rhsLDU Jw Jv).middle_triangular.mul (rhsLDU Jw Jv).upper_unitriangular.blockTriangular).map
      (lduToLoc Jw Jv)
  have hbdet : IsUnit ((rhsUpper Jw Jv).map (lduToLoc Jw Jv)).det :=
    isUnit_det_map_of_algHom (lduToLoc Jw Jv) (by
      rw [rhsUpper, Matrix.det_mul]
      exact (rhsLDU Jw Jv).isUnit_det_middle.mul (rhsLDU Jw Jv).upper_unitriangular.isUnit_det)
  have hkerW : Jw ≤ RingHom.ker (MvPolynomial.aeval
      (normalizeCoords I₀ (chartMat I₀ (⇑(rhsToLoc Jw Jv) ∘ rhsCoordsW Jw Jv) *
        ((rhsUpper Jw Jv).map (lduToLoc Jw Jv))ᵀ))).toRingHom := by
    apply isUpperTriInvariant_iff.mp hBw (ParabolicLoc Jw Jv) _ _ _ hb hbdet hAdet
    let incW : ChartQuot Jw →ₐ[K] ChartQuotProd Jw Jv := Algebra.TensorProduct.includeLeft
    exact ker_aeval_quotient_mk Jw ((rhsToLoc Jw Jv).comp
      (Algebra.TensorProduct.includeLeft.comp incW))
  have hkerV : Jv ≤ RingHom.ker (MvPolynomial.aeval
      (normalizeCoords I₀ (chartMat I₀ (⇑(rhsToLoc Jw Jv) ∘ rhsCoordsW Jw Jv) *
        ((rhsUpper Jw Jv).map (lduToLoc Jw Jv))ᵀ))).toRingHom := by
    apply ker_chartMat_transform_v hBv hu hhTop htrans hAdet
    let incV : ChartQuot Jv →ₐ[K] ChartQuotProd Jw Jv := Algebra.TensorProduct.includeRight
    exact ker_aeval_quotient_mk Jv ((rhsToLoc Jw Jv).comp
      (Algebra.TensorProduct.includeLeft.comp incV))
  let φ' := normalizeCoords I₀ (chartMat I₀ (⇑(rhsToLoc Jw Jv) ∘ rhsCoordsW Jw Jv) *
    ((rhsUpper Jw Jv).map (lduToLoc Jw Jv))ᵀ)
  let fBig := bigCellEval K (u := (rhsLDU Jw Jv).lower.map (lduToLoc Jw Jv)) hb hbdet
  let fQuot : ChartQuot (Jw ⊔ Jv) →ₐ[K] ParabolicLoc Jw Jv :=
    Ideal.Quotient.liftₐ (Jw ⊔ Jv) (MvPolynomial.aeval φ') fun x hx ↦
      RingHom.mem_ker.mp (sup_le hkerW hkerV hx)
  let fBase := Algebra.TensorProduct.productLeftAlgHom fBig fQuot
  have hfCoords : ⇑fBase ∘ lhsCoords Jw Jv = φ' := by
    ext p
    have h1 := congrFun (congrArg DFunLike.coe (productLeftAlgHom_comp_includeRight fBig fQuot))
      (Ideal.Quotient.mk (Jw ⊔ Jv) (MvPolynomial.X p))
    exact h1.trans (MvPolynomial.aeval_X φ' p)
  have hfLower : (lhsLower Jw Jv).map fBase = (rhsLDU Jw Jv).lower.map (lduToLoc Jw Jv) := by
    rw [lhsLower_map_algHom, productLeftAlgHom_comp_includeLeft]
    exact univLower_map_bigCellEval K hu hb hbdet
  have hfUpper : (lhsUpper Jw Jv).map fBase = (rhsUpper Jw Jv).map (lduToLoc Jw Jv) := by
    rw [lhsUpper_map_algHom, productLeftAlgHom_comp_includeLeft]
    exact univUpper_map_bigCellEval K hb hbdet
  have hfLocUnit : IsUnit (fBase (lhsLocElem Jw Jv)) := by
    have hfUpperDet : IsUnit (lhsUpper Jw Jv).det := isUnit_det_lhsUpper Jw Jv
    rw [lhsLocElem, map_mul,
      map_det_colBlock_chartMat_mul_inv_transpose I₀ fBase (lhsCoords Jw Jv) hfUpperDet,
      map_det_colBlock_chartMat_mul_transpose I₀ fBase (lhsCoords Jw Jv) (lhsLower Jw Jv),
      hfCoords, hfUpper, hfLower]
    exact isUnit_det_prod_from_trans hbdet hhTop htrans hAdet
  obtain ⟨f, hfj⟩ := liftAlgHom_unit_comp (lhsLocElem Jw Jv) fBase hfLocUnit
  have hfj' : f.comp (lhsToLoc Jw Jv) = fBase := hfj
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [hfj']; exact hfLower
  · rw [hfj']; exact hfUpper
  · intro p
    exact (congrFun (congrArg DFunLike.coe hfj') (lhsCoords Jw Jv p)).trans (congrFun hfCoords p)

private theorem exists_parabolicBaseToBigCell (hBw : IsUpperTriInvariant Jw)
    (hBv : IsLowerTriInvariant Jv) :
    ∃ gBase : ParabolicProdBase Jw Jv →ₐ[K] BigCellLoc Jw Jv,
      ((rhsParabolic Jw Jv).map gBase =
        sectionMat I₀ (normalizeCoords I₀ (chartMat I₀ (⇑(lhsToLoc Jw Jv) ∘ lhsCoords Jw Jv) *
          ((lhsUpper Jw Jv).map (lhsToLoc Jw Jv))⁻¹ᵀ)) *
          ((lhsLower Jw Jv).map (lhsToLoc Jw Jv) * (lhsUpper Jw Jv).map (lhsToLoc Jw Jv))ᵀ *
          sectionMat I₀ (-normalizeCoords I₀ (chartMat I₀ (⇑(lhsToLoc Jw Jv) ∘ lhsCoords Jw Jv) *
            ((lhsLower Jw Jv).map (lhsToLoc Jw Jv))ᵀ))) ∧
      (⇑gBase ∘ rhsCoordsW Jw Jv =
        normalizeCoords I₀ (chartMat I₀ (⇑(lhsToLoc Jw Jv) ∘ lhsCoords Jw Jv) *
          ((lhsUpper Jw Jv).map (lhsToLoc Jw Jv))⁻¹ᵀ)) ∧
      (⇑gBase ∘ rhsCoordsV Jw Jv =
        normalizeCoords I₀ (chartMat I₀ (⇑(lhsToLoc Jw Jv) ∘ lhsCoords Jw Jv) *
          ((lhsLower Jw Jv).map (lhsToLoc Jw Jv))ᵀ)) ∧
      ((rhsGroupMat Jw Jv).map gBase =
        (lhsLower Jw Jv).map (lhsToLoc Jw Jv) * (lhsUpper Jw Jv).map (lhsToLoc Jw Jv)) := by
  let j := lhsToLoc Jw Jv
  let φ' := ⇑j ∘ lhsCoords Jw Jv
  let u := (lhsLower Jw Jv).map j
  let b := (lhsUpper Jw Jv).map j
  obtain ⟨hdetW, hdetV⟩ := lhsLoc_isUnit_dets Jw Jv
  have hu : u.BlockUnitriangular (toDual ∘ (id : Fin n → Fin n)) :=
    ((blockUnitriangular_univLower K n).map _).map j
  have hb : b.BlockTriangular (id : Fin n → Fin n) :=
    ((blockTriangular_univUpper K n).map _).map j
  have hbdet : IsUnit b.det := isUnit_det_lhsUpper_loc Jw Jv
  let φw := normalizeCoords I₀ (chartMat I₀ φ' * b⁻¹ᵀ)
  let φv := normalizeCoords I₀ (chartMat I₀ φ' * uᵀ)
  let h := sectionMat I₀ φw * (u * b)ᵀ * sectionMat I₀ (-φv)
  have hh : IsParabolic I₀ h := isParabolic_section_conjugate hbdet hdetW hdetV
  have hhdet : IsUnit h.det := by
    rw [Matrix.det_mul, Matrix.det_mul, det_sectionMat, det_sectionMat, Matrix.det_transpose,
      Matrix.det_mul, one_mul, mul_one]
    exact hu.isUnit_det.mul hbdet
  have hker' : Jw ⊔ Jv ≤ RingHom.ker (MvPolynomial.aeval φ').toRingHom :=
    ker_aeval_quotient_mk (Jw ⊔ Jv) (j.comp Algebra.TensorProduct.includeRight)
  have hkerW : Jw ≤ RingHom.ker (MvPolynomial.aeval φw).toRingHom :=
    isUpperTriInvariant_iff.mp hBw (BigCellLoc Jw Jv) φ' b⁻¹ (le_sup_left.trans hker')
      (blockTriangular_inv_upper hb hbdet) (isUnit_det_inv_of_isUnit_det hbdet) hdetW
  have hkerV : Jv ≤ RingHom.ker (MvPolynomial.aeval φv).toRingHom :=
    isLowerTriInvariant_iff.mp hBv (BigCellLoc Jw Jv) φ' u (le_sup_right.trans hker')
      hu.blockTriangular hu.isUnit_det hdetV
  let gP := parabolicEval K I₀ hh hhdet
  let gW : ChartQuot Jw →ₐ[K] BigCellLoc Jw Jv :=
    Ideal.Quotient.liftₐ Jw (MvPolynomial.aeval φw) fun x hx ↦ RingHom.mem_ker.mp (hkerW hx)
  let gV : ChartQuot Jv →ₐ[K] BigCellLoc Jw Jv :=
    Ideal.Quotient.liftₐ Jv (MvPolynomial.aeval φv) fun x hx ↦ RingHom.mem_ker.mp (hkerV hx)
  let gWV : ChartQuotProd Jw Jv →ₐ[K] BigCellLoc Jw Jv :=
    Algebra.TensorProduct.productLeftAlgHom gW gV
  let gBase : ParabolicProdBase Jw Jv →ₐ[K] BigCellLoc Jw Jv :=
    Algebra.TensorProduct.productLeftAlgHom gWV gP
  have hP : (rhsParabolic Jw Jv).map gBase = h := by
    rw [rhsParabolic_map_algHom, productLeftAlgHom_comp_includeRight]
    exact univParabolic_map_parabolicEval K I₀ hh hhdet
  have hW : ⇑gBase ∘ rhsCoordsW Jw Jv = φw := by
    ext p
    let xw : ChartQuotProd Jw Jv :=
      (Ideal.Quotient.mk Jw (MvPolynomial.X p) ⊗ₜ[K] (1 : ChartQuot Jv) :
        ChartQuot Jw ⊗[K] ChartQuot Jv)
    have h1 := congrFun (congrArg DFunLike.coe (productLeftAlgHom_comp_includeLeft gWV gP)) xw
    have h2 := congrFun (congrArg DFunLike.coe (productLeftAlgHom_comp_includeLeft gW gV))
      (Ideal.Quotient.mk Jw (MvPolynomial.X p))
    exact h1.trans (h2.trans (MvPolynomial.aeval_X φw p))
  have hV : ⇑gBase ∘ rhsCoordsV Jw Jv = φv := by
    ext p
    let xv : ChartQuotProd Jw Jv :=
      ((1 : ChartQuot Jw) ⊗ₜ[K] Ideal.Quotient.mk Jv (MvPolynomial.X p) :
        ChartQuot Jw ⊗[K] ChartQuot Jv)
    have h1 := congrFun (congrArg DFunLike.coe (productLeftAlgHom_comp_includeLeft gWV gP)) xv
    have h2 := congrFun (congrArg DFunLike.coe (productLeftAlgHom_comp_includeRight gW gV))
      (Ideal.Quotient.mk Jv (MvPolynomial.X p))
    exact h1.trans (h2.trans (MvPolynomial.aeval_X φv p))
  have hgGroup : (rhsGroupMat Jw Jv).map gBase = u * b := by
    rw [rhsGroupMat, Matrix.transpose_map, matrix_map_mul_algHom, matrix_map_mul_algHom,
      sectionMat_map_algHom, sectionMat_map_algHom, hP]
    have hneg : ⇑gBase ∘ (-(rhsCoordsW Jw Jv)) = -φw := by
      ext p
      change gBase (-(rhsCoordsW Jw Jv p)) = -(φw p)
      rw [map_neg, ← Function.comp_apply (f := gBase) (g := rhsCoordsW Jw Jv), hW]
    rw [hneg, hV]; simp only [h, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (sectionMat I₀ (-φw)) (sectionMat I₀ φw), sectionMat_neg_mul,
      Matrix.one_mul, sectionMat_neg_mul, Matrix.mul_one, Matrix.transpose_transpose]
  exact ⟨gBase, hP, hW, hV, hgGroup⟩

private theorem exists_parabolicToBigCell (hBw : IsUpperTriInvariant Jw)
    (hBv : IsLowerTriInvariant Jv) :
    ∃ g : ParabolicLoc Jw Jv →ₐ[K] BigCellLoc Jw Jv,
      ((rhsParabolic Jw Jv).map (g.comp (rhsToLoc Jw Jv)) =
        sectionMat I₀ (normalizeCoords I₀ (chartMat I₀ (⇑(lhsToLoc Jw Jv) ∘ lhsCoords Jw Jv) *
          ((lhsUpper Jw Jv).map (lhsToLoc Jw Jv))⁻¹ᵀ)) *
          ((lhsLower Jw Jv).map (lhsToLoc Jw Jv) * (lhsUpper Jw Jv).map (lhsToLoc Jw Jv))ᵀ *
          sectionMat I₀ (-normalizeCoords I₀ (chartMat I₀ (⇑(lhsToLoc Jw Jv) ∘ lhsCoords Jw Jv) *
            ((lhsLower Jw Jv).map (lhsToLoc Jw Jv))ᵀ))) ∧
      (∀ p, g (rhsToLoc Jw Jv (rhsCoordsW Jw Jv p)) =
        normalizeCoords I₀ (chartMat I₀ (⇑(lhsToLoc Jw Jv) ∘ lhsCoords Jw Jv) *
          ((lhsUpper Jw Jv).map (lhsToLoc Jw Jv))⁻¹ᵀ) p) ∧
      (∀ p, g (rhsToLoc Jw Jv (rhsCoordsV Jw Jv p)) =
        normalizeCoords I₀ (chartMat I₀ (⇑(lhsToLoc Jw Jv) ∘ lhsCoords Jw Jv) *
          ((lhsLower Jw Jv).map (lhsToLoc Jw Jv))ᵀ) p) ∧
      ((rhsLDU Jw Jv).lower.map (g.comp (lduToLoc Jw Jv)) =
        (lhsLower Jw Jv).map (lhsToLoc Jw Jv)) ∧
      ((rhsUpper Jw Jv).map (g.comp (lduToLoc Jw Jv)) =
        (lhsUpper Jw Jv).map (lhsToLoc Jw Jv)) := by
  obtain ⟨gBase, hP, hW, hV, hgGroup⟩ := exists_parabolicBaseToBigCell hBw hBv
  obtain ⟨hdetW, _⟩ := lhsLoc_isUnit_dets Jw Jv
  have hu : ((lhsLower Jw Jv).map (lhsToLoc Jw Jv)).BlockUnitriangular
      (toDual ∘ (id : Fin n → Fin n)) :=
    ((blockUnitriangular_univLower K n).map _).map (lhsToLoc Jw Jv)
  have hb : ((lhsUpper Jw Jv).map (lhsToLoc Jw Jv)).BlockTriangular (id : Fin n → Fin n) :=
    ((blockTriangular_univUpper K n).map _).map (lhsToLoc Jw Jv)
  have hbdet : IsUnit ((lhsUpper Jw Jv).map (lhsToLoc Jw Jv)).det :=
    isUnit_det_lhsUpper_loc Jw Jv
  have hgMinorUnit : IsUnit (gBase (rhsMinorProd Jw Jv)) := by
    let gBaseRH := algHomToCommRingHom gBase
    have hmap : gBase (rhsMinorProd Jw Jv) =
        Matrix.leadingBlockMinorProduct (id : Fin n → Fin n) ((rhsGroupMat Jw Jv).map gBase) := by
      have hm := (Matrix.leadingBlockMinorProduct_map (id : Fin n → Fin n)
        (rhsGroupMat Jw Jv) gBaseRH).symm
      simpa [rhsMinorProd, gBaseRH] using hm
    rw [hmap, hgGroup]
    let jInc := (lhsToLoc Jw Jv).comp (Algebra.TensorProduct.includeLeft :
      BigCellRing K n →ₐ[K] BigCellProdBase Jw Jv)
    let jIncRH := algHomToCommRingHom jInc
    have hub_eq : (lhsLower Jw Jv).map (lhsToLoc Jw Jv) *
        (lhsUpper Jw Jv).map (lhsToLoc Jw Jv) = (univBigCell K n).map jIncRH := by
      rw [univBigCell_def, Matrix.map_mul, coe_algHomToCommRingHom, lhsLower_map_algHom,
        lhsUpper_map_algHom]
    rw [hub_eq, Matrix.leadingBlockMinorProduct_map]
    exact (isUnit_leadingBlockMinorProduct_univBigCell K n).map jIncRH
  obtain ⟨gLdu, hgLdu_comp⟩ := liftAlgHom_unit_comp (rhsMinorProd Jw Jv) gBase hgMinorUnit
  have hgLdu_coe : ⇑gLdu ∘ ⇑(algebraMap (ParabolicProdBase Jw Jv) (ParabolicLduLoc Jw Jv)) =
      ⇑gBase := by
    ext x; exact congrFun (congrArg DFunLike.coe hgLdu_comp) x
  have hldu : (rhsLDU Jw Jv).lower.map gLdu = (lhsLower Jw Jv).map (lhsToLoc Jw Jv) ∧
      (rhsUpper Jw Jv).map gLdu = (lhsUpper Jw Jv).map (lhsToLoc Jw Jv) := by
    let gLduRH := algHomToCommRingHom gLdu
    have hmap_eq : ((rhsGroupMat Jw Jv).map
        (algebraMap (ParabolicProdBase Jw Jv) (ParabolicLduLoc Jw Jv))).map gLduRH =
        (lhsLower Jw Jv).map (lhsToLoc Jw Jv) * (lhsUpper Jw Jv).map (lhsToLoc Jw Jv) := by
      rw [Matrix.map_map, coe_algHomToCommRingHom, hgLdu_coe]
      exact hgGroup
    have hpair := ldu_of_lower_mul_upper hu hb hbdet ((rhsLDU Jw Jv).map gLduRH) hmap_eq
    refine ⟨by simpa [gLduRH] using hpair.1, ?_⟩
    rw [rhsUpper, matrix_map_mul_algHom]
    simpa [gLduRH] using hpair.2
  have hgChartUnit : IsUnit (gLdu (rhsChartDet Jw Jv)) := by
    rw [rhsChartDet, chartMat_map I₀ (algebraMap (ParabolicProdBase Jw Jv) (ParabolicLduLoc Jw Jv)),
      map_det_colBlock_chartMat_mul_transpose I₀ gLdu, ← Function.comp_assoc, hgLdu_coe, hW,
      hldu.2]
    have hcol : colBlock I₀ (chartMat I₀
        (normalizeCoords I₀ (chartMat I₀ (⇑(lhsToLoc Jw Jv) ∘ lhsCoords Jw Jv) *
          ((lhsUpper Jw Jv).map (lhsToLoc Jw Jv))⁻¹ᵀ)) *
        ((lhsUpper Jw Jv).map (lhsToLoc Jw Jv))ᵀ) =
        (colBlock I₀ (chartMat I₀ (⇑(lhsToLoc Jw Jv) ∘ lhsCoords Jw Jv) *
          ((lhsUpper Jw Jv).map (lhsToLoc Jw Jv))⁻¹ᵀ))⁻¹ := by
      rw [chartMat_normalizeCoords I₀ hdetW, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hbdet, Matrix.transpose_one,
        Matrix.mul_one, colBlock_mul, colBlock_chartMat, Matrix.mul_one]
    rw [hcol]
    exact isUnit_det_inv_of_isUnit_det hdetW
  obtain ⟨g, hg_ι₂⟩ := liftAlgHom_unit_comp (rhsChartDet Jw Jv) gLdu hgChartUnit
  have hg_ι₂' : g.comp (lduToLoc Jw Jv) = gLdu := hg_ι₂
  have hg_ι : g.comp (rhsToLoc Jw Jv) = gBase := by
    change g.comp ((lduToLoc Jw Jv).comp
      (IsScalarTower.toAlgHom K (ParabolicProdBase Jw Jv) (ParabolicLduLoc Jw Jv))) = gBase
    rw [← AlgHom.comp_assoc, hg_ι₂', hgLdu_comp]
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hg_ι]; exact hP
  · intro p; exact (congrFun (congrArg DFunLike.coe hg_ι) _).trans (congrFun hW p)
  · intro p; exact (congrFun (congrArg DFunLike.coe hg_ι) _).trans (congrFun hV p)
  · rw [hg_ι₂']; exact hldu.1
  · rw [hg_ι₂']; exact hldu.2

private theorem bigCellToParabolic_comp_parabolicToBigCell
    (f : BigCellLoc Jw Jv →ₐ[K] ParabolicLoc Jw Jv)
    (g : ParabolicLoc Jw Jv →ₐ[K] BigCellLoc Jw Jv)
    (hfLower : (lhsLower Jw Jv).map (f.comp (lhsToLoc Jw Jv)) =
      (rhsLDU Jw Jv).lower.map (lduToLoc Jw Jv))
    (hfUpper : (lhsUpper Jw Jv).map (f.comp (lhsToLoc Jw Jv)) =
      (rhsUpper Jw Jv).map (lduToLoc Jw Jv))
    (hfCoords : ∀ p, f (lhsToLoc Jw Jv (lhsCoords Jw Jv p)) =
      normalizeCoords I₀ (chartMat I₀ (⇑(rhsToLoc Jw Jv) ∘ rhsCoordsW Jw Jv) *
        ((rhsUpper Jw Jv).map (lduToLoc Jw Jv))ᵀ) p)
    (hgP : (rhsParabolic Jw Jv).map (g.comp (rhsToLoc Jw Jv)) =
      sectionMat I₀ (normalizeCoords I₀ (chartMat I₀ (⇑(lhsToLoc Jw Jv) ∘ lhsCoords Jw Jv) *
        ((lhsUpper Jw Jv).map (lhsToLoc Jw Jv))⁻¹ᵀ)) *
        ((lhsLower Jw Jv).map (lhsToLoc Jw Jv) * (lhsUpper Jw Jv).map (lhsToLoc Jw Jv))ᵀ *
        sectionMat I₀ (-normalizeCoords I₀ (chartMat I₀ (⇑(lhsToLoc Jw Jv) ∘ lhsCoords Jw Jv) *
          ((lhsLower Jw Jv).map (lhsToLoc Jw Jv))ᵀ)))
    (hgW : ∀ p, g (rhsToLoc Jw Jv (rhsCoordsW Jw Jv p)) =
      normalizeCoords I₀ (chartMat I₀ (⇑(lhsToLoc Jw Jv) ∘ lhsCoords Jw Jv) *
        ((lhsUpper Jw Jv).map (lhsToLoc Jw Jv))⁻¹ᵀ) p)
    (hgV : ∀ p, g (rhsToLoc Jw Jv (rhsCoordsV Jw Jv p)) =
      normalizeCoords I₀ (chartMat I₀ (⇑(lhsToLoc Jw Jv) ∘ lhsCoords Jw Jv) *
        ((lhsLower Jw Jv).map (lhsToLoc Jw Jv))ᵀ) p) :
    f.comp g = AlgHom.id K (ParabolicLoc Jw Jv) := by
  apply localization_away₂_algHom_ext_id (rhsMinorProd Jw Jv) (rhsChartDet Jw Jv)
  change (f.comp g).comp (rhsToLoc Jw Jv) = rhsToLoc Jw Jv
  obtain ⟨_, hhTop, hub, htrans, hAdet⟩ := rhsLoc_identities Jw Jv
  obtain ⟨hloc_detW, hloc_detV⟩ := lhsLoc_isUnit_dets Jw Jv
  have hbdet : IsUnit ((rhsUpper Jw Jv).map (lduToLoc Jw Jv)).det :=
    isUnit_det_map_of_algHom (lduToLoc Jw Jv) (by
      rw [rhsUpper, Matrix.det_mul]
      exact (rhsLDU Jw Jv).isUnit_det_middle.mul (rhsLDU Jw Jv).upper_unitriangular.isUnit_det)
  obtain ⟨hφw_rec, hφv_rec⟩ :=
    normalizeCoords_mul_inv_right_cancel hbdet hhTop htrans hAdet
  have hf_u : ((lhsLower Jw Jv).map (lhsToLoc Jw Jv)).map f =
      (rhsLDU Jw Jv).lower.map (lduToLoc Jw Jv) :=
    (matrix_map_map_algHom _ _ _).trans hfLower
  have hf_b : ((lhsUpper Jw Jv).map (lhsToLoc Jw Jv)).map f =
      (rhsUpper Jw Jv).map (lduToLoc Jw Jv) :=
    (matrix_map_map_algHom _ _ _).trans hfUpper
  have hf_φ' : ⇑f ∘ (⇑(lhsToLoc Jw Jv) ∘ lhsCoords Jw Jv) =
      normalizeCoords I₀ (chartMat I₀ (⇑(rhsToLoc Jw Jv) ∘ rhsCoordsW Jw Jv) *
        ((rhsUpper Jw Jv).map (lduToLoc Jw Jv))ᵀ) := funext hfCoords
  have hfg_w : ⇑f ∘ normalizeCoords I₀ (chartMat I₀ (⇑(lhsToLoc Jw Jv) ∘ lhsCoords Jw Jv) *
      ((lhsUpper Jw Jv).map (lhsToLoc Jw Jv))⁻¹ᵀ) = ⇑(rhsToLoc Jw Jv) ∘ rhsCoordsW Jw Jv := by
    rw [map_normalizeCoords_mul_inv_transpose I₀ f (⇑(lhsToLoc Jw Jv) ∘ lhsCoords Jw Jv)
      (isUnit_det_lhsUpper_loc Jw Jv) hloc_detW, hf_φ', hf_b, hφw_rec]
  have hfg_v : ⇑f ∘ normalizeCoords I₀ (chartMat I₀ (⇑(lhsToLoc Jw Jv) ∘ lhsCoords Jw Jv) *
      ((lhsLower Jw Jv).map (lhsToLoc Jw Jv))ᵀ) = ⇑(rhsToLoc Jw Jv) ∘ rhsCoordsV Jw Jv := by
    rw [map_normalizeCoords_mul_transpose I₀ f (⇑(lhsToLoc Jw Jv) ∘ lhsCoords Jw Jv)
      ((lhsLower Jw Jv).map (lhsToLoc Jw Jv)) hloc_detV, hf_φ', hf_u, hφv_rec]
  apply Algebra.TensorProduct.ext
  · change ((f.comp g).comp (rhsToLoc Jw Jv)).comp (Algebra.TensorProduct.includeLeft :
        ChartQuotProd Jw Jv →ₐ[K] ParabolicProdBase Jw Jv) =
      (rhsToLoc Jw Jv).comp (Algebra.TensorProduct.includeLeft :
        ChartQuotProd Jw Jv →ₐ[K] ParabolicProdBase Jw Jv)
    apply Algebra.TensorProduct.ext
    · apply Ideal.Quotient.algHom_ext; apply MvPolynomial.algHom_ext; intro p
      change f (g (rhsToLoc Jw Jv (rhsCoordsW Jw Jv p))) = rhsToLoc Jw Jv (rhsCoordsW Jw Jv p)
      rw [hgW p]; exact congrFun hfg_w p
    · apply Ideal.Quotient.algHom_ext; apply MvPolynomial.algHom_ext; intro p
      change f (g (rhsToLoc Jw Jv (rhsCoordsV Jw Jv p))) = rhsToLoc Jw Jv (rhsCoordsV Jw Jv p)
      rw [hgV p]; exact congrFun hfg_v p
  · change ((f.comp g).comp (rhsToLoc Jw Jv)).comp (Algebra.TensorProduct.includeRight :
        ParabolicRing K I₀ →ₐ[K] ParabolicProdBase Jw Jv) =
      (rhsToLoc Jw Jv).comp (Algebra.TensorProduct.includeRight :
        ParabolicRing K I₀ →ₐ[K] ParabolicProdBase Jw Jv)
    apply parabolicRing_algHom_ext
    rw [← rhsParabolic_map_algHom, ← rhsParabolic_map_algHom,
      AlgHom.comp_assoc f g (rhsToLoc Jw Jv), ← matrix_map_map_algHom, hgP]
    have hnegv : ⇑f ∘ (-(normalizeCoords I₀ (chartMat I₀ (⇑(lhsToLoc Jw Jv) ∘ lhsCoords Jw Jv) *
        ((lhsLower Jw Jv).map (lhsToLoc Jw Jv))ᵀ))) =
        -(⇑(rhsToLoc Jw Jv) ∘ rhsCoordsV Jw Jv) := by
      ext p; simpa using congrArg Neg.neg (congrFun hfg_v p)
    rw [matrix_map_mul_algHom f, matrix_map_mul_algHom f, sectionMat_map_algHom I₀ f,
      sectionMat_map_algHom I₀ f, Matrix.transpose_map, matrix_map_mul_algHom f,
      hf_u, hf_b, hfg_w, hnegv]
    exact sectionMat_conjugate_cancel hub

private theorem parabolicToBigCell_comp_bigCellToParabolic
    (f : BigCellLoc Jw Jv →ₐ[K] ParabolicLoc Jw Jv)
    (g : ParabolicLoc Jw Jv →ₐ[K] BigCellLoc Jw Jv)
    (hfLower : (lhsLower Jw Jv).map (f.comp (lhsToLoc Jw Jv)) =
      (rhsLDU Jw Jv).lower.map (lduToLoc Jw Jv))
    (hfUpper : (lhsUpper Jw Jv).map (f.comp (lhsToLoc Jw Jv)) =
      (rhsUpper Jw Jv).map (lduToLoc Jw Jv))
    (hfCoords : ∀ p, f (lhsToLoc Jw Jv (lhsCoords Jw Jv p)) =
      normalizeCoords I₀ (chartMat I₀ (⇑(rhsToLoc Jw Jv) ∘ rhsCoordsW Jw Jv) *
        ((rhsUpper Jw Jv).map (lduToLoc Jw Jv))ᵀ) p)
    (hgW : ∀ p, g (rhsToLoc Jw Jv (rhsCoordsW Jw Jv p)) =
      normalizeCoords I₀ (chartMat I₀ (⇑(lhsToLoc Jw Jv) ∘ lhsCoords Jw Jv) *
        ((lhsUpper Jw Jv).map (lhsToLoc Jw Jv))⁻¹ᵀ) p)
    (hgLower : (rhsLDU Jw Jv).lower.map (g.comp (lduToLoc Jw Jv)) =
      (lhsLower Jw Jv).map (lhsToLoc Jw Jv))
    (hgUpper : (rhsUpper Jw Jv).map (g.comp (lduToLoc Jw Jv)) =
      (lhsUpper Jw Jv).map (lhsToLoc Jw Jv)) :
    g.comp f = AlgHom.id K (BigCellLoc Jw Jv) := by
  apply localization_away_algHom_ext_id (lhsLocElem Jw Jv)
  change (g.comp f).comp (lhsToLoc Jw Jv) = lhsToLoc Jw Jv
  obtain ⟨_, _, _, _, hAdet⟩ := rhsLoc_identities Jw Jv
  obtain ⟨hloc_detW, _⟩ := lhsLoc_isUnit_dets Jw Jv
  have hbdet : IsUnit ((lhsUpper Jw Jv).map (lhsToLoc Jw Jv)).det :=
    isUnit_det_lhsUpper_loc Jw Jv
  apply Algebra.TensorProduct.ext
  · apply bigCellRing_algHom_ext
    · rw [← lhsLower_map_algHom, ← lhsLower_map_algHom,
        AlgHom.comp_assoc g f (lhsToLoc Jw Jv), ← matrix_map_map_algHom,
        hfLower, matrix_map_map_algHom, hgLower]
    · rw [← lhsUpper_map_algHom, ← lhsUpper_map_algHom,
        AlgHom.comp_assoc g f (lhsToLoc Jw Jv), ← matrix_map_map_algHom,
        hfUpper, matrix_map_map_algHom, hgUpper]
  · apply Ideal.Quotient.algHom_ext; apply MvPolynomial.algHom_ext; intro p
    change g (f (lhsToLoc Jw Jv (lhsCoords Jw Jv p))) = lhsToLoc Jw Jv (lhsCoords Jw Jv p)
    rw [hfCoords p]
    have hmap := congrFun (map_normalizeCoords_mul_transpose I₀ g
      (⇑(rhsToLoc Jw Jv) ∘ rhsCoordsW Jw Jv) ((rhsUpper Jw Jv).map (lduToLoc Jw Jv)) hAdet) p
    have hgw : ⇑g ∘ (⇑(rhsToLoc Jw Jv) ∘ rhsCoordsW Jw Jv) =
        normalizeCoords I₀ (chartMat I₀ (⇑(lhsToLoc Jw Jv) ∘ lhsCoords Jw Jv) *
          ((lhsUpper Jw Jv).map (lhsToLoc Jw Jv))⁻¹ᵀ) := funext hgW
    have hgb : ((rhsUpper Jw Jv).map (lduToLoc Jw Jv)).map g =
        (lhsUpper Jw Jv).map (lhsToLoc Jw Jv) :=
      (matrix_map_map_algHom _ _ _).trans hgUpper
    rw [hgw, hgb, chartMat_normalizeCoords I₀ hloc_detW, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hbdet,
      Matrix.transpose_one, Matrix.mul_one,
      normalizeCoords_mul_left I₀ (isUnit_det_inv_of_isUnit_det hloc_detW),
      normalizeCoords_chartMat] at hmap
    exact hmap

/-- Explicit `K`-algebra isomorphism identifying the localized big-cell coordinate ring
`BigCellLoc Jw Jv` with the localized parabolic coordinate ring `ParabolicLoc Jw Jv` for any
upper-triangular invariant ideal `Jw` and lower-triangular invariant ideal `Jv`. -/
noncomputable def bigCellParabolicAlgEquiv
    (hBw : IsUpperTriInvariant Jw) (hBv : IsLowerTriInvariant Jv) :
    BigCellLoc Jw Jv ≃ₐ[K] ParabolicLoc Jw Jv :=
  let hf := (exists_bigCellToParabolic hBw hBv).choose_spec
  let hg := (exists_parabolicToBigCell hBw hBv).choose_spec
  AlgEquiv.ofAlgHom
    (exists_bigCellToParabolic hBw hBv).choose
    (exists_parabolicToBigCell hBw hBv).choose
    (bigCellToParabolic_comp_parabolicToBigCell _ _ hf.1 hf.2.1 hf.2.2 hg.1 hg.2.1 hg.2.2.1)
    (parabolicToBigCell_comp_bigCellToParabolic _ _ hf.1 hf.2.1 hf.2.2 hg.2.1 hg.2.2.2.1
      hg.2.2.2.2)

private theorem bigCellParabolicAlgEquiv_symm_rhsCoordsW
    (hBw : IsUpperTriInvariant Jw) (hBv : IsLowerTriInvariant Jv)
    (p : Module.Grassmannian.PluckerChartIdx I₀) :
    (bigCellParabolicAlgEquiv hBw hBv).symm (rhsToLoc Jw Jv (rhsCoordsW Jw Jv p)) =
      normalizeCoords I₀ (chartMat I₀ (⇑(lhsToLoc Jw Jv) ∘ lhsCoords Jw Jv) *
        ((lhsUpper Jw Jv).map (lhsToLoc Jw Jv))⁻¹ᵀ) p :=
  (exists_parabolicToBigCell hBw hBv).choose_spec.2.1 p

private theorem bigCellParabolicAlgEquiv_symm_rhsCoordsV
    (hBw : IsUpperTriInvariant Jw) (hBv : IsLowerTriInvariant Jv)
    (p : Module.Grassmannian.PluckerChartIdx I₀) :
    (bigCellParabolicAlgEquiv hBw hBv).symm (rhsToLoc Jw Jv (rhsCoordsV Jw Jv p)) =
      normalizeCoords I₀ (chartMat I₀ (⇑(lhsToLoc Jw Jv) ∘ lhsCoords Jw Jv) *
        ((lhsLower Jw Jv).map (lhsToLoc Jw Jv))ᵀ) p :=
  (exists_parabolicToBigCell hBw hBv).choose_spec.2.2.1 p

end BigCellParabolicEquiv

/-! ### Smooth/flat regularity transfer and product regularity over a perfect field -/

section RegularityTransfer

private theorem mem_regularLocus_iff_comap_of_smooth {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.Smooth R S] (q : PrimeSpectrum S) :
    q ∈ TauCeti.Excellence.regularLocus S ↔
      PrimeSpectrum.comap (algebraMap R S) q ∈ TauCeti.Excellence.regularLocus R := by
  let p := PrimeSpectrum.comap (algebraMap R S) q
  let := Localization.AtPrime.algebraOfLiesOver p.asIdeal q.asIdeal
  have : IsLocalHom (algebraMap (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime q.asIdeal)) := by
    rw [RingHom.algebraMap_toAlgebra]; exact Localization.isLocalHom_localRingHom _ _ _ rfl
  have : Module.Flat (Localization.AtPrime p.asIdeal) (Localization.AtPrime q.asIdeal) :=
    RingHom.Flat.localRingHom (RingHom.flat_algebraMap_iff.mpr (Algebra.Smooth.flat R S))
      q.asIdeal p.asIdeal rfl
  rw [TauCeti.Excellence.mem_regularLocus, TauCeti.Excellence.mem_regularLocus]
  refine ⟨fun _ ↦ TauCeti.IsRegularLocalRing.of_flat_of_isLocalHom
      (S := Localization.AtPrime q.asIdeal), fun _ ↦ ?_⟩
  have : Algebra.FormallySmooth R (Localization.AtPrime q.asIdeal) :=
    Algebra.FormallySmooth.comp R S (Localization.AtPrime q.asIdeal)
  have : Algebra.FormallySmooth (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime q.asIdeal) :=
    Algebra.FormallySmooth.localization_base p.asIdeal.primeCompl
  have : Algebra.EssFiniteType R (Localization.AtPrime q.asIdeal) :=
    Algebra.EssFiniteType.comp R S (Localization.AtPrime q.asIdeal)
  have : Algebra.EssFiniteType (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime q.asIdeal) :=
    Algebra.EssFiniteType.of_comp R (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime q.asIdeal)
  exact TauCeti.IsRegularLocalRing.of_formallySmooth (R := Localization.AtPrime p.asIdeal)

private theorem mem_regularLocus_tensorProduct_iff {K : Type u} [Field K] [PerfectField K]
    {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    [Algebra.FiniteType K A] [Algebra.FiniteType K B] (q : PrimeSpectrum (A ⊗[K] B)) :
    q ∈ TauCeti.Excellence.regularLocus (A ⊗[K] B) ↔
      PrimeSpectrum.comap (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] B).toRingHom q ∈
          TauCeti.Excellence.regularLocus A ∧
        PrimeSpectrum.comap (Algebra.TensorProduct.includeRight : B →ₐ[K] A ⊗[K] B).toRingHom q ∈
          TauCeti.Excellence.regularLocus B := by
  let pA := PrimeSpectrum.comap
    (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] B).toRingHom q
  let pB := PrimeSpectrum.comap
    (Algebra.TensorProduct.includeRight : B →ₐ[K] A ⊗[K] B).toRingHom q
  constructor
  · intro hq
    have hA : pA ∈ TauCeti.Excellence.regularLocus A := by
      have hflatL : Module.Flat A (A ⊗[K] B) := Module.Flat.baseChange K A B
      have : q.asIdeal.LiesOver pA.asIdeal := ⟨rfl⟩
      let := Localization.AtPrime.algebraOfLiesOver (A := A) (B := A ⊗[K] B) pA.asIdeal q.asIdeal
      have : IsLocalHom (algebraMap (Localization.AtPrime pA.asIdeal)
          (Localization.AtPrime q.asIdeal)) :=
        Localization.isLocalHom_localRingHom _ _ _ rfl
      have : Module.Flat (Localization.AtPrime pA.asIdeal) (Localization.AtPrime q.asIdeal) :=
        RingHom.flat_algebraMap_iff.mp
          (RingHom.Flat.localRingHom (RingHom.flat_algebraMap_iff.mpr hflatL) q.asIdeal pA.asIdeal
            rfl)
      have : IsRegularLocalRing (Localization.AtPrime q.asIdeal) :=
        TauCeti.Excellence.mem_regularLocus.mp hq
      exact TauCeti.Excellence.mem_regularLocus.mpr
        (TauCeti.IsRegularLocalRing.of_flat_of_isLocalHom (S := Localization.AtPrime q.asIdeal))
    have hB : pB ∈ TauCeti.Excellence.regularLocus B := by
      let e : B ⊗[K] A ≃ₐ[K] A ⊗[K] B := Algebra.TensorProduct.comm K B A
      let q' : PrimeSpectrum (B ⊗[K] A) := PrimeSpectrum.comap e.toAlgHom.toRingHom q
      have hq' : q' ∈ TauCeti.Excellence.regularLocus (B ⊗[K] A) := by
        have hring := TauCeti.Excellence.regularLocus_ringEquiv e.toRingEquiv
        exact (Set.ext_iff.mp hring q).mpr hq
      have hflatR : Module.Flat B (B ⊗[K] A) := Module.Flat.baseChange K B A
      have hpB_eq : PrimeSpectrum.comap (Algebra.TensorProduct.includeLeft :
          B →ₐ[K] B ⊗[K] A).toRingHom q' = pB := by
        apply PrimeSpectrum.ext; ext b; rfl
      have : q'.asIdeal.LiesOver (PrimeSpectrum.comap (Algebra.TensorProduct.includeLeft :
          B →ₐ[K] B ⊗[K] A).toRingHom q').asIdeal := ⟨rfl⟩
      let := Localization.AtPrime.algebraOfLiesOver (A := B) (B := B ⊗[K] A)
        (PrimeSpectrum.comap (Algebra.TensorProduct.includeLeft :
          B →ₐ[K] B ⊗[K] A).toRingHom q').asIdeal q'.asIdeal
      have : IsLocalHom (algebraMap (Localization.AtPrime (PrimeSpectrum.comap
          (Algebra.TensorProduct.includeLeft : B →ₐ[K] B ⊗[K] A).toRingHom q').asIdeal)
          (Localization.AtPrime q'.asIdeal)) :=
        Localization.isLocalHom_localRingHom _ _ _ rfl
      have : Module.Flat (Localization.AtPrime (PrimeSpectrum.comap
          (Algebra.TensorProduct.includeLeft : B →ₐ[K] B ⊗[K] A).toRingHom q').asIdeal)
          (Localization.AtPrime q'.asIdeal) :=
        RingHom.flat_algebraMap_iff.mp
          (RingHom.Flat.localRingHom (RingHom.flat_algebraMap_iff.mpr hflatR) q'.asIdeal _ rfl)
      have : IsRegularLocalRing (Localization.AtPrime q'.asIdeal) :=
        TauCeti.Excellence.mem_regularLocus.mp hq'
      rw [← hpB_eq]
      exact TauCeti.Excellence.mem_regularLocus.mpr
        (TauCeti.IsRegularLocalRing.of_flat_of_isLocalHom (S := Localization.AtPrime q'.asIdeal))
    exact ⟨hA, hB⟩
  · rintro ⟨hA, hB⟩
    have : Algebra.FinitePresentation K A :=
      Algebra.FinitePresentation.of_finiteType.mp inferInstance
    have : Algebra.FinitePresentation K B :=
      Algebra.FinitePresentation.of_finiteType.mp inferInstance
    have hAs : pA ∈ Algebra.smoothLocus K A := by
      rwa [TauCeti.Excellence.smoothLocus_eq_regularLocus_of_perfectField K A]
    have hBs : pB ∈ Algebra.smoothLocus K B := by
      rwa [TauCeti.Excellence.smoothLocus_eq_regularLocus_of_perfectField K B]
    have : Algebra.IsSmoothAt K pA.asIdeal := hAs
    have : Algebra.IsSmoothAt K pB.asIdeal := hBs
    obtain ⟨f, hf, hSf⟩ := Algebra.IsSmoothAt.exists_notMem_smooth K pA.asIdeal
    obtain ⟨g, hg, hSg⟩ := Algebra.IsSmoothAt.exists_notMem_smooth K pB.asIdeal
    have : Algebra.Smooth (Localization.Away f) (Localization.Away f ⊗[K] Localization.Away g) :=
      Algebra.Smooth.baseChange K (Localization.Away g) (Localization.Away f)
    have : Algebra.Smooth K (Localization.Away f ⊗[K] Localization.Away g) :=
      Algebra.Smooth.comp K (Localization.Away f) (Localization.Away f ⊗[K] Localization.Away g)
    have hregProd : IsRegularRing (Localization.Away f ⊗[K] Localization.Away g) :=
      TauCeti.IsRegularRing.of_smooth (R := K)
    have hfg_notMem : f ⊗ₜ[K] g ∉ q.asIdeal := by
      intro hmem
      have hmul : f ⊗ₜ[K] g = (f ⊗ₜ[K] (1 : B)) * ((1 : A) ⊗ₜ[K] g) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [hmul] at hmem
      rcases q.isPrime.mem_or_mem hmem with h1 | h2
      · exact hf h1
      · exact hg h2
    let mapAB : A ⊗[K] B →ₐ[K] Localization.Away f ⊗[K] Localization.Away g :=
      Algebra.TensorProduct.map
        (IsScalarTower.toAlgHom K A (Localization.Away f))
        (IsScalarTower.toAlgHom K B (Localization.Away g))
    have hfg_unit : IsUnit (mapAB (f ⊗ₜ[K] g)) := by
      have h1 : mapAB (f ⊗ₜ[K] g) =
          (algebraMap A (Localization.Away f) f ⊗ₜ[K] 1) *
            (1 ⊗ₜ[K] algebraMap B (Localization.Away g) g) := by
        simp [mapAB, Algebra.TensorProduct.tmul_mul_tmul]
      rw [h1]
      exact ((IsLocalization.Away.algebraMap_isUnit f).map
          (Algebra.TensorProduct.includeLeft :
            Localization.Away f →ₐ[K] Localization.Away f ⊗[K] Localization.Away g).toRingHom).mul
        ((IsLocalization.Away.algebraMap_isUnit g).map
          (Algebra.TensorProduct.includeRight :
            Localization.Away g →ₐ[K] Localization.Away f ⊗[K] Localization.Away g).toRingHom)
    let toProd : Localization.Away (f ⊗ₜ[K] g) →ₐ[K]
        Localization.Away f ⊗[K] Localization.Away g :=
      IsLocalization.Away.liftAlgHom (f ⊗ₜ[K] g) (f := mapAB) hfg_unit
    have hfg_mul : (f ⊗ₜ[K] (1 : B)) * ((1 : A) ⊗ₜ[K] g) = f ⊗ₜ[K] g := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    have hmul_unit : IsUnit (algebraMap (A ⊗[K] B) (Localization.Away (f ⊗ₜ[K] g)) (f ⊗ₜ[K] 1) *
        algebraMap (A ⊗[K] B) (Localization.Away (f ⊗ₜ[K] g)) (1 ⊗ₜ[K] g)) := by
      rw [← map_mul, hfg_mul]; exact IsLocalization.Away.algebraMap_isUnit (f ⊗ₜ[K] g)
    let fromL : Localization.Away f →ₐ[K] Localization.Away (f ⊗ₜ[K] g) :=
      IsLocalization.Away.liftAlgHom f
        (f := (IsScalarTower.toAlgHom K (A ⊗[K] B) (Localization.Away (f ⊗ₜ[K] g))).comp
          Algebra.TensorProduct.includeLeft) (isUnit_of_mul_isUnit_left hmul_unit)
    let fromR : Localization.Away g →ₐ[K] Localization.Away (f ⊗ₜ[K] g) :=
      IsLocalization.Away.liftAlgHom g
        (f := (IsScalarTower.toAlgHom K (A ⊗[K] B) (Localization.Away (f ⊗ₜ[K] g))).comp
          Algebra.TensorProduct.includeRight) (isUnit_of_mul_isUnit_right hmul_unit)
    let fromProd := Algebra.TensorProduct.productLeftAlgHom fromL fromR
    let equiv : Localization.Away (f ⊗ₜ[K] g) ≃ₐ[K]
        Localization.Away f ⊗[K] Localization.Away g :=
      AlgEquiv.ofAlgHom toProd fromProd
        (by
          apply Algebra.TensorProduct.ext
          · apply AlgHom.toRingHom_injective
            apply IsLocalization.ringHom_ext (Submonoid.powers f)
            have hc : (toProd.comp fromProd).comp (Algebra.TensorProduct.includeLeft.comp
                (IsScalarTower.toAlgHom K A (Localization.Away f))) =
                Algebra.TensorProduct.includeLeft.comp
                  (IsScalarTower.toAlgHom K A (Localization.Away f)) := by
              ext a; simp [toProd, fromProd, fromL, mapAB, IsLocalization.Away.lift_eq]
            exact congrArg AlgHom.toRingHom hc
          · apply AlgHom.toRingHom_injective
            apply IsLocalization.ringHom_ext (Submonoid.powers g)
            have hc : (toProd.comp fromProd).comp (Algebra.TensorProduct.includeRight.comp
                (IsScalarTower.toAlgHom K B (Localization.Away g))) =
                Algebra.TensorProduct.includeRight.comp
                  (IsScalarTower.toAlgHom K B (Localization.Away g)) := by
              ext b; simp [toProd, fromProd, fromR, mapAB, IsLocalization.Away.lift_eq]
            exact congrArg AlgHom.toRingHom hc)
        (by
          apply AlgHom.toRingHom_injective
          apply IsLocalization.ringHom_ext (Submonoid.powers (f ⊗ₜ[K] g))
          have hcomp : (fromProd.comp toProd).comp
              (IsScalarTower.toAlgHom K (A ⊗[K] B) (Localization.Away (f ⊗ₜ[K] g))) =
              IsScalarTower.toAlgHom K (A ⊗[K] B) (Localization.Away (f ⊗ₜ[K] g)) := by
            apply Algebra.TensorProduct.ext
            · ext a; simp [toProd, fromProd, fromL, mapAB, IsLocalization.Away.lift_eq]
            · ext b; simp [toProd, fromProd, fromR, mapAB, IsLocalization.Away.lift_eq]
          exact congrArg AlgHom.toRingHom hcomp)
    have : IsRegularRing (Localization.Away (f ⊗ₜ[K] g)) :=
      IsRegularRing.of_ringEquiv equiv.symm.toRingEquiv
    exact TauCeti.Excellence.basicOpen_subset_regularLocus_of_isRegularRing
      (f := f ⊗ₜ[K] g) hfg_notMem

end RegularityTransfer

/-! ### Main affine Billey--Coskun product-regularity theorem -/

section MainTheorem

private theorem mem_regularLocus_bigCellLoc_iff {K : Type u} [CommRing K] {k n : ℕ}
    {I₀ : Set.powersetCard (Fin n) k}
    (Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K))
    (q₁ : PrimeSpectrum (BigCellLoc Jw Jv)) :
    q₁ ∈ TauCeti.Excellence.regularLocus (BigCellLoc Jw Jv) ↔
      PrimeSpectrum.comap
        ((lhsToLoc Jw Jv).comp Algebra.TensorProduct.includeRight).toRingHom q₁ ∈
        TauCeti.Excellence.regularLocus (ChartQuot (Jw ⊔ Jv)) := by
  let : Algebra (ChartQuot (Jw ⊔ Jv)) (BigCellProdBase Jw Jv) :=
    (Algebra.TensorProduct.includeRight :
      ChartQuot (Jw ⊔ Jv) →ₐ[K] BigCellProdBase Jw Jv).toAlgebra
  have : Algebra.Smooth (ChartQuot (Jw ⊔ Jv)) (BigCellProdBase Jw Jv) := by
    have : Algebra.Smooth (ChartQuot (Jw ⊔ Jv)) (ChartQuot (Jw ⊔ Jv) ⊗[K] BigCellRing K n) :=
      Algebra.Smooth.baseChange K (BigCellRing K n) (ChartQuot (Jw ⊔ Jv))
    let ec := Algebra.TensorProduct.comm K (ChartQuot (Jw ⊔ Jv)) (BigCellRing K n)
    let ecomm : (ChartQuot (Jw ⊔ Jv) ⊗[K] BigCellRing K n) ≃ₐ[ChartQuot (Jw ⊔ Jv)]
        BigCellProdBase Jw Jv :=
      { toEquiv := ec.toEquiv
        map_mul' := ec.map_mul', map_add' := ec.map_add'
        commutes' := fun a ↦ by
          rw [RingHom.algebraMap_toAlgebra]
          change ec (a ⊗ₜ[K] 1) = 1 ⊗ₜ[K] a; simp [ec] }
    exact Algebra.Smooth.of_equiv ecomm
  have : Algebra.Smooth (BigCellProdBase Jw Jv) (BigCellLoc Jw Jv) :=
    Algebra.Smooth.of_isLocalization_Away (lhsLocElem Jw Jv)
  have : Algebra.Smooth (ChartQuot (Jw ⊔ Jv)) (BigCellLoc Jw Jv) :=
    Algebra.Smooth.comp (ChartQuot (Jw ⊔ Jv)) (BigCellProdBase Jw Jv) (BigCellLoc Jw Jv)
  have halg : algebraMap (ChartQuot (Jw ⊔ Jv)) (BigCellLoc Jw Jv) =
      ((lhsToLoc Jw Jv).comp Algebra.TensorProduct.includeRight).toRingHom := by
    rw [IsScalarTower.algebraMap_eq (ChartQuot (Jw ⊔ Jv)) (BigCellProdBase Jw Jv)
      (BigCellLoc Jw Jv), RingHom.algebraMap_toAlgebra]
    rfl
  have hsm := mem_regularLocus_iff_comap_of_smooth
    (R := ChartQuot (Jw ⊔ Jv)) (S := BigCellLoc Jw Jv) q₁
  rwa [halg] at hsm

private theorem mem_regularLocus_parabolicLoc_iff {K : Type u} [CommRing K] {k n : ℕ}
    {I₀ : Set.powersetCard (Fin n) k}
    (Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K))
    (q₂ : PrimeSpectrum (ParabolicLoc Jw Jv)) :
    q₂ ∈ TauCeti.Excellence.regularLocus (ParabolicLoc Jw Jv) ↔
      PrimeSpectrum.comap
        ((rhsToLoc Jw Jv).comp Algebra.TensorProduct.includeLeft).toRingHom q₂ ∈
        TauCeti.Excellence.regularLocus (ChartQuot Jw ⊗[K] ChartQuot Jv) := by
  let B := ChartQuotProd Jw Jv
  have : Algebra.Smooth B (ParabolicProdBase Jw Jv) :=
    Algebra.Smooth.baseChange K (ParabolicRing K I₀) B
  have : Algebra.Smooth (ParabolicProdBase Jw Jv) (ParabolicLduLoc Jw Jv) :=
    Algebra.Smooth.of_isLocalization_Away (rhsMinorProd Jw Jv)
  have : Algebra.Smooth (ParabolicLduLoc Jw Jv) (ParabolicLoc Jw Jv) :=
    Algebra.Smooth.of_isLocalization_Away (rhsChartDet Jw Jv)
  have : Algebra.Smooth B (ParabolicLduLoc Jw Jv) :=
    Algebra.Smooth.comp B (ParabolicProdBase Jw Jv) (ParabolicLduLoc Jw Jv)
  have : Algebra.Smooth B (ParabolicLoc Jw Jv) :=
    Algebra.Smooth.comp B (ParabolicLduLoc Jw Jv) (ParabolicLoc Jw Jv)
  have halg : algebraMap B (ParabolicLoc Jw Jv) =
      ((rhsToLoc Jw Jv).comp Algebra.TensorProduct.includeLeft).toRingHom := by
    rw [IsScalarTower.algebraMap_eq B (ParabolicLduLoc Jw Jv) (ParabolicLoc Jw Jv),
      IsScalarTower.algebraMap_eq B (ParabolicProdBase Jw Jv) (ParabolicLduLoc Jw Jv)]
    refine RingHom.ext fun x ↦ ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, Algebra.TensorProduct.algebraMap_apply]
    rfl
  have hsm := mem_regularLocus_iff_comap_of_smooth (R := B) (S := ParabolicLoc Jw Jv) q₂
  rwa [halg] at hsm

variable {K : Type u} [Field K] [PerfectField K] {k n : ℕ} {I₀ : Set.powersetCard (Fin n) k}

/-- **Affine Billey--Coskun big-cell transversality and product-regularity theorem.**
Let `Jw, Jv : Ideal (MvPolynomial (PluckerChartIdx I₀) K)` be ideals in the standard Grassmannian
affine chart over a perfect field `K` that are respectively invariant under the upper-triangular
(`B`) and lower-triangular (`B⁻`) chart actions. Then for every prime ideal `p` of
`MvPolynomial (PluckerChartIdx I₀) K` containing `Jw ⊔ Jv`, its image in
`K[X] ⧸ (Jw ⊔ Jv)` lies in `TauCeti.Excellence.regularLocus` if and only if its images in
`K[X] ⧸ Jw` and `K[X] ⧸ Jv` both lie in `TauCeti.Excellence.regularLocus`. -/
theorem mem_regularLocus_sup_iff_of_borel_invariance
    {Jw Jv : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)}
    (hBw : IsUpperTriInvariant Jw) (hBv : IsLowerTriInvariant Jv)
    (p : PrimeSpectrum (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K))
    (hp : Jw ⊔ Jv ≤ p.asIdeal) :
    let p_vw : PrimeSpectrum (ChartQuot (Jw ⊔ Jv)) :=
      ⟨Ideal.map (Ideal.Quotient.mk (Jw ⊔ Jv)) p.asIdeal,
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])⟩
    let p_w : PrimeSpectrum (ChartQuot Jw) :=
      ⟨Ideal.map (Ideal.Quotient.mk Jw) p.asIdeal,
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
          rw [Ideal.mk_ker]; exact le_sup_left.trans hp)⟩
    let p_v : PrimeSpectrum (ChartQuot Jv) :=
      ⟨Ideal.map (Ideal.Quotient.mk Jv) p.asIdeal,
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
          rw [Ideal.mk_ker]; exact le_sup_right.trans hp)⟩
    p_vw ∈ TauCeti.Excellence.regularLocus (ChartQuot (Jw ⊔ Jv)) ↔
      p_w ∈ TauCeti.Excellence.regularLocus (ChartQuot Jw) ∧
        p_v ∈ TauCeti.Excellence.regularLocus (ChartQuot Jv) := by
  intro p_vw p_w p_v
  let κ := p.asIdeal.ResidueField
  let toκ : MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K →ₐ[K] κ :=
    IsScalarTower.toAlgHom K (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K) κ
  have hker_toκ : RingHom.ker toκ = p.asIdeal := by
    change RingHom.ker (algebraMap _ κ) = p.asIdeal
    exact Ideal.ker_algebraMap_residueField p.asIdeal
  let toκ_vw : ChartQuot (Jw ⊔ Jv) →ₐ[K] κ :=
    Ideal.Quotient.liftₐ (Jw ⊔ Jv) toκ fun x hx ↦ RingHom.mem_ker.mp (hker_toκ.symm ▸ hp hx)
  let toκ_w : ChartQuot Jw →ₐ[K] κ :=
    Ideal.Quotient.liftₐ Jw toκ fun x hx ↦
      RingHom.mem_ker.mp (hker_toκ.symm ▸ le_sup_left.trans hp hx)
  let toκ_v : ChartQuot Jv →ₐ[K] κ :=
    Ideal.Quotient.liftₐ Jv toκ fun x hx ↦
      RingHom.mem_ker.mp (hker_toκ.symm ▸ le_sup_right.trans hp hx)
  let evalBig1 : BigCellRing K n →ₐ[K] κ :=
    bigCellEval K (u := (1 : Matrix (Fin n) (Fin n) κ)) Matrix.blockTriangular_one
      (by rw [Matrix.det_one]; exact isUnit_one)
  let evalBaseL : BigCellProdBase Jw Jv →ₐ[K] κ :=
    Algebra.TensorProduct.productLeftAlgHom evalBig1 toκ_vw
  have hL1 : (lhsLower Jw Jv).map evalBaseL = 1 := by
    rw [lhsLower_map_algHom, productLeftAlgHom_comp_includeLeft]
    exact univLower_map_bigCellEval K Matrix.blockUnitriangular_one Matrix.blockTriangular_one
      (by rw [Matrix.det_one]; exact isUnit_one)
  have hU1 : (lhsUpper Jw Jv).map evalBaseL = 1 := by
    rw [lhsUpper_map_algHom, productLeftAlgHom_comp_includeLeft]
    exact univUpper_map_bigCellEval K Matrix.blockTriangular_one
      (by rw [Matrix.det_one]; exact isUnit_one)
  have hevalBaseL_loc : IsUnit (evalBaseL (lhsLocElem Jw Jv)) := by
    have hUdet : IsUnit (lhsUpper Jw Jv).det := isUnit_det_lhsUpper Jw Jv
    rw [lhsLocElem, map_mul]
    have hm1 : evalBaseL (colBlock I₀ (chartMat I₀ (lhsCoords Jw Jv) *
        (lhsUpper Jw Jv)⁻¹ᵀ)).det = 1 := by
      rw [map_det_colBlock_chartMat_mul_inv_transpose I₀ evalBaseL (lhsCoords Jw Jv) hUdet,
        hU1, inv_one, Matrix.transpose_one, Matrix.mul_one, colBlock_chartMat, Matrix.det_one]
    have hm2 : evalBaseL (colBlock I₀ (chartMat I₀ (lhsCoords Jw Jv) *
        (lhsLower Jw Jv)ᵀ)).det = 1 := by
      rw [map_det_colBlock_chartMat_mul_transpose I₀ evalBaseL (lhsCoords Jw Jv) (lhsLower Jw Jv),
        hL1, Matrix.transpose_one, Matrix.mul_one, colBlock_chartMat, Matrix.det_one]
    rw [hm1, hm2, mul_one]; exact isUnit_one
  obtain ⟨evalLhs, hev_j⟩ := liftAlgHom_unit_comp (lhsLocElem Jw Jv) evalBaseL hevalBaseL_loc
  let e := bigCellParabolicAlgEquiv hBw hBv
  let q₁ : PrimeSpectrum (BigCellLoc Jw Jv) :=
    PrimeSpectrum.comap evalLhs.toRingHom ⟨⊥, Ideal.isPrime_bot⟩
  let q₂ : PrimeSpectrum (ParabolicLoc Jw Jv) :=
    PrimeSpectrum.comap e.symm.toAlgHom.toRingHom q₁
  let j := lhsToLoc Jw Jv
  have hev_j' : evalLhs.comp j = evalBaseL := hev_j
  let mapLhs : ChartQuot (Jw ⊔ Jv) →ₐ[K] BigCellLoc Jw Jv :=
    j.comp Algebra.TensorProduct.includeRight
  let mapRhs : ChartQuotProd Jw Jv →ₐ[K] ParabolicLoc Jw Jv :=
    (rhsToLoc Jw Jv).comp Algebra.TensorProduct.includeLeft
  have hevC : ⇑evalLhs ∘ (⇑j ∘ lhsCoords Jw Jv) = fun q ↦ toκ (MvPolynomial.X q) := by
    ext q
    have h1 := congrFun (congrArg DFunLike.coe hev_j') (lhsCoords Jw Jv q)
    refine h1.trans ?_
    change Algebra.TensorProduct.lift evalBig1 toκ_vw (fun _ _ ↦ Commute.all _ _)
      ((1 : BigCellRing K n) ⊗ₜ[K] Ideal.Quotient.mk (Jw ⊔ Jv) (MvPolynomial.X q)) =
      toκ (MvPolynomial.X q)
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  have hcomap_q₁ : PrimeSpectrum.comap mapLhs.toRingHom q₁ = p_vw := by
    apply PrimeSpectrum.ext; ext x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hcomp : evalLhs.comp mapLhs = toκ_vw := by
      ext z; obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
      have h1 := congrFun (congrArg DFunLike.coe hev_j')
        ((1 : BigCellRing K n) ⊗ₜ[K] Ideal.Quotient.mk (Jw ⊔ Jv) w)
      refine h1.trans ?_
      change Algebra.TensorProduct.lift evalBig1 toκ_vw (fun _ _ ↦ Commute.all _ _)
        ((1 : BigCellRing K n) ⊗ₜ[K] Ideal.Quotient.mk (Jw ⊔ Jv) w) = _
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    have hmem1 : Ideal.Quotient.mk (Jw ⊔ Jv) y ∈ (PrimeSpectrum.comap mapLhs.toRingHom q₁).asIdeal ↔
        toκ y = 0 := by
      change evalLhs (mapLhs (Ideal.Quotient.mk (Jw ⊔ Jv) y)) = 0 ↔ toκ y = 0
      rw [← AlgHom.comp_apply, hcomp]; rfl
    have hmem2 : Ideal.Quotient.mk (Jw ⊔ Jv) y ∈ p_vw.asIdeal ↔ y ∈ p.asIdeal := by
      change Ideal.Quotient.mk (Jw ⊔ Jv) y ∈ Ideal.map (Ideal.Quotient.mk (Jw ⊔ Jv)) p.asIdeal ↔ _
      refine ⟨fun h ↦ ?_, Ideal.mem_map_of_mem _⟩
      have h' : y ∈ Ideal.comap (Ideal.Quotient.mk (Jw ⊔ Jv))
          (Ideal.map (Ideal.Quotient.mk (Jw ⊔ Jv)) p.asIdeal) := h
      rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hp] at h'
    rw [hmem1, hmem2, ← RingHom.mem_ker, hker_toκ]
  let q_prod : PrimeSpectrum (ChartQuot Jw ⊗[K] ChartQuot Jv) :=
    PrimeSpectrum.comap mapRhs.toRingHom q₂
  obtain ⟨hdetW, hdetV⟩ := lhsLoc_isUnit_dets Jw Jv
  have hcomap_q₂_w :
      PrimeSpectrum.comap (Algebra.TensorProduct.includeLeft :
        ChartQuot Jw →ₐ[K] ChartQuot Jw ⊗[K] ChartQuot Jv).toRingHom q_prod = p_w := by
    apply PrimeSpectrum.ext; ext x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    let incW : ChartQuot Jw →ₐ[K] ChartQuotProd Jw Jv := Algebra.TensorProduct.includeLeft
    have hcompW : (evalLhs.comp e.symm.toAlgHom).comp (mapRhs.comp incW) = toκ_w := by
      apply Ideal.Quotient.algHom_ext; apply MvPolynomial.algHom_ext; intro r
      change evalLhs (e.symm (rhsToLoc Jw Jv (rhsCoordsW Jw Jv r))) = toκ (MvPolynomial.X r)
      rw [bigCellParabolicAlgEquiv_symm_rhsCoordsW hBw hBv r]
      have hb0 : IsUnit ((lhsUpper Jw Jv).map j).det := isUnit_det_lhsUpper_loc Jw Jv
      have hmap := congrFun (map_normalizeCoords_mul_inv_transpose I₀ evalLhs
        (⇑j ∘ lhsCoords Jw Jv) hb0 hdetW) r
      have hevU : ((lhsUpper Jw Jv).map j).map evalLhs = 1 := by
        rw [matrix_map_map_algHom, hev_j', hU1]
      rw [hevC, hevU, inv_one, Matrix.transpose_one, Matrix.mul_one,
        normalizeCoords_chartMat] at hmap
      exact hmap
    have hmem1 : Ideal.Quotient.mk Jw y ∈
        (PrimeSpectrum.comap (Algebra.TensorProduct.includeLeft :
          ChartQuot Jw →ₐ[K] ChartQuot Jw ⊗[K] ChartQuot Jv).toRingHom q_prod).asIdeal ↔
        toκ y = 0 := by
      change ((evalLhs.comp e.symm.toAlgHom).comp (mapRhs.comp incW))
        (Ideal.Quotient.mk Jw y) = 0 ↔ toκ y = 0
      rw [hcompW]; rfl
    have hmem2 : Ideal.Quotient.mk Jw y ∈ p_w.asIdeal ↔ y ∈ p.asIdeal := by
      change Ideal.Quotient.mk Jw y ∈ Ideal.map (Ideal.Quotient.mk Jw) p.asIdeal ↔ _
      refine ⟨fun h ↦ ?_, Ideal.mem_map_of_mem _⟩
      have h' : y ∈ Ideal.comap (Ideal.Quotient.mk Jw)
          (Ideal.map (Ideal.Quotient.mk Jw) p.asIdeal) := h
      rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
        sup_eq_left.mpr (le_sup_left.trans hp)] at h'
    rw [hmem1, hmem2, ← RingHom.mem_ker, hker_toκ]
  have hcomap_q₂_v :
      PrimeSpectrum.comap (Algebra.TensorProduct.includeRight :
        ChartQuot Jv →ₐ[K] ChartQuot Jw ⊗[K] ChartQuot Jv).toRingHom q_prod = p_v := by
    apply PrimeSpectrum.ext; ext x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    let incV : ChartQuot Jv →ₐ[K] ChartQuotProd Jw Jv := Algebra.TensorProduct.includeRight
    have hcompV : (evalLhs.comp e.symm.toAlgHom).comp (mapRhs.comp incV) = toκ_v := by
      apply Ideal.Quotient.algHom_ext; apply MvPolynomial.algHom_ext; intro r
      change evalLhs (e.symm (rhsToLoc Jw Jv (rhsCoordsV Jw Jv r))) = toκ (MvPolynomial.X r)
      rw [bigCellParabolicAlgEquiv_symm_rhsCoordsV hBw hBv r]
      have hmap := congrFun (map_normalizeCoords_mul_transpose I₀ evalLhs
        (⇑j ∘ lhsCoords Jw Jv) ((lhsLower Jw Jv).map j) hdetV) r
      have hevL : ((lhsLower Jw Jv).map j).map evalLhs = 1 := by
        rw [matrix_map_map_algHom, hev_j', hL1]
      rw [hevC, hevL, Matrix.transpose_one, Matrix.mul_one, normalizeCoords_chartMat] at hmap
      exact hmap
    have hmem1 : Ideal.Quotient.mk Jv y ∈
        (PrimeSpectrum.comap (Algebra.TensorProduct.includeRight :
          ChartQuot Jv →ₐ[K] ChartQuot Jw ⊗[K] ChartQuot Jv).toRingHom q_prod).asIdeal ↔
        toκ y = 0 := by
      change ((evalLhs.comp e.symm.toAlgHom).comp (mapRhs.comp incV))
        (Ideal.Quotient.mk Jv y) = 0 ↔ toκ y = 0
      rw [hcompV]; rfl
    have hmem2 : Ideal.Quotient.mk Jv y ∈ p_v.asIdeal ↔ y ∈ p.asIdeal := by
      change Ideal.Quotient.mk Jv y ∈ Ideal.map (Ideal.Quotient.mk Jv) p.asIdeal ↔ _
      refine ⟨fun h ↦ ?_, Ideal.mem_map_of_mem _⟩
      have h' : y ∈ Ideal.comap (Ideal.Quotient.mk Jv)
          (Ideal.map (Ideal.Quotient.mk Jv) p.asIdeal) := h
      rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
        sup_eq_left.mpr (le_sup_right.trans hp)] at h'
    rw [hmem1, hmem2, ← RingHom.mem_ker, hker_toκ]
  have hstep1 : q₁ ∈ TauCeti.Excellence.regularLocus (BigCellLoc Jw Jv) ↔
      p_vw ∈ TauCeti.Excellence.regularLocus (ChartQuot (Jw ⊔ Jv)) := by
    have hsm := mem_regularLocus_bigCellLoc_iff Jw Jv q₁
    rwa [hcomap_q₁] at hsm
  have hstep2 : q₁ ∈ TauCeti.Excellence.regularLocus (BigCellLoc Jw Jv) ↔
      q₂ ∈ TauCeti.Excellence.regularLocus (ParabolicLoc Jw Jv) := by
    have hring := TauCeti.Excellence.regularLocus_ringEquiv e.symm.toRingEquiv
    have hq₂_eq : PrimeSpectrum.comap e.symm.toRingEquiv.toRingHom q₁ = q₂ := by
      apply PrimeSpectrum.ext; ext x; rfl
    have hiff : PrimeSpectrum.comap e.symm.toRingEquiv.toRingHom q₁ ∈
        TauCeti.Excellence.regularLocus (ParabolicLoc Jw Jv) ↔
        q₁ ∈ TauCeti.Excellence.regularLocus (BigCellLoc Jw Jv) :=
      Set.ext_iff.mp hring q₁
    rw [hq₂_eq] at hiff
    exact hiff.symm
  have hstep3 : q₂ ∈ TauCeti.Excellence.regularLocus (ParabolicLoc Jw Jv) ↔
      q_prod ∈ TauCeti.Excellence.regularLocus (ChartQuot Jw ⊗[K] ChartQuot Jv) :=
    mem_regularLocus_parabolicLoc_iff Jw Jv q₂
  have hstep4 : q_prod ∈ TauCeti.Excellence.regularLocus (ChartQuot Jw ⊗[K] ChartQuot Jv) ↔
      p_w ∈ TauCeti.Excellence.regularLocus (ChartQuot Jw) ∧
        p_v ∈ TauCeti.Excellence.regularLocus (ChartQuot Jv) := by
    have : Algebra.FiniteType K (ChartQuot Jw) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K Jw) Ideal.Quotient.mk_surjective
    have : Algebra.FiniteType K (ChartQuot Jv) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K Jv) Ideal.Quotient.mk_surjective
    have hiff := mem_regularLocus_tensorProduct_iff q_prod
    rwa [hcomap_q₂_w, hcomap_q₂_v] at hiff
  exact hstep1.symm.trans (hstep2.trans (hstep3.trans hstep4))

end MainTheorem

end Papers.arxiv_2112_08036
