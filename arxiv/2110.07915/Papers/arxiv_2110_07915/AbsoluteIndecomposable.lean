module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hua-Lin Huang, Huajun Lu, Yu Ye, Chi Zhang,
   "Centers of multilinear forms and applications", arXiv:2110.07915,
   https://arxiv.org/abs/2110.07915, DOI: https://doi.org/10.1016/j.laa.2023.05.012. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Multilinear.BaseChange
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Papers.arxiv_2110_07915.KrullSchmidtDecomposition

import PaperLib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.Equalizer
import Papers.arxiv_2110_07915.LocalAlgebraUnits

/-!
# Scalar Extension of Centers and Absolutely Indecomposable Multilinear Maps

Given a `d`-linear map `Θ : (Fin d → V) →ₘₗ[k] T` on a `k`-module `V` with values in a `k`-module
`T`, this module establishes the scalar-extension isomorphism for centers and the local-algebra
characterization of absolute indecomposability:

1. **Scalar extension of centers (`centerSubmoduleBaseChangeEquiv`, `centerBaseChangeAlgEquiv`)**:
   Over any commutative semiring `k` and commutative `k`-algebra `A`, single-slot precomposition
   commutes with `MultilinearMap.baseChange` (`compSlot_baseChange`), so extending scalars sends
   `centerSubmodule Θ` into `centerSubmodule (Θ.baseChange A)`. When `k` is a field, `V` is
   finite-dimensional over `k`, and `A` is a commutative `k`-algebra (without any
   finite-dimensionality assumption on the codomain `T`), flatness of `A` over `k` yields the
   canonical `A`-linear isomorphism
   `A ⊗[k] centerSubmodule Θ ≃ₗ[A] centerSubmodule (Θ.baseChange A)` and, for `3 ≤ d`, the
   `A`-algebra isomorphism
   `centerBaseChangeAlgEquiv : A ⊗[k] center Θ hd ≃ₐ[A] center (Θ.baseChange A) hd`.
2. **Absolute indecomposability (`IsAbsolutelyIndecomposable`)**:
   A `d`-linear map `Θ` over `k` is absolutely indecomposable when `Θ.baseChange k'` is
   indecomposable for every field extension `k'` of `k`. Over a field `k`, absolute
   indecomposability implies indecomposability, is invariant under unit scalar multiplication,
   domain linear equivalences, and injective codomain linear maps, and is preserved by arbitrary
   universe-polymorphic field extensions (`3 ≤ d`, `V` finite-dimensional).
3. **Local-algebra and purely-inseparable residue criterion, centrality, and unit root extraction**:
   Over a field `k` on a finite-dimensional vector space `V` with `3 ≤ d`, `Θ` is absolutely
   indecomposable if and only if `center Θ hd` is a local ring whose residue field is purely
   inseparable over `k`
   (`isAbsolutelyIndecomposable_iff_isLocalRing_and_isPurelyInseparable`).
   Consequently, central multilinear maps are absolutely indecomposable
   (`IsCentral.isAbsolutelyIndecomposable`), indecomposability and absolute indecomposability
   coincide over algebraically closed fields
   (`isAbsolutelyIndecomposable_iff_isIndecomposable_of_isAlgClosed`), and when
   `ringChar k = 0 ∨ (ringChar k).Coprime d`, every unit of `center Θ hd` factors up to a
   base-field unit as a `d`-th power
   (`IsAbsolutelyIndecomposable.exists_algebraMap_inv_mul_eq_pow_center`).
4. **Intended-domain sharpness witnesses**:
   Concrete jointly nondegenerate `3`-linear maps and forms on `2`-dimensional real vector spaces
   strictly separating `IsCentral`, `IsAbsolutelyIndecomposable`, and `IsIndecomposable`
   (`exists_isIndecomposable_and_not_isAbsolutelyIndecomposable`,
   `exists_form_isAbsolutelyIndecomposable_and_not_isCentral`).

## Main declarations

* `compSlot_baseChange`, `baseChange_mem_centerSubmodule`,
  `smul_baseChange_mem_centerSubmodule`, `baseChange_mem_center`,
  `smul_baseChange_mem_center`, `centerSubmoduleBaseChangeLinearMap`
* `centerSubmoduleBaseChangeEquiv`, `centerBaseChangeAlgEquiv`,
  `coe_centerBaseChangeAlgEquiv_tmul`, `IsCentral.baseChange`
* `IsAbsolutelyIndecomposable`, `isAbsolutelyIndecomposable_def`,
  `isAbsolutelyIndecomposable_iff`,
  `IsAbsolutelyIndecomposable.isIndecomposable`,
  `isAbsolutelyIndecomposable_smul_of_isUnit`,
  `isAbsolutelyIndecomposable_compLinearMap_equiv`,
  `isAbsolutelyIndecomposable_compMultilinearMap_of_injective`
* `isAbsolutelyIndecomposable_iff_isLocalRing_and_isPurelyInseparable`,
  `form_isAbsolutelyIndecomposable_iff_isLocalRing_and_isPurelyInseparable`,
  `IsJointNondegenerate.isAbsolutelyIndecomposable_iff`
* `IsAbsolutelyIndecomposable.isIndecomposable_baseChange`,
  `IsAbsolutelyIndecomposable.baseChange`,
  `IsCentral.isAbsolutelyIndecomposable`,
  `isAbsolutelyIndecomposable_iff_isIndecomposable_of_isAlgClosed`
* `IsAbsolutelyIndecomposable.exists_eq_units_map_mul_pow_center`,
  `IsAbsolutelyIndecomposable.exists_algebraMap_inv_mul_eq_pow_center`
* `exists_isIndecomposable_and_not_isAbsolutelyIndecomposable`,
  `exists_form_isAbsolutelyIndecomposable_and_not_isCentral`

## Source correspondence

Corresponds to `main.tex`:
* Section 3, p. 8 (line 290, definition of absolute indecomposability and centrality remark):
  `IsAbsolutelyIndecomposable`,
  `IsAbsolutelyIndecomposable.isIndecomposable`,
  `IsCentral.isAbsolutelyIndecomposable`.
* `\label{pi}` (lines 306–314):
  `centerBaseChangeAlgEquiv`,
  `isAbsolutelyIndecomposable_iff_isLocalRing_and_isPurelyInseparable`,
  `form_isAbsolutelyIndecomposable_iff_isLocalRing_and_isPurelyInseparable`,
  `IsJointNondegenerate.isAbsolutelyIndecomposable_iff`.
* `\label{sm}` (2)–(3) preparation (lines 320–321, 338–350):
  `isAbsolutelyIndecomposable_iff_isIndecomposable_of_isAlgClosed`,
  `IsAbsolutelyIndecomposable.exists_eq_units_map_mul_pow_center`,
  `IsAbsolutelyIndecomposable.exists_algebraMap_inv_mul_eq_pow_center`.
-/

public section

namespace Papers.arxiv_2110_07915

open MultilinearMap

open scoped TensorProduct

universe u v w

/-! ### 1. Scalar extension of centers -/

section CenterBaseChangeSemiring

variable {k V T : Type*} {d : ℕ} [CommSemiring k] [AddCommMonoid V] [Module k V]
  [AddCommMonoid T] [Module k T]

/-- Scalar extension of multilinear maps commutes with single-slot precomposition
`MultilinearMap.compSlot`. -/
theorem compSlot_baseChange (A : Type*) [CommSemiring A] [Algebra k A]
    (i : Fin d) (φ : Module.End k V) (Θ : (Fin d → V) →ₘₗ[k] T) :
    compSlot i (φ.baseChange A) (Θ.baseChange A) = (compSlot i φ Θ).baseChange A := by
  refine baseChange_unique fun v ↦ ?_
  have hupd :
      Function.update (fun r : Fin d ↦ (1 : A) ⊗ₜ[k] v r) i
          (φ.baseChange A ((1 : A) ⊗ₜ[k] v i)) =
        fun r ↦ (1 : A) ⊗ₜ[k] Function.update v i (φ (v i)) r := by
    ext r
    rcases eq_or_ne r i with rfl | hri <;> simp [*]
  rw [compSlot_apply, hupd, baseChange_one_tmul, compSlot_apply]

/-- Extending scalars of a central endomorphism `φ ∈ centerSubmodule Θ` along a commutative
`k`-algebra `A` yields an element of `centerSubmodule (Θ.baseChange A)`. -/
theorem baseChange_mem_centerSubmodule (A : Type*) [CommSemiring A] [Algebra k A]
    {Θ : (Fin d → V) →ₘₗ[k] T} {φ : Module.End k V} (hφ : φ ∈ centerSubmodule Θ) :
    φ.baseChange A ∈ centerSubmodule (Θ.baseChange A) := by
  rw [mem_centerSubmodule_iff_compSlot]
  intro i j
  rw [compSlot_baseChange, compSlot_baseChange, mem_centerSubmodule_iff_compSlot.mp hφ i j]

/-- For any `φ ∈ centerSubmodule Θ` and `a : A`, `a • φ.baseChange A` lies in
`centerSubmodule (Θ.baseChange A)`. -/
theorem smul_baseChange_mem_centerSubmodule (A : Type*) [CommSemiring A] [Algebra k A] (a : A)
    {Θ : (Fin d → V) →ₘₗ[k] T} {φ : Module.End k V} (hφ : φ ∈ centerSubmodule Θ) :
    a • φ.baseChange A ∈ centerSubmodule (Θ.baseChange A) :=
  smul_mem_centerSubmodule (Θ.baseChange A) a (baseChange_mem_centerSubmodule A hφ)

/-- Extending scalars of `φ ∈ center Θ hd` (`3 ≤ d`) along a commutative `k`-algebra `A` yields an
element of `center (Θ.baseChange A) hd`. -/
theorem baseChange_mem_center (A : Type*) [CommSemiring A] [Algebra k A]
    {Θ : (Fin d → V) →ₘₗ[k] T} {hd : 3 ≤ d} {φ : Module.End k V} (hφ : φ ∈ center Θ hd) :
    φ.baseChange A ∈ center (Θ.baseChange A) hd := by
  rw [mem_center_iff_mem_centerSubmodule] at hφ ⊢
  exact baseChange_mem_centerSubmodule A hφ

/-- For any `φ ∈ center Θ hd` (`3 ≤ d`) and `a : A`, `a • φ.baseChange A` lies in
`center (Θ.baseChange A) hd`. -/
theorem smul_baseChange_mem_center (A : Type*) [CommSemiring A] [Algebra k A] (a : A)
    {Θ : (Fin d → V) →ₘₗ[k] T} {hd : 3 ≤ d} {φ : Module.End k V} (hφ : φ ∈ center Θ hd) :
    a • φ.baseChange A ∈ center (Θ.baseChange A) hd := by
  rw [mem_center_iff_mem_centerSubmodule] at hφ ⊢
  exact smul_baseChange_mem_centerSubmodule A a hφ

private noncomputable def centerSubmoduleBaseChangeBil (A : Type*) [CommSemiring A] [Algebra k A]
    (Θ : (Fin d → V) →ₘₗ[k] T) :
    A →ₗ[A] centerSubmodule Θ →ₗ[k] centerSubmodule (Θ.baseChange A) where
  toFun a :=
    { toFun := fun φ ↦ ⟨a • φ.1.baseChange A, smul_baseChange_mem_centerSubmodule A a φ.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [smul_add])
      map_smul' := fun c _ ↦ Subtype.ext (by simp [smul_comm a c]) }
  map_add' _ _ := LinearMap.ext fun _ ↦ Subtype.ext (by simp [add_smul])
  map_smul' _ _ := LinearMap.ext fun _ ↦ Subtype.ext (by simp [mul_smul])

/-- Canonical `A`-linear scalar-extension map `A ⊗[k] centerSubmodule Θ →ₗ[A]
centerSubmodule (Θ.baseChange A)` sending `a ⊗ₜ[k] φ` to `a • φ.1.baseChange A`. -/
noncomputable def centerSubmoduleBaseChangeLinearMap (A : Type*) [CommSemiring A] [Algebra k A]
    (Θ : (Fin d → V) →ₘₗ[k] T) :
    A ⊗[k] centerSubmodule Θ →ₗ[A] centerSubmodule (Θ.baseChange A) :=
  TensorProduct.AlgebraTensorModule.lift (centerSubmoduleBaseChangeBil A Θ)

@[simp]
theorem coe_centerSubmoduleBaseChangeLinearMap_tmul (A : Type*) [CommSemiring A] [Algebra k A]
    (Θ : (Fin d → V) →ₘₗ[k] T) (a : A) (φ : centerSubmodule Θ) :
    ((centerSubmoduleBaseChangeLinearMap A Θ (a ⊗ₜ[k] φ) :
      centerSubmodule (Θ.baseChange A)) : Module.End A (A ⊗[k] V)) = a • φ.1.baseChange A := by
  rfl

end CenterBaseChangeSemiring

section CenterDefectHelper

private def centerDefectLinearMap {R M P : Type*} {d : ℕ} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    (Ψ : (Fin d → M) →ₘₗ[R] P) :
    Module.End R M →ₗ[R] (Fin d × Fin d → ((Fin d → M) →ₘₗ[R] P)) :=
  LinearMap.pi fun p ↦ (compSlot p.1).flip Ψ - (compSlot p.2).flip Ψ

private theorem centerDefectLinearMap_apply {R M P : Type*} {d : ℕ} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    (Ψ : (Fin d → M) →ₘₗ[R] P) (φ : Module.End R M) (p : Fin d × Fin d) :
    centerDefectLinearMap Ψ φ p = compSlot p.1 φ Ψ - compSlot p.2 φ Ψ :=
  rfl

private theorem ker_centerDefectLinearMap {R M P : Type*} {d : ℕ} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    (Ψ : (Fin d → M) →ₘₗ[R] P) :
    LinearMap.ker (centerDefectLinearMap Ψ) = centerSubmodule Ψ := by
  ext φ
  simp only [LinearMap.mem_ker, funext_iff, centerDefectLinearMap_apply, Pi.zero_apply,
    sub_eq_zero, Prod.forall, mem_centerSubmodule_iff_compSlot]

end CenterDefectHelper

section CenterBaseChangeField

variable {k V T : Type*} {d : ℕ} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup T] [Module k T]

private noncomputable def endBaseChangeEquiv (A : Type*) [CommRing A] [Algebra k A] :
    A ⊗[k] Module.End k V ≃ₗ[A] Module.End A (A ⊗[k] V) :=
  let bV := Module.finBasis k V
  ((bV.constr k).symm.baseChange k A _ _).trans
    ((TensorProduct.piRight k A A (fun _ ↦ V)).trans ((bV.baseChange A).constr A))

private theorem endBaseChangeEquiv_tmul (A : Type*) [CommRing A] [Algebra k A]
    (a : A) (φ : Module.End k V) :
    endBaseChangeEquiv (V := V) A (a ⊗ₜ[k] φ) = a • φ.baseChange A := by
  let bV := Module.finBasis k V
  refine (bV.baseChange A).ext fun i ↦ ?_
  change (((bV.baseChange A).constr A) (fun j ↦ a ⊗ₜ[k] φ (bV j))) ((bV.baseChange A) i) =
    (a • φ.baseChange A) ((bV.baseChange A) i)
  rw [Module.Basis.constr_basis, Module.Basis.baseChange_apply, LinearMap.smul_apply,
    LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private noncomputable def multilinearBaseChangeEquiv (A : Type*) [CommRing A] [Algebra k A] :
    A ⊗[k] ((Fin d → V) →ₘₗ[k] T) ≃ₗ[A] ((Fin d → A ⊗[k] V) →ₘₗ[A] (A ⊗[k] T)) :=
  let b : Fin d → Module.Basis (Fin (Module.finrank k V)) k V := fun _ ↦ Module.finBasis k V
  let bA : Fin d → Module.Basis (Fin (Module.finrank k V)) A (A ⊗[k] V) :=
    fun _ ↦ (Module.finBasis k V).baseChange A
  ((Module.Basis.multilinearMapCoordEquiv k b).baseChange k A _ _).trans
    ((TensorProduct.piRight k A A _).trans (Module.Basis.multilinearMapCoordEquiv A bA).symm)

private theorem multilinearBaseChangeEquiv_tmul (A : Type*) [CommRing A] [Algebra k A]
    (a : A) (F : (Fin d → V) →ₘₗ[k] T) :
    multilinearBaseChangeEquiv (V := V) (T := T) (d := d) A (a ⊗ₜ[k] F) = a • F.baseChange A := by
  let bV := Module.finBasis k V
  let b : Fin d → Module.Basis (Fin (Module.finrank k V)) k V := fun _ ↦ bV
  let bA : Fin d → Module.Basis (Fin (Module.finrank k V)) A (A ⊗[k] V) :=
    fun _ ↦ bV.baseChange A
  apply (Module.Basis.multilinearMapCoordEquiv A bA).injective
  rw [multilinearBaseChangeEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.baseChange_tmul]
  ext p
  rw [TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
  dsimp only
  rw [Module.Basis.multilinearMapCoordEquiv_apply, Module.Basis.multilinearMapCoordEquiv_apply,
    smul_apply]
  have htuple : Module.Basis.multilinearTuple bA p =
      fun i ↦ (1 : A) ⊗ₜ[k] Module.Basis.multilinearTuple b p i := by
    ext i
    simp [bA, b]
  rw [htuple, baseChange_one_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private noncomputable def defectCodomainEquiv (A : Type*) [CommRing A] [Algebra k A] :
    A ⊗[k] (Fin d × Fin d → ((Fin d → V) →ₘₗ[k] T)) ≃ₗ[A]
      (Fin d × Fin d → ((Fin d → A ⊗[k] V) →ₘₗ[A] (A ⊗[k] T))) :=
  (TensorProduct.piRight k A A _).trans
    (LinearEquiv.piCongrRight fun _ ↦ multilinearBaseChangeEquiv A)

private theorem defectCodomainEquiv_tmul_apply (A : Type*) [CommRing A] [Algebra k A]
    (a : A) (g : Fin d × Fin d → ((Fin d → V) →ₘₗ[k] T)) (p : Fin d × Fin d) :
    defectCodomainEquiv (V := V) (T := T) (d := d) A (a ⊗ₜ[k] g) p =
      a • (g p).baseChange A := by
  simp [defectCodomainEquiv, TensorProduct.piRightHom_tmul, multilinearBaseChangeEquiv_tmul]

private theorem defectCodomainEquiv_comp_baseChange_centerDefect (A : Type*) [CommRing A]
    [Algebra k A] (Θ : (Fin d → V) →ₘₗ[k] T) :
    (defectCodomainEquiv (V := V) (T := T) (d := d) A).toLinearMap ∘ₗ
        (centerDefectLinearMap Θ).baseChange A =
      centerDefectLinearMap (Θ.baseChange A) ∘ₗ (endBaseChangeEquiv (V := V) A).toLinearMap := by
  refine TensorProduct.AlgebraTensorModule.ext fun a φ ↦ funext fun p ↦ ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.baseChange_tmul, defectCodomainEquiv_tmul_apply, endBaseChangeEquiv_tmul,
    centerDefectLinearMap_apply, baseChange_sub, compSlot_baseChange, compSlot_smul,
    LinearMap.smul_apply]
  ext v
  simp [smul_sub]

private theorem bijective_centerSubmoduleBaseChangeLinearMap (A : Type*) [CommRing A] [Algebra k A]
    (Θ : (Fin d → V) →ₘₗ[k] T) :
    Function.Bijective (centerSubmoduleBaseChangeLinearMap A Θ) := by
  let eSub : centerSubmodule Θ ≃ₗ[k] LinearMap.ker (centerDefectLinearMap Θ) :=
    LinearEquiv.ofEq _ _ (ker_centerDefectLinearMap Θ).symm
  let L := TensorProduct.AlgebraTensorModule.lTensor A A (centerDefectLinearMap Θ)
  let eKer : A ⊗[k] centerSubmodule Θ ≃ₗ[A] LinearMap.ker L :=
    (eSub.baseChange k A _ _).trans (LinearMap.tensorKerEquiv A A (centerDefectLinearMap Θ))
  let eEnd : A ⊗[k] Module.End k V ≃ₗ[A] Module.End A (A ⊗[k] V) := endBaseChangeEquiv A
  have hcomp :
      (centerSubmodule (Θ.baseChange A)).subtype ∘ₗ centerSubmoduleBaseChangeLinearMap A Θ =
        eEnd.toLinearMap ∘ₗ (LinearMap.ker L).subtype ∘ₗ eKer.toLinearMap := by
    refine TensorProduct.AlgebraTensorModule.ext fun a φ ↦ ?_
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Submodule.coe_subtype, Function.comp_apply,
      coe_centerSubmoduleBaseChangeLinearMap_tmul]
    dsimp only [eKer, eSub, eEnd]
    rw [LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, LinearMap.tensorKerEquiv_apply,
      LinearMap.tensorKer_tmul, LinearEquiv.coe_ofEq_apply, endBaseChangeEquiv_tmul]
  have hinj_rhs : Function.Injective
      (eEnd.toLinearMap ∘ₗ (LinearMap.ker L).subtype ∘ₗ eKer.toLinearMap) :=
    eEnd.injective.comp ((Submodule.injective_subtype _).comp eKer.injective)
  refine ⟨fun x y hxy ↦ hinj_rhs ?_, fun ψ ↦ ?_⟩
  · have hsub :
        ((centerSubmodule (Θ.baseChange A)).subtype ∘ₗ centerSubmoduleBaseChangeLinearMap A Θ) x =
        ((centerSubmodule (Θ.baseChange A)).subtype ∘ₗ
          centerSubmoduleBaseChangeLinearMap A Θ) y := by
      simp [hxy]
    rwa [hcomp] at hsub
  · let z : A ⊗[k] Module.End k V := eEnd.symm ψ.1
    have hz : z ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker]
      apply (defectCodomainEquiv (V := V) (T := T) (d := d) A).injective
      rw [_root_.map_zero]
      have hsq := LinearMap.congr_fun (defectCodomainEquiv_comp_baseChange_centerDefect A Θ) z
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at hsq
      change (defectCodomainEquiv (V := V) (T := T) (d := d) A)
        ((centerDefectLinearMap Θ).baseChange A z) = 0
      rw [hsq, show eEnd z = ψ.1 from eEnd.apply_symm_apply ψ.1]
      exact LinearMap.mem_ker.mp ((ker_centerDefectLinearMap (Θ.baseChange A)).symm ▸ ψ.2)
    refine ⟨eKer.symm ⟨z, hz⟩, Subtype.ext ?_⟩
    have hx := LinearMap.congr_fun hcomp (eKer.symm ⟨z, hz⟩)
    simpa [z] using hx

/-- Over a field `k` with `V` finite-dimensional, scalar extension induces an `A`-linear
isomorphism `A ⊗[k] centerSubmodule Θ ≃ₗ[A] centerSubmodule (Θ.baseChange A)` for every
commutative `k`-algebra `A`. -/
noncomputable def centerSubmoduleBaseChangeEquiv (A : Type*) [CommRing A] [Algebra k A]
    (Θ : (Fin d → V) →ₘₗ[k] T) :
    A ⊗[k] centerSubmodule Θ ≃ₗ[A] centerSubmodule (Θ.baseChange A) :=
  LinearEquiv.ofBijective (centerSubmoduleBaseChangeLinearMap A Θ)
    (bijective_centerSubmoduleBaseChangeLinearMap A Θ)

@[simp]
theorem coe_centerSubmoduleBaseChangeEquiv_tmul (A : Type*) [CommRing A] [Algebra k A]
    (Θ : (Fin d → V) →ₘₗ[k] T) (a : A) (φ : centerSubmodule Θ) :
    ((centerSubmoduleBaseChangeEquiv A Θ (a ⊗ₜ[k] φ) :
      centerSubmodule (Θ.baseChange A)) : Module.End A (A ⊗[k] V)) = a • φ.1.baseChange A := by
  rfl

private def centerSubalgebraToSubmoduleLinearEquiv {R M P : Type*} {d : ℕ} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid P] [Module R P]
    (Ψ : (Fin d → M) →ₘₗ[R] P) (hd : 3 ≤ d) :
    center Ψ hd ≃ₗ[R] centerSubmodule Ψ where
  toFun φ := ⟨φ.1, (mem_center_iff_mem_centerSubmodule (hd := hd)).mp φ.2⟩
  invFun φ := ⟨φ.1, (mem_center_iff_mem_centerSubmodule (hd := hd)).mpr φ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Over a field `k` with `V` finite-dimensional and `3 ≤ d`, scalar extension induces an
`A`-algebra isomorphism `A ⊗[k] center Θ hd ≃ₐ[A] center (Θ.baseChange A) hd` for every
commutative `k`-algebra `A` (without requiring `T` to be finite-dimensional). -/
noncomputable def centerBaseChangeAlgEquiv (A : Type*) [CommRing A] [Algebra k A]
    (Θ : (Fin d → V) →ₘₗ[k] T) (hd : 3 ≤ d) :
    A ⊗[k] center Θ hd ≃ₐ[A] center (Θ.baseChange A) hd :=
  Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct
    (((centerSubalgebraToSubmoduleLinearEquiv Θ hd).baseChange k A _ _).trans
      ((centerSubmoduleBaseChangeEquiv A Θ).trans
        (centerSubalgebraToSubmoduleLinearEquiv (Θ.baseChange A) hd).symm))
    (fun a₁ a₂ φ₁ φ₂ ↦ Subtype.ext <| by
      change (a₁ * a₂) • (φ₁.1 * φ₂.1).baseChange A =
        (a₁ • φ₁.1.baseChange A) * (a₂ • φ₂.1.baseChange A)
      rw [LinearMap.baseChange_mul, smul_mul_smul_comm])
    (Subtype.ext <| by
      change (1 : A) • (1 : Module.End k V).baseChange A = 1
      rw [one_smul, LinearMap.baseChange_one])

@[simp]
theorem coe_centerBaseChangeAlgEquiv_tmul (A : Type*) [CommRing A] [Algebra k A]
    (Θ : (Fin d → V) →ₘₗ[k] T) (hd : 3 ≤ d) (a : A) (φ : center Θ hd) :
    (((centerBaseChangeAlgEquiv A Θ hd (a ⊗ₜ[k] φ)) : center (Θ.baseChange A) hd) :
      Module.End A (A ⊗[k] V)) = a • φ.1.baseChange A := by
  rfl

/-- Scalar extension along any commutative `k`-algebra `A` preserves centrality of `d`-linear maps
(`3 ≤ d`) on finite-dimensional vector spaces over a field `k`. -/
theorem IsCentral.baseChange {Θ : (Fin d → V) →ₘₗ[k] T} {hd : 3 ≤ d} (h : IsCentral Θ hd)
    (A : Type*) [CommRing A] [Algebra k A] :
    IsCentral (Θ.baseChange A) hd := by
  rw [isCentral_iff] at h ⊢
  obtain ⟨e⟩ := h
  exact ⟨(centerBaseChangeAlgEquiv A Θ hd).symm.trans
    ((Algebra.TensorProduct.congr AlgEquiv.refl e).trans (Algebra.TensorProduct.rid k A A))⟩

end CenterBaseChangeField

/-! ### 2. Absolute indecomposability and basic invariances -/

section AbsoluteIndecomposableSemiring

variable {k : Type u} {V : Type v} {T : Type w} {d : ℕ}
  [CommSemiring k] [AddCommMonoid V] [Module k V] [AddCommMonoid T] [Module k T]

/-- A `d`-linear map `Θ : (Fin d → V) →ₘₗ[k] T` over `k : Type u` is **absolutely indecomposable**
when its base change `Θ.baseChange k'` remains indecomposable for every field extension `k'` of `k`
in `Type u`. -/
def IsAbsolutelyIndecomposable (Θ : (Fin d → V) →ₘₗ[k] T) : Prop :=
  ∀ (k' : Type u) [Field k'] [Algebra k k'], IsIndecomposable (Θ.baseChange k')

theorem isAbsolutelyIndecomposable_def (Θ : (Fin d → V) →ₘₗ[k] T) :
    IsAbsolutelyIndecomposable Θ ↔
      ∀ (k' : Type u) [Field k'] [Algebra k k'], IsIndecomposable (Θ.baseChange k') :=
  Iff.rfl

@[simp, grind =]
theorem isAbsolutelyIndecomposable_iff {Θ : (Fin d → V) →ₘₗ[k] T} :
    IsAbsolutelyIndecomposable Θ ↔
      ∀ (k' : Type u) [Field k'] [Algebra k k'], IsIndecomposable (Θ.baseChange k') :=
  Iff.rfl

/-- Scaling a `d`-linear map by a unit `c : k` preserves absolute indecomposability. -/
theorem isAbsolutelyIndecomposable_smul_of_isUnit (Θ : (Fin d → V) →ₘₗ[k] T) {c : k}
    (hc : IsUnit c) :
    IsAbsolutelyIndecomposable (c • Θ) ↔ IsAbsolutelyIndecomposable Θ := by
  simp only [isAbsolutelyIndecomposable_iff]
  refine forall_congr' fun k' ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  rw [baseChange_smul, ← algebraMap_smul k' c (Θ.baseChange k')]
  exact isIndecomposable_smul_of_isUnit (Θ.baseChange k') (hc.map (algebraMap k k'))

/-- Precomposing every slot with a `k`-linear equivalence `e : U ≃ₗ[k] V` preserves absolute
indecomposability. -/
theorem isAbsolutelyIndecomposable_compLinearMap_equiv {U : Type*} [AddCommMonoid U] [Module k U]
    (e : U ≃ₗ[k] V) (Θ : (Fin d → V) →ₘₗ[k] T) :
    IsAbsolutelyIndecomposable (Θ.compLinearMap fun _ ↦ e.toLinearMap) ↔
      IsAbsolutelyIndecomposable Θ := by
  simp only [isAbsolutelyIndecomposable_iff]
  refine forall_congr' fun k' ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  rw [← baseChange_compLinearMap]
  exact isIndecomposable_compLinearMap_equiv (e.baseChange k k' U V) (Θ.baseChange k')

/-- Iterated base change along a tower `k → A → B` of commutative semirings preserves
indecomposability. -/
theorem isIndecomposable_baseChange_baseChange (A B : Type*) [CommSemiring A] [CommSemiring B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    (Θ : (Fin d → V) →ₘₗ[k] T) :
    IsIndecomposable ((Θ.baseChange A).baseChange B) ↔ IsIndecomposable (Θ.baseChange B) := by
  let eV := TensorProduct.AlgebraTensorModule.cancelBaseChange k A B B V
  let eT := TensorProduct.AlgebraTensorModule.cancelBaseChange k A B B T
  let G₁ := eT.toLinearMap.compMultilinearMap ((Θ.baseChange A).baseChange B)
  let G₂ := (Θ.baseChange B).compLinearMap (fun _ ↦ eV.toLinearMap)
  have hcomp : G₁ = G₂ := by
    refine ext_one_tmul.mpr fun m ↦ ?_
    let F₁ : (Fin d → A ⊗[k] V) →ₘₗ[A] (B ⊗[k] T) :=
      (G₁.restrictScalars A).compLinearMap (fun _ ↦ TensorProduct.mk A B (A ⊗[k] V) 1)
    let F₂ : (Fin d → A ⊗[k] V) →ₘₗ[A] (B ⊗[k] T) :=
      (G₂.restrictScalars A).compLinearMap (fun _ ↦ TensorProduct.mk A B (A ⊗[k] V) 1)
    have hF : F₁ = F₂ := ext_one_tmul.mpr fun v ↦ by
      simp [F₁, F₂, G₁, G₂, eT, eV]
    exact DFunLike.congr_fun hF m
  rw [← isIndecomposable_compMultilinearMap_of_injective eT.toLinearMap eT.injective,
    show eT.toLinearMap.compMultilinearMap ((Θ.baseChange A).baseChange B) = G₂ from hcomp,
    isIndecomposable_compLinearMap_equiv eV]

end AbsoluteIndecomposableSemiring

section AbsoluteIndecomposableFieldBasic

variable {k : Type u} {V : Type v} {T : Type w} {d : ℕ}
  [Field k] [AddCommMonoid V] [Module k V]

/-- Over a field `k`, every absolutely indecomposable `d`-linear map is indecomposable. -/
theorem IsAbsolutelyIndecomposable.isIndecomposable [AddCommMonoid T] [Module k T]
    {Θ : (Fin d → V) →ₘₗ[k] T} (h : IsAbsolutelyIndecomposable Θ) :
    IsIndecomposable Θ := by
  have hk : IsIndecomposable (Θ.baseChange k) := isAbsolutelyIndecomposable_iff.mp h k
  have hlid :
      IsIndecomposable
        ((TensorProduct.lid k T).toLinearMap.compMultilinearMap (Θ.baseChange k)) :=
    (isIndecomposable_compMultilinearMap_of_injective (TensorProduct.lid k T).toLinearMap
      (TensorProduct.lid k T).injective (Θ.baseChange k)).mpr hk
  rw [lid_compMultilinearMap_baseChange_self] at hlid
  exact (isIndecomposable_compLinearMap_equiv (TensorProduct.lid k V) Θ).mp hlid

/-- Over a field `k`, postcomposing a `d`-linear map with an injective `k`-linear map
`ψ : S →ₗ[k] T` preserves absolute indecomposability. -/
theorem isAbsolutelyIndecomposable_compMultilinearMap_of_injective
    {S : Type*} [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
    (ψ : S →ₗ[k] T) (hψ : Function.Injective ψ) (Δ : (Fin d → V) →ₘₗ[k] S) :
    IsAbsolutelyIndecomposable (ψ.compMultilinearMap Δ) ↔ IsAbsolutelyIndecomposable Δ := by
  simp only [isAbsolutelyIndecomposable_iff]
  refine forall_congr' fun k' ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  rw [← baseChange_compMultilinearMap]
  have hinj : Function.Injective (ψ.baseChange k') :=
    Module.Flat.lTensor_preserves_injective_linearMap ψ hψ
  exact isIndecomposable_compMultilinearMap_of_injective (ψ.baseChange k') hinj (Δ.baseChange k')

end AbsoluteIndecomposableFieldBasic

/-! ### 3. Purely inseparable residue criterion, centrality, and root extraction -/

section LocalAndPurelyInseparable

variable {k : Type u} {V : Type v} {T : Type w} {d : ℕ}
  [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup T] [Module k T]

/-- Over a field `k` on a finite-dimensional vector space `V` with `3 ≤ d`, a `d`-linear map `Θ`
is absolutely indecomposable if and only if its center `center Θ hd` is a local ring whose residue
field is purely inseparable over `k`. -/
theorem isAbsolutelyIndecomposable_iff_isLocalRing_and_isPurelyInseparable
    (Θ : (Fin d → V) →ₘₗ[k] T) (hd : 3 ≤ d) :
    IsAbsolutelyIndecomposable Θ ↔
      ∃ (hloc : IsLocalRing (center Θ hd)),
        let _ : CommRing (center Θ hd) := commRingCenterOfIsLocalRing hd hloc
        IsPurelyInseparable k (IsLocalRing.ResidueField (center Θ hd)) := by
  refine ⟨fun habs ↦ ?_, fun ⟨hloc, hpi⟩ ↦ ?_⟩
  · have hloc : IsLocalRing (center Θ hd) :=
      (isIndecomposable_iff_isLocalRing_center Θ hd).mp habs.isIndecomposable
    let _ : CommRing (center Θ hd) := commRingCenterOfIsLocalRing hd hloc
    have _ : FiniteDimensional k (center Θ hd) :=
      inferInstanceAs (Module.Finite k (center Θ hd).toSubmodule)
    have hall : ∀ (k' : Type u) [Field k'] [Algebra k k'], IsLocalRing (k' ⊗[k] center Θ hd) := by
      intro k' _ _
      have _ : IsLocalRing (center (Θ.baseChange k') hd) :=
        (isIndecomposable_iff_isLocalRing_center (Θ.baseChange k') hd).mp
          (isAbsolutelyIndecomposable_iff.mp habs k')
      exact (centerBaseChangeAlgEquiv k' Θ hd).symm.toRingEquiv.isLocalRing
    obtain ⟨_, hpi⟩ := (forall_isLocalRing_tensorProduct_iff (k := k)
      (A := center Θ hd)).mp hall
    exact ⟨hloc, hpi⟩
  · let _ : CommRing (center Θ hd) := commRingCenterOfIsLocalRing hd hloc
    have _ : IsLocalRing (center Θ hd) := hloc
    have _ : IsPurelyInseparable k (IsLocalRing.ResidueField (center Θ hd)) := hpi
    have _ : FiniteDimensional k (center Θ hd) :=
      inferInstanceAs (Module.Finite k (center Θ hd).toSubmodule)
    rw [isAbsolutelyIndecomposable_iff]
    intro k' _ _
    have _ : IsLocalRing (k' ⊗[k] center Θ hd) :=
      isLocalRing_tensorProduct_of_isPurelyInseparable_residueField (k := k) k'
    have _ : IsLocalRing (center (Θ.baseChange k') hd) :=
      (centerBaseChangeAlgEquiv k' Θ hd).toRingEquiv.isLocalRing
    exact (isIndecomposable_iff_isLocalRing_center (Θ.baseChange k') hd).mpr inferInstance

/-- Specialization of
`isAbsolutelyIndecomposable_iff_isLocalRing_and_isPurelyInseparable` to `d`-linear
forms (`T = k`). -/
theorem form_isAbsolutelyIndecomposable_iff_isLocalRing_and_isPurelyInseparable
    (Θ : (Fin d → V) →ₘₗ[k] k) (hd : 3 ≤ d) :
    IsAbsolutelyIndecomposable Θ ↔
      ∃ (hloc : IsLocalRing (center Θ hd)),
        let _ : CommRing (center Θ hd) := commRingCenterOfIsLocalRing hd hloc
        IsPurelyInseparable k (IsLocalRing.ResidueField (center Θ hd)) :=
  isAbsolutelyIndecomposable_iff_isLocalRing_and_isPurelyInseparable Θ hd

/-- Jointly nondegenerate form of the local-algebra and purely-inseparable residue criterion for
absolute indecomposability (`3 ≤ d`), using `hnd.commRingCenter hd`. -/
theorem IsJointNondegenerate.isAbsolutelyIndecomposable_iff
    {Θ : (Fin d → V) →ₘₗ[k] T} (hd : 3 ≤ d) (hnd : IsJointNondegenerate Θ) :
    IsAbsolutelyIndecomposable Θ ↔
      ∃ (_ : IsLocalRing (center Θ hd)),
        let _ : CommRing (center Θ hd) := hnd.commRingCenter hd
        IsPurelyInseparable k (IsLocalRing.ResidueField (center Θ hd)) :=
  isAbsolutelyIndecomposable_iff_isLocalRing_and_isPurelyInseparable Θ hd

/-- Universe-polymorphic base-change indecomposability: over a field `k` on finite-dimensional `V`
with `3 ≤ d`, if `Θ` is absolutely indecomposable, then `Θ.baseChange K` is indecomposable for
every field extension `K` of `k` in any universe. -/
theorem IsAbsolutelyIndecomposable.isIndecomposable_baseChange
    {Θ : (Fin d → V) →ₘₗ[k] T} (hd : 3 ≤ d) (habs : IsAbsolutelyIndecomposable Θ)
    (K : Type*) [Field K] [Algebra k K] :
    IsIndecomposable (Θ.baseChange K) := by
  obtain ⟨hloc, hpi⟩ :=
    (isAbsolutelyIndecomposable_iff_isLocalRing_and_isPurelyInseparable Θ hd).mp habs
  let _ : CommRing (center Θ hd) := commRingCenterOfIsLocalRing hd hloc
  have _ : IsLocalRing (center Θ hd) := hloc
  have _ : IsPurelyInseparable k (IsLocalRing.ResidueField (center Θ hd)) := hpi
  have _ : FiniteDimensional k (center Θ hd) :=
    inferInstanceAs (Module.Finite k (center Θ hd).toSubmodule)
  have _ : IsLocalRing (K ⊗[k] center Θ hd) :=
    isLocalRing_tensorProduct_of_isPurelyInseparable_residueField (k := k) K
  have _ : IsLocalRing (center (Θ.baseChange K) hd) :=
    (centerBaseChangeAlgEquiv K Θ hd).toRingEquiv.isLocalRing
  exact (isIndecomposable_iff_isLocalRing_center (Θ.baseChange K) hd).mpr inferInstance

/-- Universe-polymorphic base-change preservation of absolute indecomposability: over a field `k`
on finite-dimensional `V` with `3 ≤ d`, if `Θ` is absolutely indecomposable, then
`Θ.baseChange K` is absolutely indecomposable for every field extension `K` of `k` in any
universe. -/
theorem IsAbsolutelyIndecomposable.baseChange
    {Θ : (Fin d → V) →ₘₗ[k] T} (hd : 3 ≤ d) (habs : IsAbsolutelyIndecomposable Θ)
    (K : Type*) [Field K] [Algebra k K] :
    IsAbsolutelyIndecomposable (Θ.baseChange K) := by
  rw [isAbsolutelyIndecomposable_iff]
  intro L _ _
  let _ : Algebra k L := RingHom.toAlgebra ((algebraMap K L).comp (algebraMap k K))
  have _ : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq' rfl
  exact (isIndecomposable_baseChange_baseChange K L Θ).mpr (habs.isIndecomposable_baseChange hd L)

/-- Over a field `k` on a finite-dimensional vector space `V` (`3 ≤ d`), every central `d`-linear
map is absolutely indecomposable. -/
theorem IsCentral.isAbsolutelyIndecomposable {Θ : (Fin d → V) →ₘₗ[k] T} {hd : 3 ≤ d}
    (h : IsCentral Θ hd) :
    IsAbsolutelyIndecomposable Θ := by
  rw [isAbsolutelyIndecomposable_iff]
  intro k' _ _
  exact (h.baseChange k').isIndecomposable

/-- Over an algebraically closed field `k` on a finite-dimensional vector space `V` (`3 ≤ d`), a
`d`-linear map is absolutely indecomposable if and only if it is indecomposable. -/
theorem isAbsolutelyIndecomposable_iff_isIndecomposable_of_isAlgClosed [IsAlgClosed k]
    (Θ : (Fin d → V) →ₘₗ[k] T) (hd : 3 ≤ d) :
    IsAbsolutelyIndecomposable Θ ↔ IsIndecomposable Θ := by
  refine ⟨fun h ↦ h.isIndecomposable, fun hind ↦ ?_⟩
  have hloc : IsLocalRing (center Θ hd) := (isIndecomposable_iff_isLocalRing_center Θ hd).mp hind
  let _ : CommRing (center Θ hd) := commRingCenterOfIsLocalRing hd hloc
  have _ : IsLocalRing (center Θ hd) := hloc
  have _ : FiniteDimensional k (center Θ hd) :=
    inferInstanceAs (Module.Finite k (center Θ hd).toSubmodule)
  have hpi : IsPurelyInseparable k (IsLocalRing.ResidueField (center Θ hd)) :=
    ⟨inferInstance, fun x _ ↦
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
        (K := IsLocalRing.ResidueField (center Θ hd))).2 x⟩
  exact (isAbsolutelyIndecomposable_iff_isLocalRing_and_isPurelyInseparable Θ hd).mpr ⟨hloc, hpi⟩

/-- For an absolutely indecomposable `d`-linear map `Θ` (`3 ≤ d`) on a finite-dimensional `k`-vector
space `V` when `ringChar k = 0` or `(ringChar k).Coprime d`, every unit `u : (center Θ hd)ˣ`
factors as `Units.map (algebraMap k (center Θ hd)).toMonoidHom a * b ^ d` for some `a : kˣ` and
`b : (center Θ hd)ˣ`. -/
theorem IsAbsolutelyIndecomposable.exists_eq_units_map_mul_pow_center
    {Θ : (Fin d → V) →ₘₗ[k] T} (hd : 3 ≤ d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) (habs : IsAbsolutelyIndecomposable Θ)
    (u : (center Θ hd)ˣ) :
    ∃ (a : kˣ) (b : (center Θ hd)ˣ),
      u = Units.map (algebraMap k (center Θ hd)).toMonoidHom a * b ^ d := by
  obtain ⟨hloc, hpi⟩ :=
    (isAbsolutelyIndecomposable_iff_isLocalRing_and_isPurelyInseparable Θ hd).mp habs
  let _ : CommRing (center Θ hd) := commRingCenterOfIsLocalRing hd hloc
  have _ : IsLocalRing (center Θ hd) := hloc
  have _ : IsPurelyInseparable k (IsLocalRing.ResidueField (center Θ hd)) := hpi
  have _ : FiniteDimensional k (center Θ hd) :=
    inferInstanceAs (Module.Finite k (center Θ hd).toSubmodule)
  exact exists_eq_units_map_mul_pow (k := k) (A := center Θ hd) (by omega) hchar u

/-- For an absolutely indecomposable `d`-linear map `Θ` (`3 ≤ d`) on a finite-dimensional `k`-vector
space `V` when `ringChar k = 0` or `(ringChar k).Coprime d`, every unit `u : (center Θ hd)ˣ`
admits `a : kˣ` and `b : (center Θ hd)ˣ` such that
`algebraMap k (center Θ hd) (a : k)⁻¹ * (u : center Θ hd) = (b : center Θ hd) ^ d`. -/
theorem IsAbsolutelyIndecomposable.exists_algebraMap_inv_mul_eq_pow_center
    {Θ : (Fin d → V) →ₘₗ[k] T} (hd : 3 ≤ d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) (habs : IsAbsolutelyIndecomposable Θ)
    (u : (center Θ hd)ˣ) :
    ∃ (a : kˣ) (b : (center Θ hd)ˣ),
      algebraMap k (center Θ hd) (a : k)⁻¹ * (u : center Θ hd) = (b : center Θ hd) ^ d := by
  obtain ⟨a, b, hab⟩ := habs.exists_eq_units_map_mul_pow_center hd hchar u
  refine ⟨a, b, ?_⟩
  have hinv : (Units.map (algebraMap k (center Θ hd)).toMonoidHom a)⁻¹ * u = b ^ d := by
    rw [hab, inv_mul_cancel_left]
  rw [← map_inv] at hinv
  simpa only [Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Units.val_inv_eq_inv_val] using
    congrArg Units.val hinv

end LocalAndPurelyInseparable

/-! ### 4. Intended-domain sharpness witnesses -/

section Witnesses

private def f0 : Fin 3 := ⟨0, by omega⟩
private def f1 : Fin 3 := ⟨1, by omega⟩
private def f2 : Fin 3 := ⟨2, by omega⟩

private theorem f0_ne_f1 : f0 ≠ f1 := fun h ↦ nomatch congrArg Fin.val h
private theorem f0_ne_f2 : f0 ≠ f2 := fun h ↦ nomatch congrArg Fin.val h
private theorem f1_ne_f2 : f1 ≠ f2 := fun h ↦ nomatch congrArg Fin.val h

private def mk3 {α : Type*} (a b c : α) : Fin 3 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

@[simp] private theorem mk3_f0 {α : Type*} (a b c : α) : mk3 a b c f0 = a := rfl
@[simp] private theorem mk3_f1 {α : Type*} (a b c : α) : mk3 a b c f1 = b := rfl
@[simp] private theorem mk3_f2 {α : Type*} (a b c : α) : mk3 a b c f2 = c := rfl

private theorem fin3_cases {motive : Fin 3 → Prop} (h0 : motive f0) (h1 : motive f1)
    (h2 : motive f2) (i : Fin 3) : motive i := by
  obtain ⟨n, hn⟩ := i
  match n, hn with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

/-- Concrete `2`-dimensional real witness separating `IsIndecomposable` from
`IsAbsolutelyIndecomposable`: `3`-fold complex multiplication `(Fin 3 → ℂ) →ₘₗ[ℝ] ℂ` is jointly
nondegenerate and indecomposable over `ℝ` (`center ≃ₐ[ℝ] ℂ`), yet not absolutely indecomposable
because `ℂ / ℝ` is a nontrivial separable extension. -/
theorem exists_isIndecomposable_and_not_isAbsolutelyIndecomposable :
    ∃ Θ : (Fin 3 → ℂ) →ₘₗ[ℝ] ℂ,
      IsJointNondegenerate Θ ∧ IsIndecomposable Θ ∧ ¬ IsAbsolutelyIndecomposable Θ := by
  let Θ : (Fin 3 → ℂ) →ₘₗ[ℝ] ℂ :=
    { toFun := fun v ↦ v f0 * v f1 * v f2
      map_update_add' := fun v i x y ↦ by
        induction i using fin3_cases
        · simp only [Function.update_self, Function.update_of_ne f0_ne_f1.symm,
            Function.update_of_ne f0_ne_f2.symm, add_mul]
        · simp only [Function.update_self, Function.update_of_ne f0_ne_f1,
            Function.update_of_ne f1_ne_f2.symm, mul_add, add_mul]
        · simp only [Function.update_self, Function.update_of_ne f0_ne_f2,
            Function.update_of_ne f1_ne_f2, mul_add]
      map_update_smul' := fun v i c x ↦ by
        induction i using fin3_cases
        · simp only [Function.update_self, Function.update_of_ne f0_ne_f1.symm,
            Function.update_of_ne f0_ne_f2.symm, Algebra.smul_def, RingHom.id_apply]
          ring
        · simp only [Function.update_self, Function.update_of_ne f0_ne_f1,
            Function.update_of_ne f1_ne_f2.symm, Algebra.smul_def, RingHom.id_apply]
          ring
        · simp only [Function.update_self, Function.update_of_ne f0_ne_f2,
            Function.update_of_ne f1_ne_f2, Algebra.smul_def, RingHom.id_apply]
          ring }
  have hd : 3 ≤ 3 := le_rfl
  have hΘ (v : Fin 3 → ℂ) : Θ v = v f0 * v f1 * v f2 := rfl
  have hnd : IsJointNondegenerate Θ := by
    rw [isJointNondegenerate_iff]
    intro u hu
    have h0 := hu f0 (mk3 1 1 1)
    rw [hΘ, Function.update_self, Function.update_of_ne f0_ne_f1.symm,
      Function.update_of_ne f0_ne_f2.symm, mk3_f1, mk3_f2, mul_one, mul_one] at h0
    exact h0
  have hmem (w : ℂ) : Algebra.lmul ℝ ℂ w ∈ center Θ hd := by
    rw [mem_center_iff]
    intro i j v
    have hslot (r : Fin 3) : Θ (Function.update v r (w * v r)) = w * Θ v := by
      induction r using fin3_cases
      · simp only [hΘ, Function.update_self, Function.update_of_ne f0_ne_f1.symm,
          Function.update_of_ne f0_ne_f2.symm]
        ring
      · simp only [hΘ, Function.update_self, Function.update_of_ne f0_ne_f1,
          Function.update_of_ne f1_ne_f2.symm]
        ring
      · simp only [hΘ, Function.update_self, Function.update_of_ne f0_ne_f2,
          Function.update_of_ne f1_ne_f2]
        ring
    change Θ (Function.update v i (w * v i)) = Θ (Function.update v j (w * v j))
    rw [hslot i, hslot j]
  have hφ (φ : center Θ hd) (z : ℂ) : φ.1 z = φ.1 1 * z := by
    have hc := mem_center_iff.mp φ.2 f0 f1 (mk3 z 1 1)
    rw [hΘ, hΘ, Function.update_self, Function.update_of_ne f0_ne_f1.symm,
      Function.update_of_ne f0_ne_f2.symm, Function.update_of_ne f0_ne_f1,
      Function.update_self, Function.update_of_ne f1_ne_f2.symm,
      mk3_f0, mk3_f1, mk3_f2] at hc
    linear_combination hc
  let e : ℂ ≃ₐ[ℝ] center Θ hd :=
    { toFun := fun w ↦ ⟨Algebra.lmul ℝ ℂ w, hmem w⟩
      invFun := fun φ ↦ φ.1 1
      left_inv := fun w ↦ mul_one w
      right_inv := fun φ ↦ Subtype.ext <| LinearMap.ext fun z ↦ (hφ φ z).symm
      map_mul' := fun a b ↦ Subtype.ext <| LinearMap.ext fun z ↦ mul_assoc a b z
      map_add' := fun a b ↦ Subtype.ext <| LinearMap.ext fun z ↦ add_mul a b z
      commutes' := fun r ↦ Subtype.ext <| LinearMap.ext fun z ↦ (Algebra.smul_def r z).symm }
  have hloc : IsLocalRing (center Θ hd) := e.toRingEquiv.isLocalRing
  have hind : IsIndecomposable Θ := (isIndecomposable_iff_isLocalRing_center Θ hd).mpr hloc
  refine ⟨Θ, hnd, hind, fun habs ↦ ?_⟩
  obtain ⟨_, hpi⟩ := (hnd.isAbsolutelyIndecomposable_iff hd).mp habs
  let _ : CommRing (center Θ hd) := hnd.commRingCenter hd
  have _ : IsLocalRing (center Θ hd) := hloc
  have _ : IsPurelyInseparable ℝ (IsLocalRing.ResidueField (center Θ hd)) := hpi
  let K := IsLocalRing.ResidueField (center Θ hd)
  let x : K := IsLocalRing.residue (center Θ hd) (e Complex.I)
  have hx2 : x ^ 2 + 1 = 0 := by
    dsimp only [x]
    rw [← map_pow, ← map_pow, Complex.I_sq, map_neg, map_one, map_neg, map_one, neg_add_cancel]
  have haeval : Polynomial.aeval x (Polynomial.X ^ 2 - Polynomial.C (-1 : ℝ)) = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, neg_smul, one_smul, sub_neg_eq_add, hx2]
  have h2ne : ((2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsep : IsSeparable ℝ x :=
    (Polynomial.separable_X_pow_sub_C (-1 : ℝ) h2ne
      (neg_ne_zero.mpr one_ne_zero)).of_dvd (minpoly.dvd ℝ x haeval)
  obtain ⟨r, hr⟩ := IsPurelyInseparable.inseparable ℝ x hsep
  have hr2 : algebraMap ℝ K (r ^ 2 + 1) = 0 := by
    rw [map_add, map_pow, map_one, hr, hx2]
  have h0 : r ^ 2 + 1 = 0 :=
    (RingHom.injective (algebraMap ℝ K)) (hr2.trans (_root_.map_zero (algebraMap ℝ K)).symm)
  exact (add_pos_of_nonneg_of_pos (sq_nonneg r) zero_lt_one).ne' h0

/-- Concrete `2`-dimensional real form witness separating `IsAbsolutelyIndecomposable` from
`IsCentral`: the symmetric `3`-linear form `x₀ x₁ y₂ + x₀ y₁ x₂ + y₀ x₁ x₂` on `ℝ × ℝ` is
jointly nondegenerate and absolutely indecomposable (with local dual-number center
`ℝ[ε] / (ε²)`), yet not central. -/
theorem exists_form_isAbsolutelyIndecomposable_and_not_isCentral :
    ∃ Θ : (Fin 3 → ℝ × ℝ) →ₘₗ[ℝ] ℝ,
      IsJointNondegenerate Θ ∧ IsAbsolutelyIndecomposable Θ ∧ ¬ IsCentral Θ (le_rfl : 3 ≤ 3) := by
  let e0 : ℝ × ℝ := (1, 0)
  let e1 : ℝ × ℝ := (0, 1)
  let Θ : (Fin 3 → ℝ × ℝ) →ₘₗ[ℝ] ℝ :=
    { toFun := fun v ↦
        (v f0).1 * (v f1).1 * (v f2).2 + (v f0).1 * (v f1).2 * (v f2).1 +
          (v f0).2 * (v f1).1 * (v f2).1
      map_update_add' := fun v i x y ↦ by
        induction i using fin3_cases
        · simp only [Function.update_self, Function.update_of_ne f0_ne_f1.symm,
            Function.update_of_ne f0_ne_f2.symm, Prod.fst_add, Prod.snd_add]
          ring
        · simp only [Function.update_self, Function.update_of_ne f0_ne_f1,
            Function.update_of_ne f1_ne_f2.symm, Prod.fst_add, Prod.snd_add]
          ring
        · simp only [Function.update_self, Function.update_of_ne f0_ne_f2,
            Function.update_of_ne f1_ne_f2, Prod.fst_add, Prod.snd_add]
          ring
      map_update_smul' := fun v i c x ↦ by
        induction i using fin3_cases
        · simp only [Function.update_self, Function.update_of_ne f0_ne_f1.symm,
            Function.update_of_ne f0_ne_f2.symm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            RingHom.id_apply]
          ring
        · simp only [Function.update_self, Function.update_of_ne f0_ne_f1,
            Function.update_of_ne f1_ne_f2.symm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            RingHom.id_apply]
          ring
        · simp only [Function.update_self, Function.update_of_ne f0_ne_f2,
            Function.update_of_ne f1_ne_f2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            RingHom.id_apply]
          ring }
  have hd : 3 ≤ 3 := le_rfl
  have hΘ (v : Fin 3 → ℝ × ℝ) :
      Θ v = (v f0).1 * (v f1).1 * (v f2).2 + (v f0).1 * (v f1).2 * (v f2).1 +
        (v f0).2 * (v f1).1 * (v f2).1 := rfl
  have hnd : IsJointNondegenerate Θ := by
    rw [isJointNondegenerate_iff]
    intro u hu
    have hu2 : u.2 = 0 := by
      have h1 := hu f0 (mk3 e0 e0 e0)
      rw [hΘ, Function.update_self, Function.update_of_ne f0_ne_f1.symm,
        Function.update_of_ne f0_ne_f2.symm, mk3_f1, mk3_f2] at h1
      dsimp only [e0] at h1
      linarith
    have hu1 : u.1 = 0 := by
      have h2 := hu f0 (mk3 e1 e0 e1)
      rw [hΘ, Function.update_self, Function.update_of_ne f0_ne_f1.symm,
        Function.update_of_ne f0_ne_f2.symm, mk3_f1, mk3_f2] at h2
      dsimp only [e0, e1] at h2
      linarith
    exact Prod.ext hu1 hu2
  let ε : Module.End ℝ (ℝ × ℝ) := LinearMap.prod 0 (LinearMap.fst ℝ ℝ ℝ)
  have hε (w : ℝ × ℝ) : ε w = (0, w.1) := rfl
  have hε_mem : ε ∈ center Θ hd := by
    rw [mem_center_iff]
    intro i j v
    have hslot (r : Fin 3) :
        Θ (Function.update v r (ε (v r))) = (v f0).1 * (v f1).1 * (v f2).1 := by
      induction r using fin3_cases
      · simp only [hΘ, Function.update_self, Function.update_of_ne f0_ne_f1.symm,
          Function.update_of_ne f0_ne_f2.symm, hε]
        ring
      · simp only [hΘ, Function.update_self, Function.update_of_ne f0_ne_f1,
          Function.update_of_ne f1_ne_f2.symm, hε]
        ring
      · simp only [hΘ, Function.update_self, Function.update_of_ne f0_ne_f2,
          Function.update_of_ne f1_ne_f2, hε]
        ring
    rw [hslot i, hslot j]
  let εc : center Θ hd := ⟨ε, hε_mem⟩
  have hε_sq : εc ^ 2 = 0 := Subtype.ext <| LinearMap.ext fun _ ↦ rfl
  have hspan (φ : center Θ hd) :
      φ = algebraMap ℝ (center Θ hd) (φ.1 e0).1 + (φ.1 e0).2 • εc := by
    have hc1 : (φ.1 e1).2 = (φ.1 e0).1 := by
      have h01 := mem_center_iff.mp φ.2 f0 f1 (mk3 e1 e0 e0)
      rw [hΘ, hΘ, Function.update_self, Function.update_of_ne f0_ne_f1.symm,
        Function.update_of_ne f0_ne_f2.symm, Function.update_of_ne f0_ne_f1,
        Function.update_self, Function.update_of_ne f1_ne_f2.symm,
        mk3_f0, mk3_f1, mk3_f2] at h01
      dsimp only [e0, e1] at h01
      linarith
    have hc0 : (φ.1 e1).1 = 0 := by
      have h02 := mem_center_iff.mp φ.2 f0 f2 (mk3 e1 e1 e0)
      rw [hΘ, hΘ, Function.update_self, Function.update_of_ne f0_ne_f1.symm,
        Function.update_of_ne f0_ne_f2.symm, Function.update_of_ne f0_ne_f2,
        Function.update_of_ne f1_ne_f2, Function.update_self,
        mk3_f0, mk3_f1, mk3_f2] at h02
      dsimp only [e0, e1] at h02
      linarith
    refine Subtype.ext <| LinearMap.ext fun w ↦ ?_
    have hw : w = w.1 • e0 + w.2 • e1 := by
      ext <;> simp [e0, e1]
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul]
    change w.1 • φ.1 e0 + w.2 • φ.1 e1 = (φ.1 e0).1 • w + (φ.1 e0).2 • ε w
    ext <;> simp [hε, hc0, hc1, mul_comm, add_comm]
  let _ : CommRing (center Θ hd) := hnd.commRingCenter hd
  have _ : Nontrivial (center Θ hd) := by
    refine ⟨εc, 0, fun h0 ↦ ?_⟩
    have h1 := congrArg Prod.snd (DFunLike.congr_fun (congrArg Subtype.val h0) e0)
    exact one_ne_zero h1
  have hnonunit (φ : center Θ hd) (hφ : ¬ IsUnit φ) : φ = (φ.1 e0).2 • εc := by
    have hc0 : (φ.1 e0).1 = 0 := by
      by_contra hne
      apply hφ
      rw [hspan φ]
      have hu : IsUnit (algebraMap ℝ (center Θ hd) (φ.1 e0).1) :=
        (IsUnit.mk0 _ hne).map (algebraMap ℝ (center Θ hd))
      have hnil : IsNilpotent ((φ.1 e0).2 • εc) :=
        ⟨2, by rw [smul_pow, hε_sq, smul_zero]⟩
      exact hnil.isUnit_add_left_of_commute hu (Commute.all _ _)
    conv_lhs => rw [hspan φ]
    rw [hc0, _root_.map_zero, zero_add]
  have hloc : IsLocalRing (center Θ hd) := by
    refine IsLocalRing.of_nonunits_add fun a b ha hb hab ↦ ?_
    rw [hnonunit a ha, hnonunit b hb, ← add_smul] at hab
    have hsq0 : (((a.1 e0).2 + (b.1 e0).2) • εc) ^ 2 = 0 := by
      rw [smul_pow, hε_sq, smul_zero]
    exact (hab.pow 2).ne_zero hsq0
  refine ⟨Θ, hnd, ?_, ?_⟩
  · have _ : IsLocalRing (center Θ hd) := hloc
    refine (hnd.isAbsolutelyIndecomposable_iff hd).mpr ⟨hloc, ⟨inferInstance, fun x _ ↦ ?_⟩⟩
    obtain ⟨φ, rfl⟩ := IsLocalRing.residue_surjective x
    refine ⟨(φ.1 e0).1, ?_⟩
    have hnil : (IsLocalRing.residue (center Θ hd) φ -
        algebraMap ℝ (IsLocalRing.ResidueField (center Θ hd)) (φ.1 e0).1) ^ 2 = 0 := by
      have hsub : φ - algebraMap ℝ (center Θ hd) (φ.1 e0).1 = (φ.1 e0).2 • εc :=
        sub_eq_iff_eq_add'.mpr (hspan φ)
      change (IsLocalRing.residue (center Θ hd) φ -
        IsLocalRing.residue (center Θ hd) (algebraMap ℝ (center Θ hd) (φ.1 e0).1)) ^ 2 = 0
      rw [← map_sub, ← map_pow, hsub, smul_pow, hε_sq, smul_zero, _root_.map_zero]
    exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hnil)).symm
  · rw [isCentral_iff_center_eq_bot]
    intro hbot
    have hmem_bot : ε ∈ (⊥ : Subalgebra ℝ (Module.End ℝ (ℝ × ℝ))) := hbot ▸ hε_mem
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hmem_bot
    have h0 : c = 0 := by
      simpa [hε, e0, Algebra.algebraMap_eq_smul_one] using
        congrArg Prod.fst (DFunLike.congr_fun hc e0)
    have h1 : (0 : ℝ) = 1 := by
      simpa [hε, e0, h0, Algebra.algebraMap_eq_smul_one] using
        congrArg Prod.snd (DFunLike.congr_fun hc e0)
    exact zero_ne_one h1

end Witnesses

end Papers.arxiv_2110_07915
