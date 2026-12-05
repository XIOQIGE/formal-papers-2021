module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dali Zangurashvili,
   "Right-cancellable protomodular algebras", arXiv:2103.00278 (v1),
   https://arxiv.org/abs/2103.00278. Original paper copyright (c) 2021 Dali Zangurashvili,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Mathlib.CategoryTheory.Category.Cat
public import Papers.arxiv_2103_00278.Defs
public import Papers.arxiv_2103_00278.RightCancellable
public import Papers.arxiv_2103_00278.PrincipalAction
public import Papers.arxiv_2103_00278.GroupStructure

import Mathlib.Algebra.Group.Ext

/-!
# Pointed Equivalence $(RC\text{-}\mathbb{V}_n)_* \cong \mathbb{Y}_n$ and Transfer Factorisation

Formalization of the pointed-algebra equivalence and group transfer factorisation from Dali
Zangurashvili, *Right-cancellable protomodular algebras* (`arXiv:2103.00278v1`):

- **Proposition 5.1 transfer factorisation**: `thetaKernelSetoid`, `gammaQuotAt`,
  `quotEquivTranslationSubgroup`, `groupAtEquivTranslationSubgroup`.
- **Proposition 5.7**: `RCVnPointedObj`, `RCVnPointedHom`, `RCVnPointedCat`, `YnObj`, `YnHom`,
  `YnCat`, `pointedToYnFunctor`, `ynToPointedFunctor`, `rcvnPointedEquivYn`, `rcvnPointedIsoYn`,
  strictness (`isStrict_ynToPointed_iff`, `isStrict_pointed_iff_bijective_sigma_rho`),
  and repaired `n = 1` group criteria (`isGroup_ynToPointed_iff`, `isGroup_ynToPointed_iff_sigma`,
  `isGroup_ynToPointed_any_unit_iff`, `isGroup_ynToPointed_of_rho_one`).
- **Proposition 3.7 via Proposition 5.7**: `isStrict_of_finite_isRightCancellable_via_prop5_7`.

## Source correspondence & errata
`arXiv:2103.00278v1`: Section 3 (Proposition 3.7), Section 5 (ll. 666–676, Proposition 5.7).
Erratum: Prop. 5.7 (ll. 797, 824) states `σ = ρ = 1_A` for `n = 1` groups in `(RC-V_1)_*`, which
requires the basepoint to match the unit `const 0` (`Y.rho 1 0 = 1`); in general `ynToPointedObj Y`
is a group with unit `const 0 = Y.rho 1 0` iff `∀ a, Y.rho (a * (Y.rho 1 0)⁻¹) 0 = a`
(equivalently `∀ a, Y.sigma (fun _ ↦ a) = a * (Y.rho 1 0)⁻¹`). See `ErrataCounterexamples.lean`
and `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2103_00278
open CategoryTheory
attribute [local simp, local grind =] ProtomodularAlgebra.alpha_self
attribute [local simp] ProtomodularAlgebra.theta_alpha
attribute [local simp, local grind =] LeftSemiloop.div_self LeftSemiloop.div_mul_cancel
attribute [local simp, local grind =] RightSemiloop.ldiv_self RightSemiloop.mul_ldiv_cancel
attribute [local instance] RCVnObj.inst
attribute [local instance] PrincipalActionQuadObj.group PrincipalActionQuadObj.mulAction
universe u

/-! ### 1. Proposition 5.1 Transfer Factorisation (`gammaQuotAt`) -/
namespace ProtomodularAlgebra

/-- Kernel equivalence relation on `Fin n → A` determined by `thetaPerm h` (Lemma 4.1). -/
noncomputable def thetaKernelSetoid (n : ℕ) (A : Type*) [ProtomodularAlgebra n A]
    (h : IsRightCancellable n A) : Setoid (Fin n → A) := Setoid.ker (thetaPerm h)

section Prop51Factorisation
variable {n : ℕ} {A : Type*} [ProtomodularAlgebra n A]

/-- Definitional unfolding of `thetaKernelSetoid` relation. -/
theorem thetaKernelSetoid_rel_iff (h : IsRightCancellable n A) (a c : Fin n → A) :
    (thetaKernelSetoid n A h).r a c ↔ thetaPerm h a = thetaPerm h c := by rfl

/-- Kernel equivalence of `thetaPerm h` coincides with kernel equivalence of `theta · u`. -/
theorem thetaKernelSetoid_rel_at_iff (h : IsRightCancellable n A) (u : A) (a c : Fin n → A) :
    (thetaKernelSetoid n A h).r a c ↔ theta a u = theta c u :=
  ⟨fun hac ↦ by simpa only [thetaPerm_apply] using congrArg (fun σ : Equiv.Perm A ↦ σ u) hac,
   fun hu ↦ Equiv.Perm.ext fun z ↦ by simpa only [thetaPerm_apply] using eq_of_theta_eq_at h hu z⟩

/-- First bijection `γ_u : A ≃ (Fin n → A) / ∼` sending `a` to `[fun i ↦ alpha i a u]`. -/
noncomputable def gammaQuotAt (h : IsRightCancellable n A) (u : A) :
    A ≃ Quotient (thetaKernelSetoid n A h) where
  toFun a := Quotient.mk (thetaKernelSetoid n A h) (fun i ↦ alpha i a u)
  invFun := Quotient.lift (fun x ↦ theta x u)
    (fun _ _ hxy ↦ (thetaKernelSetoid_rel_at_iff h u _ _).mp hxy)
  left_inv a := theta_alpha a u
  right_inv q := Quotient.inductionOn q fun x ↦
    Quotient.sound ((thetaKernelSetoid_rel_at_iff h u _ x).mpr (theta_alpha (theta x u) u))

/-- Evaluation of `gammaQuotAt h u`. -/
@[simp] theorem gammaQuotAt_apply (h : IsRightCancellable n A) (u a : A) :
    gammaQuotAt h u a = Quotient.mk (thetaKernelSetoid n A h) (fun i ↦ alpha i a u) := by rfl

/-- Evaluation of `(gammaQuotAt h u).symm` on a quotient class. -/
@[simp] theorem gammaQuotAt_symm_mk (h : IsRightCancellable n A) (u : A) (x : Fin n → A) :
    (gammaQuotAt h u).symm (Quotient.mk (thetaKernelSetoid n A h) x) = theta x u := by rfl

/-- Second bijection `(Fin n → A) / ∼ ≃ translationSubgroup n A h` induced by `thetaBarHom`. -/
noncomputable def quotEquivTranslationSubgroup (h : IsRightCancellable n A) :
    Quotient (thetaKernelSetoid n A h) ≃ translationSubgroup n A h where
  toFun := Quotient.lift (thetaBarHom h) fun _ _ hxy ↦ Subtype.ext <| by
    simpa only [thetaBarHom_coe] using (thetaKernelSetoid_rel_iff h _ _).mp hxy
  invFun g := Quotient.mk (thetaKernelSetoid n A h) (Classical.choose (thetaBarHom_surjective h g))
  left_inv q := Quotient.inductionOn q fun x ↦ by
    change Quotient.mk (thetaKernelSetoid n A h)
      (Classical.choose (thetaBarHom_surjective h (thetaBarHom h x))) = _
    refine Quotient.sound ((thetaKernelSetoid_rel_iff h _ _).mpr ?_)
    simpa only [thetaBarHom_coe] using congrArg Subtype.val
      (Classical.choose_spec (thetaBarHom_surjective h (thetaBarHom h x)))
  right_inv g := Classical.choose_spec (thetaBarHom_surjective h g)

/-- Evaluation of `quotEquivTranslationSubgroup h` on a quotient class. -/
@[simp] theorem quotEquivTranslationSubgroup_mk (h : IsRightCancellable n A) (x : Fin n → A) :
    quotEquivTranslationSubgroup h (Quotient.mk (thetaKernelSetoid n A h) x) =
      thetaBarHom h x := by rfl

/-- Proposition 5.1 transfer isomorphism `groupAt h u ≃* translationSubgroup n A h`, factoring
through `gammaQuotAt h u` and `quotEquivTranslationSubgroup h`. -/
noncomputable def groupAtEquivTranslationSubgroup (h : IsRightCancellable n A) (u : A) :
    @MulEquiv A (translationSubgroup n A h) (groupAt h u).toMul _ := by
  let _ : Group A := groupAt h u
  exact
    { toEquiv := (gammaQuotAt h u).trans (quotEquivTranslationSubgroup h)
      map_mul' := fun a b ↦ Subtype.ext (Equiv.Perm.ext fun z ↦ by
        change ((quotEquivTranslationSubgroup h (gammaQuotAt h u (a * b)) : Equiv.Perm A) z) =
          ((quotEquivTranslationSubgroup h (gammaQuotAt h u a) *
            quotEquivTranslationSubgroup h (gammaQuotAt h u b) : Equiv.Perm A) z)
        simp only [gammaQuotAt_apply, quotEquivTranslationSubgroup_mk, Equiv.Perm.coe_mul,
          Function.comp_apply, thetaBarHom_coe, thetaPerm_apply]
        rw [← groupOpAt_apply, ← groupOpAt_apply, ← groupOpAt_apply, ← groupAt_mul h u,
          ← groupAt_mul h u, ← groupAt_mul h u]
        exact mul_assoc a b z) }

/-- Underlying bijection of `groupAtEquivTranslationSubgroup` factors through `gammaQuotAt`. -/
theorem groupAtEquivTranslationSubgroup_toEquiv (h : IsRightCancellable n A) (u : A) :
    @MulEquiv.toEquiv A (translationSubgroup n A h) (groupAt h u).toMul _
      (groupAtEquivTranslationSubgroup h u) =
      (gammaQuotAt h u).trans (quotEquivTranslationSubgroup h) := by rfl

/-- Evaluation of `groupAtEquivTranslationSubgroup h u` at `a : A`. -/
@[simp] theorem groupAtEquivTranslationSubgroup_apply (h : IsRightCancellable n A) (u a : A) :
    groupAtEquivTranslationSubgroup h u a = thetaBarHom h (fun i ↦ alpha i a u) := by
  let _ : Group A := groupAt h u
  change quotEquivTranslationSubgroup h (gammaQuotAt h u a) = _
  rw [gammaQuotAt_apply, quotEquivTranslationSubgroup_mk]

end Prop51Factorisation
end ProtomodularAlgebra

/-! ### 2. Proposition 5.7 (`RCVnPointedCat` and `YnCat`) and Proposition 3.7 -/
section Prop57
open ProtomodularAlgebra hiding ext

/-- Object of `RCVnPointedCat.{u} n`: a right-cancellable `V_n`-algebra with basepoint `u`. -/
structure RCVnPointedObj (n : ℕ) : Type (u + 1) where
  /-- Carrier type. -/ A : Type u
  /-- Protomodular algebra structure. -/ inst : ProtomodularAlgebra n A
  /-- Right-cancellability witness. -/ isRightCancellable : IsRightCancellable n A
  /-- Distinguished basepoint `u : A`. -/ base : A
attribute [local instance] RCVnPointedObj.inst

/-- Coercion from `RCVnPointedObj n` to its carrier type `A`. -/
instance instCoeSortRCVnPointedObj (n : ℕ) : CoeSort (RCVnPointedObj.{u} n) (Type u) :=
  ⟨RCVnPointedObj.A⟩

/-- Morphism in `RCVnPointedCat.{u} n`: a `ProtomodularHom` preserving the basepoint. -/
@[ext] structure RCVnPointedHom {n : ℕ} (X Y : RCVnPointedObj.{u} n) : Type u where
  /-- Underlying `ProtomodularHom`. -/ toHom : ProtomodularHom n X.A Y.A
  /-- Basepoint preservation. -/ map_base' : toHom X.base = Y.base

namespace RCVnPointedHom
variable {n : ℕ} {X Y : RCVnPointedObj.{u} n}

/-- `FunLike` instance for `RCVnPointedHom`. -/
instance instFunLike : FunLike (RCVnPointedHom X Y) X.A Y.A where
  coe f := f.toHom
  coe_injective f g h := by cases f; cases g; congr 1; exact ProtomodularHom.ext (congrFun h)

/-- Coercion of `RCVnPointedHom` agrees with `toHom`. -/
@[simp] theorem toHom_apply (f : RCVnPointedHom X Y) (x : X.A) : f.toHom x = f x := rfl

/-- Basepoint preservation for `RCVnPointedHom`. -/
@[simp] theorem map_base (f : RCVnPointedHom X Y) : f X.base = Y.base := f.map_base'

end RCVnPointedHom

/-- Category `(RC-V_n)_*` of pointed right-cancellable `n`-protomodular algebras. -/
abbrev RCVnPointedCat (n : ℕ) : Type (u + 1) := RCVnPointedObj.{u} n

/-- Category instance on `RCVnPointedCat.{u} n`. -/
instance instCategoryRCVnPointedCat (n : ℕ) : Category.{u, u + 1} (RCVnPointedCat.{u} n) where
  Hom X Y := RCVnPointedHom X Y; id X := ⟨ProtomodularHom.id n X.A, rfl⟩
  comp f g := ⟨g.toHom.comp f.toHom, by simp [f.map_base, g.map_base]⟩
  id_comp _ := RCVnPointedHom.ext (ProtomodularHom.ext fun _ ↦ rfl)
  comp_id _ := RCVnPointedHom.ext (ProtomodularHom.ext fun _ ↦ rfl)
  assoc _ _ _ := RCVnPointedHom.ext (ProtomodularHom.ext fun _ ↦ rfl)

/-- Object of `YnCat.{u} n`: a group `A` with maps `σ : A^n → A`, `ρ : A → A^n`, `σ ∘ ρ = id`. -/
structure YnObj (n : ℕ) : Type (u + 1) where
  /-- Carrier group type. -/ A : Type u
  /-- Group instance on `A`. -/ group : Group A
  /-- Map `σ : A^n → A`. -/ sigma : (Fin n → A) → A
  /-- Map `ρ : A → A^n`. -/ rho : A → Fin n → A
  /-- Section axiom `σ (ρ a) = a`. -/ sigma_rho : ∀ a : A, sigma (rho a) = a
attribute [local instance] YnObj.group

/-- Coercion from `YnObj n` to its carrier type `A`. -/
instance instCoeSortYnObj (n : ℕ) : CoeSort (YnObj.{u} n) (Type u) := ⟨YnObj.A⟩

/-- Morphism in `YnCat.{u} n`: a group homomorphism commuting with `σ` and `ρ`. -/
@[ext] structure YnHom {n : ℕ} (X Y : YnObj.{u} n) : Type u where
  /-- Underlying group homomorphism. -/ toMonoidHom : X.A →* Y.A
  /-- Equivariance wrt `sigma`. -/
  map_sigma' : ∀ a : Fin n → X.A, toMonoidHom (X.sigma a) = Y.sigma (toMonoidHom ∘ a)
  /-- Equivariance wrt `rho`. -/
  map_rho' : ∀ a : X.A, toMonoidHom ∘ X.rho a = Y.rho (toMonoidHom a)

namespace YnHom
variable {n : ℕ} {X Y : YnObj.{u} n}

/-- `FunLike` instance for `YnHom`. -/
instance instFunLike : FunLike (YnHom X Y) X.A Y.A where
  coe f := f.toMonoidHom
  coe_injective f g h := by cases f; cases g; congr 1; exact MonoidHom.ext (congrFun h)

/-- Coercion of `YnHom` agrees with `toMonoidHom`. -/
@[simp] theorem toMonoidHom_apply (f : YnHom X Y) (x : X.A) : f.toMonoidHom x = f x := rfl

/-- Commutation of `YnHom` with `sigma`. -/
@[simp] theorem map_sigma (f : YnHom X Y) (a : Fin n → X.A) :
    f (X.sigma a) = Y.sigma (f ∘ a) := f.map_sigma' a

/-- Commutation of `YnHom` with `rho`. -/
@[simp] theorem map_rho (f : YnHom X Y) (a : X.A) : f ∘ X.rho a = Y.rho (f a) := f.map_rho' a

end YnHom

/-- Category `Y_n` of triples `(A, σ, ρ)` in universe `u`. -/
abbrev YnCat (n : ℕ) : Type (u + 1) := YnObj.{u} n

/-- Category instance on `YnCat.{u} n`. -/
instance instCategoryYnCat (n : ℕ) : Category.{u, u + 1} (YnCat.{u} n) where
  Hom X Y := YnHom X Y; id X := ⟨MonoidHom.id X.A, fun _ ↦ rfl, fun _ ↦ rfl⟩
  comp {X _ _} f g := ⟨g.toMonoidHom.comp f.toMonoidHom,
    fun a ↦ by change g (f (X.sigma a)) = _; rw [f.map_sigma, g.map_sigma]; rfl,
    fun a ↦ funext fun i ↦ (congrArg g (congrFun (f.map_rho a) i)).trans
      (congrFun (g.map_rho (f a)) i)⟩
  id_comp _ := YnHom.ext (MonoidHom.ext fun _ ↦ rfl)
  comp_id _ := YnHom.ext (MonoidHom.ext fun _ ↦ rfl)
  assoc _ _ _ := YnHom.ext (MonoidHom.ext fun _ ↦ rfl)

/-- Object map of `P : RCVnPointedCat.{u} n ⥤ YnCat.{u} n`. -/
@[expose] def pointedToYnObj {n : ℕ} (X : RCVnPointedCat.{u} n) : YnCat.{u} n where
  A := X.A; group := groupAt X.isRightCancellable X.base
  sigma a := theta a X.base; rho a i := alpha i a X.base; sigma_rho a := theta_alpha a X.base

private def pointedToYnHom {n : ℕ} {X Y : RCVnPointedObj.{u} n} (f : RCVnPointedHom X Y) :
    YnHom (pointedToYnObj X) (pointedToYnObj Y) :=
  let g : (pointedToYnObj X).A →* (pointedToYnObj Y).A :=
    @MonoidHom.mk X.A Y.A
      (groupAt X.isRightCancellable X.base).toMulOneClass.toMulOne
      (groupAt Y.isRightCancellable Y.base).toMulOneClass.toMulOne
      (@OneHom.mk X.A Y.A
        (groupAt X.isRightCancellable X.base).toOne
        (groupAt Y.isRightCancellable Y.base).toOne f.toHom (by
          change f.toHom (@One.one X.A (groupAt X.isRightCancellable X.base).toOne) =
            @One.one Y.A (groupAt Y.isRightCancellable Y.base).toOne
          rw [@groupAt_one n X.A X.inst X.isRightCancellable X.base,
            @groupAt_one n Y.A Y.inst Y.isRightCancellable Y.base,
            RCVnPointedHom.toHom_apply, f.map_base]))
      (fun a b ↦ by
        rw [@groupAt_mul n X.A X.inst X.isRightCancellable X.base, groupOpAt_apply,
          @groupAt_mul n Y.A Y.inst Y.isRightCancellable Y.base, groupOpAt_apply]
        change f.toHom (theta (fun i ↦ alpha i a X.base) b) =
          theta (fun i ↦ alpha i (f.toHom a) Y.base) (f.toHom b)
        rw [f.toHom.map_theta]
        congr 1; funext i
        rw [Function.comp_apply, f.toHom.map_alpha, RCVnPointedHom.toHom_apply f X.base,
          f.map_base])
  ⟨g, fun (a : Fin n → X.A) ↦ by
      change f.toHom (theta a X.base) = theta (⇑f.toHom ∘ a) Y.base
      rw [f.toHom.map_theta, RCVnPointedHom.toHom_apply f X.base, f.map_base],
    fun (a : X.A) ↦ funext fun i ↦ by
      change f.toHom (alpha i a X.base) = alpha i (f.toHom a) Y.base
      rw [f.toHom.map_alpha, RCVnPointedHom.toHom_apply f X.base, f.map_base]⟩

/-- Functor `P : RCVnPointedCat.{u} n ⥤ YnCat.{u} n`. -/
def pointedToYnFunctor (n : ℕ) : RCVnPointedCat.{u} n ⥤ YnCat.{u} n where
  obj := pointedToYnObj; map f := pointedToYnHom f
  map_id _ := YnHom.ext (MonoidHom.ext fun _ ↦ rfl)
  map_comp _ _ := YnHom.ext (MonoidHom.ext fun _ ↦ rfl)

/-- Protomodular algebra structure on `Y.A` associated to `Y : YnObj n`. -/
@[instance_reducible] def ynToPointedProtomodularAlgebra {n : ℕ} (Y : YnObj.{u} n) :
    ProtomodularAlgebra n Y.A where
  theta a b := Y.sigma a * b; alpha i a b := Y.rho (a * b⁻¹) i; const i := Y.rho 1 i
  alpha_self _ a := by rw [mul_inv_cancel]
  theta_alpha a b := by
    change Y.sigma (Y.rho (a * b⁻¹)) * b = a; rw [Y.sigma_rho, inv_mul_cancel_right]

/-- Evaluation of `theta` in `ynToPointedProtomodularAlgebra`. -/
@[simp] theorem ynToPointedProtomodularAlgebra_theta {n : ℕ} (Y : YnObj.{u} n)
    (a : Fin n → Y.A) (b : Y.A) : (ynToPointedProtomodularAlgebra Y).theta a b = Y.sigma a * b :=
  by rfl

/-- Evaluation of `alpha` in `ynToPointedProtomodularAlgebra`. -/
@[simp] theorem ynToPointedProtomodularAlgebra_alpha {n : ℕ} (Y : YnObj.{u} n)
    (i : Fin n) (a b : Y.A) : (ynToPointedProtomodularAlgebra Y).alpha i a b = Y.rho (a * b⁻¹) i :=
  by rfl

/-- Evaluation of `const` in `ynToPointedProtomodularAlgebra`. -/
@[simp] theorem ynToPointedProtomodularAlgebra_const {n : ℕ} (Y : YnObj.{u} n) (i : Fin n) :
    (ynToPointedProtomodularAlgebra Y).const i = Y.rho 1 i := by rfl

/-- `ynToPointedProtomodularAlgebra Y` is right-cancellable. -/
theorem ynToPointed_isRightCancellable {n : ℕ} (Y : YnObj.{u} n) :
    @IsRightCancellable n Y.A (ynToPointedProtomodularAlgebra Y) := by
  let _ := ynToPointedProtomodularAlgebra Y; rw [isRightCancellable_iff]; intro _ _ _ _ _
  simp only [ynToPointedProtomodularAlgebra_alpha, ynToPointedProtomodularAlgebra_theta,
    mul_inv_rev, mul_assoc, mul_inv_cancel_left]

/-- Object map of `Q : YnCat.{u} n ⥤ RCVnPointedCat.{u} n`. -/
@[expose] def ynToPointedObj {n : ℕ} (Y : YnCat.{u} n) : RCVnPointedCat.{u} n where
  A := Y.A; inst := ynToPointedProtomodularAlgebra Y
  isRightCancellable := ynToPointed_isRightCancellable Y; base := 1

private def ynToPointedHom {n : ℕ} {X Y : YnObj.{u} n} (f : YnHom X Y) :
    RCVnPointedHom (ynToPointedObj X) (ynToPointedObj Y) :=
  ⟨@ProtomodularHom.mk n X.A Y.A (ynToPointedProtomodularAlgebra X)
      (ynToPointedProtomodularAlgebra Y) f.toMonoidHom
      (fun a b ↦ by
        change f (X.sigma a * b) = Y.sigma (⇑f ∘ a) * f b
        rw [← YnHom.toMonoidHom_apply f, f.toMonoidHom.map_mul, YnHom.toMonoidHom_apply,
          f.map_sigma]; rfl)
      (fun i a b ↦ by
        change f (X.rho (a * b⁻¹) i) = Y.rho (f a * (f b)⁻¹) i
        have hr := congrFun (f.map_rho (a * b⁻¹)) i
        dsimp only [Function.comp_apply] at hr
        rw [hr, ← YnHom.toMonoidHom_apply f, f.toMonoidHom.map_mul, f.toMonoidHom.map_inv]
        simp only [YnHom.toMonoidHom_apply])
      (fun i ↦ by
        change f (X.rho 1 i) = Y.rho 1 i
        have hr := congrFun (f.map_rho 1) i; dsimp only [Function.comp_apply] at hr
        rw [hr, ← YnHom.toMonoidHom_apply f, f.toMonoidHom.map_one]),
    f.toMonoidHom.map_one⟩

/-- Functor `Q : YnCat.{u} n ⥤ RCVnPointedCat.{u} n`. -/
def ynToPointedFunctor (n : ℕ) : YnCat.{u} n ⥤ RCVnPointedCat.{u} n where
  obj := ynToPointedObj; map f := ynToPointedHom f
  map_id _ := RCVnPointedHom.ext (ProtomodularHom.ext fun _ ↦ rfl)
  map_comp _ _ := RCVnPointedHom.ext (ProtomodularHom.ext fun _ ↦ rfl)

private theorem ynToPointed_pointedToYn_inst {n : ℕ} (X : RCVnPointedObj.{u} n) :
    ynToPointedProtomodularAlgebra (pointedToYnObj X) = X.inst := by
  let _ : ProtomodularAlgebra n X.A := X.inst
  refine @ProtomodularAlgebra.ext n X.A _ X.inst ?_ ?_ ?_
  · funext a b
    change @HMul.hMul X.A X.A X.A (@instHMul X.A (groupAt X.isRightCancellable X.base).toMul)
      (X.inst.theta a X.base) b = X.inst.theta a b
    rw [groupAt_mul, groupOpAt_apply]
    exact eq_of_theta_eq_at X.isRightCancellable (@theta_alpha n X.A X.inst _ X.base) b
  · funext i a b; let _ : Group X.A := groupAt X.isRightCancellable X.base
    change X.inst.alpha i (a * b⁻¹) X.base = X.inst.alpha i a b
    rw [← div_eq_mul_inv, @groupAt_div n X.A X.inst X.isRightCancellable X.base a b]
    exact @alpha_divAt_base n X.A X.inst X.isRightCancellable i a b X.base
  · funext i
    change X.inst.alpha i (@One.one X.A (groupAt X.isRightCancellable X.base).toOne) X.base =
      X.inst.const i
    rw [@groupAt_one n X.A X.inst X.isRightCancellable X.base, @alpha_self n X.A X.inst i X.base]

/-- Strict object identity `Q (P X) = X` for Proposition 5.7. -/
theorem ynToPointed_pointedToYn_obj {n : ℕ} (X : RCVnPointedObj.{u} n) :
    ynToPointedObj (pointedToYnObj X) = X := by
  have hi := ynToPointed_pointedToYn_inst X
  have hb : (ynToPointedObj (pointedToYnObj X)).base = X.base :=
    @groupAt_one n X.A X.inst X.isRightCancellable X.base
  cases X; change RCVnPointedObj.mk _ _ _ _ = _; congr 1

private theorem pointedToYn_ynToPointed_group {n : ℕ} (Y : YnObj.{u} n) :
    (pointedToYnObj (ynToPointedObj Y)).group = Y.group := by
  refine Group.ext (funext fun (a : Y.A) ↦ funext fun (b : Y.A) ↦ ?_)
  change @HMul.hMul Y.A Y.A Y.A (@instHMul Y.A (@groupAt n Y.A (ynToPointedProtomodularAlgebra Y)
    (ynToPointed_isRightCancellable Y) (1 : Y.A)).toMul) a b =
    @HMul.hMul Y.A Y.A Y.A (@instHMul Y.A Y.group.toMul) a b
  rw [@groupAt_mul n Y.A (ynToPointedProtomodularAlgebra Y) (ynToPointed_isRightCancellable Y)
    (1 : Y.A) a b, @groupOpAt_apply n Y.A (ynToPointedProtomodularAlgebra Y) (1 : Y.A) a b]
  change Y.sigma (fun i ↦ Y.rho (a * (1 : Y.A)⁻¹) i) * b = a * b
  simp only [inv_one, mul_one, Y.sigma_rho]

/-- Strict object identity `P (Q Y) = Y` for Proposition 5.7. -/
theorem pointedToYn_ynToPointed_obj {n : ℕ} (Y : YnObj.{u} n) :
    pointedToYnObj (ynToPointedObj Y) = Y := by
  have hg := pointedToYn_ynToPointed_group Y
  have hs : (pointedToYnObj (ynToPointedObj Y)).sigma = Y.sigma :=
    funext fun (a : Fin n → Y.A) ↦ @mul_one Y.A Y.group.toMulOneClass (Y.sigma a)
  have hr : (pointedToYnObj (ynToPointedObj Y)).rho = Y.rho :=
    funext fun (a : Y.A) ↦ funext fun i ↦
      show Y.rho (a * (1 : Y.A)⁻¹) i = Y.rho a i by rw [inv_one, mul_one]
  cases Y; change YnObj.mk _ _ _ _ _ = _; congr 1

private def pointedUnitApp {n : ℕ} (X : RCVnPointedCat.{u} n) :
    X ≅ ynToPointedObj (pointedToYnObj X) :=
  have h := ynToPointed_pointedToYn_inst X
  have hb : X.base = (ynToPointedObj (pointedToYnObj X)).base :=
    (@groupAt_one n X.A X.inst X.isRightCancellable X.base).symm
  { hom := ⟨@ProtomodularHom.mk n X.A (ynToPointedObj (pointedToYnObj X)).A X.inst
        (ynToPointedProtomodularAlgebra (pointedToYnObj X)) id
        (fun a b ↦ (congrArg (fun I ↦ I.theta a b) h).symm)
        (fun i a b ↦ (congrArg (fun I ↦ I.alpha i a b) h).symm)
        (fun i ↦ (congrArg (fun I ↦ I.const i) h).symm), hb⟩
    inv := ⟨@ProtomodularHom.mk n (ynToPointedObj (pointedToYnObj X)).A X.A
        (ynToPointedProtomodularAlgebra (pointedToYnObj X)) X.inst id
        (fun a b ↦ congrArg (fun I ↦ I.theta a b) h)
        (fun i a b ↦ congrArg (fun I ↦ I.alpha i a b) h)
        (fun i ↦ congrArg (fun I ↦ I.const i) h), hb.symm⟩
    hom_inv_id := RCVnPointedHom.ext (ProtomodularHom.ext fun _ ↦ rfl)
    inv_hom_id := RCVnPointedHom.ext (ProtomodularHom.ext fun _ ↦ rfl) }

private def ynCounitApp {n : ℕ} (Y : YnCat.{u} n) : pointedToYnObj (ynToPointedObj Y) ≅ Y :=
  have hg := pointedToYn_ynToPointed_group Y
  let fHom : (pointedToYnObj (ynToPointedObj Y)).A →* Y.A :=
    { toFun := id
      map_one' := @groupAt_one n Y.A (ynToPointedProtomodularAlgebra Y)
        (ynToPointed_isRightCancellable Y) (1 : Y.A)
      map_mul' := fun (a b : Y.A) ↦ by
        change @HMul.hMul Y.A Y.A Y.A
            (@instHMul Y.A (pointedToYnObj (ynToPointedObj Y)).group.toMul) a b = a * b
        rw [hg] }
  let gHom : Y.A →* (pointedToYnObj (ynToPointedObj Y)).A :=
    { toFun := id
      map_one' := (@groupAt_one n Y.A (ynToPointedProtomodularAlgebra Y)
        (ynToPointed_isRightCancellable Y) (1 : Y.A)).symm
      map_mul' := fun (a b : Y.A) ↦ by
        change a * b = @HMul.hMul Y.A Y.A Y.A
            (@instHMul Y.A (pointedToYnObj (ynToPointedObj Y)).group.toMul) a b
        rw [hg] }
  { hom := ⟨fHom, fun (a : Fin n → Y.A) ↦ @mul_one Y.A Y.group.toMulOneClass (Y.sigma a),
      fun (a : Y.A) ↦ funext fun i ↦
        show Y.rho (a * (1 : Y.A)⁻¹) i = Y.rho a i by rw [inv_one, mul_one]⟩
    inv := ⟨gHom, fun (a : Fin n → Y.A) ↦ (@mul_one Y.A Y.group.toMulOneClass (Y.sigma a)).symm,
      fun (a : Y.A) ↦ funext fun i ↦
        show Y.rho a i = Y.rho (a * (1 : Y.A)⁻¹) i by rw [inv_one, mul_one]⟩
    hom_inv_id := YnHom.ext (MonoidHom.ext fun _ ↦ rfl)
    inv_hom_id := YnHom.ext (MonoidHom.ext fun _ ↦ rfl) }

/-- **Proposition 5.7 (equivalence)**: Category equivalence `RCVnPointedCat.{u} n ≌ YnCat.{u} n`. -/
def rcvnPointedEquivYn (n : ℕ) : RCVnPointedCat.{u} n ≌ YnCat.{u} n :=
  CategoryTheory.Equivalence.mk (pointedToYnFunctor n) (ynToPointedFunctor n)
    (NatIso.ofComponents pointedUnitApp
      fun _ ↦ RCVnPointedHom.ext (ProtomodularHom.ext fun _ ↦ rfl))
    (NatIso.ofComponents ynCounitApp fun _ ↦ YnHom.ext (MonoidHom.ext fun _ ↦ rfl))

private theorem eqToHom_pointed_of_heq {n : ℕ} {X₁ X₂ : RCVnPointedCat.{u} n} (h : X₁ = X₂)
    {x : X₁.A} {y : X₂.A} (hxy : HEq y x) :
    y = (eqToHom h : RCVnPointedHom X₁ X₂).toHom x := by subst h; exact eq_of_heq hxy

private theorem eqToHom_yn_of_heq {n : ℕ} {Y₁ Y₂ : YnCat.{u} n} (h : Y₁ = Y₂)
    {x : Y₁.A} {y : Y₂.A} (hxy : HEq y x) :
    y = (eqToHom h : YnHom Y₁ Y₂).toMonoidHom x := by subst h; exact eq_of_heq hxy

/-- **Proposition 5.7 (category isomorphism)**: Strict isomorphism
`Cat.of (RCVnPointedCat.{u} n) ≅ Cat.of (YnCat.{u} n)`. -/
def rcvnPointedIsoYn (n : ℕ) :
    CategoryTheory.Cat.of (RCVnPointedCat.{u} n) ≅ CategoryTheory.Cat.of (YnCat.{u} n) :=
  CategoryTheory.Cat.isoOfEquiv (rcvnPointedEquivYn n)
    (fun X : RCVnPointedCat.{u} n ↦ ynToPointed_pointedToYn_obj X)
    (fun Y : YnCat.{u} n ↦ pointedToYn_ynToPointed_obj Y)
    (fun _ ↦ RCVnPointedHom.ext (ProtomodularHom.ext fun _ ↦ eqToHom_pointed_of_heq _ HEq.rfl))
    (fun _ ↦ YnHom.ext (MonoidHom.ext fun _ ↦ eqToHom_yn_of_heq _ HEq.rfl))

/-- Strictness criterion on `ynToPointedObj Y`: `IsStrict n` holds iff `ρ (σ a) = a`. -/
theorem isStrict_ynToPointed_iff_leftInverse {n : ℕ} (Y : YnObj.{u} n) :
    IsStrict n (ynToPointedObj Y) ↔ ∀ a : Fin n → Y.A, Y.rho (Y.sigma a) = a := by
  change @IsStrict n Y.A (ynToPointedProtomodularAlgebra Y) ↔ _
  let _ := ynToPointedProtomodularAlgebra Y; rw [isStrict_iff]
  refine ⟨fun hs a ↦ funext fun i ↦ ?_, fun hinv i a b ↦ ?_⟩
  · simpa only [ynToPointedProtomodularAlgebra_alpha, ynToPointedProtomodularAlgebra_theta,
      mul_one, inv_one] using hs i a 1
  · change Y.rho ((Y.sigma a * b) * b⁻¹) i = a i; rw [mul_inv_cancel_right, hinv a]

/-- **Proposition 5.7 (strictness)**: `ynToPointedObj Y` is strict iff `Y.sigma` and `Y.rho` are
bijective. -/
theorem isStrict_ynToPointed_iff {n : ℕ} (Y : YnObj.{u} n) :
    IsStrict n (ynToPointedObj Y) ↔ Function.Bijective Y.sigma ∧ Function.Bijective Y.rho := by
  rw [isStrict_ynToPointed_iff_leftInverse]
  exact ⟨fun h ↦
    ⟨⟨fun a₁ a₂ e ↦ by rw [← h a₁, ← h a₂, e], fun g ↦ ⟨Y.rho g, Y.sigma_rho g⟩⟩,
     ⟨fun g₁ g₂ e ↦ by rw [← Y.sigma_rho g₁, ← Y.sigma_rho g₂, e], fun a ↦ ⟨Y.sigma a, h a⟩⟩⟩,
    fun ⟨hs, _⟩ a ↦ hs.1 (Y.sigma_rho (Y.sigma a))⟩

/-- **Proposition 5.7 (`RCVnPointedCat` strictness)**: `X` is strict iff `P X` has bijective
`sigma` and `rho`. -/
theorem isStrict_pointed_iff_bijective_sigma_rho {n : ℕ} (X : RCVnPointedObj.{u} n) :
    IsStrict n X.A ↔
      Function.Bijective (pointedToYnObj X).sigma ∧ Function.Bijective (pointedToYnObj X).rho :=
  (congrArg (fun Z : RCVnPointedObj.{u} n ↦ IsStrict n Z.A)
    (ynToPointed_pointedToYn_obj X)).symm.to_iff.trans
    (isStrict_ynToPointed_iff (pointedToYnObj X))

/-- **Proposition 5.7 (repaired `n = 1` group characterization, `rho` form)**:
`ynToPointedObj Y` is a group with unit `const 0 = Y.rho 1 0` iff
`∀ a, Y.rho (a * (Y.rho 1 0)⁻¹) 0 = a`. -/
theorem isGroup_ynToPointed_iff (Y : YnObj.{u} 1) :
    (∃ inst : Group Y.A,
      (∀ a b : Y.A, (ynToPointedObj Y).inst.theta (fun _ ↦ a) b = @Mul.mul Y.A inst.toMul a b) ∧
      (ynToPointedObj Y).inst.const 0 = @One.one Y.A inst.toOne) ↔
      ∀ a : Y.A, Y.rho (a * (Y.rho 1 0)⁻¹) 0 = a := by
  have htfae := (@lemma3_5_tfae Y.A (ynToPointedProtomodularAlgebra Y)).out 2 3
  exact ⟨fun h ↦ (htfae.mpr h).2, fun h ↦ htfae.mp ⟨ynToPointed_isRightCancellable Y, h⟩⟩

/-- **Proposition 5.7 (repaired `n = 1` group characterization, `sigma` form)**:
`ynToPointedObj Y` is a group iff `∀ a, Y.sigma (fun _ ↦ a) = a * (Y.rho 1 0)⁻¹`. -/
theorem isGroup_ynToPointed_iff_sigma (Y : YnObj.{u} 1) :
    (∃ inst : Group Y.A,
      (∀ a b : Y.A, (ynToPointedObj Y).inst.theta (fun _ ↦ a) b = @Mul.mul Y.A inst.toMul a b) ∧
      (ynToPointedObj Y).inst.const 0 = @One.one Y.A inst.toOne) ↔
      ∀ a : Y.A, Y.sigma (fun _ ↦ a) = a * (Y.rho 1 0)⁻¹ := by
  have htfae := (@lemma3_5_tfae Y.A (ynToPointedProtomodularAlgebra Y)).out 1 3
  refine htfae.symm.trans ⟨fun ⟨_, h⟩ a ↦ eq_mul_inv_of_mul_eq (h a),
    fun h ↦ ⟨ynToPointed_isRightCancellable Y, fun a ↦ ?_⟩⟩
  change Y.sigma (fun _ ↦ a) * Y.rho 1 0 = a; rw [h a, inv_mul_cancel_right]

/-- Any group structure on `Y.A` matching `theta` automatically has `1 = Y.rho 1 0`. -/
theorem isGroup_ynToPointed_any_unit_iff (Y : YnObj.{u} 1) :
    (∃ inst : Group Y.A, ∀ a b : Y.A,
      (ynToPointedObj Y).inst.theta (fun _ ↦ a) b = @Mul.mul Y.A inst.toMul a b) ↔
      ∀ a : Y.A, Y.rho (a * (Y.rho 1 0)⁻¹) 0 = a := by
  refine ⟨fun ⟨inst, hmul⟩ ↦ (isGroup_ynToPointed_iff Y).mp ⟨inst, hmul, ?_⟩, fun h ↦
    let ⟨inst, hmul, _⟩ := (isGroup_ynToPointed_iff Y).mpr h; ⟨inst, hmul⟩⟩
  let _ : Group Y.A := inst
  exact ((@mul_one Y.A _ ((ynToPointedObj Y).inst.const 0)).symm.trans (hmul _ 1).symm).trans
    ((congrArg (fun u ↦ (ynToPointedProtomodularAlgebra Y).theta u (1 : Y.A))
      (funext fun i ↦ congrArg _ (Subsingleton.elim 0 i))).trans
      (@theta_const 1 _ (ynToPointedProtomodularAlgebra Y) 1))

/-- **Proposition 5.7 (pointed-at-unit `n = 1` group characterization)**:
When `Y.rho 1 0 = 1`, `ynToPointedObj Y` is a group iff `∀ a, Y.sigma (fun _ ↦ a) = a` and
`∀ a, Y.rho a 0 = a`. -/
theorem isGroup_ynToPointed_of_rho_one (Y : YnObj.{u} 1) (h1 : Y.rho 1 0 = 1) :
    (∃ inst : Group Y.A,
      (∀ a b : Y.A, (ynToPointedObj Y).inst.theta (fun _ ↦ a) b = @Mul.mul Y.A inst.toMul a b) ∧
      (ynToPointedObj Y).inst.const 0 = @One.one Y.A inst.toOne) ↔
      (∀ a : Y.A, Y.sigma (fun _ ↦ a) = a) ∧ (∀ a : Y.A, Y.rho a 0 = a) := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨_, hr⟩ ↦ (isGroup_ynToPointed_iff Y).mpr fun a ↦ ?_⟩
  · simpa only [h1, inv_one, mul_one] using (isGroup_ynToPointed_iff_sigma Y).mp h
  · simpa only [h1, inv_one, mul_one] using (isGroup_ynToPointed_iff Y).mp h
  · simpa only [h1, inv_one, mul_one] using hr a

/-- **Proposition 3.7 via Proposition 5.7**: Every finite right-cancellable `1`-ary
protomodular algebra is strict (a left semi-loop). -/
theorem isStrict_of_finite_isRightCancellable_via_prop5_7 {A : Type u}
    [ProtomodularAlgebra 1 A] [Finite A] (h : IsRightCancellable 1 A) : IsStrict 1 A := by
  rcases isEmpty_or_nonempty A with he | ⟨⟨u⟩⟩
  · intro _ _ b; exact (he.false b).elim
  · let X : RCVnPointedObj.{u} 1 := ⟨A, inferInstance, h, u⟩; let Y := pointedToYnObj X
    let e : (Fin 1 → Y.A) ≃ Y.A := Equiv.funUnique (Fin 1) Y.A
    have hfin : Finite Y.A := ‹Finite A›
    have hsr : ∀ x : Y.A, (Y.sigma ∘ e.symm) ((e ∘ Y.rho) x) = x := fun x ↦ by
      simp only [Function.comp_apply, e.symm_apply_apply, Y.sigma_rho]
    have hρinj : Function.Injective (e ∘ Y.rho) := fun x₁ x₂ hx ↦ by
      have := congrArg (Y.sigma ∘ e.symm) hx; rwa [hsr, hsr] at this
    have hσsurj : Function.Surjective (Y.sigma ∘ e.symm) := fun x ↦ ⟨(e ∘ Y.rho) x, hsr x⟩
    exact (isStrict_pointed_iff_bijective_sigma_rho X).mpr
      ⟨(Equiv.bijective_comp e.symm Y.sigma).mp (Finite.surjective_iff_bijective.mp hσsurj),
       (Equiv.comp_bijective Y.rho e).mp (Finite.injective_iff_bijective.mp hρinj)⟩

end Prop57

end Papers.arxiv_2103_00278
