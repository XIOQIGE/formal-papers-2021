module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ualbai Umirbaev, Viktor Zhelyabin, "On the
   solvability of graded Novikov algebras", arXiv:2103.07464, https://arxiv.org/abs/2103.07464.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Basic
public import PaperLib.Algebra.NonAssoc.Novikov
public import PaperLib.Algebra.NonAssoc.Series
public import Papers.arxiv_2103_07464.Defs

/-!
# Normal-Subgroup Fixed Subalgebras and Scalar Extension of Left Novikov Algebras

This module formalizes Lemma 9 (``, `main.tex:689-698`) and the scalar-extension
machinery for left Novikov algebras used in Section 6 of Ualbai Umirbaev and Viktor Zhelyabin,
*On the solvability of graded Novikov algebras* (`arXiv:2103.07464`):

- **Lemma 9** (``, `fixedSubalgebra_normal_invariant`, `fixedSubalgebraRestrictAut`,
  `fixedSubalgebra_quotientAction`, `mem_fixedSubalgebra_quotientAction_iff`,
  `fixedSubalgebraQuotientEquiv`): for a group `G` acting by algebra automorphisms on a
  non-unital algebra `A` and a normal subgroup `H ◁ G`, the fixed subalgebra `A^H` is
  `G`-invariant, `G ⧸ H` acts on `A^H` by algebra automorphisms, and `(A^H)^{G/H} ≃ₙₐ A^G`.
- **Scalar extension of left Novikov algebras** (`mkTensorLeftNovikovRing`, `TensorExt`,
  `scalarExtAut`, `scalarExtAction`, `isSolvable_scalarExt_fixedSubalgebra`,
  `isSolvable_of_scalarExt_isSolvable`): base change `S ⊗[R] N` preserves the left Novikov
  identities, an automorphism group action `ρ` on `N` extends canonically to `L ⊗[K] N`,
  solvability of `N^G` transfers to `(L ⊗[K] N)^G`, and solvability of `L ⊗[K] N` descends to `N`.
-/

public section

namespace Papers.arxiv_2103_07464

open NonAssocAlgebra LeftNovikovRing
open scoped TensorProduct NonUnitalAlgEquiv

/-! ### 1. Lemma 9: Fixed-Point Subalgebras under Normal Subgroups -/

section NormalFixedSubalgebra

variable (R : Type*) {G A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- **Lemma 9** (``, invariance part, `main.tex:689-693`): if `H` is a normal subgroup of
`G` acting on `A` by algebra automorphisms, then `A^H` is `G`-invariant. -/
theorem fixedSubalgebra_normal_invariant [Group G] (ρ : G →* (A ≃ₙₐ[R] A))
    (H : Subgroup G) [H.Normal] {a : A}
    (ha : a ∈ fixedSubalgebra R (ρ.comp H.subtype)) (g : G) :
    ρ g a ∈ fixedSubalgebra R (ρ.comp H.subtype) := by
  intro ⟨h, hh⟩
  have hconj : g⁻¹ * h * g ∈ H := Subgroup.Normal.conj_mem' ‹H.Normal› h hh g
  have hfix : ρ (g⁻¹ * h * g) a = a := ha ⟨g⁻¹ * h * g, hconj⟩
  calc
    (ρ.comp H.subtype) ⟨h, hh⟩ (ρ g a) = (ρ h * ρ g) a := rfl
    _ = ρ (h * g) a := by rw [← map_mul ρ]
    _ = ρ (g * (g⁻¹ * h * g)) a := by group
    _ = ρ g (ρ (g⁻¹ * h * g) a) := by rw [map_mul ρ]; rfl
    _ = ρ g a := by rw [hfix]

/-- Restriction of the automorphism `ρ g` to the invariant subalgebra `A^H` for `H ◁ G`. -/
def fixedSubalgebraRestrictAut [Group G] (ρ : G →* (A ≃ₙₐ[R] A))
    (H : Subgroup G) [H.Normal] (g : G) :
    fixedSubalgebra R (ρ.comp H.subtype) ≃ₙₐ[R] fixedSubalgebra R (ρ.comp H.subtype) where
  toFun x := ⟨ρ g x.1, fixedSubalgebra_normal_invariant R ρ H x.2 g⟩
  invFun x := ⟨ρ g⁻¹ x.1, fixedSubalgebra_normal_invariant R ρ H x.2 g⁻¹⟩
  left_inv x := Subtype.ext (by
    change (ρ g⁻¹ * ρ g) x.1 = x.1
    rw [← map_mul ρ, inv_mul_cancel, map_one]
    rfl)
  right_inv x := Subtype.ext (by
    change (ρ g * ρ g⁻¹) x.1 = x.1
    rw [← map_mul ρ, mul_inv_cancel, map_one]
    rfl)
  map_mul' x y := Subtype.ext (map_mul (ρ g) x.1 y.1)
  map_add' x y := Subtype.ext (map_add (ρ g) x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul (ρ g) r x.1)

/-- **Lemma 9** (``, quotient action, `main.tex:694-698`): induced action of `G ⧸ H`
on `A^H` by non-unital `R`-algebra automorphisms. -/
def fixedSubalgebra_quotientAction [Group G] (ρ : G →* (A ≃ₙₐ[R] A))
    (H : Subgroup G) [H.Normal] :
    (G ⧸ H) →*
      (fixedSubalgebra R (ρ.comp H.subtype) ≃ₙₐ[R] fixedSubalgebra R (ρ.comp H.subtype)) :=
  QuotientGroup.lift H
    { toFun := fixedSubalgebraRestrictAut R ρ H
      map_one' := NonUnitalAlgEquiv.ext fun x ↦ Subtype.ext (by
        change ρ 1 x.1 = x.1
        rw [map_one]
        rfl)
      map_mul' := fun g₁ g₂ ↦ NonUnitalAlgEquiv.ext fun x ↦ Subtype.ext (by
        change ρ (g₁ * g₂) x.1 = (ρ g₁ * ρ g₂) x.1
        rw [map_mul]) }
    (fun h hh ↦ NonUnitalAlgEquiv.ext fun x ↦ Subtype.ext (x.2 ⟨h, hh⟩))

/-- **Lemma 9** (``, fixed-point identification `(A^H)^{G/H} ≃ₙₐ A^G`,
`main.tex:698`): an element of `A^H` is fixed by `G ⧸ H` if and only if it lies in `A^G`. -/
theorem mem_fixedSubalgebra_quotientAction_iff [Group G] (ρ : G →* (A ≃ₙₐ[R] A))
    (H : Subgroup G) [H.Normal] (x : fixedSubalgebra R (ρ.comp H.subtype)) :
    x ∈ fixedSubalgebra R (fixedSubalgebra_quotientAction R ρ H) ↔
      (x : A) ∈ fixedSubalgebra R ρ := by
  constructor
  · intro hx g
    have hq := congrArg Subtype.val (hx (QuotientGroup.mk g))
    dsimp [fixedSubalgebra_quotientAction, fixedSubalgebraRestrictAut] at hq
    exact hq
  · intro hx q
    refine QuotientGroup.induction_on q fun g ↦ Subtype.ext ?_
    dsimp [fixedSubalgebra_quotientAction, fixedSubalgebraRestrictAut]
    exact hx g

/-- **Lemma 9** (``): canonical non-unital `R`-algebra isomorphism
`(A^H)^{G/H} ≃ₙₐ[R] A^G`. -/
def fixedSubalgebraQuotientEquiv [Group G] (ρ : G →* (A ≃ₙₐ[R] A))
    (H : Subgroup G) [H.Normal] :
    fixedSubalgebra R (fixedSubalgebra_quotientAction R ρ H) ≃ₙₐ[R] fixedSubalgebra R ρ where
  toFun x := ⟨(x : A), (mem_fixedSubalgebra_quotientAction_iff R ρ H x.1).mp x.2⟩
  invFun x :=
    ⟨⟨x.1, fun ⟨h, _⟩ ↦ x.2 h⟩,
      (mem_fixedSubalgebra_quotientAction_iff R ρ H ⟨x.1, fun ⟨h, _⟩ ↦ x.2 h⟩).mpr x.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end NormalFixedSubalgebra

/-! ### 2. Scalar Extension of Left Novikov Algebras -/

section TensorNovikovRing

variable {R S N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [LeftNovikovRing N] [LeftNovikovAlgebra R N]

/-- Scalar extension `S ⊗[R] N` of a left Novikov algebra `N` over a commutative ring `R` along
an `R`-algebra `S` inherits the left Novikov ring identities. -/
@[expose, instance_reducible]
def mkTensorLeftNovikovRing : LeftNovikovRing (S ⊗[R] N) :=
  { toLeftPreLieRing :=
      { toNonUnitalNonAssocRing := inferInstance
        assoc_symm' := fun x y z ↦ by
          unfold associator
          revert y z
          induction x using TensorProduct.inductionOn with
          | tmul a₁ n₁ =>
            intro y z
            revert z
            induction y using TensorProduct.inductionOn with
            | tmul a₂ n₂ =>
              intro z
              induction z using TensorProduct.inductionOn with
              | tmul a₃ n₃ =>
                simp only [Algebra.TensorProduct.tmul_mul_tmul]
                have hN := LeftPreLieRing.assoc_symm n₁ n₂ n₃
                unfold associator at hN
                rw [mul_assoc a₁ a₂ a₃, mul_assoc a₂ a₁ a₃, mul_left_comm a₁ a₂ a₃,
                  ← TensorProduct.tmul_sub, ← TensorProduct.tmul_sub, hN]
              | add u v hu hv =>
                simp only [mul_add]
                rw [← sub_add_sub_comm, ← sub_add_sub_comm, hu, hv]
            | add u v hu hv =>
              intro z
              simp only [mul_add, add_mul]
              rw [← sub_add_sub_comm, ← sub_add_sub_comm, hu, hv]
          | add u v hu hv =>
            intro y z
            simp only [mul_add, add_mul]
            rw [← sub_add_sub_comm, ← sub_add_sub_comm, hu, hv] }
    mul_right_comm' := fun x y z ↦ by
      revert y z
      induction x using TensorProduct.inductionOn with
      | tmul a₁ n₁ =>
        intro y z
        revert z
        induction y using TensorProduct.inductionOn with
        | tmul a₂ n₂ =>
          intro z
          induction z using TensorProduct.inductionOn with
          | tmul a₃ n₃ =>
            simp only [Algebra.TensorProduct.tmul_mul_tmul]
            rw [mul_right_comm a₁ a₂ a₃, LeftNovikovRing.mul_right_comm n₁ n₂ n₃]
          | add u v hu hv =>
            simp only [mul_add, add_mul, hu, hv]
        | add u v hu hv =>
          intro z
          simp only [mul_add, add_mul, hu, hv]
      | add u v hu hv =>
        intro y z
        simp only [add_mul, hu, hv] }

namespace TensorExt

/-- Left `S`-module structure on the scalar extension `S ⊗[R] N`. -/
@[instance_reducible]
scoped instance instTensorLeftModule : Module S (S ⊗[R] N) :=
  TensorProduct.leftModule

/-- Left Novikov ring structure on the scalar extension `S ⊗[R] N`. -/
@[instance_reducible]
scoped instance instTensorLeftNovikovRing : LeftNovikovRing (S ⊗[R] N) :=
  mkTensorLeftNovikovRing

/-- Left pre-Lie `S`-algebra structure on the scalar extension `S ⊗[R] N`. -/
@[instance_reducible]
scoped instance instTensorLeftPreLieAlgebra : LeftPreLieAlgebra S (S ⊗[R] N) := ⟨⟩

/-- Left Novikov `S`-algebra structure on the scalar extension `S ⊗[R] N`. -/
@[instance_reducible]
scoped instance instTensorLeftNovikovAlgebra : LeftNovikovAlgebra S (S ⊗[R] N) := ⟨⟩

end TensorExt

end TensorNovikovRing

section ScalarExtension

variable {K L N : Type*} [Field K] [Field L] [Algebra K L]
  [LeftNovikovRing N] [LeftNovikovAlgebra K N]

private def scalarExtLinear (φ : N ≃ₙₐ[K] N) : (L ⊗[K] N) →ₗ[L] (L ⊗[K] N) :=
  let φK : (L ⊗[K] N) →ₗ[K] (L ⊗[K] N) :=
    LinearMap.lTensor L
      { toFun := φ
        map_add' := map_add φ
        map_smul' := map_smul φ }
  { toFun := φK
    map_add' := map_add φK
    map_smul' := fun l x ↦ by
      refine TensorProduct.inductionOn x (fun a n ↦ ?_)
        (fun u v hu hv ↦ by simp only [RingHom.id_apply, smul_add, map_add, hu, hv])
      change (l * a) ⊗ₜ[K] φ n = l • (a ⊗ₜ[K] φ n)
      rfl }

/-- Scalar extension of a non-unital `K`-algebra automorphism `φ` of `N` to an `L`-algebra
automorphism `id ⊗ φ` of `L ⊗[K] N`. -/
def scalarExtAut (φ : N ≃ₙₐ[K] N) :
    (L ⊗[K] N) ≃ₙₐ[L] (L ⊗[K] N) where
  toFun := scalarExtLinear φ
  invFun := scalarExtLinear φ.symm
  left_inv x := by
    refine TensorProduct.inductionOn x (fun a n ↦ ?_)
      (fun u v hu hv ↦ by simp only [map_add, hu, hv])
    change a ⊗ₜ[K] φ.symm (φ n) = a ⊗ₜ[K] n
    rw [φ.symm_apply_apply]
  right_inv x := by
    refine TensorProduct.inductionOn x (fun a n ↦ ?_)
      (fun u v hu hv ↦ by simp only [map_add, hu, hv])
    change a ⊗ₜ[K] φ (φ.symm n) = a ⊗ₜ[K] n
    rw [φ.apply_symm_apply]
  map_add' := map_add (scalarExtLinear φ)
  map_smul' := map_smul (scalarExtLinear φ)
  map_mul' x y := by
    refine TensorProduct.inductionOn x (fun a₁ n₁ ↦ ?_)
      (fun u v hu hv ↦ by simp only [map_add, add_mul, hu, hv])
    refine TensorProduct.inductionOn y (fun a₂ n₂ ↦ ?_)
      (fun u v hu hv ↦ by simp only [map_add, mul_add, hu, hv])
    change scalarExtLinear φ (a₁ ⊗ₜ[K] n₁ * a₂ ⊗ₜ[K] n₂) =
      (a₁ ⊗ₜ[K] φ n₁) * (a₂ ⊗ₜ[K] φ n₂)
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    change (a₁ * a₂) ⊗ₜ[K] φ (n₁ * n₂) = (a₁ * a₂) ⊗ₜ[K] (φ n₁ * φ n₂)
    rw [map_mul]

private theorem scalarExtAut_tmul_aux (φ : N ≃ₙₐ[K] N) (a : L) (n : N) :
    scalarExtAut (L := L) φ (a ⊗ₜ[K] n) = a ⊗ₜ[K] φ n := rfl

/-- Evaluation of `scalarExtAut φ` on pure tensors `a ⊗ₜ n`. -/
@[simp] theorem scalarExtAut_tmul (φ : N ≃ₙₐ[K] N) (a : L) (n : N) :
    scalarExtAut (L := L) φ (a ⊗ₜ[K] n) = a ⊗ₜ[K] φ n :=
  scalarExtAut_tmul_aux φ a n

/-- Scalar extension of an action `ρ : G →* (N ≃ₙₐ[K] N)` by `K`-algebra automorphisms to an
action on `L ⊗[K] N` by `L`-algebra automorphisms. -/
def scalarExtAction {G : Type*} [Group G] (ρ : G →* (N ≃ₙₐ[K] N)) :
    G →* ((L ⊗[K] N) ≃ₙₐ[L] (L ⊗[K] N)) where
  toFun g := scalarExtAut (ρ g)
  map_one' := NonUnitalAlgEquiv.ext fun x ↦ by
    refine TensorProduct.inductionOn x (fun a n ↦ ?_)
      (fun u v hu hv ↦ by simp only [map_add, hu, hv])
    change a ⊗ₜ[K] ρ 1 n = a ⊗ₜ[K] n
    rw [map_one]
    rfl
  map_mul' g₁ g₂ := NonUnitalAlgEquiv.ext fun x ↦ by
    refine TensorProduct.inductionOn x (fun a n ↦ ?_)
      (fun u v hu hv ↦ by simp only [map_add, hu, hv])
    change a ⊗ₜ[K] ρ (g₁ * g₂) n = a ⊗ₜ[K] (ρ g₁ (ρ g₂ n))
    rw [map_mul]
    rfl

private theorem scalarExtAction_tmul_aux {G : Type*} [Group G] (ρ : G →* (N ≃ₙₐ[K] N))
    (g : G) (a : L) (n : N) :
    scalarExtAction (L := L) ρ g (a ⊗ₜ[K] n) = a ⊗ₜ[K] ρ g n := rfl

/-- Evaluation of `scalarExtAction ρ g` on pure tensors `a ⊗ₜ n`. -/
@[simp] theorem scalarExtAction_tmul {G : Type*} [Group G] (ρ : G →* (N ≃ₙₐ[K] N))
    (g : G) (a : L) (n : N) :
    scalarExtAction (L := L) ρ g (a ⊗ₜ[K] n) = a ⊗ₜ[K] ρ g n :=
  scalarExtAction_tmul_aux ρ g a n

private noncomputable def tensorCoord {ι : Type*} (ℬ : Module.Basis ι K L) (i : ι) :
    (L ⊗[K] N) →ₗ[K] N :=
  TensorProduct.lift
    { toFun := fun a ↦ (ℬ.coord i a) • LinearMap.id
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun n ↦ by dsimp; rw [map_add, add_smul]
      map_smul' := fun r a ↦ LinearMap.ext fun n ↦ by
        dsimp; rw [map_smul, smul_eq_mul, mul_smul] }

private theorem tensorCoord_tmul {ι : Type*} (ℬ : Module.Basis ι K L) (i : ι) (a : L) (n : N) :
    tensorCoord ℬ i (a ⊗ₜ[K] n) = (ℬ.coord i a) • n := rfl

private noncomputable def tensorToFinsupp {ι : Type*} (ℬ : Module.Basis ι K L) :
    (L ⊗[K] N) →ₗ[K] (ι →₀ N) :=
  TensorProduct.lift
    { toFun := fun a ↦
        { toFun := fun n ↦ (ℬ.repr a).mapRange (fun c : K ↦ c • n) (zero_smul K n)
          map_add' := fun n₁ n₂ ↦ Finsupp.ext fun i ↦ by simp [smul_add]
          map_smul' := fun r n ↦ Finsupp.ext fun i ↦ by
            simp only [RingHom.id_apply, Finsupp.mapRange_apply, Finsupp.smul_apply]
            rw [smul_comm] }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun n ↦ Finsupp.ext fun i ↦ by
        simp [add_smul]
      map_smul' := fun r a ↦ LinearMap.ext fun n ↦ Finsupp.ext fun i ↦ by
        dsimp
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul] }

private noncomputable def finsuppToTensor {ι : Type*} (ℬ : Module.Basis ι K L) :
    (ι →₀ N) →+ (L ⊗[K] N) :=
  Finsupp.liftAddHom fun i ↦
    { toFun := fun n ↦ ℬ i ⊗ₜ[K] n
      map_zero' := TensorProduct.tmul_zero N (ℬ i)
      map_add' := fun n₁ n₂ ↦ TensorProduct.tmul_add (ℬ i) n₁ n₂ }

private theorem finsuppToTensor_tensorToFinsupp {ι : Type*} (ℬ : Module.Basis ι K L)
    (x : L ⊗[K] N) : finsuppToTensor ℬ (tensorToFinsupp ℬ x) = x := by
  refine TensorProduct.inductionOn x (fun a n ↦ ?_) (fun u v hu hv ↦ by
    simp [map_add, hu, hv])
  have h1 : tensorToFinsupp ℬ (a ⊗ₜ[K] n) =
      (ℬ.repr a).mapRange (fun c : K ↦ c • n) (zero_smul K n) := rfl
  rw [h1]
  have ha : (ℬ.repr a).sum (fun i c ↦ c • ℬ i) = a := by
    rw [← Finsupp.linearCombination_apply, ℬ.linearCombination_repr]
  generalize hp : ℬ.repr a = p at ha ⊢
  rw [← ha]
  clear hp ha
  induction p using Finsupp.induction with
  | zero =>
    rw [Finsupp.mapRange_zero, map_zero, Finsupp.sum_zero_index, TensorProduct.zero_tmul]
  | single_add i c p hi hc ih =>
    have hsm : (c • ℬ i) ⊗ₜ[K] n = c • (ℬ i ⊗ₜ[K] n) := rfl
    rw [Finsupp.mapRange_add (fun x y ↦ add_smul x y n), map_add, Finsupp.mapRange_single,
      Finsupp.sum_add_index' (fun j ↦ zero_smul K (ℬ j)) (fun j c₁ c₂ ↦ add_smul c₁ c₂ (ℬ j)),
      Finsupp.sum_single_index (zero_smul K (ℬ i)), TensorProduct.add_tmul, hsm, ih]
    congr 1
    simp only [finsuppToTensor, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, TensorProduct.tmul_smul]

private theorem tensorToFinsupp_apply {ι : Type*} (ℬ : Module.Basis ι K L)
    (x : L ⊗[K] N) (i : ι) : tensorToFinsupp ℬ x i = tensorCoord ℬ i x := by
  refine TensorProduct.inductionOn x (fun a n ↦ rfl) (fun u v hu hv ↦ by
    simp [map_add, hu, hv])

private theorem tensorCoord_eq_zero_imp_eq_zero {ι : Type*} (ℬ : Module.Basis ι K L)
    (z : L ⊗[K] N) (hz : ∀ i : ι, tensorCoord ℬ i z = 0) : z = 0 := by
  have hfz : tensorToFinsupp ℬ z = 0 :=
    Finsupp.ext fun i ↦ by rw [tensorToFinsupp_apply, hz i, Finsupp.zero_apply]
  rw [← finsuppToTensor_tensorToFinsupp ℬ z, hfz, map_zero]

private def subalgInclusionLinear {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] (S : NonUnitalSubalgebra R A) : (↥S) →ₗ[R] A where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem subDerivedSeries_le_map_derivedSeries {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] (S : NonUnitalSubalgebra R A) (m : ℕ) :
    subDerivedSeries R S.toSubmodule m ≤
      (NonAssocAlgebra.derivedSeries R (↥S) m).map (subalgInclusionLinear S) := by
  induction m with
  | zero =>
    rw [subDerivedSeries_zero, NonAssocAlgebra.derivedSeries_zero]
    rintro _ hx
    exact ⟨⟨_, hx⟩, Submodule.mem_top, rfl⟩
  | succ m ih =>
    rw [subDerivedSeries_succ, NonAssocAlgebra.derivedSeries_succ, mulSubmodule_le_iff]
    rintro _ hx _ hy
    rcases ih hx with ⟨a, ha, hax⟩
    rcases ih hy with ⟨b, hb, hby⟩
    refine ⟨a * b, mul_mem_mulSubmodule ha hb, ?_⟩
    rw [← hax, ← hby]
    rfl

/-- Solvability of the fixed-point subalgebra `N^G` transfers to the fixed-point subalgebra
`(L ⊗[K] N)^G` under the scalar-extended action `scalarExtAction ρ`. -/
theorem isSolvable_scalarExt_fixedSubalgebra {G : Type*} [Group G]
    (ρ : G →* (N ≃ₙₐ[K] N)) (hfix : NonAssocAlgebra.IsSolvable K (fixedSubalgebra K ρ)) :
    NonAssocAlgebra.IsSolvable L (fixedSubalgebra L (scalarExtAction (L := L) ρ)) := by
  let ℬ := Module.Free.chooseBasis K L
  let F := fixedSubalgebra L (scalarExtAction (L := L) ρ)
  have hcoord_fix : ∀ (z : F) (i : _), tensorCoord ℬ i z.1 ∈ fixedSubalgebra K ρ := by
    intro z i g
    have hcomm : ∀ x : L ⊗[K] N,
        ρ g (tensorCoord ℬ i x) = tensorCoord ℬ i (scalarExtAction (L := L) ρ g x) := by
      intro x
      refine TensorProduct.inductionOn x (fun a n ↦ ?_)
        (fun u v hu hv ↦ by simp [map_add, hu, hv])
      rw [scalarExtAction_tmul, tensorCoord_tmul, tensorCoord_tmul]
      exact map_smul (ρ g) (ℬ.coord i a) n
    rw [hcomm, z.2 g]
  have hcoord_mul : ∀ (x y : L ⊗[K] N) (i : _) (m : ℕ),
      (∀ j, tensorCoord ℬ j x ∈ subDerivedSeries K (fixedSubalgebra K ρ).toSubmodule m) →
      (∀ j, tensorCoord ℬ j y ∈ subDerivedSeries K (fixedSubalgebra K ρ).toSubmodule m) →
      tensorCoord ℬ i (x * y) ∈
        subDerivedSeries K (fixedSubalgebra K ρ).toSubmodule (m + 1) := by
    intro x y i m hx hy
    let D := subDerivedSeries K (fixedSubalgebra K ρ).toSubmodule m
    rw [← finsuppToTensor_tensorToFinsupp ℬ x, ← finsuppToTensor_tensorToFinsupp ℬ y]
    change tensorCoord ℬ i
      ((∑ j ∈ (tensorToFinsupp ℬ x).support, ℬ j ⊗ₜ[K] tensorToFinsupp ℬ x j) *
       (∑ l ∈ (tensorToFinsupp ℬ y).support, ℬ l ⊗ₜ[K] tensorToFinsupp ℬ y l)) ∈
      mulSubmodule K D D
    rw [Finset.sum_mul, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [Finset.mul_sum, map_sum]
    refine Submodule.sum_mem _ fun l _ ↦ ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, tensorCoord_tmul,
      tensorToFinsupp_apply, tensorToFinsupp_apply]
    exact Submodule.smul_mem _ _ (mul_mem_mulSubmodule (hx j) (hy l))
  have hind : ∀ (m : ℕ) (z : F),
      z ∈ NonAssocAlgebra.derivedSeries L F m →
      ∀ i, tensorCoord ℬ i z.1 ∈ subDerivedSeries K (fixedSubalgebra K ρ).toSubmodule m := by
    intro m
    induction m with
    | zero =>
      intro z _ i
      rw [subDerivedSeries_zero]
      exact hcoord_fix z i
    | succ m ih =>
      intro z hz
      rw [NonAssocAlgebra.derivedSeries_succ] at hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨x, hx, y, hy, rfl⟩ i
        exact hcoord_mul x.1 y.1 i m (fun j ↦ ih x hx j) (fun j ↦ ih y hy j)
      · intro i
        rw [ZeroMemClass.coe_zero, map_zero]
        exact Submodule.zero_mem _
      · intro a b _ _ ha hb i
        rw [AddMemClass.coe_add, map_add]
        exact Submodule.add_mem _ (ha i) (hb i)
      · refine fun l {a} _ ha i ↦ ?_
        have hsmul : ∀ (w : L ⊗[K] N),
            (∀ j, tensorCoord ℬ j w ∈
              subDerivedSeries K (fixedSubalgebra K ρ).toSubmodule (m + 1)) →
            tensorCoord ℬ i (l • w) ∈
              subDerivedSeries K (fixedSubalgebra K ρ).toSubmodule (m + 1) := by
          intro w hw
          rw [← finsuppToTensor_tensorToFinsupp ℬ w]
          change tensorCoord ℬ i
            (l • ∑ j ∈ (tensorToFinsupp ℬ w).support, ℬ j ⊗ₜ[K] tensorToFinsupp ℬ w j) ∈ _
          rw [Finset.smul_sum, map_sum]
          refine Submodule.sum_mem _ fun j _ ↦ ?_
          change tensorCoord ℬ i ((l * ℬ j) ⊗ₜ[K] tensorToFinsupp ℬ w j) ∈ _
          rw [tensorCoord_tmul, tensorToFinsupp_apply]
          exact Submodule.smul_mem _ _ (hw j)
        exact hsmul a.1 ha
  rcases hfix with ⟨k, hk⟩
  refine ⟨k, le_bot_iff.mp ?_⟩
  intro z hz
  rw [Submodule.mem_bot]
  apply Subtype.ext
  apply tensorCoord_eq_zero_imp_eq_zero ℬ
  intro i
  have hi := subDerivedSeries_le_map_derivedSeries (fixedSubalgebra K ρ) k (hind k z hz i)
  rwa [hk, Submodule.map_bot, Submodule.mem_bot] at hi

/-- Solvability descends along field extensions: if `L ⊗[K] N` is solvable over `L`, then `N` is
solvable over `K`. -/
theorem isSolvable_of_scalarExt_isSolvable :
    NonAssocAlgebra.IsSolvable L (L ⊗[K] N) → NonAssocAlgebra.IsSolvable K N := by
  rintro ⟨k, hk⟩
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective
    (Algebra.linearMap K L) (LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap K L)))
  have hφ1 : φ 1 = 1 := by
    have h0 := LinearMap.congr_fun hφ (1 : K)
    simpa using h0
  let ψ : (L ⊗[K] N) →ₗ[K] N :=
    TensorProduct.lift
      { toFun := fun a ↦ (φ a) • LinearMap.id
        map_add' := fun a₁ a₂ ↦ LinearMap.ext fun n ↦ by dsimp; rw [map_add, add_smul]
        map_smul' := fun r a ↦ LinearMap.ext fun n ↦ by
          dsimp; rw [map_smul, smul_eq_mul, mul_smul] }
  have hψ1 : ∀ x : N, ψ ((1 : L) ⊗ₜ[K] x) = x := fun x ↦ by
    change (φ 1) • x = x
    rw [hφ1, one_smul]
  have hind : ∀ (m : ℕ) (x : N),
      x ∈ NonAssocAlgebra.derivedSeries K N m →
      (1 : L) ⊗ₜ[K] x ∈ NonAssocAlgebra.derivedSeries L (L ⊗[K] N) m := by
    intro m
    induction m with
    | zero => intro _ _; exact Submodule.mem_top
    | succ m ih =>
      intro x hx
      rw [NonAssocAlgebra.derivedSeries_succ] at hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨a, ha, b, hb, rfl⟩
        have hmul : ((1 : L) ⊗ₜ[K] a) * ((1 : L) ⊗ₜ[K] b) = (1 : L) ⊗ₜ[K] (a * b) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rw [← hmul, NonAssocAlgebra.derivedSeries_succ]
        exact mul_mem_mulSubmodule (ih a ha) (ih b hb)
      · rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb
        rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ ha hb
      · intro r a _ ha
        rw [TensorProduct.tmul_smul, ← algebraMap_smul L r ((1 : L) ⊗ₜ[K] a)]
        exact Submodule.smul_mem _ _ ha
  refine ⟨k, le_bot_iff.mp ?_⟩
  intro x hx
  rw [Submodule.mem_bot, ← hψ1 x]
  have hmem := hind k x hx
  rw [hk, Submodule.mem_bot] at hmem
  rw [hmem, map_zero]

end ScalarExtension

end Papers.arxiv_2103_07464
