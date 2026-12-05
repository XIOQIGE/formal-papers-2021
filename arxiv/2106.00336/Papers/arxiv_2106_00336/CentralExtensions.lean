module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jobir Adashev, Ivan Kaygorodov, Abror
   Khudoyberdiyev, Aloberdi Sattarov, "The algebraic and geometric classification of nilpotent
   left-symmetric algebras", arXiv:2106.00336, https://arxiv.org/abs/2106.00336, DOI:
   https://doi.org/10.1016/j.geomphys.2021.104287. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import PaperLib.Algebra.NonAssoc.Novikov
public import PaperLib.LinearAlgebra.Grassmannian.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Central Extensions and Cohomology of Left-Symmetric and Novikov Algebras

Formalization of Section 1.1 (`arXiv:2106.00336`): left-symmetric 2-cocycles, 2-coboundaries,
second cohomology $H^2_L(A, V)$, the $\mathrm{Aut}(A)$-action, central extensions $A_\theta$,
annihilator decomposition (Lemma 1), annihilator components and non-split extensions
(Definition 2), the Grassmannian $T_s(A)$ and orbit classification (Lemma 3), and the Novikov
subcohomology partition $T_s(N) = R_s(N) \sqcup U_s(N)$.
-/

public section

namespace Papers.arxiv_2106_00336

/-! ### 1. Left-Symmetric 2-Cocycles, 2-Coboundaries, and Second Cohomology -/

section Cohomology
section RingBase
variable (K A V : Type*) [CommRing K] [NonUnitalNonAssocRing A] [Module K A]
  [AddCommGroup V] [Module K V]

/-- Left-symmetric 2-cocycles `Z²_L(A, V)`:
`θ (x * y) z - θ x (y * z) = θ (y * x) z - θ y (x * z)`. -/
def cocycles : Submodule K (A →ₗ[K] A →ₗ[K] V) where
  carrier := {θ | ∀ x y z : A, θ (x * y) z - θ x (y * z) = θ (y * x) z - θ y (x * z)}
  add_mem' h₁ h₂ x y z := by
    simp only [LinearMap.add_apply]; rw [add_sub_add_comm, h₁ x y z, h₂ x y z, add_sub_add_comm]
  zero_mem' _ _ _ := by simp
  smul_mem' _ _ h x y z := by simp only [LinearMap.smul_apply, ← smul_sub, h x y z]
end RingBase

@[simp] theorem mem_cocycles_iff {K A V : Type*} [CommRing K] [NonUnitalNonAssocRing A]
    [Module K A] [AddCommGroup V] [Module K V] {θ : A →ₗ[K] A →ₗ[K] V} :
    θ ∈ cocycles K A V ↔
      ∀ x y z : A, θ (x * y) z - θ x (y * z) = θ (y * x) z - θ y (x * z) := by rfl

section AlgBase
variable (K A V : Type*) [CommRing K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] [AddCommGroup V] [Module K V]

/-- Coboundary operator `δ : (A →ₗ[K] V) →ₗ[K] (A →ₗ[K] A →ₗ[K] V)`, `δ f x y = f (x * y)`. -/
def coboundaryHom : (A →ₗ[K] V) →ₗ[K] (A →ₗ[K] A →ₗ[K] V) where
  toFun f := { toFun := fun x ↦ f.comp (LinearMap.mulLeft K x)
               map_add' := fun _ _ ↦ by ext y; simp [add_mul]
               map_smul' := fun _ _ ↦ by ext y; simp [smul_mul_assoc] }
  map_add' _ _ := by ext x y; simp
  map_smul' _ _ := by ext x y; simp

@[simp] theorem coboundaryHom_apply (f : A →ₗ[K] V) (x y : A) :
    coboundaryHom K A V f x y = f (x * y) := by rfl

/-- Space of 2-coboundaries `B²(A, V)` as `LinearMap.range (coboundaryHom K A V)`. -/
def coboundaries : Submodule K (A →ₗ[K] A →ₗ[K] V) := LinearMap.range (coboundaryHom K A V)

/-- Submodule of 2-coboundaries inside `cocycles K A V`. -/
def coboundarySubmodule : Submodule K (cocycles K A V) :=
  (coboundaries K A V).comap (cocycles K A V).subtype

/-- Second left-symmetric cohomology space `H²_L(A, V) = Z²_L(A, V) / B²(A, V)`. -/
@[ext] structure SecondCohomology where
  /-- Underlying quotient element in `Z²_L(A, V) ⧸ B²(A, V)`. -/
  val : cocycles K A V ⧸ coboundarySubmodule K A V

instance instZeroSecondCohomology : Zero (SecondCohomology K A V) := ⟨⟨0⟩⟩
instance instInhabitedSecondCohomology : Inhabited (SecondCohomology K A V) := ⟨0⟩
instance instAddSecondCohomology : Add (SecondCohomology K A V) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance instNegSecondCohomology : Neg (SecondCohomology K A V) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance instSubSecondCohomology : Sub (SecondCohomology K A V) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance instSMulNatSecondCohomology : SMul ℕ (SecondCohomology K A V) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance instSMulIntSecondCohomology : SMul ℤ (SecondCohomology K A V) := ⟨fun z x ↦ ⟨z • x.val⟩⟩
instance instSMulSecondCohomology : SMul K (SecondCohomology K A V) := ⟨fun r x ↦ ⟨r • x.val⟩⟩
instance instAddCommGroupSecondCohomology : AddCommGroup (SecondCohomology K A V) :=
  Function.Injective.addCommGroup SecondCohomology.val (fun _ _ ↦ SecondCohomology.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModuleSecondCohomology : Module K (SecondCohomology K A V) :=
  Function.Injective.module K ⟨⟨SecondCohomology.val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ SecondCohomology.ext) (fun _ _ ↦ rfl)

/-- Linear equivalence between `SecondCohomology K A V` and `Z²_L(A, V) ⧸ B²(A, V)`. -/
def SecondCohomology.toQuotient :
    SecondCohomology K A V ≃ₗ[K] (cocycles K A V ⧸ coboundarySubmodule K A V) where
  toFun := SecondCohomology.val; invFun v := ⟨v⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Canonical quotient projection `Z²_L(A, V) →ₗ[K] H²_L(A, V)`. -/
def cohomMk : cocycles K A V →ₗ[K] SecondCohomology K A V :=
  (SecondCohomology.toQuotient K A V).symm.toLinearMap.comp (coboundarySubmodule K A V).mkQ

theorem cohomMk_surjective : Function.Surjective (cohomMk K A V) :=
  (SecondCohomology.toQuotient K A V).symm.surjective.comp (Submodule.mkQ_surjective _)

section
variable {K A V}
@[simp] theorem mem_coboundaries_iff {θ : A →ₗ[K] A →ₗ[K] V} :
    θ ∈ coboundaries K A V ↔ ∃ f : A →ₗ[K] V, coboundaryHom K A V f = θ := by rfl
@[simp] theorem mem_coboundarySubmodule_iff {θ : cocycles K A V} :
    θ ∈ coboundarySubmodule K A V ↔ (θ : A →ₗ[K] A →ₗ[K] V) ∈ coboundaries K A V := by rfl
@[simp] theorem cohomMk_eq_zero_iff {θ : cocycles K A V} :
    cohomMk K A V θ = 0 ↔ (θ : A →ₗ[K] A →ₗ[K] V) ∈ coboundaries K A V := by
  change (SecondCohomology.toQuotient K A V).symm ((coboundarySubmodule K A V).mkQ θ) = 0 ↔ _
  rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; rfl
@[simp] theorem cohomMk_eq_iff {θ₁ θ₂ : cocycles K A V} :
    cohomMk K A V θ₁ = cohomMk K A V θ₂ ↔
      (θ₁ : A →ₗ[K] A →ₗ[K] V) - θ₂ ∈ coboundaries K A V := by
  rw [← sub_eq_zero, ← map_sub, cohomMk_eq_zero_iff]; rfl
@[elab_as_elim] theorem cohom_induction {P : SecondCohomology K A V → Prop}
    (h : ∀ θ : cocycles K A V, P (cohomMk K A V θ)) (c : SecondCohomology K A V) : P c := by
  obtain ⟨θ, rfl⟩ := cohomMk_surjective K A V c; exact h θ
end
end AlgBase

instance instFiniteDimensionalSecondCohomology (K A V : Type*) [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [AddCommGroup V] [Module K V]
    [FiniteDimensional K A] [FiniteDimensional K V] :
    FiniteDimensional K (SecondCohomology K A V) :=
  (SecondCohomology.toQuotient K A V).symm.finiteDimensional

section LeftPreLie
variable (K A V : Type*) [CommRing K] [LeftPreLieRing A] [LeftPreLieAlgebra K A]
  [AddCommGroup V] [Module K V]

/-- Every 2-coboundary `δ f` of a left-symmetric algebra is a left-symmetric 2-cocycle. -/
theorem coboundaryHom_mem_cocycles (f : A →ₗ[K] V) :
    coboundaryHom K A V f ∈ cocycles K A V := fun x y z ↦ by
  simp only [coboundaryHom_apply, ← map_sub]
  exact congrArg f (by simpa [associator_apply] using LeftPreLieRing.assoc_symm x y z)

/-- `B²(A, V) ≤ Z²_L(A, V)` for any left-symmetric algebra `A`. -/
theorem coboundaries_le_cocycles : coboundaries K A V ≤ cocycles K A V := by
  rintro _ ⟨f, rfl⟩; exact coboundaryHom_mem_cocycles K A V f
end LeftPreLie
end Cohomology

/-! ### 2. Automorphism Action on Cocycles and Second Cohomology -/

section AutAction
variable {K A V : Type*} [CommRing K] [NonUnitalNonAssocRing A] [Module K A]
  [AddCommGroup V] [Module K V]

private def bilinPrecomp (φ : A ≃ₗ[K] A) (θ : A →ₗ[K] A →ₗ[K] V) : A →ₗ[K] A →ₗ[K] V where
  toFun x := (θ (φ x)).comp φ.toLinearMap
  map_add' _ _ := by ext y; simp
  map_smul' _ _ := by ext y; simp

/-- Action of `φ ∈ Aut(A)` on bilinear maps via `bilinAction φ θ x y = θ (φ x) (φ y)`. -/
def bilinAction (φ : A ≃ₙₐ[K] A) : (A →ₗ[K] A →ₗ[K] V) ≃ₗ[K] (A →ₗ[K] A →ₗ[K] V) where
  toFun := bilinPrecomp (NonAssocAlgebra.toLinearEquiv φ)
  invFun := bilinPrecomp (NonAssocAlgebra.toLinearEquiv φ.symm)
  left_inv _ := by ext x y; simp [bilinPrecomp]
  right_inv _ := by ext x y; simp [bilinPrecomp]
  map_add' _ _ := by ext x y; simp [bilinPrecomp]
  map_smul' _ _ := by ext x y; simp [bilinPrecomp]

@[simp] theorem bilinAction_apply (φ : A ≃ₙₐ[K] A) (θ : A →ₗ[K] A →ₗ[K] V) (x y : A) :
    bilinAction φ θ x y = θ (φ x) (φ y) := by rfl
@[simp] theorem bilinAction_symm_apply (φ : A ≃ₙₐ[K] A) (θ : A →ₗ[K] A →ₗ[K] V) (x y : A) :
    (bilinAction φ).symm θ x y = θ (φ.symm x) (φ.symm y) := by rfl
@[simp] theorem bilinAction_one :
    bilinAction (V := V) (1 : A ≃ₙₐ[K] A) = LinearEquiv.refl K _ := by ext θ x y; rfl
theorem bilinAction_mul (φ ψ : A ≃ₙₐ[K] A) :
    bilinAction (V := V) (φ * ψ) = (bilinAction φ).trans (bilinAction ψ) := by ext θ x y; rfl
theorem bilinAction_inv (φ : A ≃ₙₐ[K] A) :
    bilinAction (V := V) φ⁻¹ = (bilinAction φ).symm := by ext θ x y; rfl

theorem bilinAction_mem_cocycles_iff (φ : A ≃ₙₐ[K] A) {θ : A →ₗ[K] A →ₗ[K] V} :
    bilinAction φ θ ∈ cocycles K A V ↔ θ ∈ cocycles K A V :=
  ⟨fun h x y z ↦ by simpa [map_mul] using h (φ.symm x) (φ.symm y) (φ.symm z),
   fun h x y z ↦ by simp only [bilinAction_apply, map_mul]; exact h (φ x) (φ y) (φ z)⟩

/-- Induced `K`-linear automorphism of `Z²_L(A, V)` under `φ ∈ Aut(A)`. -/
def cocycleAction (φ : A ≃ₙₐ[K] A) : cocycles K A V ≃ₗ[K] cocycles K A V where
  toFun θ := ⟨bilinAction φ θ.1, (bilinAction_mem_cocycles_iff φ).mpr θ.2⟩
  invFun θ := ⟨bilinAction φ⁻¹ θ.1, (bilinAction_mem_cocycles_iff φ⁻¹).mpr θ.2⟩
  left_inv _ := Subtype.ext <| by ext x y; simp
  right_inv _ := Subtype.ext <| by ext x y; simp
  map_add' _ _ := Subtype.ext <| by ext x y; simp
  map_smul' _ _ := Subtype.ext <| by ext x y; simp

@[simp] theorem cocycleAction_coe (φ : A ≃ₙₐ[K] A) (θ : cocycles K A V) :
    ((cocycleAction φ θ : cocycles K A V) : A →ₗ[K] A →ₗ[K] V) = bilinAction φ θ.1 := by rfl
theorem cocycleAction_mul (φ ψ : A ≃ₙₐ[K] A) :
    cocycleAction (V := V) (φ * ψ) = (cocycleAction φ).trans (cocycleAction ψ) := by ext θ x y; rfl
theorem cocycleAction_inv (φ : A ≃ₙₐ[K] A) :
    cocycleAction (V := V) φ⁻¹ = (cocycleAction φ).symm := by ext θ x y; rfl

section CohomAct
variable [IsScalarTower K A A] [SMulCommClass K A A]

theorem bilinAction_coboundaryHom (φ : A ≃ₙₐ[K] A) (f : A →ₗ[K] V) :
    bilinAction φ (coboundaryHom K A V f) =
      coboundaryHom K A V (f.comp (NonAssocAlgebra.toLinearEquiv φ).toLinearMap) := by
  ext x y; simp [map_mul]

theorem bilinAction_mem_coboundaries_iff (φ : A ≃ₙₐ[K] A) {θ : A →ₗ[K] A →ₗ[K] V} :
    bilinAction φ θ ∈ coboundaries K A V ↔ θ ∈ coboundaries K A V := by
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f.comp (NonAssocAlgebra.toLinearEquiv φ⁻¹).toLinearMap, ?_⟩,
    fun ⟨f, hf⟩ ↦ ⟨f.comp (NonAssocAlgebra.toLinearEquiv φ).toLinearMap,
      hf ▸ (bilinAction_coboundaryHom φ f).symm⟩⟩
  rw [← bilinAction_coboundaryHom, hf, ← LinearEquiv.trans_apply, ← bilinAction_mul,
    mul_inv_cancel, bilinAction_one, LinearEquiv.refl_apply]

private def cohomActionMap (φ : A ≃ₙₐ[K] A) :
    SecondCohomology K A V →ₗ[K] SecondCohomology K A V :=
  ((coboundarySubmodule K A V).liftQ ((cohomMk K A V).comp (cocycleAction φ).toLinearMap)
    (fun _ hθ ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe, cohomMk_eq_zero_iff,
        cocycleAction_coe]; exact (bilinAction_mem_coboundaries_iff φ).mpr hθ)).comp
    (SecondCohomology.toQuotient K A V).toLinearMap

/-- Induced `K`-linear automorphism of `H²_L(A, V)` under `φ ∈ Aut(A)`. -/
def cohomAction (φ : A ≃ₙₐ[K] A) : SecondCohomology K A V ≃ₗ[K] SecondCohomology K A V :=
  let hinv (ψ : A ≃ₙₐ[K] A) : (cohomActionMap (V := V) ψ).comp (cohomActionMap ψ⁻¹) =
      LinearMap.id := LinearMap.ext fun c ↦ by
    induction c using cohom_induction with
    | h θ =>
      change cohomMk K A V (cocycleAction ψ (cocycleAction ψ⁻¹ θ)) = cohomMk K A V θ
      congr 1; ext x y; simp
  LinearEquiv.ofLinearMap (cohomActionMap φ) (cohomActionMap φ⁻¹) (hinv φ) (by simpa using hinv φ⁻¹)

@[simp] theorem cohomAction_mk (φ : A ≃ₙₐ[K] A) (θ : cocycles K A V) :
    cohomAction φ (cohomMk K A V θ) = cohomMk K A V (cocycleAction φ θ) := by rfl
@[simp] theorem cohomAction_one :
    cohomAction (V := V) (1 : A ≃ₙₐ[K] A) = LinearEquiv.refl K _ := by
  ext c; induction c using cohom_induction with | h θ => simp; rfl
theorem cohomAction_mul (φ ψ : A ≃ₙₐ[K] A) :
    cohomAction (V := V) (φ * ψ) = (cohomAction φ).trans (cohomAction ψ) := by
  ext c; induction c using cohom_induction with | h θ => simp [cocycleAction_mul]
theorem cohomAction_inv (φ : A ≃ₙₐ[K] A) :
    cohomAction (V := V) φ⁻¹ = (cohomAction φ).symm := by
  ext c; induction c using cohom_induction with | h θ => simp [cocycleAction_inv]; rfl
end CohomAct
end AutAction

/-! ### 3. Central Extensions and Annihilator Formula -/

/-- Central extension `A_θ = A ⊕ V` with product `[x + x', y + y'] = x * y + θ x y`. -/
@[ext] structure CentralExtension {K A V : Type*} [CommRing K] [NonUnitalNonAssocRing A]
    [Module K A] [AddCommGroup V] [Module K V] (θ : A →ₗ[K] A →ₗ[K] V) where
  /-- Component in the base algebra `A`. -/
  fst : A
  /-- Component in the central vector space `V`. -/
  snd : V

namespace CentralExtension
section Base
variable {K A V : Type*} [CommRing K] [NonUnitalNonAssocRing A] [Module K A]
  [AddCommGroup V] [Module K V] {θ : A →ₗ[K] A →ₗ[K] V}

instance instZero : Zero (CentralExtension θ) := ⟨⟨0, 0⟩⟩
instance instInhabited : Inhabited (CentralExtension θ) := ⟨0⟩
instance instAdd : Add (CentralExtension θ) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance instNeg : Neg (CentralExtension θ) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
instance instSub : Sub (CentralExtension θ) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance instSMulNat : SMul ℕ (CentralExtension θ) := ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩
instance instSMulInt : SMul ℤ (CentralExtension θ) := ⟨fun z x ↦ ⟨z • x.fst, z • x.snd⟩⟩
instance instSMul : SMul K (CentralExtension θ) := ⟨fun r x ↦ ⟨r • x.fst, r • x.snd⟩⟩
instance instMul : Mul (CentralExtension θ) := ⟨fun x y ↦ ⟨x.fst * y.fst, θ x.fst y.fst⟩⟩

@[simp, grind =] theorem zero_fst : (0 : CentralExtension θ).fst = 0 := rfl
@[simp, grind =] theorem zero_snd : (0 : CentralExtension θ).snd = 0 := rfl
@[simp, grind =] theorem add_fst (x y : CentralExtension θ) : (x + y).fst = x.fst + y.fst := rfl
@[simp, grind =] theorem add_snd (x y : CentralExtension θ) : (x + y).snd = x.snd + y.snd := rfl
@[simp, grind =] theorem neg_fst (x : CentralExtension θ) : (-x).fst = -x.fst := rfl
@[simp, grind =] theorem neg_snd (x : CentralExtension θ) : (-x).snd = -x.snd := rfl
@[simp, grind =] theorem sub_fst (x y : CentralExtension θ) : (x - y).fst = x.fst - y.fst := rfl
@[simp, grind =] theorem sub_snd (x y : CentralExtension θ) : (x - y).snd = x.snd - y.snd := rfl
@[simp, grind =] theorem smul_fst (r : K) (x : CentralExtension θ) :
    (r • x).fst = r • x.fst := rfl
@[simp, grind =] theorem smul_snd (r : K) (x : CentralExtension θ) :
    (r • x).snd = r • x.snd := rfl
@[simp, grind =] theorem mul_fst (x y : CentralExtension θ) : (x * y).fst = x.fst * y.fst := rfl
@[simp, grind =] theorem mul_snd (x y : CentralExtension θ) : (x * y).snd = θ x.fst y.fst := rfl

instance instAddCommGroup : AddCommGroup (CentralExtension θ) :=
  Function.Injective.addCommGroup (fun x ↦ (x.fst, x.snd))
    (fun _ _ h ↦ CentralExtension.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModule : Module K (CentralExtension θ) :=
  Function.Injective.module K ⟨⟨fun x ↦ (x.fst, x.snd), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ CentralExtension.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) (fun _ _ ↦ rfl)
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (CentralExtension θ) where
  left_distrib _ _ _ := by ext <;> simp [mul_add]
  right_distrib _ _ _ := by ext <;> simp [add_mul]
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
instance instIsScalarTower [IsScalarTower K A A] :
    IsScalarTower K (CentralExtension θ) (CentralExtension θ) :=
  ⟨fun _ _ _ ↦ by ext <;> simp [smul_mul_assoc]⟩
instance instSMulCommClass [SMulCommClass K A A] :
    SMulCommClass K (CentralExtension θ) (CentralExtension θ) :=
  ⟨fun _ _ _ ↦ by ext <;> simp [mul_smul_comm]⟩

variable (θ) in
/-- Canonical `K`-linear equivalence `CentralExtension θ ≃ₗ[K] A × V`. -/
def toProd : CentralExtension θ ≃ₗ[K] A × V where
  toFun x := (x.fst, x.snd); invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] theorem toProd_apply (x : CentralExtension θ) : toProd θ x = (x.fst, x.snd) := by rfl
@[simp] theorem toProd_symm_apply (p : A × V) : (toProd θ).symm p = ⟨p.1, p.2⟩ := by rfl

variable (θ) in
/-- Canonical projection `CentralExtension θ →ₙₐ[K] A` onto the base algebra. -/
def projFst : CentralExtension θ →ₙₐ[K] A where
  toFun x := x.fst; map_smul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; map_mul' _ _ := rfl

@[simp] theorem projFst_apply (x : CentralExtension θ) : projFst θ x = x.fst := by rfl
theorem projFst_surjective : Function.Surjective (projFst θ) := fun a ↦ ⟨⟨a, 0⟩, rfl⟩
end Base

instance instFiniteDimensional {K A V : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [AddCommGroup V] [Module K V] {θ : A →ₗ[K] A →ₗ[K] V}
    [FiniteDimensional K A] [FiniteDimensional K V] :
    FiniteDimensional K (CentralExtension θ) := (toProd θ).symm.finiteDimensional

theorem finrank {K A V : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [AddCommGroup V] [Module K V] {θ : A →ₗ[K] A →ₗ[K] V}
    [FiniteDimensional K A] [FiniteDimensional K V] :
    Module.finrank K (CentralExtension θ) = Module.finrank K A + Module.finrank K V := by
  rw [(toProd θ).finrank_eq, Module.finrank_prod]

section LeftPreLie
variable {K A V : Type*} [CommRing K] [LeftPreLieRing A] [LeftPreLieAlgebra K A]
  [AddCommGroup V] [Module K V] {θ : A →ₗ[K] A →ₗ[K] V}

/-- `A_θ` is a left-symmetric algebra if and only if `θ ∈ Z²_L(A, V)`. -/
theorem isLeftSymmetric_iff :
    LinearMap.IsLeftSymmetric (LinearMap.mul K (CentralExtension θ)) ↔ θ ∈ cocycles K A V := by
  simp only [LinearMap.isLeftSymmetric_iff, LinearMap.mul_apply', mem_cocycles_iff]
  refine ⟨fun h x y z ↦ by simpa using congrArg CentralExtension.snd (h ⟨x, 0⟩ ⟨y, 0⟩ ⟨z, 0⟩),
    fun h x y z ↦ CentralExtension.ext (by
      simpa [associator_apply] using LeftPreLieRing.assoc_symm x.fst y.fst z.fst)
      (h x.fst y.fst z.fst)⟩

/-- Left pre-Lie ring structure on `CentralExtension θ` when `θ ∈ Z²_L(A, V)`. -/
@[instance_reducible]
def leftPreLieRing (hθ : θ ∈ cocycles K A V) : LeftPreLieRing (CentralExtension θ) where
  assoc_symm' x y z := ((isLeftSymmetric_iff (θ := θ)).mpr hθ) x y z

/-- Left pre-Lie `K`-algebra structure on `CentralExtension θ` when `θ ∈ Z²_L(A, V)`. -/
@[instance_reducible]
def leftPreLieAlgebra (hθ : θ ∈ cocycles K A V) :
    @LeftPreLieAlgebra K _ (CentralExtension θ) (leftPreLieRing hθ) :=
  @LeftPreLieAlgebra.mk K _ (CentralExtension θ) (leftPreLieRing hθ) _ _ _
end LeftPreLie
end CentralExtension

section Annihilator
/-- Annihilator `Ann(θ) = {x ∈ A | ∀ y, θ x y = 0 ∧ θ y x = 0}` of a bilinear map `θ`. -/
def annihilatorBilin (K : Type*) {A V : Type*} [CommRing K] [AddCommGroup A] [Module K A]
    [AddCommGroup V] [Module K V] (θ : A →ₗ[K] A →ₗ[K] V) : Submodule K A where
  carrier := {x | ∀ y : A, θ x y = 0 ∧ θ y x = 0}
  add_mem' ha hb y := ⟨by simp [(ha y).1, (hb y).1], by simp [(ha y).2, (hb y).2]⟩
  zero_mem' y := by simp
  smul_mem' _ _ hx y := ⟨by simp [(hx y).1], by simp [(hx y).2]⟩

@[simp] theorem mem_annihilatorBilin_iff {K A V : Type*} [CommRing K] [AddCommGroup A]
    [Module K A] [AddCommGroup V] [Module K V] {θ : A →ₗ[K] A →ₗ[K] V} {x : A} :
    x ∈ annihilatorBilin K θ ↔ ∀ y : A, θ x y = 0 ∧ θ y x = 0 := by rfl

section AlgAnn
variable (K : Type*) {A V : Type*} [CommRing K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] [AddCommGroup V] [Module K V]

theorem annihilator_le_annihilatorBilin_coboundary (f : A →ₗ[K] V) :
    NonAssocAlgebra.annihilator K A ≤ annihilatorBilin K (coboundaryHom K A V f) := by
  intro x hx y; rw [NonAssocAlgebra.mem_annihilator_iff] at hx
  simp only [coboundaryHom_apply, (hx y).1, (hx y).2, map_zero, and_self]

theorem mem_annihilator_centralExtension_iff (θ : A →ₗ[K] A →ₗ[K] V) (z : CentralExtension θ) :
    z ∈ NonAssocAlgebra.annihilator K (CentralExtension θ) ↔
      z.fst ∈ annihilatorBilin K θ ∧ z.fst ∈ NonAssocAlgebra.annihilator K A := by
  simp only [NonAssocAlgebra.mem_annihilator_iff, mem_annihilatorBilin_iff,
    CentralExtension.ext_iff, CentralExtension.mul_fst, CentralExtension.mul_snd,
    CentralExtension.zero_fst, CentralExtension.zero_snd]
  exact ⟨fun hz ↦ ⟨fun y ↦ ⟨(hz ⟨y, 0⟩).1.2, (hz ⟨y, 0⟩).2.2⟩,
      fun y ↦ ⟨(hz ⟨y, 0⟩).1.1, (hz ⟨y, 0⟩).2.1⟩⟩,
    fun ⟨hθ, hA⟩ y ↦ ⟨⟨(hA y.fst).1, (hθ y.fst).1⟩, ⟨(hA y.fst).2, (hθ y.fst).2⟩⟩⟩

private lemma annihilator_centralExtension_eq_fst_zero {θ : A →ₗ[K] A →ₗ[K] V}
    (hAnn : annihilatorBilin K θ ⊓ NonAssocAlgebra.annihilator K A = ⊥) (z : CentralExtension θ) :
    z ∈ NonAssocAlgebra.annihilator K (CentralExtension θ) ↔ z.fst = 0 := by
  rw [mem_annihilator_centralExtension_iff K]
  exact ⟨fun ⟨h1, h2⟩ ↦ (Submodule.mem_bot K).mp (hAnn ▸ ⟨h1, h2⟩),
    fun h ↦ h ▸ ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩

/-- `Ann(A_θ) = (Ann(θ) ⊓ Ann(A)) ⊕ V` inside `A × V`. -/
theorem annihilator_centralExtension (θ : A →ₗ[K] A →ₗ[K] V) :
    (NonAssocAlgebra.annihilator K (CentralExtension θ)).map
        (CentralExtension.toProd θ).toLinearMap =
      (annihilatorBilin K θ ⊓ NonAssocAlgebra.annihilator K A).prod ⊤ := by
  ext ⟨x, v⟩; simp only [Submodule.mem_map, LinearEquiv.coe_coe, CentralExtension.toProd_apply,
    Submodule.mem_prod, Submodule.mem_inf, Submodule.mem_top, and_true]
  exact ⟨fun ⟨z, hz, heq⟩ ↦ by
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
      exact (mem_annihilator_centralExtension_iff K θ z).mp hz,
    fun h ↦ ⟨⟨x, v⟩, (mem_annihilator_centralExtension_iff K θ ⟨x, v⟩).mpr h, rfl⟩⟩
end AlgAnn
end Annihilator

/-! ### 4. Lemma 1: Annihilator Quotient and Central Extension Decomposition -/

section Lemma1
section QuotientDef
variable (K A : Type*) [CommRing K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Quotient algebra `A / Ann(A)` as a non-unital non-associative `K`-algebra. -/
@[ext] structure AnnihilatorQuotient where
  /-- Underlying vector in `A ⧸ NonAssocAlgebra.annihilator K A`. -/
  val : A ⧸ NonAssocAlgebra.annihilator K A

namespace AnnihilatorQuotient
private def mulLeftQ (x : A) :
    (A ⧸ NonAssocAlgebra.annihilator K A) →ₗ[K] (A ⧸ NonAssocAlgebra.annihilator K A) :=
  (NonAssocAlgebra.annihilator K A).liftQ
    ((NonAssocAlgebra.annihilator K A).mkQ.comp (LinearMap.mulLeft K x))
    (fun _ hy ↦ by simp [((NonAssocAlgebra.mem_annihilator_iff).mp hy x).2])

/-- Induced bilinear multiplication on `A ⧸ NonAssocAlgebra.annihilator K A`. -/
def mulBilin :
    (A ⧸ NonAssocAlgebra.annihilator K A) →ₗ[K]
      (A ⧸ NonAssocAlgebra.annihilator K A) →ₗ[K] (A ⧸ NonAssocAlgebra.annihilator K A) :=
  (NonAssocAlgebra.annihilator K A).liftQ
    { toFun := mulLeftQ K A
      map_add' := fun _ _ ↦ Submodule.linearMap_qext _ <| by ext y; simp [mulLeftQ, add_mul]
      map_smul' := fun _ _ ↦ Submodule.linearMap_qext _ <| by
        ext y; simp [mulLeftQ, smul_mul_assoc] }
    (fun _ hx ↦ by
      rw [LinearMap.mem_ker]; apply Submodule.linearMap_qext; ext y
      simp [mulLeftQ, ((NonAssocAlgebra.mem_annihilator_iff).mp hx y).1])

variable {K A}
instance instZero : Zero (AnnihilatorQuotient K A) := ⟨⟨0⟩⟩
instance instInhabited : Inhabited (AnnihilatorQuotient K A) := ⟨0⟩
instance instAdd : Add (AnnihilatorQuotient K A) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance instNeg : Neg (AnnihilatorQuotient K A) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance instSub : Sub (AnnihilatorQuotient K A) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance instSMulNat : SMul ℕ (AnnihilatorQuotient K A) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance instSMulInt : SMul ℤ (AnnihilatorQuotient K A) := ⟨fun z x ↦ ⟨z • x.val⟩⟩
instance instSMul : SMul K (AnnihilatorQuotient K A) := ⟨fun r x ↦ ⟨r • x.val⟩⟩
instance instMul : Mul (AnnihilatorQuotient K A) := ⟨fun x y ↦ ⟨mulBilin K A x.val y.val⟩⟩

@[simp] theorem zero_val : (0 : AnnihilatorQuotient K A).val = 0 := rfl
@[simp] theorem add_val (x y : AnnihilatorQuotient K A) : (x + y).val = x.val + y.val := rfl
@[simp] theorem neg_val (x : AnnihilatorQuotient K A) : (-x).val = -x.val := rfl
@[simp] theorem sub_val (x y : AnnihilatorQuotient K A) : (x - y).val = x.val - y.val := rfl
@[simp] theorem smul_val (r : K) (x : AnnihilatorQuotient K A) : (r • x).val = r • x.val := rfl
@[simp] theorem mul_val (x y : AnnihilatorQuotient K A) :
    (x * y).val = mulBilin K A x.val y.val := rfl

instance instAddCommGroup : AddCommGroup (AnnihilatorQuotient K A) :=
  Function.Injective.addCommGroup AnnihilatorQuotient.val (fun _ _ ↦ AnnihilatorQuotient.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModule : Module K (AnnihilatorQuotient K A) :=
  Function.Injective.module K ⟨⟨AnnihilatorQuotient.val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ AnnihilatorQuotient.ext) (fun _ _ ↦ rfl)
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (AnnihilatorQuotient K A) where
  left_distrib _ _ _ := by ext; simp [map_add]
  right_distrib _ _ _ := by ext; simp [map_add]
  zero_mul _ := by ext; simp
  mul_zero _ := by ext; simp
instance instIsScalarTower : IsScalarTower K (AnnihilatorQuotient K A) (AnnihilatorQuotient K A) :=
  ⟨fun _ _ _ ↦ by ext; simp [map_smul]⟩
instance instSMulCommClass : SMulCommClass K (AnnihilatorQuotient K A) (AnnihilatorQuotient K A) :=
  ⟨fun _ _ _ ↦ by ext; simp [map_smul]⟩

variable (K A) in
/-- Canonical `K`-linear equivalence `AnnihilatorQuotient K A ≃ₗ[K] A ⧸ Ann(A)`. -/
def toQuotient : AnnihilatorQuotient K A ≃ₗ[K] (A ⧸ NonAssocAlgebra.annihilator K A) where
  toFun := val; invFun v := ⟨v⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

variable (K A) in
/-- Quotient homomorphism `A →ₙₐ[K] AnnihilatorQuotient K A`. -/
def mkAlgHom : A →ₙₐ[K] AnnihilatorQuotient K A where
  toFun x := ⟨(NonAssocAlgebra.annihilator K A).mkQ x⟩
  map_smul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; map_mul' _ _ := rfl

@[simp] theorem mkAlgHom_val (x : A) :
    (mkAlgHom K A x).val = (NonAssocAlgebra.annihilator K A).mkQ x := by rfl
theorem mkAlgHom_surjective : Function.Surjective (mkAlgHom K A) := fun q ↦ by
  obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ q.val; exact ⟨x, AnnihilatorQuotient.ext hx⟩
@[simp] theorem mkAlgHom_eq_zero_iff (x : A) :
    mkAlgHom K A x = 0 ↔ x ∈ NonAssocAlgebra.annihilator K A := by
  rw [AnnihilatorQuotient.ext_iff, mkAlgHom_val, zero_val, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]

variable (K A) in
/-- First isomorphism theorem for `AnnihilatorQuotient K A`. -/
noncomputable def equivOfSurjective {B : Type*} [NonUnitalNonAssocRing B] [Module K B]
    (f : A →ₙₐ[K] B) (hsurj : Function.Surjective f)
    (hker : ∀ x : A, f x = 0 ↔ x ∈ NonAssocAlgebra.annihilator K A) :
    AnnihilatorQuotient K A ≃ₙₐ[K] B :=
  let fL : A →ₗ[K] B := { toFun := f, map_add' := map_add f, map_smul' := map_smul f }
  have hkerL : NonAssocAlgebra.annihilator K A ≤ LinearMap.ker fL := fun x hx ↦ (hker x).mpr hx
  let g := (NonAssocAlgebra.annihilator K A).liftQ fL hkerL
  let e : (A ⧸ NonAssocAlgebra.annihilator K A) ≃ₗ[K] B := LinearEquiv.ofBijective g
    ⟨by dsimp only [g]; rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot]
        exact fun x hx ↦ (hker x).mp hx,
     fun b ↦ let ⟨a, ha⟩ := hsurj b
       ⟨(NonAssocAlgebra.annihilator K A).mkQ a, by simpa [g, fL] using ha⟩⟩
  { toFun := fun q ↦ e q.val, invFun := fun b ↦ ⟨e.symm b⟩
    left_inv := fun q ↦ AnnihilatorQuotient.ext (e.symm_apply_apply q.val)
    right_inv := e.apply_symm_apply, map_add' := fun p q ↦ map_add e p.val q.val
    map_smul' := fun r p ↦ map_smul e r p.val
    map_mul' := fun p q ↦ by
      obtain ⟨x, rfl⟩ := mkAlgHom_surjective p; obtain ⟨y, rfl⟩ := mkAlgHom_surjective q
      exact map_mul f x y }
end AnnihilatorQuotient
end QuotientDef

instance AnnihilatorQuotient.instLeftPreLieRing (K A : Type*) [CommRing K] [LeftPreLieRing A]
    [LeftPreLieAlgebra K A] : LeftPreLieRing (AnnihilatorQuotient K A) where
  assoc_symm' p q r := by
    obtain ⟨x, rfl⟩ := AnnihilatorQuotient.mkAlgHom_surjective p
    obtain ⟨y, rfl⟩ := AnnihilatorQuotient.mkAlgHom_surjective q
    obtain ⟨z, rfl⟩ := AnnihilatorQuotient.mkAlgHom_surjective r
    simp only [associator_apply, ← map_mul, ← map_sub]
    exact congrArg (AnnihilatorQuotient.mkAlgHom K A) (LeftPreLieRing.assoc_symm x y z)

instance AnnihilatorQuotient.instLeftPreLieAlgebra (K A : Type*) [CommRing K] [LeftPreLieRing A]
    [LeftPreLieAlgebra K A] : LeftPreLieAlgebra K (AnnihilatorQuotient K A) where

theorem AnnihilatorQuotient.finrank (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A] :
    Module.finrank K (AnnihilatorQuotient K A) =
      Module.finrank K A - Module.finrank K (NonAssocAlgebra.annihilator K A) := by
  rw [(AnnihilatorQuotient.toQuotient K A).finrank_eq]
  have h := Submodule.finrank_quotient_add_finrank (NonAssocAlgebra.annihilator K A); omega

/-- **Lemma 1 (Uniqueness, `main.tex:243-256`)**: if `A ≃ₙₐ[K] B_ϑ` with
`Ann(B) ⊓ Ann(ϑ) = ⊥`, then `A / Ann(A) ≃ₙₐ[K] B`. -/
noncomputable def equivAnnihilatorQuotientOfCentralExtension {K A B W : Type*} [CommRing K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [NonUnitalNonAssocRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    [AddCommGroup W] [Module K W] {ϑ : B →ₗ[K] B →ₗ[K] W}
    (hAnn : NonAssocAlgebra.annihilator K B ⊓ annihilatorBilin K ϑ = ⊥)
    (e : A ≃ₙₐ[K] CentralExtension ϑ) : AnnihilatorQuotient K A ≃ₙₐ[K] B :=
  AnnihilatorQuotient.equivOfSurjective K A
    ((CentralExtension.projFst ϑ).comp e.toNonUnitalAlgHom)
    (CentralExtension.projFst_surjective.comp e.surjective) fun x ↦ by
      have hfst : (e x).fst = 0 ↔ e x ∈ NonAssocAlgebra.annihilator K (CentralExtension ϑ) := by
        rw [annihilator_centralExtension_eq_fst_zero K (inf_comm (annihilatorBilin K ϑ) _ ▸ hAnn)]
      change (e x).fst = 0 ↔ _; rw [hfst, ← NonAssocAlgebra.annihilator_map e]
      exact ⟨fun h ↦ by rcases Submodule.mem_map.mp h with ⟨y, hy, hyx⟩; exact e.injective hyx ▸ hy,
        Submodule.mem_map_of_mem⟩

section Lemma1Proof
universe u

/-- **Lemma 1 (Existence, `main.tex:243-256`)**: over a field `K`, any left-symmetric algebra `A`
is isomorphic to a central extension of `A' = A / Ann(A)` by `V = Ann(A)` with
`Ann(A') ⊓ Ann(θ) = ⊥`. -/
theorem exists_centralExtension_annihilatorQuotient (K A : Type*) [Field K] [LeftPreLieRing A]
    [LeftPreLieAlgebra K A] :
    ∃ θ : AnnihilatorQuotient K A →ₗ[K] AnnihilatorQuotient K A →ₗ[K]
        NonAssocAlgebra.annihilator K A,
      θ ∈ cocycles K (AnnihilatorQuotient K A) (NonAssocAlgebra.annihilator K A) ∧
      NonAssocAlgebra.annihilator K (AnnihilatorQuotient K A) ⊓ annihilatorBilin K θ = ⊥ ∧
      Nonempty (A ≃ₙₐ[K] CentralExtension θ) := by
  classical
  let I := NonAssocAlgebra.annihilator K A
  obtain ⟨A₀, hCompl⟩ := Submodule.exists_isCompl I
  let eCompl := I.quotientEquivOfIsCompl A₀ hCompl
  let s : AnnihilatorQuotient K A →ₗ[K] A :=
    A₀.subtype.comp (eCompl.toLinearMap.comp (AnnihilatorQuotient.toQuotient K A).toLinearMap)
  have hs_mk (q : AnnihilatorQuotient K A) : AnnihilatorQuotient.mkAlgHom K A (s q) = q :=
    AnnihilatorQuotient.ext <| eCompl.injective <|
      Submodule.quotientEquivOfIsCompl_apply_mk_right hCompl (eCompl q.val)
  have hθ_mem (q₁ q₂ : AnnihilatorQuotient K A) : s q₁ * s q₂ - s (q₁ * q₂) ∈ I := by
    rw [← AnnihilatorQuotient.mkAlgHom_eq_zero_iff, map_sub, map_mul, hs_mk, hs_mk, hs_mk,
      sub_self]
  let θ : AnnihilatorQuotient K A →ₗ[K] AnnihilatorQuotient K A →ₗ[K] I :=
    LinearMap.mk₂ K (fun q₁ q₂ ↦ ⟨s q₁ * s q₂ - s (q₁ * q₂), hθ_mem q₁ q₂⟩)
      (fun _ _ _ ↦ Subtype.ext <| by simp [add_mul]; abel)
      (fun _ _ _ ↦ Subtype.ext <| by simp [smul_mul_assoc, smul_sub])
      (fun _ _ _ ↦ Subtype.ext <| by simp [mul_add]; abel)
      (fun _ _ _ ↦ Subtype.ext <| by simp [mul_smul_comm, smul_sub])
  let Φ : CentralExtension θ ≃ₙₐ[K] A :=
    { toFun := fun p ↦ s p.fst + p.snd.1
      invFun := fun a ↦ ⟨AnnihilatorQuotient.mkAlgHom K A a,
        ⟨a - s (AnnihilatorQuotient.mkAlgHom K A a),
          by rw [← AnnihilatorQuotient.mkAlgHom_eq_zero_iff, map_sub, hs_mk, sub_self]⟩⟩
      left_inv := fun p ↦ by
        have hp2 : AnnihilatorQuotient.mkAlgHom K A (p.snd : A) = 0 :=
          (AnnihilatorQuotient.mkAlgHom_eq_zero_iff (p.snd : A)).mpr p.snd.2
        ext <;> simp [map_add, hs_mk, hp2]
      right_inv := fun _ ↦ add_sub_cancel _ _
      map_add' := fun _ _ ↦ by simp [map_add]; abel
      map_smul' := fun _ _ ↦ by simp [map_smul, smul_add]
      map_mul' := fun p q ↦ by
        have hp := (NonAssocAlgebra.mem_annihilator_iff.mp p.snd.2)
        have hq := (NonAssocAlgebra.mem_annihilator_iff.mp q.snd.2)
        change s (p.fst * q.fst) + (s p.fst * s q.fst - s (p.fst * q.fst)) =
          (s p.fst + p.snd.1) * (s q.fst + q.snd.1)
        rw [add_mul, mul_add, mul_add, (hp (s q.fst)).1, (hp q.snd.1).1, (hq (s p.fst)).2]; abel }
  refine ⟨θ, ?_, ?_, ⟨Φ.symm⟩⟩
  · rw [← CentralExtension.isLeftSymmetric_iff]; intro x y z; apply Φ.injective
    simp only [LinearMap.mulAssociator_apply, LinearMap.mul_apply', map_sub, map_mul]
    exact LeftPreLieRing.assoc_symm (Φ x) (Φ y) (Φ z)
  · rw [eq_bot_iff]; intro q ⟨hqA, hqθ⟩
    have hz : (⟨q, 0⟩ : CentralExtension θ) ∈ NonAssocAlgebra.annihilator K (CentralExtension θ) :=
      (mem_annihilator_centralExtension_iff K θ ⟨q, 0⟩).mpr ⟨hqθ, hqA⟩
    rw [Submodule.mem_bot, ← hs_mk q, AnnihilatorQuotient.mkAlgHom_eq_zero_iff]
    simpa [Φ] using (NonAssocAlgebra.annihilator_map Φ ▸ Submodule.mem_map_of_mem hz :
      Φ ⟨q, 0⟩ ∈ NonAssocAlgebra.annihilator K A)

/-- **Lemma 1 (Combined, `main.tex:243-256`)**: for a finite-dimensional left-symmetric algebra `A`
with `dim(Ann(A)) = m ≠ 0`, `A'` has dimension `n - m` and `V` has dimension `m`. -/
theorem lemma1_annihilator_decomposition {K : Type*} {A : Type u} [Field K] [LeftPreLieRing A]
    [LeftPreLieAlgebra K A] [FiniteDimensional K A]
    (_hm : Module.finrank K (NonAssocAlgebra.annihilator K A) ≠ 0) :
    ∃ (A' : Type u) (_ : LeftPreLieRing A') (_ : LeftPreLieAlgebra K A')
        (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (θ : A' →ₗ[K] A' →ₗ[K] V),
      Module.finrank K A' =
        Module.finrank K A - Module.finrank K (NonAssocAlgebra.annihilator K A) ∧
      Module.finrank K V = Module.finrank K (NonAssocAlgebra.annihilator K A) ∧
      θ ∈ cocycles K A' V ∧ NonAssocAlgebra.annihilator K A' ⊓ annihilatorBilin K θ = ⊥ ∧
      Nonempty (A ≃ₙₐ[K] CentralExtension θ) ∧ Nonempty (AnnihilatorQuotient K A ≃ₙₐ[K] A') := by
  obtain ⟨θ, hθ, hAnn, ⟨e⟩⟩ := exists_centralExtension_annihilatorQuotient K A
  exact ⟨AnnihilatorQuotient K A, inferInstance, inferInstance,
    NonAssocAlgebra.annihilator K A, inferInstance, inferInstance, θ,
    AnnihilatorQuotient.finrank K A, rfl, hθ, hAnn, ⟨e⟩, ⟨NonUnitalAlgEquiv.refl K _⟩⟩
end Lemma1Proof
end Lemma1

/-! ### 5. Definition 2: Annihilator Components and Non-Split Central Extensions -/

section NonSplit
section Defs
variable (K A : Type*) [CommRing K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- `I ≤ Ann(A)` is an annihilator component of `A` if `A = A₀ ⊕ I` for a subalgebra `A₀`. -/
def IsAnnihilatorComponent (I : Submodule K A) : Prop :=
  I ≤ NonAssocAlgebra.annihilator K A ∧ ∃ A₀ : NonUnitalSubalgebra K A, IsCompl A₀.toSubmodule I

/-- `A` has a nonzero annihilator component if `∃ I ≠ ⊥` which is an annihilator component. -/
def HasAnnihilatorComponent : Prop :=
  ∃ I : Submodule K A, I ≠ ⊥ ∧ IsAnnihilatorComponent K A I

/-- `A` is a non-split central extension if it admits no nonzero annihilator component. -/
def IsNonSplitCentralExtension : Prop := ¬ HasAnnihilatorComponent K A

@[simp] theorem isAnnihilatorComponent_iff (I : Submodule K A) :
    IsAnnihilatorComponent K A I ↔
      I ≤ NonAssocAlgebra.annihilator K A ∧
        ∃ A₀ : NonUnitalSubalgebra K A, IsCompl A₀.toSubmodule I := by rfl
@[simp] theorem hasAnnihilatorComponent_iff :
    HasAnnihilatorComponent K A ↔
      ∃ I : Submodule K A, I ≠ ⊥ ∧ IsAnnihilatorComponent K A I := by rfl
@[simp] theorem isNonSplitCentralExtension_iff :
    IsNonSplitCentralExtension K A ↔ ¬ HasAnnihilatorComponent K A := by rfl
end Defs

private lemma hasAnnihilatorComponent_mp {K A B : Type*} [CommRing K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [NonUnitalNonAssocRing B]
    [Module K B] [IsScalarTower K B B] [SMulCommClass K B B] (f : A ≃ₙₐ[K] B)
    (h : HasAnnihilatorComponent K A) : HasAnnihilatorComponent K B := by
  rcases h with ⟨I, hIne, hIle, A₀, hCompl⟩
  let fL := (NonAssocAlgebra.toLinearEquiv f).toLinearMap
  refine ⟨I.map fL, fun hbot ↦
      hIne ((Submodule.map_eq_bot_iff (e := NonAssocAlgebra.toLinearEquiv f)).mp hbot),
    (NonAssocAlgebra.annihilator_map f ▸ Submodule.map_mono hIle),
    A₀.map f.toNonUnitalAlgHom, ?_⟩
  have hmap : (A₀.map f.toNonUnitalAlgHom).toSubmodule = A₀.toSubmodule.map fL :=
    Submodule.ext fun _ ↦ ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩⟩
  rw [hmap, isCompl_iff, disjoint_iff, codisjoint_iff]
  exact ⟨by rw [← Submodule.map_inf _ (NonAssocAlgebra.toLinearEquiv f).injective,
      hCompl.disjoint.eq_bot, Submodule.map_bot],
    by rw [← Submodule.map_sup, hCompl.sup_eq_top, Submodule.map_top,
      LinearEquiv.range (NonAssocAlgebra.toLinearEquiv f)]⟩

theorem hasAnnihilatorComponent_congr {K A B : Type*} [CommRing K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [NonUnitalNonAssocRing B]
    [Module K B] [IsScalarTower K B B] [SMulCommClass K B B] (e : A ≃ₙₐ[K] B) :
    HasAnnihilatorComponent K A ↔ HasAnnihilatorComponent K B :=
  ⟨hasAnnihilatorComponent_mp e, hasAnnihilatorComponent_mp e.symm⟩
end NonSplit

/-! ### 6. Coordinate Decomposition and Linear Independence Criterion -/

section Coordinates
variable {K A V : Type*}

section RingCoords
variable [CommRing K] [AddCommGroup A] [Module K A] [AddCommGroup V] [Module K V]

/-- Coordinate bilinear form `θ_i(x, y) = e.coord i (θ x y)` along a basis `e` of `V`. -/
noncomputable def coordCocycle {s : ℕ} (e : Module.Basis (Fin s) K V)
    (θ : A →ₗ[K] A →ₗ[K] V) (i : Fin s) : A →ₗ[K] A →ₗ[K] K where
  toFun x := (e.coord i).comp (θ x)
  map_add' _ _ := by ext y; simp
  map_smul' _ _ := by ext y; simp

@[simp] theorem coordCocycle_apply {s : ℕ} (e : Module.Basis (Fin s) K V)
    (θ : A →ₗ[K] A →ₗ[K] V) (i : Fin s) (x y : A) :
    coordCocycle e θ i x y = e.coord i (θ x y) := by rfl

theorem sum_coordCocycle_smul {s : ℕ} (e : Module.Basis (Fin s) K V)
    (θ : A →ₗ[K] A →ₗ[K] V) (x y : A) :
    ∑ i : Fin s, coordCocycle e θ i x y • e i = θ x y := by
  simp [coordCocycle_apply, Module.Basis.coord_apply]

private lemma sum_apply_coordCocycle {s : ℕ} (e : Module.Basis (Fin s) K V)
    (α : V →ₗ[K] K) (θ : A →ₗ[K] A →ₗ[K] V) (x y : A) :
    ∑ i : Fin s, α (e i) * coordCocycle e θ i x y = α (θ x y) := by
  conv_rhs => rw [← sum_coordCocycle_smul e θ x y, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

theorem annihilatorBilin_eq_iInf_coord {s : ℕ} (e : Module.Basis (Fin s) K V)
    (θ : A →ₗ[K] A →ₗ[K] V) :
    annihilatorBilin K θ = ⨅ i : Fin s, annihilatorBilin K (coordCocycle e θ i) := by
  ext x; simp only [Submodule.mem_iInf, mem_annihilatorBilin_iff, coordCocycle_apply]
  refine ⟨fun hx i y ↦ ⟨by simp [(hx y).1], by simp [(hx y).2]⟩, fun hx y ↦ ⟨?_, ?_⟩⟩
  · rw [← e.sum_repr (θ x y)]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [← Module.Basis.coord_apply, (hx i y).1, zero_smul]
  · rw [← e.sum_repr (θ y x)]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [← Module.Basis.coord_apply, (hx i y).2, zero_smul]
end RingCoords

section AlgCoords
variable [CommRing K] [NonUnitalNonAssocRing A] [Module K A] [AddCommGroup V] [Module K V]

theorem mem_cocycles_iff_coordCocycle {s : ℕ} (e : Module.Basis (Fin s) K V)
    (θ : A →ₗ[K] A →ₗ[K] V) :
    θ ∈ cocycles K A V ↔ ∀ i : Fin s, coordCocycle e θ i ∈ cocycles K A K := by
  simp only [mem_cocycles_iff, coordCocycle_apply]
  refine ⟨fun h i x y z ↦ by simpa only [map_sub] using congrArg (e.coord i) (h x y z),
    fun h x y z ↦ ?_⟩
  rw [← e.sum_repr (θ (x * y) z - θ x (y * z)), ← e.sum_repr (θ (y * x) z - θ y (x * z))]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [← Module.Basis.coord_apply, h i x y z]

theorem coordCocycle_mem_cocycles {s : ℕ} (e : Module.Basis (Fin s) K V)
    {θ : A →ₗ[K] A →ₗ[K] V} (hθ : θ ∈ cocycles K A V) (i : Fin s) :
    coordCocycle e θ i ∈ cocycles K A K := (mem_cocycles_iff_coordCocycle e θ).mp hθ i

theorem mem_coboundaries_iff_coordCocycle [IsScalarTower K A A] [SMulCommClass K A A]
    {s : ℕ} (e : Module.Basis (Fin s) K V) (θ : A →ₗ[K] A →ₗ[K] V) :
    θ ∈ coboundaries K A V ↔ ∀ i : Fin s, coordCocycle e θ i ∈ coboundaries K A K := by
  refine ⟨fun ⟨f, hf⟩ i ↦ ⟨(e.coord i).comp f, by rw [← hf]; ext x y; simp⟩, fun h ↦ ?_⟩
  choose f hf using h
  refine ⟨∑ i : Fin s, (LinearMap.toSpanSingleton K V (e i)).comp (f i), by
    ext x y; simp only [coboundaryHom_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply]
    have hsum (i : Fin s) : f i (x * y) = coordCocycle e θ i x y := by
      simpa using congrArg (fun φ : A →ₗ[K] A →ₗ[K] K ↦ φ x y) (hf i)
    simp_rw [hsum]; exact sum_coordCocycle_smul e θ x y⟩
end AlgCoords

section Criterion
variable [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] [AddCommGroup V] [Module K V]

private lemma exists_dual_eq_one_of_ne_zero {M : Type*} [AddCommGroup M] [Module K M]
    {z : M} (hz : z ≠ 0) : ∃ β : M →ₗ[K] K, β z = 1 := by
  obtain ⟨J, hJ⟩ := Submodule.exists_isCompl (Submodule.span K {z})
  let p := Submodule.projectionOnto (Submodule.span K {z}) J hJ
  let iso := LinearEquiv.toSpanNonzeroSingleton K M z hz
  refine ⟨iso.symm.toLinearMap.comp p, ?_⟩
  have hp : p z = ⟨z, Submodule.subset_span rfl⟩ :=
    Submodule.projectionOnto_apply_left hJ ⟨z, Submodule.subset_span rfl⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hp]
  exact (iso.symm_apply_eq).mpr (by simp [iso])

/-- Characterization (`main.tex:277-282`): when `Ann(θ) ⊓ Ann(A) = ⊥`, `A_θ` has a nonzero
annihilator component iff `[θ₁], ..., [θ_s]` are linearly dependent in `H²_L(A, K)`. -/
theorem hasAnnihilatorComponent_centralExtension_iff {s : ℕ} (e : Module.Basis (Fin s) K V)
    {θ : A →ₗ[K] A →ₗ[K] V} (hθ : θ ∈ cocycles K A V)
    (hAnn : annihilatorBilin K θ ⊓ NonAssocAlgebra.annihilator K A = ⊥) :
    HasAnnihilatorComponent K (CentralExtension θ) ↔
      ¬ LinearIndependent K
        (fun i : Fin s ↦ cohomMk K A K ⟨coordCocycle e θ i, coordCocycle_mem_cocycles e hθ i⟩) :=
  by
  classical
  constructor
  · rintro ⟨I, hIne, hIle, A₀, hCompl⟩
    obtain ⟨z, hzI, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIne
    have hzFst : z.fst = 0 := (annihilator_centralExtension_eq_fst_zero K hAnn z).mp (hIle hzI)
    obtain ⟨β, hβz⟩ := exists_dual_eq_one_of_ne_zero (K := K) (M := I)
      (z := ⟨z, hzI⟩) fun h ↦ hz0 (congrArg Subtype.val h)
    let Φ : CentralExtension θ →ₗ[K] K :=
      β.comp (Submodule.projectionOnto I A₀.toSubmodule hCompl.symm)
    have hΦA₀ (a : CentralExtension θ) (ha : a ∈ A₀) : Φ a = 0 := by
      simp [Φ, Submodule.projectionOnto_apply_right hCompl.symm ⟨a, ha⟩]
    have hΦz : Φ ⟨0, z.snd⟩ = 1 := by
      rw [show (⟨0, z.snd⟩ : CentralExtension θ) = z from CentralExtension.ext hzFst.symm rfl]
      simp [Φ, Submodule.projectionOnto_apply_left hCompl.symm ⟨z, hzI⟩, hβz]
    let α : V →ₗ[K] K :=
      Φ.comp ((CentralExtension.toProd θ).symm.toLinearMap.comp (LinearMap.inr K A V))
    let f : A →ₗ[K] K :=
      -Φ.comp ((CentralExtension.toProd θ).symm.toLinearMap.comp (LinearMap.inl K A V))
    have hcob (x y : A) : α (θ x y) = f (x * y) := by
      have hdec (u : CentralExtension θ) : ∃ a ∈ A₀, ∃ i ∈ I, u = a + i := by
        rcases Submodule.mem_sup.mp (hCompl.sup_eq_top ▸ Submodule.mem_top :
          u ∈ A₀.toSubmodule ⊔ I) with ⟨a, ha, i, hi, rfl⟩; exact ⟨a, ha, i, hi, rfl⟩
      obtain ⟨a₁, ha₁, i₁, hi₁, h₁⟩ := hdec ⟨x, 0⟩; obtain ⟨a₂, ha₂, i₂, hi₂, h₂⟩ := hdec ⟨y, 0⟩
      have hi₁A := NonAssocAlgebra.mem_annihilator_iff.mp (hIle hi₁)
      have hi₂A := NonAssocAlgebra.mem_annihilator_iff.mp (hIle hi₂)
      have hmul : (⟨x * y, θ x y⟩ : CentralExtension θ) = a₁ * a₂ := by
        calc (⟨x * y, θ x y⟩ : CentralExtension θ) = ⟨x, 0⟩ * ⟨y, 0⟩ := by ext <;> simp
          _ = (a₁ + i₁) * (a₂ + i₂) := by rw [← h₁, ← h₂]
          _ = a₁ * a₂ := by
            rw [add_mul, mul_add, mul_add, (hi₂A a₁).2, (hi₁A a₂).1, (hi₁A i₂).1]; abel
      have hzero : Φ ⟨x * y, θ x y⟩ = 0 := hΦA₀ _ (hmul ▸ A₀.mul_mem ha₁ ha₂)
      rw [show (⟨x * y, θ x y⟩ : CentralExtension θ) = ⟨x * y, 0⟩ + ⟨0, θ x y⟩ by ext <;> simp,
        map_add] at hzero
      exact eq_neg_of_add_eq_zero_right hzero
    let c : Fin s → K := fun i ↦ α (e i)
    have hne0 : ∃ i : Fin s, c i ≠ 0 := by
      by_contra hz'; push Not at hz'
      have hα0 : α z.snd = 0 := by
        rw [← e.sum_repr z.snd, map_sum]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [map_smul, smul_eq_mul, show α (e i) = c i from rfl, hz' i, mul_zero]
      exact zero_ne_one (hα0.symm.trans hΦz)
    rw [Fintype.linearIndependent_iff]; intro hlin
    have hsum0 : (∑ i : Fin s, c i • cohomMk K A K
        ⟨coordCocycle e θ i, coordCocycle_mem_cocycles e hθ i⟩) = 0 := by
      simp_rw [← map_smul]; rw [← map_sum, cohomMk_eq_zero_iff]
      refine ⟨f, by ext x y; simp [← hcob x y, ← sum_apply_coordCocycle e α θ x y, c]⟩
    obtain ⟨i₀, hi₀⟩ := hne0; exact hi₀ (hlin c hsum0 i₀)
  · intro hdep
    rw [Fintype.linearIndependent_iff] at hdep; push Not at hdep
    obtain ⟨c, hsum0, i₀, hi₀⟩ := hdep
    simp_rw [← map_smul] at hsum0; rw [← map_sum, cohomMk_eq_zero_iff] at hsum0
    rcases hsum0 with ⟨f, hf⟩; let α : V →ₗ[K] K := e.constr K c
    have hαθ (x y : A) : α (θ x y) = f (x * y) := by
      have hfxy := congrArg (fun φ : A →ₗ[K] A →ₗ[K] K ↦ φ x y) hf
      rw [← sum_apply_coordCocycle e α θ x y]
      simp only [α, e.constr_basis K c]
      simpa using hfxy.symm
    let v₀ : V := (c i₀)⁻¹ • e i₀
    have hv₀ : α v₀ = 1 := by simp [v₀, α, inv_mul_cancel₀ hi₀]
    let z₀ : CentralExtension θ := ⟨0, v₀⟩
    have hz₀_ne : z₀ ≠ 0 := fun h ↦ zero_ne_one <| by
      have hv : v₀ = 0 := congrArg CentralExtension.snd h; rw [← hv₀, hv, map_zero]
    let I : Submodule K (CentralExtension θ) := Submodule.span K {z₀}
    let A₀ : NonUnitalSubalgebra K (CentralExtension θ) :=
      { carrier := {p | α p.snd = f p.fst}
        add_mem' := fun {p q} hp hq ↦ by simp only [Set.mem_ofPred_eq] at hp hq ⊢; simp [hp, hq]
        zero_mem' := by simp
        mul_mem' := fun {p q} _ _ ↦ by simp [hαθ]
        smul_mem' := fun r {p} hp ↦ by simp only [Set.mem_ofPred_eq] at hp ⊢; simp [hp] }
    refine ⟨I, Submodule.span_singleton_eq_bot.not.mpr hz₀_ne, ?_, A₀, ?_⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
        mem_annihilator_centralExtension_iff]
      exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    · rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
      refine ⟨fun p ⟨hpA₀, hpI⟩ ↦ ?_, fun p _ ↦ ?_⟩
      · rcases Submodule.mem_span_singleton.mp hpI with ⟨t, rfl⟩
        have hEq : α (t • z₀).snd = f (t • z₀).fst := hpA₀
        simp only [CentralExtension.smul_snd, CentralExtension.smul_fst, z₀, smul_zero, map_zero,
          map_smul, smul_eq_mul, hv₀, mul_one] at hEq
        simp [hEq]
      · rw [← sub_add_cancel p ((α p.snd - f p.fst) • z₀)]
        refine Submodule.add_mem_sup ?_ (Submodule.smul_mem I _ (Submodule.subset_span rfl))
        change α _ = f _
        simp only [CentralExtension.sub_snd, CentralExtension.smul_snd,
          CentralExtension.sub_fst, CentralExtension.smul_fst, z₀, smul_zero, sub_zero,
          map_sub, map_smul, smul_eq_mul, hv₀, mul_one]; ring
end Criterion
end Coordinates

/-! ### 7. Grassmannian `T_s(A)`, Orbit Equivalence, and Lemma 3 -/

section GrassmannianAndLemma3
variable {K A V : Type*}

section OrbitSetup
variable (K A) [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Annihilator in `A` of a cohomology subspace `W ≤ H²_L(A, K)`, intersected with `Ann(A)`. -/
def cohomAnnihilator (W : Submodule K (SecondCohomology K A K)) : Submodule K A where
  carrier := {x | x ∈ NonAssocAlgebra.annihilator K A ∧
    ∀ θ : cocycles K A K, cohomMk K A K θ ∈ W → x ∈ annihilatorBilin K θ.1}
  add_mem' ha hb := ⟨(NonAssocAlgebra.annihilator K A).add_mem ha.1 hb.1,
    fun θ hθ ↦ (annihilatorBilin K θ.1).add_mem (ha.2 θ hθ) (hb.2 θ hθ)⟩
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ ↦ Submodule.zero_mem _⟩
  smul_mem' r {_} hx := ⟨(NonAssocAlgebra.annihilator K A).smul_mem r hx.1,
    fun θ hθ ↦ (annihilatorBilin K θ.1).smul_mem r (hx.2 θ hθ)⟩

variable {K A} in
theorem mem_cohomAnnihilator_iff {W : Submodule K (SecondCohomology K A K)} {x : A} :
    x ∈ cohomAnnihilator K A W ↔ x ∈ NonAssocAlgebra.annihilator K A ∧
      ∀ θ : cocycles K A K, cohomMk K A K θ ∈ W → x ∈ annihilatorBilin K θ.1 := by rfl

theorem cohomAnnihilator_span_eq {ι : Type*} [Finite ι] (θ : ι → cocycles K A K) :
    cohomAnnihilator K A (Submodule.span K (Set.range (fun i ↦ cohomMk K A K (θ i)))) =
      (⨅ i : ι, annihilatorBilin K (θ i).1) ⊓ NonAssocAlgebra.annihilator K A := by
  obtain ⟨_⟩ := nonempty_fintype ι
  ext x; simp only [mem_cohomAnnihilator_iff, Submodule.mem_inf, Submodule.mem_iInf]
  refine ⟨fun ⟨hxA, hxW⟩ ↦ ⟨fun i ↦ hxW (θ i) (Submodule.subset_span ⟨i, rfl⟩), hxA⟩,
    fun ⟨hxθ, hxA⟩ ↦ ⟨hxA, fun η hη ↦ ?_⟩⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hη; rcases hη with ⟨c, hc⟩
  have hdiff : (η : A →ₗ[K] A →ₗ[K] K) - ∑ i : ι, c i • (θ i).1 ∈ coboundaries K A K := by
    have hsub : cohomMk K A K (η - ∑ i : ι, c i • θ i) = 0 := by simp [hc]
    simpa using (cohomMk_eq_zero_iff).mp hsub
  rcases hdiff with ⟨f, hf⟩
  rw [show (η : A →ₗ[K] A →ₗ[K] K) = coboundaryHom K A K f + ∑ i : ι, c i • (θ i).1 from
    by rw [hf]; abel]
  intro y; have hcob := annihilator_le_annihilatorBilin_coboundary K f hxA y
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  exact ⟨by
      rw [hcob.1, zero_add]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [(hxθ i y).1, mul_zero],
    by
      rw [hcob.2, zero_add]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [(hxθ i y).2, mul_zero]⟩

/-- Independence of representative spanning set (`main.tex:303-304`). -/
theorem iInf_annihilatorBilin_inf_annihilator_eq_of_span_eq {s : ℕ}
    (θ ϑ : Fin s → cocycles K A K)
    (hspan : Submodule.span K (Set.range (fun i ↦ cohomMk K A K (θ i))) =
      Submodule.span K (Set.range (fun i ↦ cohomMk K A K (ϑ i)))) :
    (⨅ i : Fin s, annihilatorBilin K (θ i).1) ⊓ NonAssocAlgebra.annihilator K A =
      (⨅ i : Fin s, annihilatorBilin K (ϑ i).1) ⊓ NonAssocAlgebra.annihilator K A := by
  rw [← cohomAnnihilator_span_eq K A θ, hspan, cohomAnnihilator_span_eq K A ϑ]

/-- Induced `Aut(A)` action on the Grassmannian `G_s(H²_L(A, K))`. -/
def cohomGrassmannAction {s : ℕ} (φ : A ≃ₙₐ[K] A) :
    Grassmannian K s (SecondCohomology K A K) ≃ Grassmannian K s (SecondCohomology K A K) :=
  Grassmannian.mapEquiv (cohomAction φ)

@[simp] theorem cohomGrassmannAction_submodule {s : ℕ} (φ : A ≃ₙₐ[K] A)
    (W : Grassmannian K s (SecondCohomology K A K)) :
    (cohomGrassmannAction K A φ W).submodule =
      W.submodule.map (cohomAction (V := K) φ).toLinearMap := by rfl
@[simp] theorem cohomGrassmannAction_one {s : ℕ}
    (W : Grassmannian K s (SecondCohomology K A K)) :
    cohomGrassmannAction K A (1 : A ≃ₙₐ[K] A) W = W := by ext c; simp [cohomGrassmannAction]
theorem cohomGrassmannAction_mul {s : ℕ} (φ ψ : A ≃ₙₐ[K] A)
    (W : Grassmannian K s (SecondCohomology K A K)) :
    cohomGrassmannAction K A (φ * ψ) W =
      cohomGrassmannAction K A ψ (cohomGrassmannAction K A φ W) := by
  ext c; simp [cohomGrassmannAction, cohomAction_mul]
theorem cohomGrassmannAction_inv {s : ℕ} (φ : A ≃ₙₐ[K] A)
    (W : Grassmannian K s (SecondCohomology K A K)) :
    cohomGrassmannAction K A φ⁻¹ (cohomGrassmannAction K A φ W) = W := by
  rw [← cohomGrassmannAction_mul, mul_inv_cancel, cohomGrassmannAction_one]

/-- `Aut(A)`-orbit of `W ∈ G_s(H²_L(A, K))`. -/
def cohomOrbit (s : ℕ) (W : Grassmannian K s (SecondCohomology K A K)) :
    Set (Grassmannian K s (SecondCohomology K A K)) :=
  {W' | ∃ φ : A ≃ₙₐ[K] A, cohomGrassmannAction K A φ W = W'}

variable {K A} in
theorem mem_cohomOrbit_self {s : ℕ} (W : Grassmannian K s (SecondCohomology K A K)) :
    W ∈ cohomOrbit K A s W := ⟨1, cohomGrassmannAction_one K A W⟩

variable {K A} in
theorem cohomOrbit_eq_iff {s : ℕ} (W₁ W₂ : Grassmannian K s (SecondCohomology K A K)) :
    cohomOrbit K A s W₁ = cohomOrbit K A s W₂ ↔
      ∃ φ : A ≃ₙₐ[K] A, cohomGrassmannAction K A φ W₁ = W₂ := by
  refine ⟨fun h ↦ by change W₂ ∈ cohomOrbit K A s W₁; rw [h]; exact mem_cohomOrbit_self W₂, ?_⟩
  rintro ⟨φ, rfl⟩; ext W'
  exact ⟨fun ⟨ψ, hψ⟩ ↦ ⟨φ⁻¹ * ψ, by rw [← hψ, cohomGrassmannAction_mul, cohomGrassmannAction_inv]⟩,
    fun ⟨ψ, hψ⟩ ↦ ⟨φ * ψ, by rw [← hψ, cohomGrassmannAction_mul]⟩⟩

/-- Subset `T_s(A) ⊆ G_s(H²_L(A, K))` of subspaces with vanishing `cohomAnnihilator`. -/
def goodGrassmannian (s : ℕ) : Set (Grassmannian K s (SecondCohomology K A K)) :=
  {W | cohomAnnihilator K A W.submodule = ⊥}

variable {K A} in
@[simp] theorem mem_goodGrassmannian_iff {s : ℕ}
    {W : Grassmannian K s (SecondCohomology K A K)} :
    W ∈ goodGrassmannian K A s ↔ cohomAnnihilator K A W.submodule = ⊥ := by rfl

theorem cohomGrassmannAction_mem_goodGrassmannian_iff {s : ℕ} (φ : A ≃ₙₐ[K] A)
    (W : Grassmannian K s (SecondCohomology K A K)) :
    cohomGrassmannAction K A φ W ∈ goodGrassmannian K A s ↔ W ∈ goodGrassmannian K A s := by
  have hmap : (cohomAnnihilator K A (cohomGrassmannAction K A φ W).submodule).map
      (NonAssocAlgebra.toLinearEquiv φ).toLinearMap = cohomAnnihilator K A W.submodule := by
    ext y; simp only [Submodule.mem_map, LinearEquiv.coe_coe, NonAssocAlgebra.toLinearEquiv_apply,
      mem_cohomAnnihilator_iff, cohomGrassmannAction_submodule]
    constructor
    · rintro ⟨x, ⟨hxA, hxW⟩, rfl⟩
      refine ⟨NonAssocAlgebra.annihilator_map φ ▸ Submodule.mem_map_of_mem hxA, fun θ hθ z ↦ ?_⟩
      obtain ⟨w, rfl⟩ := φ.surjective z
      exact hxW (cocycleAction φ θ) ⟨cohomMk K A K θ, hθ, (cohomAction_mk φ θ).symm⟩ w
    · rintro ⟨hyA, hyW⟩
      refine ⟨φ.symm y, ⟨NonAssocAlgebra.annihilator_map φ.symm ▸ Submodule.mem_map_of_mem hyA,
        ?_⟩, φ.apply_symm_apply y⟩
      rintro θ ⟨c, hc, heq⟩; obtain ⟨η, rfl⟩ := cohomMk_surjective K A K c
      have hη : cohomMk K A K (cocycleAction φ⁻¹ θ) ∈ W.submodule := by
        have heq' := congrArg (cohomAction φ⁻¹) heq
        rw [← LinearEquiv.trans_apply, ← cohomAction_mul, mul_inv_cancel, cohomAction_one,
          LinearEquiv.refl_apply] at heq'
        simpa [cohomAction_inv, cohomAction_mk] using heq' ▸ hc
      intro z; simpa [φ.apply_symm_apply] using hyW (cocycleAction φ⁻¹ θ) hη (φ z)
  simp only [mem_goodGrassmannian_iff, ← hmap, Submodule.map_eq_bot_iff]
end OrbitSetup

section NonSplitExtensions
variable (K A V : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] [AddCommGroup V] [Module K V]

/-- Set `E(A, V)` of cocycles yielding non-split central extensions of `A` by `V`. -/
def nonSplitExtensionCocycles : Set (A →ₗ[K] A →ₗ[K] V) :=
  {θ | θ ∈ cocycles K A V ∧ annihilatorBilin K θ ⊓ NonAssocAlgebra.annihilator K A = ⊥ ∧
    IsNonSplitCentralExtension K (CentralExtension θ)}

variable {K A V}
theorem mem_nonSplitExtensionCocycles_iff {θ : A →ₗ[K] A →ₗ[K] V} :
    θ ∈ nonSplitExtensionCocycles K A V ↔
      θ ∈ cocycles K A V ∧ annihilatorBilin K θ ⊓ NonAssocAlgebra.annihilator K A = ⊥ ∧
        IsNonSplitCentralExtension K (CentralExtension θ) := by rfl

/-- Subspace `⟨[θ₁], ..., [θ_s]⟩ ∈ G_s(H²_L(A, K))` attached to `θ ∈ E(A, V)` and basis `e`. -/
noncomputable def cocycleGrassmannian {s : ℕ} (e : Module.Basis (Fin s) K V)
    {θ : A →ₗ[K] A →ₗ[K] V} (hθ : θ ∈ nonSplitExtensionCocycles K A V) :
    Grassmannian K s (SecondCohomology K A K) :=
  let hmem := (mem_nonSplitExtensionCocycles_iff).mp hθ
  let classes : Fin s → SecondCohomology K A K :=
    fun i ↦ cohomMk K A K ⟨coordCocycle e θ i, coordCocycle_mem_cocycles e hmem.1 i⟩
  have hli : LinearIndependent K classes := by
    by_contra hdep
    exact hmem.2.2 ((hasAnnihilatorComponent_centralExtension_iff e hmem.1 hmem.2.1).mpr hdep)
  ⟨Submodule.span K (Set.range classes), FiniteDimensional.span_of_finite K (Set.finite_range _),
    by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩

theorem cocycleGrassmannian_submodule {s : ℕ} (e : Module.Basis (Fin s) K V)
    {θ : A →ₗ[K] A →ₗ[K] V} (hθ : θ ∈ nonSplitExtensionCocycles K A V) :
    (cocycleGrassmannian e hθ).submodule =
      Submodule.span K (Set.range (fun i : Fin s ↦
        cohomMk K A K ⟨coordCocycle e θ i,
          coordCocycle_mem_cocycles e ((mem_nonSplitExtensionCocycles_iff).mp hθ).1 i⟩)) := by rfl

theorem cocycleGrassmannian_mem_goodGrassmannian {s : ℕ} (e : Module.Basis (Fin s) K V)
    {θ : A →ₗ[K] A →ₗ[K] V} (hθ : θ ∈ nonSplitExtensionCocycles K A V) :
    cocycleGrassmannian e hθ ∈ goodGrassmannian K A s := by
  have hmem := (mem_nonSplitExtensionCocycles_iff).mp hθ
  rw [mem_goodGrassmannian_iff, cocycleGrassmannian_submodule, cohomAnnihilator_span_eq]
  rw [annihilatorBilin_eq_iInf_coord e θ] at hmem; exact hmem.2.1

theorem mem_nonSplitExtensionCocycles_iff_goodGrassmannian {s : ℕ}
    (e : Module.Basis (Fin s) K V) {θ : A →ₗ[K] A →ₗ[K] V} (hθ : θ ∈ cocycles K A V) :
    θ ∈ nonSplitExtensionCocycles K A V ↔
      ∃ W ∈ goodGrassmannian K A s,
        W.submodule = Submodule.span K (Set.range (fun i : Fin s ↦
          cohomMk K A K ⟨coordCocycle e θ i, coordCocycle_mem_cocycles e hθ i⟩)) := by
  refine ⟨fun h ↦ ⟨cocycleGrassmannian e h, cocycleGrassmannian_mem_goodGrassmannian e h, rfl⟩, ?_⟩
  rintro ⟨W, hWT, hWspan⟩
  let cls : Fin s → cocycles K A K := fun i ↦ ⟨coordCocycle e θ i, coordCocycle_mem_cocycles e hθ i⟩
  have hAnn : annihilatorBilin K θ ⊓ NonAssocAlgebra.annihilator K A = ⊥ := by
    rw [annihilatorBilin_eq_iInf_coord e θ]
    change (⨅ i : Fin s, annihilatorBilin K (cls i).1) ⊓ NonAssocAlgebra.annihilator K A = ⊥
    rw [← cohomAnnihilator_span_eq, ← hWspan]; exact hWT
  have hli : LinearIndependent K (fun i ↦ cohomMk K A K (cls i)) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    change s = Module.finrank K (Submodule.span K (Set.range (fun i ↦ cohomMk K A K (cls i))))
    rw [← hWspan, W.finrank_submodule]
  exact ⟨hθ, hAnn, fun hsplit ↦
    ((hasAnnihilatorComponent_centralExtension_iff e hθ hAnn).mp hsplit) hli⟩
end NonSplitExtensions

section Lemma3
variable {K A V : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] [AddCommGroup V] [Module K V]

private theorem algEquiv_centralExtension_of_cohomAction_eq {s : ℕ}
    (e : Module.Basis (Fin s) K V) {θ ϑ : A →ₗ[K] A →ₗ[K] V}
    (hθ : θ ∈ nonSplitExtensionCocycles K A V) (hϑ : ϑ ∈ nonSplitExtensionCocycles K A V)
    {φ : A ≃ₙₐ[K] A}
    (hφ : cohomGrassmannAction K A φ (cocycleGrassmannian e hθ) = cocycleGrassmannian e hϑ) :
    Nonempty (CentralExtension θ ≃ₙₐ[K] CentralExtension ϑ) := by
  have hmθ := (mem_nonSplitExtensionCocycles_iff).mp hθ
  have hmϑ := (mem_nonSplitExtensionCocycles_iff).mp hϑ
  let clsθ : Fin s → cocycles K A K :=
    fun i ↦ ⟨coordCocycle e θ i, coordCocycle_mem_cocycles e hmθ.1 i⟩
  let clsϑ : Fin s → cocycles K A K :=
    fun i ↦ ⟨coordCocycle e ϑ i, coordCocycle_mem_cocycles e hmϑ.1 i⟩
  have hliθ : LinearIndependent K (fun i ↦ cohomMk K A K (clsθ i)) := by
    by_contra hd
    exact hmθ.2.2 ((hasAnnihilatorComponent_centralExtension_iff e hmθ.1 hmθ.2.1).mpr hd)
  have hliϑ : LinearIndependent K (fun i ↦ cohomMk K A K (clsϑ i)) := by
    by_contra hd
    exact hmϑ.2.2 ((hasAnnihilatorComponent_centralExtension_iff e hmϑ.1 hmϑ.2.1).mpr hd)
  have hliφ : LinearIndependent K (fun i ↦ cohomMk K A K (cocycleAction φ (clsθ i))) := by
    rw [show (fun i ↦ cohomMk K A K (cocycleAction φ (clsθ i))) =
        (cohomAction φ) ∘ (fun i ↦ cohomMk K A K (clsθ i)) from by ext i; simp]
    exact hliθ.map' (cohomAction φ).toLinearMap (cohomAction φ).ker
  have hspanφ : Submodule.span K (Set.range (fun i ↦ cohomMk K A K (cocycleAction φ (clsθ i)))) =
      (cocycleGrassmannian e hϑ).submodule := by
    rw [← hφ, cohomGrassmannAction_submodule, cocycleGrassmannian_submodule, Submodule.map_span,
      ← Set.range_comp]; rfl
  let Wϑ := (cocycleGrassmannian e hϑ).submodule
  let bφ : Module.Basis (Fin s) K Wϑ :=
    (Module.Basis.span hliφ).map (LinearEquiv.ofEq _ Wϑ hspanφ)
  let bϑ : Module.Basis (Fin s) K Wϑ :=
    (Module.Basis.span hliϑ).map (LinearEquiv.ofEq _ Wϑ (cocycleGrassmannian_submodule e hϑ).symm)
  let M := bφ.toMatrix bϑ; let M' := bϑ.toMatrix bφ
  let ψ : V ≃ₗ[K] V := LinearEquiv.ofLinearMap (Matrix.toLin e e M.transpose)
    (Matrix.toLin e e M'.transpose)
    (by rw [← Matrix.toLin_mul e e e, ← Matrix.transpose_mul,
      Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one, Matrix.toLin_one])
    (by rw [← Matrix.toLin_mul e e e, ← Matrix.transpose_mul,
      Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one, Matrix.toLin_one])
  have hcob_i (i : Fin s) : ∃ f_i : A →ₗ[K] K, coboundaryHom K A K f_i =
      (∑ j : Fin s, M j i • (cocycleAction φ (clsθ j)).1) - (clsϑ i).1 := by
    have hmem : ((∑ j : Fin s, M j i • cocycleAction φ (clsθ j) - clsϑ i : cocycles K A K) :
        A →ₗ[K] A →ₗ[K] K) ∈ coboundaries K A K := by
      rw [← cohomMk_eq_zero_iff]
      have hrep : (∑ j : Fin s, M j i • (bφ j : SecondCohomology K A K)) =
          (bϑ i : SecondCohomology K A K) := by
        have h := congrArg Subtype.val (bφ.sum_repr (bϑ i))
        rw [Submodule.coe_sum] at h; simp only [SetLike.val_smul] at h
        refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h
        exact congrArg (· • (bφ j : SecondCohomology K A K)) (bφ.toMatrix_apply ⇑bϑ j i)
      have hbφj (j : Fin s) : (bφ j : SecondCohomology K A K) =
          cohomMk K A K (cocycleAction φ (clsθ j)) := by
        change ((Module.Basis.span hliφ j : _) : SecondCohomology K A K) = _
        rw [Module.Basis.span_apply]
      have hbϑi : (bϑ i : SecondCohomology K A K) = cohomMk K A K (clsϑ i) := by
        change ((Module.Basis.span hliϑ i : _) : SecondCohomology K A K) = _
        rw [Module.Basis.span_apply]
      simp_rw [hbφj, hbϑi] at hrep; simp only [map_sub, map_sum, map_smul, hrep, sub_self]
    rw [← mem_coboundaries_iff]; simpa using hmem
  choose fCoord hfCoord using hcob_i
  let f : A →ₗ[K] V := ∑ i : Fin s, (LinearMap.toSpanSingleton K V (e i)).comp (fCoord i)
  have hf_eq (x y : A) : ψ (θ (φ x) (φ y)) = ϑ x y + f (x * y) := by
    apply eq_add_of_sub_eq'
    have hf_xy : f (x * y) = ∑ i : Fin s, fCoord i (x * y) • e i := by
      simp only [f, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply]
    rw [hf_xy, ← e.sum_repr (ψ (θ (φ x) (φ y)) - ϑ x y)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfi := congrArg (fun m : A →ₗ[K] A →ₗ[K] K ↦ m x y) (hfCoord i)
    simp only [coboundaryHom_apply, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, cocycleAction_coe, bilinAction_apply] at hfi
    have hψ_eval : e.repr (ψ ((θ (φ x)) (φ y))) i =
        ∑ j : Fin s, M j i * (clsθ j).1 (φ x) (φ y) := by
      change e.repr (Matrix.toLin e e M.transpose (θ (φ x) (φ y))) i = _
      rw [Matrix.toLin_apply,
        congrFun (e.repr_sum_self (M.transpose.mulVec (e.repr (θ (φ x) (φ y))))) i,
        Matrix.mulVec_apply]
      simp only [dotProduct, Matrix.row_apply, Matrix.transpose_apply,
        clsθ, coordCocycle_apply, Module.Basis.coord_apply]
    rw [map_sub, Finsupp.coe_sub, Pi.sub_apply, hψ_eval, ← e.coord_apply i ((ϑ x) y)]
    congr 1; exact hfi.symm
  let Φ : CentralExtension ϑ ≃ₙₐ[K] CentralExtension θ :=
    { toFun := fun p ↦ ⟨φ p.fst, ψ.symm (p.snd + f p.fst)⟩
      invFun := fun q ↦ ⟨φ.symm q.fst, ψ q.snd - f (φ.symm q.fst)⟩
      left_inv := fun p ↦ CentralExtension.ext (φ.symm_apply_apply p.fst) (by
        simp only; rw [ψ.apply_symm_apply, φ.symm_apply_apply, add_sub_cancel_right])
      right_inv := fun q ↦ CentralExtension.ext (φ.apply_symm_apply q.fst) (by
        simp only; rw [sub_add_cancel, ψ.symm_apply_apply])
      map_add' := fun p q ↦ CentralExtension.ext (map_add φ p.fst q.fst) (by
        simp only [CentralExtension.add_fst, CentralExtension.add_snd, map_add]; abel)
      map_smul' := fun r p ↦ CentralExtension.ext (map_smul φ r p.fst) (by
        simp only [CentralExtension.smul_fst, CentralExtension.smul_snd, ← smul_add, map_smul])
      map_mul' := fun p q ↦ CentralExtension.ext (map_mul φ p.fst q.fst) (by
        simp only [CentralExtension.mul_snd, CentralExtension.mul_fst]
        rw [← hf_eq p.fst q.fst, ψ.symm_apply_apply]) }
  exact ⟨Φ.symm⟩

private theorem cohomOrbit_eq_of_algEquiv_centralExtension {s : ℕ}
    (e : Module.Basis (Fin s) K V) {θ ϑ : A →ₗ[K] A →ₗ[K] V}
    (hθ : θ ∈ nonSplitExtensionCocycles K A V) (hϑ : ϑ ∈ nonSplitExtensionCocycles K A V)
    (E : CentralExtension θ ≃ₙₐ[K] CentralExtension ϑ) :
    cohomOrbit K A s (cocycleGrassmannian e hθ) = cohomOrbit K A s (cocycleGrassmannian e hϑ) := by
  have hmθ := (mem_nonSplitExtensionCocycles_iff).mp hθ
  have hmϑ := (mem_nonSplitExtensionCocycles_iff).mp hϑ
  have hEfst0 (v : V) : (E ⟨0, v⟩).fst = 0 := by
    rw [← annihilator_centralExtension_eq_fst_zero K hmϑ.2.1, ← NonAssocAlgebra.annihilator_map E]
    exact Submodule.mem_map_of_mem
      ((annihilator_centralExtension_eq_fst_zero K hmθ.2.1 ⟨0, v⟩).mpr rfl)
  have hEsymmfst0 (w : V) : (E.symm ⟨0, w⟩).fst = 0 := by
    rw [← annihilator_centralExtension_eq_fst_zero K hmθ.2.1,
      ← NonAssocAlgebra.annihilator_map E.symm]
    exact Submodule.mem_map_of_mem
      ((annihilator_centralExtension_eq_fst_zero K hmϑ.2.1 ⟨0, w⟩).mpr rfl)
  let φ : A ≃ₙₐ[K] A :=
    { toFun := fun x ↦ (E ⟨x, 0⟩).fst, invFun := fun y ↦ (E.symm ⟨y, 0⟩).fst
      left_inv := fun x ↦ by
        have hsp : E ⟨x, 0⟩ = ⟨(E ⟨x, 0⟩).fst, 0⟩ + ⟨0, (E ⟨x, 0⟩).snd⟩ := by ext <;> simp
        simpa [map_add, hEsymmfst0] using (congrArg (fun q ↦ (E.symm q).fst) hsp).symm
      right_inv := fun y ↦ by
        have hsp : E.symm ⟨y, 0⟩ = ⟨(E.symm ⟨y, 0⟩).fst, 0⟩ + ⟨0, (E.symm ⟨y, 0⟩).snd⟩ := by
          ext <;> simp
        simpa [map_add, hEfst0] using (congrArg (fun p ↦ (E p).fst) hsp).symm
      map_add' := fun x₁ x₂ ↦ by
        rw [show (⟨x₁ + x₂, 0⟩ : CentralExtension θ) = ⟨x₁, 0⟩ + ⟨x₂, 0⟩ by ext <;> simp, map_add]
        rfl
      map_smul' := fun r x ↦ by
        rw [show (⟨r • x, 0⟩ : CentralExtension θ) = r • ⟨x, 0⟩ by ext <;> simp, map_smul]; rfl
      map_mul' := fun x y ↦ by
        have hm : (⟨x, 0⟩ : CentralExtension θ) * ⟨y, 0⟩ = ⟨x * y, 0⟩ + ⟨0, θ x y⟩ := by
          ext <;> simp
        have h := congrArg CentralExtension.fst ((map_mul E ⟨x, 0⟩ ⟨y, 0⟩).symm.trans
          (by rw [hm, map_add]))
        simpa [hEfst0] using h.symm }
  let EL := (NonAssocAlgebra.toLinearEquiv E).toLinearMap
  let ψ : V →ₗ[K] V := (LinearMap.snd K A V).comp ((CentralExtension.toProd ϑ).toLinearMap.comp
    (EL.comp ((CentralExtension.toProd θ).symm.toLinearMap.comp (LinearMap.inr K A V))))
  let f : A →ₗ[K] V := (LinearMap.snd K A V).comp ((CentralExtension.toProd ϑ).toLinearMap.comp
    (EL.comp ((CentralExtension.toProd θ).symm.toLinearMap.comp (LinearMap.inl K A V))))
  have hcob (x y : A) : ϑ (φ x) (φ y) - ψ (θ x y) = f (x * y) := by
    have hm : (⟨x, 0⟩ : CentralExtension θ) * ⟨y, 0⟩ = ⟨x * y, 0⟩ + ⟨0, θ x y⟩ := by ext <;> simp
    have h := congrArg CentralExtension.snd ((map_mul E ⟨x, 0⟩ ⟨y, 0⟩).symm.trans
      (by rw [hm, map_add]))
    exact sub_eq_iff_eq_add.mpr (by simpa [φ, ψ, f, EL] using h)
  have hle : (cohomGrassmannAction K A φ (cocycleGrassmannian e hϑ)).submodule ≤
      (cocycleGrassmannian e hθ).submodule := by
    rw [cohomGrassmannAction_submodule, cocycleGrassmannian_submodule, Submodule.map_span,
      Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; dsimp only; simp only [LinearEquiv.coe_coe, cohomAction_mk]
    have hclass : cohomMk K A K (cocycleAction φ
        ⟨coordCocycle e ϑ i, coordCocycle_mem_cocycles e hmϑ.1 i⟩) =
        ∑ j : Fin s, e.coord i (ψ (e j)) •
          cohomMk K A K ⟨coordCocycle e θ j, coordCocycle_mem_cocycles e hmθ.1 j⟩ := by
      simp_rw [← map_smul]; rw [← map_sum, ← sub_eq_zero, ← map_sub, cohomMk_eq_zero_iff]
      refine ⟨(e.coord i).comp f, by
        ext x y; simp only [coboundaryHom_apply, LinearMap.comp_apply, ← hcob x y, map_sub]
        change e.coord i (ϑ (φ x) (φ y)) - ((e.coord i).comp ψ) (θ x y) = _
        rw [← sum_apply_coordCocycle e ((e.coord i).comp ψ) θ x y]; simp⟩
    rw [hclass, cocycleGrassmannian_submodule]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have heq : cohomGrassmannAction K A φ (cocycleGrassmannian e hϑ) =
      cocycleGrassmannian e hθ := Grassmannian.ext <| Submodule.eq_of_le_of_finrank_eq hle (by simp)
  exact (cohomOrbit_eq_iff _ _).mpr ⟨φ⁻¹, by rw [← heq, cohomGrassmannAction_inv]⟩

/-- **Lemma 3 (`main.tex:324-334`)**: For `A_θ, A_ϑ ∈ E(A, V)` over a field `K` with basis `e`
of `V`, `A_θ ≃ₙₐ[K] A_ϑ` iff `Orb(W_θ) = Orb(W_ϑ)` under `Aut(A)` on `T_s(A)`. -/
theorem nonempty_algEquiv_centralExtension_iff_cohomOrbit_eq {s : ℕ}
    (e : Module.Basis (Fin s) K V) {θ ϑ : A →ₗ[K] A →ₗ[K] V}
    (hθ : θ ∈ nonSplitExtensionCocycles K A V) (hϑ : ϑ ∈ nonSplitExtensionCocycles K A V) :
    Nonempty (CentralExtension θ ≃ₙₐ[K] CentralExtension ϑ) ↔
      cohomOrbit K A s (cocycleGrassmannian e hθ) =
        cohomOrbit K A s (cocycleGrassmannian e hϑ) :=
  ⟨fun ⟨E⟩ ↦ cohomOrbit_eq_of_algEquiv_centralExtension e hθ hϑ E,
   fun horb ↦ let ⟨_, hφ⟩ := (cohomOrbit_eq_iff _ _).mp horb
     algEquiv_centralExtension_of_cohomAction_eq e hθ hϑ hφ⟩
end Lemma3
end GrassmannianAndLemma3

/-! ### 8. Novikov Subcohomology and `T_s(N) = R_s(N) ⊔ U_s(N)` -/

section NovikovCohomology
variable {K N V : Type*}

/-- Novikov right-commutativity identity `(x * y) * z = (x * z) * y`. -/
def IsNovikovMul (A : Type*) [Mul A] : Prop := ∀ x y z : A, (x * y) * z = (x * z) * y

@[simp] theorem isNovikovMul_iff (A : Type*) [Mul A] :
    IsNovikovMul A ↔ ∀ x y z : A, (x * y) * z = (x * z) * y := by rfl

/-- Any central extension of a non-Novikov algebra is non-Novikov (`main.tex:350-351`). -/
theorem not_isNovikovMul_centralExtension_of_not [CommRing K] [NonUnitalNonAssocRing N]
    [Module K N] [AddCommGroup V] [Module K V] (θ : N →ₗ[K] N →ₗ[K] V)
    (hnot : ¬ IsNovikovMul N) : ¬ IsNovikovMul (CentralExtension θ) := fun h ↦
  hnot fun x y z ↦ congrArg CentralExtension.fst (h ⟨x, 0⟩ ⟨y, 0⟩ ⟨z, 0⟩)

section RingNovikov
variable (K N V) [CommRing K] [NonUnitalNonAssocRing N] [Module K N]
  [AddCommGroup V] [Module K V]

/-- Novikov 2-cocycles `Z²_N(N, V)`: cocycles satisfying `θ (x * y) z = θ (x * z) y`. -/
def novikovCocycles : Submodule K (N →ₗ[K] N →ₗ[K] V) where
  carrier := {θ | θ ∈ cocycles K N V ∧ ∀ x y z : N, θ (x * y) z = θ (x * z) y}
  add_mem' ha hb := ⟨(cocycles K N V).add_mem ha.1 hb.1, fun x y z ↦ by
    simp only [LinearMap.add_apply]; rw [ha.2 x y z, hb.2 x y z]⟩
  zero_mem' := ⟨(cocycles K N V).zero_mem, fun _ _ _ ↦ rfl⟩
  smul_mem' r {_} ha := ⟨(cocycles K N V).smul_mem r ha.1, fun x y z ↦ by
    simp only [LinearMap.smul_apply, ha.2 x y z]⟩

variable {K N V}
@[simp] theorem mem_novikovCocycles_iff {θ : N →ₗ[K] N →ₗ[K] V} :
    θ ∈ novikovCocycles K N V ↔
      θ ∈ cocycles K N V ∧ ∀ x y z : N, θ (x * y) z = θ (x * z) y := by rfl
theorem novikovCocycles_le_cocycles : novikovCocycles K N V ≤ cocycles K N V := fun _ h ↦ h.1

theorem bilinAction_mem_novikovCocycles_iff (φ : N ≃ₙₐ[K] N) {θ : N →ₗ[K] N →ₗ[K] V} :
    bilinAction φ θ ∈ novikovCocycles K N V ↔ θ ∈ novikovCocycles K N V := by
  simp only [mem_novikovCocycles_iff, bilinAction_mem_cocycles_iff]
  exact ⟨fun ⟨hc, hr⟩ ↦
      ⟨hc, fun x y z ↦ by simpa [map_mul] using hr (φ.symm x) (φ.symm y) (φ.symm z)⟩,
    fun ⟨hc, hr⟩ ↦
      ⟨hc, fun x y z ↦ by simp only [bilinAction_apply, map_mul]; exact hr (φ x) (φ y) (φ z)⟩⟩
end RingNovikov

section LeftNovikov
variable (K N V) [CommRing K] [LeftNovikovRing N] [LeftNovikovAlgebra K N]
  [AddCommGroup V] [Module K V]

variable {K N V} in
theorem isNovikovMul_centralExtension_iff {θ : N →ₗ[K] N →ₗ[K] V} (hθ : θ ∈ cocycles K N V) :
    IsNovikovMul (CentralExtension θ) ↔ θ ∈ novikovCocycles K N V := by
  simp only [isNovikovMul_iff, mem_novikovCocycles_iff, hθ, true_and]
  refine ⟨fun h x y z ↦ by simpa using congrArg CentralExtension.snd (h ⟨x, 0⟩ ⟨y, 0⟩ ⟨z, 0⟩),
    fun h x y z ↦ CentralExtension.ext (LeftNovikovRing.mul_right_comm x.fst y.fst z.fst)
      (h x.fst y.fst z.fst)⟩

/-- `LeftNovikovRing` instance on `CentralExtension θ` for `θ ∈ Z²_N(N, V)`. -/
@[instance_reducible]
def CentralExtension.leftNovikovRing {θ : N →ₗ[K] N →ₗ[K] V}
    (hθ : θ ∈ novikovCocycles K N V) : LeftNovikovRing (CentralExtension θ) where
  __ := CentralExtension.leftPreLieRing hθ.1
  mul_right_comm' := (isNovikovMul_centralExtension_iff hθ.1).mpr hθ

/-- `LeftNovikovAlgebra K` instance on `CentralExtension θ` for `θ ∈ Z²_N(N, V)`. -/
@[instance_reducible]
def CentralExtension.leftNovikovAlgebra {θ : N →ₗ[K] N →ₗ[K] V}
    (hθ : θ ∈ novikovCocycles K N V) :
    @LeftNovikovAlgebra K (CentralExtension θ) _ (CentralExtension.leftNovikovRing K N V hθ) :=
  @LeftNovikovAlgebra.mk K (CentralExtension θ) _
    (CentralExtension.leftNovikovRing K N V hθ) (CentralExtension.leftPreLieAlgebra hθ.1)

/-- `B²(N, V) ≤ Z²_N(N, V)` for any left Novikov algebra `N`. -/
theorem coboundaries_le_novikovCocycles : coboundaries K N V ≤ novikovCocycles K N V := by
  rintro _ ⟨f, rfl⟩
  exact ⟨coboundaryHom_mem_cocycles K N V f, fun x y z ↦ by
    simp only [coboundaryHom_apply]; rw [LeftNovikovRing.mul_right_comm x y z]⟩

/-- Novikov second cohomology subspace `H²_N(N, V) = Z²_N(N, V) / B²(N, V)` inside `H²_L(N, V)`. -/
def novikovCohomologySubspace : Submodule K (SecondCohomology K N V) :=
  ((novikovCocycles K N V).comap (cocycles K N V).subtype).map (cohomMk K N V)

variable {K N V} in
@[simp] theorem cohomMk_mem_novikovCohomologySubspace_iff (θ : cocycles K N V) :
    cohomMk K N V θ ∈ novikovCohomologySubspace K N V ↔
      (θ : N →ₗ[K] N →ₗ[K] V) ∈ novikovCocycles K N V := by
  simp only [novikovCohomologySubspace, Submodule.mem_map, Submodule.mem_comap,
    Submodule.coe_subtype, cohomMk_eq_iff]
  refine ⟨fun ⟨η, hη, hsub⟩ ↦ ?_,
    fun hθ ↦ ⟨θ, hθ, (sub_self (θ : N →ₗ[K] N →ₗ[K] V)).symm ▸ (coboundaries K N V).zero_mem⟩⟩
  have hdiff : (θ : N →ₗ[K] N →ₗ[K] V) - η ∈ novikovCocycles K N V :=
    (novikovCocycles K N V).neg_mem_iff.mp
      (by simpa [neg_sub] using coboundaries_le_novikovCocycles K N V hsub)
  simpa using (novikovCocycles K N V).add_mem hdiff hη

theorem cohomAction_mem_novikovCohomologySubspace_iff (φ : N ≃ₙₐ[K] N)
    (c : SecondCohomology K N V) :
    cohomAction φ c ∈ novikovCohomologySubspace K N V ↔ c ∈ novikovCohomologySubspace K N V := by
  induction c using cohom_induction with
  | h θ =>
    simp only [cohomAction_mk, cohomMk_mem_novikovCohomologySubspace_iff, cocycleAction_coe]
    exact bilinAction_mem_novikovCocycles_iff φ
end LeftNovikov

section Partition
variable (K N : Type*) [Field K] [LeftNovikovRing N] [LeftNovikovAlgebra K N]

/-- Novikov locus `R_s(N) = {W ∈ T_s(N) | W ≤ H²_N(N, K)}`. -/
def novikovGoodGrassmannian (s : ℕ) : Set (Grassmannian K s (SecondCohomology K N K)) :=
  {W | W ∈ goodGrassmannian K N s ∧ W.submodule ≤ novikovCohomologySubspace K N K}

/-- Non-Novikov locus `U_s(N) = {W ∈ T_s(N) | ¬ W ≤ H²_N(N, K)}`. -/
def nonNovikovGoodGrassmannian (s : ℕ) : Set (Grassmannian K s (SecondCohomology K N K)) :=
  {W | W ∈ goodGrassmannian K N s ∧ ¬ W.submodule ≤ novikovCohomologySubspace K N K}

theorem novikovGoodGrassmannian_union_nonNovikov (s : ℕ) :
    novikovGoodGrassmannian K N s ∪ nonNovikovGoodGrassmannian K N s = goodGrassmannian K N s := by
  ext W; simp only [Set.mem_union, novikovGoodGrassmannian, nonNovikovGoodGrassmannian,
    Set.mem_ofPred_eq]; tauto

theorem disjoint_novikovGoodGrassmannian_nonNovikov (s : ℕ) :
    Disjoint (novikovGoodGrassmannian K N s) (nonNovikovGoodGrassmannian K N s) :=
  Set.disjoint_left.mpr fun _ hR hU ↦ hU.2 hR.2

private lemma comap_novikovCohomologySubspace (φ : N ≃ₙₐ[K] N) :
    (novikovCohomologySubspace K N K).comap (cohomAction (V := K) φ).toLinearMap =
      novikovCohomologySubspace K N K := by
  ext c; exact cohomAction_mem_novikovCohomologySubspace_iff K N K φ c

theorem cohomGrassmannAction_mem_novikovGoodGrassmannian_iff {s : ℕ} (φ : N ≃ₙₐ[K] N)
    (W : Grassmannian K s (SecondCohomology K N K)) :
    cohomGrassmannAction K N φ W ∈ novikovGoodGrassmannian K N s ↔
      W ∈ novikovGoodGrassmannian K N s := by
  simp only [novikovGoodGrassmannian, Set.mem_ofPred_eq,
    cohomGrassmannAction_mem_goodGrassmannian_iff, cohomGrassmannAction_submodule,
    Submodule.map_le_iff_le_comap, comap_novikovCohomologySubspace]

theorem cohomGrassmannAction_mem_nonNovikovGoodGrassmannian_iff {s : ℕ} (φ : N ≃ₙₐ[K] N)
    (W : Grassmannian K s (SecondCohomology K N K)) :
    cohomGrassmannAction K N φ W ∈ nonNovikovGoodGrassmannian K N s ↔
      W ∈ nonNovikovGoodGrassmannian K N s := by
  simp only [nonNovikovGoodGrassmannian, Set.mem_ofPred_eq,
    cohomGrassmannAction_mem_goodGrassmannian_iff, cohomGrassmannAction_submodule,
    Submodule.map_le_iff_le_comap, comap_novikovCohomologySubspace]

variable {K N}

theorem cocycleGrassmannian_mem_novikovGoodGrassmannian_iff {V : Type*} [AddCommGroup V]
    [Module K V] {s : ℕ} (e : Module.Basis (Fin s) K V) {θ : N →ₗ[K] N →ₗ[K] V}
    (hθ : θ ∈ nonSplitExtensionCocycles K N V) :
    cocycleGrassmannian e hθ ∈ novikovGoodGrassmannian K N s ↔
      IsNovikovMul (CentralExtension θ) := by
  have hm := (mem_nonSplitExtensionCocycles_iff).mp hθ
  simp only [novikovGoodGrassmannian, Set.mem_ofPred_eq,
    cocycleGrassmannian_mem_goodGrassmannian e hθ, true_and, cocycleGrassmannian_submodule,
    Submodule.span_le, Set.range_subset_iff, isNovikovMul_centralExtension_iff hm.1,
    mem_novikovCocycles_iff, hm.1, true_and]
  refine ⟨fun h x y z ↦ ?_, fun h i ↦ by
    rw [SetLike.mem_coe, cohomMk_mem_novikovCohomologySubspace_iff]
    exact ⟨coordCocycle_mem_cocycles e hm.1 i, fun x y z ↦ by simp [h x y z]⟩⟩
  rw [← sum_coordCocycle_smul e θ (x * y) z, ← sum_coordCocycle_smul e θ (x * z) y]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := ((cohomMk_mem_novikovCohomologySubspace_iff
    ⟨coordCocycle e θ i, coordCocycle_mem_cocycles e hm.1 i⟩).mp (h i)).2 x y z
  rw [hi]

theorem cocycleGrassmannian_mem_nonNovikovGoodGrassmannian_iff {V : Type*} [AddCommGroup V]
    [Module K V] {s : ℕ} (e : Module.Basis (Fin s) K V) {θ : N →ₗ[K] N →ₗ[K] V}
    (hθ : θ ∈ nonSplitExtensionCocycles K N V) :
    cocycleGrassmannian e hθ ∈ nonNovikovGoodGrassmannian K N s ↔
      ¬ IsNovikovMul (CentralExtension θ) := by
  have h := cocycleGrassmannian_mem_novikovGoodGrassmannian_iff e hθ
  simp only [novikovGoodGrassmannian, nonNovikovGoodGrassmannian, Set.mem_ofPred_eq,
    cocycleGrassmannian_mem_goodGrassmannian e hθ, true_and] at h ⊢
  exact h.not
end Partition
end NovikovCohomology

end Papers.arxiv_2106_00336
