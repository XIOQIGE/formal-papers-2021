module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-yu Cheng, "Variation of Stratifications
   From Toric GIT", arXiv:2102.02686, https://arxiv.org/abs/2102.02686. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Toric.CoxRing
public import PaperLib.AlgebraicGeometry.Toric.NormalSeparated
public import PaperLib.AlgebraicGeometry.Toric.WeakFano
public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import PaperLib.Geometry.Convex.PolyhedralFan.Basic
public import PaperLib.Geometry.Toric.PlanarFan
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Exact
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike
public import TauCeti.AlgebraicGeometry.Quotient.Affine

import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# The Toric Cox Group, Character/Cocharacter Exact Sequences, and Actions

This module formalizes under standard Lean axioms Section 4.1 of Chi-yu Cheng,
*Variation of Stratifications From Toric GIT* (`arXiv:2102.02686v1`):

1. **Cartier–Picard and Weil–Class Exact Sequences (§4.1)**:
   `cartierRangeEquivSupportFunction`, `principalCartierRangeHom`, `cartierRangeToPicardHom`,
   surjectivity onto `Φ.ToricPicardGroup`, exactness of `M → CDiv_T(X_Φ) → Pic(X_Φ)`, and
   commutative comparison with `M → Div_T(X_Φ) → Cl(X_Φ)`.
2. **The Diagonalizable Cox Group and Torus Exact Sequence (§4.1, Proposition 4.1)**:
   the coordinate Hopf algebra `CoxGroupCoordinateRing Φ = MonoidAlgebra ℂ (Multiplicative
   Φ.ToricClassGroup)` and complex point group `CoxGroupPoints Φ`, group-like span
   diagonalizability, character group isomorphism `coxGroupCharacterEquiv : χ(G) ≃+ Cl(X_Φ)`,
   injective torus inclusion `coxGroupToTorus : CoxGroupPoints Φ →* (Φ.Ray → ℂˣ)`,
   character-evaluation criterion `mem_range_coxGroupToTorus_iff`, exactness and surjectivity onto
   `T_N` under `Φ.HasSpanningRays` (both on `ℂ`-points and as `CommHopfAlgCat.IsShortExact`),
   point-separation on `Cl(X_Φ)`, and compatible graded actions on `Φ.Ray → ℂ`,
   `MvPolynomial Φ.Ray ℂ`, and chart Laurent algebras.
3. **One-Parameter Subgroups and Ray Generator Relations (§4.1, Proposition 4.1(4))**:
   `OneParamSubgroup Φ = Φ.ToricClassGroup →+ ℤ`, Hopf cocharacter equivalence `oneParamBialgEquiv`,
   pairing `coxPairing`, injective ray embedding `oneParamToRayDivisor`, ray-generator relation map
   `rayRelationMap`, exactness `exact_oneParamToRayDivisor_rayRelationMap`, and isomorphism
   `oneParamEquivRayRelations : OneParamSubgroup Φ ≃+ (rayRelationMap Φ).ker`.

## Main declarations

- `Papers.«arxiv-2102.02686».cartierRangeEquivSupportFunction`, `principalCartierRangeHom`,
  `cartierRangeToPicardHom`, `exact_principalCartierRangeHom_cartierRangeToPicardHom`
- `Papers.«arxiv-2102.02686».CoxGroupCoordinateRing`, `CoxGroupPoints`, `coxGroupPointsMulEquiv`,
  `coxGroupCharacterEquiv`, `coxCharacterOfClass`, `coxGroupToTorus`, `coxGroupToTorus_injective`,
  `torusQuotientMap`, `mem_range_coxGroupToTorus_iff`,
  `range_coxGroupToTorus_eq_ker_torusQuotientMap`, `torusQuotientMap_surjective`,
  `exists_coxGroupPoints_evalClass_ne_one`, `isShortExact_coxGroupHopf`
- `Papers.«arxiv-2102.02686».coxRingActionAlgHom`, `eval_coxRing_smul`, `coxChartActionAlgHom`,
  `fixedPoints_coxChart_eq_degreeZero`, `toCoxChartAlgHom_smul`
- `Papers.«arxiv-2102.02686».OneParamSubgroup`, `oneParamBialgEquiv`, `coxPairing`,
  `evalOneParamSubgroup`, `oneParamToRayDivisor`, `oneParamToRayDivisor_injective`,
  `rayRelationMap`, `mem_range_oneParamToRayDivisor_iff`,
  `exact_oneParamToRayDivisor_rayRelationMap`, `oneParamEquivRayRelations`

## Source correspondence

Source: `main.tex` (`arXiv:2102.02686v1`).
- Section 4.1 (`\label{Set up}`, `\label{DivChar}`, `\label{sesWDiv}`, `\label{sesCDiv}`,
  `\label{sesG}`), Proposition 4.1 (`\label{lemma5.1.1}`, `\label{one_PS_SES}`):
  `exact_principalCartierRangeHom_cartierRangeToPicardHom`,
  `coxGroupCoordinateRing_groupLikeSpan_eq_top`, `coxGroupCharacterEquiv`,
  `coxGroupToTorus_injective`, `mem_range_coxGroupToTorus_iff`,
  `range_coxGroupToTorus_eq_ker_torusQuotientMap`, `torusQuotientMap_surjective`,
  `isShortExact_coxGroupHopf`, `oneParamBialgEquiv`, `oneParamToRayDivisor_injective`,
  `mem_range_oneParamToRayDivisor_iff`, `exact_oneParamToRayDivisor_rayRelationMap`,
  `oneParamEquivRayRelations`.

## Formalization notes

None.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits Multiplicative TauCeti TauCeti.Toric
open scoped Pointwise TensorProduct

namespace Papers.arxiv_2102_02686

/-! ### 1. The Cox Group, Character/Cocharacter Exact Sequences, and Actions (§4.1) -/

section CoxGroup

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Basis expansion `D = ∑ ρ, D ρ • Φ.primeDivisor ρ` for a finitely supported Weil divisor. -/
private theorem eq_sum_primeDivisor (Φ : Fan i) [Fintype Φ.Ray] (D : Φ.Ray →₀ ℤ) :
    D = ∑ ρ : Φ.Ray, D ρ • Φ.primeDivisor ρ := by
  have h1 : D = D.sum fun ρ k ↦ k • Φ.primeDivisor ρ := by
    conv_lhs => rw [← D.sum_single]
    refine Finsupp.sum_congr fun ρ _ ↦ ?_
    ext ν; simp [Fan.primeDivisor_def, Finsupp.single_apply]
  exact h1.trans (Finsupp.sum_fintype D (fun ρ k ↦ k • Φ.primeDivisor ρ) fun _ ↦ zero_zsmul _)

/-- Canonical isomorphism from `Φ.divisorOfSupportFunction.range` to `Φ.SupportFunction`. -/
noncomputable def cartierRangeEquivSupportFunction (Φ : Fan i) :
    Φ.divisorOfSupportFunction.range ≃+ Φ.SupportFunction :=
  (AddEquiv.ofBijective Φ.divisorOfSupportFunction.rangeRestrict
    ⟨fun _ _ h ↦ Φ.divisorOfSupportFunction_injective (congrArg Subtype.val h),
      fun ⟨_, ⟨ψ, hψ⟩⟩ ↦ ⟨ψ, Subtype.ext hψ⟩⟩).symm

@[simp, grind =]
theorem divisorOfSupportFunction_cartierRangeEquivSupportFunction (Φ : Fan i)
    (D : Φ.divisorOfSupportFunction.range) :
    Φ.divisorOfSupportFunction (cartierRangeEquivSupportFunction Φ D) = D.1 :=
  congrArg Subtype.val <|
    (AddEquiv.ofBijective Φ.divisorOfSupportFunction.rangeRestrict
      ⟨fun _ _ h ↦ Φ.divisorOfSupportFunction_injective (congrArg Subtype.val h),
        fun ⟨_, ⟨ψ, hψ⟩⟩ ↦ ⟨ψ, Subtype.ext hψ⟩⟩).apply_symm_apply D

@[simp, grind =]
theorem cartierRangeEquivSupportFunction_divisorOfSupportFunction (Φ : Fan i)
    (ψ : Φ.SupportFunction) :
    cartierRangeEquivSupportFunction Φ ⟨Φ.divisorOfSupportFunction ψ, ⟨ψ, rfl⟩⟩ = ψ :=
  (AddEquiv.ofBijective Φ.divisorOfSupportFunction.rangeRestrict
    ⟨fun _ _ h ↦ Φ.divisorOfSupportFunction_injective (congrArg Subtype.val h),
      fun ⟨_, ⟨ψ, hψ⟩⟩ ↦ ⟨ψ, Subtype.ext hψ⟩⟩).symm_apply_apply ψ

/-- Principal Cartier divisor homomorphism `M →+ CDiv_T(X_Φ)`. -/
noncomputable def principalCartierRangeHom (Φ : Fan i) :
    (N →+ ℤ) →+ Φ.divisorOfSupportFunction.range where
  toFun m := ⟨Φ.principalDivisorHom m, ⟨Φ.ofCharacter m, Φ.divisorOfSupportFunction_ofCharacter m⟩⟩
  map_zero' := by exact Subtype.ext (map_zero _)
  map_add' m₁ m₂ := by exact Subtype.ext (map_add _ m₁ m₂)

@[simp, grind =]
theorem coe_principalCartierRangeHom (Φ : Fan i) (m : N →+ ℤ) :
    (principalCartierRangeHom Φ m : Φ.Ray →₀ ℤ) = Φ.principalDivisorHom m := (rfl)

/-- Quotient homomorphism `CDiv_T(X_Φ) →+ Pic(X_Φ)`. -/
noncomputable def cartierRangeToPicardHom (Φ : Fan i) :
    Φ.divisorOfSupportFunction.range →+ Φ.ToricPicardGroup :=
  Φ.toToricPicardGroup.comp (cartierRangeEquivSupportFunction Φ).toAddMonoidHom

@[simp, grind =]
theorem cartierRangeToPicardHom_divisorOfSupportFunction (Φ : Fan i) (ψ : Φ.SupportFunction) :
    cartierRangeToPicardHom Φ ⟨Φ.divisorOfSupportFunction ψ, ⟨ψ, rfl⟩⟩ =
      Φ.toToricPicardGroup ψ := by
  simp [cartierRangeToPicardHom]

/-- Surjectivity of `CDiv_T(X_Φ) →+ Pic(X_Φ)`. -/
theorem cartierRangeToPicardHom_surjective (Φ : Fan i) :
    Function.Surjective (cartierRangeToPicardHom Φ) := fun p ↦ by
  obtain ⟨ψ, rfl⟩ := Φ.toToricPicardGroup_surjective p
  exact ⟨⟨Φ.divisorOfSupportFunction ψ, ⟨ψ, rfl⟩⟩,
    cartierRangeToPicardHom_divisorOfSupportFunction Φ ψ⟩

/-- Exactness of `M → CDiv_T(X_Φ) → Pic(X_Φ)` and compatibility with `Div_T(X_Φ) → Cl(X_Φ)`. -/
theorem exact_principalCartierRangeHom_cartierRangeToPicardHom (Φ : Fan i) :
    Function.Exact (principalCartierRangeHom Φ) (cartierRangeToPicardHom Φ) ∧
      Φ.picardToClassGroupHom.comp (cartierRangeToPicardHom Φ) =
        Φ.toToricClassGroup.comp Φ.divisorOfSupportFunction.range.subtype := by
  refine ⟨fun D ↦ ?_, AddMonoidHom.ext fun D ↦ ?_⟩
  · obtain ⟨ψ, hψ⟩ := D.2
    have hD : D = ⟨Φ.divisorOfSupportFunction ψ, ⟨ψ, rfl⟩⟩ := Subtype.ext hψ.symm
    rw [hD, cartierRangeToPicardHom_divisorOfSupportFunction, Φ.toToricPicardGroup_eq_zero_iff]
    constructor
    · rintro ⟨m, rfl⟩
      have hval : (principalCartierRangeHom Φ m : Φ.Ray →₀ ℤ) =
          Φ.divisorOfSupportFunction (Φ.ofCharacterHom m) := by
        rw [coe_principalCartierRangeHom, Φ.ofCharacterHom_apply,
          Φ.divisorOfSupportFunction_ofCharacter]
      exact ⟨m, Subtype.ext hval⟩
    · rintro ⟨m, hm⟩
      refine ⟨m, Φ.divisorOfSupportFunction_injective ?_⟩
      have hval : Φ.principalDivisorHom m = Φ.divisorOfSupportFunction ψ :=
        congrArg Subtype.val hm
      rw [Φ.ofCharacterHom_apply, Φ.divisorOfSupportFunction_ofCharacter]
      exact hval
  · obtain ⟨ψ, hψ⟩ := D.2
    have hD : D = ⟨Φ.divisorOfSupportFunction ψ, ⟨ψ, rfl⟩⟩ := Subtype.ext hψ.symm
    rw [hD]
    simp

/-- Coordinate Hopf algebra `ℂ[Cl(X_Φ)]` of the diagonalizable Cox group `D(Cl(X_Φ))`. -/
abbrev CoxGroupCoordinateRing (Φ : Fan i) : Type _ :=
  MonoidAlgebra ℂ (Multiplicative Φ.ToricClassGroup)

/-- Complex points `G = Hom_ℤ(Cl(X_Φ), ℂˣ)` of the diagonalizable Cox group, bundled over `Φ` so
action instances synthesize cleanly across coordinate spaces and graded algebras. -/
@[ext]
structure CoxGroupPoints (Φ : Fan i) where
  /-- Underlying multiplicative character `Multiplicative Φ.ToricClassGroup →* ℂˣ`. -/
  toMonoidHom : Multiplicative Φ.ToricClassGroup →* ℂˣ

/-- Commutative group structure on `CoxGroupPoints Φ` induced pointwise from characters. -/
noncomputable scoped instance instCommGroupCoxGroupPoints (Φ : Fan i) :
    CommGroup (CoxGroupPoints Φ) where
  mul g₁ g₂ := ⟨g₁.toMonoidHom * g₂.toMonoidHom⟩
  one := ⟨1⟩
  inv g := ⟨g.toMonoidHom⁻¹⟩
  div g₁ g₂ := ⟨g₁.toMonoidHom / g₂.toMonoidHom⟩
  npow n g := ⟨g.toMonoidHom ^ n⟩
  zpow z g := ⟨g.toMonoidHom ^ z⟩
  mul_assoc a b c := by
    exact CoxGroupPoints.ext (mul_assoc a.toMonoidHom b.toMonoidHom c.toMonoidHom)
  one_mul a := by exact CoxGroupPoints.ext (one_mul a.toMonoidHom)
  mul_one a := by exact CoxGroupPoints.ext (mul_one a.toMonoidHom)
  inv_mul_cancel a := by exact CoxGroupPoints.ext (inv_mul_cancel a.toMonoidHom)
  mul_comm a b := by exact CoxGroupPoints.ext (mul_comm a.toMonoidHom b.toMonoidHom)
  div_eq_mul_inv a b := by exact CoxGroupPoints.ext (div_eq_mul_inv a.toMonoidHom b.toMonoidHom)
  npow_zero a := by exact CoxGroupPoints.ext (pow_zero a.toMonoidHom)
  npow_succ n a := by exact CoxGroupPoints.ext (pow_succ a.toMonoidHom n)
  zpow_zero' a := by exact CoxGroupPoints.ext (zpow_zero a.toMonoidHom)
  zpow_succ' n a := by exact CoxGroupPoints.ext (DivInvMonoid.zpow_succ' n a.toMonoidHom)
  zpow_neg' n a := by exact CoxGroupPoints.ext (zpow_negSucc a.toMonoidHom n)

namespace CoxGroupPoints

/-- Evaluate a Cox group point `g` at an additive divisor class `c : Φ.ToricClassGroup`. -/
def evalClass {Φ : Fan i} (g : CoxGroupPoints Φ) (c : Φ.ToricClassGroup) : ℂˣ :=
  g.toMonoidHom (Multiplicative.ofAdd c)

@[simp, grind =]
theorem evalClass_mk {Φ : Fan i} (f : Multiplicative Φ.ToricClassGroup →* ℂˣ)
    (c : Φ.ToricClassGroup) :
    (CoxGroupPoints.mk f).evalClass c = f (Multiplicative.ofAdd c) := (rfl)

@[simp, grind =]
theorem evalClass_one {Φ : Fan i} (c : Φ.ToricClassGroup) :
    (1 : CoxGroupPoints Φ).evalClass c = 1 := (rfl)

@[simp, grind =]
theorem evalClass_mul {Φ : Fan i} (g₁ g₂ : CoxGroupPoints Φ) (c : Φ.ToricClassGroup) :
    (g₁ * g₂).evalClass c = g₁.evalClass c * g₂.evalClass c := (rfl)

@[simp, grind =]
theorem evalClass_inv {Φ : Fan i} (g : CoxGroupPoints Φ) (c : Φ.ToricClassGroup) :
    g⁻¹.evalClass c = (g.evalClass c)⁻¹ := (rfl)

@[simp, grind =]
theorem evalClass_zero {Φ : Fan i} (g : CoxGroupPoints Φ) :
    g.evalClass 0 = 1 := map_one g.toMonoidHom

@[simp, grind =]
theorem evalClass_add {Φ : Fan i} (g : CoxGroupPoints Φ) (c₁ c₂ : Φ.ToricClassGroup) :
    g.evalClass (c₁ + c₂) = g.evalClass c₁ * g.evalClass c₂ := by
  simp [evalClass, ofAdd_add]

@[simp, grind =]
theorem evalClass_zsmul {Φ : Fan i} (g : CoxGroupPoints Φ) (k : ℤ) (c : Φ.ToricClassGroup) :
    g.evalClass (k • c) = g.evalClass c ^ k := by
  simp [evalClass, ofAdd_zsmul]

theorem ext_evalClass {Φ : Fan i} {g₁ g₂ : CoxGroupPoints Φ}
    (h : ∀ c : Φ.ToricClassGroup, g₁.evalClass c = g₂.evalClass c) : g₁ = g₂ :=
  CoxGroupPoints.ext <| MonoidHom.ext fun x ↦ h (Multiplicative.toAdd x)

/-- Multiplicative isomorphism with `Multiplicative Φ.ToricClassGroup →* ℂˣ`. -/
def toMonoidHomMulEquiv (Φ : Fan i) :
    CoxGroupPoints Φ ≃* (Multiplicative Φ.ToricClassGroup →* ℂˣ) where
  toFun := CoxGroupPoints.toMonoidHom
  invFun := CoxGroupPoints.mk
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_mul' _ _ := by rfl

end CoxGroupPoints

/-- Functor-of-points isomorphism identifying `ℂ`-algebra homomorphisms out of
`CoxGroupCoordinateRing Φ` (under convolution) with `CoxGroupPoints Φ`. -/
noncomputable def coxGroupPointsMulEquiv (Φ : Fan i) :
    WithConv (CoxGroupCoordinateRing Φ →ₐ[ℂ] ℂ) ≃* CoxGroupPoints Φ :=
  DiagonalizableGroup.pointsMulEquiv.trans (CoxGroupPoints.toMonoidHomMulEquiv Φ).symm

@[simp, grind =]
theorem coxGroupPointsMulEquiv_evalClass (Φ : Fan i)
    (f : WithConv (CoxGroupCoordinateRing Φ →ₐ[ℂ] ℂ)) (c : Φ.ToricClassGroup) :
    (coxGroupPointsMulEquiv Φ f).evalClass c =
      DiagonalizableGroup.charOfPoint f.ofConv (Multiplicative.ofAdd c) := (rfl)

/-- Diagonalizability of `CoxGroupCoordinateRing Φ`: its group-like elements span the coordinate
Hopf algebra over `ℂ`. -/
theorem coxGroupCoordinateRing_groupLikeSpan_eq_top (Φ : Fan i) :
    Subcoalgebra.groupLikeSetSpan (R := ℂ) (C := CoxGroupCoordinateRing Φ) Set.univ = ⊤ :=
  TauCeti.MonoidAlgebra.groupLikeSetSpan_eq_top ℂ (Multiplicative Φ.ToricClassGroup)

/-- Canonical isomorphism between the additive character group `Additive (GroupLike ℂ ℂ[G])` of the
Cox group coordinate Hopf algebra and the divisor class group `Φ.ToricClassGroup`. -/
noncomputable def coxGroupCharacterEquiv (Φ : Fan i) :
    Additive (_root_.GroupLike ℂ (CoxGroupCoordinateRing Φ)) ≃+ Φ.ToricClassGroup :=
  (TauCeti.MonoidAlgebra.groupLikeEquiv (R := ℂ)
    (H := Multiplicative Φ.ToricClassGroup)).toAdditive.trans
    { toFun := fun x ↦ Multiplicative.toAdd (Additive.toMul x)
      invFun := fun c ↦ Additive.ofMul (Multiplicative.ofAdd c)
      left_inv := fun _ ↦ by rfl
      right_inv := fun _ ↦ by rfl
      map_add' := fun _ _ ↦ by rfl }

@[simp, grind =]
theorem coxGroupCharacterEquiv_symm_val (Φ : Fan i) (c : Φ.ToricClassGroup) :
    (Additive.toMul ((coxGroupCharacterEquiv Φ).symm c)).val =
      MonoidAlgebra.single (Multiplicative.ofAdd c) (1 : ℂ) := by
  let e := TauCeti.MonoidAlgebra.groupLikeEquiv (R := ℂ) (H := Multiplicative Φ.ToricClassGroup)
  have hg : e (Additive.toMul ((coxGroupCharacterEquiv Φ).symm c)) = Multiplicative.ofAdd c :=
    e.apply_symm_apply (Multiplicative.ofAdd c)
  exact (TauCeti.MonoidAlgebra.groupLikeEquiv_apply_eq_iff (R := ℂ) _ _).mp hg

/-- Character `χ_D : CoxGroupPoints Φ →* ℂˣ` attached to a divisor class `D : Φ.ToricClassGroup`. -/
def coxCharacterOfClass (Φ : Fan i) (D : Φ.ToricClassGroup) : CoxGroupPoints Φ →* ℂˣ where
  toFun g := g.evalClass D
  map_one' := by rfl
  map_mul' _ _ := by rfl

@[simp, grind =]
theorem coxCharacterOfClass_apply (Φ : Fan i) (D : Φ.ToricClassGroup) (g : CoxGroupPoints Φ) :
    coxCharacterOfClass Φ D g = g.evalClass D := (rfl)

/-- Inclusion of `CoxGroupPoints Φ` into the coordinate torus `Φ.Ray → ℂˣ`. -/
noncomputable def coxGroupToTorus (Φ : Fan i) : CoxGroupPoints Φ →* (Φ.Ray → ℂˣ) where
  toFun g ρ := g.evalClass (Φ.toToricClassGroup (Φ.primeDivisor ρ))
  map_one' := by rfl
  map_mul' _ _ := by rfl

@[simp, grind =]
theorem coxGroupToTorus_apply (Φ : Fan i) (g : CoxGroupPoints Φ) (ρ : Φ.Ray) :
    coxGroupToTorus Φ g ρ = g.evalClass (Φ.toToricClassGroup (Φ.primeDivisor ρ)) := (rfl)

/-- The inclusion `coxGroupToTorus Φ : CoxGroupPoints Φ →* (Φ.Ray → ℂˣ)` is injective. -/
theorem coxGroupToTorus_injective (Φ : Fan i) : Function.Injective (coxGroupToTorus Φ) := by
  intro g₁ g₂ h
  refine CoxGroupPoints.ext_evalClass fun c ↦ ?_
  obtain ⟨D, rfl⟩ := Φ.toToricClassGroup_surjective c
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D₁ D₂ h₁ h₂ => simp [h₁, h₂]
  | single ρ k =>
    have hρ : g₁.evalClass (Φ.toToricClassGroup (Φ.primeDivisor ρ)) =
        g₂.evalClass (Φ.toToricClassGroup (Φ.primeDivisor ρ)) := congrFun h ρ
    have hsingle : Finsupp.single ρ k = k • Φ.primeDivisor ρ := by
      ext ν; simp [Fan.primeDivisor_def, Finsupp.single_apply]
    rw [hsingle, map_zsmul, CoxGroupPoints.evalClass_zsmul, CoxGroupPoints.evalClass_zsmul, hρ]

/-- Quotient map `(Φ.Ray → ℂˣ) →* (Multiplicative (N →+ ℤ) →* ℂˣ)` to the dense torus `T_N`. -/
noncomputable def torusQuotientMap (Φ : Fan i) :
    (Φ.Ray → ℂˣ) →* (Multiplicative (N →+ ℤ) →* ℂˣ) :=
  let _ := Fintype.ofFinite Φ.Ray
  { toFun := fun t ↦
      { toFun := fun m ↦ ∏ ρ : Φ.Ray, t ρ ^ (Multiplicative.toAdd m) (Φ.rayGenerator ρ)
        map_one' := by simp
        map_mul' := fun m₁ m₂ ↦ by
          simp only [toAdd_mul, AddMonoidHom.add_apply, zpow_add, Finset.prod_mul_distrib] }
    map_one' := by exact MonoidHom.ext fun _ ↦ by simp
    map_mul' := fun t₁ t₂ ↦ by
      exact MonoidHom.ext fun _ ↦ by simp [Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib] }

theorem torusQuotientMap_apply (Φ : Fan i) [inst : Fintype Φ.Ray] (t : Φ.Ray → ℂˣ) (m : N →+ ℤ) :
    torusQuotientMap Φ t (Multiplicative.ofAdd m) =
      ∏ ρ : Φ.Ray, t ρ ^ m (Φ.rayGenerator ρ) := by
  have hsub : inst = Fintype.ofFinite Φ.Ray := Subsingleton.elim _ _
  subst hsub
  rfl

/-- Character-evaluation characterization of the Cox group inside `(ℂˣ)^{Φ(1)}`:
`t ∈ Set.range (coxGroupToTorus Φ)` iff `∏_ρ t_ρ^{⟨m, u_ρ⟩} = 1` for every `m : N →+ ℤ`. -/
theorem mem_range_coxGroupToTorus_iff (Φ : Fan i) [Fintype Φ.Ray] (t : Φ.Ray → ℂˣ) :
    t ∈ Set.range (coxGroupToTorus Φ) ↔
      ∀ m : N →+ ℤ, ∏ ρ : Φ.Ray, t ρ ^ m (Φ.rayGenerator ρ) = 1 := by
  constructor
  · rintro ⟨g, rfl⟩ m
    have hdiv := eq_sum_primeDivisor Φ (Φ.principalDivisorHom m)
    have hprod : (∏ ρ : Φ.Ray,
        g.evalClass (Φ.toToricClassGroup (Φ.primeDivisor ρ)) ^ m (Φ.rayGenerator ρ)) =
        g.evalClass (Φ.toToricClassGroup
          (∑ ρ : Φ.Ray, m (Φ.rayGenerator ρ) • Φ.primeDivisor ρ)) := by
      rw [map_sum]
      induction (Finset.univ : Finset Φ.Ray) using Finset.cons_induction with
      | empty => simp
      | cons ρ s hρ ih =>
        rw [Finset.prod_cons, Finset.sum_cons, CoxGroupPoints.evalClass_add, ih, map_zsmul,
          CoxGroupPoints.evalClass_zsmul]
    simp only [Φ.principalDivisorHom_apply] at hdiv
    simpa [coxGroupToTorus_apply, ← hdiv] using hprod
  · intro hm
    let fDiv : (Φ.Ray →₀ ℤ) →+ Additive ℂˣ :=
      Finsupp.liftAddHom fun ρ : Φ.Ray ↦
        { toFun := fun k : ℤ ↦ Additive.ofMul (t ρ ^ k)
          map_zero' := by simp
          map_add' := fun a b ↦ by rw [zpow_add, ofMul_mul] }
    have hf_princ : ∀ m : N →+ ℤ, fDiv (Φ.principalDivisorHom m) = 0 := fun m ↦ by
      have hsupp : fDiv (Φ.principalDivisorHom m) =
          ∑ ρ : Φ.Ray, Additive.ofMul (t ρ ^ m (Φ.rayGenerator ρ)) := by
        change (Φ.principalDivisorHom m).sum (fun ρ k ↦ Additive.ofMul (t ρ ^ k)) = _
        rw [Finsupp.sum_fintype]
        · exact Finset.sum_congr rfl fun ρ _ ↦ by simp [Φ.principalDivisorHom_apply]
        · intro ρ; simp
      rw [hsupp, ← ofMul_prod, hm m, ofMul_one]
    let gAdd : Φ.ToricClassGroup →+ Additive ℂˣ := Φ.liftToricClassGroup fDiv hf_princ
    let g : CoxGroupPoints Φ :=
      ⟨{ toFun := fun x ↦ Additive.toMul (gAdd (Multiplicative.toAdd x))
         map_one' := by simp
         map_mul' := fun x y ↦ by rw [toAdd_mul, map_add, toMul_add] }⟩
    refine ⟨g, funext fun ρ ↦ ?_⟩
    have hval : gAdd (Φ.toToricClassGroup (Φ.primeDivisor ρ)) = Additive.ofMul (t ρ) := by
      rw [Φ.liftToricClassGroup_toToricClassGroup, Fan.primeDivisor_def]
      simp [fDiv]
    simpa [coxGroupToTorus_apply, g] using congrArg Additive.toMul hval

/-- Exactness of `1 → CoxGroupPoints Φ → (Φ.Ray → ℂˣ) → (Multiplicative (N →+ ℤ) →* ℂˣ)`. -/
theorem range_coxGroupToTorus_eq_ker_torusQuotientMap (Φ : Fan i) :
    (coxGroupToTorus Φ).range = (torusQuotientMap Φ).ker := by
  let _ := Fintype.ofFinite Φ.Ray
  ext t
  rw [MonoidHom.mem_range, ← Set.mem_range, mem_range_coxGroupToTorus_iff, MonoidHom.mem_ker]
  constructor
  · intro hm
    refine MonoidHom.ext fun x ↦ ?_
    change torusQuotientMap Φ t (Multiplicative.ofAdd (Multiplicative.toAdd x)) = 1
    rw [torusQuotientMap_apply]
    exact hm (Multiplicative.toAdd x)
  · intro ht m
    simpa [torusQuotientMap_apply] using congrArg (fun φ ↦ φ (Multiplicative.ofAdd m)) ht

/-- Baer injectivity of `Additive ℂˣ` as a `ℤ`-module, obtained from complex logarithm roots. -/
private theorem baer_additive_complexUnits : Module.Baer ℤ (Additive ℂˣ) := by
  let instDiv : DivisibleBy (Additive ℂˣ) ℤ :=
    { div := fun a n ↦
        if n = 0 then 0
        else Additive.ofMul (Units.mk0
          (Complex.exp (Complex.log ((Additive.toMul a : ℂˣ) : ℂ) / (n : ℂ)))
          (Complex.exp_ne_zero _))
      div_zero := fun _ ↦ rfl
      div_cancel := fun {n} a hn ↦ by
        simp only [hn, ↓reduceIte]
        apply Additive.toMul.injective
        ext
        simp only [toMul_zsmul, Units.val_zpow_eq_zpow_val, toMul_ofMul, Units.val_mk0,
          ← Complex.exp_int_mul]
        have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
        rw [mul_div_cancel₀ _ hnC, Complex.exp_log (Additive.toMul a).ne_zero] }
  exact @Module.Baer.of_divisible (Additive ℂˣ) _ instDiv

/-- When `Φ.HasSpanningRays` (in particular when `Φ.IsComplete`), `torusQuotientMap Φ` is
surjective onto `Multiplicative (N →+ ℤ) →* ℂˣ`. -/
theorem torusQuotientMap_surjective {Φ : Fan i} (hspan : Φ.HasSpanningRays) :
    Function.Surjective (torusQuotientMap Φ) := by
  let _ := Fintype.ofFinite Φ.Ray
  intro χ
  let χAdd : (N →+ ℤ) →+ Additive ℂˣ :=
    { toFun := fun m ↦ Additive.ofMul (χ (Multiplicative.ofAdd m))
      map_zero' := by simp
      map_add' := fun m₁ m₂ ↦ by rw [ofAdd_add, map_mul, ofMul_mul] }
  obtain ⟨h, hh⟩ := baer_additive_complexUnits.extension_property_addMonoidHom
    Φ.principalDivisorHom (Φ.principalDivisorHom_injective_iff.mpr hspan) χAdd
  refine ⟨fun ρ ↦ Additive.toMul (h (Φ.primeDivisor ρ)), MonoidHom.ext fun x ↦ ?_⟩
  let m : N →+ ℤ := Multiplicative.toAdd x
  change torusQuotientMap Φ _ (Multiplicative.ofAdd m) = χ (Multiplicative.ofAdd m)
  rw [torusQuotientMap_apply]
  have hdiv := eq_sum_primeDivisor Φ (Φ.principalDivisorHom m)
  have hm := DFunLike.congr_fun hh m
  rw [AddMonoidHom.comp_apply, hdiv, map_sum] at hm
  apply Additive.ofMul.injective
  rw [ofMul_prod]
  simpa [χAdd, Φ.principalDivisorHom_apply, map_zsmul] using hm

/-- Point-separation of `CoxGroupPoints Φ` on `Φ.ToricClassGroup`: every nonzero class `c ≠ 0` is
detected by some complex character `g : CoxGroupPoints Φ` with `g.evalClass c ≠ 1`. -/
theorem exists_coxGroupPoints_evalClass_ne_one {Φ : Fan i} {c : Φ.ToricClassGroup} (hc : c ≠ 0) :
    ∃ g : CoxGroupPoints Φ, g.evalClass c ≠ 1 := by
  let H : AddSubgroup Φ.ToricClassGroup := AddSubgroup.zmultiples c
  suffices ∃ φ₀ : H →+ Additive ℂˣ, φ₀ ⟨c, AddSubgroup.mem_zmultiples c⟩ ≠ 0 by
    obtain ⟨φ₀, hφ₀⟩ := this
    obtain ⟨h, hh⟩ := baer_additive_complexUnits.extension_property_addMonoidHom
      H.subtype Subtype.val_injective φ₀
    refine ⟨⟨{ toFun := fun x ↦ Additive.toMul (h (Multiplicative.toAdd x))
               map_one' := by simp
               map_mul' := fun x y ↦ by rw [toAdd_mul, map_add, toMul_add] }⟩, ?_⟩
    intro heq
    apply hφ₀
    have hc_eq := DFunLike.congr_fun hh ⟨c, AddSubgroup.mem_zmultiples c⟩
    rw [AddMonoidHom.comp_apply, H.subtype_apply] at hc_eq
    rw [← hc_eq]
    exact Additive.toMul.injective (by simpa [CoxGroupPoints.evalClass] using heq)
  by_cases htor : ∃ n : ℕ, 0 < n ∧ n • c = 0
  · classical
    let n : ℕ := Nat.find htor
    have hn_spec : 0 < n ∧ n • c = 0 := Nat.find_spec htor
    have hn_gt : 1 < n := by
      by_contra hle
      have hn1 : n = 1 := by omega
      exact hc (by simpa [hn1] using hn_spec.2)
    let ζ : ℂˣ := Units.mk0 (Complex.exp (2 * ↑Real.pi * Complex.I / (n : ℂ)))
      (Complex.exp_ne_zero _)
    have hζ_pow : ζ ^ n = 1 := by
      ext
      simp only [ζ, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, ← Complex.exp_nat_mul]
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_spec.1.ne'
      rw [mul_div_cancel₀ _ hnC,
        show (2 : ℂ) * ↑Real.pi * Complex.I = (1 : ℤ) * (2 * ↑Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I 1
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      have hval : Complex.exp (2 * ↑Real.pi * Complex.I / (n : ℂ)) = 1 :=
        congrArg Units.val h1
      rw [Complex.exp_eq_one_iff] at hval
      obtain ⟨m, hm⟩ := hval
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_spec.1.ne'
      have hpi : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hmn : (1 : ℂ) = (m : ℂ) * (n : ℂ) := by
        have hmul := congrArg (· * (n : ℂ)) hm
        rw [div_mul_cancel₀ _ hnC] at hmul
        exact mul_right_cancel₀ hpi (by linear_combination hmul)
      have hmnZ : (1 : ℤ) = m * (n : ℤ) := by exact_mod_cast hmn
      have hdvd : (n : ℤ) ∣ 1 := ⟨m, by linarith⟩
      have hn_le : n ≤ 1 := Int.ofNat_le.mp (Int.le_of_dvd zero_lt_one hdvd)
      omega
    have hrel : ∀ a : ℤ, a • c = 0 → a • Additive.ofMul ζ = 0 := by
      intro a ha
      let r : ℕ := (a % (n : ℤ)).toNat
      have hnZ : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn_spec.1
      have hr_lt : r < n := by
        have := Int.emod_lt_of_pos a hnZ
        have := Int.emod_nonneg a hnZ.ne'
        omega
      have hr_eq : (r : ℤ) = a - (a / (n : ℤ)) * (n : ℤ) := by
        have h1 : (r : ℤ) = a % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a hnZ.ne')
        have h2 := Int.mul_ediv_add_emod a (n : ℤ)
        linarith
      have hrc : r • c = 0 := by
        rw [← natCast_zsmul, hr_eq, sub_zsmul, mul_zsmul, natCast_zsmul, ha, hn_spec.2,
          smul_zero]
        abel
      have hr0 : r = 0 := by
        by_contra hr_ne
        exact Nat.find_min htor hr_lt ⟨Nat.pos_of_ne_zero hr_ne, hrc⟩
      have ha_eq : a = (a / (n : ℤ)) * (n : ℤ) := by
        have h1 : (r : ℤ) = 0 := by exact_mod_cast hr0
        linarith
      rw [ha_eq, mul_zsmul, natCast_zsmul]
      have hn0 : n • Additive.ofMul ζ = 0 :=
        Additive.toMul.injective (by simpa using hζ_pow)
      rw [hn0, smul_zero]
    let rep : ∀ y : H, ∃ a : ℤ, a • c = y.1 := fun y ↦ AddSubgroup.mem_zmultiples_iff.mp y.2
    refine ⟨{ toFun := fun y ↦ (rep y).choose • Additive.ofMul ζ
              map_zero' := hrel _ (rep 0).choose_spec
              map_add' := fun y₁ y₂ ↦ by
                have hdiff : ((rep (y₁ + y₂)).choose - ((rep y₁).choose + (rep y₂).choose)) • c =
                    0 := by
                  rw [sub_zsmul, add_zsmul, (rep (y₁ + y₂)).choose_spec, (rep y₁).choose_spec,
                    (rep y₂).choose_spec, AddSubgroup.coe_add]
                  abel
                have h0 := hrel _ hdiff
                rw [sub_zsmul, add_zsmul] at h0
                exact sub_eq_zero.mp h0 }, ?_⟩
    intro h0
    change (rep ⟨c, AddSubgroup.mem_zmultiples c⟩).choose • Additive.ofMul ζ = 0 at h0
    have hdiff : ((rep ⟨c, AddSubgroup.mem_zmultiples c⟩).choose - 1) • c = 0 := by
      rw [sub_zsmul, one_zsmul, (rep ⟨c, AddSubgroup.mem_zmultiples c⟩).choose_spec]
      abel
    have hζ0 := hrel _ hdiff
    rw [sub_zsmul, one_zsmul, h0, zero_add, neg_eq_zero] at hζ0
    exact hζ_ne (Additive.ofMul.injective (by simpa using hζ0))
  · have hinj : ∀ a : ℤ, a • c = 0 → a = 0 := by
      intro a ha
      by_contra hne
      apply htor
      refine ⟨a.natAbs, Int.natAbs_pos.mpr hne, ?_⟩
      rcases Int.natAbs_eq a with hpos | hneg
      · rw [← natCast_zsmul, ← hpos, ha]
      · have hneg' : (a.natAbs : ℤ) = -a := by omega
        rw [← natCast_zsmul, hneg', neg_zsmul, ha, neg_zero]
    let u₂ : ℂˣ := Units.mk0 2 two_ne_zero
    let rep : ∀ y : H, ∃ a : ℤ, a • c = y.1 := fun y ↦ AddSubgroup.mem_zmultiples_iff.mp y.2
    refine ⟨{ toFun := fun y ↦ (rep y).choose • Additive.ofMul u₂
              map_zero' := by rw [hinj _ (rep 0).choose_spec, zero_zsmul]
              map_add' := fun y₁ y₂ ↦ by
                have hdiff : ((rep (y₁ + y₂)).choose - ((rep y₁).choose + (rep y₂).choose)) • c =
                    0 := by
                  rw [sub_zsmul, add_zsmul, (rep (y₁ + y₂)).choose_spec, (rep y₁).choose_spec,
                    (rep y₂).choose_spec, AddSubgroup.coe_add]
                  abel
                rw [sub_eq_zero.mp (hinj _ hdiff), add_zsmul] }, ?_⟩
    intro h0
    change (rep ⟨c, AddSubgroup.mem_zmultiples c⟩).choose • Additive.ofMul u₂ = 0 at h0
    have h1 : ((rep ⟨c, AddSubgroup.mem_zmultiples c⟩).choose - 1) • c = 0 := by
      rw [sub_zsmul, one_zsmul, (rep ⟨c, AddSubgroup.mem_zmultiples c⟩).choose_spec]
      abel
    have ha1 : (rep ⟨c, AddSubgroup.mem_zmultiples c⟩).choose = 1 := sub_eq_zero.mp (hinj _ h1)
    rw [ha1, one_zsmul] at h0
    have hu2 : (2 : ℂ) = 1 := congrArg Units.val (Additive.ofMul.injective h0)
    norm_num at hu2

/-! #### Coordinate, Cox Ring, and Chart Actions of `CoxGroupPoints Φ` -/

/-- Coordinate action `(g • x) ρ = (coxGroupToTorus Φ g ρ : ℂ) * x ρ` on `Φ.Ray → ℂ`. -/
noncomputable scoped instance instDistribMulActionCoxGroupPointsAffine (Φ : Fan i) :
    DistribMulAction (CoxGroupPoints Φ) (Φ.Ray → ℂ) where
  smul g x ρ := (coxGroupToTorus Φ g ρ : ℂ) * x ρ
  one_smul x := by exact funext fun ρ ↦ one_mul (x ρ)
  mul_smul g₁ g₂ x := by exact funext fun ρ ↦ mul_assoc _ _ _
  smul_zero g := by exact funext fun _ ↦ mul_zero _
  smul_add g x y := by exact funext fun _ ↦ mul_add _ _ _

@[simp, grind =]
theorem coxGroupPoints_smul_apply (Φ : Fan i) (g : CoxGroupPoints Φ) (x : Φ.Ray → ℂ) (ρ : Φ.Ray) :
    (g • x) ρ = (coxGroupToTorus Φ g ρ : ℂ) * x ρ := (rfl)

/-- Algebra endomorphism of `MvPolynomial Φ.Ray ℂ` given by the action of `g : CoxGroupPoints Φ`. -/
noncomputable def coxRingActionAlgHom (Φ : Fan i) (g : CoxGroupPoints Φ) :
    MvPolynomial Φ.Ray ℂ →ₐ[ℂ] MvPolynomial Φ.Ray ℂ :=
  MvPolynomial.aeval fun ρ : Φ.Ray ↦ MvPolynomial.C (coxGroupToTorus Φ g ρ : ℂ) * MvPolynomial.X ρ

@[simp, grind =]
theorem coxRingActionAlgHom_X (Φ : Fan i) (g : CoxGroupPoints Φ) (ρ : Φ.Ray) :
    coxRingActionAlgHom Φ g (MvPolynomial.X ρ) =
      MvPolynomial.C (coxGroupToTorus Φ g ρ : ℂ) * MvPolynomial.X ρ :=
  MvPolynomial.aeval_X _ ρ

theorem coxRingActionAlgHom_monomial (Φ : Fan i) (g : CoxGroupPoints Φ) (a : Φ.Ray →₀ ℕ) (c : ℂ) :
    coxRingActionAlgHom Φ g (MvPolynomial.monomial a c) =
      MvPolynomial.monomial a ((g.evalClass (Φ.coxDegreeHom a) : ℂ) * c) := by
  have hc : MvPolynomial.monomial a c = c • MvPolynomial.monomial a 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hc, map_smul]
  suffices h1 : ∀ b : Φ.Ray →₀ ℕ, coxRingActionAlgHom Φ g (MvPolynomial.monomial b 1) =
      MvPolynomial.monomial b (g.evalClass (Φ.coxDegreeHom b) : ℂ) by
    rw [h1 a, MvPolynomial.smul_monomial, smul_eq_mul, mul_comm]
  intro b
  induction b using Finsupp.induction_linear with
  | zero =>
    have h0 : MvPolynomial.monomial (0 : Φ.Ray →₀ ℕ) (1 : ℂ) = 1 := rfl
    rw [h0, map_one, map_zero, CoxGroupPoints.evalClass_zero, Units.val_one, h0]
  | add a₁ a₂ ha₁ ha₂ =>
    have hmul : MvPolynomial.monomial (a₁ + a₂) (1 : ℂ) =
        MvPolynomial.monomial a₁ 1 * MvPolynomial.monomial a₂ 1 := by
      rw [MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hmul, map_mul, ha₁, ha₂, MvPolynomial.monomial_mul_monomial, map_add,
      CoxGroupPoints.evalClass_add, Units.val_mul]
  | single ρ k =>
    induction k with
    | zero =>
      simp only [Finsupp.single_zero]
      have h0 : MvPolynomial.monomial (0 : Φ.Ray →₀ ℕ) (1 : ℂ) = 1 := rfl
      rw [h0, map_one, map_zero, CoxGroupPoints.evalClass_zero, Units.val_one, h0]
    | succ k ih =>
      have hsucc : Finsupp.single ρ (k + 1) = Finsupp.single ρ k + Finsupp.single ρ 1 := by
        rw [Finsupp.single_add]
      have hmul : MvPolynomial.monomial (Finsupp.single ρ k + Finsupp.single ρ 1) (1 : ℂ) =
          MvPolynomial.monomial (Finsupp.single ρ k) 1 * MvPolynomial.X ρ := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hsucc, hmul, map_mul, ih, coxRingActionAlgHom_X, MvPolynomial.X,
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, map_add,
        CoxGroupPoints.evalClass_add, Units.val_mul]
      simp [Φ.coxDegreeHom_single]

/-- Algebraic action of `CoxGroupPoints Φ` on the Cox polynomial ring `MvPolynomial Φ.Ray ℂ`. -/
noncomputable scoped instance instMulSemiringActionCoxRing (Φ : Fan i) :
    MulSemiringAction (CoxGroupPoints Φ) (MvPolynomial Φ.Ray ℂ) where
  smul g f := coxRingActionAlgHom Φ g f
  one_smul f := by
    have h1 : coxRingActionAlgHom Φ 1 = AlgHom.id ℂ _ :=
      MvPolynomial.algHom_ext fun ρ ↦ by simp
    exact DFunLike.congr_fun h1 f
  mul_smul g₁ g₂ f := by
    have hmul : (coxRingActionAlgHom Φ g₁).comp (coxRingActionAlgHom Φ g₂) =
        coxRingActionAlgHom Φ (g₁ * g₂) :=
      MvPolynomial.algHom_ext fun ρ ↦ by
        simp only [AlgHom.comp_apply, map_mul, coxRingActionAlgHom, MvPolynomial.aeval_C,
          Algebra.algebraMap_eq_smul_one, ← MvPolynomial.C_eq_smul_one, MvPolynomial.aeval_X,
          coxGroupToTorus_apply, CoxGroupPoints.evalClass_mul, Units.val_mul]
        ring
    exact (DFunLike.congr_fun hmul f).symm
  smul_zero g := by exact map_zero (coxRingActionAlgHom Φ g)
  smul_add g := by exact map_add (coxRingActionAlgHom Φ g)
  smul_one g := by exact map_one (coxRingActionAlgHom Φ g)
  smul_mul g := by exact map_mul (coxRingActionAlgHom Φ g)

@[simp, grind =]
theorem coxRing_smul_monomial (Φ : Fan i) (g : CoxGroupPoints Φ) (a : Φ.Ray →₀ ℕ) (c : ℂ) :
    g • MvPolynomial.monomial a c =
      MvPolynomial.monomial a ((g.evalClass (Φ.coxDegreeHom a) : ℂ) * c) :=
  coxRingActionAlgHom_monomial Φ g a c

@[simp, grind =]
theorem coxRing_smul_X (Φ : Fan i) (g : CoxGroupPoints Φ) (ρ : Φ.Ray) :
    g • (MvPolynomial.X ρ : MvPolynomial Φ.Ray ℂ) =
      MvPolynomial.C (coxGroupToTorus Φ g ρ : ℂ) * MvPolynomial.X ρ :=
  coxRingActionAlgHom_X Φ g ρ

/-- Compatibility of polynomial evaluation with the `CoxGroupPoints Φ` actions:
`eval x (g • f) = eval (g • x) f`. -/
theorem eval_coxRing_smul (Φ : Fan i) (g : CoxGroupPoints Φ) (x : Φ.Ray → ℂ)
    (f : MvPolynomial Φ.Ray ℂ) :
    MvPolynomial.eval x (g • f) = MvPolynomial.eval (g • x) f := by
  change (MvPolynomial.aeval x).comp (coxRingActionAlgHom Φ g) f = MvPolynomial.aeval (g • x) f
  refine DFunLike.congr_fun (MvPolynomial.algHom_ext fun ρ ↦ ?_) f
  simp

/-- Algebra endomorphism of `AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ)` given by `g`. -/
noncomputable def coxChartActionAlgHom (Φ : Fan i) (σ : Φ.cones) (g : CoxGroupPoints Φ) :
    AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ) →ₐ[ℂ]
      AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ) :=
  AddMonoidAlgebra.liftNCAlgHom (Algebra.ofId ℂ _)
    { toFun := fun u ↦ AddMonoidAlgebra.single (Multiplicative.toAdd u)
        (g.evalClass (Φ.coxChartDegreeHom σ (Multiplicative.toAdd u)) : ℂ)
      map_one' := by simp [AddMonoidAlgebra.one_def]
      map_mul' := fun u₁ u₂ ↦ by
        simp [toAdd_mul, AddMonoidAlgebra.single_mul_single] }
    fun _ _ ↦ mul_comm _ _

@[simp, grind =]
theorem coxChartActionAlgHom_single (Φ : Fan i) (σ : Φ.cones) (g : CoxGroupPoints Φ)
    (u : Φ.coxChartSubmonoid σ) (c : ℂ) :
    coxChartActionAlgHom Φ σ g (AddMonoidAlgebra.single u c) =
      AddMonoidAlgebra.single u ((g.evalClass (Φ.coxChartDegreeHom σ u) : ℂ) * c) := by
  simp [coxChartActionAlgHom, Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.single_mul_single, mul_comm c]

/-- Action of `CoxGroupPoints Φ` on the chart Laurent algebra
`AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ)`. -/
noncomputable scoped instance instMulSemiringActionCoxChart (Φ : Fan i) (σ : Φ.cones) :
    MulSemiringAction (CoxGroupPoints Φ) (AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ)) where
  smul g s := coxChartActionAlgHom Φ σ g s
  one_smul s := by
    change coxChartActionAlgHom Φ σ 1 s = s
    induction s using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => rw [map_add, hp, hq]
    | single u c => simp
  mul_smul g₁ g₂ s := by
    change coxChartActionAlgHom Φ σ (g₁ * g₂) s =
      coxChartActionAlgHom Φ σ g₁ (coxChartActionAlgHom Φ σ g₂ s)
    induction s using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | single u c => simp [mul_assoc]
  smul_zero g := by exact map_zero (coxChartActionAlgHom Φ σ g)
  smul_add g := by exact map_add (coxChartActionAlgHom Φ σ g)
  smul_one g := by exact map_one (coxChartActionAlgHom Φ σ g)
  smul_mul g := by exact map_mul (coxChartActionAlgHom Φ σ g)

scoped instance instSMulCommClassCoxChart (Φ : Fan i) (σ : Φ.cones) :
    SMulCommClass (CoxGroupPoints Φ) ℂ (AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ)) where
  smul_comm g r x := by exact map_smul (coxChartActionAlgHom Φ σ g) r x

@[simp, grind =]
theorem coxChart_smul_single (Φ : Fan i) (σ : Φ.cones) (g : CoxGroupPoints Φ)
    (u : Φ.coxChartSubmonoid σ) (c : ℂ) :
    g • AddMonoidAlgebra.single u c =
      AddMonoidAlgebra.single u ((g.evalClass (Φ.coxChartDegreeHom σ u) : ℂ) * c) :=
  coxChartActionAlgHom_single Φ σ g u c

private theorem coeff_coxChartActionAlgHom (Φ : Fan i) (σ : Φ.cones) (g : CoxGroupPoints Φ)
    (x : AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ)) (u : Φ.coxChartSubmonoid σ) :
    (coxChartActionAlgHom Φ σ g x).coeff u =
      (g.evalClass (Φ.coxChartDegreeHom σ u) : ℂ) * x.coeff u := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq, mul_add]
  | single v c =>
    rw [coxChartActionAlgHom_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with hvu
    · subst hvu; rfl
    · simp

/-- The `CoxGroupPoints Φ`-invariant subalgebra of the chart Laurent algebra equals its
`ToricClassGroup` degree-zero subalgebra `Φ.coxChartDegreeZeroSubalgebra ℂ σ`. -/
theorem fixedPoints_coxChart_eq_degreeZero (Φ : Fan i) (σ : Φ.cones) :
    FixedPoints.subalgebra ℂ (AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ)) (CoxGroupPoints Φ) =
      Φ.coxChartDegreeZeroSubalgebra ℂ σ := by
  ext x
  simp only [FixedPoints.mem_subalgebra, Φ.mem_coxChartDegreeZeroSubalgebra_iff,
    ← Φ.toToricClassGroup_eq_zero_iff, ← Φ.coxChartDegreeHom_apply]
  constructor
  · intro hx u hu
    by_contra hne
    obtain ⟨g, hg⟩ := exists_coxGroupPoints_evalClass_ne_one hne
    have hcoeff : (coxChartActionAlgHom Φ σ g x).coeff u = x.coeff u :=
      congrArg (fun y : AddMonoidAlgebra ℂ (Φ.coxChartSubmonoid σ) ↦ y.coeff u) (hx g)
    rw [coeff_coxChartActionAlgHom] at hcoeff
    have hcu : x.coeff u ≠ 0 := Finsupp.mem_support_iff.mp hu
    have hg1 : (g.evalClass (Φ.coxChartDegreeHom σ u) : ℂ) = 1 :=
      mul_right_cancel₀ hcu (by simpa using hcoeff)
    exact hg (Units.ext hg1)
  · intro hx g
    change coxChartActionAlgHom Φ σ g x = x
    conv_lhs => rw [← x.sum_coeff_single]
    conv_rhs => rw [← x.sum_coeff_single]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [coxChartActionAlgHom_single, hx u hu, CoxGroupPoints.evalClass_zero, Units.val_one, one_mul]

/-- `Φ.toCoxChartAlgHom ℂ σ` is equivariant for the `CoxGroupPoints Φ` actions. -/
theorem toCoxChartAlgHom_smul (Φ : Fan i) (σ : Φ.cones) (g : CoxGroupPoints Φ)
    (f : MvPolynomial Φ.Ray ℂ) :
    Φ.toCoxChartAlgHom ℂ σ (g • f) = g • Φ.toCoxChartAlgHom ℂ σ f := by
  induction f using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [coxRing_smul_monomial, Φ.toCoxChartAlgHom_monomial, Φ.toCoxChartAlgHom_monomial,
      coxChart_smul_single, Φ.coxChartDegreeHom_toCoxChartSubmonoid]
  | add p q hp hq =>
    rw [smul_add, map_add, map_add, smul_add, hp, hq]

/-! #### One-Parameter Subgroups `Γ(G)` and the Ray-Relation Exact Sequence -/

/-- The lattice `Γ(G) = Hom_ℤ(Cl(X_Φ), ℤ)` of one-parameter subgroups of the Cox group `G`. -/
abbrev OneParamSubgroup (Φ : Fan i) : Type _ :=
  Φ.ToricClassGroup →+ ℤ

/-- Equivalence between `OneParamSubgroup Φ` and Hopf-algebra cocharacters
`CoxGroupCoordinateRing Φ →ₐc[ℂ] MonoidAlgebra ℂ (Multiplicative ℤ)`. -/
noncomputable def oneParamBialgEquiv (Φ : Fan i) :
    OneParamSubgroup Φ ≃
      (CoxGroupCoordinateRing Φ →ₐc[ℂ] MonoidAlgebra ℂ (Multiplicative ℤ)) where
  toFun lam := MonoidAlgebra.mapDomainBialgHom ℂ (AddMonoidHom.toMultiplicative lam)
  invFun φ :=
    { toFun := fun c ↦ Multiplicative.toAdd
        (TauCeti.MonoidAlgebra.mapDomainBialgHomPreimage ℂ φ (Multiplicative.ofAdd c))
      map_zero' := by simp
      map_add' := fun c₁ c₂ ↦ by rw [ofAdd_add, map_mul, toAdd_mul] }
  left_inv lam := by
    refine AddMonoidHom.ext fun c ↦ ?_
    have h := congrArg (fun f ↦ f (Multiplicative.ofAdd c))
      (TauCeti.MonoidAlgebra.mapDomainBialgHomPreimage_mapDomainBialgHom ℂ
        (AddMonoidHom.toMultiplicative lam))
    exact congrArg Multiplicative.toAdd h
  right_inv φ := by
    exact TauCeti.MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHomPreimage ℂ φ

/-- Pairing `⟨D, λ⟩ : ℤ` between `D : Φ.ToricClassGroup` and `lam : OneParamSubgroup Φ`, matching
`TauCeti.DiagonalizableGroup.pairing`. -/
def coxPairing (Φ : Fan i) (D : Φ.ToricClassGroup) (lam : OneParamSubgroup Φ) : ℤ :=
  lam D

@[simp, grind =]
theorem coxPairing_apply (Φ : Fan i) (D : Φ.ToricClassGroup) (lam : OneParamSubgroup Φ) :
    coxPairing Φ D lam = lam D := (rfl)

theorem coxPairing_eq_diagonalizablePairing (Φ : Fan i) (D : Φ.ToricClassGroup)
    (lam : OneParamSubgroup Φ) :
    coxPairing Φ D lam =
      DiagonalizableGroup.pairing (Multiplicative.ofAdd D) (AddMonoidHom.toMultiplicative lam) := by
  rw [coxPairing, DiagonalizableGroup.pairing_def]
  rfl

/-- Cocharacter action `lam(t) : CoxGroupPoints Φ` attached to `lam : OneParamSubgroup Φ` and
`t : ℂˣ`. -/
def evalOneParamSubgroup (Φ : Fan i) (lam : OneParamSubgroup Φ) (t : ℂˣ) : CoxGroupPoints Φ :=
  ⟨{ toFun := fun c ↦ t ^ lam (Multiplicative.toAdd c)
     map_one' := by simp
     map_mul' := fun c₁ c₂ ↦ by rw [toAdd_mul, map_add, zpow_add] }⟩

@[simp, grind =]
theorem evalOneParamSubgroup_evalClass (Φ : Fan i) (lam : OneParamSubgroup Φ) (t : ℂˣ)
    (D : Φ.ToricClassGroup) :
    (evalOneParamSubgroup Φ lam t).evalClass D = t ^ coxPairing Φ D lam := (rfl)

/-- Embedding `Γ(G) →+ (Φ.Ray →₀ ℤ)` sending `λ` to `∑_ρ λ([D_ρ]) e_ρ`. -/
noncomputable def oneParamToRayDivisor (Φ : Fan i) : OneParamSubgroup Φ →+ (Φ.Ray →₀ ℤ) :=
  let _ := Fintype.ofFinite Φ.Ray
  { toFun := fun lam ↦
      Finsupp.equivFunOnFinite.symm fun ρ ↦ lam (Φ.toToricClassGroup (Φ.primeDivisor ρ))
    map_zero' := by ext ρ; simp
    map_add' := fun lam₁ lam₂ ↦ by ext ρ; simp }

@[simp, grind =]
theorem oneParamToRayDivisor_apply (Φ : Fan i) (lam : OneParamSubgroup Φ) (ρ : Φ.Ray) :
    oneParamToRayDivisor Φ lam ρ = lam (Φ.toToricClassGroup (Φ.primeDivisor ρ)) := by
  dsimp only [oneParamToRayDivisor]
  simp

/-- Pairing expansion `⟨[D], λ⟩ = ∑_ρ D(ρ) * λ_ρ` in ray coordinates. -/
theorem coxPairing_toToricClassGroup (Φ : Fan i) [Fintype Φ.Ray] (D : Φ.Ray →₀ ℤ)
    (lam : OneParamSubgroup Φ) :
    coxPairing Φ (Φ.toToricClassGroup D) lam =
      ∑ ρ : Φ.Ray, D ρ * oneParamToRayDivisor Φ lam ρ := by
  conv_lhs => rw [eq_sum_primeDivisor Φ D]
  simp [coxPairing, map_sum, map_zsmul]

/-- The embedding `oneParamToRayDivisor Φ : OneParamSubgroup Φ →+ (Φ.Ray →₀ ℤ)` is injective. -/
theorem oneParamToRayDivisor_injective (Φ : Fan i) :
    Function.Injective (oneParamToRayDivisor Φ) := by
  let _ := Fintype.ofFinite Φ.Ray
  rw [injective_iff_map_eq_zero]
  intro lam hlam
  refine AddMonoidHom.ext fun c ↦ ?_
  obtain ⟨D, rfl⟩ := Φ.toToricClassGroup_surjective c
  have h0 := coxPairing_toToricClassGroup Φ D lam
  rw [hlam] at h0
  simpa [coxPairing] using h0

/-- Ray-generator relation homomorphism `φ : (Φ.Ray →₀ ℤ) →+ N` sending `e_ρ ↦ u_ρ`. -/
noncomputable def rayRelationMap (Φ : Fan i) : (Φ.Ray →₀ ℤ) →+ N :=
  Finsupp.liftAddHom fun ρ : Φ.Ray ↦
    { toFun := fun k : ℤ ↦ k • Φ.rayGenerator ρ
      map_zero' := by exact zero_zsmul _
      map_add' := fun a b ↦ by exact add_zsmul _ a b }

@[simp, grind =]
theorem rayRelationMap_single (Φ : Fan i) (ρ : Φ.Ray) (k : ℤ) :
    rayRelationMap Φ (Finsupp.single ρ k) = k • Φ.rayGenerator ρ := by
  simp [rayRelationMap]

@[simp, grind =]
theorem rayRelationMap_primeDivisor (Φ : Fan i) (ρ : Φ.Ray) :
    rayRelationMap Φ (Φ.primeDivisor ρ) = Φ.rayGenerator ρ := by
  simp [Fan.primeDivisor_def]

theorem rayRelationMap_apply_fintype (Φ : Fan i) [Fintype Φ.Ray] (b : Φ.Ray →₀ ℤ) :
    rayRelationMap Φ b = ∑ ρ : Φ.Ray, b ρ • Φ.rayGenerator ρ := by
  change b.sum (fun ρ k ↦ k • Φ.rayGenerator ρ) = _
  exact Finsupp.sum_fintype b (fun ρ k ↦ k • Φ.rayGenerator ρ) fun ρ ↦ zero_zsmul _

/-- Exactness of `0 → Γ(G) → ℤ^{Φ(1)} → N`: a tuple `b : Φ.Ray →₀ ℤ` comes from a one-parameter
subgroup of `G` iff `∑_ρ b_ρ u_ρ = 0`. -/
theorem mem_range_oneParamToRayDivisor_iff (Φ : Fan i) (b : Φ.Ray →₀ ℤ) :
    b ∈ Set.range (oneParamToRayDivisor Φ) ↔ rayRelationMap Φ b = 0 := by
  let _ := Fintype.ofFinite Φ.Ray
  let _ := Φ.lattice.free
  let _ := Φ.lattice.finite
  constructor
  · rintro ⟨lam, rfl⟩
    let bN := Module.Free.chooseBasis ℤ N
    refine bN.ext_elem fun j ↦ ?_
    let m : N →+ ℤ := (bN.coord j).toAddMonoidHom
    change m (rayRelationMap Φ (oneParamToRayDivisor Φ lam)) = m 0
    rw [map_zero, rayRelationMap_apply_fintype, map_sum]
    have hpair := coxPairing_toToricClassGroup Φ (Φ.principalDivisorHom m) lam
    rw [Φ.toToricClassGroup_principalDivisorHom, coxPairing_apply, map_zero] at hpair
    calc ∑ x : Φ.Ray, m (oneParamToRayDivisor Φ lam x • Φ.rayGenerator x)
      _ = ∑ x : Φ.Ray, m (Φ.rayGenerator x) * oneParamToRayDivisor Φ lam x :=
          Finset.sum_congr rfl fun x _ ↦ by rw [map_zsmul, smul_eq_mul, mul_comm]
      _ = 0 := by simpa only [Φ.principalDivisorHom_apply] using hpair.symm
  · intro hb
    let fDiv : (Φ.Ray →₀ ℤ) →+ ℤ :=
      { toFun := fun D ↦ ∑ ρ : Φ.Ray, D ρ * b ρ
        map_zero' := by simp
        map_add' := fun D₁ D₂ ↦ by simp [add_mul, Finset.sum_add_distrib] }
    have hf_princ : ∀ m : N →+ ℤ, fDiv (Φ.principalDivisorHom m) = 0 := fun m ↦ by
      have hm0 : m (rayRelationMap Φ b) = 0 := by rw [hb, map_zero]
      rw [rayRelationMap_apply_fintype, map_sum] at hm0
      calc ∑ ρ : Φ.Ray, Φ.principalDivisorHom m ρ * b ρ
        _ = ∑ ρ : Φ.Ray, m (b ρ • Φ.rayGenerator ρ) :=
            Finset.sum_congr rfl fun ρ _ ↦ by
              rw [Φ.principalDivisorHom_apply, map_zsmul, smul_eq_mul, mul_comm]
        _ = 0 := hm0
    refine ⟨Φ.liftToricClassGroup fDiv hf_princ, ?_⟩
    ext ν
    simp only [oneParamToRayDivisor_apply, Φ.liftToricClassGroup_toToricClassGroup, fDiv,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single ν]
    · simp
    · intro ρ _ hρν; simp [Φ.primeDivisor_apply_of_ne hρν]
    · intro hν; exact absurd (Finset.mem_univ ν) hν

/-- Exactness of `OneParamSubgroup Φ →+ (Φ.Ray →₀ ℤ) →+ N`. -/
theorem exact_oneParamToRayDivisor_rayRelationMap (Φ : Fan i) :
    Function.Exact (oneParamToRayDivisor Φ) (rayRelationMap Φ) :=
  fun b ↦ (mem_range_oneParamToRayDivisor_iff Φ b).symm

/-- Canonical isomorphism `OneParamSubgroup Φ ≃+ (rayRelationMap Φ).ker` identifying `Γ(G)` with
the lattice `N_rel` of integer relations among the primitive ray generators. -/
noncomputable def oneParamEquivRayRelations (Φ : Fan i) :
    OneParamSubgroup Φ ≃+ (rayRelationMap Φ).ker :=
  AddEquiv.ofBijective
    ((oneParamToRayDivisor Φ).codRestrict (rayRelationMap Φ).ker fun lam ↦
      (exact_oneParamToRayDivisor_rayRelationMap Φ _).mpr ⟨lam, rfl⟩)
    ⟨fun _ _ h ↦ oneParamToRayDivisor_injective Φ (congrArg Subtype.val h),
      fun ⟨b, hb⟩ ↦ by
        obtain ⟨lam, rfl⟩ := (exact_oneParamToRayDivisor_rayRelationMap Φ b).mp hb
        exact ⟨lam, rfl⟩⟩

@[simp, grind =]
theorem coe_oneParamEquivRayRelations (Φ : Fan i) (lam : OneParamSubgroup Φ) :
    (oneParamEquivRayRelations Φ lam : Φ.Ray →₀ ℤ) = oneParamToRayDivisor Φ lam := (rfl)

end CoxGroup

section CoxGroupHopf

universe u

variable {N V : Type u} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- When `Φ.HasSpanningRays`, the character exact sequence `0 → M → ℤ^{Φ(1)} → Cl(X_Φ) → 0` induces
a short exact sequence of commutative Hopf algebras presenting the Cox group as a closed subgroup
of `D(ℤ^{Φ(1)})` with quotient `T_N = D(M)`. -/
theorem isShortExact_coxGroupHopf {Φ : Fan i} (hspan : Φ.HasSpanningRays) :
    CommHopfAlgCat.IsShortExact
      (CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom ℂ
        (AddMonoidHom.toMultiplicative Φ.principalDivisorHom)))
      (CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom ℂ
        (AddMonoidHom.toMultiplicative Φ.toToricClassGroup))) := by
  refine DiagonalizableGroup.isShortExact_mapDomainBialgHom ℂ _ _ ?_ ?_ ?_
  · intro x y hxy
    exact Multiplicative.toAdd.injective
      ((Φ.principalDivisorHom_injective_iff.mpr hspan) (congrArg Multiplicative.toAdd hxy))
  · intro z
    obtain ⟨D, hD⟩ := Φ.toToricClassGroup_surjective (Multiplicative.toAdd z)
    refine ⟨Multiplicative.ofAdd D, ?_⟩
    simp [hD]
  · ext z
    simp only [MonoidHom.mem_range, MonoidHom.mem_ker, AddMonoidHom.coe_toMultiplicative,
      Function.comp_apply, ofAdd_eq_one, Φ.toToricClassGroup_eq_zero_iff, AddMonoidHom.mem_range]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨Multiplicative.toAdd m, congrArg Multiplicative.toAdd hm⟩,
      fun ⟨m, hm⟩ ↦ ⟨Multiplicative.ofAdd m, by simp [hm]⟩⟩

end CoxGroupHopf

end Papers.arxiv_2102_02686
