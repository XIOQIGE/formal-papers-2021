module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Shukun Wang, "Rota-Baxter
   $C^{\ast}$-algebras", arXiv:2109.07572, https://arxiv.org/abs/2109.07572. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.RotaBaxter.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.CStarAlgebra.Unitization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Rota–Baxter $C^{\ast}$-Algebras: Core Definitions, Volterra Operator, and Derivations

This module formalizes Section 2.1 of Zhonghua Li and Shukun Wang, *Rota-Baxter $C^{\ast}$-algebras*
(`arXiv:2109.07572`):

1. Bundled Rota–Baxter $C^{\ast}$-algebras, Rota–Baxter $C^{\ast}$-subalgebras, and Rota–Baxter
   $C^{\ast}$-algebra homomorphisms over $\mathbb{C}$.
2. The Volterra integral operator $T(f)(x) = \int_0^x f(s)\,ds$ on $C([0,1], \mathbb{C})$ as a
   nontrivial Rota–Baxter operator of weight $0$.
3. The inverse of a bijective weight-$0$ Rota–Baxter operator as a derivation, vanishing of all
   $\mathbb{C}$-linear derivations on commutative $C^{\ast}$-algebras via Gelfand duality and
   minimal unitization, and non-existence of invertible weight-$0$ Rota–Baxter operators on
   nontrivial commutative $C^{\ast}$-algebras.

## Main declarations

- `Papers.arxiv_2109_07572.RotaBaxterCStarAlgebra`,
  `Papers.arxiv_2109_07572.NonUnitalRotaBaxterCStarAlgebra`: bundled Rota–Baxter
  $C^{\ast}$-algebras of weight $w \in \mathbb{C}$.
- `Papers.arxiv_2109_07572.IsRotaBaxterStarSubalgebra`,
  `Papers.arxiv_2109_07572.IsRotaBaxterStarAlgHom`,
  `Papers.arxiv_2109_07572.RotaBaxterStarAlgHom`: Rota–Baxter $C^{\ast}$-subalgebras and
  Rota–Baxter $\ast$-homomorphisms.
- `Papers.arxiv_2109_07572.volterraOp`,
  `Papers.arxiv_2109_07572.isRotaBaxterOperator_volterraOp`: Volterra operator on
  $C([0,1], \mathbb{C})$ as a weight-$0$ Rota–Baxter operator.
- `Papers.arxiv_2109_07572.commCStarAlgebra_derivation_eq_zero`,
  `Papers.arxiv_2109_07572.nonUnitalCommCStarAlgebra_derivation_eq_zero`,
  `Papers.arxiv_2109_07572.not_bijective_of_isRotaBaxterOperator_zero_comm`,
  `Papers.arxiv_2109_07572.not_bijective_of_isRotaBaxterOperator_zero_unitalComm`: vanishing of
  derivations and non-existence of invertible weight-$0$ Rota–Baxter operators on nontrivial
  commutative $C^{\ast}$-algebras.

## Source correspondence

- `main.tex` (`arXiv:2109.07572`, Section 2.1):
  - Definition 2.1 (`\label{def crb}`): `IsRotaBaxterOperator`
    (from `PaperLib.RingTheory.RotaBaxter.Basic`)
  - Definition 2.2 (`\label{crbo}`): `RotaBaxterCStarAlgebra`, `NonUnitalRotaBaxterCStarAlgebra`
  - Example 2.3 (`\label{eg1}`): `volterraOp`, `isRotaBaxterOperator_volterraOp`,
    `volterraCStarAlgebra`
  - Subsection 2.1 subalgebras & homomorphisms: `IsRotaBaxterStarSubalgebra`,
    `IsRotaBaxterUnitalStarSubalgebra`, `IsRotaBaxterStarAlgHom`, `RotaBaxterStarAlgHom`
  - Proposition 2.4 (unlabelled proposition in Section 2.1):
    `inv_isDerivation_of_isRotaBaxterOperator_zero`, `commCStarAlgebra_derivation_eq_zero`,
    `nonUnitalCommCStarAlgebra_derivation_eq_zero`,
    `not_bijective_of_isRotaBaxterOperator_zero_comm`,
    `not_bijective_of_isRotaBaxterOperator_zero_unitalComm`

## Formalization notes

- In Proposition 2.4, the zero algebra $A = \{0\}$ admits $P = 0$ as a bijective weight-$0$
  Rota–Baxter operator; `not_bijective_of_isRotaBaxterOperator_zero_comm` and
  `not_bijective_of_isRotaBaxterOperator_zero_unitalComm` make the implicit nontriviality
  assumption `[Nontrivial A]` explicit.
-/

@[expose] public section

namespace Papers.arxiv_2109_07572

open scoped Interval

/-! ### Section 1: Bundled Rota–Baxter $C^{\ast}$-Algebras, Subalgebras, and Morphisms -/

section Definitions

/-- A unital Rota–Baxter $C^{\ast}$-algebra of weight $w \in \mathbb{C}$: a unital
$C^{\ast}$-algebra $A$ equipped with a $\mathbb{C}$-linear Rota–Baxter operator $P : A \to A$ of
weight $w$. -/
structure RotaBaxterCStarAlgebra (w : ℂ) where
  /-- Underlying carrier type of the $C^{\ast}$-algebra. -/
  Carrier : Type*
  /-- Unital $C^{\ast}$-algebra structure on `Carrier`. -/
  [cstar : CStarAlgebra Carrier]
  /-- The Rota–Baxter operator of weight $w$ on `Carrier`. -/
  op : RotaBaxterOperator w Carrier

attribute [local instance] RotaBaxterCStarAlgebra.cstar

/-- A (not necessarily unital) Rota–Baxter $C^{\ast}$-algebra of weight $w \in \mathbb{C}$: a
$C^{\ast}$-algebra $A$ equipped with a $\mathbb{C}$-linear Rota–Baxter operator $P : A \to A$ of
weight $w$. -/
structure NonUnitalRotaBaxterCStarAlgebra (w : ℂ) where
  /-- Underlying carrier type of the non-unital $C^{\ast}$-algebra. -/
  Carrier : Type*
  /-- Non-unital $C^{\ast}$-algebra structure on `Carrier`. -/
  [cstar : NonUnitalCStarAlgebra Carrier]
  /-- The Rota–Baxter operator of weight $w$ on `Carrier`. -/
  op : RotaBaxterOperator w Carrier

attribute [local instance] NonUnitalRotaBaxterCStarAlgebra.cstar

/-- Forgetful map viewing a unital Rota–Baxter $C^{\ast}$-algebra as a non-unital Rota–Baxter
$C^{\ast}$-algebra. -/
noncomputable def RotaBaxterCStarAlgebra.toNonUnital {w : ℂ} (A : RotaBaxterCStarAlgebra w) :
    NonUnitalRotaBaxterCStarAlgebra w where
  Carrier := A.Carrier
  op := A.op

/-- Predicate asserting that a non-unital $\ast$-subalgebra $I$ of a $C^{\ast}$-algebra $A$ is a
Rota–Baxter $C^{\ast}$-subalgebra with respect to $P : A \to_{\mathbb{C}} A$, i.e., $I$ is
norm-closed and $P(I) \subseteq I$. -/
def IsRotaBaxterStarSubalgebra {A : Type*} [NonUnitalCStarAlgebra A]
    (P : A →ₗ[ℂ] A) (I : NonUnitalStarSubalgebra ℂ A) : Prop :=
  IsClosed (I : Set A) ∧ ∀ a ∈ I, P a ∈ I

/-- Definitional characterization of `IsRotaBaxterStarSubalgebra`. -/
@[simp, grind =]
lemma isRotaBaxterStarSubalgebra_iff {A : Type*} [NonUnitalCStarAlgebra A]
    (P : A →ₗ[ℂ] A) (I : NonUnitalStarSubalgebra ℂ A) :
    IsRotaBaxterStarSubalgebra P I ↔ IsClosed (I : Set A) ∧ ∀ a ∈ I, P a ∈ I := Iff.rfl

/-- Predicate asserting that a unital $\ast$-subalgebra $I$ of a unital $C^{\ast}$-algebra $A$ is a
unital Rota–Baxter $C^{\ast}$-subalgebra with respect to $P : A \to_{\mathbb{C}} A$. -/
def IsRotaBaxterUnitalStarSubalgebra {A : Type*} [CStarAlgebra A]
    (P : A →ₗ[ℂ] A) (I : StarSubalgebra ℂ A) : Prop :=
  IsClosed (I : Set A) ∧ ∀ a ∈ I, P a ∈ I

/-- Definitional characterization of `IsRotaBaxterUnitalStarSubalgebra`. -/
@[simp, grind =]
lemma isRotaBaxterUnitalStarSubalgebra_iff {A : Type*} [CStarAlgebra A]
    (P : A →ₗ[ℂ] A) (I : StarSubalgebra ℂ A) :
    IsRotaBaxterUnitalStarSubalgebra P I ↔ IsClosed (I : Set A) ∧ ∀ a ∈ I, P a ∈ I := Iff.rfl

/-- Predicate asserting that a unital $\ast$-homomorphism $\varphi : A_1 \to^{\ast} A_2$ intertwines
two Rota–Baxter operators $P_1$ and $P_2$: $\varphi(P_1(a)) = P_2(\varphi(a))$ for all
$a \in A_1$. -/
def IsRotaBaxterStarAlgHom {A₁ A₂ : Type*} [CStarAlgebra A₁] [CStarAlgebra A₂]
    (P₁ : A₁ →ₗ[ℂ] A₁) (P₂ : A₂ →ₗ[ℂ] A₂) (φ : A₁ →⋆ₐ[ℂ] A₂) : Prop :=
  ∀ a : A₁, φ (P₁ a) = P₂ (φ a)

/-- Definitional characterization of `IsRotaBaxterStarAlgHom`. -/
@[simp, grind =]
lemma isRotaBaxterStarAlgHom_iff {A₁ A₂ : Type*} [CStarAlgebra A₁] [CStarAlgebra A₂]
    (P₁ : A₁ →ₗ[ℂ] A₁) (P₂ : A₂ →ₗ[ℂ] A₂) (φ : A₁ →⋆ₐ[ℂ] A₂) :
    IsRotaBaxterStarAlgHom P₁ P₂ φ ↔ ∀ a : A₁, φ (P₁ a) = P₂ (φ a) := Iff.rfl

/-- Predicate asserting that a non-unital $\ast$-homomorphism $\varphi : A_1 \to^{\ast} A_2$
intertwines two Rota–Baxter operators $P_1$ and $P_2$. -/
def IsRotaBaxterNonUnitalStarAlgHom {A₁ A₂ : Type*}
    [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    (P₁ : A₁ →ₗ[ℂ] A₁) (P₂ : A₂ →ₗ[ℂ] A₂) (φ : A₁ →⋆ₙₐ[ℂ] A₂) : Prop :=
  ∀ a : A₁, φ (P₁ a) = P₂ (φ a)

/-- Definitional characterization of `IsRotaBaxterNonUnitalStarAlgHom`. -/
@[simp, grind =]
lemma isRotaBaxterNonUnitalStarAlgHom_iff {A₁ A₂ : Type*}
    [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    (P₁ : A₁ →ₗ[ℂ] A₁) (P₂ : A₂ →ₗ[ℂ] A₂) (φ : A₁ →⋆ₙₐ[ℂ] A₂) :
    IsRotaBaxterNonUnitalStarAlgHom P₁ P₂ φ ↔ ∀ a : A₁, φ (P₁ a) = P₂ (φ a) := Iff.rfl

/-- Bundled Rota–Baxter $C^{\ast}$-algebra homomorphism from $(A_1, P_1)$ to $(A_2, P_2)$: a unital
$\ast$-homomorphism $\varphi : A_1 \to^{\ast} A_2$ satisfying
$\varphi \circ P_1 = P_2 \circ \varphi$. -/
structure RotaBaxterStarAlgHom {A₁ A₂ : Type*} [CStarAlgebra A₁] [CStarAlgebra A₂]
    (P₁ : A₁ →ₗ[ℂ] A₁) (P₂ : A₂ →ₗ[ℂ] A₂) extends A₁ →⋆ₐ[ℂ] A₂ where
  /-- Intertwining condition $\varphi(P_1(a)) = P_2(\varphi(a))$. -/
  map_op' : ∀ a : A₁, toFun (P₁ a) = P₂ (toFun a)

namespace RotaBaxterStarAlgHom

variable {A₁ A₂ A₃ : Type*} [CStarAlgebra A₁] [CStarAlgebra A₂] [CStarAlgebra A₃]
  {P₁ : A₁ →ₗ[ℂ] A₁} {P₂ : A₂ →ₗ[ℂ] A₂} {P₃ : A₃ →ₗ[ℂ] A₃}

lemma toStarAlgHom_injective :
    Function.Injective (toStarAlgHom : RotaBaxterStarAlgHom P₁ P₂ → A₁ →⋆ₐ[ℂ] A₂)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- `FunLike` instance for bundled Rota–Baxter $C^{\ast}$-algebra homomorphisms. -/
instance instFunLike : FunLike (RotaBaxterStarAlgHom P₁ P₂) A₁ A₂ where
  coe f := f.toFun
  coe_injective _ _ h := toStarAlgHom_injective (StarAlgHom.ext (congr_fun h))

/-- Two bundled Rota–Baxter $C^{\ast}$-algebra homomorphisms are equal if they agree pointwise. -/
@[ext]
theorem ext {f g : RotaBaxterStarAlgHom P₁ P₂} (h : ∀ a : A₁, f a = g a) : f = g :=
  DFunLike.ext f g h

@[simp, grind =] lemma coe_toStarAlgHom (f : RotaBaxterStarAlgHom P₁ P₂) :
    ⇑f.toStarAlgHom = ⇑f := rfl
@[simp, grind =] lemma toStarAlgHom_apply (f : RotaBaxterStarAlgHom P₁ P₂) (a : A₁) :
    f.toStarAlgHom a = f a := rfl
@[simp, grind =] lemma map_op (f : RotaBaxterStarAlgHom P₁ P₂) (a : A₁) :
    f (P₁ a) = P₂ (f a) := f.map_op' a

/-- Forgetful conversion from `RotaBaxterStarAlgHom` to `RotaBaxterHom`. -/
def toRotaBaxterHom (f : RotaBaxterStarAlgHom P₁ P₂) : RotaBaxterHom P₁ P₂ where
  toLinearMap := f.toStarAlgHom.toLinearMap
  map_mul' := f.toStarAlgHom.map_mul
  map_op' := f.map_op'

@[simp, grind =] lemma toRotaBaxterHom_apply (f : RotaBaxterStarAlgHom P₁ P₂) (a : A₁) :
    f.toRotaBaxterHom a = f a := rfl

/-- Identity Rota–Baxter $C^{\ast}$-algebra homomorphism on $(A_1, P_1)$. -/
def id (P₁ : A₁ →ₗ[ℂ] A₁) : RotaBaxterStarAlgHom P₁ P₁ where
  toStarAlgHom := StarAlgHom.id ℂ A₁
  map_op' _ := rfl

@[simp, grind =] lemma id_apply (P₁ : A₁ →ₗ[ℂ] A₁) (a : A₁) : id P₁ a = a := rfl

/-- Composition of Rota–Baxter $C^{\ast}$-algebra homomorphisms. -/
def comp (g : RotaBaxterStarAlgHom P₂ P₃) (f : RotaBaxterStarAlgHom P₁ P₂) :
    RotaBaxterStarAlgHom P₁ P₃ where
  toStarAlgHom := StarAlgHom.comp g.toStarAlgHom f.toStarAlgHom
  map_op' a := by
    change g (f (P₁ a)) = P₃ (g (f a))
    rw [map_op, map_op]

@[simp, grind =] lemma comp_apply (g : RotaBaxterStarAlgHom P₂ P₃)
    (f : RotaBaxterStarAlgHom P₁ P₂) (a : A₁) :
    (RotaBaxterStarAlgHom.comp g f) a = g (f a) := rfl

end RotaBaxterStarAlgHom

end Definitions

/-! ### Section 2: The Volterra Operator on $C([0,1], \mathbb{C})$ -/

section VolterraExample

/-- The closed unit interval $[0, 1] \subset \mathbb{R}$. -/
abbrev UnitInterval : Set ℝ := Set.Icc (0 : ℝ) 1

/-- Real-line extension of the Volterra integral $\int_0^x f(\mathrm{proj}_{[0,1]}(s))\,ds$. -/
noncomputable def volterraExt (f : C(UnitInterval, ℂ)) (x : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..x, f (Set.projIcc (0 : ℝ) 1 zero_le_one s)

private lemma continuous_projIcc_comp (f : C(UnitInterval, ℂ)) :
    Continuous (fun s : ℝ ↦ f (Set.projIcc (0 : ℝ) 1 zero_le_one s)) :=
  f.continuous.comp continuous_projIcc

private lemma hasDerivAt_volterraExt (f : C(UnitInterval, ℂ)) (x : ℝ) :
    HasDerivAt (volterraExt f) (f (Set.projIcc (0 : ℝ) 1 zero_le_one x)) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_projIcc_comp f).intervalIntegrable 0 x)
    ((continuous_projIcc_comp f).stronglyMeasurableAtFilter _ _)
    (continuous_projIcc_comp f).continuousAt

/-- Continuity of the real-line Volterra primitive `volterraExt f`. -/
theorem continuous_volterraExt (f : C(UnitInterval, ℂ)) : Continuous (volterraExt f) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_volterraExt f x).continuousAt

/-- The Volterra integral operator $T(f)(x) = \int_0^x f(s)\,ds$ on $C([0,1], \mathbb{C})$. -/
noncomputable def volterraOp : C(UnitInterval, ℂ) →ₗ[ℂ] C(UnitInterval, ℂ) where
  toFun f := ⟨fun x ↦ volterraExt f x, (continuous_volterraExt f).comp continuous_subtype_val⟩
  map_add' f g := by
    ext x
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
    exact intervalIntegral.integral_add
      ((continuous_projIcc_comp f).intervalIntegrable 0 x)
      ((continuous_projIcc_comp g).intervalIntegrable 0 x)
  map_smul' c f := by
    ext x
    simp only [ContinuousMap.coe_mk, RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul]
    exact intervalIntegral.integral_const_mul c _

lemma volterraOp_apply (f : C(UnitInterval, ℂ)) (x : UnitInterval) :
    volterraOp f x = ∫ s in (0 : ℝ)..(x : ℝ), f (Set.projIcc (0 : ℝ) 1 zero_le_one s) := rfl

lemma volterraOp_apply_eq_volterraExt (f : C(UnitInterval, ℂ)) (x : UnitInterval) :
    volterraOp f x = volterraExt f x := rfl

/-- The Volterra operator $T$ on $C([0,1], \mathbb{C})$ is a Rota–Baxter operator of weight $0$:
$T(f) T(g) = T(f T(g) + T(f) g)$. -/
theorem isRotaBaxterOperator_volterraOp : IsRotaBaxterOperator (0 : ℂ) volterraOp := by
  rw [isRotaBaxterOperator_zero_weight_iff]
  intro f g
  ext x
  have h0F : volterraExt f 0 = 0 := intervalIntegral.integral_same
  have h0G : volterraExt g 0 = 0 := intervalIntegral.integral_same
  have hF' : IntervalIntegrable (fun s ↦ f (Set.projIcc (0 : ℝ) 1 zero_le_one s))
      MeasureTheory.volume 0 x := (continuous_projIcc_comp f).intervalIntegrable 0 x
  have hG' : IntervalIntegrable (fun s ↦ g (Set.projIcc (0 : ℝ) 1 zero_le_one s))
      MeasureTheory.volume 0 x := (continuous_projIcc_comp g).intervalIntegrable 0 x
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun s _ ↦ hasDerivAt_volterraExt f s)
    (fun s _ ↦ hasDerivAt_volterraExt g s)
    hF' hG'
  simp only [h0F, h0G, mul_zero, sub_zero] at hibp
  have hsum :
      ∫ s in (0 : ℝ)..(x : ℝ),
        (f (Set.projIcc (0 : ℝ) 1 zero_le_one s) * volterraExt g s +
          volterraExt f s * g (Set.projIcc (0 : ℝ) 1 zero_le_one s)) =
      (∫ s in (0 : ℝ)..(x : ℝ), f (Set.projIcc (0 : ℝ) 1 zero_le_one s) * volterraExt g s) +
        (∫ s in (0 : ℝ)..(x : ℝ), volterraExt f s * g (Set.projIcc (0 : ℝ) 1 zero_le_one s)) :=
    intervalIntegral.integral_add
      ((continuous_projIcc_comp f).mul (continuous_volterraExt g) |>.intervalIntegrable 0 x)
      ((continuous_volterraExt f).mul (continuous_projIcc_comp g) |>.intervalIntegrable 0 x)
  rw [ContinuousMap.mul_apply, volterraOp_apply_eq_volterraExt, volterraOp_apply_eq_volterraExt]
  rw [volterraOp_apply_eq_volterraExt]
  have hcongr :
      volterraExt (volterraOp f * g + f * volterraOp g) x =
        ∫ s in (0 : ℝ)..(x : ℝ),
          (f (Set.projIcc (0 : ℝ) 1 zero_le_one s) * volterraExt g s +
            volterraExt f s * g (Set.projIcc (0 : ℝ) 1 zero_le_one s)) := by
    simp only [volterraExt, ContinuousMap.add_apply, ContinuousMap.mul_apply,
      volterraOp_apply_eq_volterraExt]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le x.2.1] at hs
    have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans x.2.2⟩
    have hval : (Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ) = s := by
      simp [Set.projIcc, hs'.1, hs'.2]
    rw [hval]
    ring
  rw [hcongr, hsum, hibp]
  ring

/-- The Volterra operator on $C([0,1], \mathbb{C})$ evaluates at the constant function $1$ and
endpoint $1$ to $1$. -/
theorem volterraOp_one_apply_one : volterraOp 1 ⟨1, zero_le_one, le_rfl⟩ = 1 := by
  simp [volterraOp_apply]

/-- The Volterra operator on $C([0,1], \mathbb{C})$ is nonzero. -/
theorem volterraOp_ne_zero : volterraOp ≠ 0 := by
  intro h
  have h1 := congr_arg (fun T ↦ T 1 ⟨1, zero_le_one, le_rfl⟩) h
  rw [volterraOp_one_apply_one] at h1
  simp at h1

/-- Bundled Volterra Rota–Baxter $C^{\ast}$-algebra $(C([0,1], \mathbb{C}), T)$ of weight $0$. -/
noncomputable def volterraCStarAlgebra : RotaBaxterCStarAlgebra 0 where
  Carrier := C(UnitInterval, ℂ)
  op := ⟨volterraOp, isRotaBaxterOperator_volterraOp⟩

end VolterraExample

/-! ### Section 3: Derivations and Non-Invertibility on Commutative $C^{\ast}$-Algebras -/

section CommutativeNonInvertibility

/-- If $P : A \to_R A$ is a Rota–Baxter operator of weight $0$ on a (not necessarily unital)
associative $R$-algebra $A$ and $D : A \to_R A$ is a two-sided inverse of $P$, then $D$ satisfies
the Leibniz derivation law $D(a b) = D(a) b + a D(b)$ for all $a, b \in A$. -/
theorem inv_isDerivation_of_isRotaBaxterOperator_zero {R A : Type*} [CommSemiring R]
    [NonUnitalSemiring A] [Module R A] {P D : A →ₗ[R] A}
    (hP : IsRotaBaxterOperator (0 : R) P)
    (hDP : ∀ a : A, D (P a) = a) (hPD : ∀ a : A, P (D a) = a) (a b : A) :
    D (a * b) = D a * b + a * D b := by
  rw [isRotaBaxterOperator_zero_weight_iff] at hP
  have h1 := hP (D a) (D b)
  rw [hPD a, hPD b] at h1
  have h2 := congr_arg D h1
  rw [hDP, add_comm] at h2
  exact h2

private lemma continuousMap_derivation_map_one {X : Type*} [TopologicalSpace X]
    (D : C(X, ℂ) →ₗ[ℂ] C(X, ℂ))
    (hD : ∀ f g : C(X, ℂ), D (f * g) = D f * g + f * D g) : D 1 = 0 := by
  have h1 : D 1 = D 1 + D 1 := by
    calc D (1 : C(X, ℂ)) = D (1 * 1) := by rw [one_mul]
      _ = D 1 * 1 + 1 * D 1 := hD 1 1
      _ = D 1 + D 1 := by rw [mul_one, one_mul]
  exact left_eq_add.mp h1

private lemma continuousMap_derivation_apply_of_nonneg_of_eq_zero {X : Type*} [TopologicalSpace X]
    (D : C(X, ℂ) →ₗ[ℂ] C(X, ℂ))
    (hD : ∀ f g : C(X, ℂ), D (f * g) = D f * g + f * D g)
    {g : C(X, ℝ)} (hg : ∀ x : X, 0 ≤ g x) {x₀ : X} (hx₀ : g x₀ = 0) :
    D ⟨fun x ↦ (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩ x₀ = 0 := by
  let h : C(X, ℂ) :=
    ⟨fun x ↦ (Real.sqrt (g x) : ℂ),
      Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp g.continuous)⟩
  have hsq :
      (⟨fun x ↦ (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩ : C(X, ℂ)) = h * h := by
    ext x
    simp only [ContinuousMap.coe_mk, ContinuousMap.mul_apply, h, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hg x)]
  rw [hsq, hD h h]
  simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.coe_mk, h, hx₀,
    Real.sqrt_zero, Complex.ofReal_zero, mul_zero, zero_mul, add_zero]

/-- Every $\mathbb{C}$-linear derivation on $C(X, \mathbb{C})$ vanishes identically. -/
theorem continuousMap_derivation_eq_zero {X : Type*} [TopologicalSpace X]
    (D : C(X, ℂ) →ₗ[ℂ] C(X, ℂ))
    (hD : ∀ f g : C(X, ℂ), D (f * g) = D f * g + f * D g) : D = 0 := by
  ext f x₀
  simp only [LinearMap.zero_apply, ContinuousMap.zero_apply]
  let f₀ : C(X, ℂ) := f - f x₀ • (1 : C(X, ℂ))
  have hf : f = f₀ + f x₀ • (1 : C(X, ℂ)) := by simp [f₀]
  have hf₀ : f₀ x₀ = 0 := by simp [f₀]
  have hconst : D (f x₀ • (1 : C(X, ℂ))) = 0 := by
    rw [map_smul, continuousMap_derivation_map_one D hD, smul_zero]
  rw [hf, map_add, hconst, add_zero]
  let rePos : C(X, ℝ) := ⟨fun x ↦ max (f₀ x).re 0,
    (Complex.continuous_re.comp f₀.continuous).max continuous_const⟩
  let reNeg : C(X, ℝ) := ⟨fun x ↦ max (-(f₀ x).re) 0,
    (Complex.continuous_re.comp f₀.continuous).neg.max continuous_const⟩
  let imPos : C(X, ℝ) := ⟨fun x ↦ max (f₀ x).im 0,
    (Complex.continuous_im.comp f₀.continuous).max continuous_const⟩
  let imNeg : C(X, ℝ) := ⟨fun x ↦ max (-(f₀ x).im) 0,
    (Complex.continuous_im.comp f₀.continuous).neg.max continuous_const⟩
  let liftR (u : C(X, ℝ)) : C(X, ℂ) :=
    ⟨fun x ↦ (u x : ℂ), Complex.continuous_ofReal.comp u.continuous⟩
  have hdecomp : f₀ = (liftR rePos - liftR reNeg) + Complex.I • (liftR imPos - liftR imNeg) := by
    ext x
    apply Complex.ext
    · simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
        ContinuousMap.coe_mk, liftR, rePos, reNeg, smul_eq_mul, Complex.add_re,
        Complex.sub_re, Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.mul_re,
        zero_mul, zero_sub]
      rcases le_total 0 (f₀ x).re with h | h <;> simp [h]
    · simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
        ContinuousMap.coe_mk, liftR, imPos, imNeg, smul_eq_mul, Complex.add_im,
        Complex.sub_im, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im,
        one_mul]
      rcases le_total 0 (f₀ x).im with h | h <;> simp [h]
  rw [hdecomp, map_add, map_sub, map_smul, map_sub]
  simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    smul_eq_mul]
  have h1 := continuousMap_derivation_apply_of_nonneg_of_eq_zero D hD
    (g := rePos) (fun x ↦ le_max_right _ _)
    (by dsimp only [rePos, ContinuousMap.coe_mk]; rw [hf₀]; simp)
  have h2 := continuousMap_derivation_apply_of_nonneg_of_eq_zero D hD
    (g := reNeg) (fun x ↦ le_max_right _ _)
    (by dsimp only [reNeg, ContinuousMap.coe_mk]; rw [hf₀]; simp)
  have h3 := continuousMap_derivation_apply_of_nonneg_of_eq_zero D hD
    (g := imPos) (fun x ↦ le_max_right _ _)
    (by dsimp only [imPos, ContinuousMap.coe_mk]; rw [hf₀]; simp)
  have h4 := continuousMap_derivation_apply_of_nonneg_of_eq_zero D hD
    (g := imNeg) (fun x ↦ le_max_right _ _)
    (by dsimp only [imNeg, ContinuousMap.coe_mk]; rw [hf₀]; simp)
  rw [h1, h2, h3, h4]
  ring

/-- Every $\mathbb{C}$-linear derivation on a unital commutative $C^{\ast}$-algebra vanishes
identically (Sakai). -/
theorem commCStarAlgebra_derivation_eq_zero {A : Type*} [CommCStarAlgebra A]
    (D : A →ₗ[ℂ] A) (hD : ∀ a b : A, D (a * b) = D a * b + a * D b) : D = 0 := by
  let e : A ≃⋆ₐ[ℂ] C(WeakDual.characterSpace ℂ A, ℂ) := gelfandStarTransform A
  let D' : C(WeakDual.characterSpace ℂ A, ℂ) →ₗ[ℂ] C(WeakDual.characterSpace ℂ A, ℂ) :=
    { toFun := fun f ↦ e (D (e.symm f))
      map_add' := fun f g ↦ by simp only [map_add]
      map_smul' := fun c f ↦ by simp only [map_smul, RingHom.id_apply] }
  have hD' : ∀ f g, D' (f * g) = D' f * g + f * D' g := by
    intro f g
    dsimp only [D', LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_mul e.symm, hD, map_add, map_mul, map_mul,
      StarAlgEquiv.apply_symm_apply, StarAlgEquiv.apply_symm_apply]
  have hzero := continuousMap_derivation_eq_zero D' hD'
  ext a
  have ha := congr_arg (fun T ↦ e.symm (T (e a))) hzero
  simpa [D'] using ha

/-- Every $\mathbb{C}$-linear derivation on a (not necessarily unital) commutative
$C^{\ast}$-algebra vanishes identically. -/
theorem nonUnitalCommCStarAlgebra_derivation_eq_zero {A : Type*} [NonUnitalCommCStarAlgebra A]
    (D : A →ₗ[ℂ] A) (hD : ∀ a b : A, D (a * b) = D a * b + a * D b) : D = 0 := by
  let Dtilde : Unitization ℂ A →ₗ[ℂ] Unitization ℂ A :=
    { toFun := fun x ↦ (D x.snd : Unitization ℂ A)
      map_add' := fun x y ↦ by simp only [Unitization.snd_add, map_add, Unitization.inr_add]
      map_smul' := fun c x ↦ by
        simp only [Unitization.snd_smul, map_smul, RingHom.id_apply, Unitization.inr_smul] }
  have hDtilde : ∀ x y : Unitization ℂ A, Dtilde (x * y) = Dtilde x * y + x * Dtilde y := by
    intro x y
    apply Unitization.ext
    · simp only [Dtilde, LinearMap.coe_mk, AddHom.coe_mk, Unitization.fst_inr,
        Unitization.fst_add, Unitization.fst_mul, zero_mul, mul_zero, add_zero]
    · simp only [Dtilde, LinearMap.coe_mk, AddHom.coe_mk, Unitization.snd_mul,
        Unitization.snd_add, Unitization.snd_inr, Unitization.fst_inr,
        zero_smul, zero_add, add_zero, map_add, map_smul, hD]
      module
  have hzero := commCStarAlgebra_derivation_eq_zero Dtilde hDtilde
  ext a
  have ha := congr_arg (fun T ↦ (T (a : Unitization ℂ A)).snd) hzero
  simpa [Dtilde] using ha

/-- On any nontrivial (not necessarily unital) commutative $C^{\ast}$-algebra $A$, there is no
bijective Rota–Baxter operator of weight $0$. -/
theorem not_bijective_of_isRotaBaxterOperator_zero_comm {A : Type*}
    [NonUnitalCommCStarAlgebra A] [Nontrivial A] {P : A →ₗ[ℂ] A}
    (hP : IsRotaBaxterOperator (0 : ℂ) P) : ¬ Function.Bijective P := by
  intro hbij
  let e : A ≃ₗ[ℂ] A := LinearEquiv.ofBijective P hbij
  let D : A →ₗ[ℂ] A := e.symm.toLinearMap
  have hDP : ∀ a : A, D (P a) = a := fun a ↦ e.symm_apply_apply a
  have hPD : ∀ a : A, P (D a) = a := fun a ↦ e.apply_symm_apply a
  have hD : ∀ a b : A, D (a * b) = D a * b + a * D b :=
    inv_isDerivation_of_isRotaBaxterOperator_zero hP hDP hPD
  have hD0 : D = 0 := nonUnitalCommCStarAlgebra_derivation_eq_zero D hD
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  have h1 : P (D a) = a := hPD a
  rw [hD0, LinearMap.zero_apply, map_zero] at h1
  exact ha h1.symm

/-- On any nontrivial unital commutative $C^{\ast}$-algebra $A$, there is no bijective
Rota–Baxter operator of weight $0$. -/
theorem not_bijective_of_isRotaBaxterOperator_zero_unitalComm {A : Type*}
    [CommCStarAlgebra A] [Nontrivial A] {P : A →ₗ[ℂ] A}
    (hP : IsRotaBaxterOperator (0 : ℂ) P) : ¬ Function.Bijective P :=
  not_bijective_of_isRotaBaxterOperator_zero_comm hP

end CommutativeNonInvertibility

end Papers.arxiv_2109_07572
