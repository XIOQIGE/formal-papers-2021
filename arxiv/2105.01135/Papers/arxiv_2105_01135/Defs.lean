module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C S Preenu, A R Rajan, and K S Zeenath,
   "Partial Order in the Normal Category Arising from Normal Bands", Adv. Math. Sci. J. 9 (2020),
   arXiv:2105.01135 (v1), https://arxiv.org/abs/2105.01135. Original paper copyright (c) 2021
   C S Preenu, A R Rajan, and K S Zeenath, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.StrongCone

/-!
# Core Definitions for Partial Order in the Normal Category of a Normal Band

This module introduces the paper-level definitions and canonical carrier aliases for C. S. Preenu,
A. R. Rajan, and K. S. Zeenath, *Partial Order in the Normal Category Arising from Normal Bands*,
`arXiv:2105.01135v1` (`main.tex`), all scoped strictly inside
`Papers.arxiv_2105_01135`:

- **Section 1.1 (Translations and $\mathcal{L}(S)$)**: `IsRightTranslation`,
  `IsLeftTranslation`, `innerRightTranslation`, `LeftIdealCat`, `principalCone`.
- **Definition 1.1 (Category with normal factorization)**: `NormalFacCategory`.
- **Definitions 1.2–1.3 (Normal cones and normal categories)**: `Cone`, `NormalCategory`.
- **Section 1.2–1.3 and Definition 1.4 (Normal bands and strong cones)**: `IsNormalBand`,
  `IsStrongCone`, `HasUniqueIso`, `HasUniqueRetraction`, `HasStrongConeAtEveryObj`.
- **Section 2 (Partial order on morphism sets $[B a, B b]$)**: `homLE`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_01135

open CategoryTheory Semigroup LeftIdealCat

universe u v

/-! ### 1. Right and Left Translations of Semigroups (Section 1.1) -/

/-- A function $\phi : S \to S$ on a semigroup $S$ is a *right translation* if
$\phi(x y) = x \phi(y)$ for all $x, y \in S$. -/
@[expose] def IsRightTranslation {S : Type*} [Semigroup S] (φ : S → S) : Prop :=
  ∀ x y : S, φ (x * y) = x * φ y

/-- Definitional unfolding of `Papers.arxiv_2105_01135.IsRightTranslation`. -/
lemma isRightTranslation_def {S : Type*} [Semigroup S] (φ : S → S) :
    IsRightTranslation φ = ∀ x y : S, φ (x * y) = x * φ y := rfl

@[simp, grind =]
theorem isRightTranslation_iff {S : Type*} [Semigroup S] {φ : S → S} :
    IsRightTranslation φ ↔ ∀ x y : S, φ (x * y) = x * φ y := Iff.rfl

/-- A function $\psi : S \to S$ on a semigroup $S$ is a *left translation* if
$\psi(x y) = \psi(x) y$ for all $x, y \in S$. -/
@[expose] def IsLeftTranslation {S : Type*} [Semigroup S] (ψ : S → S) : Prop :=
  ∀ x y : S, ψ (x * y) = ψ x * y

/-- Definitional unfolding of `Papers.arxiv_2105_01135.IsLeftTranslation`. -/
lemma isLeftTranslation_def {S : Type*} [Semigroup S] (ψ : S → S) :
    IsLeftTranslation ψ = ∀ x y : S, ψ (x * y) = ψ x * y := rfl

@[simp, grind =]
theorem isLeftTranslation_iff {S : Type*} [Semigroup S] {ψ : S → S} :
    IsLeftTranslation ψ ↔ ∀ x y : S, ψ (x * y) = ψ x * y := Iff.rfl

/-- The inner right translation $\rho_u : S \to S$ determined by $u \in S$, sending
$x \mapsto x u$. -/
@[expose] def innerRightTranslation {S : Type*} [Semigroup S] (u : S) : S → S := fun x ↦ x * u

/-- Definitional unfolding of `Papers.arxiv_2105_01135.innerRightTranslation`. -/
lemma innerRightTranslation_def {S : Type*} [Semigroup S] (u : S) :
    innerRightTranslation u = fun x ↦ x * u := rfl

@[simp, grind =]
theorem innerRightTranslation_apply {S : Type*} [Semigroup S] (u x : S) :
    innerRightTranslation u x = x * u := rfl

/-- The inner left translation $\lambda_u : S \to S$ determined by $u \in S$, sending
$x \mapsto u x$. -/
@[expose] def innerLeftTranslation {S : Type*} [Semigroup S] (u : S) : S → S := fun x ↦ u * x

/-- Definitional unfolding of `Papers.arxiv_2105_01135.innerLeftTranslation`. -/
lemma innerLeftTranslation_def {S : Type*} [Semigroup S] (u : S) :
    innerLeftTranslation u = fun x ↦ u * x := rfl

@[simp, grind =]
theorem innerLeftTranslation_apply {S : Type*} [Semigroup S] (u x : S) :
    innerLeftTranslation u x = u * x := rfl

/-! ### 2. Categories with Normal Factorization and Canonical Carriers (Section 1) -/

/-- A *category with normal factorization* (Definition 1.1) is a category with subobjects in which
every inclusion $j(a, b) : a \to b$ admits a right inverse (retraction) $q : b \to a$ with
$j(a, b) \gg q = \mathbb{1}_a$, and every morphism admits a normal factorization
$f = q \gg u \gg j$. -/
class NormalFacCategory (C : Type u) [Category.{v} C] extends
    SubobjectCategory C where
  /-- Every inclusion morphism $j(a, b) : a \to b$ admits a retraction $q : b \to a$. -/
  splitIncl : ∀ {a b : C} (h : subLE a b), ∃ q : b ⟶ a, incl h ≫ q = 𝟙 a
  /-- Every morphism $f : a \to b$ admits a normal factorization $f = q \gg u \gg j$. -/
  hasNormalFac : ∀ {a b : C} (f : a ⟶ b), HasNormalFactorization f

/-- Canonical alias for Nambooripad's category $\mathcal{L}(S)$ of principal left ideals of a
semigroup $S$ (Section 1.1). -/
public abbrev LeftIdealCat (S : Type u) [Semigroup S] := Semigroup.LeftIdealCat S

/-- Canonical alias for a normal cone $\gamma$ in a category with subobjects
(Definition 1.2). -/
public abbrev Cone (C : Type u) [Category.{v} C] [SubobjectCategory C] := Semigroup.Cone C

/-- Canonical alias for a normal category (Definition 1.3). -/
public abbrev NormalCategory (C : Type u) [Category.{v} C] := Semigroup.NormalCategory C

/-- Canonical alias for the principal cone $\rho^a$ with vertex $S a$ in $\mathcal{L}(S)$
(Section 1.1). -/
public abbrev principalCone {S : Type u} [Semigroup S] [IsRegularSemigroup S] (a : S) :=
  Semigroup.principalCone a

/-- Canonical alias for a normal band $B$ (Section 1.2). -/
public abbrev IsNormalBand (B : Type u) [Semigroup B] := Semigroup.IsNormalBand B

/-- Canonical alias for a strong cone $\gamma$ in a category with subobjects
(Definition 1.4). -/
public abbrev IsStrongCone {C : Type u} [Category.{v} C] [SubobjectCategory C]
    (γ : Semigroup.Cone C) :=
  Semigroup.IsStrongCone γ

/-- Condition (SC1) of Theorem 1.3: between any two objects, there is at most one isomorphism. -/
public abbrev HasUniqueIso (C : Type u) [Category.{v} C] := Semigroup.HasUniqueIso C

/-- Condition (SC2) of Theorem 1.3: every inclusion morphism has at most one right inverse. -/
public abbrev HasUniqueRetraction (C : Type u) [Category.{v} C] [SubobjectCategory C] :=
  Semigroup.HasUniqueRetraction C

/-- Condition (SC3) of Theorem 1.3: every object is the vertex of at least one strong cone. -/
public abbrev HasStrongConeAtEveryObj (C : Type u) [Category.{v} C] [SubobjectCategory C] :=
  Semigroup.HasStrongConeAtEveryObj C

/-! ### 3. Partial Order Relation on Morphism Sets (Section 2) -/

/-- Natural order relation on morphisms `f, g : I ⟶ J` in `Semigroup.LeftIdealCat B` (Section 2),
comparing the images of the chosen idempotent generator `I.gen` under `Semigroup.RegularLE`. -/
@[expose] def homLE {B : Type u} [Semigroup B] {I J : Semigroup.LeftIdealCat B} (f g : I ⟶ J) :
    Prop :=
  RegularLE (f.toFun I.genMem).1 (g.toFun I.genMem).1

/-- Definitional unfolding of `Papers.arxiv_2105_01135.homLE`. -/
lemma homLE_def {B : Type u} [Semigroup B] {I J : Semigroup.LeftIdealCat B} (f g : I ⟶ J) :
    homLE f g = RegularLE (f.toFun I.genMem).1 (g.toFun I.genMem).1 := rfl

@[simp, grind =]
theorem homLE_iff {B : Type u} [Semigroup B] {I J : Semigroup.LeftIdealCat B} {f g : I ⟶ J} :
    homLE f g ↔ RegularLE (f.toFun I.genMem).1 (g.toFun I.genMem).1 := Iff.rfl

end Papers.arxiv_2105_01135
