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

public import Papers.arxiv_2109_07572.Basic
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.LinearAlgebra.Complex.Module

import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Symmetric Rota–Baxter Operators on $C^{\ast}$-Algebras

This module formalizes Section 2.2 of Zhonghua Li and Shukun Wang, *Rota-Baxter $C^{\ast}$-algebras*
(`arXiv:2109.07572v1`) under standard Lean axioms:

1. Symmetric operators (`IsSymmetricOpOn`, `IsSymmetricOp`) and bundled symmetric Rota–Baxter
   operators (`SymmetricRotaBaxterOperator`), together with closure under conjugate operators
   $\widetilde{P} = -w\,\mathrm{id}_A - P$ for real weights $w \in \mathbb{R}$.
2. Symmetry of the Volterra integral operator $T(f)(x) = \int_0^x f(s)\,ds$ on
   $C([0,1], \mathbb{C})$.
3. Explicit bijection (`symmetricRotaBaxterEquivSelfAdjoint`) between symmetric Rota–Baxter
   operators of real weight $w \in \mathbb{R}$ on a commutative $C^{\ast}$-algebra $A$ and
   $\mathbb{R}$-linear Rota–Baxter operators of weight $w$ on the self-adjoint part
   $\mathrm{selfAdjoint}(A)$.
4. Characterization (`isIdempotent_isSymmetric_isRotaBaxter_neg_one_iff_directSum`) of bounded
   idempotent symmetric Rota–Baxter operators of weight $-1$ on a $C^{\ast}$-algebra $A$ as
   projections onto $C^{\ast}$-subalgebras in a direct sum decomposition $A = A_1 \oplus A_2$,
   illustrated on the nontrivial $C^{\ast}$-algebra $\mathbb{C} \times \mathbb{C}$.

## Main declarations

- `Papers.arxiv_2109_07572.IsSymmetricOpOn`, `Papers.arxiv_2109_07572.IsSymmetricOp`,
  `Papers.arxiv_2109_07572.SymmetricRotaBaxterOperator`: symmetry predicates and bundled
  symmetric Rota–Baxter operators on $\ast$-algebras.
- `Papers.arxiv_2109_07572.isSymmetricOp_volterraOp`,
  `Papers.arxiv_2109_07572.symmetricVolterraOperator`: symmetry of the Volterra operator on
  $C([0,1], \mathbb{C})$.
- `Papers.arxiv_2109_07572.symmetricRotaBaxterEquivSelfAdjoint`,
  `Papers.arxiv_2109_07572.symmetricRotaBaxterSubtypeEquivSelfAdjoint`,
  `Papers.arxiv_2109_07572.commCStarAlgebraSymmetricRotaBaxterEquivSelfAdjoint`: equivalence
  between symmetric Rota–Baxter operators of real weight $w$ on $A$ and $\mathbb{R}$-linear
  Rota–Baxter operators of weight $w$ on $\mathrm{selfAdjoint}(A)$.
- `Papers.arxiv_2109_07572.isIdempotent_isSymmetric_isRotaBaxter_neg_one_iff_directSum`,
  `Papers.arxiv_2109_07572.cstarAlgebra_isIdempotent_isSymmetric_isRotaBaxter_neg_one_iff_directSum`
  (unital specialization): equivalence between bounded idempotent symmetric Rota–Baxter
  operators of weight $-1$ and projections along $C^{\ast}$-subalgebra direct sum decompositions
  $A = A_1 \oplus A_2$.
- `Papers.arxiv_2109_07572.fstProjCLM`, `Papers.arxiv_2109_07572.symmetricFstProjOperator`:
  nontrivial realization on $\mathbb{C} \times \mathbb{C}$.

## Source correspondence

- `main.tex` (`arXiv:2109.07572v1`, Section 2.2):
  - Definition 2.5 (first definition in Subsection 2.2): `IsSymmetricOpOn`, `IsSymmetricOp`,
    `SymmetricRotaBaxterOperator`
  - Example 2.6 (first example in Subsection 2.2): `isSymmetricOp_volterraOp`,
    `symmetricVolterraOperator`
  - Proposition 2.7 (first proposition in Subsection 2.2): `symmetricRotaBaxterEquivSelfAdjoint`,
    `symmetricRotaBaxterSubtypeEquivSelfAdjoint`,
    `commCStarAlgebraSymmetricRotaBaxterEquivSelfAdjoint`
  - Theorem 2.8 (first theorem in Subsection 2.2):
    `isIdempotent_isSymmetric_isRotaBaxter_neg_one_iff_directSum`,
    `cstarAlgebra_isIdempotent_isSymmetric_isRotaBaxter_neg_one_iff_directSum`
-/

public section

namespace Papers.arxiv_2109_07572

open scoped ComplexStarModule

/-! ### Section 1: Symmetric Operators and Bundled Symmetric Rota–Baxter Operators -/

section SymmetricDefinitions

/-- Predicate asserting that an operator $P : A \to A$ commutes with the involution $\ast$ on a
subset $S \subseteq A$: $P(a^{\ast}) = P(a)^{\ast}$ for all $a \in S$. -/
def IsSymmetricOpOn {A : Type*} [Star A] (S : Set A) (P : A → A) : Prop :=
  ∀ a ∈ S, P (star a) = star (P a)

/-- Definitional characterization of `IsSymmetricOpOn`. -/
@[simp, grind =]
lemma isSymmetricOpOn_iff {A : Type*} [Star A] (S : Set A) (P : A → A) :
    IsSymmetricOpOn S P ↔ ∀ a ∈ S, P (star a) = star (P a) := Iff.rfl

/-- Predicate asserting that an operator $P : A \to A$ commutes with the involution $\ast$ on all
of $A$: $P(a^{\ast}) = P(a)^{\ast}$ for all $a \in A$. -/
def IsSymmetricOp {A : Type*} [Star A] (P : A → A) : Prop :=
  ∀ a : A, P (star a) = star (P a)

/-- Definitional characterization of `IsSymmetricOp`. -/
@[simp, grind =]
lemma isSymmetricOp_iff {A : Type*} [Star A] (P : A → A) :
    IsSymmetricOp P ↔ ∀ a : A, P (star a) = star (P a) := Iff.rfl

/-- A globally symmetric operator is symmetric on every subset $S \subseteq A$. -/
theorem IsSymmetricOp.isSymmetricOpOn {A : Type*} [Star A] {P : A → A}
    (hP : IsSymmetricOp P) (S : Set A) : IsSymmetricOpOn S P :=
  fun a _ ↦ hP a

/-- Symmetry on `Set.univ` is equivalent to global symmetry `IsSymmetricOp`. -/
theorem isSymmetricOpOn_univ_iff {A : Type*} [Star A] (P : A → A) :
    IsSymmetricOpOn Set.univ P ↔ IsSymmetricOp P :=
  ⟨fun h a ↦ h a trivial, fun h a _ ↦ h a⟩

lemma IsSymmetricOp.star_apply {A : Type*} [Star A] {P : A → A}
    (hP : IsSymmetricOp P) (a : A) : P (star a) = star (P a) :=
  hP a

/-- The zero map is symmetric on any additive star monoid. -/
lemma isSymmetricOp_zero {A : Type*} [AddMonoid A] [StarAddMonoid A] :
    IsSymmetricOp (0 : A → A) :=
  fun _ ↦ by simp only [Pi.zero_apply, star_zero]

/-- The identity map is symmetric on any type with `Star`. -/
lemma isSymmetricOp_id {A : Type*} [Star A] : IsSymmetricOp (id : A → A) :=
  fun _ ↦ rfl

/-- The pointwise sum of two symmetric operators is symmetric. -/
theorem IsSymmetricOp.add {A : Type*} [AddMonoid A] [StarAddMonoid A] {P Q : A → A}
    (hP : IsSymmetricOp P) (hQ : IsSymmetricOp Q) : IsSymmetricOp (P + Q) :=
  fun a ↦ by simp only [Pi.add_apply, hP a, hQ a, star_add]

/-- The pointwise negation of a symmetric operator is symmetric. -/
theorem IsSymmetricOp.neg {A : Type*} [AddGroup A] [StarAddMonoid A] {P : A → A}
    (hP : IsSymmetricOp P) : IsSymmetricOp (-P) :=
  fun a ↦ by simp only [Pi.neg_apply, hP a, star_neg]

/-- The pointwise difference of two symmetric operators is symmetric. -/
theorem IsSymmetricOp.sub {A : Type*} [AddGroup A] [StarAddMonoid A] {P Q : A → A}
    (hP : IsSymmetricOp P) (hQ : IsSymmetricOp Q) : IsSymmetricOp (P - Q) :=
  fun a ↦ by simp only [Pi.sub_apply, hP a, hQ a, star_sub]

/-- Real scalar multiples of a symmetric operator on a complex star module are symmetric. -/
theorem IsSymmetricOp.smul_ofReal {A : Type*} [AddCommMonoid A] [StarAddMonoid A]
    [Module ℂ A] [StarModule ℂ A] (r : ℝ) {P : A → A} (hP : IsSymmetricOp P) :
    IsSymmetricOp (fun a ↦ (r : ℂ) • P a) :=
  fun a ↦ by
    simp only [hP a, star_smul, Complex.star_def, Complex.conj_ofReal]

/-- For a real weight $w \in \mathbb{R}$, the conjugate operator
$\widetilde{P} = -w\,\mathrm{id}_A - P$ of a symmetric $\mathbb{C}$-linear operator $P$ is
symmetric. -/
theorem IsSymmetricOp.conj {A : Type*} [NonUnitalRing A] [StarRing A]
    [Module ℂ A] [StarModule ℂ A] (w : ℝ) {P : A →ₗ[ℂ] A} (hP : IsSymmetricOp P) :
    IsSymmetricOp (RotaBaxter.conj (w : ℂ) P) := by
  intro a
  simp only [RotaBaxter.conj_apply, hP a, star_sub, star_neg, star_smul,
    Complex.star_def, Complex.conj_ofReal]

/-- For a real weight $w \in \mathbb{R}$, a $\mathbb{C}$-linear operator $P$ is symmetric if and
only if its conjugate $\widetilde{P} = -w\,\mathrm{id}_A - P$ is symmetric. -/
theorem isSymmetricOp_conj_iff {A : Type*} [NonUnitalRing A] [StarRing A]
    [Module ℂ A] [StarModule ℂ A] (w : ℝ) (P : A →ₗ[ℂ] A) :
    IsSymmetricOp (RotaBaxter.conj (w : ℂ) P) ↔ IsSymmetricOp P :=
  ⟨fun h ↦ RotaBaxter.conj_conj (w : ℂ) P ▸ h.conj w, fun h ↦ h.conj w⟩

/-- Bundled symmetric Rota–Baxter operator of weight $w \in \mathbb{C}$ on a $\ast$-algebra $A$:
a $\mathbb{C}$-linear Rota–Baxter operator $P : A \to_{\mathbb{C}} A$ satisfying
$P(a^{\ast}) = P(a)^{\ast}$ for all $a \in A$. -/
structure SymmetricRotaBaxterOperator (w : ℂ) (A : Type*)
    [NonUnitalRing A] [StarRing A] [Module ℂ A] extends RotaBaxterOperator w A where
  /-- Symmetry condition $P(a^{\ast}) = P(a)^{\ast}$ for all $a \in A$. -/
  isSymmetric' : IsSymmetricOp toFun

namespace SymmetricRotaBaxterOperator

variable {w : ℂ} {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]

lemma toRotaBaxterOperator_injective :
    Function.Injective
      (toRotaBaxterOperator : SymmetricRotaBaxterOperator w A → RotaBaxterOperator w A)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- `FunLike` instance for bundled symmetric Rota–Baxter operators. -/
instance instFunLike : FunLike (SymmetricRotaBaxterOperator w A) A A where
  coe P := P.toFun
  coe_injective _ _ h :=
    toRotaBaxterOperator_injective (RotaBaxterOperator.ext (congr_fun h))

/-- `LinearMapClass` instance for bundled symmetric Rota–Baxter operators over $\mathbb{C}$. -/
instance instLinearMapClass : LinearMapClass (SymmetricRotaBaxterOperator w A) ℂ A A where
  map_add P := P.map_add'
  map_smulₛₗ P := P.map_smul'

/-- Two bundled symmetric Rota–Baxter operators are equal if they agree pointwise on $A$. -/
@[ext]
theorem ext {P Q : SymmetricRotaBaxterOperator w A} (h : ∀ a : A, P a = Q a) : P = Q :=
  DFunLike.ext P Q h

@[simp, grind =]
lemma coe_toRotaBaxterOperator (P : SymmetricRotaBaxterOperator w A) :
    ⇑P.toRotaBaxterOperator = ⇑P := rfl

@[simp, grind =]
lemma toRotaBaxterOperator_apply (P : SymmetricRotaBaxterOperator w A) (a : A) :
    P.toRotaBaxterOperator a = P a := rfl

@[simp, grind =]
lemma toLinearMap_apply (P : SymmetricRotaBaxterOperator w A) (a : A) :
    P.toLinearMap a = P a := rfl

/-- Underlying symmetry property `IsSymmetricOp` of a bundled symmetric Rota–Baxter operator. -/
theorem isSymmetricOp (P : SymmetricRotaBaxterOperator w A) : IsSymmetricOp P :=
  P.isSymmetric'

/-- Construct a bundled `SymmetricRotaBaxterOperator` from a `RotaBaxterOperator` satisfying
`IsSymmetricOp`. -/
def ofIsSymmetricOp (P : RotaBaxterOperator w A) (hP : IsSymmetricOp P) :
    SymmetricRotaBaxterOperator w A :=
  ⟨P, hP⟩

lemma ofIsSymmetricOp_def (P : RotaBaxterOperator w A) (hP : IsSymmetricOp P) :
    ofIsSymmetricOp P hP = ⟨P, hP⟩ := by rfl

@[simp, grind =]
lemma ofIsSymmetricOp_apply (P : RotaBaxterOperator w A) (hP : IsSymmetricOp P) (a : A) :
    ofIsSymmetricOp P hP a = P a := by rfl

@[simp, grind =]
lemma toRotaBaxterOperator_ofIsSymmetricOp (P : RotaBaxterOperator w A) (hP : IsSymmetricOp P) :
    (ofIsSymmetricOp P hP).toRotaBaxterOperator = P := by rfl

/-- The zero symmetric Rota–Baxter operator of weight $w$ on $A$. -/
instance instZero : Zero (SymmetricRotaBaxterOperator w A) where
  zero := ⟨0, isSymmetricOp_zero⟩

@[simp, grind =]
lemma zero_apply (a : A) : (0 : SymmetricRotaBaxterOperator w A) a = 0 := by rfl

/-- Conjugate of a bundled symmetric Rota–Baxter operator of real weight $w \in \mathbb{R}$. -/
def conj [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A] {w : ℝ}
    (P : SymmetricRotaBaxterOperator (w : ℂ) A) :
    SymmetricRotaBaxterOperator (w : ℂ) A :=
  ⟨P.toRotaBaxterOperator.conj, P.isSymmetricOp.conj w⟩

@[simp, grind =]
lemma conj_apply [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A] {w : ℝ}
    (P : SymmetricRotaBaxterOperator (w : ℂ) A) (a : A) :
    P.conj a = -((w : ℂ) • a) - P a := by rfl

end SymmetricRotaBaxterOperator

end SymmetricDefinitions

/-! ### Section 2: Symmetry of the Volterra Operator on $C([0,1], \mathbb{C})$ -/

section VolterraSymmetry

/-- The Volterra integral operator $T(f)(x) = \int_0^x f(s)\,ds$ on $C([0,1], \mathbb{C})$ is
symmetric: $T(f^{\ast}) = T(f)^{\ast}$. -/
theorem isSymmetricOp_volterraOp : IsSymmetricOp volterraOp := by
  intro f
  ext x
  simp only [volterraOp_apply, ContinuousMap.star_apply, RCLike.star_def]
  exact intervalIntegral.intervalIntegral_conj

/-- Bundled symmetric Volterra Rota–Baxter operator of weight $0$ on $C([0,1], \mathbb{C})$. -/
noncomputable def symmetricVolterraOperator :
    SymmetricRotaBaxterOperator 0 C(UnitInterval, ℂ) :=
  ⟨⟨volterraOp, isRotaBaxterOperator_volterraOp⟩, isSymmetricOp_volterraOp⟩

end VolterraSymmetry

/-! ### Section 3: Symmetric Rota–Baxter Operators and Self-Adjoint Parts -/

section SelfAdjointCorrespondence

/-- Non-unital commutative ring structure on `selfAdjoint A` inherited from `A`. -/
@[expose, instance_reducible]
def nonUnitalCommRingSelfAdjoint (A : Type*) [NonUnitalCommRing A] [StarRing A] :
    NonUnitalCommRing (selfAdjoint A) :=
  Function.Injective.nonUnitalCommRing Subtype.val Subtype.coe_injective
    (selfAdjoint A).coe_zero (selfAdjoint A).coe_add selfAdjoint.val_mul
    (selfAdjoint A).coe_neg (selfAdjoint A).coe_sub (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real module structure on `selfAdjoint A` inherited from `A`. -/
@[expose, instance_reducible]
noncomputable def moduleRealSelfAdjoint (A : Type*) [NonUnitalCStarAlgebra A] :
    Module ℝ (selfAdjoint A) :=
  Function.Injective.module ℝ (selfAdjoint A).subtype Subtype.coe_injective (fun _ _ ↦ rfl)

private lemma realPart_mul_selfAdjoint {A : Type*} [NonUnitalCommCStarAlgebra A]
    (u₁ u₂ v₁ v₂ : selfAdjoint A) :
    ℜ (((u₁ : A) + Complex.I • (u₂ : A)) * ((v₁ : A) + Complex.I • (v₂ : A))) =
      u₁ * v₁ - u₂ * v₂ := by
  have hmul :
      ((u₁ : A) + Complex.I • (u₂ : A)) * ((v₁ : A) + Complex.I • (v₂ : A)) =
        ((u₁ * v₁ - u₂ * v₂ : selfAdjoint A) : A) +
          Complex.I • ((u₂ * v₁ + u₁ * v₂ : selfAdjoint A) : A) := by
    simp only [AddSubgroup.coe_sub, AddSubgroup.coe_add, selfAdjoint.val_mul,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
      neg_one_smul, smul_add]
    abel
  rw [hmul, map_add, selfAdjoint.realPart_coe, realPart_I_smul,
    selfAdjoint.imaginaryPart_coe, neg_zero, add_zero]

private lemma imaginaryPart_mul_selfAdjoint {A : Type*} [NonUnitalCommCStarAlgebra A]
    (u₁ u₂ v₁ v₂ : selfAdjoint A) :
    ℑ (((u₁ : A) + Complex.I • (u₂ : A)) * ((v₁ : A) + Complex.I • (v₂ : A))) =
      u₂ * v₁ + u₁ * v₂ := by
  have hmul :
      ((u₁ : A) + Complex.I • (u₂ : A)) * ((v₁ : A) + Complex.I • (v₂ : A)) =
        ((u₁ * v₁ - u₂ * v₂ : selfAdjoint A) : A) +
          Complex.I • ((u₂ * v₁ + u₁ * v₂ : selfAdjoint A) : A) := by
    simp only [AddSubgroup.coe_sub, AddSubgroup.coe_add, selfAdjoint.val_mul,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
      neg_one_smul, smul_add]
    abel
  rw [hmul, map_add, selfAdjoint.imaginaryPart_coe, imaginaryPart_I_smul,
    selfAdjoint.realPart_coe, zero_add]

private lemma realPart_star {A : Type*} [NonUnitalCStarAlgebra A] (a : A) :
    ℜ (star a) = ℜ a := by
  ext
  simp only [realPart_apply_coe, star_star, add_comm]

private lemma imaginaryPart_star {A : Type*} [NonUnitalCStarAlgebra A] (a : A) :
    ℑ (star a) = -ℑ a := by
  ext
  simp only [imaginaryPart_apply_coe, star_star, AddSubgroup.coe_neg]
  rw [← smul_neg, ← smul_neg, neg_sub]

/-- Restrict a symmetric $\mathbb{C}$-linear map $P : A \to_{\mathbb{C}} A$ to an
$\mathbb{R}$-linear endomorphism on `selfAdjoint A`. -/
def restrictSelfAdjointLinear {A : Type*} [NonUnitalCStarAlgebra A]
    (P : A →ₗ[ℂ] A) (hP : IsSymmetricOp P) : selfAdjoint A →ₗ[ℝ] selfAdjoint A where
  toFun x := ⟨P (x : A), by rw [selfAdjoint.mem_iff, ← hP (x : A), x.prop]⟩
  map_add' x y := Subtype.ext (map_add P (x : A) (y : A))
  map_smul' r x := Subtype.ext (by simp)

@[simp, grind =]
lemma coe_restrictSelfAdjointLinear_apply {A : Type*} [NonUnitalCStarAlgebra A]
    (P : A →ₗ[ℂ] A) (hP : IsSymmetricOp P) (x : selfAdjoint A) :
    (restrictSelfAdjointLinear P hP x : A) = P (x : A) := by rfl

section FixedCommAlgebra

variable {A : Type*} [NonUnitalCommCStarAlgebra A]

attribute [local instance] nonUnitalCommRingSelfAdjoint moduleRealSelfAdjoint

/-- Restriction of a symmetric Rota–Baxter operator of real weight $w \in \mathbb{R}$ to
`selfAdjoint A` is an $\mathbb{R}$-linear Rota–Baxter operator of weight $w$. -/
theorem isRotaBaxterOperator_restrictSelfAdjointLinear {w : ℝ} {P : A →ₗ[ℂ] A}
    (hP_rb : IsRotaBaxterOperator (w : ℂ) P) (hP_sym : IsSymmetricOp P) :
    IsRotaBaxterOperator w (restrictSelfAdjointLinear P hP_sym) := by
  intro x y
  ext
  simp only [selfAdjoint.val_mul, coe_restrictSelfAdjointLinear_apply,
    AddSubgroup.coe_add, selfAdjoint.val_smul]
  exact hP_rb (x : A) (y : A)

/-- Complex-linear extension $P(a) = P_1(\mathrm{Re}\, a) + i P_1(\mathrm{Im}\, a)$ of an
$\mathbb{R}$-linear map $P_1 : \mathrm{selfAdjoint}(A) \to_{\mathbb{R}} \mathrm{selfAdjoint}(A)$. -/
noncomputable def extendFromSelfAdjointLinear
    (P₁ : selfAdjoint A →ₗ[ℝ] selfAdjoint A) : A →ₗ[ℂ] A where
  toFun a := (P₁ (ℜ a) : A) + Complex.I • (P₁ (ℑ a) : A)
  map_add' a b := by
    simp only [map_add, AddSubgroup.coe_add, smul_add]
    abel
  map_smul' z a := by
    simp only [realPart_smul, imaginaryPart_smul, map_sub, map_add, map_smul,
      AddSubgroup.coe_sub, AddSubgroup.coe_add, selfAdjoint.val_smul, RingHom.id_apply]
    set u : A := (P₁ (ℜ a) : A)
    set v : A := (P₁ (ℑ a) : A)
    calc ((z.re : ℂ) • u - (z.im : ℂ) • v) + Complex.I • ((z.re : ℂ) • v + (z.im : ℂ) • u)
        = (z.re : ℂ) • u + (z.re : ℂ) • (Complex.I • v) +
            ((z.im : ℂ) • (Complex.I • u) + (z.im : ℂ) • (Complex.I • (Complex.I • v))) := by
            rw [smul_add, smul_comm Complex.I (z.re : ℂ), smul_comm Complex.I (z.im : ℂ),
              ← mul_smul Complex.I Complex.I v, Complex.I_mul_I, neg_one_smul, smul_neg]
            abel
      _ = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) • (u + Complex.I • v) := by
            rw [add_smul, smul_add, smul_add, mul_smul, mul_smul]
      _ = z • (u + Complex.I • v) := by
            rw [Complex.re_add_im z]

@[simp, grind =]
lemma extendFromSelfAdjointLinear_apply
    (P₁ : selfAdjoint A →ₗ[ℝ] selfAdjoint A) (a : A) :
    extendFromSelfAdjointLinear P₁ a = (P₁ (ℜ a) : A) + Complex.I • (P₁ (ℑ a) : A) := by rfl

/-- The complex-linear extension of any $\mathbb{R}$-linear endomorphism of `selfAdjoint A` is
symmetric. -/
theorem isSymmetricOp_extendFromSelfAdjointLinear
    (P₁ : selfAdjoint A →ₗ[ℝ] selfAdjoint A) :
    IsSymmetricOp (extendFromSelfAdjointLinear P₁) := by
  intro a
  simp only [extendFromSelfAdjointLinear_apply, realPart_star, imaginaryPart_star,
    map_neg, AddSubgroup.coe_neg, star_add, star_smul, selfAdjoint.star_val_eq,
    Complex.star_def, Complex.conj_I, neg_smul, smul_neg]

/-- For a real weight $w \in \mathbb{R}$ and a commutative $C^{\ast}$-algebra $A$, the
complex-linear extension of an $\mathbb{R}$-linear Rota–Baxter operator $P_1$ of weight $w$ on
`selfAdjoint A` is a Rota–Baxter operator of weight $(w : \mathbb{C})$ on $A$. -/
theorem isRotaBaxterOperator_extendFromSelfAdjointLinear {w : ℝ}
    {P₁ : selfAdjoint A →ₗ[ℝ] selfAdjoint A} (hP₁ : IsRotaBaxterOperator w P₁) :
    IsRotaBaxterOperator (w : ℂ) (extendFromSelfAdjointLinear P₁) := by
  intro a b
  have ha : a = (ℜ a : A) + Complex.I • (ℑ a : A) := (realPart_add_I_smul_imaginaryPart a).symm
  have hb : b = (ℜ b : A) + Complex.I • (ℑ b : A) := (realPart_add_I_smul_imaginaryPart b).symm
  have hab_re : ℜ (a * b) = ℜ a * ℜ b - ℑ a * ℑ b := by
    conv_lhs => rw [ha, hb]
    exact realPart_mul_selfAdjoint (ℜ a) (ℑ a) (ℜ b) (ℑ b)
  have hab_im : ℑ (a * b) = ℑ a * ℜ b + ℜ a * ℑ b := by
    conv_lhs => rw [ha, hb]
    exact imaginaryPart_mul_selfAdjoint (ℜ a) (ℑ a) (ℜ b) (ℑ b)
  have haPb_re : ℜ (a * extendFromSelfAdjointLinear P₁ b) = ℜ a * P₁ (ℜ b) - ℑ a * P₁ (ℑ b) := by
    conv_lhs => rw [ha, extendFromSelfAdjointLinear_apply]
    exact realPart_mul_selfAdjoint (ℜ a) (ℑ a) (P₁ (ℜ b)) (P₁ (ℑ b))
  have haPb_im : ℑ (a * extendFromSelfAdjointLinear P₁ b) = ℑ a * P₁ (ℜ b) + ℜ a * P₁ (ℑ b) := by
    conv_lhs => rw [ha, extendFromSelfAdjointLinear_apply]
    exact imaginaryPart_mul_selfAdjoint (ℜ a) (ℑ a) (P₁ (ℜ b)) (P₁ (ℑ b))
  have hPab_re : ℜ (extendFromSelfAdjointLinear P₁ a * b) = P₁ (ℜ a) * ℜ b - P₁ (ℑ a) * ℑ b := by
    conv_lhs => rw [extendFromSelfAdjointLinear_apply, hb]
    exact realPart_mul_selfAdjoint (P₁ (ℜ a)) (P₁ (ℑ a)) (ℜ b) (ℑ b)
  have hPab_im : ℑ (extendFromSelfAdjointLinear P₁ a * b) = P₁ (ℑ a) * ℜ b + P₁ (ℜ a) * ℑ b := by
    conv_lhs => rw [extendFromSelfAdjointLinear_apply, hb]
    exact imaginaryPart_mul_selfAdjoint (P₁ (ℜ a)) (P₁ (ℑ a)) (ℜ b) (ℑ b)
  have hre :
      P₁ (ℜ (extendFromSelfAdjointLinear P₁ a * b + a * extendFromSelfAdjointLinear P₁ b +
        (w : ℂ) • (a * b))) = P₁ (ℜ a) * P₁ (ℜ b) - P₁ (ℑ a) * P₁ (ℑ b) := by
    have hsmul : ℜ ((w : ℂ) • (a * b)) = w • ℜ (a * b) := by
      rw [realPart_smul, Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero]
    simp only [map_add, map_sub, map_smul, hsmul, hPab_re, haPb_re, hab_re, smul_sub]
    rw [hP₁ (ℜ a) (ℜ b), hP₁ (ℑ a) (ℑ b)]
    simp only [map_add, map_smul]
    abel
  have him :
      P₁ (ℑ (extendFromSelfAdjointLinear P₁ a * b + a * extendFromSelfAdjointLinear P₁ b +
        (w : ℂ) • (a * b))) = P₁ (ℑ a) * P₁ (ℜ b) + P₁ (ℜ a) * P₁ (ℑ b) := by
    have hsmul : ℑ ((w : ℂ) • (a * b)) = w • ℑ (a * b) := by
      rw [imaginaryPart_smul, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero]
    simp only [map_add, map_smul, hsmul, hPab_im, haPb_im, hab_im, smul_add]
    rw [hP₁ (ℑ a) (ℜ b), hP₁ (ℜ a) (ℑ b)]
    simp only [map_add, map_smul]
    abel
  calc extendFromSelfAdjointLinear P₁ a * extendFromSelfAdjointLinear P₁ b
      = ((P₁ (ℜ a) : A) + Complex.I • (P₁ (ℑ a) : A)) *
          ((P₁ (ℜ b) : A) + Complex.I • (P₁ (ℑ b) : A)) := rfl
    _ = ((P₁ (ℜ a) * P₁ (ℜ b) - P₁ (ℑ a) * P₁ (ℑ b) : selfAdjoint A) : A) +
          Complex.I • ((P₁ (ℑ a) * P₁ (ℜ b) + P₁ (ℜ a) * P₁ (ℑ b) : selfAdjoint A) : A) := by
        simp only [AddSubgroup.coe_sub, AddSubgroup.coe_add, selfAdjoint.val_mul,
          add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
          neg_one_smul, smul_add]
        abel
    _ = extendFromSelfAdjointLinear P₁
          (extendFromSelfAdjointLinear P₁ a * b + a * extendFromSelfAdjointLinear P₁ b +
            (w : ℂ) • (a * b)) := by
        rw [extendFromSelfAdjointLinear_apply, hre, him]

/-- Explicit bijection between bundled symmetric Rota–Baxter operators of real weight
$w \in \mathbb{R}$ on a (not necessarily unital) commutative $C^{\ast}$-algebra $A$ and
$\mathbb{R}$-linear Rota–Baxter operators of weight $w$ on `selfAdjoint A`. -/
noncomputable def symmetricRotaBaxterEquivSelfAdjoint (w : ℝ) :
    SymmetricRotaBaxterOperator (w : ℂ) A ≃ RotaBaxterOperator w (selfAdjoint A) where
  toFun P := ⟨restrictSelfAdjointLinear P.toLinearMap P.isSymmetricOp,
    isRotaBaxterOperator_restrictSelfAdjointLinear P.isRotaBaxterOperator P.isSymmetricOp⟩
  invFun P₁ := ⟨⟨extendFromSelfAdjointLinear P₁.toLinearMap,
      isRotaBaxterOperator_extendFromSelfAdjointLinear P₁.isRotaBaxterOperator⟩,
    isSymmetricOp_extendFromSelfAdjointLinear P₁.toLinearMap⟩
  left_inv P := by
    ext a
    change (P (ℜ a : A) : A) + Complex.I • (P (ℑ a : A) : A) = P a
    rw [← map_smul, ← map_add, realPart_add_I_smul_imaginaryPart]
  right_inv P₁ := by
    ext x
    change (P₁ (ℜ (x : A)) : A) + Complex.I • (P₁ (ℑ (x : A)) : A) = (P₁ x : A)
    simp only [selfAdjoint.realPart_coe, selfAdjoint.imaginaryPart_coe, map_zero,
      AddSubgroup.coe_zero, smul_zero, add_zero]

@[simp, grind =]
lemma coe_symmetricRotaBaxterEquivSelfAdjoint_apply {w : ℝ}
    (P : SymmetricRotaBaxterOperator (w : ℂ) A) (x : selfAdjoint A) :
    (symmetricRotaBaxterEquivSelfAdjoint (A := A) w P x : A) = P (x : A) := by rfl

@[simp, grind =]
lemma symmetricRotaBaxterEquivSelfAdjoint_symm_apply {w : ℝ}
    (P₁ : RotaBaxterOperator w (selfAdjoint A)) (a : A) :
    (symmetricRotaBaxterEquivSelfAdjoint (A := A) w).symm P₁ a =
      (P₁ (ℜ a) : A) + Complex.I • (P₁ (ℑ a) : A) := by rfl

/-- Subtype form of `symmetricRotaBaxterEquivSelfAdjoint`: bijection between
`{ P : RotaBaxterOperator (w : ℂ) A // IsSymmetricOp P }` and
`RotaBaxterOperator w (selfAdjoint A)`. -/
noncomputable def symmetricRotaBaxterSubtypeEquivSelfAdjoint (w : ℝ) :
    { P : RotaBaxterOperator (w : ℂ) A // IsSymmetricOp P } ≃
      RotaBaxterOperator w (selfAdjoint A) where
  toFun P := symmetricRotaBaxterEquivSelfAdjoint (A := A) w ⟨P.1, P.2⟩
  invFun P₁ :=
    ⟨((symmetricRotaBaxterEquivSelfAdjoint (A := A) w).symm P₁).toRotaBaxterOperator,
     ((symmetricRotaBaxterEquivSelfAdjoint (A := A) w).symm P₁).isSymmetricOp⟩
  left_inv := fun ⟨P, hP⟩ ↦ by
    ext a
    exact congr_fun (congr_arg DFunLike.coe
      ((symmetricRotaBaxterEquivSelfAdjoint (A := A) w).left_inv ⟨P, hP⟩)) a
  right_inv P₁ := (symmetricRotaBaxterEquivSelfAdjoint (A := A) w).right_inv P₁

end FixedCommAlgebra

/-- Unital specialization of `symmetricRotaBaxterEquivSelfAdjoint` for a unital commutative
$C^{\ast}$-algebra $A$. -/
noncomputable def commCStarAlgebraSymmetricRotaBaxterEquivSelfAdjoint {A : Type*}
    [CommCStarAlgebra A] (w : ℝ) :
    let _ : NonUnitalCommRing (selfAdjoint A) := nonUnitalCommRingSelfAdjoint A
    let _ : Module ℝ (selfAdjoint A) := moduleRealSelfAdjoint A
    SymmetricRotaBaxterOperator (w : ℂ) A ≃ RotaBaxterOperator w (selfAdjoint A) :=
  symmetricRotaBaxterEquivSelfAdjoint w

end SelfAdjointCorrespondence

/-! ### Section 4: Idempotent Symmetric Weight-$-1$ Rota–Baxter Operators and Direct Sums -/

section IdempotentDirectSum

/-- The range of a bounded idempotent symmetric Rota–Baxter operator of weight $-1$ on a
$C^{\ast}$-algebra $A$ is a non-unital $\ast$-subalgebra of $A$. -/
def rangeStarSubalgebraOfIdemSymmRB {A : Type*} [NonUnitalCStarAlgebra A]
    (Q : A →L[ℂ] A) (hQsymm : IsSymmetricOp Q)
    (hQrb : IsRotaBaxterOperator (-1 : ℂ) Q.toLinearMap) :
    NonUnitalStarSubalgebra ℂ A where
  carrier := Set.range Q
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    refine ⟨Q x * y + x * Q y + (-1 : ℂ) • (x * y), ?_⟩
    exact (hQrb x y).symm
  zero_mem' := ⟨0, map_zero Q⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, map_add Q x y⟩
  smul_mem' := by
    rintro c _ ⟨x, rfl⟩
    exact ⟨c • x, map_smul Q c x⟩
  star_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨star x, hQsymm x⟩

lemma mem_rangeStarSubalgebraOfIdemSymmRB_iff {A : Type*} [NonUnitalCStarAlgebra A]
    (Q : A →L[ℂ] A) (hQidem : ∀ a : A, Q (Q a) = Q a) (hQsymm : IsSymmetricOp Q)
    (hQrb : IsRotaBaxterOperator (-1 : ℂ) Q.toLinearMap) (a : A) :
    a ∈ rangeStarSubalgebraOfIdemSymmRB Q hQsymm hQrb ↔ Q a = a := by
  change a ∈ Set.range Q ↔ Q a = a
  constructor
  · rintro ⟨x, rfl⟩
    exact hQidem x
  · intro h
    exact ⟨a, h⟩

/-- The range of a bounded idempotent symmetric Rota–Baxter operator of weight $-1$ on a
$C^{\ast}$-algebra $A$ is norm-closed. -/
theorem isClosed_rangeStarSubalgebraOfIdemSymmRB {A : Type*} [NonUnitalCStarAlgebra A]
    (Q : A →L[ℂ] A) (hQidem : ∀ a : A, Q (Q a) = Q a) (hQsymm : IsSymmetricOp Q)
    (hQrb : IsRotaBaxterOperator (-1 : ℂ) Q.toLinearMap) :
    IsClosed (rangeStarSubalgebraOfIdemSymmRB Q hQsymm hQrb : Set A) := by
  have heq : (rangeStarSubalgebraOfIdemSymmRB Q hQsymm hQrb : Set A) = {a : A | Q a = a} := by
    ext a
    exact mem_rangeStarSubalgebraOfIdemSymmRB_iff Q hQidem hQsymm hQrb a
  rw [heq]
  exact isClosed_eq Q.continuous continuous_id

/-- Characterization of bounded idempotent symmetric Rota–Baxter operators of weight $-1$:
a bounded $\mathbb{C}$-linear operator $P : A \toL[\mathbb{C}] A$ on a $C^{\ast}$-algebra $A$ is
an idempotent symmetric Rota–Baxter operator of weight $-1$ if and only if $A$ decomposes as a
direct sum $A = A_1 \oplus A_2$ of two closed $\ast$-subalgebras $A_1, A_2$ with $P$ being the
projection onto $A_1$ along $A_2$. -/
theorem isIdempotent_isSymmetric_isRotaBaxter_neg_one_iff_directSum {A : Type*}
    [NonUnitalCStarAlgebra A] (P : A →L[ℂ] A) :
    ((∀ a : A, P (P a) = P a) ∧ IsSymmetricOp P ∧
        IsRotaBaxterOperator (-1 : ℂ) P.toLinearMap) ↔
      ∃ (A₁ A₂ : NonUnitalStarSubalgebra ℂ A),
        IsClosed (A₁ : Set A) ∧ IsClosed (A₂ : Set A) ∧
          IsCompl A₁.toSubmodule A₂.toSubmodule ∧
          (∀ a₁ ∈ A₁, ∀ a₂ ∈ A₂, P (a₁ + a₂) = a₁) := by
  constructor
  · rintro ⟨hPidem, hPsymm, hPrb⟩
    let Q : A →L[ℂ] A := ContinuousLinearMap.id ℂ A - P
    have hQ_toLinear : Q.toLinearMap = RotaBaxter.conj (-1 : ℂ) P.toLinearMap := by
      ext a
      simp [Q, RotaBaxter.conj_apply]
    have hQidem : ∀ a : A, Q (Q a) = Q a := by
      intro a
      simp only [Q, sub_apply, ContinuousLinearMap.id_apply, map_sub, hPidem]
      abel
    have hQsymm : IsSymmetricOp Q := by
      intro a
      simp only [Q, sub_apply, ContinuousLinearMap.id_apply, star_sub, hPsymm a]
    have hQrb : IsRotaBaxterOperator (-1 : ℂ) Q.toLinearMap := by
      rw [hQ_toLinear]
      have hconj := hPsymm.conj (-1 : ℝ)
      simpa using hPrb.conj
    let A₁ := rangeStarSubalgebraOfIdemSymmRB P hPsymm hPrb
    let A₂ := rangeStarSubalgebraOfIdemSymmRB Q hQsymm hQrb
    refine ⟨A₁, A₂,
      isClosed_rangeStarSubalgebraOfIdemSymmRB P hPidem hPsymm hPrb,
      isClosed_rangeStarSubalgebraOfIdemSymmRB Q hQidem hQsymm hQrb, ?_, ?_⟩
    · rw [isCompl_iff]
      constructor
      · rw [disjoint_iff, Submodule.eq_bot_iff]
        intro x hx
        rcases Submodule.mem_inf.mp hx with ⟨hx₁, hx₂⟩
        have hPx : P x = x :=
          (mem_rangeStarSubalgebraOfIdemSymmRB_iff P hPidem hPsymm hPrb x).mp hx₁
        have hQx : Q x = x :=
          (mem_rangeStarSubalgebraOfIdemSymmRB_iff Q hQidem hQsymm hQrb x).mp hx₂
        simp only [Q, sub_apply, ContinuousLinearMap.id_apply, hPx, sub_self] at hQx
        exact hQx.symm
      · rw [codisjoint_iff, eq_top_iff]
        intro a _
        rw [Submodule.mem_sup]
        refine ⟨P a, ?_, Q a, ?_, ?_⟩
        · exact (mem_rangeStarSubalgebraOfIdemSymmRB_iff P hPidem hPsymm hPrb (P a)).mpr
            (hPidem a)
        · exact (mem_rangeStarSubalgebraOfIdemSymmRB_iff Q hQidem hQsymm hQrb (Q a)).mpr
            (hQidem a)
        · simp only [Q, sub_apply, ContinuousLinearMap.id_apply, add_sub_cancel]
    · intro a₁ ha₁ a₂ ha₂
      have hPa₁ : P a₁ = a₁ :=
        (mem_rangeStarSubalgebraOfIdemSymmRB_iff P hPidem hPsymm hPrb a₁).mp ha₁
      have hQa₂ : Q a₂ = a₂ :=
        (mem_rangeStarSubalgebraOfIdemSymmRB_iff Q hQidem hQsymm hQrb a₂).mp ha₂
      have hPa₂ : P a₂ = 0 := by
        simp only [Q, sub_apply, ContinuousLinearMap.id_apply, sub_eq_self] at hQa₂
        exact hQa₂
      rw [map_add, hPa₁, hPa₂, add_zero]
  · rintro ⟨A₁, A₂, _, _, hcompl, hproj⟩
    have hdecomp : ∀ a : A, ∃ a₁ ∈ A₁, ∃ a₂ ∈ A₂, a = a₁ + a₂ := by
      intro a
      have ha : a ∈ A₁.toSubmodule ⊔ A₂.toSubmodule := by
        rw [codisjoint_iff.mp hcompl.codisjoint]
        trivial
      rcases Submodule.mem_sup.mp ha with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
      exact ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a
      rcases hdecomp a with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
      rw [hproj a₁ ha₁ a₂ ha₂]
      simpa only [add_zero] using hproj a₁ ha₁ 0 (zero_mem A₂)
    · intro a
      rcases hdecomp a with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
      rw [star_add, hproj (star a₁) (star_mem ha₁) (star a₂) (star_mem ha₂),
        hproj a₁ ha₁ a₂ ha₂]
    · intro a b
      rcases hdecomp a with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
      rcases hdecomp b with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
      simp only [ContinuousLinearMap.coe_coe]
      rw [hproj a₁ ha₁ a₂ ha₂, hproj b₁ hb₁ b₂ hb₂]
      have hcross :
          a₁ * (b₁ + b₂) + (a₁ + a₂) * b₁ + (-1 : ℂ) • ((a₁ + a₂) * (b₁ + b₂)) =
            a₁ * b₁ + (-(a₂ * b₂)) := by
        simp only [add_mul, mul_add, neg_one_smul]
        abel
      rw [hcross, hproj (a₁ * b₁) (mul_mem ha₁ hb₁) (-(a₂ * b₂)) (neg_mem (mul_mem ha₂ hb₂))]

/-- Unital specialization of `isIdempotent_isSymmetric_isRotaBaxter_neg_one_iff_directSum` for a
unital $C^{\ast}$-algebra $A$. -/
theorem cstarAlgebra_isIdempotent_isSymmetric_isRotaBaxter_neg_one_iff_directSum {A : Type*}
    [CStarAlgebra A] (P : A →L[ℂ] A) :
    ((∀ a : A, P (P a) = P a) ∧ IsSymmetricOp P ∧
        IsRotaBaxterOperator (-1 : ℂ) P.toLinearMap) ↔
      ∃ (A₁ A₂ : NonUnitalStarSubalgebra ℂ A),
        IsClosed (A₁ : Set A) ∧ IsClosed (A₂ : Set A) ∧
          IsCompl A₁.toSubmodule A₂.toSubmodule ∧
          (∀ a₁ ∈ A₁, ∀ a₂ ∈ A₂, P (a₁ + a₂) = a₁) :=
  isIdempotent_isSymmetric_isRotaBaxter_neg_one_iff_directSum P

end IdempotentDirectSum

/-! ### Section 5: Nontrivial Realization on $\mathbb{C} \times \mathbb{C}$ -/

section ConcreteWitness

/-- Bounded first-coordinate projection $(z_1, z_2) \mapsto (z_1, 0)$ on the commutative
$C^{\ast}$-algebra $\mathbb{C} \times \mathbb{C}$. -/
noncomputable def fstProjCLM : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).prod (0 : (ℂ × ℂ) →L[ℂ] ℂ)

@[simp, grind =]
lemma fstProjCLM_apply (x : ℂ × ℂ) : fstProjCLM x = (x.1, 0) := by rfl

lemma toLinearMap_fstProjCLM : fstProjCLM.toLinearMap = RotaBaxter.fstProjProd ℂ := by rfl

/-- The first-coordinate projection `fstProjCLM` on $\mathbb{C} \times \mathbb{C}$ is idempotent. -/
theorem fstProjCLM_idempotent (x : ℂ × ℂ) : fstProjCLM (fstProjCLM x) = fstProjCLM x := by rfl

/-- The first-coordinate projection `fstProjCLM` on $\mathbb{C} \times \mathbb{C}$ is symmetric. -/
theorem isSymmetricOp_fstProjCLM : IsSymmetricOp fstProjCLM := by
  intro x
  ext <;> simp

/-- The first-coordinate projection `fstProjCLM` on $\mathbb{C} \times \mathbb{C}$ is a
Rota–Baxter operator of weight $-1$. -/
theorem isRotaBaxterOperator_fstProjCLM :
    IsRotaBaxterOperator (-1 : ℂ) fstProjCLM.toLinearMap :=
  RotaBaxter.isRotaBaxterOperator_fstProjProd ℂ

/-- Bundled symmetric Rota–Baxter operator $(z_1, z_2) \mapsto (z_1, 0)$ of weight $-1$ on
$\mathbb{C} \times \mathbb{C}$. -/
noncomputable def symmetricFstProjOperator :
    SymmetricRotaBaxterOperator (-1 : ℂ) (ℂ × ℂ) :=
  ⟨⟨fstProjCLM.toLinearMap, isRotaBaxterOperator_fstProjCLM⟩, isSymmetricOp_fstProjCLM⟩

/-- The projection `fstProjCLM` is nontrivial ($P \neq 0$ and $P \neq \mathrm{id}$). -/
theorem fstProjCLM_ne_zero : fstProjCLM ≠ 0 := by
  intro h
  have h1 := congr_arg (fun T : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) ↦ (T (1, 0)).1) h
  simp at h1

theorem fstProjCLM_ne_id : fstProjCLM ≠ ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
  intro h
  have h1 := congr_arg (fun T : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) ↦ (T (0, 1)).2) h
  simp at h1

/-- Concrete realization of the direct sum decomposition in Theorem 2.8 on
$\mathbb{C} \times \mathbb{C}$ via `fstProjCLM`. -/
theorem fstProjCLM_directSum_decomposition :
    ∃ (A₁ A₂ : NonUnitalStarSubalgebra ℂ (ℂ × ℂ)),
      IsClosed (A₁ : Set (ℂ × ℂ)) ∧ IsClosed (A₂ : Set (ℂ × ℂ)) ∧
        IsCompl A₁.toSubmodule A₂.toSubmodule ∧
        (∀ a₁ ∈ A₁, ∀ a₂ ∈ A₂, fstProjCLM (a₁ + a₂) = a₁) :=
  (isIdempotent_isSymmetric_isRotaBaxter_neg_one_iff_directSum fstProjCLM).mp
    ⟨fstProjCLM_idempotent, isSymmetricOp_fstProjCLM, isRotaBaxterOperator_fstProjCLM⟩

end ConcreteWitness

end Papers.arxiv_2109_07572
