module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P G Romeo, Arjun S N, "On category of Lie
   algebras", arXiv:2107.11753, https://arxiv.org/abs/2107.11753. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

import Mathlib.Tactic.FinCases

/-!
# Preliminaries: Categories, Lie Algebras, Group Algebras, and Basic Examples

This module formalizes Section 2 (`PRELIMINARIES`, lines 61–164) of Romeo and Arjun
(`arXiv:2107.11753v1`), matching the paper's definitions and examples onto canonical `Mathlib`
carriers:

* **Categories, isomorphisms, and groups as one-object categories** (`Definition 1`, `Example 1`):
  `CategoryTheory.Category`, `CategoryTheory.Iso`, and `CategoryTheory.SingleObj G` realizing any
  group `G` as a one-object category (in fact a groupoid) with endomorphism monoid `G`.
* **Functors** (`Definition 2`): `CategoryTheory.Functor`.
* **Lie algebras, `End(V)`, and Lie subalgebras** (`Definition 3`, `Example 2`):
  `LieRing` and `LieAlgebra`, verification of the bilinearity, alternating, and Jacobi axioms, and
  the commutator Lie algebra on `Module.End F V`.
* **Group algebras and the cyclic group `C₃`** (`Definition 4`, `Example 3`):
  `MonoidAlgebra F G` and explicit basis expansion, uniqueness, and dimension `3` for
  `MonoidAlgebra ℂ (Multiplicative (ZMod 3))`.

## Source correspondence

- `Category_of_Lie_algebras_24th_July.tex:66-116` (Def 1, Ex 1):
  `singleObj_star_unique`, `singleObj_hom_eq`, `singleObj_id_eq_one`, `singleObj_comp_eq_mul`,
  `singleObj_inv_comp_self`, `singleObj_comp_inv_self`.
- `Category_of_Lie_algebras_24th_July.tex:117-137` (Def 2, Def 3, Ex 2):
  `functor_preserves_id`, `functor_preserves_comp`, `lie_add_left`, `lie_add_right`,
  `lie_smul_left`, `lie_smul_right`, `lie_self_zero`, `lie_jacobi_identity`, `endLieRing`,
  `endLieAlgebra`, `end_lie_eq`.
- `Category_of_Lie_algebras_24th_July.tex:138-163` (Def 4, Ex 3):
  `groupAlgebra_add_coeff`, `groupAlgebra_smul_coeff`, `groupAlgebra_mul_sum`,
  `CyclicThree`, `c3Gen`, `c3Gen_pow_three`, `c3_exhaustion`, `monoidAlgebra_c3_expansion`,
  `monoidAlgebra_c3_unique`, `finrank_monoidAlgebra_c3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_11753

open CategoryTheory

/-! ### Categories, Functors, and One-Object Group Categories (Def 1, Ex 1, Def 2) -/

section CategoryPrelims

/-- A single-object category `SingleObj G` has a unique object `SingleObj.star G`. -/
theorem singleObj_star_unique (G : Type*) (x : SingleObj G) :
    x = SingleObj.star G :=
  Subsingleton.elim x (SingleObj.star G)

/-- Morphisms in `SingleObj G` coincide with elements of the group `G`. -/
theorem singleObj_hom_eq (G : Type*) (x y : SingleObj G) :
    (x ⟶ y) = G := rfl

/-- The identity morphism in `SingleObj G` is the group identity `1 : G`. -/
theorem singleObj_id_eq_one (G : Type*) [Group G] (x : SingleObj G) :
    (𝟙 x : x ⟶ x) = (1 : G) := rfl

/-- Composition in `SingleObj G` is group multiplication (in diagram order `f ≫ g = g * f`). -/
theorem singleObj_comp_eq_mul (G : Type*) [Group G] {x y z : SingleObj G}
    (f : x ⟶ y) (g : y ⟶ z) : f ≫ g = g * f := rfl

/-- Every morphism in `SingleObj G` has a right inverse under categorical composition. -/
theorem singleObj_inv_comp_self (G : Type*) [Group G] {x y : SingleObj G} (f : x ⟶ y) :
    Groupoid.inv f ≫ f = 𝟙 y :=
  Groupoid.inv_comp f

/-- Every morphism in `SingleObj G` has a left inverse under categorical composition. -/
theorem singleObj_comp_inv_self (G : Type*) [Group G] {x y : SingleObj G} (f : x ⟶ y) :
    f ≫ Groupoid.inv f = 𝟙 x :=
  Groupoid.comp_inv f

/-- A functor `T : C ⥤ D` preserves identity morphisms. -/
theorem functor_preserves_id {C D : Type*} [Category C] [Category D] (T : C ⥤ D) (c : C) :
    T.map (𝟙 c) = 𝟙 (T.obj c) :=
  T.map_id c

/-- A functor `T : C ⥤ D` preserves composition of morphisms. -/
theorem functor_preserves_comp {C D : Type*} [Category C] [Category D] (T : C ⥤ D)
    {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    T.map (f ≫ g) = T.map f ≫ T.map g :=
  T.map_comp f g

end CategoryPrelims

/-! ### Lie Algebras and Endomorphism Lie Algebra `End(V)` (Def 3, Ex 2) -/

section LieAlgebraPrelims

section Axioms

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]

/-- Left additivity of the Lie bracket. -/
theorem lie_add_left (x y z : L) : ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ :=
  add_lie x y z

/-- Right additivity of the Lie bracket. -/
theorem lie_add_right (x y z : L) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ :=
  lie_add x y z

/-- Left scalar linearity of the Lie bracket. -/
theorem lie_smul_left (a : F) (x y : L) : ⁅a • x, y⁆ = a • ⁅x, y⁆ :=
  smul_lie a x y

/-- Right scalar linearity of the Lie bracket. -/
theorem lie_smul_right (a : F) (x y : L) : ⁅x, a • y⁆ = a • ⁅x, y⁆ :=
  lie_smul a x y

/-- Alternating axiom `[x, x] = 0` for a Lie algebra. -/
theorem lie_self_zero (x : L) : ⁅x, x⁆ = 0 :=
  lie_self x

/-- Jacobi identity `[x, [y, z]] + [y, [z, x]] + [z, [x, y]] = 0` for a Lie algebra. -/
theorem lie_jacobi_identity (x y z : L) : ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0 :=
  lie_jacobi x y z

end Axioms

section Endomorphism

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The commutator Lie ring structure on `Module.End F V` (`[x, y] = x ∘ y - y ∘ x`). -/
@[instance_reducible]
def endLieRing (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    LieRing (Module.End F V) :=
  LieRing.ofAssociativeRing

/-- `Module.End F V` is an `F`-Lie algebra under the commutator bracket. -/
@[instance_reducible]
def endLieAlgebra (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    @LieAlgebra F (Module.End F V) _ (endLieRing F V) :=
  LieAlgebra.ofAssociativeAlgebra

/-- The Lie bracket in `Module.End F V` equals `x * y - y * x`. -/
theorem end_lie_eq (F V : Type*) [Field F] [AddCommGroup V] [Module F V]
    (x y : Module.End F V) : ⁅x, y⁆ = x * y - y * x :=
  LieRing.of_associative_ring_bracket x y

end Endomorphism

end LieAlgebraPrelims

/-! ### Group Algebras and the Cyclic Group `C₃` (Def 4, Ex 3) -/

section GroupAlgebraPrelims

variable {F G : Type*} [Field F] [Group G]

/-- Addition in the group algebra `MonoidAlgebra F G` adds coefficients pointwise. -/
theorem groupAlgebra_add_coeff (α β : MonoidAlgebra F G) (g : G) :
    (α + β).coeff g = α.coeff g + β.coeff g := by
  simp [MonoidAlgebra.coeff_add]

/-- Scalar multiplication in `MonoidAlgebra F G` scales coefficients pointwise. -/
theorem groupAlgebra_smul_coeff (k : F) (α : MonoidAlgebra F G) (g : G) :
    (k • α).coeff g = k * α.coeff g := by
  simp [MonoidAlgebra.coeff_smul]

/-- Multiplication of finite linear combinations in `MonoidAlgebra F G`. -/
theorem groupAlgebra_mul_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a : ι → F) (g : ι → G) (b : κ → F) (h : κ → G) :
    ((∑ i ∈ s, MonoidAlgebra.single (g i) (a i) : MonoidAlgebra F G) *
        (∑ j ∈ t, MonoidAlgebra.single (h j) (b j) : MonoidAlgebra F G)) =
      ∑ i ∈ s, ∑ j ∈ t, MonoidAlgebra.single (g i * h j) (a i * b j) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.single_mul_single]

/-- The cyclic group `C₃ = ⟨a : a³ = e⟩` realized as `Multiplicative (ZMod 3)`. -/
abbrev CyclicThree : Type := Multiplicative (ZMod 3)

/-- The canonical generator `a` of `CyclicThree`. -/
def c3Gen : CyclicThree := Multiplicative.ofAdd (1 : ZMod 3)

/-- The generator `c3Gen` satisfies `a ^ 3 = 1`. -/
theorem c3Gen_pow_three : c3Gen ^ 3 = 1 := by
  decide

/-- Every element of `CyclicThree` is `1`, `c3Gen`, or `c3Gen ^ 2`. -/
theorem c3_exhaustion (g : CyclicThree) : g = 1 ∨ g = c3Gen ∨ g = c3Gen ^ 2 := by
  obtain ⟨x, rfl⟩ : ∃ x : ZMod 3, Multiplicative.ofAdd x = g := ⟨Multiplicative.toAdd g, rfl⟩
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (by decide))

/-- Every element of `ℂ[C₃]` expands as `c₁ e + c₂ a + c₃ a²`. -/
theorem monoidAlgebra_c3_expansion (x : MonoidAlgebra ℂ CyclicThree) :
    x = x.coeff 1 • MonoidAlgebra.single (1 : CyclicThree) (1 : ℂ) +
        x.coeff c3Gen • MonoidAlgebra.single c3Gen (1 : ℂ) +
        x.coeff (c3Gen ^ 2) • MonoidAlgebra.single (c3Gen ^ 2) (1 : ℂ) := by
  ext g
  have h1 : (1 : CyclicThree) ≠ c3Gen := by decide
  have h2 : (1 : CyclicThree) ≠ c3Gen ^ 2 := by decide
  have h12 : c3Gen ≠ c3Gen ^ 2 := by decide
  rcases c3_exhaustion g with rfl | rfl | rfl <;>
    simp [MonoidAlgebra.coeff_single, h1, h2, h12, h1.symm, h2.symm, h12.symm]

/-- Uniqueness of coordinates in `ℂ[C₃]`: a linear combination
`c₁ e + c₂ a + c₃ a²` determines `(c₁, c₂, c₃)` uniquely. -/
theorem monoidAlgebra_c3_unique {c₁ c₂ c₃ d₁ d₂ d₃ : ℂ}
    (h : c₁ • MonoidAlgebra.single (1 : CyclicThree) (1 : ℂ) +
          c₂ • MonoidAlgebra.single c3Gen (1 : ℂ) +
          c₃ • MonoidAlgebra.single (c3Gen ^ 2) (1 : ℂ) =
        d₁ • MonoidAlgebra.single (1 : CyclicThree) (1 : ℂ) +
          d₂ • MonoidAlgebra.single c3Gen (1 : ℂ) +
          d₃ • MonoidAlgebra.single (c3Gen ^ 2) (1 : ℂ)) :
    c₁ = d₁ ∧ c₂ = d₂ ∧ c₃ = d₃ := by
  have h1 : (1 : CyclicThree) ≠ c3Gen := by decide
  have h2 : (1 : CyclicThree) ≠ c3Gen ^ 2 := by decide
  have h12 : c3Gen ≠ c3Gen ^ 2 := by decide
  have hc1 := congrArg (fun z : MonoidAlgebra ℂ CyclicThree ↦ z.coeff 1) h
  have hc2 := congrArg (fun z : MonoidAlgebra ℂ CyclicThree ↦ z.coeff c3Gen) h
  have hc3 := congrArg (fun z : MonoidAlgebra ℂ CyclicThree ↦ z.coeff (c3Gen ^ 2)) h
  refine ⟨?_, ?_, ?_⟩
  · simpa [MonoidAlgebra.coeff_single, h1, h2, h12, h1.symm, h2.symm, h12.symm] using hc1
  · simpa [MonoidAlgebra.coeff_single, h1, h2, h12, h1.symm, h2.symm, h12.symm] using hc2
  · simpa [MonoidAlgebra.coeff_single, h1, h2, h12, h1.symm, h2.symm, h12.symm] using hc3

/-- As a complex vector space, the group algebra `ℂ[C₃]` has dimension `3`. -/
theorem finrank_monoidAlgebra_c3 :
    Module.finrank ℂ (MonoidAlgebra ℂ CyclicThree) = 3 := by
  let instFintype : Fintype CyclicThree := Fintype.ofEquiv (ZMod 3) Multiplicative.ofAdd
  rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis CyclicThree ℂ),
    Fintype.card_congr Multiplicative.toAdd]
  decide

end GroupAlgebraPrelims

end Papers.arxiv_2107_11753
