module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P G Romeo, Arjun S N, "On category of Lie
   algebras", arXiv:2107.11753v1, https://arxiv.org/abs/2107.11753v1. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Plesken
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.Data.Fintype.Perm

import Mathlib.Tactic.FinCases

/-!
# Categories of Lie Algebras, Functor `T`, Fullness Erratum, and Non-Faithfulness

This module formalizes Section 4 (`CATEGORY OF LIE ALGEBRAS`, lines 280–425, excluding the
Heisenberg subgroup calculations in `HeisenbergExamples.lean`) of Romeo and Arjun
(`arXiv:2107.11753v1`):

* **Category of Lie algebras and subgroup category `L_{𝔽G}`** (`Example 5`):
  `TauCeti.LieAlgCat F` as the ambient category of `F`-Lie algebras, `GroupAlgebraLieObj F` (whose
  objects are groups `G`, representing `L_{𝔽G}`, and morphisms `GroupAlgebraLieHom` are
  group-hom-induced Lie algebra homomorphisms `f̄`), and `SubgroupLieAlgObj F G` for the
  subgroups `H_i ≤ G` (`Example 5`).
* **Categories of Plesken Lie algebras `C_{PLG}` and induced-morphism wide subcategory**:
  `PleskenLieObj F` (objects `G`, representing `L(G)`, morphisms all Lie algebra homomorphisms
  `L(G) →ₗ⁅F⁆ L(H)` as defined in Section 3 and Section 4) and its wide subcategory
  `PleskenInducedLieCat F` (morphisms restricted to `{f̂ | f : G →* H}`), together with the
  subgroup variants `SubgroupPleskenObj F G` and `SubgroupPleskenInducedLieCat F G`.
* **Theorem 1** (`groupAlgebraToPleskenFunctor` and `groupAlgebraToPleskenInducedFunctor`):
  A canonical functor `T` from the category of Lie algebras of group algebras to the category of
  Plesken Lie algebras sending `L_{𝔽G}` to `L(G)` and `f̄` to `f̂`. We also record the
  non-Lie-homomorphism counterexample for the elementwise projection `g ↦ g - g⁻¹` on `S₃`.
* **Corollary 1 (erratum counterexample and repaired statement)**:
  Over any nontrivial commutative ring `F`, `groupAlgebraToPleskenFunctor F` is **not** full
  (`not_full_groupAlgebraToPleskenFunctor`, plus the explicit multiplication-by-`2` counterexample
  on `L(C₃)` over `ℝ` and `ℂ`). Restricting `C_{PLG}` to the wide subcategory
  `PleskenInducedLieCat F` of group-hom-induced morphisms makes
  `groupAlgebraToPleskenInducedFunctor` **full**
  (`full_groupAlgebraToPleskenInducedFunctor`).
* **Example 8**:
  The Klein four-group `K₄ = Multiplicative (ZMod 2 × ZMod 2)` has `L(K₄) = ⊥`,
  so `T(𝟙) = 0 = T(f̄)` for the trivial endomorphism `f`, proving that `T` is **not**
  faithful (`not_faithful_groupAlgebraToPleskenFunctor`,
  `not_faithful_groupAlgebraToPleskenInducedFunctor`).

## Source correspondence

- `Category_of_Lie_algebras_24th_July.tex:281-285` (Category of Lie algebras, Ex 5):
  `GroupAlgebraLieObj`, `GroupAlgebraLieHom`, `instCategoryGroupAlgebraLieObj`,
  `groupAlgebraLieForget`, `instFaithfulGroupAlgebraLieForget`, `SubgroupLieAlgObj`,
  `SubgroupLieAlgHom`, `instCategorySubgroupLieAlgObj`, `PleskenLieObj`,
  `instCategoryPleskenLieObj`, `isInducedPleskenHom`, `PleskenInducedLieCat`,
  `SubgroupPleskenObj`, `instCategorySubgroupPleskenObj`, `isInducedSubgroupPleskenHom`,
  `SubgroupPleskenInducedLieCat`.
- `Category_of_Lie_algebras_24th_July.tex:333-390` (Theorem 1):
  `groupAlgebraToPleskenFunctor`, `groupAlgebraToPleskenFunctor_map_induced`,
  `groupAlgebraToPleskenInducedFunctor`, `subgroupPleskenFunctor`, `subgroupPleskenInducedFunctor`,
  `pleskenProj_not_lieHom_s3`, `symmPleskenProj_not_lieHom_s3`.
- `Category_of_Lie_algebras_24th_July.tex:391-411` (Corollary 1 + Erratum):
  `not_full_groupAlgebraToPleskenFunctor`, `plesken_c3_mul_two_not_in_image`,
  `full_groupAlgebraToPleskenInducedFunctor`, `full_subgroupPleskenInducedFunctor`.
- `Category_of_Lie_algebras_24th_July.tex:414-424` (Example 8):
  `KleinFourGroup`, `kleinFour_plesken_eq_bot`, `kleinFour_triv_ne_id`,
  `not_faithful_groupAlgebraToPleskenFunctor`, `not_faithful_groupAlgebraToPleskenInducedFunctor`.

## Formalization Notes

- Corollary 1 (`Category_of_Lie_algebras_24th_July.tex:391-411`) states that `T : L_{𝔽G} → C_{PLG}`
  is full, while Section 3 (`line 247`) and Section 4 (`line 312`) define morphisms of `C_{PLG}` to
  be arbitrary Plesken Lie algebra homomorphisms. We prove `not_full_groupAlgebraToPleskenFunctor`
  and `plesken_c3_mul_two_not_in_image` (counterexample on `C₃`), and formalize the repaired
  statement `full_groupAlgebraToPleskenInducedFunctor` on the wide subcategory
  `PleskenInducedLieCat F` matching the paper's proof.
-/

public section

namespace Papers.arxiv_2107_11753

open CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Categories of Group-Algebra Lie Algebras and Plesken Lie Algebras (Ex 5) -/

section Categories

universe u v

/-- Objects of the category of Lie algebras of group algebras over `F`, indexed by groups
`G : GrpCat.{v}` representing `L_{𝔽G}`. -/
structure GroupAlgebraLieObj (F : Type u) [CommRing F] where
  /-- The underlying group `G` indexing the Lie algebra `L_{𝔽G}`. -/
  group : GrpCat.{v}

/-- Morphisms in `GroupAlgebraLieObj F` are Lie algebra homomorphisms `MonoidAlgebra F G →ₗ⁅F⁆
MonoidAlgebra F H` induced by some group homomorphism `f : G →* H`. -/
@[ext]
structure GroupAlgebraLieHom {F : Type u} [CommRing F]
    (X Y : GroupAlgebraLieObj.{u, v} F) where
  /-- The underlying `F`-Lie algebra homomorphism `L_{𝔽G} →ₗ⁅F⁆ L_{𝔽H}`. -/
  hom : MonoidAlgebra F X.group →ₗ⁅F⁆ MonoidAlgebra F Y.group
  /-- Witness that `hom` arises as `f̄` for a group homomorphism `f : G →* H`. -/
  induced : ∃ f : X.group →* Y.group, hom = MonoidAlgebra.groupAlgebraLieHom F f

/-- Category structure on `GroupAlgebraLieObj.{u, v} F` (`L_{𝔽G}`). -/
noncomputable instance instCategoryGroupAlgebraLieObj (F : Type u) [CommRing F] :
    Category.{max u v} (GroupAlgebraLieObj.{u, v} F) where
  Hom := GroupAlgebraLieHom
  id X := ⟨LieHom.id, ⟨MonoidHom.id X.group, (MonoidAlgebra.groupAlgebraLieHom_id F X.group).symm⟩⟩
  comp {X Y Z} φ ψ :=
    ⟨ψ.hom.comp φ.hom, by
      rcases φ.induced with ⟨f, hf⟩
      rcases ψ.induced with ⟨g, hg⟩
      refine ⟨g.comp f, ?_⟩
      rw [hf, hg, MonoidAlgebra.groupAlgebraLieHom_comp]⟩
  id_comp φ := GroupAlgebraLieHom.ext (LieHom.comp_id φ.hom)
  comp_id φ := GroupAlgebraLieHom.ext (LieHom.id_comp φ.hom)
  assoc _ _ _ := GroupAlgebraLieHom.ext (LieHom.ext fun _ ↦ rfl)

/-- Forgetful functor from `GroupAlgebraLieObj F` to `TauCeti.LieAlgCat F`. -/
@[expose] noncomputable def groupAlgebraLieForget (F : Type u) [CommRing F] :
    GroupAlgebraLieObj.{u, v} F ⥤ TauCeti.LieAlgCat.{max u v} F where
  obj X := TauCeti.LieAlgCat.of F (MonoidAlgebra F X.group)
  map φ := TauCeti.LieAlgCat.ofHom φ.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `groupAlgebraLieForget F` is faithful: morphisms in `GroupAlgebraLieObj F` are determined by
their underlying Lie algebra homomorphisms. -/
instance instFaithfulGroupAlgebraLieForget (F : Type u) [CommRing F] :
    (groupAlgebraLieForget.{u, v} F).Faithful where
  map_injective h := GroupAlgebraLieHom.ext (congrArg TauCeti.LieAlgCat.Hom.hom h)

/-- Objects of the category of Lie algebras of group algebras of subgroups of a fixed group `G`
(**Example 5**). -/
structure SubgroupLieAlgObj (F : Type u) [CommRing F] (G : Type v) [Group G] where
  /-- The underlying subgroup `H ≤ G` indexing `L_{𝔽H}`. -/
  subgroup : Subgroup G

/-- Morphisms in `SubgroupLieAlgObj F G` are Lie algebra homomorphisms
`MonoidAlgebra F H₁ →ₗ⁅F⁆ MonoidAlgebra F H₂` induced by group homomorphisms `H₁ →* H₂`. -/
@[ext]
structure SubgroupLieAlgHom {F : Type u} [CommRing F] {G : Type v} [Group G]
    (X Y : SubgroupLieAlgObj.{u, v} F G) where
  /-- The underlying `F`-Lie algebra homomorphism `L_{𝔽H₁} →ₗ⁅F⁆ L_{𝔽H₂}`. -/
  hom : MonoidAlgebra F X.subgroup →ₗ⁅F⁆ MonoidAlgebra F Y.subgroup
  /-- Witness that `hom` arises as `f̄` for a group homomorphism `f : H₁ →* H₂`. -/
  induced : ∃ f : X.subgroup →* Y.subgroup, hom = MonoidAlgebra.groupAlgebraLieHom F f

/-- Category structure on `SubgroupLieAlgObj.{u, v} F G` (**Example 5**). -/
noncomputable instance instCategorySubgroupLieAlgObj (F : Type u) [CommRing F]
    (G : Type v) [Group G] :
    Category.{max u v} (SubgroupLieAlgObj.{u, v} F G) where
  Hom := SubgroupLieAlgHom
  id X := ⟨LieHom.id, ⟨MonoidHom.id X.subgroup,
    (MonoidAlgebra.groupAlgebraLieHom_id F X.subgroup).symm⟩⟩
  comp {X Y Z} φ ψ :=
    ⟨ψ.hom.comp φ.hom, by
      rcases φ.induced with ⟨f, hf⟩
      rcases ψ.induced with ⟨g, hg⟩
      refine ⟨g.comp f, ?_⟩
      rw [hf, hg, MonoidAlgebra.groupAlgebraLieHom_comp]⟩
  id_comp φ := SubgroupLieAlgHom.ext (LieHom.comp_id φ.hom)
  comp_id φ := SubgroupLieAlgHom.ext (LieHom.id_comp φ.hom)
  assoc _ _ _ := SubgroupLieAlgHom.ext (LieHom.ext fun _ ↦ rfl)

/-- Objects of the category `C_{PLG}` of Plesken Lie algebras over `F`, indexed by `G : GrpCat`. -/
structure PleskenLieObj (F : Type u) [CommRing F] where
  /-- The underlying group `G` indexing `L(G)`. -/
  group : GrpCat.{v}

/-- Category `C_{PLG}` whose objects are `L(G)` and whose morphisms are all Plesken Lie algebra
homomorphisms `L(G) →ₗ⁅F⁆ L(H)` (matching Sections 3 and 4). -/
noncomputable instance instCategoryPleskenLieObj (F : Type u) [CommRing F] :
    Category.{max u v} (PleskenLieObj.{u, v} F) where
  Hom X Y := MonoidAlgebra.pleskenLieAlgebra F X.group →ₗ⁅F⁆
    MonoidAlgebra.pleskenLieAlgebra F Y.group
  id _ := LieHom.id
  comp φ ψ := ψ.comp φ
  id_comp φ := LieHom.comp_id φ
  comp_id φ := LieHom.id_comp φ
  assoc _ _ _ := LieHom.ext fun _ ↦ rfl

/-- Morphism property selecting the group-homomorphism-induced Plesken Lie algebra homomorphisms
`f̂ : L(G) →ₗ⁅F⁆ L(H)` inside `PleskenLieObj.{u, v} F`. -/
@[expose] def isInducedPleskenHom (F : Type u) [CommRing F] :
    MorphismProperty (PleskenLieObj.{u, v} F) :=
  fun X Y φ ↦ ∃ f : X.group →* Y.group, φ = MonoidAlgebra.pleskenLieHom F f

instance instIsMultiplicativeIsInducedPleskenHom (F : Type u) [CommRing F] :
    (isInducedPleskenHom.{u, v} F).IsMultiplicative where
  id_mem X := ⟨MonoidHom.id X.group, (MonoidAlgebra.pleskenLieHom_id F X.group).symm⟩
  comp_mem φ ψ hφ hψ := by
    rcases hφ with ⟨f, rfl⟩
    rcases hψ with ⟨g, rfl⟩
    exact ⟨g.comp f, (MonoidAlgebra.pleskenLieHom_comp F g f).symm⟩

/-- Wide subcategory `C_{PLG}^{grp}` of `PleskenLieObj F` whose morphisms are restricted to
group-hom-induced Plesken Lie homomorphisms `{f̂ | f : G →* H}`. -/
abbrev PleskenInducedLieCat (F : Type u) [CommRing F] :=
  WideSubcategory (isInducedPleskenHom.{u, v} F)

/-- Objects of the subgroup Plesken category for a fixed group `G` (**Example 7**). -/
structure SubgroupPleskenObj (F : Type u) [CommRing F] (G : Type v) [Group G] where
  /-- The underlying subgroup `H ≤ G` indexing `L(H)`. -/
  subgroup : Subgroup G

/-- Category of Plesken Lie algebras of subgroups of `G` with all Lie algebra homomorphisms. -/
noncomputable instance instCategorySubgroupPleskenObj (F : Type u) [CommRing F]
    (G : Type v) [Group G] :
    Category.{max u v} (SubgroupPleskenObj.{u, v} F G) where
  Hom X Y := MonoidAlgebra.pleskenLieAlgebra F X.subgroup →ₗ⁅F⁆
    MonoidAlgebra.pleskenLieAlgebra F Y.subgroup
  id _ := LieHom.id
  comp φ ψ := ψ.comp φ
  id_comp φ := LieHom.comp_id φ
  comp_id φ := LieHom.id_comp φ
  assoc _ _ _ := LieHom.ext fun _ ↦ rfl

/-- Morphism property selecting group-homomorphism-induced morphisms in `SubgroupPleskenObj F G`
(**Example 7**). -/
@[expose] def isInducedSubgroupPleskenHom (F : Type u) [CommRing F] (G : Type v) [Group G] :
    MorphismProperty (SubgroupPleskenObj.{u, v} F G) :=
  fun X Y φ ↦ ∃ f : X.subgroup →* Y.subgroup, φ = MonoidAlgebra.pleskenLieHom F f

instance instIsMultiplicativeIsInducedSubgroupPleskenHom (F : Type u) [CommRing F]
    (G : Type v) [Group G] : (isInducedSubgroupPleskenHom.{u, v} F G).IsMultiplicative where
  id_mem X := ⟨MonoidHom.id X.subgroup, (MonoidAlgebra.pleskenLieHom_id F X.subgroup).symm⟩
  comp_mem φ ψ hφ hψ := by
    rcases hφ with ⟨f, rfl⟩
    rcases hψ with ⟨g, rfl⟩
    exact ⟨g.comp f, (MonoidAlgebra.pleskenLieHom_comp F g f).symm⟩

/-- Wide subcategory of `SubgroupPleskenObj F G` with group-hom-induced morphisms (**Example 7**).
-/
abbrev SubgroupPleskenInducedLieCat (F : Type u) [CommRing F] (G : Type v) [Group G] :=
  WideSubcategory (isInducedSubgroupPleskenHom.{u, v} F G)

end Categories

/-! ### Theorem 1: Functor `T` from Group-Algebra Lie Algebras to Plesken Lie Algebras -/

section TheoremOne

universe u v

/-- Restriction of a group-homomorphism-induced Lie homomorphism `L_{𝔽G} →ₗ⁅F⁆ L_{𝔽H}` to the
Plesken Lie subalgebras `L(G) →ₗ⁅F⁆ L(H)`. -/
@[expose] noncomputable def restrictInducedLieHom {F : Type u} [CommRing F]
    {G H : Type*} [Group G] [Group H]
    (φ : MonoidAlgebra F G →ₗ⁅F⁆ MonoidAlgebra F H)
    (hφ : ∃ f : G →* H, φ = MonoidAlgebra.groupAlgebraLieHom F f) :
    MonoidAlgebra.pleskenLieAlgebra F G →ₗ⁅F⁆ MonoidAlgebra.pleskenLieAlgebra F H where
  toFun x := ⟨φ x.1, by
    rcases hφ with ⟨f, rfl⟩
    have hm : MonoidAlgebra.groupAlgebraLieHom F f x.1 ∈
        (MonoidAlgebra.pleskenLieAlgebra F G).map (MonoidAlgebra.groupAlgebraLieHom F f) :=
      ⟨x.1, x.2, rfl⟩
    exact MonoidAlgebra.map_pleskenLieAlgebra_le F f hm⟩
  map_add' x y := Subtype.ext (map_add φ x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul φ r x.1)
  map_lie' {x y} := Subtype.ext (LieHom.map_lie φ x.1 y.1)

/-- **Theorem 1**: Functor `T : L_{𝔽G} ⥤ C_{PLG}` sending `L_{𝔽G}` to `L(G)` and `f̄` to `f̂`. -/
@[expose] noncomputable def groupAlgebraToPleskenFunctor (F : Type u) [CommRing F] :
    GroupAlgebraLieObj.{u, v} F ⥤ PleskenLieObj.{u, v} F where
  obj X := ⟨X.group⟩
  map φ := restrictInducedLieHom φ.hom φ.induced
  map_id _ := LieHom.ext fun _ ↦ Subtype.ext rfl
  map_comp _ _ := LieHom.ext fun _ ↦ Subtype.ext rfl

/-- On a morphism induced by `f : G →* H`, `groupAlgebraToPleskenFunctor` evaluates to `f̂`. -/
@[simp] theorem groupAlgebraToPleskenFunctor_map_induced {F : Type u} [CommRing F]
    {X Y : GroupAlgebraLieObj.{u, v} F} (f : X.group →* Y.group) :
    (groupAlgebraToPleskenFunctor F).map ⟨MonoidAlgebra.groupAlgebraLieHom F f, ⟨f, rfl⟩⟩ =
      MonoidAlgebra.pleskenLieHom F f := by
  dsimp only [groupAlgebraToPleskenFunctor]
  apply LieHom.ext
  intro x
  apply Subtype.ext
  change MonoidAlgebra.groupAlgebraLieHom F f x.1 =
    (MonoidAlgebra.pleskenLieHom F f x : MonoidAlgebra F Y.group)
  rw [MonoidAlgebra.pleskenLieHom_def]

/-- Factoring `T` into the induced-morphism wide subcategory `PleskenInducedLieCat F`. -/
@[expose] noncomputable def groupAlgebraToPleskenInducedFunctor (F : Type u) [CommRing F] :
    GroupAlgebraLieObj.{u, v} F ⥤ PleskenInducedLieCat.{u, v} F where
  obj X := ⟨⟨X.group⟩⟩
  map {X Y} φ := ⟨(groupAlgebraToPleskenFunctor F).map φ, by
    rcases φ.induced with ⟨f, hf⟩
    refine ⟨f, ?_⟩
    dsimp only [groupAlgebraToPleskenFunctor]
    apply LieHom.ext
    intro x
    apply Subtype.ext
    change φ.hom x.1 = (MonoidAlgebra.pleskenLieHom F f x : MonoidAlgebra F Y.group)
    rw [hf, MonoidAlgebra.pleskenLieHom_def]⟩
  map_id _ := WideSubcategory.hom_ext _ (LieHom.ext fun _ ↦ Subtype.ext rfl)
  map_comp _ _ := WideSubcategory.hom_ext _ (LieHom.ext fun _ ↦ Subtype.ext rfl)

/-- **Theorem 1 (subgroup version)**: Functor from `SubgroupLieAlgObj F G` to
`SubgroupPleskenObj F G`. -/
@[expose] noncomputable def subgroupPleskenFunctor (F : Type u) [CommRing F]
    (G : Type v) [Group G] :
    SubgroupLieAlgObj.{u, v} F G ⥤ SubgroupPleskenObj.{u, v} F G where
  obj X := ⟨X.subgroup⟩
  map φ := restrictInducedLieHom φ.hom φ.induced
  map_id _ := LieHom.ext fun _ ↦ Subtype.ext rfl
  map_comp _ _ := LieHom.ext fun _ ↦ Subtype.ext rfl

/-- Factoring the subgroup functor into `SubgroupPleskenInducedLieCat F G`. -/
@[expose] noncomputable def subgroupPleskenInducedFunctor (F : Type u) [CommRing F]
    (G : Type v) [Group G] :
    SubgroupLieAlgObj.{u, v} F G ⥤ SubgroupPleskenInducedLieCat.{u, v} F G where
  obj X := ⟨⟨X.subgroup⟩⟩
  map {X Y} φ := ⟨(subgroupPleskenFunctor F G).map φ, by
    rcases φ.induced with ⟨f, hf⟩
    refine ⟨f, ?_⟩
    dsimp only [subgroupPleskenFunctor]
    apply LieHom.ext
    intro x
    apply Subtype.ext
    change φ.hom x.1 = (MonoidAlgebra.pleskenLieHom F f x : MonoidAlgebra F Y.subgroup)
    rw [hf, MonoidAlgebra.pleskenLieHom_def]⟩
  map_id _ := WideSubcategory.hom_ext _ (LieHom.ext fun _ ↦ Subtype.ext rfl)
  map_comp _ _ := WideSubcategory.hom_ext _ (LieHom.ext fun _ ↦ Subtype.ext rfl)

/-- While `MonoidAlgebra.pleskenProj ℂ (Equiv.Perm (Fin 3))` is a surjective linear map onto
`L(S₃)` (`pleskenProj_surjective`) that is natural for group homomorphisms, the elementwise
projection `g ↦ g - g⁻¹` does not preserve the Lie bracket: on the transpositions `(0 1)` and
`(0 2)`, `π(σ) = 0 = π(τ)` whereas `π([σ, τ]) ≠ 0`. -/
theorem pleskenProj_not_lieHom_s3 :
    ∃ σ τ : Equiv.Perm (Fin 3),
      (MonoidAlgebra.pleskenProj ℂ (Equiv.Perm (Fin 3))
          ⁅MonoidAlgebra.single σ (1 : ℂ), MonoidAlgebra.single τ (1 : ℂ)⁆ :
          MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) ≠
        ⁅(MonoidAlgebra.pleskenProj ℂ (Equiv.Perm (Fin 3))
            (MonoidAlgebra.single σ (1 : ℂ)) :
            MonoidAlgebra ℂ (Equiv.Perm (Fin 3))),
          (MonoidAlgebra.pleskenProj ℂ (Equiv.Perm (Fin 3))
            (MonoidAlgebra.single τ (1 : ℂ)) :
            MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))⁆ := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  refine ⟨σ, τ, ?_⟩
  have hσ : σ * σ = 1 := by decide
  have hτ : τ * τ = 1 := by decide
  have hσ0 : MonoidAlgebra.pleskenGen ℂ (Equiv.Perm (Fin 3)) σ = 0 :=
    MonoidAlgebra.pleskenGen_eq_zero_of_mul_self_eq_one hσ
  have hτ0 : MonoidAlgebra.pleskenGen ℂ (Equiv.Perm (Fin 3)) τ = 0 :=
    MonoidAlgebra.pleskenGen_eq_zero_of_mul_self_eq_one hτ
  have hrhs :
      ⁅(MonoidAlgebra.pleskenProj ℂ (Equiv.Perm (Fin 3))
          (MonoidAlgebra.single σ (1 : ℂ)) : MonoidAlgebra ℂ (Equiv.Perm (Fin 3))),
        (MonoidAlgebra.pleskenProj ℂ (Equiv.Perm (Fin 3))
          (MonoidAlgebra.single τ (1 : ℂ)) : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))⁆ = 0 := by
    simp [hσ0, hτ0]
  rw [hrhs]
  rw [LieRing.of_associative_ring_bracket, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, one_mul, map_sub, Submodule.coe_sub,
    MonoidAlgebra.pleskenProj_single, MonoidAlgebra.pleskenProj_single, one_smul, one_smul]
  intro hzero
  have hc := congrArg (fun x : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) ↦ x.coeff (σ * τ)) hzero
  have h1 : τ⁻¹ * σ⁻¹ ≠ σ * τ := by decide
  have h2 : τ * σ ≠ σ * τ := by decide
  have h3 : σ⁻¹ * τ⁻¹ = σ * τ := by decide
  simp [h1, h2, h3] at hc

/-- The paired projection `x ↦ ∑ g, (x.coeff g - x.coeff g⁻¹) • ĝ` on `ℂ[S₃]` equals
`2 • pleskenProj x` and likewise fails to preserve the Lie bracket on the transpositions `(0 1)`
and `(0 2)`. -/
theorem symmPleskenProj_not_lieHom_s3 :
    let π : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) →
        MonoidAlgebra.pleskenLieAlgebra ℂ (Equiv.Perm (Fin 3)) :=
      fun x ↦ ∑ g : Equiv.Perm (Fin 3), (x.coeff g - x.coeff g⁻¹) •
        ⟨MonoidAlgebra.pleskenGen ℂ (Equiv.Perm (Fin 3)) g,
          MonoidAlgebra.pleskenGen_mem_pleskenLieAlgebra g⟩
    ∃ σ τ : Equiv.Perm (Fin 3),
      (π ⁅MonoidAlgebra.single σ (1 : ℂ), MonoidAlgebra.single τ (1 : ℂ)⁆ :
          MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) ≠
        ⁅(π (MonoidAlgebra.single σ (1 : ℂ)) : MonoidAlgebra ℂ (Equiv.Perm (Fin 3))),
          (π (MonoidAlgebra.single τ (1 : ℂ)) : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))⁆ := by
  intro π
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  refine ⟨σ, τ, ?_⟩
  have hπ : ∀ x : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)),
      (π x : MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) =
        (2 : ℂ) • (MonoidAlgebra.pleskenProj ℂ (Equiv.Perm (Fin 3)) x :
          MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) := by
    intro x
    have hsum : (π x : MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) =
        ∑ g : Equiv.Perm (Fin 3),
          (x.coeff g - x.coeff g⁻¹) • MonoidAlgebra.pleskenGen ℂ (Equiv.Perm (Fin 3)) g := by
      change (LieSubalgebra.incl _ (π x)) = _
      simp [π, map_sum]
    have hproj : (MonoidAlgebra.pleskenProj ℂ (Equiv.Perm (Fin 3)) x :
          MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) =
        ∑ g : Equiv.Perm (Fin 3),
          x.coeff g • MonoidAlgebra.pleskenGen ℂ (Equiv.Perm (Fin 3)) g := by
      rw [MonoidAlgebra.pleskenProj_apply, Finsupp.sum_fintype x.coeff
        (fun g a ↦ a • MonoidAlgebra.pleskenGen ℂ (Equiv.Perm (Fin 3)) g)
        fun _ ↦ zero_smul ℂ _]
    rw [hsum, hproj]
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    have hinv : (∑ g : Equiv.Perm (Fin 3),
          x.coeff g⁻¹ • MonoidAlgebra.pleskenGen ℂ (Equiv.Perm (Fin 3)) g) =
        -∑ g : Equiv.Perm (Fin 3),
          x.coeff g • MonoidAlgebra.pleskenGen ℂ (Equiv.Perm (Fin 3)) g := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin 3))) _ _ fun g ↦ ?_
      simp [MonoidAlgebra.pleskenGen_inv]
    rw [hinv, sub_neg_eq_add, ← two_smul ℂ]
  have hσ0 : (π (MonoidAlgebra.single σ (1 : ℂ)) : MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) = 0 := by
    rw [hπ, MonoidAlgebra.pleskenProj_single, SetLike.val_smul, one_smul]
    change (2 : ℂ) • MonoidAlgebra.pleskenGen ℂ (Equiv.Perm (Fin 3)) σ = 0
    rw [MonoidAlgebra.pleskenGen_eq_zero_of_mul_self_eq_one (by decide : σ * σ = 1), smul_zero]
  have hτ0 : (π (MonoidAlgebra.single τ (1 : ℂ)) : MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) = 0 := by
    rw [hπ, MonoidAlgebra.pleskenProj_single, SetLike.val_smul, one_smul]
    change (2 : ℂ) • MonoidAlgebra.pleskenGen ℂ (Equiv.Perm (Fin 3)) τ = 0
    rw [MonoidAlgebra.pleskenGen_eq_zero_of_mul_self_eq_one (by decide : τ * τ = 1), smul_zero]
  rw [hσ0, hτ0, zero_lie, hπ, LieRing.of_associative_ring_bracket, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, one_mul, map_sub, Submodule.coe_sub,
    MonoidAlgebra.pleskenProj_single, MonoidAlgebra.pleskenProj_single, one_smul, one_smul]
  intro hzero
  have hc := congrArg (fun x : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) ↦ x.coeff (σ * τ)) hzero
  have h1 : τ⁻¹ * σ⁻¹ ≠ σ * τ := by decide
  have h2 : τ * σ ≠ σ * τ := by decide
  have h3 : σ⁻¹ * τ⁻¹ = σ * τ := by decide
  simp [MonoidAlgebra.coeff_smul, h1, h2, h3] at hc

end TheoremOne

/-! ### Corollary 1: Erratum Counterexample and Repaired Fullness Statement -/

section CorollaryOne

universe u v

private theorem c3_to_c5_triv (f : Multiplicative (ZMod 3) →* Multiplicative (ZMod 5))
    (x : Multiplicative (ZMod 3)) : f x = 1 := by
  have h3 : f x ^ 3 = 1 := by
    rw [← map_pow]
    have hx3 : x ^ 3 = 1 := by
      obtain ⟨a, rfl⟩ : ∃ a : ZMod 3, Multiplicative.ofAdd a = x := ⟨Multiplicative.toAdd x, rfl⟩
      fin_cases a <;> decide
    rw [hx3, map_one]
  have h5 : f x ^ 5 = 1 := by
    obtain ⟨b, hb⟩ : ∃ b : ZMod 5, Multiplicative.ofAdd b = f x :=
      ⟨Multiplicative.toAdd (f x), rfl⟩
    rw [← hb]
    fin_cases b <;> decide
  have h6 : f x ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, h3, one_pow]
  rw [pow_succ', h5, mul_one] at h6
  exact h6

private noncomputable def pleskenC3ToC5Hom (F : Type u) [CommRing F] :
    MonoidAlgebra.pleskenLieAlgebra F (ULift.{v} (Multiplicative (ZMod 3))) →ₗ⁅F⁆
      MonoidAlgebra.pleskenLieAlgebra F (ULift.{v} (Multiplicative (ZMod 5))) :=
  let b : ULift.{v} (Multiplicative (ZMod 5)) := ULift.up (Multiplicative.ofAdd (1 : ZMod 5))
  let a : ULift.{v} (Multiplicative (ZMod 3)) := ULift.up (Multiplicative.ofAdd (1 : ZMod 3))
  have : IsLieAbelian (MonoidAlgebra.pleskenLieAlgebra F (ULift.{v} (Multiplicative (ZMod 3)))) :=
    MonoidAlgebra.isLieAbelian_pleskenLieAlgebra_of_isMulCommutative
  have : IsLieAbelian (MonoidAlgebra.pleskenLieAlgebra F (ULift.{v} (Multiplicative (ZMod 5)))) :=
    MonoidAlgebra.isLieAbelian_pleskenLieAlgebra_of_isMulCommutative
  { toFun := fun x ↦
      ((x : MonoidAlgebra F (ULift.{v} (Multiplicative (ZMod 3)))).coeff a) •
        ⟨MonoidAlgebra.pleskenGen F (ULift.{v} (Multiplicative (ZMod 5))) b,
          MonoidAlgebra.pleskenGen_mem_pleskenLieAlgebra b⟩
    map_add' := fun x y ↦ by simp [MonoidAlgebra.coeff_add, add_smul]
    map_smul' := fun r x ↦ by simp [MonoidAlgebra.coeff_smul, mul_smul]
    map_lie' := fun {x y} ↦ by
      rw [trivial_lie_zero _ _ x y]
      have h0 : ((0 : MonoidAlgebra.pleskenLieAlgebra F
            (ULift.{v} (Multiplicative (ZMod 3)))) :
            MonoidAlgebra F (ULift.{v} (Multiplicative (ZMod 3)))).coeff a = 0 := by
        simp
      rw [h0, zero_smul]
      exact (trivial_lie_zero _ _ _ _).symm }

/-- **Corollary 1 erratum counterexample (general)**: Over any nontrivial commutative ring `F`,
when morphisms of `C_{PLG}` are all Plesken Lie algebra homomorphisms, the functor
`groupAlgebraToPleskenFunctor.{u, v} F` is **not** full. -/
theorem not_full_groupAlgebraToPleskenFunctor (F : Type u) [CommRing F] [Nontrivial F] :
    ¬ (groupAlgebraToPleskenFunctor.{u, v} F).Full := by
  intro hfull
  let X : GroupAlgebraLieObj.{u, v} F := ⟨GrpCat.of (ULift.{v} (Multiplicative (ZMod 3)))⟩
  let Y : GroupAlgebraLieObj.{u, v} F := ⟨GrpCat.of (ULift.{v} (Multiplicative (ZMod 5)))⟩
  let ψ : (groupAlgebraToPleskenFunctor.{u, v} F).obj X ⟶
      (groupAlgebraToPleskenFunctor.{u, v} F).obj Y :=
    pleskenC3ToC5Hom F
  obtain ⟨φ, hφ⟩ := hfull.map_surjective ψ
  dsimp only [groupAlgebraToPleskenFunctor] at hφ
  rcases φ.induced with ⟨f, hf⟩
  have htriv : ∀ x : ULift.{v} (Multiplicative (ZMod 3)), f x = ULift.up 1 := by
    intro ⟨x⟩
    let f' : Multiplicative (ZMod 3) →* Multiplicative (ZMod 5) :=
      { toFun := fun t ↦ (f (ULift.up t)).down
        map_one' := congrArg ULift.down (f.map_one)
        map_mul' := fun t₁ t₂ ↦ congrArg ULift.down (f.map_mul (ULift.up t₁) (ULift.up t₂)) }
    exact congrArg ULift.up (c3_to_c5_triv f' x)
  let a : ULift.{v} (Multiplicative (ZMod 3)) := ULift.up (Multiplicative.ofAdd (1 : ZMod 3))
  let b : ULift.{v} (Multiplicative (ZMod 5)) := ULift.up (Multiplicative.ofAdd (1 : ZMod 5))
  let genA : MonoidAlgebra.pleskenLieAlgebra F (ULift.{v} (Multiplicative (ZMod 3))) :=
    ⟨MonoidAlgebra.pleskenGen F _ a, MonoidAlgebra.pleskenGen_mem_pleskenLieAlgebra a⟩
  have hval := congrArg (fun θ :
      MonoidAlgebra.pleskenLieAlgebra F (ULift.{v} (Multiplicative (ZMod 3))) →ₗ⁅F⁆
        MonoidAlgebra.pleskenLieAlgebra F (ULift.{v} (Multiplicative (ZMod 5))) ↦
      (θ genA).1) hφ
  have hlhs : ((restrictInducedLieHom φ.hom φ.induced) genA).1 = 0 := by
    change φ.hom genA.1 = 0
    rw [hf, show genA.1 = MonoidAlgebra.pleskenGen F _ a from rfl,
      MonoidAlgebra.groupAlgebraLieHom_pleskenGen, htriv a,
      show (ULift.up (1 : Multiplicative (ZMod 5)) :
        ULift.{v} (Multiplicative (ZMod 5))) = 1 from rfl,
      MonoidAlgebra.pleskenGen_one]
  have hrhs : (pleskenC3ToC5Hom F genA).1 =
      MonoidAlgebra.pleskenGen F (ULift.{v} (Multiplicative (ZMod 5))) b := by
    change (genA.1.coeff a) •
        MonoidAlgebra.pleskenGen F (ULift.{v} (Multiplicative (ZMod 5))) b = _
    have ha_ne : a⁻¹ ≠ a := by
      intro heq
      have h' := congrArg ULift.down heq
      revert h'
      decide
    have hc : genA.1.coeff a = 1 := by
      classical
      change (MonoidAlgebra.pleskenGen F _ a).coeff a = 1
      rw [MonoidAlgebra.coeff_pleskenGen, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn),
        ite_eq_right_iff.mpr (fun hn ↦ absurd hn ha_ne), sub_zero]
    rw [hc, one_smul]
  rw [hlhs, hrhs] at hval
  have hb_ne : b⁻¹ ≠ b := by
    intro heq
    have h' := congrArg ULift.down heq
    revert h'
    decide
  have hbz : MonoidAlgebra.pleskenGen F (ULift.{v} (Multiplicative (ZMod 5))) b ≠ 0 := by
    rw [ne_eq, MonoidAlgebra.pleskenGen_eq_zero_iff]
    exact hb_ne
  exact hbz hval.symm

/-- **Corollary 1 erratum counterexample (explicit `2 • id` on `L(C₃)`)**: Whenever `(2 : F)` is
distinct from `0`, `1`, and `-1` (in particular for `F = ℝ` or `ℂ`), doubling `x ↦ 2 • x` is a
Plesken Lie algebra endomorphism of `L(C₃)` that does not lie in the image of
`groupAlgebraToPleskenFunctor F`. -/
theorem plesken_c3_mul_two_not_in_image {F : Type u} [CommRing F]
    (h20 : (2 : F) ≠ 0) (h21 : (2 : F) ≠ 1) (h2n1 : (2 : F) ≠ -1) :
    ∃ ψ : (groupAlgebraToPleskenFunctor.{u, v} F).obj
          ⟨GrpCat.of (ULift.{v} (Multiplicative (ZMod 3)))⟩ ⟶
        (groupAlgebraToPleskenFunctor.{u, v} F).obj
          ⟨GrpCat.of (ULift.{v} (Multiplicative (ZMod 3)))⟩,
      ∀ φ : (⟨GrpCat.of (ULift.{v} (Multiplicative (ZMod 3)))⟩ :
            GroupAlgebraLieObj.{u, v} F) ⟶
          ⟨GrpCat.of (ULift.{v} (Multiplicative (ZMod 3)))⟩,
        (groupAlgebraToPleskenFunctor.{u, v} F).map φ ≠ ψ := by
  let C3 := ULift.{v} (Multiplicative (ZMod 3))
  let X : GroupAlgebraLieObj.{u, v} F := ⟨GrpCat.of C3⟩
  have : IsLieAbelian (MonoidAlgebra.pleskenLieAlgebra F C3) :=
    MonoidAlgebra.isLieAbelian_pleskenLieAlgebra_of_isMulCommutative
  let ψ0 : MonoidAlgebra.pleskenLieAlgebra F C3 →ₗ⁅F⁆ MonoidAlgebra.pleskenLieAlgebra F C3 :=
    { toFun := fun x ↦ (2 : F) • x
      map_add' := fun x y ↦ smul_add (2 : F) x y
      map_smul' := fun r x ↦ smul_comm (2 : F) r x
      map_lie' := fun {x y} ↦ by
        rw [trivial_lie_zero _ _ x y, smul_zero, trivial_lie_zero] }
  let ψ : (groupAlgebraToPleskenFunctor.{u, v} F).obj X ⟶
      (groupAlgebraToPleskenFunctor.{u, v} F).obj X := ψ0
  refine ⟨ψ, fun φ hφ ↦ ?_⟩
  dsimp only [groupAlgebraToPleskenFunctor] at hφ
  rcases φ.induced with ⟨f, hf⟩
  let a : C3 := ULift.up (Multiplicative.ofAdd (1 : ZMod 3))
  let genA : MonoidAlgebra.pleskenLieAlgebra F C3 :=
    ⟨MonoidAlgebra.pleskenGen F C3 a, MonoidAlgebra.pleskenGen_mem_pleskenLieAlgebra a⟩
  have hval := congrArg (fun θ :
      MonoidAlgebra.pleskenLieAlgebra F C3 →ₗ⁅F⁆ MonoidAlgebra.pleskenLieAlgebra F C3 ↦
    ((θ genA : MonoidAlgebra.pleskenLieAlgebra F C3) : MonoidAlgebra F C3).coeff a) hφ
  have hlhs :
      (((restrictInducedLieHom φ.hom φ.induced) genA :
          MonoidAlgebra.pleskenLieAlgebra F C3) : MonoidAlgebra F C3) =
        MonoidAlgebra.pleskenGen F C3 (f a) := by
    change φ.hom genA.1 = _
    rw [hf, show genA.1 = MonoidAlgebra.pleskenGen F C3 a from rfl,
      MonoidAlgebra.groupAlgebraLieHom_pleskenGen]
  have ha_ne : a⁻¹ ≠ a := by
    intro heq
    have h' := congrArg ULift.down heq
    revert h'
    decide
  have hca : (MonoidAlgebra.pleskenGen F C3 a).coeff a = 1 := by
    classical
    rw [MonoidAlgebra.coeff_pleskenGen, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn),
      ite_eq_right_iff.mpr (fun hn ↦ absurd hn ha_ne), sub_zero]
  have hrhs :
      (((ψ0 genA : MonoidAlgebra.pleskenLieAlgebra F C3) : MonoidAlgebra F C3)).coeff a = 2 := by
    change (2 : F) * (MonoidAlgebra.pleskenGen F C3 a).coeff a = 2
    rw [hca, mul_one]
  rw [hlhs, hrhs] at hval
  have hfa : f a = 1 ∨ f a = a ∨ f a = a⁻¹ := by
    obtain ⟨z, hz⟩ : ∃ z : ZMod 3, ULift.up (Multiplicative.ofAdd z) = f a :=
      ⟨Multiplicative.toAdd (f a).down, rfl⟩
    rw [← hz]
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (by apply congrArg ULift.up; decide))
  rcases hfa with h0 | h1 | h2
  · rw [h0, MonoidAlgebra.pleskenGen_one, MonoidAlgebra.coeff_zero] at hval
    exact h20 hval.symm
  · rw [h1, hca] at hval
    exact h21 hval.symm
  · rw [h2, MonoidAlgebra.pleskenGen_inv] at hval
    have hneg : -(MonoidAlgebra.pleskenGen F C3 a).coeff a = 2 := by
      simpa [MonoidAlgebra.coeff_neg] using hval
    rw [hca] at hneg
    exact h2n1 hneg.symm

/-- **Repaired Corollary 1**: When `C_{PLG}` is restricted to the wide subcategory
`PleskenInducedLieCat F` of group-hom-induced Plesken Lie algebra homomorphisms (matching
Example 7 and the paper's proof), `groupAlgebraToPleskenInducedFunctor F` **is** full. -/
instance full_groupAlgebraToPleskenInducedFunctor (F : Type u) [CommRing F] :
    (groupAlgebraToPleskenInducedFunctor.{u, v} F).Full where
  map_surjective {X Y} ψ := by
    dsimp only [groupAlgebraToPleskenInducedFunctor] at ψ
    rcases ψ.property with ⟨f, hf⟩
    refine ⟨⟨MonoidAlgebra.groupAlgebraLieHom F f, ⟨f, rfl⟩⟩, ?_⟩
    apply WideSubcategory.hom_ext _
    dsimp only [groupAlgebraToPleskenInducedFunctor, groupAlgebraToPleskenFunctor]
    rw [hf]
    apply LieHom.ext
    intro x
    apply Subtype.ext
    change MonoidAlgebra.groupAlgebraLieHom F f x.1 =
      (MonoidAlgebra.pleskenLieHom F f x : MonoidAlgebra F Y.group)
    rw [MonoidAlgebra.pleskenLieHom_def]

/-- **Repaired Corollary 1 (subgroup version)**: `subgroupPleskenInducedFunctor F G` is full. -/
instance full_subgroupPleskenInducedFunctor (F : Type u) [CommRing F] (G : Type v) [Group G] :
    (subgroupPleskenInducedFunctor.{u, v} F G).Full where
  map_surjective {X Y} ψ := by
    dsimp only [subgroupPleskenInducedFunctor] at ψ
    rcases ψ.property with ⟨f, hf⟩
    refine ⟨⟨MonoidAlgebra.groupAlgebraLieHom F f, ⟨f, rfl⟩⟩, ?_⟩
    apply WideSubcategory.hom_ext _
    dsimp only [subgroupPleskenInducedFunctor, subgroupPleskenFunctor]
    rw [hf]
    apply LieHom.ext
    intro x
    apply Subtype.ext
    change MonoidAlgebra.groupAlgebraLieHom F f x.1 =
      (MonoidAlgebra.pleskenLieHom F f x : MonoidAlgebra F Y.subgroup)
    rw [MonoidAlgebra.pleskenLieHom_def]

end CorollaryOne

/-! ### Example 8: Non-Faithfulness of `T` Witnessed by the Klein Four-Group `K₄` -/

section ExampleEight

universe u v

/-- The Klein four-group `K₄ = {e, a, b, c}` realized as `Multiplicative (ZMod 2 × ZMod 2)`. -/
abbrev KleinFourGroup : Type := Multiplicative (ZMod 2 × ZMod 2)

/-- Every element of `K₄` is self-inverse, so the Plesken Lie algebra `L(K₄)` is `{0}`. -/
theorem kleinFour_plesken_eq_bot (F : Type u) [CommRing F] :
    MonoidAlgebra.pleskenLieAlgebra F (ULift.{v} KleinFourGroup) = ⊥ := by
  refine MonoidAlgebra.pleskenLieAlgebra_eq_bot_of_inv_eq_self fun ⟨g⟩ ↦ ?_
  exact congrArg ULift.up (IsKleinFour.inv_eq_self g)

/-- On `L_{𝔽K₄}`, the identity homomorphism `1_{L_{𝔽K₄}}` and the trivial-group-homomorphism lift
`f̄` are distinct whenever `F` is nontrivial. -/
theorem kleinFour_triv_ne_id (F : Type u) [CommRing F] [Nontrivial F] :
    (⟨MonoidAlgebra.groupAlgebraLieHom F (1 : ULift.{v} KleinFourGroup →*
          ULift.{v} KleinFourGroup),
        ⟨1, rfl⟩⟩ :
        (⟨GrpCat.of (ULift.{v} KleinFourGroup)⟩ : GroupAlgebraLieObj.{u, v} F) ⟶
          ⟨GrpCat.of (ULift.{v} KleinFourGroup)⟩) ≠
      𝟙 (⟨GrpCat.of (ULift.{v} KleinFourGroup)⟩ : GroupAlgebraLieObj.{u, v} F) := by
  intro heq
  let a : ULift.{v} KleinFourGroup := ULift.up (Multiplicative.ofAdd (1, 0))
  have hhom : MonoidAlgebra.groupAlgebraLieHom F
        (1 : ULift.{v} KleinFourGroup →* ULift.{v} KleinFourGroup) =
      MonoidAlgebra.groupAlgebraLieHom F
        (MonoidHom.id (ULift.{v} KleinFourGroup)) := by
    have h := congrArg GroupAlgebraLieHom.hom heq
    change MonoidAlgebra.groupAlgebraLieHom F _ = LieHom.id at h
    rw [← MonoidAlgebra.groupAlgebraLieHom_id F (ULift.{v} KleinFourGroup)] at h
    exact h
  have h1 := MonoidAlgebra.groupAlgebraLieHom_injective F hhom
  have ha := congrArg (fun φ : ULift.{v} KleinFourGroup →* ULift.{v} KleinFourGroup ↦
    (Multiplicative.toAdd (φ a).down).1) h1
  simp [a] at ha

/-- **Example 8**: Because `L(K₄) = {0}`, both `1_{L_{𝔽K₄}}` and `f̄` map to `0` under `T`, so
`groupAlgebraToPleskenFunctor F` is **not** faithful over any nontrivial ring `F`. -/
theorem not_faithful_groupAlgebraToPleskenFunctor (F : Type u) [CommRing F] [Nontrivial F] :
    ¬ (groupAlgebraToPleskenFunctor.{u, v} F).Faithful := by
  intro hfaith
  let X : GroupAlgebraLieObj.{u, v} F := ⟨GrpCat.of (ULift.{v} KleinFourGroup)⟩
  let φtriv : X ⟶ X :=
    ⟨MonoidAlgebra.groupAlgebraLieHom F (1 : ULift.{v} KleinFourGroup →* _), ⟨1, rfl⟩⟩
  have hbot : MonoidAlgebra.pleskenLieAlgebra F (ULift.{v} KleinFourGroup) = ⊥ :=
    kleinFour_plesken_eq_bot F
  have hsub : Subsingleton (MonoidAlgebra.pleskenLieAlgebra F (ULift.{v} KleinFourGroup)) := by
    refine ⟨fun x y ↦ Subtype.ext ?_⟩
    have hx : (x : MonoidAlgebra F (ULift.{v} KleinFourGroup)) ∈
        (⊥ : LieSubalgebra F (MonoidAlgebra F (ULift.{v} KleinFourGroup))) := by
      rw [← hbot]; exact x.2
    have hy : (y : MonoidAlgebra F (ULift.{v} KleinFourGroup)) ∈
        (⊥ : LieSubalgebra F (MonoidAlgebra F (ULift.{v} KleinFourGroup))) := by
      rw [← hbot]; exact y.2
    rw [LieSubalgebra.mem_bot] at hx hy
    exact hx.trans hy.symm
  have hmap : (groupAlgebraToPleskenFunctor.{u, v} F).map φtriv =
      (groupAlgebraToPleskenFunctor.{u, v} F).map (𝟙 X) := by
    apply LieHom.ext
    intro x
    exact hsub.elim _ _
  exact kleinFour_triv_ne_id F (hfaith.map_injective hmap)

/-- **Example 8 (on `PleskenInducedLieCat`)**: `groupAlgebraToPleskenInducedFunctor F` is also
not faithful over any nontrivial ring `F`. -/
theorem not_faithful_groupAlgebraToPleskenInducedFunctor (F : Type u) [CommRing F] [Nontrivial F] :
    ¬ (groupAlgebraToPleskenInducedFunctor.{u, v} F).Faithful := by
  intro hfaith
  let X : GroupAlgebraLieObj.{u, v} F := ⟨GrpCat.of (ULift.{v} KleinFourGroup)⟩
  let φtriv : X ⟶ X :=
    ⟨MonoidAlgebra.groupAlgebraLieHom F (1 : ULift.{v} KleinFourGroup →* _), ⟨1, rfl⟩⟩
  have hbot : MonoidAlgebra.pleskenLieAlgebra F (ULift.{v} KleinFourGroup) = ⊥ :=
    kleinFour_plesken_eq_bot F
  have hsub : Subsingleton (MonoidAlgebra.pleskenLieAlgebra F (ULift.{v} KleinFourGroup)) := by
    refine ⟨fun x y ↦ Subtype.ext ?_⟩
    have hx : (x : MonoidAlgebra F (ULift.{v} KleinFourGroup)) ∈
        (⊥ : LieSubalgebra F (MonoidAlgebra F (ULift.{v} KleinFourGroup))) := by
      rw [← hbot]; exact x.2
    have hy : (y : MonoidAlgebra F (ULift.{v} KleinFourGroup)) ∈
        (⊥ : LieSubalgebra F (MonoidAlgebra F (ULift.{v} KleinFourGroup))) := by
      rw [← hbot]; exact y.2
    rw [LieSubalgebra.mem_bot] at hx hy
    exact hx.trans hy.symm
  have hmap : (groupAlgebraToPleskenInducedFunctor.{u, v} F).map φtriv =
      (groupAlgebraToPleskenInducedFunctor.{u, v} F).map (𝟙 X) := by
    apply WideSubcategory.hom_ext _
    dsimp only [groupAlgebraToPleskenInducedFunctor, groupAlgebraToPleskenFunctor]
    apply LieHom.ext
    intro x
    exact hsub.elim _ _
  exact kleinFour_triv_ne_id F (hfaith.map_injective hmap)

end ExampleEight

end Papers.arxiv_2107_11753
