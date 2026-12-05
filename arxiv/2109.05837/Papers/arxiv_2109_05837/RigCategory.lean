module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kostia Chardonnet, Louis Lemonnier, Benoît
   Valiron, "Categorical Semantics of Reversible Pattern-Matching", arXiv:2109.05837,
   https://arxiv.org/abs/2109.05837, DOI: https://doi.org/10.4204/EPTCS.351.2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Products.Basic
public import Papers.arxiv_2109_05837.InverseCategory

/-!
# Disjointness Tensors, Join Inverse Rig Categories, and Disjointness (`arXiv:2109.05837`, §3.1–3.2)

This module formalizes disjointness tensors (`def:disten`), join inverse rig categories
(Section 3.1), and morphism disjointness together with its orthogonality lemmas
(`def:disj`, `lem:comportho`, `lem:rightortho`, `lem:rescompa`) from Section 3 of
Chardonnet, Lemonnier, and Valiron (`arXiv:2109.05837`).

## Main definitions

- `DisjointnessTensor`: disjointness tensor `(⊕, 0, ι_l, ι_r)` on a join inverse category
  (`def:disten`).
- `JoinInverseRigCategory`: join inverse category equipped with join-preserving symmetric
  monoidal `(⊗, 1)`, join-preserving disjointness tensor `(⊕, 0)`, and distributivity
  isomorphism `δ_{A, B, C} : A ⊗ (B ⊕ C) ≅ (A ⊗ B) ⊕ (A ⊗ C)` (Section 3.1).
- `DisjointHom`: disjointness of morphisms `res f ≫ res g = 0` (`def:disj`).

## Main results

- `tensorHom_pinv`, `tensorHom_res`, `sumMap_pinv`, `sumMap_res`: automatic preservation
  of partial inverses and restrictions by `⊗` and `⊕`.
- `disjointHom_comp_right` (`lem:comportho`), `disjointHom_comp_left` (`lem:rightortho`),
  `resCompat_of_disjointHom` (`lem:rescompa`).
- `disjointness_resCompat_joins_collapse`: proves that if `pinv (inl A A)` and
  `pinv (inr A A)` admit a common upper bound (as would follow from requiring joins for
  all restriction-compatible sets in an inverse category), then `𝟙 A = zeroHom A A`.
- `total_disjointHom_forces_id_eq_zero`: proves that two total morphisms on the same domain
  cannot be domain-disjoint unless `𝟙 A = zeroHom A A` (motivating codomain/range-disjointness
  for enum constants).
-/

public section

namespace Papers.arxiv_2109_05837

open CategoryTheory MonoidalCategory

universe u v

/-! ### Section 3.1: Disjointness Tensors and Join Inverse Rig Categories -/

/-- A disjointness tensor on a join inverse category (`def:disten`, Kaarsgaard et al. 2017):
a bifunctor `⊕` with unit object `0` and total injections `ι_l : A ⟶ A ⊕ B`,
`ι_r : B ⟶ A ⊕ B` whose codomains (restrictions of partial inverses) are disjoint. -/
class DisjointnessTensor (C : Type u) [Category.{v} C]
    [RestrictionCategory C] [InverseCategory C] [JoinInverseCategory C] : Type max u v where
  /-- The sum bifunctor `· ⊕ · : C × C ⥤ C`. -/
  sumFunctor : C × C ⥤ C
  /-- The unit object `0` for `⊕`. -/
  zeroObj : C
  /-- Left unitor `0 ⊕ A ≅ A`. -/
  sumLeftUnitor : ∀ A : C, sumFunctor.obj (zeroObj, A) ≅ A
  /-- Right unitor `A ⊕ 0 ≅ A`. -/
  sumRightUnitor : ∀ A : C, sumFunctor.obj (A, zeroObj) ≅ A
  /-- Left injection `ι_l : A ⟶ A ⊕ B`. -/
  inl : ∀ A B : C, A ⟶ sumFunctor.obj (A, B)
  /-- Right injection `ι_r : B ⟶ A ⊕ B`. -/
  inr : ∀ A B : C, B ⟶ sumFunctor.obj (A, B)
  /-- Left injections are total (`res ι_l = 𝟙 A`). -/
  inl_total : ∀ A B : C, IsTotal (inl A B)
  /-- Right injections are total (`res ι_r = 𝟙 B`). -/
  inr_total : ∀ A B : C, IsTotal (inr A B)
  /-- Codomain disjointness: `res (ι_l°) ≫ res (ι_r°) = 0_{A ⊕ B}`. -/
  inl_inr_disjoint : ∀ A B : C,
    res (pinv (inl A B)) ≫ res (pinv (inr A B)) =
      zeroHom (sumFunctor.obj (A, B)) (sumFunctor.obj (A, B))

section DisjointnessTensorAPI

variable {C : Type u} [Category.{v} C]
variable [RestrictionCategory C] [InverseCategory C] [JoinInverseCategory C]
variable [DisjointnessTensor C]

/-- Object action `A ⊕ B` of a disjointness tensor. -/
abbrev sumObj (A B : C) : C :=
  DisjointnessTensor.sumFunctor.obj (A, B)

/-- Morphism action `f ⊕ g` of a disjointness tensor. -/
abbrev sumMap {A₁ B₁ A₂ B₂ : C} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) : sumObj A₁ A₂ ⟶ sumObj B₁ B₂ :=
  DisjointnessTensor.sumFunctor.map (f, g)

@[simp] theorem sumMap_id (A B : C) : sumMap (𝟙 A) (𝟙 B) = 𝟙 (sumObj A B) :=
  DisjointnessTensor.sumFunctor.map_id (A, B)

theorem sumMap_comp {A₁ B₁ D₁ A₂ B₂ D₂ : C}
    (f₁ : A₁ ⟶ B₁) (f₂ : B₁ ⟶ D₁) (g₁ : A₂ ⟶ B₂) (g₂ : B₂ ⟶ D₂) :
    sumMap (f₁ ≫ f₂) (g₁ ≫ g₂) = sumMap f₁ g₁ ≫ sumMap f₂ g₂ :=
  DisjointnessTensor.sumFunctor.map_comp (X := (A₁, A₂)) (Y := (B₁, B₂)) (Z := (D₁, D₂))
    (f₁, g₁) (f₂, g₂)

/-- `sumMap` automatically preserves partial inverses. -/
theorem sumMap_pinv {A₁ B₁ A₂ B₂ : C} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    sumMap (pinv f) (pinv g) = pinv (sumMap f g) := by
  refine pinv_eq_of_regular ?_ ?_
  · rw [← sumMap_comp, ← sumMap_comp, ← Category.assoc, ← Category.assoc,
      comp_pinv, comp_pinv, res_comp_self, res_comp_self]
  · rw [← sumMap_comp, ← sumMap_comp, ← Category.assoc, ← Category.assoc,
      pinv_comp, pinv_comp, res_comp_self, res_comp_self]

/-- `sumMap` automatically preserves restrictions (so `⊕` is a restriction bifunctor). -/
theorem sumMap_res {A₁ B₁ A₂ B₂ : C} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    res (sumMap f g) = sumMap (res f) (res g) := by
  rw [← comp_pinv, ← sumMap_pinv, ← sumMap_comp, comp_pinv, comp_pinv]

theorem invCompat_sumMap_right {A₁ B₁ A₂ B₂ : C} (f : A₁ ⟶ B₁)
    {g₁ g₂ : A₂ ⟶ B₂} (h : InvCompat g₁ g₂) :
    InvCompat (sumMap f g₁) (sumMap f g₂) := by
  rw [invCompat_iff] at h ⊢
  rw [resCompat_iff, resCompat_iff] at h ⊢
  refine ⟨?_, ?_⟩
  · rw [sumMap_res, sumMap_res, ← sumMap_comp, ← sumMap_comp, h.1]
  · rw [← sumMap_pinv, ← sumMap_pinv, sumMap_res, sumMap_res,
      ← sumMap_comp, ← sumMap_comp, h.2]

theorem invCompat_sumMap_left {A₁ B₁ A₂ B₂ : C}
    {f₁ f₂ : A₁ ⟶ B₁} (h : InvCompat f₁ f₂) (g : A₂ ⟶ B₂) :
    InvCompat (sumMap f₁ g) (sumMap f₂ g) := by
  rw [invCompat_iff] at h ⊢
  rw [resCompat_iff, resCompat_iff] at h ⊢
  refine ⟨?_, ?_⟩
  · rw [sumMap_res, sumMap_res, ← sumMap_comp, ← sumMap_comp, h.1]
  · rw [← sumMap_pinv, ← sumMap_pinv, sumMap_res, sumMap_res,
      ← sumMap_comp, ← sumMap_comp, h.2]

theorem setInvCompat_sumMap_right {A₁ B₁ A₂ B₂ : C} (f : A₁ ⟶ B₁)
    {S : Set (A₂ ⟶ B₂)} (hS : SetInvCompat S) :
    SetInvCompat ((sumMap f ·) '' S) := by
  rw [setInvCompat_iff] at hS ⊢
  rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩
  exact invCompat_sumMap_right f (hS g₁ hg₁ g₂ hg₂)

theorem setInvCompat_sumMap_left {A₁ B₁ A₂ B₂ : C}
    {S : Set (A₁ ⟶ B₁)} (hS : SetInvCompat S) (g : A₂ ⟶ B₂) :
    SetInvCompat ((fun f ↦ sumMap f g) '' S) := by
  rw [setInvCompat_iff] at hS ⊢
  rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩
  exact invCompat_sumMap_left (hS f₁ hf₁ f₂ hf₂) g

/-- Collapse theorem for literal restriction-compatible joins in an inverse category with a
disjointness tensor: `pinv (inl A A)` and `pinv (inr A A)` are always restriction-compatible,
yet if they admit any common upper bound `u` (such as a join), then `𝟙 A = zeroHom A A`. -/
theorem disjointness_resCompat_joins_collapse (A : C) :
    ResCompat (pinv (DisjointnessTensor.inl A A)) (pinv (DisjointnessTensor.inr A A)) ∧
    (∀ u : sumObj A A ⟶ A,
      ResLE (pinv (DisjointnessTensor.inl A A)) u →
      ResLE (pinv (DisjointnessTensor.inr A A)) u →
      𝟙 A = zeroHom A A) := by
  have hdisj := DisjointnessTensor.inl_inr_disjoint A A
  constructor
  · rw [resCompat_iff]
    calc res (pinv (DisjointnessTensor.inr A A)) ≫ pinv (DisjointnessTensor.inl A A)
        = res (pinv (DisjointnessTensor.inr A A)) ≫
            (res (pinv (DisjointnessTensor.inl A A)) ≫ pinv (DisjointnessTensor.inl A A)) := by
          rw [res_comp_self]
      _ = (res (pinv (DisjointnessTensor.inr A A)) ≫
            res (pinv (DisjointnessTensor.inl A A))) ≫ pinv (DisjointnessTensor.inl A A) :=
          (Category.assoc _ _ _).symm
      _ = (res (pinv (DisjointnessTensor.inl A A)) ≫
            res (pinv (DisjointnessTensor.inr A A))) ≫ pinv (DisjointnessTensor.inl A A) := by
          rw [res_comm]
      _ = zeroHom _ _ ≫ pinv (DisjointnessTensor.inl A A) := by rw [hdisj]
      _ = zeroHom _ _ := zeroHom_comp _
      _ = zeroHom _ _ ≫ pinv (DisjointnessTensor.inr A A) := (zeroHom_comp _).symm
      _ = (res (pinv (DisjointnessTensor.inl A A)) ≫
            res (pinv (DisjointnessTensor.inr A A))) ≫ pinv (DisjointnessTensor.inr A A) := by
          rw [hdisj]
      _ = res (pinv (DisjointnessTensor.inl A A)) ≫
            (res (pinv (DisjointnessTensor.inr A A)) ≫ pinv (DisjointnessTensor.inr A A)) :=
          Category.assoc _ _ _
      _ = res (pinv (DisjointnessTensor.inl A A)) ≫ pinv (DisjointnessTensor.inr A A) := by
          rw [res_comp_self]
  · intro u hl hr
    have hic := (invCompat_iff _ _).mp (invCompat_of_has_upper_bound hl hr)
    have hcomp : ResCompat (DisjointnessTensor.inl A A) (DisjointnessTensor.inr A A) := by
      simpa only [pinv_pinv] using hic.2
    have heq : DisjointnessTensor.inl A A = DisjointnessTensor.inr A A := by
      have h1 := (resCompat_iff _ _).mp hcomp
      rw [(DisjointnessTensor.inr_total A A).eq, (DisjointnessTensor.inl_total A A).eq,
        Category.id_comp, Category.id_comp] at h1
      exact h1
    calc 𝟙 A
        = res (DisjointnessTensor.inl A A) := (DisjointnessTensor.inl_total A A).eq.symm
      _ = DisjointnessTensor.inl A A ≫ pinv (DisjointnessTensor.inl A A) := (comp_pinv _).symm
      _ = DisjointnessTensor.inr A A ≫ pinv (DisjointnessTensor.inl A A) := by rw [heq]
      _ = DisjointnessTensor.inr A A ≫
            (res (pinv (DisjointnessTensor.inr A A)) ≫
              (res (pinv (DisjointnessTensor.inl A A)) ≫
                pinv (DisjointnessTensor.inl A A))) := by
          rw [res_comp_self, ← Category.assoc, ← pinv_comp, ← Category.assoc,
            comp_pinv, res_comp_self]
      _ = DisjointnessTensor.inr A A ≫
            ((res (pinv (DisjointnessTensor.inr A A)) ≫
              res (pinv (DisjointnessTensor.inl A A))) ≫
                pinv (DisjointnessTensor.inl A A)) := by
          simp only [Category.assoc]
      _ = DisjointnessTensor.inr A A ≫
            ((res (pinv (DisjointnessTensor.inl A A)) ≫
              res (pinv (DisjointnessTensor.inr A A))) ≫
                pinv (DisjointnessTensor.inl A A)) := by
          rw [res_comm]
      _ = DisjointnessTensor.inr A A ≫ (zeroHom _ _ ≫ pinv (DisjointnessTensor.inl A A)) := by
          rw [hdisj]
      _ = zeroHom A A := by rw [zeroHom_comp, comp_zeroHom]

end DisjointnessTensorAPI

section MonoidalInverseAPI

variable {C : Type u} [Category.{v} C]
variable [RestrictionCategory C] [InverseCategory C] [MonoidalCategory C]

/-- `tensorHom` automatically preserves partial inverses. -/
theorem tensorHom_pinv {A₁ B₁ A₂ B₂ : C} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    pinv f ⊗ₘ pinv g = pinv (f ⊗ₘ g) := by
  refine pinv_eq_of_regular ?_ ?_
  · rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      ← Category.assoc, ← Category.assoc, comp_pinv, comp_pinv, res_comp_self, res_comp_self]
  · rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      ← Category.assoc, ← Category.assoc, pinv_comp, pinv_comp, res_comp_self, res_comp_self]

/-- `tensorHom` automatically preserves restrictions (so `⊗` is a restriction bifunctor). -/
theorem tensorHom_res {A₁ B₁ A₂ B₂ : C} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    res (f ⊗ₘ g) = res f ⊗ₘ res g := by
  rw [← comp_pinv, ← tensorHom_pinv, tensorHom_comp_tensorHom, comp_pinv, comp_pinv]

theorem isTotal_tensorHom {A₁ B₁ A₂ B₂ : C} {f : A₁ ⟶ B₁} {g : A₂ ⟶ B₂}
    (hf : IsTotal f) (hg : IsTotal g) : IsTotal (f ⊗ₘ g) := by
  rw [isTotal_iff] at hf hg ⊢
  rw [tensorHom_res, hf, hg, MonoidalCategory.id_tensorHom_id]

theorem invCompat_tensorHom_right {A₁ B₁ A₂ B₂ : C} (f : A₁ ⟶ B₁)
    {g₁ g₂ : A₂ ⟶ B₂} (h : InvCompat g₁ g₂) :
    InvCompat (f ⊗ₘ g₁) (f ⊗ₘ g₂) := by
  rw [invCompat_iff] at h ⊢
  rw [resCompat_iff, resCompat_iff] at h ⊢
  refine ⟨?_, ?_⟩
  · rw [tensorHom_res, tensorHom_res, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, h.1]
  · rw [← tensorHom_pinv, ← tensorHom_pinv, tensorHom_res, tensorHom_res,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h.2]

theorem invCompat_tensorHom_left {A₁ B₁ A₂ B₂ : C}
    {f₁ f₂ : A₁ ⟶ B₁} (h : InvCompat f₁ f₂) (g : A₂ ⟶ B₂) :
    InvCompat (f₁ ⊗ₘ g) (f₂ ⊗ₘ g) := by
  rw [invCompat_iff] at h ⊢
  rw [resCompat_iff, resCompat_iff] at h ⊢
  refine ⟨?_, ?_⟩
  · rw [tensorHom_res, tensorHom_res, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, h.1]
  · rw [← tensorHom_pinv, ← tensorHom_pinv, tensorHom_res, tensorHom_res,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h.2]

theorem setInvCompat_tensorHom_right {A₁ B₁ A₂ B₂ : C} (f : A₁ ⟶ B₁)
    {S : Set (A₂ ⟶ B₂)} (hS : SetInvCompat S) :
    SetInvCompat ((f ⊗ₘ ·) '' S) := by
  rw [setInvCompat_iff] at hS ⊢
  rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩
  exact invCompat_tensorHom_right f (hS g₁ hg₁ g₂ hg₂)

theorem setInvCompat_tensorHom_left {A₁ B₁ A₂ B₂ : C}
    {S : Set (A₁ ⟶ B₁)} (hS : SetInvCompat S) (g : A₂ ⟶ B₂) :
    SetInvCompat ((· ⊗ₘ g) '' S) := by
  rw [setInvCompat_iff] at hS ⊢
  rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩
  exact invCompat_tensorHom_left (hS f₁ hf₁ f₂ hf₂) g

end MonoidalInverseAPI

/-- A join inverse rig category (Section 3.1, Kaarsgaard 2021): a join inverse category
with a symmetric monoidal tensor `(⊗, 1)` and a disjointness tensor `(⊕, 0)` that are
both join-preserving, together with a distributivity isomorphism
`δ_{A, B, C} : A ⊗ (B ⊕ C) ≅ (A ⊗ B) ⊕ (A ⊗ C)`. -/
class JoinInverseRigCategory (C : Type u) [Category.{v} C]
    [RestrictionCategory C] [InverseCategory C] [JoinInverseCategory C]
    [MonoidalCategory C] [SymmetricCategory C] [DisjointnessTensor C] : Type max u v where
  /-- `⊗` preserves joins in the right argument. -/
  tensorHom_sJoin_right : ∀ {A₁ B₁ A₂ B₂ : C} (f : A₁ ⟶ B₁)
    {S : Set (A₂ ⟶ B₂)} (hS : SetInvCompat S),
    f ⊗ₘ sJoin S hS = sJoin ((f ⊗ₘ ·) '' S) (setInvCompat_tensorHom_right f hS)
  /-- `⊗` preserves joins in the left argument. -/
  tensorHom_sJoin_left : ∀ {A₁ B₁ A₂ B₂ : C}
    {S : Set (A₁ ⟶ B₁)} (hS : SetInvCompat S) (g : A₂ ⟶ B₂),
    sJoin S hS ⊗ₘ g = sJoin ((· ⊗ₘ g) '' S) (setInvCompat_tensorHom_left hS g)
  /-- `⊕` preserves nonempty joins in the right argument. -/
  sumMap_sJoin_right : ∀ {A₁ B₁ A₂ B₂ : C} (f : A₁ ⟶ B₁)
    {S : Set (A₂ ⟶ B₂)} (hS : SetInvCompat S), S.Nonempty →
    sumMap f (sJoin S hS) = sJoin ((sumMap f ·) '' S) (setInvCompat_sumMap_right f hS)
  /-- `⊕` preserves nonempty joins in the left argument. -/
  sumMap_sJoin_left : ∀ {A₁ B₁ A₂ B₂ : C}
    {S : Set (A₁ ⟶ B₁)} (hS : SetInvCompat S) (g : A₂ ⟶ B₂), S.Nonempty →
    sumMap (sJoin S hS) g = sJoin ((fun s ↦ sumMap s g) '' S) (setInvCompat_sumMap_left hS g)
  /-- `⊕` preserves the empty join (`0 ⊕ 0 = 0`). -/
  sumMap_zero_zero : ∀ A₁ B₁ A₂ B₂ : C,
    sumMap (zeroHom A₁ B₁) (zeroHom A₂ B₂) = zeroHom (sumObj A₁ A₂) (sumObj B₁ B₂)
  /-- Distributivity isomorphism `δ_{A, B, D} : A ⊗ (B ⊕ D) ≅ (A ⊗ B) ⊕ (A ⊗ D)`. -/
  distribIso : ∀ A B D : C, A ⊗ sumObj B D ≅ sumObj (A ⊗ B) (A ⊗ D)

section JoinInverseRigAPI

variable {C : Type u} [Category.{v} C]
variable [RestrictionCategory C] [InverseCategory C] [JoinInverseCategory C]
variable [MonoidalCategory C] [SymmetricCategory C] [DisjointnessTensor C]
variable [JoinInverseRigCategory C]

@[simp] theorem tensorHom_zero_right {A₁ B₁ A₂ B₂ : C} (f : A₁ ⟶ B₁) :
    f ⊗ₘ zeroHom A₂ B₂ = zeroHom (A₁ ⊗ A₂) (B₁ ⊗ B₂) := by
  rw [zeroHom_eq_sJoin, zeroHom_eq_sJoin, JoinInverseRigCategory.tensorHom_sJoin_right]
  exact sJoin_congr _ _ (Set.image_empty _)

@[simp] theorem tensorHom_zero_left {A₁ B₁ A₂ B₂ : C} (g : A₂ ⟶ B₂) :
    zeroHom A₁ B₁ ⊗ₘ g = zeroHom (A₁ ⊗ A₂) (B₁ ⊗ B₂) := by
  rw [zeroHom_eq_sJoin, zeroHom_eq_sJoin, JoinInverseRigCategory.tensorHom_sJoin_left]
  exact sJoin_congr _ _ (Set.image_empty _)

end JoinInverseRigAPI

/-! ### Section 3.2: Orthogonality (Disjointness) Between Morphisms -/

section DisjointnessAPI

variable {C : Type u} [Category.{v} C]
variable [RestrictionCategory C] [InverseCategory C] [JoinInverseCategory C]

/-- Disjointness of morphisms (`def:disj`): `f : A ⟶ B` and `g : A ⟶ D` are disjoint
iff `res f ≫ res g = 0_{A, A}`. -/
def DisjointHom {A B D : C} (f : A ⟶ B) (g : A ⟶ D) : Prop :=
  res f ≫ res g = zeroHom A A

theorem disjointHom_iff {A B D : C} (f : A ⟶ B) (g : A ⟶ D) :
    DisjointHom f g ↔ res f ≫ res g = zeroHom A A := Iff.rfl

theorem disjointHom_symm {A B D : C} {f : A ⟶ B} {g : A ⟶ D} (h : DisjointHom f g) :
    DisjointHom g f := by
  unfold DisjointHom at *
  rwa [res_comm]

/-- Left-composed disjointness (`lem:comportho`): in math notation, if `f̄₁ f̄₂ = 0` then
`(g₁ f₁)̄ (g₂ f₂)̄ = 0`. In diagrammatic order:
`DisjointHom f₁ f₂ → DisjointHom (f₁ ≫ g₁) (f₂ ≫ g₂)`. -/
theorem disjointHom_comp_right {A B₁ B₂ D₁ D₂ : C}
    {f₁ : A ⟶ B₁} {f₂ : A ⟶ B₂} (g₁ : B₁ ⟶ D₁) (g₂ : B₂ ⟶ D₂)
    (h : DisjointHom f₁ f₂) : DisjointHom (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  unfold DisjointHom at *
  calc res (f₁ ≫ g₁) ≫ res (f₂ ≫ g₂)
      = (res (f₁ ≫ g₁) ≫ res f₁) ≫ (res (f₂ ≫ g₂) ≫ res f₂) := by
        rw [res_comp_absorb, res_comp_absorb]
    _ = res (f₁ ≫ g₁) ≫ (res f₁ ≫ res (f₂ ≫ g₂)) ≫ res f₂ := by simp only [Category.assoc]
    _ = res (f₁ ≫ g₁) ≫ (res (f₂ ≫ g₂) ≫ res f₁) ≫ res f₂ := by rw [res_comm f₁ (f₂ ≫ g₂)]
    _ = res (f₁ ≫ g₁) ≫ res (f₂ ≫ g₂) ≫ (res f₁ ≫ res f₂) := by simp only [Category.assoc]
    _ = res (f₁ ≫ g₁) ≫ res (f₂ ≫ g₂) ≫ zeroHom A A := by rw [h]
    _ = zeroHom A A := by rw [comp_zeroHom, comp_zeroHom]

/-- Right-composed disjointness (`lem:rightortho`): in math notation, if `f̄ ḡ = 0` then
`(fh)̄ (gh)̄ = 0`. In diagrammatic order: `DisjointHom f g → DisjointHom (h ≫ f) (h ≫ g)`. -/
theorem disjointHom_comp_left {A B D E : C}
    {f : A ⟶ B} {g : A ⟶ D} (h : E ⟶ A)
    (hfg : DisjointHom f g) : DisjointHom (h ≫ f) (h ≫ g) := by
  unfold DisjointHom at *
  calc res (h ≫ f) ≫ res (h ≫ g)
      = ((h ≫ f) ≫ pinv (h ≫ f)) ≫ ((h ≫ g) ≫ pinv (h ≫ g)) := by rw [comp_pinv, comp_pinv]
    _ = (h ≫ (f ≫ pinv f) ≫ pinv h) ≫ (h ≫ (g ≫ pinv g) ≫ pinv h) := by
        simp only [pinv_comp_eq, Category.assoc]
    _ = h ≫ res f ≫ (pinv h ≫ h) ≫ res g ≫ pinv h := by
        simp only [comp_pinv, Category.assoc]
    _ = h ≫ res f ≫ res (pinv h) ≫ res g ≫ pinv h := by rw [pinv_comp]
    _ = h ≫ (res f ≫ res (pinv h)) ≫ res g ≫ pinv h := by simp only [Category.assoc]
    _ = h ≫ (res (pinv h) ≫ res f) ≫ res g ≫ pinv h := by rw [res_comm f (pinv h)]
    _ = h ≫ res (pinv h) ≫ (res f ≫ res g) ≫ pinv h := by simp only [Category.assoc]
    _ = h ≫ res (pinv h) ≫ zeroHom A A ≫ pinv h := by rw [hfg]
    _ = zeroHom E E := by rw [zeroHom_comp, comp_zeroHom, comp_zeroHom]

/-- Disjoint compatibility (`lem:rescompa`): if `res f₁ ≫ res f₂ = 0`, then `f₁ ⌣ f₂`. -/
theorem resCompat_of_disjointHom {A B : C} {f₁ f₂ : A ⟶ B}
    (h : DisjointHom f₁ f₂) : ResCompat f₁ f₂ := by
  rw [resCompat_iff]
  unfold DisjointHom at h
  calc res f₂ ≫ f₁
      = res f₂ ≫ (res f₁ ≫ f₁) := by rw [res_comp_self]
    _ = (res f₂ ≫ res f₁) ≫ f₁ := (Category.assoc _ _ _).symm
    _ = (res f₁ ≫ res f₂) ≫ f₁ := by rw [res_comm]
    _ = zeroHom A A ≫ f₁ := by rw [h]
    _ = zeroHom A B := zeroHom_comp f₁
    _ = zeroHom A A ≫ f₂ := (zeroHom_comp f₂).symm
    _ = (res f₁ ≫ res f₂) ≫ f₂ := by rw [h]
    _ = res f₁ ≫ (res f₂ ≫ f₂) := Category.assoc _ _ _
    _ = res f₁ ≫ f₂ := by rw [res_comp_self]

/-- If two total morphisms `f : A ⟶ B` and `g : A ⟶ D` are domain-disjoint (`DisjointHom f g`),
then `𝟙 A = zeroHom A A`. (For enum constants `1 ⟶ ⟦α⟧`, pairwise disjointness must therefore
be codomain/range-disjointness `DisjointHom (pinv f) (pinv g)`.) -/
theorem total_disjointHom_forces_id_eq_zero {A B D : C} {f : A ⟶ B} {g : A ⟶ D}
    (hf : IsTotal f) (hg : IsTotal g) (hdisj : DisjointHom f g) :
    𝟙 A = zeroHom A A := by
  rw [isTotal_iff] at hf hg
  unfold DisjointHom at hdisj
  rw [hf, hg, Category.id_comp] at hdisj
  exact hdisj

/-- If `f` and `g` have disjoint codomains (`DisjointHom (pinv f) (pinv g)`), then
`f ≫ pinv g = 0`. -/
theorem comp_pinv_eq_zero_of_codomain_disjoint {A B D : C} {f : A ⟶ B} {g : D ⟶ B}
    (h : DisjointHom (pinv f) (pinv g)) : f ≫ pinv g = zeroHom A D := by
  calc f ≫ pinv g
      = (f ≫ res (pinv f)) ≫ (res (pinv g) ≫ pinv g) := by
        rw [res_comp_self, ← pinv_comp, ← Category.assoc, comp_pinv, res_comp_self]
    _ = f ≫ (res (pinv f) ≫ res (pinv g)) ≫ pinv g := by simp only [Category.assoc]
    _ = f ≫ zeroHom B B ≫ pinv g := by rw [h]
    _ = zeroHom A D := by rw [zeroHom_comp, comp_zeroHom]

end DisjointnessAPI

end Papers.arxiv_2109_05837

end
