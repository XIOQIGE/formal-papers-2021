module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junche Yu, Dexue Zhang, "Continuous
   [0,1]-lattices and injective [0,1]-approach spaces", arXiv:2102.02939,
   https://arxiv.org/abs/2102.02939. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Papers.arxiv_2102_02939.QuantaleOrder

/-!
# Quantale-Valued Approach Spaces

This module formalizes quantale-valued approach spaces (`Q`-approach spaces), approach-continuous
maps and the category `Q-App`, the canonical approach space `K = (Q, δ_K)` over a linearly ordered
quantale and its initial density in `Q-App`, the specialization `Q`-order functor `Ω` and its full
and faithful left adjoint Alexandroff approach functor `Γ` (`Γ ⊣ Ω`), characterization of approach
structures on sets with at most two elements, separated `Q`-approach spaces, subspaces and their
initial universal property, and injective `Q`-approach spaces. All results are proved under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_02939

open CategoryTheory
open scoped Quantale

universe u v w

/-! ### Quantale-valued approach structures and basic properties -/

/-- A `Q`-valued approach structure on a type `X`, assigning to each point `x : X` and subset
`A : Set X` a closeness degree `δ(x, A) ∈ Q`. -/
structure QApproachSpace (Q : Type u) [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    (X : Type v) where
  /-- Point-to-set approach map `X → Set X → Q`. -/
  dist : X → Set X → Q
  /-- Reflexivity on singletons: `1 ≤ δ(x, {x})`. -/
  singleton_ge_one' : ∀ x : X, (1 : Q) ≤ dist x {x}
  /-- Vanishing on the empty set: `δ(x, ∅) = ⊥`. -/
  empty_eq_bot' : ∀ x : X, dist x ∅ = ⊥
  /-- Finite-union additivity: `δ(x, A ∪ B) = δ(x, A) ⊔ δ(x, B)`. -/
  union_eq_sup' : ∀ (x : X) (A B : Set X), dist x (A ∪ B) = dist x A ⊔ dist x B
  /-- Quantale-enriched triangle inequality: `(⨅ b ∈ B, δ(b, A)) * δ(x, B) ≤ δ(x, A)`. -/
  le_inf_mul' : ∀ (x : X) (A B : Set X), (⨅ b ∈ B, dist b A) * dist x B ≤ dist x A

section ApproachBasic

variable {Q : Type u} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
variable {X : Type v} {Y : Type w}

private theorem mul_bot_quantale (p : Q) : p * ⊥ = ⊥ := by
  simp

private theorem bot_mul_quantale (p : Q) : ⊥ * p = ⊥ := by
  simp

private theorem mul_iSup_quantale {ι : Sort*} (p : Q) (g : ι → Q) :
    p * (⨆ i, g i) = ⨆ i, p * g i := by
  apply le_antisymm
  · rw [iSup, IsQuantale.mul_sSup_distrib]
    exact iSup₂_le fun _ hy ↦ by rcases hy with ⟨i, rfl⟩; exact le_iSup (fun j ↦ p * g j) i
  · exact iSup_le fun i ↦ mul_le_mul' le_rfl (le_iSup g i)

private theorem iSup_mul_quantale {ι : Sort*} (g : ι → Q) (p : Q) :
    (⨆ i, g i) * p = ⨆ i, g i * p := by
  simp_rw [mul_comm _ p, mul_iSup_quantale p g]

private theorem rightMulResiduation_mono_right' {p r₁ r₂ : Q} (h : r₁ ≤ r₂) :
    p ⇨ᵣ r₁ ≤ p ⇨ᵣ r₂ :=
  mul_le_iff_le_rightMulResiduation.mp
    ((mul_le_iff_le_rightMulResiduation.mpr le_rfl).trans h)

private theorem rightMulResiduation_anti_left' {p₁ p₂ r : Q} (h : p₁ ≤ p₂) :
    p₂ ⇨ᵣ r ≤ p₁ ⇨ᵣ r :=
  mul_le_iff_le_rightMulResiduation.mp
    ((mul_le_mul' h le_rfl).trans (mul_le_iff_le_rightMulResiduation.mpr le_rfl))

instance instCoeFunQApproachSpace :
    CoeFun (QApproachSpace Q X) (fun _ ↦ X → Set X → Q) :=
  ⟨QApproachSpace.dist⟩

@[simp] theorem QApproachSpace.mk_apply (dist : X → Set X → Q)
    (h₁ : ∀ x, (1 : Q) ≤ dist x {x}) (h₂ : ∀ x, dist x ∅ = ⊥)
    (h₃ : ∀ x A B, dist x (A ∪ B) = dist x A ⊔ dist x B)
    (h₄ : ∀ x A B, (⨅ b ∈ B, dist b A) * dist x B ≤ dist x A) (x : X) (A : Set X) :
    (QApproachSpace.mk dist h₁ h₂ h₃ h₄ : QApproachSpace Q X) x A = dist x A := by rfl

@[ext] theorem QApproachSpace.ext {δ₁ δ₂ : QApproachSpace Q X}
    (h : ∀ (x : X) (A : Set X), δ₁ x A = δ₂ x A) : δ₁ = δ₂ := by
  cases δ₁; cases δ₂; simp only [mk.injEq]; funext x A; exact h x A

theorem QApproachSpace.singleton_ge_one (δ : QApproachSpace Q X) (x : X) :
    (1 : Q) ≤ δ x {x} := δ.singleton_ge_one' x

@[simp, grind =] theorem QApproachSpace.empty_eq_bot (δ : QApproachSpace Q X) (x : X) :
    δ x ∅ = ⊥ := δ.empty_eq_bot' x

theorem QApproachSpace.union_eq_sup (δ : QApproachSpace Q X) (x : X) (A B : Set X) :
    δ x (A ∪ B) = δ x A ⊔ δ x B := δ.union_eq_sup' x A B

theorem QApproachSpace.le_inf_mul (δ : QApproachSpace Q X) (x : X) (A B : Set X) :
    (⨅ b ∈ B, δ b A) * δ x B ≤ δ x A := δ.le_inf_mul' x A B

/-- Monotonicity of a `Q`-approach structure in the subset argument. -/
theorem QApproachSpace.mono_set (δ : QApproachSpace Q X) {A B : Set X} (h : A ⊆ B) (x : X) :
    δ x A ≤ δ x B := by
  have hunion : A ∪ B = B := Set.union_eq_right.mpr h
  calc
    δ x A ≤ δ x A ⊔ δ x B := le_sup_left
    _ = δ x (A ∪ B) := (δ.union_eq_sup x A B).symm
    _ = δ x B := by rw [hunion]

/-- Membership lower bound `1 ≤ δ(x, A)` whenever `x ∈ A`. -/
theorem QApproachSpace.mem_ge_one (δ : QApproachSpace Q X) {x : X} {A : Set X} (hx : x ∈ A) :
    (1 : Q) ≤ δ x A :=
  (δ.singleton_ge_one x).trans (δ.mono_set (Set.singleton_subset_iff.mpr hx) x)

/-! ### Continuous maps and the category of `Q`-approach spaces -/

/-- A map `f : X → Y` between `Q`-approach spaces is continuous if
`δX x A ≤ δY (f x) (f '' A)` for all `x : X` and `A : Set X`. -/
def IsApproachContinuous (δX : QApproachSpace Q X) (δY : QApproachSpace Q Y) (f : X → Y) :
    Prop :=
  ∀ (x : X) (A : Set X), δX x A ≤ δY (f x) (f '' A)

theorem isApproachContinuous_def (δX : QApproachSpace Q X) (δY : QApproachSpace Q Y)
    (f : X → Y) :
    IsApproachContinuous δX δY f = ∀ (x : X) (A : Set X), δX x A ≤ δY (f x) (f '' A) := by rfl

@[grind =] theorem isApproachContinuous_iff {δX : QApproachSpace Q X} {δY : QApproachSpace Q Y}
    {f : X → Y} :
    IsApproachContinuous δX δY f ↔ ∀ (x : X) (A : Set X), δX x A ≤ δY (f x) (f '' A) := by rfl

theorem IsApproachContinuous.id (δ : QApproachSpace Q X) :
    IsApproachContinuous δ δ _root_.id := by
  intro x A
  simp

theorem IsApproachContinuous.comp {Z : Type*} {δX : QApproachSpace Q X}
    {δY : QApproachSpace Q Y} {δZ : QApproachSpace Q Z} {g : Y → Z} {f : X → Y}
    (hg : IsApproachContinuous δY δZ g) (hf : IsApproachContinuous δX δY f) :
    IsApproachContinuous δX δZ (g ∘ f) := by
  intro x A
  calc
    δX x A ≤ δY (f x) (f '' A) := hf x A
    _ ≤ δZ (g (f x)) (g '' (f '' A)) := hg (f x) (f '' A)
    _ = δZ ((g ∘ f) x) ((g ∘ f) '' A) := by rw [Set.image_image]; rfl

/-- Bundled continuous map between `Q`-approach spaces. -/
structure QApproachHom (δX : QApproachSpace Q X) (δY : QApproachSpace Q Y) where
  /-- Underlying function. -/
  toFun : X → Y
  /-- Continuity with respect to the approach structures. -/
  continuous_toFun' : IsApproachContinuous δX δY toFun

instance instCoeFunQApproachHom {δX : QApproachSpace Q X} {δY : QApproachSpace Q Y} :
    CoeFun (QApproachHom δX δY) (fun _ ↦ X → Y) :=
  ⟨QApproachHom.toFun⟩

@[simp] theorem QApproachHom.mk_apply {δX : QApproachSpace Q X} {δY : QApproachSpace Q Y}
    (f : X → Y) (hf : IsApproachContinuous δX δY f) (x : X) :
    (QApproachHom.mk f hf : QApproachHom δX δY) x = f x := by rfl

@[ext] theorem QApproachHom.ext {δX : QApproachSpace Q X} {δY : QApproachSpace Q Y}
    {f g : QApproachHom δX δY} (h : ∀ x : X, f x = g x) : f = g := by
  cases f; cases g; simp only [mk.injEq]; exact funext h

theorem QApproachHom.continuous_toFun {δX : QApproachSpace Q X} {δY : QApproachSpace Q Y}
    (f : QApproachHom δX δY) : IsApproachContinuous δX δY f := f.continuous_toFun'

/-- Identity morphism of a `Q`-approach space. -/
def QApproachHom.id (δ : QApproachSpace Q X) : QApproachHom δ δ :=
  ⟨_root_.id, IsApproachContinuous.id δ⟩

@[simp, grind =] theorem QApproachHom.id_apply (δ : QApproachSpace Q X) (x : X) :
    QApproachHom.id δ x = x := by rfl

/-- Composition of continuous maps between `Q`-approach spaces. -/
def QApproachHom.comp {Z : Type*} {δX : QApproachSpace Q X} {δY : QApproachSpace Q Y}
    {δZ : QApproachSpace Q Z} (g : QApproachHom δY δZ) (f : QApproachHom δX δY) :
    QApproachHom δX δZ :=
  ⟨g ∘ f, g.continuous_toFun.comp f.continuous_toFun⟩

@[simp, grind =] theorem QApproachHom.comp_apply {Z : Type*} {δX : QApproachSpace Q X}
    {δY : QApproachSpace Q Y} {δZ : QApproachSpace Q Z}
    (g : QApproachHom δY δZ) (f : QApproachHom δX δY) (x : X) :
    (g.comp f) x = g (f x) := by rfl

end ApproachBasic

/-- The category `Q-App` of `Q`-valued approach spaces and continuous maps. -/
structure QAppCat (Q : Type u) [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q] :
    Type (max u (v + 1)) where
  /-- Underlying carrier type. -/
  carrier : Type v
  /-- The `Q`-approach structure on `carrier`. -/
  str : QApproachSpace Q carrier

section QAppCategory

variable {Q : Type u} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
variable {X : Type v}

instance instCoeSortQAppCat : CoeSort (QAppCat.{u, v} Q) (Type v) := ⟨QAppCat.carrier⟩

/-- Bundle a `Q`-approach space as an object of `QAppCat Q`. -/
@[expose] def QAppCat.of (δ : QApproachSpace Q X) : QAppCat.{u, v} Q := ⟨X, δ⟩

@[simp] theorem QAppCat.coe_of (δ : QApproachSpace Q X) : (QAppCat.of δ : Type v) = X := by rfl
@[simp] theorem QAppCat.str_of (δ : QApproachSpace Q X) : (QAppCat.of δ).str = δ := by rfl

instance instCategoryQAppCat : Category.{v} (QAppCat.{u, v} Q) where
  Hom X Y := QApproachHom X.str Y.str
  id X := QApproachHom.id X.str
  comp f g := g.comp f

@[simp] theorem QAppCat.id_toFun (X : QAppCat.{u, v} Q) (x : X) :
    (𝟙 X : X ⟶ X).toFun x = x := by rfl

@[simp] theorem QAppCat.comp_toFun {X Y Z : QAppCat.{u, v} Q} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).toFun x = g.toFun (f.toFun x) := by rfl

@[ext] theorem QAppCat.hom_ext {X Y : QAppCat.{u, v} Q} {f g : X ⟶ Y}
    (h : ∀ x : X, f.toFun x = g.toFun x) : f = g :=
  QApproachHom.ext h

end QAppCategory

/-! ### The canonical approach space `K` and initial density -/

section SpaceK

variable (Q : Type u) [CommMonoid Q] [CompleteLinearOrder Q] [IsQuantale Q]

/-- The canonical `Q`-approach structure `δ_K(x, A) = sInf A ⇨ᵣ x` (for `A` nonempty, `⊥` on `∅`)
on a linearly ordered quantale `Q`. -/
noncomputable def spaceK : QApproachSpace Q Q := by
  classical
  refine
    { dist := fun x A ↦ if A.Nonempty then sInf A ⇨ᵣ x else ⊥
      singleton_ge_one' := fun x ↦ ?_
      empty_eq_bot' := fun _ ↦ by simp
      union_eq_sup' := fun x A B ↦ ?_
      le_inf_mul' := fun x A B ↦ ?_ }
  · simp [rightMulResiduation_self_ge_one]
  · by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty
    · have hAB : (A ∪ B).Nonempty := hA.mono Set.subset_union_left
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hAB h,
        ite_eq_left_iff.mpr fun h ↦ absurd hA h,
        ite_eq_left_iff.mpr fun h ↦ absurd hB h, sInf_union]
      rcases le_total (sInf A) (sInf B) with hle | hle
      · rw [inf_eq_left.mpr hle,
          sup_eq_left.mpr (rightMulResiduation_anti_left' hle)]
      · rw [inf_eq_right.mpr hle,
          sup_eq_right.mpr (rightMulResiduation_anti_left' hle)]
    · rw [Set.not_nonempty_iff_eq_empty.mp hB, Set.union_empty,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Set.not_nonempty_empty), sup_bot_eq]
    · rw [Set.not_nonempty_iff_eq_empty.mp hA, Set.empty_union,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Set.not_nonempty_empty), bot_sup_eq]
    · rw [Set.not_nonempty_iff_eq_empty.mp hA, Set.not_nonempty_iff_eq_empty.mp hB,
        Set.empty_union, ite_eq_right_iff.mpr fun h ↦ absurd h (Set.not_nonempty_empty),
        sup_idem]
  · by_cases hB : B.Nonempty
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hB h]
      by_cases hA : A.Nonempty
      · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hA h]
        have hinf : (⨅ b ∈ B, sInf A ⇨ᵣ b) = sInf A ⇨ᵣ sInf B := by
          simp only [← rightMulResiduation_iInf, sInf_eq_iInf]
        rw [hinf, mul_comm]
        exact rightMulResiduation_trans (sInf A) (sInf B) x
      · rcases hB with ⟨b₀, hb₀⟩
        have hbot : (⨅ b ∈ B, if A.Nonempty then sInf A ⇨ᵣ b else ⊥) = ⊥ :=
          eq_bot_iff.mpr <| (iInf₂_le b₀ hb₀).trans_eq (ite_eq_right_iff.mpr fun h ↦ absurd h hA)
        rw [hbot, bot_mul_quantale]
        exact bot_le
    · rw [Set.not_nonempty_iff_eq_empty.mp hB,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Set.not_nonempty_empty), mul_bot_quantale]
      exact bot_le

theorem spaceK_apply (x : Q) (A : Set Q) [Decidable A.Nonempty] :
    spaceK Q x A = if A.Nonempty then sInf A ⇨ᵣ x else ⊥ := by
  dsimp only [spaceK]
  split_ifs <;> rfl

@[simp] theorem spaceK_apply_of_nonempty {x : Q} {A : Set Q} (hA : A.Nonempty) :
    spaceK Q x A = sInf A ⇨ᵣ x := by
  classical
  rw [spaceK_apply, ite_eq_left_iff.mpr fun h ↦ absurd hA h]

@[grind =] theorem spaceK_singleton (x y : Q) :
    spaceK Q x {y} = y ⇨ᵣ x := by
  rw [spaceK_apply_of_nonempty Q (Set.singleton_nonempty y), sInf_singleton]

theorem spaceK_mono_left {x₁ x₂ : Q} (h : x₁ ≤ x₂) (A : Set Q) :
    spaceK Q x₁ A ≤ spaceK Q x₂ A := by
  by_cases hA : A.Nonempty
  · simp only [spaceK_apply_of_nonempty Q hA]
    exact rightMulResiduation_mono_right' h
  · rw [Set.not_nonempty_iff_eq_empty.mp hA, (spaceK Q).empty_eq_bot, (spaceK Q).empty_eq_bot]

variable {Q}

/-- For each `Q`-approach space `(X, δ)` and subset `A ⊆ X`, `x ↦ δ(x, A)` is continuous into
`spaceK Q`. -/
theorem dist_isApproachContinuous_spaceK {X : Type v} (δ : QApproachSpace Q X) (A : Set X) :
    IsApproachContinuous δ (spaceK Q) (fun x ↦ δ x A) := by
  intro x B
  by_cases hB : B.Nonempty
  · rw [spaceK_apply_of_nonempty Q (hB.image _), sInf_image, ← mul_le_iff_le_rightMulResiduation]
    exact δ.le_inf_mul x A B
  · rw [Set.not_nonempty_iff_eq_empty.mp hB, QApproachSpace.empty_eq_bot]
    exact bot_le

/-- Initiality of the source `{x ↦ δ(x, A) : (X, δ) → K}_{A ⊆ X}`, establishing that `spaceK Q`
is initially dense in `Q-App`. -/
theorem isApproachContinuous_iff_forall_spaceK {W : Type w} {X : Type v}
    (δW : QApproachSpace Q W) (δ : QApproachSpace Q X) (g : W → X) :
    IsApproachContinuous δW δ g ↔
      ∀ A : Set X, IsApproachContinuous δW (spaceK Q) (fun w ↦ δ (g w) A) := by
  refine ⟨fun hg A ↦ (dist_isApproachContinuous_spaceK δ A).comp hg, fun h w B ↦ ?_⟩
  by_cases hB : B.Nonempty
  · have hstep := h (g '' B) w B
    rw [spaceK_apply_of_nonempty Q (hB.image _), sInf_image] at hstep
    have hone : (1 : Q) ≤ ⨅ b ∈ B, δ (g b) (g '' B) :=
      le_iInf₂ fun b hb ↦ δ.mem_ge_one (Set.mem_image_of_mem g hb)
    exact hstep.trans
      ((rightMulResiduation_anti_left' hone).trans_eq (one_rightMulResiduation _))
  · rw [Set.not_nonempty_iff_eq_empty.mp hB, QApproachSpace.empty_eq_bot]
    exact bot_le

end SpaceK

/-! ### Specialization `Q`-order and the Alexandroff adjunction `Γ ⊣ Ω` -/

section SpecializationAdjunction

variable {Q : Type u} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]

/-- The specialization `Q`-order `Ω(δ)(x, y) = δ(x, {y})` of a `Q`-approach space. -/
def specQOrder {X : Type v} (δ : QApproachSpace Q X) : QOrder Q X where
  hom x y := δ x {y}
  refl_ge_one' := δ.singleton_ge_one
  trans_mul_le' x y z := by
    simpa using δ.le_inf_mul x {z} {y}

theorem specQOrder_def {X : Type v} (δ : QApproachSpace Q X) :
    specQOrder δ = ⟨fun x y ↦ δ x {y}, δ.singleton_ge_one,
      fun x y z ↦ by simpa using δ.le_inf_mul x {z} {y}⟩ := by rfl

@[simp, grind =] theorem specQOrder_apply {X : Type v} (δ : QApproachSpace Q X) (x y : X) :
    specQOrder δ x y = δ x {y} := by rfl

theorem IsApproachContinuous.isQOrderPreserving {X : Type v} {Y : Type w}
    {δX : QApproachSpace Q X} {δY : QApproachSpace Q Y} {f : X → Y}
    (hf : IsApproachContinuous δX δY f) :
    IsQOrderPreserving (specQOrder δX) (specQOrder δY) f := by
  rw [isQOrderPreserving_iff]
  intro x y
  simpa [specQOrder_apply] using hf x {y}

variable (Q) in
/-- The specialization functor `Ω : Q-App ⥤ Q-Ord`. -/
def specFunctor : QAppCat.{u, v} Q ⥤ QOrdCat.{u, v} Q where
  obj X := QOrdCat.of (specQOrder X.str)
  map f := ⟨f.toFun, f.continuous_toFun.isQOrderPreserving⟩
  map_id _ := by ext x; simp; rfl
  map_comp _ _ := by ext x; simp; rfl

/-- The Alexandroff `Q`-approach structure `Γ(α)(x, A) = ⨆ a ∈ A, α(x, a)` associated with a
`Q`-order `α`. -/
def alexandroffApproach {X : Type v} (α : QOrder Q X) : QApproachSpace Q X where
  dist x A := ⨆ a ∈ A, α x a
  singleton_ge_one' x := by simpa using α.refl_ge_one x
  empty_eq_bot' _ := by simp
  union_eq_sup' _ _ _ := iSup_union
  le_inf_mul' x A B := by
    rw [mul_iSup_quantale, iSup_le_iff]
    intro b
    rw [mul_iSup_quantale, iSup_le_iff]
    intro hb
    calc
      (⨅ b' ∈ B, ⨆ a ∈ A, α b' a) * α x b ≤ (⨆ a ∈ A, α b a) * α x b :=
        mul_le_mul' (iInf₂_le b hb) le_rfl
      _ = ⨆ a, (⨆ _ : a ∈ A, α b a) * α x b := iSup_mul_quantale _ _
      _ ≤ ⨆ a ∈ A, α x a := iSup_le fun a ↦ by
        rw [iSup_mul_quantale]
        exact iSup_le fun ha ↦ le_iSup₂_of_le a ha (α.trans_mul_le x b a)

theorem alexandroffApproach_def {X : Type v} (α : QOrder Q X) :
    (alexandroffApproach α : X → Set X → Q) = fun x A ↦ ⨆ a ∈ A, α x a := by rfl

@[simp, grind =] theorem alexandroffApproach_apply {X : Type v} (α : QOrder Q X)
    (x : X) (A : Set X) :
    alexandroffApproach α x A = ⨆ a ∈ A, α x a := by rfl

@[simp, grind =] theorem specQOrder_alexandroffApproach {X : Type v} (α : QOrder Q X) :
    specQOrder (alexandroffApproach α) = α := by
  ext x y
  change (⨆ a ∈ ({y} : Set X), α x a) = α x y
  simp

theorem isApproachContinuous_alexandroffApproach_iff {X : Type v} {Y : Type w}
    {αX : QOrder Q X} {δY : QApproachSpace Q Y} {f : X → Y} :
    IsApproachContinuous (alexandroffApproach αX) δY f ↔
      IsQOrderPreserving αX (specQOrder δY) f := by
  constructor
  · intro hf
    simpa [specQOrder_alexandroffApproach] using hf.isQOrderPreserving
  · intro hf x A
    rw [alexandroffApproach_apply]
    refine iSup₂_le fun a ha ↦ (isQOrderPreserving_iff.mp hf x a).trans ?_
    rw [specQOrder_apply]
    exact δY.mono_set (Set.singleton_subset_iff.mpr (Set.mem_image_of_mem f ha)) (f x)

@[simp] theorem isApproachContinuous_alexandroffApproach_alexandroffApproach_iff
    {X : Type v} {Y : Type w} {αX : QOrder Q X} {αY : QOrder Q Y} {f : X → Y} :
    IsApproachContinuous (alexandroffApproach αX) (alexandroffApproach αY) f ↔
      IsQOrderPreserving αX αY f := by
  rw [isApproachContinuous_alexandroffApproach_iff, specQOrder_alexandroffApproach]

variable (Q) in
/-- The Alexandroff functor `Γ : Q-Ord ⥤ Q-App`, left adjoint to `Ω`. -/
def alexandroffFunctor : QOrdCat.{u, v} Q ⥤ QAppCat.{u, v} Q where
  obj X := QAppCat.of (alexandroffApproach X.str)
  map f := ⟨f.toFun, isApproachContinuous_alexandroffApproach_alexandroffApproach_iff.mpr f.map_rel⟩
  map_id X := QAppCat.hom_ext fun x ↦ QOrdCat.id_toFun X x
  map_comp f g := QAppCat.hom_ext fun x ↦ QOrdCat.comp_toFun f g x

variable (Q) in
/-- The adjunction `Γ ⊣ Ω` between `Q`-ordered sets and `Q`-approach spaces. -/
def alexandroffSpecAdjunction : alexandroffFunctor.{u, v} Q ⊣ specFunctor.{u, v} Q :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        { toFun := fun (f : QApproachHom (alexandroffApproach X.str) Y.str) ↦
            ({ toFun := f.toFun
               map_rel' := isApproachContinuous_alexandroffApproach_iff.mp f.continuous_toFun } :
              QOrderHom X.str (specQOrder Y.str))
          invFun := fun (g : QOrderHom X.str (specQOrder Y.str)) ↦
            ({ toFun := g.toFun
               continuous_toFun' := isApproachContinuous_alexandroffApproach_iff.mpr g.map_rel } :
              QApproachHom (alexandroffApproach X.str) Y.str)
          left_inv := fun _ ↦ QApproachHom.ext fun _ ↦ rfl
          right_inv := fun _ ↦ QOrderHom.ext rfl }
      homEquiv_naturality_left_symm := fun f g ↦
        QApproachHom.ext fun x ↦ QOrdCat.comp_toFun f g x
      homEquiv_naturality_right := fun _ _ ↦ by
        apply QOrdCat.hom_ext
        intro x
        rw [QOrdCat.comp_toFun]
        rfl }

variable (Q) in
/-- Fullness and faithfulness of the Alexandroff functor `Γ : Q-Ord ⥤ Q-App`. -/
def alexandroffFunctor_fullyFaithful : (alexandroffFunctor.{u, v} Q).FullyFaithful where
  preimage f :=
    ⟨f.toFun, isApproachContinuous_alexandroffApproach_alexandroffApproach_iff.mp
      f.continuous_toFun⟩
  map_preimage _ := QApproachHom.ext fun _ ↦ rfl
  preimage_map _ := QOrderHom.ext rfl

instance instFullAlexandroffFunctor : (alexandroffFunctor.{u, v} Q).Full :=
  (alexandroffFunctor_fullyFaithful Q).full

instance instFaithfulAlexandroffFunctor : (alexandroffFunctor.{u, v} Q).Faithful :=
  (alexandroffFunctor_fullyFaithful Q).faithful

/-- Every `Q`-approach structure on a carrier with at most two elements coincides with the
Alexandroff `Q`-approach structure of its specialization `Q`-order. -/
theorem eq_alexandroffApproach_specQOrder_of_card_le_two {X : Type v} (δ : QApproachSpace Q X)
    (hX : ∀ x y z : X, x = y ∨ x = z ∨ y = z) :
    δ = alexandroffApproach (specQOrder δ) := by
  ext x A
  by_cases hA : A.Nonempty
  · rcases hA with ⟨a₁, ha₁⟩
    by_cases hsub : ∀ a ∈ A, a = a₁
    · have hA_eq : A = {a₁} :=
        Set.Subset.antisymm (fun a ha ↦ Set.mem_singleton_iff.mpr (hsub a ha))
          (Set.singleton_subset_iff.mpr ha₁)
      subst hA_eq
      simp
    · push Not at hsub
      rcases hsub with ⟨a₂, ha₂, hne⟩
      have hA_eq : A = {a₁} ∪ {a₂} := by
        refine Set.Subset.antisymm (fun z hz ↦ ?_)
          (Set.union_subset (Set.singleton_subset_iff.mpr ha₁)
            (Set.singleton_subset_iff.mpr ha₂))
        rcases hX a₁ a₂ z with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact Or.inl (Set.mem_singleton a₁)
        · exact Or.inr (Set.mem_singleton a₂)
      rw [hA_eq, δ.union_eq_sup, (alexandroffApproach (specQOrder δ)).union_eq_sup]
      simp
  · rw [Set.not_nonempty_iff_eq_empty.mp hA]
    simp

end SpecializationAdjunction

/-! ### Separation, subspaces, and injectivity -/

section SubspacesAndInjectivity

variable {Q : Type u} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
variable {X : Type v} {Y : Type w}

/-- A `Q`-approach space is separated if its specialization `Q`-order is separated. -/
def QApproachSpace.IsSeparated (δ : QApproachSpace Q X) : Prop :=
  (specQOrder δ).IsSeparated

theorem QApproachSpace.isSeparated_def (δ : QApproachSpace Q X) :
    δ.IsSeparated = (specQOrder δ).IsSeparated := by rfl

@[simp, grind =] theorem QApproachSpace.isSeparated_iff {δ : QApproachSpace Q X} :
    δ.IsSeparated ↔ ∀ ⦃x y : X⦄, (1 : Q) ≤ δ x {y} → (1 : Q) ≤ δ y {x} → x = y := by
  rw [QApproachSpace.isSeparated_def, QOrder.isSeparated_iff]
  rfl

/-- The subspace `Q`-approach structure induced on `S : Set X` by restricting `δ` along
`Subtype.val`. -/
def subspaceApproach (δ : QApproachSpace Q X) (S : Set X) : QApproachSpace Q S where
  dist y B := δ y.1 (Subtype.val '' B)
  singleton_ge_one' y := by simpa using δ.singleton_ge_one y.1
  empty_eq_bot' y := by simp
  union_eq_sup' y B₁ B₂ := by rw [Set.image_union, δ.union_eq_sup]
  le_inf_mul' y B₁ B₂ := by
    have hinf : (⨅ b ∈ B₂, δ b.1 (Subtype.val '' B₁)) ≤
        ⨅ x ∈ Subtype.val '' B₂, δ x (Subtype.val '' B₁) :=
      le_iInf₂ fun _ hx ↦ by rcases hx with ⟨b, hb, rfl⟩; exact iInf₂_le b hb
    exact (mul_le_mul' hinf le_rfl).trans (δ.le_inf_mul y.1 (Subtype.val '' B₁) (Subtype.val '' B₂))

theorem subspaceApproach_def (δ : QApproachSpace Q X) (S : Set X) :
    (subspaceApproach δ S : S → Set S → Q) = fun y B ↦ δ y.1 (Subtype.val '' B) := by rfl

@[simp, grind =] theorem subspaceApproach_apply (δ : QApproachSpace Q X) (S : Set X)
    (y : S) (B : Set S) :
    subspaceApproach δ S y B = δ y.1 (Subtype.val '' B) := by rfl

theorem specQOrder_subspaceApproach_apply (δ : QApproachSpace Q X) (S : Set X)
    (x y : S) :
    specQOrder (subspaceApproach δ S) x y = specQOrder δ x.1 y.1 := by
  simp

theorem subspaceApproach_val_isApproachContinuous (δ : QApproachSpace Q X) (S : Set X) :
    IsApproachContinuous (subspaceApproach δ S) δ Subtype.val := by
  intro y B
  simp

/-- Initial universal property of a subspace `Q`-approach structure. -/
theorem isApproachContinuous_subspaceApproach_iff {W : Type w} {δW : QApproachSpace Q W}
    {δ : QApproachSpace Q X} {S : Set X} {g : W → S} :
    IsApproachContinuous δW (subspaceApproach δ S) g ↔
      IsApproachContinuous δW δ (Subtype.val ∘ g) := by
  simp [isApproachContinuous_iff, Set.image_image]

/-- A `Q`-approach space `(Z, δZ)` is injective in `Q-App` if every continuous map from a subspace
of any `Q`-approach space `(X, δX)` in the same universe extends continuously to `X`. -/
def QApproachSpace.IsInjective {Z : Type v} (δZ : QApproachSpace Q Z) : Prop :=
  ∀ ⦃X : Type v⦄ (δX : QApproachSpace Q X) (S : Set X) (f : S → Z),
    IsApproachContinuous (subspaceApproach δX S) δZ f →
      ∃ fBar : X → Z, IsApproachContinuous δX δZ fBar ∧ ∀ y : S, fBar y.1 = f y

theorem QApproachSpace.isInjective_def {Z : Type v} (δZ : QApproachSpace Q Z) :
    δZ.IsInjective = ∀ ⦃X : Type v⦄ (δX : QApproachSpace Q X) (S : Set X) (f : S → Z),
      IsApproachContinuous (subspaceApproach δX S) δZ f →
        ∃ fBar : X → Z, IsApproachContinuous δX δZ fBar ∧ ∀ y : S, fBar y.1 = f y := by rfl

/-- Injectivity of `Q`-approach spaces is closed under retracts. -/
theorem QApproachSpace.IsInjective.of_retract {Z W : Type v} {δZ : QApproachSpace Q Z}
    {δW : QApproachSpace Q W} (hW : δW.IsInjective) {s : Z → W} {r : W → Z}
    (hs : IsApproachContinuous δZ δW s) (hr : IsApproachContinuous δW δZ r)
    (hrs : ∀ z : Z, r (s z) = z) : δZ.IsInjective := by
  intro X δX S f hf
  obtain ⟨gBar, hgBar, hge⟩ := hW δX S (s ∘ f) (hs.comp hf)
  exact ⟨r ∘ gBar, hr.comp hgBar, fun y ↦ by simp [Function.comp_apply, hge y, hrs (f y)]⟩

end SubspacesAndInjectivity

@[simp] theorem specQOrder_spaceK (Q : Type u) [CommMonoid Q] [CompleteLinearOrder Q]
    [IsQuantale Q] : specQOrder (spaceK Q) = alphaR Q := by
  ext x y
  rw [specQOrder_apply, alphaR_apply, spaceK_singleton]

theorem spaceK_isSeparated (Q : Type u) [CommMonoid Q] [CompleteLinearOrder Q] [IsQuantale Q] :
    (spaceK Q).IsSeparated := by
  rw [QApproachSpace.isSeparated_def, specQOrder_spaceK]
  exact alphaR_isSeparated Q

end Papers.arxiv_2102_02939
