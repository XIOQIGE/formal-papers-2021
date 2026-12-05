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

public import PaperLib.Order.Frame.Regular
public import PaperLib.Order.Lattice.ContinuousTNorm
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Creates
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Monad.Monadicity
public import Papers.arxiv_2102_02939.ForwardCauchy
public import Papers.arxiv_2102_02939.QuantaleOrder
public import Papers.arxiv_2102_02939.UnitDomain

/-!
# The Category `[0,1]-ConLat`: Retracts, Completeness, Congruence Kernels, and Split Coequalizers

This module formalizes the category `[0,1]-ConLat` of continuous `[0,1]`-lattices and
`[0,1]`-Scott continuous right adjoints over a continuous t-norm quantale
`Order.TNormQuantale T.toTNorm`. We establish closure of `[0,1]`-domains and continuous
`[0,1]`-lattices under `[0,1]`-Scott continuous retracts, preservation and reflection of
continuous `[0,1]`-lattices along surjective and injective `[0,1]`-Scott continuous right
adjoints, `[0,1]`-Scott continuous kernel operators, arbitrary products and equalizers in
`[0,1]-ConLat` (hence categorical completeness and limit preservation by the forgetful functor to
`Set`), cotensor characterizations, the repaired congruence kernel-operator lemma together with
explicit Łukasiewicz counterexamples when reflexivity or transitivity is omitted, and creation of
split coequalizers by the forgetful functor `[0,1]-ConLat ⥤ Type u`. All results are proved under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_02939

open CategoryTheory CategoryTheory.Limits
open scoped Quantale

universe u v

/-! ### Left adjoints are `[0,1]`-Scott continuous, retracts, and kernel operators -/

section RetractsAndKernels

variable {T : Order.ContinuousTNorm} {X : Type u} {Y : Type v}

/-- Every enriched left adjoint preserves all existing weighted suprema. -/
theorem IsQAdjunction.preserves_isWeightedSup {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] {A B : Type*} {αA : QOrder Q A} {αB : QOrder Q B} {f : A → B} {g : B → A}
    (hfg : IsQAdjunction αA αB f g) {φ : Weight αA} {a : A} (ha : IsWeightedSup αA φ a) :
    IsWeightedSup αB (weightMap f hfg.left_isQOrderPreserving φ) (f a) := by
  rw [isWeightedSup_iff]; intro b
  rw [isQAdjunction_iff_eq.mp hfg a b, isWeightedSup_iff.mp ha (g b),
    show yonedaWeight αA (g b) =
      weightPullback f hfg.left_isQOrderPreserving (yonedaWeight αB b) from by
        apply Weight.ext; funext z
        rw [yonedaWeight_apply, weightPullback_apply, yonedaWeight_apply,
          isQAdjunction_iff_eq.mp hfg z b],
    ← isQAdjunction_iff_eq.mp
      (weightMap_weightPullback_isQAdjunction f hfg.left_isQOrderPreserving)]

/-- Every enriched left adjoint between `[0,1]`-ordered sets is `[0,1]`-Scott continuous. -/
theorem IsQAdjunction.left_isQScottContinuous {αX : QOrder (Order.TNormQuantale T.toTNorm) X}
    {αY : QOrder (Order.TNormQuantale T.toTNorm) Y} {f : X → Y} {g : Y → X}
    (hfg : IsQAdjunction αX αY f g) : IsQScottContinuous αX αY f := by
  rw [isQScottContinuous_def]; refine ⟨hfg.left_isQOrderPreserving, fun φ a ha ↦ ?_⟩
  rw [dWeightMap_toWeight]; exact hfg.preserves_isWeightedSup ha

/-- Every retract of a `[0,1]`-domain via `[0,1]`-Scott continuous maps is a `[0,1]`-domain. -/
theorem retract_isUnitDomain {αX : QOrder (Order.TNormQuantale T.toTNorm) X}
    {αY : QOrder (Order.TNormQuantale T.toTNorm) Y} (hX : IsUnitDomain αX)
    {s : Y → X} {r : X → Y} (hs : IsQScottContinuous αY αX s)
    (hr : IsQScottContinuous αX αY r) (hrs : ∀ y : Y, r (s y) = y) : IsUnitDomain αY := by
  have hs_pres := hs.isQOrderPreserving; have hr_pres := hr.isQOrderPreserving
  have hhom_s : ∀ y₁ y₂ : Y, αX (s y₁) (s y₂) = αY y₁ y₂ := fun y₁ y₂ ↦ le_antisymm
    ((isQOrderPreserving_iff.mp hr_pres (s y₁) (s y₂)).trans_eq (by rw [hrs y₁, hrs y₂]))
    (isQOrderPreserving_iff.mp hs_pres y₁ y₂)
  have hsepY : αY.IsSeparated := QOrder.isSeparated_iff.mpr fun y₁ y₂ h₁₂ h₂₁ ↦ by
    have hse : s y₁ = s y₂ := QOrder.isSeparated_iff.mp hX.isSeparated
      ((hhom_s y₁ y₂).symm ▸ h₁₂) ((hhom_s y₂ y₁).symm ▸ h₂₁)
    rw [← hrs y₁, ← hrs y₂, hse]
  have hr_sc := (isQScottContinuous_def αX αY r ▸ hr).2
  have hs_sc := (isQScottContinuous_def αY αX s ▸ hs).2
  have hmap_rs : ∀ φ : ForwardCauchyWeight αY,
      dWeightMap r hr_pres (dWeightMap s hs_pres φ) = φ := fun φ ↦ by
    rw [← dWeightMap_comp hs_pres hr_pres φ]
    refine (?_ : dWeightMap (r ∘ s) (hr_pres.comp hs_pres) φ =
      dWeightMap _root_.id (IsQOrderPreserving.id αY) φ).trans (dWeightMap_id φ)
    apply ForwardCauchyWeight.ext; apply Weight.ext; funext z
    rw [dWeightMap_toWeight, dWeightMap_toWeight, weightMap_apply, weightMap_apply]
    simp_rw [Function.comp_apply, hrs]; rfl
  have hdcY : IsDCocomplete αY := isDCocomplete_def αY ▸ fun φ ↦ by
    let a := dSup αX hX.isDCocomplete (dWeightMap s hs_pres φ)
    have hsup := hr_sc (dWeightMap s hs_pres φ) a
      (dSup_isWeightedSup αX hX.isDCocomplete (dWeightMap s hs_pres φ))
    exact ⟨r a, by rwa [hmap_rs φ] at hsup⟩
  let dY : Y → ForwardCauchyWeight αY := fun y ↦ dWeightMap r hr_pres (unitDomainDWeight hX (s y))
  rw [isUnitDomain_def]
  refine ⟨hsepY, hdcY, dY, isQAdjunction_iff_eq.mpr fun y φ ↦ le_antisymm ?_ ?_⟩
  · have hdY_sup : IsWeightedSup αY (dY y).toWeight y := by
      have hsup := hr_sc (unitDomainDWeight hX (s y)) (s y) (isWeightedSup_unitDomainDWeight hX _)
      rwa [hrs y] at hsup
    rw [isWeightedSup_iff.mp hdY_sup (dSup αY hdcY φ), dWeightOrder_apply, weightOrder_apply,
      weightOrder_apply]
    refine le_iInf fun u ↦ (iInf_le _ u).trans ?_; rw [yonedaWeight_apply]
    exact mul_le_iff_le_rightMulResiduation.mp
      (((mul_le_iff_le_rightMulResiduation (p := (dY y).toWeight u)
        (q := (dY y).toWeight u ⇨ᵣ φ u) (r := φ u)).mpr le_rfl).trans
        ((dSup_isWeightedSup αY hdcY φ).le_hom u))
  · have hs_dSup_eq : s (dSup αY hdcY φ) = dSup αX hX.isDCocomplete (dWeightMap s hs_pres φ) :=
      (hs_sc φ (dSup αY hdcY φ) (dSup_isWeightedSup αY hdcY φ)).eq_dSup hX.isSeparated
        hX.isDCocomplete
    calc αY y (dSup αY hdcY φ)
        = αX (s y) (dSup αX hX.isDCocomplete (dWeightMap s hs_pres φ)) := by
            rw [← hhom_s, hs_dSup_eq]
      _ = dWeightOrder αX (unitDomainDWeight hX (s y)) (dWeightMap s hs_pres φ) :=
            (isQAdjunction_iff_eq.mp (unitDomainDWeight_isQAdjunction hX) (s y) _).symm
      _ ≤ dWeightOrder αY (dY y) (dWeightMap r hr_pres (dWeightMap s hs_pres φ)) :=
            isQOrderPreserving_iff.mp (dWeightMap_isQOrderPreserving r hr_pres) _ _
      _ = dWeightOrder αY (dY y) φ := by rw [hmap_rs φ]

/-- Every retract of a continuous `[0,1]`-lattice via `[0,1]`-Scott continuous maps is a continuous
`[0,1]`-lattice. -/
theorem retract_isContinuousUnitLattice {αX : QOrder (Order.TNormQuantale T.toTNorm) X}
    {αY : QOrder (Order.TNormQuantale T.toTNorm) Y} (hX : IsContinuousUnitLattice αX)
    {s : Y → X} {r : X → Y} (hs : IsQScottContinuous αY αX s)
    (hr : IsQScottContinuous αX αY r) (hrs : ∀ y : Y, r (s y) = y) : IsContinuousUnitLattice αY :=
  isContinuousUnitLattice_iff.mpr
    ⟨retract_isCompleteQLattice hX.isCompleteQLattice hs.isQOrderPreserving hr.isQOrderPreserving
      hrs, retract_isUnitDomain hX.isUnitDomain hs hr hrs⟩

private theorem adjunction_counit_unit_right {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] {A B : Type*} {αA : QOrder Q A} {αB : QOrder Q B}
    (hsepB : αB.IsSeparated) {f : B → A} {g : A → B} (hfg : IsQAdjunction αB αA f g) (x : A) :
    g (f (g x)) = g x := by
  have h1 : (1 : Q) ≤ αB (g x) (g (f (g x))) := by
    rw [← isQAdjunction_iff_eq.mp hfg (g x) (f (g x))]; exact αA.refl_ge_one (f (g x))
  have hunit : (1 : Q) ≤ αA (f (g x)) x := by
    rw [isQAdjunction_iff_eq.mp hfg (g x) x]; exact αB.refl_ge_one (g x)
  exact QOrder.isSeparated_iff.mp hsepB
    (hunit.trans (isQOrderPreserving_iff.mp hfg.right_isQOrderPreserving (f (g x)) x)) h1

/-- A surjective `[0,1]`-Scott continuous right adjoint between separated `[0,1]`-ordered sets
preserves being a continuous `[0,1]`-lattice. -/
theorem isContinuousUnitLattice_of_surjective_rightAdjoint
    {αX : QOrder (Order.TNormQuantale T.toTNorm) X} {αY : QOrder (Order.TNormQuantale T.toTNorm) Y}
    (hsepY : αY.IsSeparated) (hX : IsContinuousUnitLattice αX) {f : Y → X} {g : X → Y}
    (hg : IsQScottContinuous αX αY g) (hfg : IsQAdjunction αY αX f g)
    (hsurj : Function.Surjective g) : IsContinuousUnitLattice αY :=
  retract_isContinuousUnitLattice hX hfg.left_isQScottContinuous hg fun y ↦ by
    obtain ⟨x, rfl⟩ := hsurj y; exact adjunction_counit_unit_right hsepY hfg x

/-- An injective `[0,1]`-Scott continuous right adjoint between separated `[0,1]`-ordered sets
reflects being a continuous `[0,1]`-lattice. -/
theorem isContinuousUnitLattice_of_injective_rightAdjoint
    {αX : QOrder (Order.TNormQuantale T.toTNorm) X} {αY : QOrder (Order.TNormQuantale T.toTNorm) Y}
    (hY : IsContinuousUnitLattice αY) {f : Y → X} {g : X → Y} (hg : IsQScottContinuous αX αY g)
    (hfg : IsQAdjunction αY αX f g) (hinj : Function.Injective g) : IsContinuousUnitLattice αX :=
  retract_isContinuousUnitLattice hY hg hfg.left_isQScottContinuous fun x ↦
    hinj (adjunction_counit_unit_right hY.isUnitDomain.isSeparated hfg x)

/-- Induced `[0,1]`-order on any subset `S : Set X`. -/
def subsetQOrder (α : QOrder (Order.TNormQuantale T.toTNorm) X) (S : Set X) :
    QOrder (Order.TNormQuantale T.toTNorm) S :=
  ⟨fun a b ↦ α a.1 b.1, fun a ↦ α.refl_ge_one a.1, fun a b c ↦ α.trans_mul_le a.1 b.1 c.1⟩

@[simp, grind =] theorem subsetQOrder_apply (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (S : Set X) (a b : S) : subsetQOrder α S a b = α a.1 b.1 := by rfl

theorem subsetQOrder_isSeparated {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    (hsep : α.IsSeparated) (S : Set X) : (subsetQOrder α S).IsSeparated :=
  QOrder.isSeparated_iff.mpr fun _ _ h₁ h₂ ↦ Subtype.ext (QOrder.isSeparated_iff.mp hsep h₁ h₂)

theorem subsetInclusion_isQOrderPreserving (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (S : Set X) : IsQOrderPreserving (subsetQOrder α S) α Subtype.val :=
  isQOrderPreserving_iff.mpr fun _ _ ↦ le_rfl

private theorem subsetCorestrict_isQScottContinuous {A B : Type*}
    {αA : QOrder (Order.TNormQuantale T.toTNorm) A} {αB : QOrder (Order.TNormQuantale T.toTNorm) B}
    {S : Set B} {h : A → B} (hh : IsQScottContinuous αA αB h) (hmem : ∀ a : A, h a ∈ S) :
    IsQScottContinuous αA (subsetQOrder αB S) (fun a ↦ ⟨h a, hmem a⟩) := by
  let hS : A → S := fun a ↦ ⟨h a, hmem a⟩
  have hpres : IsQOrderPreserving αA (subsetQOrder αB S) hS :=
    isQOrderPreserving_iff.mpr fun a₁ a₂ ↦ isQOrderPreserving_iff.mp hh.isQOrderPreserving a₁ a₂
  rw [isQScottContinuous_def]; have hh_sc := (isQScottContinuous_def αA αB h ▸ hh).2
  refine ⟨hpres, fun φ a ha ↦ isWeightedSup_iff.mpr fun b ↦ ?_⟩
  rw [subsetQOrder_apply, isWeightedSup_iff.mp (hh_sc φ a ha) b.1, dWeightMap_toWeight,
    dWeightMap_toWeight,
    isQAdjunction_iff_eq.mp (weightMap_weightPullback_isQAdjunction h hh.isQOrderPreserving),
    isQAdjunction_iff_eq.mp (weightMap_weightPullback_isQAdjunction hS hpres)]
  refine congrArg (weightOrder αA φ.toWeight) ?_; apply Weight.ext; funext z
  rw [weightPullback_apply, yonedaWeight_apply, weightPullback_apply, yonedaWeight_apply,
    subsetQOrder_apply]

/-- A kernel operator on a `[0,1]`-ordered set is an idempotent, inflationary-below (`k x ≤₀ x`)
`[0,1]`-order-preserving map `k : X → X`. -/
def IsKernelOperator (α : QOrder (Order.TNormQuantale T.toTNorm) X) (k : X → X) : Prop :=
  IsQOrderPreserving α α k ∧ (∀ x : X, k (k x) = k x) ∧
    ∀ x : X, (1 : Order.TNormQuantale T.toTNorm) ≤ α (k x) x

theorem isKernelOperator_def (α : QOrder (Order.TNormQuantale T.toTNorm) X) (k : X → X) :
    IsKernelOperator α k = (IsQOrderPreserving α α k ∧ (∀ x : X, k (k x) = k x) ∧
      ∀ x : X, (1 : Order.TNormQuantale T.toTNorm) ≤ α (k x) x) := by rfl

@[simp, grind =] theorem isKernelOperator_iff {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    {k : X → X} : IsKernelOperator α k ↔ IsQOrderPreserving α α k ∧ (∀ x : X, k (k x) = k x) ∧
      ∀ x : X, (1 : Order.TNormQuantale T.toTNorm) ≤ α (k x) x := Iff.rfl

/-- Corestriction `x ↦ ⟨k x, ...⟩` of a map `k : X → X` onto `Set.range k`. -/
def kernelRangeMap (k : X → X) (x : X) : Set.range k := ⟨k x, x, rfl⟩

@[simp, grind =] theorem kernelRangeMap_coe (k : X → X) (x : X) : (kernelRangeMap k x : X) = k x :=
  by rfl

theorem kernelRangeMap_surjective (k : X → X) : Function.Surjective (kernelRangeMap k) :=
  fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩

theorem IsKernelOperator.fix_of_mem_range {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    {k : X → X} (hk : IsKernelOperator α k) (a : Set.range k) : k a.1 = a.1 :=
  let ⟨_, x, hx⟩ := a; hx ▸ hk.2.1 x

theorem IsKernelOperator.kernelRangeMap_subtype_val {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    {k : X → X} (hk : IsKernelOperator α k) (a : Set.range k) : kernelRangeMap k a.1 = a :=
  Subtype.ext (hk.fix_of_mem_range a)

/-- If `k` is a kernel operator on `X`, then `kernelRangeMap k : X → Set.range k` is right adjoint
to the inclusion `Subtype.val : Set.range k → X`. -/
theorem IsKernelOperator.isQAdjunction_range {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    {k : X → X} (hk : IsKernelOperator α k) :
    IsQAdjunction (subsetQOrder α (Set.range k)) α Subtype.val (kernelRangeMap k) := by
  rw [isQAdjunction_iff_eq]; intro a x; rw [subsetQOrder_apply, kernelRangeMap_coe]
  exact le_antisymm
    ((isQOrderPreserving_iff.mp hk.1 a.1 x).trans_eq (by rw [hk.fix_of_mem_range a]))
    ((one_mul _).symm.trans_le ((mul_le_mul' (hk.2.2 x) le_rfl).trans (α.trans_mul_le _ _ _)))

theorem IsKernelOperator.kernelRangeMap_isQScottContinuous
    {α : QOrder (Order.TNormQuantale T.toTNorm) X} {k : X → X} (_hk : IsKernelOperator α k)
    (hsc : IsQScottContinuous α α k) :
    IsQScottContinuous α (subsetQOrder α (Set.range k)) (kernelRangeMap k) :=
  subsetCorestrict_isQScottContinuous hsc Set.mem_range_self

/-- If `X` is a continuous `[0,1]`-lattice and `k : X → X` is a `[0,1]`-Scott continuous kernel
operator, then `Set.range k` is a continuous `[0,1]`-lattice. -/
theorem IsKernelOperator.range_isContinuousUnitLattice
    {α : QOrder (Order.TNormQuantale T.toTNorm) X} (hX : IsContinuousUnitLattice α)
    {k : X → X} (hk : IsKernelOperator α k) (hsc : IsQScottContinuous α α k) :
    IsContinuousUnitLattice (subsetQOrder α (Set.range k)) :=
  isContinuousUnitLattice_of_surjective_rightAdjoint
    (subsetQOrder_isSeparated hX.isUnitDomain.isSeparated (Set.range k)) hX
    (hk.kernelRangeMap_isQScottContinuous hsc) hk.isQAdjunction_range (kernelRangeMap_surjective k)

end RetractsAndKernels

/-! ### The category `[0,1]-ConLat` and its forgetful functor to `Type u` -/

/-- Bundled morphism in `[0,1]-ConLat`: a `[0,1]`-Scott continuous map `g : X → Y` possessing a
left adjoint `f : Y → X`. -/
@[ext]
structure ConLatHom {T : Order.ContinuousTNorm} {X : Type u} {Y : Type v}
    (αX : QOrder (Order.TNormQuantale T.toTNorm) X)
    (αY : QOrder (Order.TNormQuantale T.toTNorm) Y) where
  /-- Underlying function `X → Y`. -/
  toFun : X → Y
  /-- `[0,1]`-Scott continuity of `toFun`. -/
  scottContinuous' : IsQScottContinuous αX αY toFun
  /-- Existence of an enriched left adjoint `f : Y → X`. -/
  hasLeftAdjoint' : ∃ f : Y → X, IsQAdjunction αY αX f toFun

/-- The category `[0,1]-ConLat` of continuous `[0,1]`-lattices and `[0,1]`-Scott continuous right
adjoints. -/
structure ConLatCat (T : Order.ContinuousTNorm) : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- The `[0,1]`-order structure on `carrier`. -/
  str : QOrder (Order.TNormQuantale T.toTNorm) carrier
  /-- Proof that `str` is a continuous `[0,1]`-lattice. -/
  isContinuousUnitLattice' : IsContinuousUnitLattice str

section ConLatCategory

variable {T : Order.ContinuousTNorm}

section ConLatHomAPI

variable {X : Type u} {Y : Type v} {αX : QOrder (Order.TNormQuantale T.toTNorm) X}
  {αY : QOrder (Order.TNormQuantale T.toTNorm) Y}

instance instCoeFunConLatHom : CoeFun (ConLatHom αX αY) (fun _ ↦ X → Y) := ⟨ConLatHom.toFun⟩

@[simp] theorem ConLatHom.mk_apply (g : X → Y) (hg : IsQScottContinuous αX αY g)
    (hadj : ∃ f : Y → X, IsQAdjunction αY αX f g) (x : X) :
    (ConLatHom.mk g hg hadj : ConLatHom αX αY) x = g x := by rfl

theorem ConLatHom.scottContinuous (g : ConLatHom αX αY) : IsQScottContinuous αX αY g :=
  g.scottContinuous'

theorem ConLatHom.isQOrderPreserving (g : ConLatHom αX αY) : IsQOrderPreserving αX αY g :=
  g.scottContinuous'.isQOrderPreserving

theorem ConLatHom.hasLeftAdjoint (g : ConLatHom αX αY) : ∃ f : Y → X, IsQAdjunction αY αX f g :=
  g.hasLeftAdjoint'

/-- Identity morphism in `[0,1]-ConLat`. -/
@[expose] def ConLatHom.id (α : QOrder (Order.TNormQuantale T.toTNorm) X) : ConLatHom α α :=
  ⟨_root_.id, IsQScottContinuous.id α, ⟨_root_.id, IsQAdjunction.id α⟩⟩

/-- Composition of `[0,1]`-Scott continuous right adjoints. -/
@[expose] def ConLatHom.comp {Z : Type*} {αZ : QOrder (Order.TNormQuantale T.toTNorm) Z}
    (h : ConLatHom αY αZ) (g : ConLatHom αX αY) : ConLatHom αX αZ where
  toFun := h.toFun ∘ g.toFun
  scottContinuous' := h.scottContinuous.comp g.scottContinuous
  hasLeftAdjoint' :=
    let ⟨f_g, hfg⟩ := g.hasLeftAdjoint; let ⟨f_h, hfh⟩ := h.hasLeftAdjoint
    ⟨f_g ∘ f_h, hfh.comp hfg⟩

end ConLatHomAPI

instance instCoeSortConLatCat : CoeSort (ConLatCat.{u} T) (Type u) := ⟨ConLatCat.carrier⟩

theorem ConLatCat.isContinuousUnitLattice (L : ConLatCat.{u} T) : IsContinuousUnitLattice L.str :=
  L.isContinuousUnitLattice'

theorem ConLatCat.isCompleteQLattice (L : ConLatCat.{u} T) : IsCompleteQLattice L.str :=
  L.isContinuousUnitLattice.isCompleteQLattice

theorem ConLatCat.isUnitDomain (L : ConLatCat.{u} T) : IsUnitDomain L.str :=
  L.isContinuousUnitLattice.isUnitDomain

theorem ConLatCat.isSeparated (L : ConLatCat.{u} T) : L.str.IsSeparated :=
  L.isUnitDomain.isSeparated

instance instCategoryConLatCat : Category.{u} (ConLatCat.{u} T) where
  Hom X Y := ConLatHom X.str Y.str
  id X := ConLatHom.id X.str
  comp f g := g.comp f

@[simp] theorem ConLatCat.id_toFun (X : ConLatCat.{u} T) (x : X) : (𝟙 X : X ⟶ X).toFun x = x :=
  by rfl

@[simp] theorem ConLatCat.comp_toFun {X Y Z : ConLatCat.{u} T} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g : X ⟶ Z).toFun x = g.toFun (f.toFun x) := by rfl

@[ext] theorem ConLatCat.hom_ext {X Y : ConLatCat.{u} T} {f g : X ⟶ Y}
    (h : ∀ x : X, f.toFun x = g.toFun x) : f = g := ConLatHom.ext (funext h)

/-- Forgetful functor `[0,1]-ConLat ⥤ Type u`. -/
@[expose] def forgetConLat (T : Order.ContinuousTNorm) : ConLatCat.{u} T ⥤ Type u :=
  { obj := fun X ↦ X.carrier, map := fun f ↦ TypeCat.ofHom f.toFun }

@[simp] theorem forgetConLat_obj (X : ConLatCat.{u} T) :
    (forgetConLat.{u} T).obj X = X.carrier := by rfl

@[simp] theorem forgetConLat_map_apply {X Y : ConLatCat.{u} T} (f : X ⟶ Y) (x : X) :
    (forgetConLat.{u} T).map f x = f.toFun x := by rfl

instance instFaithfulForgetConLat : (forgetConLat.{u} T).Faithful where
  map_injective h := ConLatCat.hom_ext fun x ↦ ConcreteCategory.congr_hom h x

/-- The forgetful functor `[0,1]-ConLat ⥤ Type u` reflects isomorphisms: every bijective
`[0,1]`-Scott continuous right adjoint between continuous `[0,1]`-lattices is an isomorphism in
`[0,1]-ConLat`. -/
instance instReflectsIsomorphismsForgetConLat : (forgetConLat.{u} T).ReflectsIsomorphisms where
  reflects {X Y} g hg_iso := by
    have hbij := (isIso_iff_bijective ((forgetConLat.{u} T).map g)).mp hg_iso
    obtain ⟨f, hfg⟩ := g.hasLeftAdjoint
    have hgf : ∀ y : Y, g.toFun (f y) = y := fun y ↦ by
      obtain ⟨x, rfl⟩ := hbij.2 y; exact adjunction_counit_unit_right Y.isSeparated hfg x
    have hfg_id : ∀ x : X, f (g.toFun x) = x := fun x ↦
      hbij.1 (adjunction_counit_unit_right Y.isSeparated hfg x)
    exact ⟨⟨⟨f, hfg.left_isQScottContinuous, g.toFun, isQAdjunction_iff_eq.mpr fun x y ↦
      le_antisymm ((isQOrderPreserving_iff.mp hfg.left_isQOrderPreserving _ _).trans_eq
        (by rw [hfg_id x]))
        ((isQOrderPreserving_iff.mp g.isQOrderPreserving _ _).trans_eq (by rw [hgf y]))⟩,
      ConLatCat.hom_ext hfg_id, ConLatCat.hom_ext hgf⟩⟩

end ConLatCategory

/-! ### Products, equalizers, and completeness of `[0,1]-ConLat` -/

section LimitsAndProducts

variable {T : Order.ContinuousTNorm}

private theorem tnormQuantale_biSup_Iio_eq' (p : Order.TNormQuantale T.toTNorm) :
    (⨆ q ∈ Set.Iio p, q) = p := by
  refine le_antisymm (iSup₂_le fun _ hq ↦ hq.le) ?_; by_contra! hlt
  obtain ⟨m, hsm, hmp⟩ := exists_between (Order.TNormQuantale.val_lt_val_iff.mpr hlt)
  exact not_lt_of_ge (Order.TNormQuantale.val_le_val_iff.mpr
    (le_iSup₂ (f := fun (q : Order.TNormQuantale T.toTNorm) (_ : q ∈ Set.Iio p) ↦ q)
      ⟨m⟩ (Order.TNormQuantale.val_lt_val_iff.mp hmp))) hsm

/-- Ideal characterization of continuous `[0,1]`-lattices whose underlying lattice is continuous:
`α x (⨆ D) = ⨅_{y ≪ x} ⨆_{d ∈ D} α y d` for every ideal `D` of `UnderlyingOrder α`. -/
theorem isContinuousUnitLattice_iff_hom_idealSup {X : Type u}
    {α : QOrder (Order.TNormQuantale T.toTNorm) X} (h : IsCompleteQLattice α)
    [Order.IsContinuousPreorder (UnderlyingOrder α)] :
    IsContinuousUnitLattice α ↔
      ∀ (x : X) (D : Order.Ideal (UnderlyingOrder α)),
        α x (qSetSup α h (UnderlyingOrder.val '' (D : Set (UnderlyingOrder α)))) =
          ⨅ y ∈ {y : UnderlyingOrder α | Order.WayBelow y ⟨x⟩}, ⨆ d ∈ D, α y.val d.val := by
  rw [isContinuousUnitLattice_iff_hom_dSup h]; let hdc := h.isQCocomplete.isDCocomplete
  refine ⟨fun hhom x D ↦ ?_, fun hideal x φ ↦ ?_⟩
  · let S : Set (UnderlyingOrder α) := D
    let φ := directedSetDWeight α S D.nonempty D.directed
    let a := qSetSup α h (UnderlyingOrder.val '' S)
    have hhom_eq : ∀ y : X, α (dSup α hdc φ) y = α a y := fun y ↦ by
      rw [dSup_hom, weightOrder_apply, hom_qSetSup]
      simp_rw [show ∀ z : X, (φ.toWeight z ⇨ᵣ yonedaWeight α y z) =
          ⨅ b ∈ S, α z b.val ⇨ᵣ α z y from fun z ↦ by
        rw [yonedaWeight_apply, directedSetDWeight_apply]; simp only [iSup_rightMulResiduation]]
      rw [show (⨅ z : X, ⨅ b ∈ S, α z b.val ⇨ᵣ α z y) = ⨅ b ∈ S, ⨅ z : X, α z b.val ⇨ᵣ α z y from
        le_antisymm (le_iInf₂ fun b hb ↦ le_iInf fun z ↦ iInf_le_of_le z (iInf₂_le b hb))
          (le_iInf fun z ↦ le_iInf₂ fun b hb ↦ iInf₂_le_of_le b hb (iInf_le _ z))]
      exact le_antisymm
        (le_iInf₂ fun _ hw ↦ by
          rcases hw with ⟨b, hb, rfl⟩
          have hy := weightOrder_yonedaWeight_yonedaWeight α b.val y; rw [weightOrder_apply] at hy
          exact (iInf₂_le b hb).trans_eq (by simpa only [yonedaWeight_apply] using hy))
        (le_iInf₂ fun b hb ↦ by
          have hy := weightOrder_yonedaWeight_yonedaWeight α b.val y; rw [weightOrder_apply] at hy
          exact (iInf₂_le b.val ⟨b, hb, rfl⟩).trans_eq
            (by simpa only [yonedaWeight_apply] using hy.symm))
    have h1 : (1 : _) ≤ α a (dSup α hdc φ) := by
      have hr := α.refl_ge_one (dSup α hdc φ); rwa [hhom_eq] at hr
    have h2 : (1 : _) ≤ α (dSup α hdc φ) a := by rw [hhom_eq]; exact α.refl_ge_one a
    rw [show qSetSup α h (UnderlyingOrder.val '' S) = a from rfl,
      QOrder.isSeparated_iff.mp h.isSeparated h1 h2, hhom x φ]
    exact iInf_congr fun y ↦ iInf_congr fun _ ↦ directedSetDWeight_apply _ _ _ _ y.val
  · rw [dSup_eq_qSetSup_idealOfForwardCauchy α h φ, hideal x (idealOfForwardCauchy α h φ)]
    exact iInf_congr fun y ↦ iInf_congr fun _ ↦
      (forwardCauchyWeight_eq_iSup_idealOfForwardCauchy α h φ y.val).symm

/-- Every indexed product of complete `[0,1]`-lattices is a complete `[0,1]`-lattice. -/
theorem piQOrder_isCompleteQLattice {I : Type*} {X : I → Type*}
    {α : ∀ i : I, QOrder (Order.TNormQuantale T.toTNorm) (X i)}
    (h : ∀ i : I, IsCompleteQLattice (α i)) : IsCompleteQLattice (piQOrder α) := by
  refine isCompleteQLattice_of_sSup_and_tensors_cotensors
    (piQOrder_isSeparated fun i ↦ (h i).isSeparated) (fun S ↦ ?_) (fun p x ↦ ?_) (fun p y ↦ ?_)
  · refine ⟨fun i ↦ qSetSup (α i) (h i) ((fun x : ∀ j, X j ↦ x i) '' S), fun z ↦ ?_⟩
    rw [piQOrder_apply, le_iInf_iff]; refine ⟨fun hz s hs ↦ ?_, fun hz i ↦ ?_⟩
    · rw [piQOrder_apply]; refine le_iInf fun i ↦ ?_
      have hi := hz i; rw [hom_qSetSup] at hi; exact (le_iInf₂_iff.mp hi) (s i) ⟨s, hs, rfl⟩
    · rw [hom_qSetSup]; refine le_iInf₂ fun _ hw ↦ ?_; rcases hw with ⟨s, hs, rfl⟩
      have hsi := hz s hs; rw [piQOrder_apply] at hsi; exact (le_iInf_iff.mp hsi) i
  · refine ⟨fun i ↦ qTensor (α i) (h i) p (x i), isTensor_iff.mpr fun y ↦ ?_⟩
    rw [piQOrder_apply, piQOrder_apply, rightMulResiduation_iInf]
    exact iInf_congr fun i ↦ qTensor_spec (α i) (h i) p (x i) (y i)
  · refine ⟨fun i ↦ qCotensor (α i) (h i) p (y i), isCotensor_iff.mpr fun x ↦ ?_⟩
    rw [piQOrder_apply, piQOrder_apply, rightMulResiduation_iInf]
    exact iInf_congr fun i ↦ qCotensor_spec (α i) (h i) p (x i) (y i)

private theorem hom_qSetSup_empty {Z : Type*}
    (α : QOrder (Order.TNormQuantale T.toTNorm) Z) (h : IsCompleteQLattice α) (z : Z) :
    α (qSetSup α h ∅) z = ⊤ := by rw [hom_qSetSup]; simp

private theorem isLUB_underlying_qSetSup {Z : Type*}
    (α : QOrder (Order.TNormQuantale T.toTNorm) Z) (h : IsCompleteQLattice α)
    (S : Set (UnderlyingOrder α)) : IsLUB S ⟨qSetSup α h (UnderlyingOrder.val '' S)⟩ := by
  have hiff : ∀ z : UnderlyingOrder α,
      (⟨qSetSup α h (UnderlyingOrder.val '' S)⟩ : UnderlyingOrder α) ≤ z ↔ ∀ s ∈ S, s ≤ z :=
    fun z ↦ by
      rw [UnderlyingOrder.le_iff, hom_qSetSup]
      exact ⟨fun hz s hs ↦ UnderlyingOrder.le_iff.mpr ((le_iInf₂_iff.mp hz) s.val ⟨s, hs, rfl⟩),
        fun hz ↦ le_iInf₂ fun _ hw ↦ by
          rcases hw with ⟨s, hs, rfl⟩; exact UnderlyingOrder.le_iff.mp (hz s hs)⟩
  exact ⟨fun s hs ↦ (hiff _).mp le_rfl s hs, fun z hz ↦ (hiff z).mpr hz⟩

private theorem underlying_piQOrder_le_iff {I : Type*} {X : I → Type*}
    {α : ∀ i : I, QOrder (Order.TNormQuantale T.toTNorm) (X i)}
    (a b : UnderlyingOrder (piQOrder α)) :
    a ≤ b ↔ ∀ i : I, (⟨a.val i⟩ : UnderlyingOrder (α i)) ≤ ⟨b.val i⟩ := by
  simp [UnderlyingOrder.le_iff, piQOrder_apply, le_iInf_iff]

private theorem isLUB_underlying_piQOrder_iff {I : Type*} {X : I → Type*}
    {α : ∀ i : I, QOrder (Order.TNormQuantale T.toTNorm) (X i)}
    (D : Set (UnderlyingOrder (piQOrder α))) (u : UnderlyingOrder (piQOrder α)) :
    IsLUB D u ↔ ∀ i : I,
      IsLUB ((fun d : UnderlyingOrder (piQOrder α) ↦ (⟨d.val i⟩ : UnderlyingOrder (α i))) '' D)
        ⟨u.val i⟩ := by
  classical
  refine ⟨fun hu i ↦ ⟨?_, fun zᵢ hzᵢ ↦ ?_⟩, fun hi ↦ ?_⟩
  · rintro _ ⟨d, hd, rfl⟩; exact (underlying_piQOrder_le_iff d u).mp (hu.1 hd) i
  · let z : UnderlyingOrder (piQOrder α) := ⟨Function.update u.val i zᵢ.val⟩
    have huz : u ≤ z := hu.2 fun d hd ↦ (underlying_piQOrder_le_iff d z).mpr fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa [z] using hzᵢ (Set.mem_image_of_mem _ hd)
      · simpa [z, Function.update_of_ne hji] using (underlying_piQOrder_le_iff d u).mp (hu.1 hd) j
    simpa [z] using (underlying_piQOrder_le_iff u z).mp huz i
  · refine ⟨fun d hd ↦ (underlying_piQOrder_le_iff d u).mpr fun i ↦
      (hi i).1 (Set.mem_image_of_mem _ hd),
      fun z hz ↦ (underlying_piQOrder_le_iff u z).mpr fun i ↦ (hi i).2 ?_⟩
    rintro _ ⟨d, hd, rfl⟩; exact (underlying_piQOrder_le_iff d z).mp (hz hd) i

private theorem finset_directed_upperBound {P : Type*} [Preorder P] {D : Set P}
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) {ι : Type*} (F : Finset ι) (f : ι → P)
    (hf : ∀ i ∈ F, f i ∈ D) : ∃ d ∈ D, ∀ i ∈ F, f i ≤ d := by
  classical
  induction F using Finset.induction_on with
  | empty => obtain ⟨d₀, hd₀⟩ := hne; exact ⟨d₀, hd₀, by simp⟩
  | @insert a s _ ih =>
      obtain ⟨d₁, hd₁, hs₁⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      obtain ⟨d, hd, hd₁d, hfad⟩ := hdir d₁ hd₁ (f a) (hf a (Finset.mem_insert_self a s))
      refine ⟨d, hd, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his <;> [exact hfad; exact (hs₁ i his).trans hd₁d]

private theorem wayBelow_underlying_piQOrder_iff {I : Type*} {X : I → Type*}
    {α : ∀ i : I, QOrder (Order.TNormQuantale T.toTNorm) (X i)}
    (h : ∀ i : I, IsCompleteQLattice (α i)) (y x : UnderlyingOrder (piQOrder α)) :
    Order.WayBelow y x ↔
      (∀ i : I, Order.WayBelow (⟨y.val i⟩ : UnderlyingOrder (α i)) ⟨x.val i⟩) ∧
        {i : I | y.val i ≠ qSetSup (α i) (h i) ∅}.Finite := by
  classical
  let botElem : ∀ i : I, X i := fun i ↦ qSetSup (α i) (h i) ∅
  have hbot_le : ∀ (i : I) (z : X i), (⟨botElem i⟩ : UnderlyingOrder (α i)) ≤ ⟨z⟩ := fun i z ↦ by
    rw [UnderlyingOrder.le_iff, hom_qSetSup_empty (α i) (h i) z, tnormQuantale_one_eq_top]
  refine ⟨fun hyx ↦ ⟨fun i ↦ Order.wayBelow_iff.mpr fun Dᵢ uᵢ hneᵢ hdirᵢ huᵢ hxuᵢ ↦ ?_, ?_⟩,
    fun ⟨hy_wb, hfin⟩ ↦ Order.wayBelow_iff.mpr fun D u hne hdir hu hxu ↦ ?_⟩
  · let liftPt : UnderlyingOrder (α i) → UnderlyingOrder (piQOrder α) :=
      fun b ↦ ⟨Function.update x.val i b.val⟩
    let D : Set (UnderlyingOrder (piQOrder α)) := liftPt '' Dᵢ
    have hdir : DirectedOn (· ≤ ·) D := by
      rintro _ ⟨b₁, hb₁, rfl⟩ _ ⟨b₂, hb₂, rfl⟩
      obtain ⟨b, hb, hb₁b, hb₂b⟩ := hdirᵢ b₁ hb₁ b₂ hb₂
      refine ⟨liftPt b, ⟨b, hb, rfl⟩, (underlying_piQOrder_le_iff _ _).mpr fun j ↦ ?_,
        (underlying_piQOrder_le_iff _ _).mpr fun j ↦ ?_⟩
      · by_cases hji : j = i <;>
          [(subst hji; simpa [liftPt] using hb₁b); simp [liftPt, Function.update_of_ne hji]]
      · by_cases hji : j = i <;>
          [(subst hji; simpa [liftPt] using hb₂b); simp [liftPt, Function.update_of_ne hji]]
    have hu : IsLUB D (liftPt uᵢ) := (isLUB_underlying_piQOrder_iff D _).mpr fun j ↦ by
      by_cases hji : j = i
      · subst hji
        have himg : ((fun d : UnderlyingOrder (piQOrder α) ↦
            (⟨d.val j⟩ : UnderlyingOrder (α j))) '' D) = Dᵢ := by ext w; simp [D, liftPt]
        simpa [liftPt, himg] using huᵢ
      · refine ⟨by rintro _ ⟨_, ⟨_, _, rfl⟩, rfl⟩; simp [liftPt, Function.update_of_ne hji],
          fun z hz ↦ ?_⟩
        obtain ⟨b₀, hb₀⟩ := hneᵢ
        simpa [liftPt, Function.update_of_ne hji] using hz ⟨liftPt b₀, ⟨b₀, hb₀, rfl⟩, rfl⟩
    have hxu : x ≤ liftPt uᵢ := (underlying_piQOrder_le_iff _ _).mpr fun j ↦ by
      by_cases hji : j = i <;>
        [(subst hji; simpa [liftPt] using hxuᵢ); simp [liftPt, Function.update_of_ne hji]]
    obtain ⟨_, ⟨b, hb, rfl⟩, hyb⟩ := Order.wayBelow_iff.mp hyx _ (hneᵢ.image liftPt) hdir hu hxu
    exact ⟨b, hb, by simpa [liftPt] using (underlying_piQOrder_le_iff _ _).mp hyb i⟩
  · let trunc : Finset I → UnderlyingOrder (piQOrder α) :=
      fun F ↦ ⟨fun j ↦ if j ∈ F then x.val j else botElem j⟩
    have hdir : DirectedOn (· ≤ ·) (Set.range trunc) := by
      rintro _ ⟨F₁, rfl⟩ _ ⟨F₂, rfl⟩
      refine ⟨trunc (F₁ ∪ F₂), ⟨F₁ ∪ F₂, rfl⟩, (underlying_piQOrder_le_iff _ _).mpr fun j ↦ ?_,
        (underlying_piQOrder_le_iff _ _).mpr fun j ↦ ?_⟩
      · by_cases hj₁ : j ∈ F₁ <;> [simp [trunc, hj₁];
          (simp only [trunc, hj₁, ↓reduceIte]; split_ifs <;> [exact hbot_le j _; exact le_rfl])]
      · by_cases hj₂ : j ∈ F₂ <;> [simp [trunc, hj₂];
          (simp only [trunc, hj₂, ↓reduceIte]; split_ifs <;> [exact hbot_le j _; exact le_rfl])]
    have hlub : IsLUB (Set.range trunc) x := ⟨by
      rintro _ ⟨F, rfl⟩; refine (underlying_piQOrder_le_iff _ _).mpr fun j ↦ ?_
      simp only [trunc]; split_ifs <;> [exact le_rfl; exact hbot_le j _],
      fun z hz ↦ (underlying_piQOrder_le_iff x z).mpr fun j ↦ by
        simpa [trunc] using (underlying_piQOrder_le_iff _ z).mp (hz ⟨{j}, rfl⟩) j⟩
    obtain ⟨_, ⟨F, rfl⟩, hyF⟩ :=
      Order.wayBelow_iff.mp hyx x (Set.range_nonempty trunc) hdir hlub le_rfl
    refine F.finite_toSet.subset fun j hj ↦ ?_; by_contra hjF
    have h1 := (underlying_piQOrder_le_iff y (trunc F)).mp hyF j
    change (⟨y.val j⟩ : UnderlyingOrder (α j)) ≤ ⟨if j ∈ F then x.val j else botElem j⟩ at h1
    rw [ite_eq_right_iff.mpr fun hmem ↦ (hjF (Finset.mem_coe.mpr hmem)).elim] at h1
    exact hj (QOrder.isSeparated_iff.mp (h j).isSeparated
      (UnderlyingOrder.le_iff.mp h1) (UnderlyingOrder.le_iff.mp (hbot_le j (y.val j))))
  · have hu_coord := (isLUB_underlying_piQOrder_iff (α := α) D u).mp hu
    let F := hfin.toFinset
    have hex : ∀ i : I, ∃ d ∈ D, (⟨y.val i⟩ : UnderlyingOrder (α i)) ≤ ⟨d.val i⟩ := fun i ↦ by
      by_cases hi : i ∈ F
      · let projᵢ : UnderlyingOrder (piQOrder α) → UnderlyingOrder (α i) := fun d ↦ ⟨d.val i⟩
        have hdirᵢ : DirectedOn (· ≤ ·) (projᵢ '' D) := by
          rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
          obtain ⟨d, hd, h₁, h₂⟩ := hdir d₁ hd₁ d₂ hd₂
          exact ⟨projᵢ d, ⟨d, hd, rfl⟩, (underlying_piQOrder_le_iff d₁ d).mp h₁ i,
            (underlying_piQOrder_le_iff d₂ d).mp h₂ i⟩
        obtain ⟨_, ⟨d, hd, rfl⟩, hyd⟩ := Order.wayBelow_iff.mp (hy_wb i) ⟨u.val i⟩
          (hne.image projᵢ) hdirᵢ (hu_coord i) ((underlying_piQOrder_le_iff x u).mp hxu i)
        exact ⟨d, hd, hyd⟩
      · obtain ⟨d₀, hd₀⟩ := hne
        have hy_bot : y.val i = botElem i := by
          by_contra hne_bot; exact hi (hfin.mem_toFinset.mpr hne_bot)
        exact ⟨d₀, hd₀, hy_bot ▸ hbot_le i (d₀.val i)⟩
    choose dSel hdSel_mem hdSel_le using hex
    obtain ⟨d, hd_mem, hd_ge⟩ := finset_directed_upperBound hne hdir F dSel (fun i _ ↦ hdSel_mem i)
    refine ⟨d, hd_mem, (underlying_piQOrder_le_iff y d).mpr fun i ↦ ?_⟩
    by_cases hi : i ∈ F
    · exact (hdSel_le i).trans ((underlying_piQOrder_le_iff (dSel i) d).mp (hd_ge i hi) i)
    · have hy_bot : y.val i = botElem i := by
        by_contra hne_bot; exact hi (hfin.mem_toFinset.mpr hne_bot)
      exact hy_bot ▸ hbot_le i (d.val i)

private theorem wayBelow_singleCoord_piQOrder {I : Type*} [DecidableEq I] {X : I → Type*}
    {α : ∀ i : I, QOrder (Order.TNormQuantale T.toTNorm) (X i)}
    (hcl : ∀ i : I, IsCompleteQLattice (α i)) (x : ∀ i : I, X i) (i : I)
    {z : UnderlyingOrder (α i)} (hz : Order.WayBelow z ⟨x i⟩) :
    Order.WayBelow (⟨fun j ↦ if hji : j = i then hji ▸ z.val else qSetSup (α j) (hcl j) ∅⟩ :
      UnderlyingOrder (piQOrder α)) ⟨x⟩ := by
  refine (wayBelow_underlying_piQOrder_iff hcl _ ⟨x⟩).mpr ⟨fun j ↦ ?_,
    (Set.finite_singleton i).subset fun j hj ↦ by
      by_contra hji
      exact hj (dite_eq_right_iff.mpr fun h ↦ (hji (Set.mem_singleton_iff.mpr h)).elim)⟩
  by_cases hji : j = i
  · subst hji; simpa using hz
  · refine Order.wayBelow_iff.mpr fun _ _ ⟨b, hb⟩ _ _ _ ↦ ⟨b, hb, ?_⟩
    simp only [hji, ↓reduceDIte, UnderlyingOrder.le_iff]
    rw [hom_qSetSup_empty (α j) (hcl j) b.val, tnormQuantale_one_eq_top]

private theorem isContinuousPreorder_underlying_piQOrder {I : Type*} {X : I → Type*}
    {α : ∀ i : I, QOrder (Order.TNormQuantale T.toTNorm) (X i)}
    (h : ∀ i : I, IsContinuousUnitLattice (α i)) :
    Order.IsContinuousPreorder (UnderlyingOrder (piQOrder α)) := by
  classical
  let hcl : ∀ i : I, IsCompleteQLattice (α i) := fun i ↦ (h i).isCompleteQLattice
  let hcp : ∀ i : I, Order.IsContinuousPreorder (UnderlyingOrder (α i)) :=
    fun i ↦ isContinuousPreorder_underlyingOrder_of_isContinuousUnitLattice (h i)
  let botElem : ∀ i : I, X i := fun i ↦ qSetSup (α i) (hcl i) ∅
  have hbot_le : ∀ (i : I) (z : X i), (⟨botElem i⟩ : UnderlyingOrder (α i)) ≤ ⟨z⟩ := fun i z ↦ by
    rw [UnderlyingOrder.le_iff, hom_qSetSup_empty (α i) (hcl i) z, tnormQuantale_one_eq_top]
  have hbot_wb : ∀ (i : I) (z : X i), Order.WayBelow (⟨botElem i⟩ : UnderlyingOrder (α i)) ⟨z⟩ :=
    fun i _ ↦ Order.wayBelow_iff.mpr fun _ _ ⟨d, hd⟩ _ _ _ ↦ ⟨d, hd, hbot_le i d.val⟩
  refine Order.isContinuousPreorder_iff.mpr ⟨fun x ↦ ⟨⟨botElem⟩,
    (wayBelow_underlying_piQOrder_iff hcl ⟨botElem⟩ x).mpr
      ⟨fun i ↦ hbot_wb i (x.val i), by simp [botElem]⟩⟩, fun x y₁ hy₁ y₂ hy₂ ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨hy₁_wb, hfin₁⟩ := (wayBelow_underlying_piQOrder_iff hcl y₁ x).mp hy₁
    obtain ⟨hy₂_wb, hfin₂⟩ := (wayBelow_underlying_piQOrder_iff hcl y₂ x).mp hy₂
    let F := hfin₁.toFinset ∪ hfin₂.toFinset
    choose w hw_wb hw₁ hw₂ using fun i : I ↦
      @Order.IsContinuousPreorder.directedOn_wayBelow _ _ (hcp i) ⟨x.val i⟩
        ⟨y₁.val i⟩ (hy₁_wb i) ⟨y₂.val i⟩ (hy₂_wb i)
    let z : UnderlyingOrder (piQOrder α) := ⟨fun i ↦ if i ∈ F then (w i).val else botElem i⟩
    refine ⟨z, (wayBelow_underlying_piQOrder_iff hcl z x).mpr
      ⟨fun i ↦ by simp only [z]; split_ifs <;> [exact hw_wb i; exact hbot_wb i (x.val i)],
        F.finite_toSet.subset fun i hi ↦ by
          by_contra hiF; exact hi (ite_eq_right_iff.mpr fun h ↦ (hiF h).elim)⟩,
      (underlying_piQOrder_le_iff y₁ z).mpr fun i ↦ ?_,
      (underlying_piQOrder_le_iff y₂ z).mpr fun i ↦ ?_⟩
    · by_cases hiF : i ∈ F
      · simpa [z, hiF] using hw₁ i
      · have hy₁_bot : y₁.val i = botElem i := by
          by_contra hne; exact hiF (Finset.mem_union_left _ (hfin₁.mem_toFinset.mpr hne))
        simp [z, hiF, hy₁_bot]
    · by_cases hiF : i ∈ F
      · simpa [z, hiF] using hw₂ i
      · have hy₂_bot : y₂.val i = botElem i := by
          by_contra hne; exact hiF (Finset.mem_union_right _ (hfin₂.mem_toFinset.mpr hne))
        simp [z, hiF, hy₂_bot]
  · refine ⟨fun y hy ↦ (underlying_piQOrder_le_iff y x).mpr fun i ↦ ?_,
      fun z hz ↦ (underlying_piQOrder_le_iff x z).mpr fun i ↦
        (@Order.IsContinuousPreorder.isLUB_wayBelow _ _ (hcp i) ⟨x.val i⟩).2 fun uᵢ huᵢ ↦ by
          simpa using (underlying_piQOrder_le_iff _ z).mp
            (hz (wayBelow_singleCoord_piQOrder hcl x.val i huᵢ)) i⟩
    obtain ⟨b, hb, hyb⟩ := Order.wayBelow_iff.mp
      (((wayBelow_underlying_piQOrder_iff hcl y x).mp hy).1 i) ⟨x.val i⟩ (Set.singleton_nonempty _)
      (fun u hu v hv ↦ ⟨⟨x.val i⟩, Set.mem_singleton _,
        by rw [Set.mem_singleton_iff.mp hu], by rw [Set.mem_singleton_iff.mp hv]⟩)
      isLUB_singleton le_rfl
    rwa [Set.mem_singleton_iff.mp hb] at hyb

/-- Every indexed product of continuous `[0,1]`-lattices is a continuous `[0,1]`-lattice. -/
theorem piQOrder_isContinuousUnitLattice {I : Type u} {X : I → Type u}
    {α : ∀ i : I, QOrder (Order.TNormQuantale T.toTNorm) (X i)}
    (h : ∀ i : I, IsContinuousUnitLattice (α i)) : IsContinuousUnitLattice (piQOrder α) := by
  classical
  let hcl : ∀ i : I, IsCompleteQLattice (α i) := fun i ↦ (h i).isCompleteQLattice
  let hpi := piQOrder_isCompleteQLattice hcl
  let _instCP : Order.IsContinuousPreorder (UnderlyingOrder (piQOrder α)) :=
    isContinuousPreorder_underlying_piQOrder h
  let hcp : ∀ i : I, Order.IsContinuousPreorder (UnderlyingOrder (α i)) :=
    fun i ↦ isContinuousPreorder_underlyingOrder_of_isContinuousUnitLattice (h i)
  let botElem : ∀ i : I, X i := fun i ↦ qSetSup (α i) (hcl i) ∅
  have hbot_top : ∀ (i : I) (r : Order.TNormQuantale T.toTNorm) (w : X i),
      r ≤ α i (botElem i) w := fun i r w ↦ by
    change r ≤ (α i) (qSetSup (α i) (hcl i) ∅) w; rw [hom_qSetSup_empty (α i) (hcl i)]; exact le_top
  rw [isContinuousUnitLattice_iff_hom_idealSup hpi]; intro x D
  let a := qSetSup (piQOrder α) hpi
    (UnderlyingOrder.val '' (D : Set (UnderlyingOrder (piQOrder α))))
  have hlub_coord := (isLUB_underlying_piQOrder_iff (α := α) (D : Set _) ⟨a⟩).mp
    (isLUB_underlying_qSetSup (piQOrder α) hpi D)
  have ha_coord_hom : ∀ i : I, α i (x i) (a i) =
      ⨅ z ∈ {z : UnderlyingOrder (α i) | Order.WayBelow z ⟨x i⟩},
        ⨆ d ∈ D, α i z.val (d.val i) := fun i ↦ by
    have hidealᵢ : Order.IsIdeal {w : UnderlyingOrder (α i) | ∃ d ∈ D, w ≤ ⟨d.val i⟩} :=
      ⟨fun _ _ huv ⟨d, hd, hvd⟩ ↦ ⟨d, hd, huv.trans hvd⟩,
        let ⟨d₀, hd₀⟩ := D.nonempty; ⟨⟨d₀.val i⟩, d₀, hd₀, le_rfl⟩,
        fun _ ⟨d₁, hd₁, hu₁⟩ _ ⟨d₂, hd₂, hv₂⟩ ↦
          let ⟨d, hd, h₁, h₂⟩ := D.directed d₁ hd₁ d₂ hd₂
          ⟨⟨d.val i⟩, ⟨d, hd, le_rfl⟩, hu₁.trans ((underlying_piQOrder_le_iff d₁ d).mp h₁ i),
            hv₂.trans ((underlying_piQOrder_le_iff d₂ d).mp h₂ i)⟩⟩
    let Dᵢ := hidealᵢ.toIdeal
    let aᵢ := qSetSup (α i) (hcl i) (UnderlyingOrder.val '' (Dᵢ : Set (UnderlyingOrder (α i))))
    have hlub_aᵢ := isLUB_underlying_qSetSup (α i) (hcl i) Dᵢ
    have haᵢ_eq : a i = aᵢ := QOrder.isSeparated_iff.mp (hcl i).isSeparated
      (UnderlyingOrder.le_iff.mp ((hlub_coord i).2 (by
        rintro _ ⟨d, hd, rfl⟩
        exact hlub_aᵢ.1 ((Order.Ideal.mem_toIdeal hidealᵢ).mpr ⟨d, hd, le_rfl⟩))))
      (UnderlyingOrder.le_iff.mp (hlub_aᵢ.2 fun w hw ↦ by
        obtain ⟨d, hd, hwd⟩ := (Order.Ideal.mem_toIdeal hidealᵢ).mp hw
        exact hwd.trans ((hlub_coord i).1 (Set.mem_image_of_mem _ hd))))
    rw [haᵢ_eq, (@isContinuousUnitLattice_iff_hom_idealSup T (X i) (α i) (hcl i) (hcp i)).mp
      (h i) (x i) Dᵢ]
    refine iInf_congr fun z ↦ iInf_congr fun _ ↦ le_antisymm (iSup₂_le fun w hw ↦ ?_)
      (iSup₂_le fun d hd ↦ le_iSup₂_of_le ⟨d.val i⟩
        ((Order.Ideal.mem_toIdeal hidealᵢ).mpr ⟨d, hd, le_rfl⟩) le_rfl)
    obtain ⟨d, hd, hwd⟩ := (Order.Ideal.mem_toIdeal hidealᵢ).mp hw
    exact ((one_mul _).symm.trans_le ((mul_le_mul' (UnderlyingOrder.le_iff.mp hwd) le_rfl).trans
      ((α i).trans_mul_le z.val w.val (d.val i)))).trans (le_iSup₂_of_le d hd le_rfl)
  change piQOrder α x a = _; rw [piQOrder_apply]; apply le_antisymm
  · refine (tnormQuantale_biSup_Iio_eq' (⨅ i : I, α i (x i) (a i))).symm.trans_le
      (iSup₂_le fun r hr ↦ le_iInf₂ fun y hy ↦ ?_)
    obtain ⟨hy_wb, hfin⟩ := (wayBelow_underlying_piQOrder_iff hcl y ⟨x⟩).mp hy
    let F := hfin.toFinset
    have hy_eq_bot : ∀ {i : I}, i ∉ F → y.val i = botElem i := fun {i} hi ↦ by
      by_contra hne; exact hi (hfin.mem_toFinset.mpr hne)
    have hex : ∀ i : I, ∃ d ∈ D, r ≤ α i (y.val i) (d.val i) := fun i ↦ by
      by_cases hi : i ∈ F
      · have hr_xi : r < α i (x i) (a i) := lt_of_lt_of_le hr (iInf_le _ i)
        rw [ha_coord_hom i] at hr_xi
        obtain ⟨d, hd, hrd⟩ := lt_biSup_iff.mp (lt_of_lt_of_le hr_xi
          (iInf₂_le (f := fun (z : UnderlyingOrder (α i)) (_ : Order.WayBelow z ⟨x i⟩) ↦
            ⨆ d ∈ D, α i z.val (d.val i)) ⟨y.val i⟩ (hy_wb i)))
        exact ⟨d, hd, hrd.le⟩
      · obtain ⟨d₀, hd₀⟩ := D.nonempty
        exact ⟨d₀, hd₀, by rw [hy_eq_bot hi]; exact hbot_top i r (d₀.val i)⟩
    choose dSel hdSel_mem hdSel_le using hex
    obtain ⟨d, hd_mem, hd_ge⟩ := finset_directed_upperBound (D := (D : Set _))
      D.nonempty D.directed F dSel (fun i _ ↦ hdSel_mem i)
    refine le_iSup₂_of_le d hd_mem ?_; rw [piQOrder_apply]; refine le_iInf fun i ↦ ?_
    by_cases hi : i ∈ F
    · have hle_d := UnderlyingOrder.le_iff.mp ((underlying_piQOrder_le_iff (dSel i) d).mp
        (hd_ge i hi) i)
      exact (hdSel_le i).trans ((one_mul _).symm.trans_le
        ((mul_le_mul' hle_d le_rfl).trans ((α i).trans_mul_le _ _ _)))
    · rw [hy_eq_bot hi]; exact hbot_top i r (d.val i)
  · refine le_iInf fun i ↦ ?_; rw [ha_coord_hom i]; refine le_iInf₂ fun z hz ↦ ?_
    let y : UnderlyingOrder (piQOrder α) :=
      ⟨fun j ↦ if hji : j = i then hji ▸ z.val else botElem j⟩
    have hy_wb : Order.WayBelow y ⟨x⟩ := wayBelow_singleCoord_piQOrder hcl x i hz
    refine (iInf₂_le (f := fun (w : UnderlyingOrder (piQOrder α)) (_ : Order.WayBelow w ⟨x⟩) ↦
      ⨆ d ∈ D, piQOrder α w.val d.val) y hy_wb).trans (iSup₂_mono fun d _ ↦ ?_)
    rw [piQOrder_apply]
    exact (iInf_le (fun j : I ↦ α j (y.val j) (d.val j)) i).trans_eq (by simp [y])

/-- Product object `∏ i, f i` in `ConLatCat.{u} T`. -/
@[expose] noncomputable def piConLat {I : Type u} (f : I → ConLatCat.{u} T) : ConLatCat.{u} T :=
  ⟨∀ i : I, f i, piQOrder fun i : I ↦ (f i).str,
    piQOrder_isContinuousUnitLattice fun i : I ↦ (f i).isContinuousUnitLattice⟩

@[simp] theorem piConLat_str_apply {I : Type u} (f : I → ConLatCat.{u} T) (x y : piConLat f) :
    (piConLat f).str x y = ⨅ i : I, (f i).str (x i) (y i) := piQOrder_apply _ x y

/-- Projection morphism `piConLat f ⟶ f i` in `ConLatCat.{u} T`. -/
@[expose] noncomputable def piConLatProj {I : Type u} (f : I → ConLatCat.{u} T) (i : I) :
    piConLat f ⟶ f i where
  toFun x := x i
  scottContinuous' := by
    let αpi := piQOrder fun j : I ↦ (f j).str
    have hpi := piQOrder_isCompleteQLattice fun j : I ↦ (f j).isCompleteQLattice
    have hpres : IsQOrderPreserving αpi (f i).str (fun x : ∀ j, f j ↦ x i) :=
      isQOrderPreserving_iff.mpr fun x y ↦ by rw [piQOrder_apply]; exact iInf_le _ i
    change IsQScottContinuous αpi (f i).str (fun x : ∀ j, f j ↦ x i)
    rw [isQScottContinuous_iff_scottContinuous hpi (f i).isCompleteQLattice hpres]
    intro D _ _ u hu
    rw [show (⇑(UnderlyingOrder.mapOrderHom (fun x : ∀ j, f j ↦ x i) hpres)) =
        (fun d : UnderlyingOrder αpi ↦ (⟨d.val i⟩ : UnderlyingOrder (f i).str)) from
      funext fun d ↦ UnderlyingOrder.ext (UnderlyingOrder.mapOrderHom_apply_val _ _ d)]
    exact (isLUB_underlying_piQOrder_iff (α := fun j ↦ (f j).str) D u).mp hu i
  hasLeftAdjoint' := by
    classical
    let inl : f i → piConLat f :=
      fun z j ↦ if hji : j = i then hji ▸ z else qSetSup (f j).str (f j).isCompleteQLattice ∅
    refine ⟨inl, isQAdjunction_iff_eq.mpr fun z y ↦ ?_⟩; rw [piConLat_str_apply]
    refine le_antisymm
      ((iInf_le (fun j : I ↦ (f j).str (inl z j) (y j)) i).trans_eq (by simp [inl]))
      (le_iInf fun j ↦ ?_)
    by_cases hji : j = i
    · subst hji; simp [inl]
    · simp only [inl, hji, ↓reduceDIte]
      rw [hom_qSetSup_empty (f j).str (f j).isCompleteQLattice (y j)]; exact le_top

@[simp] theorem piConLatProj_toFun {I : Type u} (f : I → ConLatCat.{u} T) (i : I)
    (x : piConLat f) : (piConLatProj f i).toFun x = x i := by rfl

/-- Universal lift into `piConLat f` for a family of `ConLatCat` morphisms `g i : P ⟶ f i`. -/
@[expose] noncomputable def piConLatLift {I : Type u} {P : ConLatCat.{u} T}
    {f : I → ConLatCat.{u} T} (g : ∀ i : I, P ⟶ f i) : P ⟶ piConLat f where
  toFun p i := (g i).toFun p
  scottContinuous' := by
    let αpi := piQOrder fun j : I ↦ (f j).str
    have hpi := piQOrder_isCompleteQLattice fun j : I ↦ (f j).isCompleteQLattice
    let tup : P → ∀ i : I, f i := fun p i ↦ (g i).toFun p
    have hpres : IsQOrderPreserving P.str αpi tup := isQOrderPreserving_iff.mpr fun p₁ p₂ ↦ by
      rw [piQOrder_apply]
      exact le_iInf fun i ↦ isQOrderPreserving_iff.mp (g i).isQOrderPreserving _ _
    change IsQScottContinuous P.str αpi tup
    rw [isQScottContinuous_iff_scottContinuous P.isCompleteQLattice hpi hpres]
    intro D hne hdir u hu; rw [isLUB_underlying_piQOrder_iff (α := fun j ↦ (f j).str)]; intro i
    have hscᵢ := (isQScottContinuous_iff_scottContinuous P.isCompleteQLattice
      (f i).isCompleteQLattice (g i).isQOrderPreserving).mp (g i).scottContinuous
    rw [show ((fun d : UnderlyingOrder αpi ↦ (⟨d.val i⟩ : UnderlyingOrder (f i).str)) ''
        (UnderlyingOrder.mapOrderHom tup hpres '' D)) =
        UnderlyingOrder.mapOrderHom (g i).toFun (g i).isQOrderPreserving '' D from by
        rw [Set.image_image]; exact Set.image_congr fun a _ ↦ UnderlyingOrder.ext (by simp [tup]),
      show (⟨(UnderlyingOrder.mapOrderHom tup hpres u).val i⟩ : UnderlyingOrder (f i).str) =
        UnderlyingOrder.mapOrderHom (g i).toFun (g i).isQOrderPreserving u from
        UnderlyingOrder.ext (by simp [tup])]
    exact hscᵢ hne hdir hu
  hasLeftAdjoint' := by
    choose L hL using fun i : I ↦ (g i).hasLeftAdjoint
    let tupP : P → piConLat f := fun p i ↦ (g i).toFun p
    refine ⟨fun (y : piConLat f) ↦
      qSetSup P.str P.isCompleteQLattice (Set.range fun i : I ↦ L i ((y : ∀ j, f j) i)),
      isQAdjunction_iff_eq.mpr fun (y : piConLat f) p ↦ ?_⟩
    change P.str (qSetSup P.str P.isCompleteQLattice _) p = (piConLat f).str y (tupP p)
    rw [hom_qSetSup, piConLat_str_apply]
    exact le_antisymm
      (le_iInf fun i ↦ (iInf₂_le (L i _) ⟨i, rfl⟩).trans_eq
        (isQAdjunction_iff_eq.mp (hL i) _ p))
      (le_iInf₂ fun _ hw ↦ by
        rcases hw with ⟨i, rfl⟩
        exact (iInf_le (fun j : I ↦ (f j).str _ ((g j).toFun p)) i).trans_eq
          (isQAdjunction_iff_eq.mp (hL i) _ p).symm)

@[simp] theorem piConLatLift_toFun {I : Type u} {P : ConLatCat.{u} T}
    {f : I → ConLatCat.{u} T} (g : ∀ i : I, P ⟶ f i) (p : P) (i : I) :
    (piConLatLift g).toFun p i = (g i).toFun p := by rfl

/-- The fan `piConLat f` is a product cone in `ConLatCat.{u} T`. -/
noncomputable def piConLatIsLimit {I : Type u} (f : I → ConLatCat.{u} T) :
    IsLimit (Fan.mk (piConLat f) (piConLatProj f)) :=
  Fan.IsLimit.mk _ (fun s ↦ piConLatLift fun i ↦ s.proj i)
    (fun _ _ ↦ ConLatCat.hom_ext fun _ ↦ by simp)
    (fun s _ hm ↦ ConLatCat.hom_ext fun p ↦ funext fun i ↦ by
      simpa using congrArg (fun k : s.pt ⟶ f i ↦ k.toFun p) (hm i))

instance instHasProductsConLatCat : HasProducts.{u} (ConLatCat.{u} T) :=
  hasProducts_of_limit_fans (fun f ↦ Fan.mk (piConLat f) (piConLatProj f)) piConLatIsLimit

/-- Every enriched right adjoint between complete `[0,1]`-lattices preserves `qSetInf`. -/
theorem rightAdjoint_map_qSetInf {A B : Type*}
    {αA : QOrder (Order.TNormQuantale T.toTNorm) A} {αB : QOrder (Order.TNormQuantale T.toTNorm) B}
    (hA : IsCompleteQLattice αA) (hB : IsCompleteQLattice αB)
    {l : B → A} {r : A → B} (hlr : IsQAdjunction αB αA l r) (S : Set A) :
    r (qSetInf αA hA S) = qSetInf αB hB (r '' S) := by
  have heq : ∀ b : B, αB b (r (qSetInf αA hA S)) = αB b (qSetInf αB hB (r '' S)) := fun b ↦ by
    rw [← isQAdjunction_iff_eq.mp hlr b (qSetInf αA hA S), hom_qSetInf, hom_qSetInf]
    exact le_antisymm
      (le_iInf₂ fun _ hw ↦ by
        rcases hw with ⟨s, hs, rfl⟩
        exact (iInf₂_le s hs).trans_eq (isQAdjunction_iff_eq.mp hlr b s))
      (le_iInf₂ fun s hs ↦
        (iInf₂_le (r s) ⟨s, hs, rfl⟩).trans_eq (isQAdjunction_iff_eq.mp hlr b s).symm)
  exact QOrder.isSeparated_iff.mp hB.isSeparated
    (heq _ ▸ αB.refl_ge_one _) ((heq _).symm ▸ αB.refl_ge_one _)

/-- Auxiliary inclusion regularity for the equalizer `{x : X | f x = g x}` in `ConLatCat.{u} T`. -/
theorem equalizerConLat_aux {X Y : ConLatCat.{u} T} (f g : X ⟶ Y) :
    IsQScottContinuous (subsetQOrder X.str {x : X | f.toFun x = g.toFun x}) X.str Subtype.val ∧
      ∃ l : X → {x : X | f.toFun x = g.toFun x},
        IsQAdjunction X.str (subsetQOrder X.str {x : X | f.toFun x = g.toFun x}) l Subtype.val := by
  let E : Set X := {x : X | f.toFun x = g.toFun x}
  obtain ⟨fl, hfl⟩ := f.hasLeftAdjoint; obtain ⟨gl, hgl⟩ := g.hasLeftAdjoint
  have hinc_pres := subsetInclusion_isQOrderPreserving X.str E
  have hinc_sc : IsQScottContinuous (subsetQOrder X.str E) X.str Subtype.val := by
    rw [isQScottContinuous_def]; refine ⟨hinc_pres, fun φ e he ↦ ?_⟩
    let ψ := dWeightMap Subtype.val hinc_pres φ
    let u := dSup X.str X.isUnitDomain.isDCocomplete ψ
    have hf_sc := (isQScottContinuous_def X.str Y.str f.toFun ▸ f.scottContinuous).2
    have hg_sc := (isQScottContinuous_def X.str Y.str g.toFun ▸ g.scottContinuous).2
    have hmap_eq : (dWeightMap f.toFun f.isQOrderPreserving ψ).toWeight =
        (dWeightMap g.toFun g.isQOrderPreserving ψ).toWeight := by
      rw [← dWeightMap_comp hinc_pres f.isQOrderPreserving φ,
        ← dWeightMap_comp hinc_pres g.isQOrderPreserving φ]
      apply Weight.ext; funext y
      rw [dWeightMap_toWeight, dWeightMap_toWeight, weightMap_apply, weightMap_apply]
      exact iSup_congr fun a ↦ by dsimp only [Function.comp]; rw [show f.toFun a.1 = _ from a.2]
    have hfu_sup := hf_sc ψ u (dSup_isWeightedSup X.str X.isUnitDomain.isDCocomplete ψ)
    have hgu_sup := hg_sc ψ u (dSup_isWeightedSup X.str X.isUnitDomain.isDCocomplete ψ)
    rw [← hmap_eq] at hgu_sup
    have hu_sub_sup : IsWeightedSup (subsetQOrder X.str E) φ.toWeight
        ⟨u, hfu_sup.unique Y.isSeparated hgu_sup⟩ := isWeightedSup_iff.mpr fun b ↦ by
      rw [subsetQOrder_apply,
        isWeightedSup_iff.mp (dSup_isWeightedSup X.str X.isUnitDomain.isDCocomplete ψ) b.1,
        dWeightMap_toWeight,
        isQAdjunction_iff_eq.mp (weightMap_weightPullback_isQAdjunction Subtype.val hinc_pres)]
      refine congrArg (weightOrder _ φ.toWeight) ?_; apply Weight.ext; funext a
      rw [weightPullback_apply, yonedaWeight_apply, yonedaWeight_apply, subsetQOrder_apply]
    rw [he.unique (subsetQOrder_isSeparated X.isSeparated E) hu_sub_sup]
    exact dSup_isWeightedSup X.str X.isUnitDomain.isDCocomplete ψ
  let Sx : X → Set X := fun x ↦ {z : X | z ∈ E ∧ (1 : Order.TNormQuantale T.toTNorm) ≤ X.str x z}
  have hSx_mem : ∀ x : X, qSetInf X.str X.isCompleteQLattice (Sx x) ∈ E := fun x ↦ by
    change f.toFun _ = g.toFun _
    rw [rightAdjoint_map_qSetInf X.isCompleteQLattice Y.isCompleteQLattice hfl (Sx x),
      rightAdjoint_map_qSetInf X.isCompleteQLattice Y.isCompleteQLattice hgl (Sx x)]
    refine congrArg (qSetInf Y.str Y.isCompleteQLattice) (Set.ext fun y ↦ ?_)
    simp only [Set.mem_image]
    exact ⟨fun ⟨z, hz, hy⟩ ↦ ⟨z, hz, hz.1.symm.trans hy⟩,
      fun ⟨z, hz, hy⟩ ↦ ⟨z, hz, hz.1.trans hy⟩⟩
  let leftE : X → E := fun x ↦ ⟨qSetInf X.str X.isCompleteQLattice (Sx x), hSx_mem x⟩
  have hleftE_pres : IsQOrderPreserving X.str (subsetQOrder X.str E) leftE :=
    isQOrderPreserving_iff.mpr fun x₁ x₂ ↦ by
      rw [subsetQOrder_apply]
      change X.str x₁ x₂ ≤ X.str (qSetInf X.str X.isCompleteQLattice (Sx x₁))
        (qSetInf X.str X.isCompleteQLattice (Sx x₂))
      rw [hom_qSetInf]; refine le_iInf₂ fun z ⟨hzE, hxz⟩ ↦ ?_
      let c := qCotensor X.str X.isCompleteQLattice (X.str x₁ x₂) z
      have hcE : c ∈ E := by
        change f.toFun c = g.toFun c
        rw [hfl.map_qCotensor Y.isCompleteQLattice X.isCompleteQLattice _ z,
          hgl.map_qCotensor Y.isCompleteQLattice X.isCompleteQLattice _ z, hzE]
      have hc_ge : (1 : Order.TNormQuantale T.toTNorm) ≤ X.str x₁ c := by
        rw [qCotensor_spec, one_le_rightMulResiduation_iff]
        exact (one_mul _).symm.trans_le ((mul_le_mul' hxz le_rfl).trans (X.str.trans_mul_le _ _ _))
      have hself := X.str.refl_ge_one (qSetInf X.str X.isCompleteQLattice (Sx x₁))
      rw [hom_qSetInf] at hself
      have hle_c := (le_iInf₂_iff.mp hself) c ⟨hcE, hc_ge⟩
      rwa [qCotensor_spec, one_le_rightMulResiduation_iff] at hle_c
  refine ⟨hinc_sc, leftE, isQAdjunction_iff.mpr ⟨hleftE_pres, hinc_pres, fun x e ↦ ?_⟩⟩
  rw [subsetQOrder_apply]; refine ⟨fun hle ↦ ?_, fun hxe ↦ ?_⟩
  · have hx_inf : (1 : Order.TNormQuantale T.toTNorm) ≤ X.str x (leftE x).1 := by
      change (1 : _) ≤ X.str x (qSetInf X.str X.isCompleteQLattice (Sx x))
      rw [hom_qSetInf]; exact le_iInf₂ fun _ hz ↦ hz.2
    exact (one_mul 1).symm.trans_le ((mul_le_mul' hle hx_inf).trans (X.str.trans_mul_le _ _ _))
  · have hself := X.str.refl_ge_one (leftE x).1
    change (1 : _) ≤ X.str (qSetInf X.str X.isCompleteQLattice (Sx x)) _ at hself
    rw [hom_qSetInf] at hself; exact (le_iInf₂_iff.mp hself) e.1 ⟨e.2, hxe⟩

/-- Equalizer object `{x : X // f x = g x}` of a parallel pair in `ConLatCat.{u} T`. -/
@[expose] noncomputable def equalizerConLat {X Y : ConLatCat.{u} T} (f g : X ⟶ Y) :
    ConLatCat.{u} T :=
  ⟨{x : X // f.toFun x = g.toFun x}, subsetQOrder X.str {x : X | f.toFun x = g.toFun x},
    let ⟨_, hl⟩ := (equalizerConLat_aux f g).2
    isContinuousUnitLattice_of_injective_rightAdjoint X.isContinuousUnitLattice
      (equalizerConLat_aux f g).1 hl Subtype.val_injective⟩

/-- Equalizer inclusion `equalizerConLat f g ⟶ X` in `ConLatCat.{u} T`. -/
@[expose] noncomputable def equalizerConLatHom {X Y : ConLatCat.{u} T} (f g : X ⟶ Y) :
    equalizerConLat f g ⟶ X :=
  ⟨Subtype.val, (equalizerConLat_aux f g).1, (equalizerConLat_aux f g).2⟩

@[simp] theorem equalizerConLatHom_toFun {X Y : ConLatCat.{u} T} (f g : X ⟶ Y)
    (e : equalizerConLat f g) : (equalizerConLatHom f g).toFun e = e.1 := by rfl

theorem equalizerConLatHom_condition {X Y : ConLatCat.{u} T} (f g : X ⟶ Y) :
    equalizerConLatHom f g ≫ f = equalizerConLatHom f g ≫ g := ConLatCat.hom_ext fun e ↦ e.2

/-- The fork `equalizerConLatHom f g` is an equalizer limit cone in `ConLatCat.{u} T`. -/
noncomputable def equalizerConLatIsLimit {X Y : ConLatCat.{u} T} (f g : X ⟶ Y) :
    IsLimit (Fork.ofι (equalizerConLatHom f g) (equalizerConLatHom_condition f g)) :=
  Fork.IsLimit.mk' _ fun s ↦ by
    have hcond : ∀ w : s.pt, f.toFun (s.ι.toFun w) = g.toFun (s.ι.toFun w) := fun w ↦
      congrArg (fun k : s.pt ⟶ Y ↦ k.toFun w) s.condition
    refine ⟨⟨fun w ↦ ⟨s.ι.toFun w, hcond w⟩,
      subsetCorestrict_isQScottContinuous s.ι.scottContinuous hcond, by
        obtain ⟨hl, hhl⟩ := s.ι.hasLeftAdjoint
        exact ⟨fun e ↦ hl e.1, isQAdjunction_iff_eq.mpr fun e w ↦
          isQAdjunction_iff_eq.mp hhl e.1 w⟩⟩,
      ConLatCat.hom_ext fun _ ↦ rfl, fun hm ↦ ConLatCat.hom_ext fun w ↦ Subtype.ext <|
        congrArg (fun k : s.pt ⟶ X ↦ k.toFun w) hm⟩

instance instHasLimitParallelPairConLatCat {X Y : ConLatCat.{u} T} (f g : X ⟶ Y) :
    HasLimit (parallelPair f g) := HasLimit.mk ⟨_, equalizerConLatIsLimit f g⟩

instance instHasEqualizersConLatCat : HasEqualizers (ConLatCat.{u} T) :=
  @hasEqualizers_of_hasLimit_parallelPair _ _ fun {_ _ f g} ↦ instHasLimitParallelPairConLatCat f g

/-- The category `[0,1]-ConLat` is complete for every continuous t-norm `T`. -/
instance instHasLimitsConLatCat : HasLimits (ConLatCat.{u} T) :=
  has_limits_of_hasEqualizers_and_products

instance instPreservesLimitsOfShapeDiscreteForgetConLat (J : Type u) :
    PreservesLimitsOfShape (Discrete.{u} J) (forgetConLat.{u} T) where
  preservesLimit {K} := by
    have : PreservesLimit (Discrete.functor (K.obj ∘ Discrete.mk)) (forgetConLat.{u} T) :=
      preservesLimit_of_preserves_limit_cone (piConLatIsLimit (K.obj ∘ Discrete.mk))
        ((isLimitMapConeFanMkEquiv (forgetConLat.{u} T) (K.obj ∘ Discrete.mk)
          (piConLatProj (K.obj ∘ Discrete.mk))).symm <|
            Fan.IsLimit.mk _ (fun s ↦ TypeCat.ofHom fun p j ↦ s.proj j p) (fun _ _ ↦ by ext p; rfl)
              (fun _ _ hm ↦ by ext p; funext j; exact ConcreteCategory.congr_hom (hm j) p))
    exact preservesLimit_of_iso_diagram (forgetConLat.{u} T) Discrete.natIsoFunctor.symm

instance instPreservesLimitsOfShapeParallelPairForgetConLat :
    PreservesLimitsOfShape WalkingParallelPair (forgetConLat.{u} T) where
  preservesLimit {K} := by
    let f := K.map WalkingParallelPairHom.left; let g := K.map WalkingParallelPairHom.right
    have : PreservesLimit (parallelPair f g) (forgetConLat.{u} T) :=
      preservesLimit_of_preserves_limit_cone (equalizerConLatIsLimit f g)
        ((isLimitMapConeForkEquiv (forgetConLat.{u} T) (equalizerConLatHom_condition f g)).symm <|
          Fork.IsLimit.mk' _ fun s ↦
            ⟨TypeCat.ofHom fun w ↦ ⟨s.ι w, ConcreteCategory.congr_hom s.condition w⟩, rfl,
              fun hm ↦ by
                ext w; apply Subtype.ext; exact ConcreteCategory.congr_hom hm w⟩)
    exact preservesLimit_of_iso_diagram (forgetConLat.{u} T) (diagramIsoParallelPair K).symm

/-- The forgetful functor `[0,1]-ConLat ⥤ Type u` preserves all small limits. -/
instance instPreservesLimitsForgetConLat : PreservesLimits (forgetConLat.{u} T) :=
  preservesLimits_of_preservesEqualizers_and_products (forgetConLat.{u} T)

end LimitsAndProducts

/-! ### Cotensors, congruence kernel operators, and creation of split coequalizers -/

section CongruenceAndSplitCoequalizers

variable {T : Order.ContinuousTNorm}

/-- Every morphism in `[0,1]-ConLat` between complete `[0,1]`-lattices preserves cotensors. -/
theorem ConLatHom.map_qCotensor {X : Type u} {Y : Type v}
    {αX : QOrder (Order.TNormQuantale T.toTNorm) X} {αY : QOrder (Order.TNormQuantale T.toTNorm) Y}
    (hX : IsCompleteQLattice αX) (hY : IsCompleteQLattice αY) (g : ConLatHom αX αY)
    (p : Order.TNormQuantale T.toTNorm) (x : X) :
    g (qCotensor αX hX p x) = qCotensor αY hY p (g x) :=
  let ⟨_, hfg⟩ := g.hasLeftAdjoint; hfg.map_qCotensor hY hX p x

/-- Closure conditions on a binary relation `R : X → X → Prop` over a complete `[0,1]`-lattice:
closure under nonempty directed joins in `UnderlyingOrder α × UnderlyingOrder α`, closure under
arbitrary meets in `UnderlyingOrder α × UnderlyingOrder α`, and closure under cotensors. -/
def IsCongruenceCandidate {X : Type*} (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (hX : IsCompleteQLattice α) (R : X → X → Prop) : Prop :=
  (∀ D : Set (UnderlyingOrder α × UnderlyingOrder α), D.Nonempty → DirectedOn (· ≤ ·) D →
    (∀ d ∈ D, R d.1.val d.2.val) →
    R (qSetSup α hX ((fun d ↦ d.1.val) '' D)) (qSetSup α hX ((fun d ↦ d.2.val) '' D))) ∧
  (∀ S : Set (X × X), (∀ s ∈ S, R s.1 s.2) →
    R (qSetInf α hX (Prod.fst '' S)) (qSetInf α hX (Prod.snd '' S))) ∧
  ∀ (p : Order.TNormQuantale T.toTNorm) {x y : X}, R x y →
    R (qCotensor α hX p x) (qCotensor α hX p y)

theorem isCongruenceCandidate_def {X : Type*} (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (hX : IsCompleteQLattice α) (R : X → X → Prop) :
    IsCongruenceCandidate α hX R =
      ((∀ D : Set (UnderlyingOrder α × UnderlyingOrder α), D.Nonempty → DirectedOn (· ≤ ·) D →
        (∀ d ∈ D, R d.1.val d.2.val) →
        R (qSetSup α hX ((fun d ↦ d.1.val) '' D)) (qSetSup α hX ((fun d ↦ d.2.val) '' D))) ∧
      (∀ S : Set (X × X), (∀ s ∈ S, R s.1 s.2) →
        R (qSetInf α hX (Prod.fst '' S)) (qSetInf α hX (Prod.snd '' S))) ∧
      ∀ (p : Order.TNormQuantale T.toTNorm) {x y : X}, R x y →
        R (qCotensor α hX p x) (qCotensor α hX p y)) := by rfl

@[simp, grind =] theorem isCongruenceCandidate_iff {X : Type*}
    {α : QOrder (Order.TNormQuantale T.toTNorm) X} {hX : IsCompleteQLattice α} {R : X → X → Prop} :
    IsCongruenceCandidate α hX R ↔
      (∀ D : Set (UnderlyingOrder α × UnderlyingOrder α), D.Nonempty → DirectedOn (· ≤ ·) D →
        (∀ d ∈ D, R d.1.val d.2.val) →
        R (qSetSup α hX ((fun d ↦ d.1.val) '' D)) (qSetSup α hX ((fun d ↦ d.2.val) '' D))) ∧
      (∀ S : Set (X × X), (∀ s ∈ S, R s.1 s.2) →
        R (qSetInf α hX (Prod.fst '' S)) (qSetInf α hX (Prod.snd '' S))) ∧
      ∀ (p : Order.TNormQuantale T.toTNorm) {x y : X}, R x y →
        R (qCotensor α hX p x) (qCotensor α hX p y) := Iff.rfl

/-- Kernel candidate `k(x) = ⋀ {y | R x y}` associated with a binary relation `R` on a complete
`[0,1]`-lattice. -/
noncomputable def congruenceKernel {X : Type*} (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (hX : IsCompleteQLattice α) (R : X → X → Prop) (x : X) : X := qSetInf α hX {y : X | R x y}

theorem congruenceKernel_def {X : Type*} (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (hX : IsCompleteQLattice α) (R : X → X → Prop) :
    congruenceKernel α hX R = fun x ↦ qSetInf α hX {y : X | R x y} := by rfl

@[simp, grind =] theorem congruenceKernel_apply {X : Type*}
    (α : QOrder (Order.TNormQuantale T.toTNorm) X) (hX : IsCompleteQLattice α)
    (R : X → X → Prop) (x : X) :
    congruenceKernel α hX R x = qSetInf α hX {y : X | R x y} := by rfl

private theorem qSetInf_singleton {X : Type*} (α : QOrder (Order.TNormQuantale T.toTNorm) X)
    (hX : IsCompleteQLattice α) (x : X) : qSetInf α hX {x} = x := by
  have h1 : (1 : _) ≤ α x (qSetInf α hX {x}) := by rw [hom_qSetInf]; simp [α.refl_ge_one x]
  have hs := α.refl_ge_one (qSetInf α hX {x}); rw [hom_qSetInf] at hs
  exact QOrder.isSeparated_iff.mp hX.isSeparated ((le_iInf₂_iff.mp hs) x (Set.mem_singleton x)) h1

private theorem qSetInf_pair_eq_left_of_le {X : Type*}
    (α : QOrder (Order.TNormQuantale T.toTNorm) X) (hX : IsCompleteQLattice α) {x₁ x₂ : X}
    (hle : (1 : Order.TNormQuantale T.toTNorm) ≤ α x₁ x₂) : qSetInf α hX {x₁, x₂} = x₁ := by
  have h1 : (1 : _) ≤ α x₁ (qSetInf α hX {x₁, x₂}) := by
    rw [hom_qSetInf]; refine le_iInf₂ fun z hz ↦ ?_
    rcases hz with rfl | rfl <;> [exact α.refl_ge_one _; exact hle]
  have hs := α.refl_ge_one (qSetInf α hX {x₁, x₂}); rw [hom_qSetInf] at hs
  exact QOrder.isSeparated_iff.mp hX.isSeparated ((le_iInf₂_iff.mp hs) x₁ (Or.inl rfl)) h1

/-- If `R` satisfies the congruence closure conditions and is reflexive, then every `x` is related
to `congruenceKernel α hX R x`. -/
theorem rel_congruenceKernel {X : Type*} {α : QOrder (Order.TNormQuantale T.toTNorm) X}
    {hX : IsCompleteQLattice α} {R : X → X → Prop}
    (hR : IsCongruenceCandidate α hX R) (hrefl : Std.Refl R) (x : X) :
    R x (congruenceKernel α hX R x) := by
  let S : Set (X × X) := {p | p.1 = x ∧ R x p.2}
  have hc := hR.2.1 S (fun s hs ↦ hs.1 ▸ hs.2)
  rwa [show Prod.fst '' S = {x} from Set.ext fun z ↦
      ⟨fun ⟨_, hp, hzeq⟩ ↦ Set.mem_singleton_iff.mpr (hzeq ▸ hp.1),
        fun hzx ↦ ⟨(x, x), ⟨rfl, hrefl.refl x⟩, (Set.mem_singleton_iff.mp hzx).symm⟩⟩,
    show Prod.snd '' S = {y : X | R x y} from Set.ext fun y ↦
      ⟨fun ⟨_, hp, hyeq⟩ ↦ hyeq ▸ hp.2, fun hxy ↦ ⟨(x, y), ⟨rfl, hxy⟩, rfl⟩⟩,
    qSetInf_singleton α hX x] at hc

/-- Repaired congruence kernel lemma: for any reflexive and transitive relation `R` satisfying
`IsCongruenceCandidate α hX R`, `congruenceKernel α hX R` is a kernel operator on `X`. -/
theorem congruenceKernel_isKernelOperator {X : Type*}
    {α : QOrder (Order.TNormQuantale T.toTNorm) X} {hX : IsCompleteQLattice α} {R : X → X → Prop}
    (hR : IsCongruenceCandidate α hX R) (hrefl : Std.Refl R) (htrans : IsTrans X R) :
    IsKernelOperator α (congruenceKernel α hX R) := by
  let k := congruenceKernel α hX R
  have hk_mem_le : ∀ {x y : X}, R x y → (1 : Order.TNormQuantale T.toTNorm) ≤ α (k x) y :=
    fun {x y} hxy ↦ by
      have hs := α.refl_ge_one (k x); change (1 : _) ≤ α (k x) (qSetInf α hX {z | R x z}) at hs
      rw [hom_qSetInf] at hs; exact (le_iInf₂_iff.mp hs) y hxy
  have hk_le_self : ∀ x : X, (1 : _) ≤ α (k x) x := fun x ↦ hk_mem_le (hrefl.refl x)
  have hk_idem : ∀ x : X, k (k x) = k x := fun x ↦
    QOrder.isSeparated_iff.mp hX.isSeparated (hk_le_self (k x)) (by
      change (1 : _) ≤ α (k x) (qSetInf α hX {y | R (k x) y}); rw [hom_qSetInf]
      exact le_iInf₂ fun y hy ↦ hk_mem_le (htrans.trans _ _ _ (rel_congruenceKernel hR hrefl x) hy))
  refine isKernelOperator_iff.mpr ⟨(isQOrderPreserving_iff_monotone_and_qCotensor hX hX).mpr
    ⟨fun x₁ x₂ hle ↦ ?_, fun p x ↦ hk_mem_le (hR.2.2 p (rel_congruenceKernel hR hrefl x))⟩,
    hk_idem, hk_le_self⟩
  let S : Set (X × X) := {(x₁, k x₁), (x₂, k x₂)}
  have hrel := hR.2.1 S (by rintro _ (rfl | rfl) <;> exact rel_congruenceKernel hR hrefl _)
  rw [show Prod.fst '' S = {x₁, x₂} from by ext z; simp [S],
    show Prod.snd '' S = {k x₁, k x₂} from by ext z; simp [S],
    qSetInf_pair_eq_left_of_le α hX hle] at hrel
  have hle_inf := hk_mem_le hrel
  rw [hom_qSetInf] at hle_inf; exact (le_iInf₂_iff.mp hle_inf) (k x₂) (Or.inr rfl)

/-- Repaired congruence kernel Scott-continuity: for any reflexive and transitive relation `R`
satisfying `IsCongruenceCandidate α hX R`, `congruenceKernel α hX R` is `[0,1]`-Scott
continuous. -/
theorem congruenceKernel_isQScottContinuous {X : Type*}
    {α : QOrder (Order.TNormQuantale T.toTNorm) X} {hX : IsCompleteQLattice α} {R : X → X → Prop}
    (hR : IsCongruenceCandidate α hX R) (hrefl : Std.Refl R) (htrans : IsTrans X R) :
    IsQScottContinuous α α (congruenceKernel α hX R) := by
  let k := congruenceKernel α hX R
  have hk_pres := (congruenceKernel_isKernelOperator hR hrefl htrans).1
  rw [isQScottContinuous_iff_scottContinuous hX hX hk_pres]; intro D hne hdir u hu
  let kHom := UnderlyingOrder.mapOrderHom k hk_pres
  let pairFn : UnderlyingOrder α → UnderlyingOrder α × UnderlyingOrder α := fun d ↦ (d, kHom d)
  have hpair_mono : Monotone pairFn := fun _ _ hab ↦ ⟨hab, kHom.monotone hab⟩
  let D' : Set (UnderlyingOrder α × UnderlyingOrder α) := pairFn '' D
  have hlub := isLUB_underlying_qSetSup α hX D
  have hu_eq : u.val = qSetSup α hX (UnderlyingOrder.val '' D) :=
    QOrder.isSeparated_iff.mp hX.isSeparated
      (UnderlyingOrder.le_iff.mp ((isLUB_le_iff hu).mpr hlub.1))
      (UnderlyingOrder.le_iff.mp ((isLUB_le_iff hlub).mpr hu.1))
  let v := qSetSup α hX (UnderlyingOrder.val '' (kHom '' D))
  have hrel_uv : R u.val v := by
    have hc := hR.1 D' (hne.image pairFn) (hdir.mono_comp hpair_mono) (by
      rintro _ ⟨d, _, rfl⟩; change R d.val (kHom d).val
      rw [UnderlyingOrder.mapOrderHom_apply_val]; exact rel_congruenceKernel hR hrefl d.val)
    rwa [show ((fun p : UnderlyingOrder α × UnderlyingOrder α ↦ p.1.val) '' D') =
        UnderlyingOrder.val '' D from by rw [Set.image_image],
      show ((fun p : UnderlyingOrder α × UnderlyingOrder α ↦ p.2.val) '' D') =
        UnderlyingOrder.val '' (kHom '' D) from by rw [Set.image_image, Set.image_image],
      ← hu_eq] at hc
  have hku_le_v : kHom u ≤ ⟨v⟩ := by
    rw [UnderlyingOrder.le_iff, UnderlyingOrder.mapOrderHom_apply_val]
    have hs := α.refl_ge_one (k u.val)
    change (1 : _) ≤ α (k u.val) (qSetInf α hX {y | R u.val y}) at hs
    rw [hom_qSetInf] at hs; exact (le_iInf₂_iff.mp hs) v hrel_uv
  exact ⟨by rintro _ ⟨d, hd, rfl⟩; exact kHom.monotone (hu.1 hd),
    fun z hz ↦ hku_le_v.trans ((isLUB_underlying_qSetSup α hX (kHom '' D)).2 hz)⟩

private theorem qSetSup_alphaL_eq_sSup (S : Set (Order.TNormQuantale T.toTNorm)) :
    qSetSup (alphaL _) (alphaL_isCompleteQLattice _) S = sSup S := by
  refine le_antisymm ?_ (sSup_le fun s hs ↦ ?_)
  · rw [← one_le_rightMulResiduation_iff, ← alphaL_apply, hom_qSetSup]
    refine le_iInf₂ fun s hs ↦ ?_; rw [alphaL_apply]
    exact Quantale.rightMulResiduation_le_iff_mul_le.mpr ((mul_one _).trans_le (le_sSup hs))
  · have hself := (alphaL (Order.TNormQuantale T.toTNorm)).refl_ge_one
      (qSetSup (alphaL _) (alphaL_isCompleteQLattice _) S)
    rw [hom_qSetSup] at hself; have h1 := (le_iInf₂_iff.mp hself) s hs
    rwa [alphaL_apply, one_le_rightMulResiduation_iff] at h1

private theorem qSetInf_alphaL_eq_sInf (S : Set (Order.TNormQuantale T.toTNorm)) :
    qSetInf (alphaL _) (alphaL_isCompleteQLattice _) S = sInf S := by
  refine le_antisymm (le_sInf fun s hs ↦ ?_) ?_
  · have hself := (alphaL (Order.TNormQuantale T.toTNorm)).refl_ge_one
      (qSetInf (alphaL _) (alphaL_isCompleteQLattice _) S)
    rw [hom_qSetInf] at hself; have h1 := (le_iInf₂_iff.mp hself) s hs
    rwa [alphaL_apply, one_le_rightMulResiduation_iff] at h1
  · rw [← one_le_rightMulResiduation_iff, ← alphaL_apply, hom_qSetInf]
    refine le_iInf₂ fun s hs ↦ ?_; rw [alphaL_apply]
    exact Quantale.rightMulResiduation_le_iff_mul_le.mpr ((mul_one _).trans_le (sInf_le hs))

private theorem qCotensor_alphaL_eq (p y : Order.TNormQuantale T.toTNorm) :
    qCotensor (alphaL _) (alphaL_isCompleteQLattice _) p y = p ⇨ᵣ y :=
  ((isCotensor_iff.mpr fun x ↦ by
      rw [alphaL_apply, alphaL_apply, ← mul_rightMulResiduation, mul_comm,
        mul_rightMulResiduation]).eq_qCotensor (alphaL_isCompleteQLattice _)).symm

/-- Non-reflexive relation `R₁(x, y) := (x = 1 ∧ y = 1)` on the Łukasiewicz unit-interval quantale
showing reflexivity cannot be omitted in the congruence kernel-operator lemma. -/
def lukasiewiczNonReflRel
    (x y : Order.TNormQuantale Order.ContinuousTNorm.lukasiewicz.toTNorm) : Prop := x = 1 ∧ y = 1

theorem lukasiewiczNonReflRel_def :
    lukasiewiczNonReflRel = fun x y ↦ x = 1 ∧ y = 1 := by rfl

@[simp, grind =] theorem lukasiewiczNonReflRel_iff
    {x y : Order.TNormQuantale Order.ContinuousTNorm.lukasiewicz.toTNorm} :
    lukasiewiczNonReflRel x y ↔ x = 1 ∧ y = 1 := Iff.rfl

/-- Counterexample showing `lukasiewiczNonReflRel` satisfies all three closure conditions and
transitivity on `alphaL` of the Łukasiewicz quantale, fails reflexivity, and refutes
`1 ≤ alphaL (k ⊥) ⊥` (hence is not a kernel operator). -/
theorem lukasiewiczNonReflRel_counterexample :
    let QL := Order.TNormQuantale Order.ContinuousTNorm.lukasiewicz.toTNorm
    let hQL := alphaL_isCompleteQLattice QL
    IsCongruenceCandidate (alphaL QL) hQL lukasiewiczNonReflRel ∧
      IsTrans QL lukasiewiczNonReflRel ∧ ¬ Std.Refl lukasiewiczNonReflRel ∧
      ¬ (1 : QL) ≤ alphaL QL (congruenceKernel (alphaL QL) hQL lukasiewiczNonReflRel ⊥) ⊥ ∧
      ¬ IsKernelOperator (alphaL QL) (congruenceKernel (alphaL QL) hQL lukasiewiczNonReflRel) := by
  intro QL hQL
  have hbot_ne_one : (⊥ : QL) ≠ 1 := by rw [tnormQuantale_one_eq_top]; exact bot_ne_top
  have hsInf_one : ∀ A : Set QL, (∀ a ∈ A, a = (1 : QL)) → sInf A = 1 := fun A hA ↦ by
    rw [tnormQuantale_one_eq_top]
    exact top_unique (le_sInf fun a ha ↦ (hA a ha).trans tnormQuantale_one_eq_top ▸ le_rfl)
  have hsSup_one : ∀ A : Set QL, (1 : QL) ∈ A → sSup A = 1 := fun A h1 ↦ by
    rw [tnormQuantale_one_eq_top]
    exact top_unique (tnormQuantale_one_eq_top.symm.trans_le (le_sSup h1))
  have hcand : IsCongruenceCandidate (alphaL QL) hQL lukasiewiczNonReflRel :=
    isCongruenceCandidate_iff.mpr ⟨fun D ⟨d₀, hd₀⟩ _ hD ↦ by
      rw [qSetSup_alphaL_eq_sSup, qSetSup_alphaL_eq_sSup, lukasiewiczNonReflRel_iff]
      exact ⟨hsSup_one _ ⟨d₀, hd₀, (hD d₀ hd₀).1⟩, hsSup_one _ ⟨d₀, hd₀, (hD d₀ hd₀).2⟩⟩,
      fun S hS ↦ by
        rw [qSetInf_alphaL_eq_sInf, qSetInf_alphaL_eq_sInf, lukasiewiczNonReflRel_iff]
        exact ⟨hsInf_one _ (by rintro _ ⟨s, hs, rfl⟩; exact (hS s hs).1),
          hsInf_one _ (by rintro _ ⟨s, hs, rfl⟩; exact (hS s hs).2)⟩,
      fun p _ _ ⟨hx, hy⟩ ↦ by
        rw [qCotensor_alphaL_eq, qCotensor_alphaL_eq, hx, hy, lukasiewiczNonReflRel_iff]
        have hp1 : p ⇨ᵣ (1 : QL) = 1 := by
          rw [tnormQuantale_one_eq_top]
          exact top_unique (Quantale.rightMulResiduation_le_iff_mul_le.mpr le_top)
        exact ⟨hp1, hp1⟩⟩
  have hnot_le :
      ¬ (1 : QL) ≤ alphaL QL (congruenceKernel (alphaL QL) hQL lukasiewiczNonReflRel ⊥) ⊥ := by
    rw [congruenceKernel_apply, qSetInf_alphaL_eq_sInf, alphaL_apply,
      one_le_rightMulResiduation_iff,
      show {y : QL | lukasiewiczNonReflRel ⊥ y} = ∅ from by ext y; simp [hbot_ne_one],
      sInf_empty, ← tnormQuantale_one_eq_top]
    exact fun hle ↦ hbot_ne_one (le_bot_iff.mp hle).symm
  exact ⟨hcand, ⟨fun _ _ _ h₁ h₂ ↦ ⟨h₁.1, h₂.2⟩⟩, fun hr ↦ hbot_ne_one (hr.refl ⊥).1, hnot_le,
    fun hker ↦ hnot_le (hker.2.2 ⊥)⟩

/-- Non-transitive relation `R₂(x, y) := (x - y ≤ 1 / 2)` on the Łukasiewicz unit-interval quantale
showing transitivity cannot be omitted in the congruence kernel-operator lemma. -/
def lukasiewiczNonTransRel
    (x y : Order.TNormQuantale Order.ContinuousTNorm.lukasiewicz.toTNorm) : Prop :=
  (x.val : ℝ) - (y.val : ℝ) ≤ 1 / 2

theorem lukasiewiczNonTransRel_def :
    lukasiewiczNonTransRel = fun x y ↦ (x.val : ℝ) - (y.val : ℝ) ≤ 1 / 2 := by rfl

@[simp, grind =] theorem lukasiewiczNonTransRel_iff
    {x y : Order.TNormQuantale Order.ContinuousTNorm.lukasiewicz.toTNorm} :
    lukasiewiczNonTransRel x y ↔ (x.val : ℝ) - (y.val : ℝ) ≤ 1 / 2 := Iff.rfl

/-- Counterexample showing `lukasiewiczNonTransRel` satisfies all three closure conditions and
reflexivity on `alphaL` of the Łukasiewicz quantale, fails transitivity, and refutes
`k (k 1) = k 1` (hence is not a kernel operator). -/
theorem lukasiewiczNonTransRel_counterexample :
    let QL := Order.TNormQuantale Order.ContinuousTNorm.lukasiewicz.toTNorm
    let hQL := alphaL_isCompleteQLattice QL
    let k := congruenceKernel (alphaL QL) hQL lukasiewiczNonTransRel
    IsCongruenceCandidate (alphaL QL) hQL lukasiewiczNonTransRel ∧
      Std.Refl lukasiewiczNonTransRel ∧ ¬ IsTrans QL lukasiewiczNonTransRel ∧
      k (k 1) ≠ k 1 ∧ ¬ IsKernelOperator (alphaL QL) k := by
  intro QL hQL k
  let half : QL := ⟨⟨1 / 2, by norm_num⟩⟩
  have hhalf : (half.val : ℝ) = 1 / 2 := rfl
  have hmul_iff : ∀ x y : QL, lukasiewiczNonTransRel x y ↔ half * x ≤ y := fun x y ↦ by
    rw [lukasiewiczNonTransRel_iff, ← Order.TNormQuantale.val_le_val_iff,
      Order.TNormQuantale.val_mul, Order.ContinuousTNorm.coe_toTNorm, ← Subtype.coe_le_coe,
      Order.ContinuousTNorm.coe_lukasiewicz, max_le_iff, hhalf]
    exact ⟨fun h ↦ ⟨y.val.2.1, by linarith⟩, fun h ↦ by linarith⟩
  have hcand : IsCongruenceCandidate (alphaL QL) hQL lukasiewiczNonTransRel :=
    isCongruenceCandidate_iff.mpr ⟨fun D _ _ hD ↦ by
      rw [qSetSup_alphaL_eq_sSup, qSetSup_alphaL_eq_sSup, hmul_iff, IsQuantale.mul_sSup_distrib]
      refine iSup₂_le fun _ hw ↦ ?_; rcases hw with ⟨d, hd, rfl⟩
      exact ((hmul_iff d.1.val d.2.val).mp (hD d hd)).trans (le_sSup ⟨d, hd, rfl⟩),
      fun S hS ↦ by
        rw [qSetInf_alphaL_eq_sInf, qSetInf_alphaL_eq_sInf, hmul_iff]
        refine le_sInf fun _ hw ↦ ?_; rcases hw with ⟨s, hs, rfl⟩
        exact (mul_le_mul' le_rfl (sInf_le (Set.mem_image_of_mem Prod.fst hs))).trans
          ((hmul_iff s.1 s.2).mp (hS s hs)),
      fun p x y hxy ↦ by
        rw [qCotensor_alphaL_eq, qCotensor_alphaL_eq, hmul_iff,
          Quantale.rightMulResiduation_le_iff_mul_le, mul_left_comm p half (p ⇨ᵣ x)]
        exact (mul_le_mul' le_rfl (Quantale.rightMulResiduation_le_iff_mul_le.mp le_rfl)).trans
          ((hmul_iff x y).mp hxy)⟩
  have hnot_trans : ¬ IsTrans QL lukasiewiczNonTransRel := fun htr ↦ by
    have h12 := lukasiewiczNonTransRel_iff.mp (htr.trans (1 : QL) half ⊥
      (by rw [lukasiewiczNonTransRel_iff, Order.TNormQuantale.val_one, hhalf]; norm_num)
      (by rw [lukasiewiczNonTransRel_iff, Order.TNormQuantale.val_bot, hhalf]; norm_num))
    rw [Order.TNormQuantale.val_one, Order.TNormQuantale.val_bot] at h12
    change (1 : ℝ) - (0 : ℝ) ≤ 1 / 2 at h12; norm_num at h12
  have hk_eq : ∀ x : QL, k x = half * x := fun x ↦ by
    change qSetInf (alphaL QL) hQL {y : QL | lukasiewiczNonTransRel x y} = half * x
    rw [qSetInf_alphaL_eq_sInf]
    exact le_antisymm (sInf_le ((hmul_iff x (half * x)).mpr le_rfl))
      (le_sInf fun y hy ↦ (hmul_iff x y).mp hy)
  have hk_ne : k (k 1) ≠ k 1 := by
    rw [hk_eq 1, mul_one, hk_eq half]; intro heq
    have hval := congrArg (fun z : QL ↦ (z.val : ℝ)) heq
    rw [Order.TNormQuantale.val_mul, Order.ContinuousTNorm.coe_toTNorm,
      Order.ContinuousTNorm.coe_lukasiewicz, hhalf] at hval; norm_num at hval
  exact ⟨hcand, ⟨fun x ↦ by rw [lukasiewiczNonTransRel_iff]; linarith⟩, hnot_trans, hk_ne,
    fun hker ↦ hk_ne (hker.2.1 1)⟩

/-- Any `(forgetConLat T)`-split parallel pair in `ConLatCat.{u} T` has a coequalizer preserved by
`forgetConLat.{u} T`. -/
theorem hasColimit_and_preservesColimit_of_isSplitPair
    {X Y : ConLatCat.{u} T} (f g : X ⟶ Y) [(forgetConLat.{u} T).IsSplitPair f g] :
    HasColimit (parallelPair f g) ∧ PreservesColimit (parallelPair f g) (forgetConLat.{u} T) := by
  let G := forgetConLat.{u} T
  let Zset : Type u := HasSplitCoequalizer.coequalizerOfSplit (G.map f) (G.map g)
  let t := HasSplitCoequalizer.isSplitCoequalizer (G.map f) (G.map g)
  let h : Y → Zset := HasSplitCoequalizer.coequalizerπ (G.map f) (G.map g)
  let i : Zset → Y := t.rightSection; let j : Y → X := t.leftSection
  have hf_eq_hg : ∀ x : X, h (f.toFun x) = h (g.toFun x) := ConcreteCategory.congr_hom t.condition
  have hi : ∀ z : Zset, h (i z) = z := ConcreteCategory.congr_hom t.rightSection_π
  have hj_g : ∀ y : Y, g.toFun (j y) = y := ConcreteCategory.congr_hom t.leftSection_bottom
  have hj_f : ∀ y : Y, f.toFun (j y) = i (h y) := ConcreteCategory.congr_hom t.leftSection_top
  let R : Y → Y → Prop := fun y₁ y₂ ↦ h y₁ = h y₂
  have hR_iff : ∀ y₁ y₂ : Y,
      R y₁ y₂ ↔ ∃ x₁ x₂ : X, f.toFun x₁ = f.toFun x₂ ∧ g.toFun x₁ = y₁ ∧ g.toFun x₂ = y₂ :=
    fun y₁ y₂ ↦ ⟨fun h12 ↦ ⟨j y₁, j y₂, by rw [hj_f, hj_f, h12], hj_g y₁, hj_g y₂⟩,
      fun ⟨x₁, x₂, hfx, hx₁, hx₂⟩ ↦ by
        change h y₁ = h y₂; rw [← hx₁, ← hx₂, ← hf_eq_hg x₁, hfx, hf_eq_hg x₂]⟩
  have hR_cand : IsCongruenceCandidate Y.str Y.isCompleteQLattice R := by
    refine isCongruenceCandidate_iff.mpr ⟨fun D hne hdir hD ↦ ?_, fun S hS ↦ ?_,
      fun p y₁ y₂ hy ↦ ?_⟩
    · let fX : ULift.{u} Bool → ConLatCat.{u} T := fun _ ↦ X
      let fY : ULift.{u} Bool → ConLatCat.{u} T := fun _ ↦ Y
      let p₁ : piConLat fX ⟶ Y := piConLatProj fX ⟨false⟩ ≫ f
      let p₂ : piConLat fX ⟶ Y := piConLatProj fX ⟨true⟩ ≫ f
      let Φ : equalizerConLat p₁ p₂ ⟶ piConLat fY := equalizerConLatHom p₁ p₂ ≫
        piConLatLift (fun b : ULift.{u} Bool ↦ piConLatProj fX b ≫ g)
      obtain ⟨ΦL, hΦ⟩ := Φ.hasLeftAdjoint
      have hcomp_sc := Φ.scottContinuous.comp hΦ.left_isQScottContinuous
      let F := UnderlyingOrder.mapOrderHom (Φ.toFun ∘ ΦL) hcomp_sc.isQOrderPreserving
      have hF_sc : ScottContinuous F := (isQScottContinuous_iff_scottContinuous
        (piConLat fY).isCompleteQLattice (piConLat fY).isCompleteQLattice
        hcomp_sc.isQOrderPreserving).mp hcomp_sc
      let pairY : UnderlyingOrder Y.str × UnderlyingOrder Y.str →
          UnderlyingOrder (piConLat fY).str :=
        fun d ↦ ⟨fun b : ULift.{u} Bool ↦ cond b.down d.2.val d.1.val⟩
      have hpairY_mono : Monotone pairY := fun a b hab ↦ by
        rw [UnderlyingOrder.le_iff, piConLat_str_apply]; refine le_iInf fun ⟨b⟩ ↦ ?_
        cases b <;> [exact UnderlyingOrder.le_iff.mp hab.1; exact UnderlyingOrder.le_iff.mp hab.2]
      let D2 : Set (UnderlyingOrder (piConLat fY).str) := pairY '' D
      let u₁ := qSetSup Y.str Y.isCompleteQLattice ((fun d ↦ d.1.val) '' D)
      let u₂ := qSetSup Y.str Y.isCompleteQLattice ((fun d ↦ d.2.val) '' D)
      let u : UnderlyingOrder (piConLat fY).str := ⟨fun b : ULift.{u} Bool ↦ cond b.down u₂ u₁⟩
      have hu_le_iff : ∀ z : UnderlyingOrder (piConLat fY).str,
          u ≤ z ↔ ∀ d ∈ D, pairY d ≤ z := fun z ↦ ⟨fun huz d hd ↦ by
        have huz' := UnderlyingOrder.le_iff.mp huz; rw [piConLat_str_apply] at huz'
        rw [UnderlyingOrder.le_iff, piConLat_str_apply]; refine le_iInf fun ⟨b⟩ ↦ ?_
        have hb := (le_iInf_iff.mp huz') ⟨b⟩
        cases b <;> [change (1 : _) ≤ Y.str u₁ _ at hb; change (1 : _) ≤ Y.str u₂ _ at hb] <;>
          (rw [hom_qSetSup] at hb; exact (le_iInf₂_iff.mp hb) _ ⟨d, hd, rfl⟩),
        fun hz ↦ by
          rw [UnderlyingOrder.le_iff, piConLat_str_apply]; refine le_iInf fun ⟨b⟩ ↦ ?_
          cases b
          · change (1 : _) ≤ Y.str u₁ _; rw [hom_qSetSup]; refine le_iInf₂ fun _ hw ↦ ?_
            rcases hw with ⟨d, hd, rfl⟩
            have hd' := UnderlyingOrder.le_iff.mp (hz d hd); rw [piConLat_str_apply] at hd'
            exact (le_iInf_iff.mp hd') ⟨false⟩
          · change (1 : _) ≤ Y.str u₂ _; rw [hom_qSetSup]; refine le_iInf₂ fun _ hw ↦ ?_
            rcases hw with ⟨d, hd, rfl⟩
            have hd' := UnderlyingOrder.le_iff.mp (hz d hd); rw [piConLat_str_apply] at hd'
            exact (le_iInf_iff.mp hd') ⟨true⟩⟩
      have hu_lub : IsLUB D2 u :=
        ⟨by rintro _ ⟨d, hd, rfl⟩; exact (hu_le_iff u).mp le_rfl d hd,
          fun z hz ↦ (hu_le_iff z).mpr fun d hd ↦ hz ⟨d, hd, rfl⟩⟩
      have hFv : ∀ d ∈ D, F (pairY d) = pairY d := fun d hd ↦ by
        obtain ⟨x₁, x₂, hfx, hx₁, hx₂⟩ := (hR_iff d.1.val d.2.val).mp (hD d hd)
        let w : piConLat fX := fun b : ULift.{u} Bool ↦ cond b.down x₂ x₁
        let e : equalizerConLat p₁ p₂ := ⟨w, hfx⟩
        have hΦe : Φ.toFun e = (pairY d).val := by
          funext ⟨b⟩; cases b <;> [exact hx₁; exact hx₂]
        apply UnderlyingOrder.ext
        rw [UnderlyingOrder.mapOrderHom_apply_val, Function.comp_apply, ← hΦe]
        exact adjunction_counit_unit_right (piConLat fY).isSeparated hΦ e
      have hFu_lub : IsLUB D2 (F u) := by
        have hl := hF_sc (hne.image pairY) (hdir.mono_comp hpairY_mono) hu_lub
        rwa [show F '' D2 = D2 from by rw [Set.image_image]; exact Set.image_congr hFv] at hl
      have hFu_eq : (F u).val = u.val := QOrder.isSeparated_iff.mp (piConLat fY).isSeparated
        (UnderlyingOrder.le_iff.mp ((isLUB_le_iff hFu_lub).mpr hu_lub.1))
        (UnderlyingOrder.le_iff.mp ((isLUB_le_iff hu_lub).mpr hFu_lub.1))
      let eu : equalizerConLat p₁ p₂ := ΦL u.val
      have hΦeu : Φ.toFun eu = u.val := by simpa [F] using hFu_eq
      exact (hR_iff u₁ u₂).mpr ⟨eu.1 ⟨false⟩, eu.1 ⟨true⟩, eu.2,
        congrFun hΦeu ⟨false⟩, congrFun hΦeu ⟨true⟩⟩
    · obtain ⟨fl, hfl⟩ := f.hasLeftAdjoint; obtain ⟨gl, hgl⟩ := g.hasLeftAdjoint
      let A₁ : Set X := j '' (Prod.fst '' S); let A₂ : Set X := j '' (Prod.snd '' S)
      have hf_img : f.toFun '' A₁ = f.toFun '' A₂ := by
        rw [Set.image_image, Set.image_image, Set.image_image, Set.image_image]
        exact Set.image_congr fun s hs ↦ by rw [hj_f, hj_f, show h s.1 = h s.2 from hS s hs]
      refine (hR_iff _ _).mpr ⟨qSetInf X.str X.isCompleteQLattice A₁,
        qSetInf X.str X.isCompleteQLattice A₂, ?_, ?_, ?_⟩
      · rw [rightAdjoint_map_qSetInf X.isCompleteQLattice Y.isCompleteQLattice hfl A₁,
          rightAdjoint_map_qSetInf X.isCompleteQLattice Y.isCompleteQLattice hfl A₂, hf_img]
      · rw [rightAdjoint_map_qSetInf X.isCompleteQLattice Y.isCompleteQLattice hgl A₁,
          Set.image_image]; simp [hj_g]
      · rw [rightAdjoint_map_qSetInf X.isCompleteQLattice Y.isCompleteQLattice hgl A₂,
          Set.image_image]; simp [hj_g]
    · obtain ⟨x₁, x₂, hfx, hx₁, hx₂⟩ := (hR_iff y₁ y₂).mp hy
      refine (hR_iff _ _).mpr ⟨qCotensor X.str X.isCompleteQLattice p x₁,
        qCotensor X.str X.isCompleteQLattice p x₂, ?_, ?_, ?_⟩
      · rw [f.map_qCotensor X.isCompleteQLattice Y.isCompleteQLattice,
          f.map_qCotensor X.isCompleteQLattice Y.isCompleteQLattice, hfx]
      · rw [g.map_qCotensor X.isCompleteQLattice Y.isCompleteQLattice, hx₁]
      · rw [g.map_qCotensor X.isCompleteQLattice Y.isCompleteQLattice, hx₂]
  let k := congruenceKernel Y.str Y.isCompleteQLattice R
  have hreflR : Std.Refl R := ⟨fun _ ↦ rfl⟩; have htransR : IsTrans Y R := ⟨fun _ _ _ ↦ Eq.trans⟩
  have hk_ker : IsKernelOperator Y.str k := congruenceKernel_isKernelOperator hR_cand hreflR htransR
  have hk_sc : IsQScottContinuous Y.str Y.str k :=
    congruenceKernel_isQScottContinuous hR_cand hreflR htransR
  have hhk : ∀ y : Y, h (k y) = h y := fun y ↦ (rel_congruenceKernel hR_cand hreflR y).symm
  have hkih : ∀ y : Y, k (i (h y)) = k y := fun y ↦ by
    change qSetInf Y.str Y.isCompleteQLattice {w | h (i (h y)) = h w} =
      qSetInf Y.str Y.isCompleteQLattice {w | h y = h w}; simp_rw [hi (h y)]
  let αZ : QOrder (Order.TNormQuantale T.toTNorm) Zset :=
    ⟨fun z₁ z₂ ↦ Y.str (k (i z₁)) (k (i z₂)), fun z ↦ Y.str.refl_ge_one (k (i z)),
      fun _ _ _ ↦ Y.str.trans_mul_le _ _ _⟩
  let φRange : Zset → Set.range k := fun z ↦ ⟨k (i z), i z, rfl⟩
  let ψRange : Set.range k → Zset := fun w ↦ h w.1
  have hφψ_adj : IsQAdjunction αZ (subsetQOrder Y.str (Set.range k)) φRange ψRange :=
    isQAdjunction_iff_eq.mpr fun z w ↦ by
      change Y.str (k (i z)) w.1 = Y.str (k (i z)) (k (i (h w.1)))
      rw [hkih w.1, hk_ker.fix_of_mem_range w]
  have hψφ_adj : IsQAdjunction (subsetQOrder Y.str (Set.range k)) αZ ψRange φRange :=
    isQAdjunction_iff_eq.mpr fun w z ↦ by
      change Y.str (k (i (h w.1))) (k (i z)) = Y.str w.1 (k (i z))
      rw [hkih w.1, hk_ker.fix_of_mem_range w]
  let Zobj : ConLatCat.{u} T := ⟨Zset, αZ, retract_isContinuousUnitLattice
    (hk_ker.range_isContinuousUnitLattice Y.isContinuousUnitLattice hk_sc)
    hφψ_adj.left_isQScottContinuous hψφ_adj.left_isQScottContinuous
    (fun z ↦ by dsimp [ψRange, φRange]; rw [hhk (i z), hi z])⟩
  have hh_sc : IsQScottContinuous Y.str Zobj.str h := by
    rw [show h = ψRange ∘ kernelRangeMap k from funext fun y ↦ by
      change h y = h (kernelRangeMap k y); rw [kernelRangeMap_coe, hhk y]]
    exact hψφ_adj.left_isQScottContinuous.comp (hk_ker.kernelRangeMap_isQScottContinuous hk_sc)
  have hh_adj : IsQAdjunction Zobj.str Y.str (fun z ↦ k (i z)) h := isQAdjunction_iff_eq.mpr
    fun z y ↦ (by change _ = Y.str (k (i z)) (k (i (h y))); rw [hkih y]; exact
      isQAdjunction_iff_eq.mp hk_ker.isQAdjunction_range ⟨k (i z), i z, rfl⟩ y)
  let hHom : Y ⟶ Zobj := ⟨h, hh_sc, ⟨fun z ↦ k (i z), hh_adj⟩⟩
  have hHom_cond : f ≫ hHom = g ≫ hHom := ConLatCat.hom_ext hf_eq_hg
  have hc : IsColimit (Cofork.ofπ hHom hHom_cond) := Cofork.IsColimit.mk' _ fun s ↦ by
    let m := s.π; let uFun : Zset → s.pt := fun z ↦ m.toFun (i z)
    have hu_hy : ∀ y : Y, uFun (h y) = m.toFun y := fun y ↦ by
      have hm_cond : m.toFun (f.toFun (j y)) = m.toFun (g.toFun (j y)) :=
        congrArg (fun q : X ⟶ s.pt ↦ q.toFun (j y)) s.condition
      dsimp [uFun]; rw [← hj_f y, hm_cond, hj_g y]
    have hm_ky : ∀ y : Y, m.toFun (k y) = m.toFun y := fun y ↦ by
      rw [← hu_hy (k y), hhk y, hu_hy y]
    have hu_sc : IsQScottContinuous Zobj.str s.pt.str uFun := by
      rw [show uFun = m.toFun ∘ (fun z ↦ k (i z)) from funext fun z ↦ (hm_ky (i z)).symm]
      exact m.scottContinuous.comp hh_adj.left_isQScottContinuous
    refine ⟨⟨uFun, hu_sc, by
      obtain ⟨mL, hmL⟩ := m.hasLeftAdjoint
      have hk_mL : ∀ w : s.pt, k (mL w) = mL w := fun w ↦
        QOrder.isSeparated_iff.mp Y.isSeparated (hk_ker.2.2 (mL w)) (by
          rw [isQAdjunction_iff_eq.mp hmL w (k (mL w)), hm_ky (mL w),
            ← isQAdjunction_iff_eq.mp hmL w (mL w)]; exact Y.str.refl_ge_one (mL w))
      refine ⟨h ∘ mL, isQAdjunction_iff_eq.mpr fun w z ↦ ?_⟩
      change Y.str (k (i (h (mL w)))) (k (i z)) = s.pt.str w (uFun z)
      rw [hkih (mL w), hk_mL w, isQAdjunction_iff_eq.mp hmL w (k (i z)), hm_ky (i z)]⟩,
      ConLatCat.hom_ext hu_hy, fun hq ↦ ConLatCat.hom_ext fun z ↦ ?_⟩
    simpa [hHom, uFun, hi z] using congrArg (fun r : Y ⟶ s.pt ↦ r.toFun (i z)) hq
  exact ⟨HasColimit.mk ⟨_, hc⟩, preservesColimit_of_preserves_colimit_cocone hc
    ((isColimitMapCoconeCoforkEquiv G hHom_cond).symm t.isCoequalizer)⟩

/-- The forgetful functor `[0,1]-ConLat ⥤ Type u` creates split coequalizers for every continuous
t-norm `T`. -/
noncomputable instance instCreatesColimitOfIsSplitPairForgetConLat :
    CategoryTheory.Monad.CreatesColimitOfIsSplitPair (forgetConLat.{u} T) where
  out f g _ :=
    let ⟨_, _⟩ := hasColimit_and_preservesColimit_of_isSplitPair f g
    createsColimitOfReflectsIsomorphismsOfPreserves

end CongruenceAndSplitCoequalizers

end Papers.arxiv_2102_02939
