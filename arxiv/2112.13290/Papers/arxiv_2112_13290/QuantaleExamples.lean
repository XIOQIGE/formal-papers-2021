module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriana Balan, Alexander Kurz, "An
   equational approach to enriched distributivity", arXiv:2112.13290,
   https://arxiv.org/abs/2112.13290. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Universal.DuallyBrouwerian
public import PaperLib.CategoryTheory.Enriched.QuantaleModule
public import PaperLib.Order.Lattice.IteratedOrdinalSum
public import PaperLib.Order.MultiplicativeLattice.Basic
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Data.Fintype.Order

/-!
# Concrete Commutative Unital Quantales from Balan–Kurz

Formalization of the concrete commutative unital quantales in Example 2.1 (`ex:quantales`) and the
`M₃` residuation table in Example 3.11 of Adriana Balan and Alexander Kurz, *"An equational approach
to enriched distributivity"* (`arXiv:2112.13290v1`).

## Main declarations

* `Papers.arxiv_2112_13290.BoolQuantale`: two-element Boolean quantale `(2, ∧, 1)`.
* `Papers.arxiv_2112_13290.LawvereQuantale`: Lawvere quantale `([0, ∞]ᵒᵖ, +, 0)` with
  explicit residuation `LawvereQuantale.rightMulResiduation_eq_ite`.
* `Papers.arxiv_2112_13290.Heyting3`, `Papers.arxiv_2112_13290.Sugihara3`,
  `Papers.arxiv_2112_13290.Lukasiewicz3`, and
  `Papers.arxiv_2112_13290.fin3_quantale_classification`: the three quantale structures on the
  three-element chain and their uniqueness classification.
* `Papers.arxiv_2112_13290.QuantaleM3` and `Papers.arxiv_2112_13290.QuantaleN5`: the
  five-element non-distributive idempotent quantales `M₃` and `N₅`, together with the 5×5
  residuation table `QuantaleM3.rightMulResiduation_table`.

## Source correspondence

* `main.tex` (`arXiv:2112.13290v1`):
  - Example 2.1 (`ex:quantales`, L277–358): `ex:2-quantale` (`BoolQuantale`),
    `ex:[0,infty]-quantale` (`LawvereQuantale`), `ex:3-quantale` (`Heyting3`, `Sugihara3`,
    `Lukasiewicz3`, `fin3_quantale_classification`), `exle:Jipsen` (`QuantaleM3`, `QuantaleN5`).
  - Example 3.11 (L1284–1298): `QuantaleM3.rightMulResiduation_table`.

## Formalization Notes

None in this module (the two source discrepancies appear in Section 2.4 / Section 3 and are
formalized in `EnrichedCategoryExamples`).
-/

public section

namespace Papers.arxiv_2112_13290

open CategoryTheory Opposite
open CategoryTheory.QuantaleEnriched
open scoped CategoryTheory.QuantaleEnriched CategoryTheory.EnrichedFunctor MonoidalClosed Quantale
  ENNReal

private lemma isQuantaleOfFinite {α : Type*} [CommMonoid α] [CompleteLattice α] [Finite α]
    (hmul_bot : ∀ x : α, x * ⊥ = ⊥)
    (hmul_sup : ∀ x y z : α, x * (y ⊔ z) = (x * y) ⊔ (x * z)) : IsQuantale α :=
  let _ := Classical.decEq α
  let _ : Fintype α := Fintype.ofFinite α
  let _ := Classical.propDecidable
  have hfin : ∀ (x : α) (s : Finset α), x * s.sup id = s.sup (fun y ↦ x * y) := by
    intro x s
    induction s using Finset.induction with
    | empty => simpa using hmul_bot x
    | @insert a s ha ih =>
      rw [Finset.sup_insert, Finset.sup_insert, id_eq, hmul_sup, ih]
  { mul_sSup_distrib := fun x S ↦ by
      have hL : x * sSup S = ⨆ y ∈ S.toFinset, x * y := by
        rw [← Set.coe_toFinset S, ← Finset.sup_id_eq_sSup S.toFinset, hfin x S.toFinset,
          Finset.sup_eq_iSup]
        refine iSup_congr fun y ↦ ?_
        by_cases hy : y ∈ S <;> simp [hy]
      simpa using hL
    sSup_mul_distrib := fun S x ↦ by
      have hR : sSup S * x = ⨆ y ∈ S.toFinset, y * x := by
        rw [mul_comm, ← Set.coe_toFinset S, ← Finset.sup_id_eq_sSup S.toFinset, hfin x S.toFinset,
          Finset.sup_eq_iSup]
        refine iSup_congr fun y ↦ ?_
        by_cases hy : y ∈ S <;> simp [hy, mul_comm]
      simpa using hR }

section BooleanAndLawvereQuantales

/-- Two-element quantale `(OfFrame Bool, ∧, true)` from Example 2.1(1) (`ex:2-quantale`). -/
abbrev BoolQuantale : Type := MultiplicativeLattice.OfFrame Bool

/-- `BoolQuantale` is integral (`1 = ⊤`). -/
theorem boolQuantale_isIntegral : MultiplicativeLattice.IsIntegral BoolQuantale := inferInstance

/-- Multiplication in `BoolQuantale` coincides with meet. -/
theorem boolQuantale_mul_eq_inf (x y : BoolQuantale) : x * y = x ⊓ y := rfl

/-- `BoolQuantale` is completely distributive as a lattice. -/
theorem boolQuantale_completelyDistrib :
    Nonempty (CompletelyDistribLattice.MinimalAxioms BoolQuantale) :=
  let e := MultiplicativeLattice.OfFrame.orderIso (L := Bool)
  ⟨Function.Injective.completelyDistribLatticeMinimalAxioms
    (@CompletelyDistribLattice.MinimalAxioms.of Bool inferInstance)
    e e.injective
    (fun s ↦ e.map_sSup s)
    (fun s ↦ e.map_sInf s)⟩

/-- Extended real half-line quantale `([0, ∞]ᵒᵖ, +, 0)` from Example 2.1(2)
(`ex:[0,infty]-quantale`). -/
@[ext]
structure LawvereQuantale : Type where
  /-- Underlying extended nonnegative distance in `[0, ∞]`. -/
  toENNReal : ℝ≥0∞

namespace LawvereQuantale

noncomputable instance : CompleteLattice LawvereQuantale where
  le x y := y.toENNReal ≤ x.toENNReal
  le_refl _ := le_rfl
  le_trans _ _ _ h₁ h₂ := h₂.trans h₁
  le_antisymm _ _ h₁ h₂ := LawvereQuantale.ext (le_antisymm h₂ h₁)
  sup x y := ⟨min x.toENNReal y.toENNReal⟩
  le_sup_left _ _ := min_le_left _ _
  le_sup_right _ _ := min_le_right _ _
  sup_le _ _ _ h₁ h₂ := le_min h₁ h₂
  inf x y := ⟨max x.toENNReal y.toENNReal⟩
  inf_le_left _ _ := le_max_left _ _
  inf_le_right _ _ := le_max_right _ _
  le_inf _ _ _ h₁ h₂ := max_le h₁ h₂
  top := ⟨0⟩
  le_top x := (zero_le : (0 : ℝ≥0∞) ≤ x.toENNReal)
  bot := ⟨⊤⟩
  bot_le x := (le_top : x.toENNReal ≤ ⊤)
  sSup S := ⟨⨅ x ∈ S, x.toENNReal⟩
  isLUB_sSup S :=
    ⟨fun x hx ↦ show (⨅ y ∈ S, y.toENNReal) ≤ x.toENNReal from iInf₂_le x hx,
      fun _ hy ↦ show _ ≤ ⨅ x ∈ S, x.toENNReal from le_iInf₂ fun x hx ↦ hy hx⟩
  sInf S := ⟨⨆ x ∈ S, x.toENNReal⟩
  isGLB_sInf S :=
    ⟨fun x hx ↦ show x.toENNReal ≤ ⨆ y ∈ S, y.toENNReal from le_iSup₂_of_le x hx le_rfl,
      fun _ hy ↦ show (⨆ x ∈ S, x.toENNReal) ≤ _ from iSup₂_le fun x hx ↦ hy hx⟩

@[simp]
lemma le_iff {x y : LawvereQuantale} : x ≤ y ↔ y.toENNReal ≤ x.toENNReal := Iff.rfl

noncomputable instance : LinearOrder LawvereQuantale where
  __ := (inferInstance : CompleteLattice LawvereQuantale)
  le_total x y := le_total y.toENNReal x.toENNReal
  toDecidableLE := fun x y ↦ Classical.dec (y.toENNReal ≤ x.toENNReal)
  min x y := ⟨max x.toENNReal y.toENNReal⟩
  max x y := ⟨min x.toENNReal y.toENNReal⟩
  min_def x y := by
    split_ifs with h
    · ext; exact max_eq_left (le_iff.mp h)
    · ext; exact max_eq_right (le_of_not_ge (fun hle ↦ h (le_iff.mpr hle)))
  max_def x y := by
    split_ifs with h
    · ext; exact min_eq_right (le_iff.mp h)
    · ext; exact min_eq_left (le_of_not_ge (fun hle ↦ h (le_iff.mpr hle)))

@[simp]
lemma sSup_toENNReal (S : Set LawvereQuantale) :
    (sSup S).toENNReal = ⨅ x ∈ S, x.toENNReal := rfl

@[simp]
lemma sInf_toENNReal (S : Set LawvereQuantale) :
    (sInf S).toENNReal = ⨆ x ∈ S, x.toENNReal := rfl

@[simp]
lemma iSup_toENNReal {ι : Sort*} (f : ι → LawvereQuantale) :
    (⨆ i, f i).toENNReal = ⨅ i, (f i).toENNReal := by
  rw [iSup, sSup_toENNReal]
  apply le_antisymm
  · exact le_iInf fun i ↦ iInf₂_le (f i) ⟨i, rfl⟩
  · refine le_iInf₂ ?_
    rintro _ ⟨i, rfl⟩
    exact iInf_le (fun j ↦ (f j).toENNReal) i

@[simp]
lemma iInf_toENNReal {ι : Sort*} (f : ι → LawvereQuantale) :
    (⨅ i, f i).toENNReal = ⨆ i, (f i).toENNReal := by
  rw [iInf, sInf_toENNReal]
  apply le_antisymm
  · refine iSup₂_le ?_
    rintro _ ⟨i, rfl⟩
    exact le_iSup (fun j ↦ (f j).toENNReal) i
  · exact iSup_le fun i ↦ le_iSup₂_of_le (f i) ⟨i, rfl⟩ le_rfl

@[simp]
lemma bot_toENNReal : (⊥ : LawvereQuantale).toENNReal = ⊤ := rfl

@[simp]
lemma top_toENNReal : (⊤ : LawvereQuantale).toENNReal = 0 := rfl

/-- `LawvereQuantale` is completely distributive as a lattice. -/
theorem completelyDistrib :
    Nonempty (CompletelyDistribLattice.MinimalAxioms LawvereQuantale) := by
  let _ : CompleteLinearOrder LawvereQuantale :=
    { (inferInstance : CompleteLattice LawvereQuantale),
      (inferInstance : LinearOrder LawvereQuantale),
      LinearOrder.toBiheytingAlgebra LawvereQuantale with }
  exact ⟨@CompletelyDistribLattice.MinimalAxioms.of LawvereQuantale _⟩

instance : CommMonoid LawvereQuantale where
  mul x y := ⟨x.toENNReal + y.toENNReal⟩
  mul_assoc x y z := LawvereQuantale.ext (add_assoc x.toENNReal y.toENNReal z.toENNReal)
  one := ⟨0⟩
  one_mul x := LawvereQuantale.ext (zero_add x.toENNReal)
  mul_one x := LawvereQuantale.ext (add_zero x.toENNReal)
  mul_comm x y := LawvereQuantale.ext (add_comm x.toENNReal y.toENNReal)

@[simp]
lemma one_toENNReal : (1 : LawvereQuantale).toENNReal = 0 := rfl

@[simp]
lemma mul_toENNReal (x y : LawvereQuantale) :
    (x * y).toENNReal = x.toENNReal + y.toENNReal := rfl

instance : IsQuantale LawvereQuantale where
  mul_sSup_distrib x S := by
    apply le_antisymm
    · rw [le_iff, mul_toENNReal, sSup_toENNReal, ENNReal.add_iInf, iSup_toENNReal]
      refine iInf_mono fun y ↦ ?_
      rw [ENNReal.add_iInf, iSup_toENNReal]
      exact iInf_mono fun _ ↦ le_rfl
    · refine iSup₂_le fun y hy ↦ ?_
      rw [le_iff, mul_toENNReal, mul_toENNReal]
      exact add_le_add_right (le_iff.mp (le_sSup hy)) x.toENNReal
  sSup_mul_distrib S x := by
    apply le_antisymm
    · rw [le_iff, mul_toENNReal, sSup_toENNReal, ENNReal.iInf_add, iSup_toENNReal]
      refine iInf_mono fun y ↦ ?_
      rw [ENNReal.iInf_add, iSup_toENNReal]
      exact iInf_mono fun _ ↦ le_rfl
    · refine iSup₂_le fun y hy ↦ ?_
      rw [le_iff, mul_toENNReal, mul_toENNReal]
      exact add_le_add_left (le_iff.mp (le_sSup hy)) x.toENNReal

instance : MultiplicativeLattice.IsIntegral LawvereQuantale :=
  ⟨LawvereQuantale.ext rfl⟩

/-- Explicit residuation `[v, w] = w - v` (truncated subtraction in `[0, ∞]`) in
`LawvereQuantale` (`ex:[0,infty]-quantale`). -/
@[simp]
theorem rightMulResiduation_eq (v w : LawvereQuantale) :
    (v ⇨ᵣ w) = ⟨w.toENNReal - v.toENNReal⟩ := by
  apply le_antisymm
  · refine sSup_le ?_
    intro x (hx : v * x ≤ w)
    rw [le_iff, mul_toENNReal] at hx
    rw [le_iff]
    exact tsub_le_iff_left.mpr hx
  · rw [Quantale.le_rightMulResiduation_iff, le_iff, mul_toENNReal, add_comm]
    exact le_tsub_add

/-- Piecewise residuation formula `[v, w] = if v ≤ w then w - v else 0` in `[0, ∞]`. -/
theorem rightMulResiduation_eq_ite (v w : LawvereQuantale) :
    (v ⇨ᵣ w) = if v.toENNReal ≤ w.toENNReal then ⟨w.toENNReal - v.toENNReal⟩ else ⟨0⟩ := by
  rw [rightMulResiduation_eq]
  split_ifs with h
  · rfl
  · rw [tsub_eq_zero_of_le (le_of_not_ge h)]

end LawvereQuantale

end BooleanAndLawvereQuantales

section ThreeElementQuantales

/-- First three-element quantale on `3 = {0 < 1/2 < 1}`: the Heyting algebra `(3, ∧, 1)`
(`ex:3-quantale`). -/
abbrev Heyting3 : Type := MultiplicativeLattice.OfFrame (Fin 3)

/-- `Heyting3` is integral (`1 = ⊤`). -/
theorem heyting3_isIntegral : MultiplicativeLattice.IsIntegral Heyting3 := inferInstance

/-- Multiplication in `Heyting3` is idempotent. -/
theorem heyting3_idempotent (x : Heyting3) : x * x = x := inf_idem _

/-- `Heyting3` is completely distributive as a lattice. -/
theorem heyting3_completelyDistrib :
    Nonempty (CompletelyDistribLattice.MinimalAxioms Heyting3) :=
  let e := MultiplicativeLattice.OfFrame.orderIso (L := Fin 3)
  ⟨Function.Injective.completelyDistribLatticeMinimalAxioms
    (@CompletelyDistribLattice.MinimalAxioms.of (Fin 3) inferInstance)
    e e.injective
    (fun s ↦ e.map_sSup s)
    (fun s ↦ e.map_sInf s)⟩

/-- Second three-element quantale on `3 = {0 < 1/2 < 1}`: the non-integral idempotent Sugihara
monoid (`ex:3-quantale`). -/
@[ext]
structure Sugihara3 : Type where
  /-- Element `0, 1, 2` corresponding to `{0, 1/2, 1}`. -/
  val : Fin 3
  deriving DecidableEq, Fintype

namespace Sugihara3

instance : LinearOrder Sugihara3 :=
  LinearOrder.lift' val (fun _ _ h ↦ Sugihara3.ext h)

instance : BoundedOrder Sugihara3 where
  top := ⟨2⟩
  le_top x := Fin.le_last x.val
  bot := ⟨0⟩
  bot_le x := Fin.zero_le x.val

noncomputable instance : CompleteLattice Sugihara3 :=
  Fintype.toCompleteLattice Sugihara3

/-- Order isomorphism between `Sugihara3` and `Fin 3`. -/
def orderIso : Sugihara3 ≃o Fin 3 where
  toFun := Sugihara3.val
  invFun := Sugihara3.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- `Sugihara3` is completely distributive as a lattice. -/
theorem completelyDistrib :
    Nonempty (CompletelyDistribLattice.MinimalAxioms Sugihara3) :=
  ⟨Function.Injective.completelyDistribLatticeMinimalAxioms
    (@CompletelyDistribLattice.MinimalAxioms.of (Fin 3) inferInstance)
    orderIso orderIso.injective
    (fun s ↦ orderIso.map_sSup s)
    (fun s ↦ orderIso.map_sInf s)⟩

instance : CommMonoid Sugihara3 where
  mul x y :=
    match x.val, y.val with
    | ⟨0, _⟩, _ => ⟨0⟩
    | _, ⟨0, _⟩ => ⟨0⟩
    | ⟨1, _⟩, z => ⟨z⟩
    | z, ⟨1, _⟩ => ⟨z⟩
    | _, _ => ⟨2⟩
  mul_assoc x y z := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩; revert x y z; decide
  one := ⟨1⟩
  one_mul x := by rcases x with ⟨x⟩; revert x; decide
  mul_one x := by rcases x with ⟨x⟩; revert x; decide
  mul_comm x y := by rcases x with ⟨x⟩; rcases y with ⟨y⟩; revert x y; decide

instance : IsQuantale Sugihara3 :=
  isQuantaleOfFinite
    (fun ⟨x⟩ ↦ by revert x; decide)
    (fun ⟨x⟩ ⟨y⟩ ⟨z⟩ ↦ by revert x y z; decide)

/-- Multiplication in `Sugihara3` is idempotent. -/
theorem idempotent (x : Sugihara3) : x * x = x := by
  rcases x with ⟨x⟩; revert x; decide

/-- The multiplicative unit of `Sugihara3` is `1/2`, distinct from `⊤`. -/
theorem one_ne_top : (1 : Sugihara3) ≠ ⊤ := by decide

/-- `Sugihara3` is non-integral. -/
theorem not_isIntegral : ¬ MultiplicativeLattice.IsIntegral Sugihara3 := fun h ↦
  one_ne_top h.one_eq_top

/-- Exact residuation table of `Sugihara3` from Example 2.1(3) (`ex:3-quantale`). -/
theorem rightMulResiduation_table (v w : Sugihara3) :
    v ⇨ᵣ w =
      match v.val, w.val with
      | ⟨0, _⟩, _ => ⟨2⟩
      | ⟨1, _⟩, z => ⟨z⟩
      | ⟨2, _⟩, ⟨0, _⟩ => ⟨0⟩
      | ⟨2, _⟩, ⟨1, _⟩ => ⟨0⟩
      | _, _ => ⟨2⟩ := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro ⟨x⟩ (hx : v * ⟨x⟩ ≤ w)
    rcases v with ⟨v⟩; rcases w with ⟨w⟩
    revert v w x hx; decide
  · rw [Quantale.le_rightMulResiduation_iff]
    rcases v with ⟨v⟩; rcases w with ⟨w⟩; revert v w; decide

end Sugihara3

/-- Third three-element quantale on `3 = {0 < 1/2 < 1}`: the non-idempotent integral Łukasiewicz
quantale with `v * w = max(0, v + w - 1)` (`ex:3-quantale`). -/
@[ext]
structure Lukasiewicz3 : Type where
  /-- Element `0, 1, 2` corresponding to `{0, 1/2, 1}`. -/
  val : Fin 3
  deriving DecidableEq, Fintype

namespace Lukasiewicz3

instance : LinearOrder Lukasiewicz3 :=
  LinearOrder.lift' val (fun _ _ h ↦ Lukasiewicz3.ext h)

instance : BoundedOrder Lukasiewicz3 where
  top := ⟨2⟩
  le_top x := Fin.le_last x.val
  bot := ⟨0⟩
  bot_le x := Fin.zero_le x.val

noncomputable instance : CompleteLattice Lukasiewicz3 :=
  Fintype.toCompleteLattice Lukasiewicz3

/-- Order isomorphism between `Lukasiewicz3` and `Fin 3`. -/
def orderIso : Lukasiewicz3 ≃o Fin 3 where
  toFun := Lukasiewicz3.val
  invFun := Lukasiewicz3.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- `Lukasiewicz3` is completely distributive as a lattice. -/
theorem completelyDistrib :
    Nonempty (CompletelyDistribLattice.MinimalAxioms Lukasiewicz3) :=
  ⟨Function.Injective.completelyDistribLatticeMinimalAxioms
    (@CompletelyDistribLattice.MinimalAxioms.of (Fin 3) inferInstance)
    orderIso orderIso.injective
    (fun s ↦ orderIso.map_sSup s)
    (fun s ↦ orderIso.map_sInf s)⟩

instance : CommMonoid Lukasiewicz3 where
  mul x y := ⟨⟨x.val.val + y.val.val - 2, by omega⟩⟩
  mul_assoc x y z := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩; revert x y z; decide
  one := ⟨2⟩
  one_mul x := by rcases x with ⟨x⟩; revert x; decide
  mul_one x := by rcases x with ⟨x⟩; revert x; decide
  mul_comm x y := by rcases x with ⟨x⟩; rcases y with ⟨y⟩; revert x y; decide

instance : IsQuantale Lukasiewicz3 :=
  isQuantaleOfFinite
    (fun ⟨x⟩ ↦ by revert x; decide)
    (fun ⟨x⟩ ⟨y⟩ ⟨z⟩ ↦ by revert x y z; decide)

instance : MultiplicativeLattice.IsIntegral Lukasiewicz3 := ⟨rfl⟩

/-- `Lukasiewicz3` is non-idempotent (`(1/2) * (1/2) = 0 ≠ 1/2`). -/
theorem not_idempotent : (⟨1⟩ : Lukasiewicz3) * ⟨1⟩ ≠ ⟨1⟩ := by decide

/-- Explicit truncated-subtraction residuation formula `[v, w]` on `Lukasiewicz3`. -/
theorem rightMulResiduation_eq (v w : Lukasiewicz3) :
    v ⇨ᵣ w = ⟨⟨min 2 (2 - v.val.val + w.val.val), by omega⟩⟩ := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro ⟨x⟩ (hx : v * ⟨x⟩ ≤ w)
    rcases v with ⟨v⟩; rcases w with ⟨w⟩
    revert v w x hx; decide
  · rw [Quantale.le_rightMulResiduation_iff]
    rcases v with ⟨v⟩; rcases w with ⟨w⟩; revert v w; decide

end Lukasiewicz3

/-- **Uniqueness on `{0 < 1/2 < 1}`** (`main.tex:315`): every commutative unital quantale
structure on `Fin 3` (with its standard complete lattice order) coincides with Heyting `min`,
Sugihara `Sugihara3`, or Łukasiewicz `Lukasiewicz3`. -/
theorem fin3_quantale_classification (m : CommMonoid (Fin 3))
    (hq : @IsQuantale (Fin 3) m.toSemigroup (Fintype.toCompleteLattice (Fin 3))) :
    (m.mul = (fun x y ↦ x ⊓ y) ∧ m.one = 2) ∨
      (m.mul = (fun x y ↦ ((⟨x⟩ : Sugihara3) * ⟨y⟩).val) ∧ m.one = 1) ∨
      (m.mul = (fun x y ↦ ((⟨x⟩ : Lukasiewicz3) * ⟨y⟩).val) ∧ m.one = 2) := by
  have hbot : ∀ x : Fin 3, m.mul x 0 = 0 := fun x ↦
    @Quantale.mul_bot (Fin 3) m.toSemigroup (Fintype.toCompleteLattice (Fin 3)) hq x
  have h0_left : ∀ x : Fin 3, m.mul 0 x = 0 := fun x ↦
    (m.mul_comm 0 x).trans (hbot x)
  have hmul_sup : ∀ a b c : Fin 3, m.mul a (b ⊔ c) = m.mul a b ⊔ m.mul a c := by
    intro a b c
    let _ : CompleteLattice (Fin 3) := Fintype.toCompleteLattice (Fin 3)
    have h := @IsQuantale.mul_sSup_distrib (Fin 3) m.toSemigroup _ hq a {b, c}
    have h1 : sSup ({b, c} : Set (Fin 3)) = b ⊔ c := sSup_pair
    have h2 : (⨆ y ∈ ({b, c} : Set (Fin 3)), m.mul a y) = m.mul a b ⊔ m.mul a c := by
      rw [← sSup_image, Set.image_pair, sSup_pair]
    exact (congrArg (m.mul a) h1).symm.trans (h.trans h2)
  have hmono_right : ∀ {a b c : Fin 3}, b ≤ c → m.mul a b ≤ m.mul a c := by
    intro a b c hbc
    have hsup : b ⊔ c = c := sup_eq_right.mpr hbc
    have heq := hmul_sup a b c
    rw [hsup] at heq
    exact (le_sup_left : m.mul a b ≤ m.mul a b ⊔ m.mul a c).trans_eq heq.symm
  have hmono : ∀ {a b c d : Fin 3}, a ≤ b → c ≤ d → m.mul a c ≤ m.mul b d := by
    intro a b c d hab hcd
    calc
      m.mul a c ≤ m.mul a d := hmono_right hcd
      _ = m.mul d a := m.mul_comm a d
      _ ≤ m.mul d b := hmono_right hab
      _ = m.mul b d := m.mul_comm d b
  have hone_ne_0 : m.one ≠ 0 := fun h0 ↦ by
    have h2 : (2 : Fin 3) = m.mul m.one 2 := (m.one_mul 2).symm
    rw [h0, h0_left] at h2
    exact absurd h2 (by decide)
  have hcases : m.one = 1 ∨ m.one = 2 := by
    match h : m.one with
    | 0 => exact False.elim (hone_ne_0 h)
    | 1 => exact Or.inl rfl
    | 2 => exact Or.inr rfl
  rcases hcases with he1 | he2
  · right; left
    refine ⟨?_, he1⟩
    have h1x : ∀ x : Fin 3, m.mul 1 x = x := fun x ↦ by
      rw [← he1]; exact m.one_mul x
    have h22 : m.mul 2 2 = 2 := by
      have hge : (2 : Fin 3) ≤ m.mul 2 2 := by
        calc
          (2 : Fin 3) = m.mul 1 2 := (h1x 2).symm
          _ ≤ m.mul 2 2 := hmono (by decide) le_rfl
      exact le_antisymm (Fin.le_last _) hge
    funext x y
    fin_cases x <;> fin_cases y
    · exact hbot 0
    · exact h0_left 1
    · exact h0_left 2
    · exact hbot 1
    · exact h1x 1
    · exact h1x 2
    · exact hbot 2
    · exact (m.mul_comm 2 1).trans (h1x 2)
    · exact h22
  · have h2x : ∀ x : Fin 3, m.mul 2 x = x := fun x ↦ by
      rw [← he2]; exact m.one_mul x
    have h11_le : m.mul 1 1 ≤ 1 := by
      calc
        m.mul 1 1 ≤ m.mul 2 1 := hmono (by decide) le_rfl
        _ = 1 := h2x 1
    have h11_cases : m.mul 1 1 = 0 ∨ m.mul 1 1 = 1 := by
      match h11 : m.mul 1 1 with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr rfl
      | 2 => exfalso; rw [h11] at h11_le; exact absurd h11_le (by decide : ¬ ((2 : Fin 3) ≤ 1))
    rcases h11_cases with h11_0 | h11_1
    · right; right
      refine ⟨?_, he2⟩
      funext x y
      fin_cases x <;> fin_cases y
      · exact hbot 0
      · exact h0_left 1
      · exact h0_left 2
      · exact hbot 1
      · exact h11_0
      · exact (m.mul_comm 1 2).trans (h2x 1)
      · exact hbot 2
      · exact h2x 1
      · exact h2x 2
    · left
      refine ⟨?_, he2⟩
      funext x y
      fin_cases x <;> fin_cases y
      · exact hbot 0
      · exact h0_left 1
      · exact h0_left 2
      · exact hbot 1
      · exact h11_1
      · exact (m.mul_comm 1 2).trans (h2x 1)
      · exact hbot 2
      · exact h2x 1
      · exact h2x 2

end ThreeElementQuantales

section NonDistributiveQuantales

/-- Five-element diamond quantale `M₃` (`exle:Jipsen`, `main.tex:322-336`) built on
`DiamondM3` with unit `e = .b`, and atoms `a = .a`, `b = .c`. -/
@[ext]
structure QuantaleM3 : Type where
  /-- Underlying element of `DiamondM3`. -/
  val : DiamondM3
  deriving DecidableEq

namespace QuantaleM3

instance : Fintype QuantaleM3 :=
  Fintype.ofEquiv (Fin 5)
    { toFun := fun
        | 0 => ⟨.bot⟩
        | 1 => ⟨.a⟩
        | 2 => ⟨.b⟩
        | 3 => ⟨.c⟩
        | 4 => ⟨.top⟩
      invFun := fun
        | ⟨.bot⟩ => 0
        | ⟨.a⟩ => 1
        | ⟨.b⟩ => 2
        | ⟨.c⟩ => 3
        | ⟨.top⟩ => 4
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨x⟩ ↦ by cases x <;> rfl }

instance : Nontrivial QuantaleM3 := ⟨⟨⟨.bot⟩, ⟨.top⟩, by decide⟩⟩

instance : Lattice QuantaleM3 where
  le x y := x.val ≤ y.val
  le_refl x := le_refl x.val
  le_trans _ _ _ h₁ h₂ := le_trans h₁ h₂
  le_antisymm _ _ h₁ h₂ := QuantaleM3.ext (le_antisymm h₁ h₂)
  sup x y := ⟨x.val ⊔ y.val⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ := sup_le h₁ h₂
  inf x y := ⟨x.val ⊓ y.val⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ := le_inf h₁ h₂

/-- Order isomorphism between `QuantaleM3` and `DiamondM3`. -/
def orderIso : QuantaleM3 ≃o DiamondM3 where
  toFun := QuantaleM3.val
  invFun := QuantaleM3.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

instance : DecidableRel ((· ≤ ·) : QuantaleM3 → QuantaleM3 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x.val ≤ y.val))

instance : BoundedOrder QuantaleM3 where
  top := ⟨.top⟩
  le_top x := le_top (a := x.val)
  bot := ⟨.bot⟩
  bot_le x := bot_le (a := x.val)

noncomputable instance : CompleteLattice QuantaleM3 :=
  Fintype.toCompleteLattice QuantaleM3

instance : CommMonoid QuantaleM3 where
  mul x y :=
    match x, y with
    | ⟨.bot⟩, _ | _, ⟨.bot⟩ => ⟨.bot⟩
    | ⟨.b⟩, y => y
    | x, ⟨.b⟩ => x
    | ⟨.a⟩, ⟨.a⟩ => ⟨.a⟩
    | ⟨.a⟩, ⟨.c⟩ | ⟨.c⟩, ⟨.a⟩ => ⟨.bot⟩
    | ⟨.c⟩, ⟨.c⟩ => ⟨.c⟩
    | ⟨.top⟩, ⟨.a⟩ | ⟨.a⟩, ⟨.top⟩ => ⟨.a⟩
    | ⟨.top⟩, ⟨.c⟩ | ⟨.c⟩, ⟨.top⟩ => ⟨.c⟩
    | ⟨.top⟩, ⟨.top⟩ => ⟨.top⟩
  mul_assoc x y z := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩; cases x <;> cases y <;> cases z <;> rfl
  one := ⟨.b⟩
  one_mul x := by rcases x with ⟨x⟩; cases x <;> rfl
  mul_one x := by rcases x with ⟨x⟩; cases x <;> rfl
  mul_comm x y := by rcases x with ⟨x⟩; rcases y with ⟨y⟩; cases x <;> cases y <;> rfl

instance : IsQuantale QuantaleM3 :=
  isQuantaleOfFinite
    (fun ⟨x⟩ ↦ by cases x <;> rfl)
    (fun ⟨x⟩ ⟨y⟩ ⟨z⟩ ↦ by cases x <;> cases y <;> cases z <;> rfl)

/-- Multiplication in `QuantaleM3` is idempotent. -/
theorem idempotent (x : QuantaleM3) : x * x = x := by
  rcases x with ⟨x⟩; cases x <;> rfl

/-- `⊤ * a = a` in `QuantaleM3`. -/
theorem top_mul_a : (⊤ : QuantaleM3) * ⟨.a⟩ = ⟨.a⟩ := rfl

/-- `⊤ * b = b` in `QuantaleM3`. -/
theorem top_mul_b : (⊤ : QuantaleM3) * ⟨.c⟩ = ⟨.c⟩ := rfl

/-- `a * b = ⊥` in `QuantaleM3`. -/
theorem a_mul_b : (⟨.a⟩ : QuantaleM3) * ⟨.c⟩ = ⊥ := rfl

/-- `QuantaleM3` is modular as a lattice. -/
instance : IsModularLattice QuantaleM3 where
  sup_inf_le_assoc_of_le {_} y {_} hxz := sup_inf_le_assoc_of_le y.val hxz

/-- `QuantaleM3` is not distributive as a lattice. -/
theorem not_isDistribLattice : ¬ IsDistribLattice QuantaleM3 :=
  fun h ↦ DiamondM3.not_isDistribLattice (orderIso.isDistribLattice_iff.mp h)

/-- Exact 5×5 residuation table `[v, w]` on `QuantaleM3` (`main.tex:1284-1298`). -/
theorem rightMulResiduation_table (v w : QuantaleM3) :
    v ⇨ᵣ w =
      match v.val, w.val with
      | .bot, _ => ⟨.top⟩
      | .a, .bot => ⟨.c⟩
      | .a, .a => ⟨.top⟩
      | .a, .b => ⟨.c⟩
      | .a, .c => ⟨.c⟩
      | .a, .top => ⟨.top⟩
      | .b, x => ⟨x⟩
      | .c, .bot => ⟨.a⟩
      | .c, .a => ⟨.a⟩
      | .c, .b => ⟨.a⟩
      | .c, .c => ⟨.top⟩
      | .c, .top => ⟨.top⟩
      | .top, .bot => ⟨.bot⟩
      | .top, .a => ⟨.a⟩
      | .top, .b => ⟨.bot⟩
      | .top, .c => ⟨.c⟩
      | .top, .top => ⟨.top⟩ := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro ⟨x⟩ (hx : v * ⟨x⟩ ≤ w)
    rcases v with ⟨v⟩; rcases w with ⟨w⟩
    cases v <;> cases w <;> cases x <;> revert hx <;> decide
  · rw [Quantale.le_rightMulResiduation_iff]
    rcases v with ⟨v⟩; rcases w with ⟨w⟩
    cases v <;> cases w <;> decide

lemma bot_eq : (⊥ : QuantaleM3) = ⟨.bot⟩ := rfl

lemma top_eq : (⊤ : QuantaleM3) = ⟨.top⟩ := rfl

lemma one_eq : (1 : QuantaleM3) = ⟨.b⟩ := rfl

lemma le_iff (x y : QuantaleM3) : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

lemma sup_eq (x y : QuantaleM3) : x ⊔ y = ⟨x.val ⊔ y.val⟩ := rfl

lemma inf_eq (x y : QuantaleM3) : x ⊓ y = ⟨x.val ⊓ y.val⟩ := rfl

/-- Exact 5×5 multiplication table on `QuantaleM3`. -/
theorem mul_table (x y : QuantaleM3) :
    x * y =
      match x.val, y.val with
      | .bot, _ | _, .bot => ⟨.bot⟩
      | .b, z => ⟨z⟩
      | z, .b => ⟨z⟩
      | .a, .a => ⟨.a⟩
      | .a, .c | .c, .a => ⟨.bot⟩
      | .c, .c => ⟨.c⟩
      | .top, .a | .a, .top => ⟨.a⟩
      | .top, .c | .c, .top => ⟨.c⟩
      | .top, .top => ⟨.top⟩ := by
  rcases x with ⟨x⟩; rcases y with ⟨y⟩
  cases x <;> cases y <;> rfl

end QuantaleM3

/-- Five-element non-modular pentagon quantale `N₅` (`exle:Jipsen`, `main.tex:337-353`) built on
`PentagonN5` with unit `e = .c` and side chain `.a < .b`. -/
@[ext]
structure QuantaleN5 : Type where
  /-- Underlying element of `PentagonN5`. -/
  val : PentagonN5
  deriving DecidableEq

namespace QuantaleN5

instance : Fintype QuantaleN5 :=
  Fintype.ofEquiv (Fin 5)
    { toFun := fun
        | 0 => ⟨.bot⟩
        | 1 => ⟨.a⟩
        | 2 => ⟨.b⟩
        | 3 => ⟨.c⟩
        | 4 => ⟨.top⟩
      invFun := fun
        | ⟨.bot⟩ => 0
        | ⟨.a⟩ => 1
        | ⟨.b⟩ => 2
        | ⟨.c⟩ => 3
        | ⟨.top⟩ => 4
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨x⟩ ↦ by cases x <;> rfl }

instance : Nontrivial QuantaleN5 := ⟨⟨⟨.bot⟩, ⟨.top⟩, by decide⟩⟩

instance : Lattice QuantaleN5 where
  le x y := x.val ≤ y.val
  le_refl x := le_refl x.val
  le_trans _ _ _ h₁ h₂ := le_trans h₁ h₂
  le_antisymm _ _ h₁ h₂ := QuantaleN5.ext (le_antisymm h₁ h₂)
  sup x y := ⟨x.val ⊔ y.val⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ := sup_le h₁ h₂
  inf x y := ⟨x.val ⊓ y.val⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ := le_inf h₁ h₂

/-- Order isomorphism between `QuantaleN5` and `PentagonN5`. -/
def orderIso : QuantaleN5 ≃o PentagonN5 where
  toFun := QuantaleN5.val
  invFun := QuantaleN5.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

instance : DecidableRel ((· ≤ ·) : QuantaleN5 → QuantaleN5 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (PentagonN5.supFun x.val y.val = y.val))

instance : BoundedOrder QuantaleN5 where
  top := ⟨.top⟩
  le_top x := by rcases x with ⟨x⟩; cases x <;> decide
  bot := ⟨.bot⟩
  bot_le x := by rcases x with ⟨x⟩; cases x <;> decide

noncomputable instance : CompleteLattice QuantaleN5 :=
  Fintype.toCompleteLattice QuantaleN5

instance : CommMonoid QuantaleN5 where
  mul x y :=
    match x, y with
    | ⟨.bot⟩, _ | _, ⟨.bot⟩ => ⟨.bot⟩
    | ⟨.c⟩, y => y
    | x, ⟨.c⟩ => x
    | ⟨.a⟩, ⟨.a⟩ | ⟨.a⟩, ⟨.b⟩ | ⟨.b⟩, ⟨.a⟩ | ⟨.a⟩, ⟨.top⟩ | ⟨.top⟩, ⟨.a⟩ => ⟨.a⟩
    | ⟨.b⟩, ⟨.b⟩ | ⟨.b⟩, ⟨.top⟩ | ⟨.top⟩, ⟨.b⟩ => ⟨.b⟩
    | ⟨.top⟩, ⟨.top⟩ => ⟨.top⟩
  mul_assoc x y z := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩; cases x <;> cases y <;> cases z <;> rfl
  one := ⟨.c⟩
  one_mul x := by rcases x with ⟨x⟩; cases x <;> rfl
  mul_one x := by rcases x with ⟨x⟩; cases x <;> rfl
  mul_comm x y := by rcases x with ⟨x⟩; rcases y with ⟨y⟩; cases x <;> cases y <;> rfl

instance : IsQuantale QuantaleN5 :=
  isQuantaleOfFinite
    (fun ⟨x⟩ ↦ by cases x <;> rfl)
    (fun ⟨x⟩ ⟨y⟩ ⟨z⟩ ↦ by cases x <;> cases y <;> cases z <;> rfl)

/-- Multiplication in `QuantaleN5` is idempotent. -/
theorem idempotent (x : QuantaleN5) : x * x = x := by
  rcases x with ⟨x⟩; cases x <;> rfl

/-- `a * b = a` in `QuantaleN5`. -/
theorem a_mul_b : (⟨.a⟩ : QuantaleN5) * ⟨.b⟩ = ⟨.a⟩ := rfl

/-- `a * ⊤ = a` in `QuantaleN5`. -/
theorem a_mul_top : (⟨.a⟩ : QuantaleN5) * ⊤ = ⟨.a⟩ := rfl

/-- `⊤ * b = b` in `QuantaleN5`. -/
theorem top_mul_b : (⊤ : QuantaleN5) * ⟨.b⟩ = ⟨.b⟩ := rfl

/-- `QuantaleN5` is not modular as a lattice (`a ≤ b` yet `a ⊔ (c ⊓ b) = a < b = (a ⊔ c) ⊓ b`). -/
theorem not_isModularLattice : ¬ IsModularLattice QuantaleN5 := fun h ↦ by
  let _ := h
  have hle : (⟨.a⟩ ⊔ ⟨.c⟩) ⊓ (⟨.b⟩ : QuantaleN5) ≤ ⟨.a⟩ ⊔ (⟨.c⟩ ⊓ ⟨.b⟩) :=
    sup_inf_le_assoc_of_le (x := (⟨.a⟩ : QuantaleN5)) (z := ⟨.b⟩) ⟨.c⟩ (by decide)
  exact absurd hle (by decide)

/-- `QuantaleN5` is not distributive as a lattice. -/
theorem not_isDistribLattice : ¬ IsDistribLattice QuantaleN5 := fun h ↦ by
  have heq : (⟨.a⟩ : QuantaleN5) ⊔ (⟨.b⟩ ⊓ ⟨.c⟩) = (⟨.a⟩ ⊔ ⟨.b⟩) ⊓ (⟨.a⟩ ⊔ ⟨.c⟩) :=
    h.sup_inf_left ⟨.a⟩ ⟨.b⟩ ⟨.c⟩
  exact PentagonN5.noConfusion (congrArg QuantaleN5.val heq)

lemma bot_eq : (⊥ : QuantaleN5) = ⟨.bot⟩ := rfl

lemma top_eq : (⊤ : QuantaleN5) = ⟨.top⟩ := rfl

lemma one_eq : (1 : QuantaleN5) = ⟨.c⟩ := rfl

lemma le_iff (x y : QuantaleN5) : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

lemma sup_eq (x y : QuantaleN5) : x ⊔ y = ⟨x.val ⊔ y.val⟩ := rfl

lemma inf_eq (x y : QuantaleN5) : x ⊓ y = ⟨x.val ⊓ y.val⟩ := rfl

/-- Exact 5×5 multiplication table on `QuantaleN5`. -/
theorem mul_table (x y : QuantaleN5) :
    x * y =
      match x.val, y.val with
      | .bot, _ | _, .bot => ⟨.bot⟩
      | .c, z => ⟨z⟩
      | z, .c => ⟨z⟩
      | .a, .a | .a, .b | .b, .a | .a, .top | .top, .a => ⟨.a⟩
      | .b, .b | .b, .top | .top, .b => ⟨.b⟩
      | .top, .top => ⟨.top⟩ := by
  rcases x with ⟨x⟩; rcases y with ⟨y⟩
  cases x <;> cases y <;> rfl

/-- Exact 5×5 residuation table `[v, w]` on `QuantaleN5`. -/
theorem rightMulResiduation_table (v w : QuantaleN5) :
    v ⇨ᵣ w =
      match v.val, w.val with
      | .bot, _ => ⟨.top⟩
      | .c, z => ⟨z⟩
      | .a, .bot | .a, .c => ⟨.bot⟩
      | .a, .a | .a, .b | .a, .top => ⟨.top⟩
      | .b, .bot | .b, .c => ⟨.bot⟩
      | .b, .a => ⟨.a⟩
      | .b, .b | .b, .top => ⟨.top⟩
      | .top, .bot | .top, .c => ⟨.bot⟩
      | .top, .a => ⟨.a⟩
      | .top, .b => ⟨.b⟩
      | .top, .top => ⟨.top⟩ := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro ⟨x⟩ (hx : v * ⟨x⟩ ≤ w)
    rcases v with ⟨v⟩; rcases w with ⟨w⟩
    cases v <;> cases w <;> cases x <;> revert hx <;> decide
  · rw [Quantale.le_rightMulResiduation_iff]
    rcases v with ⟨v⟩; rcases w with ⟨w⟩
    cases v <;> cases w <;> decide

end QuantaleN5

end NonDistributiveQuantales

end Papers.arxiv_2112_13290
