module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Curi, "Constructive Strong
   Regularity and the extension property of a compactification", arXiv:2105.07457 (Ann. Pure
   Appl. Logic, 2023, DOI: https://doi.org/10.1016/j.apal.2022.103154),
   https://arxiv.org/abs/2105.07457. Original paper copyright (c) 2021-2023 Giovanni Curi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import PaperLib.Order.CompleteLattice.InflationaryFixedPoint
public import PaperLib.Order.FormalTopology.BasicCover
public import PaperLib.Order.Frame.Regular
public import Mathlib.Order.Sublattice

/-!
# Largest Interpolative Subrelations, Strong Regularity, and Sub-pcd-Lattices

Formalization of coinductive largest interpolative subrelations, strong regularity, strongly regular
bases, sub-pseudocomplemented distributive lattices (`B^*`), and the interpolation-in-sublattices
lemma for compact regular frames from Giovanni Curi, *Constructive Strong Regularity and the
extension property of a compactification* (`arXiv:2105.07457`).

## Main declarations

- **Largest interpolative subrelation**: `Papers.arxiv_2105_07457.Order.IsInterpolative`,
  `Papers.arxiv_2105_07457.Order.interpStep`,
  `Papers.arxiv_2105_07457.Order.isDeflationaryOperator_inf_interpStep`,
  `Papers.arxiv_2105_07457.Order.not_isDeflationaryOperator_interpStep`,
  `Papers.arxiv_2105_07457.Order.largestInterpolative`,
  `Papers.arxiv_2105_07457.Order.largestInterpolative_eq_interiorFixedPoint`,
  `Papers.arxiv_2105_07457.Order.largestInterpolative_eq_interiorFixedPoint_inf`,
  `Papers.arxiv_2105_07457.Order.largestInterpolative_le`,
  `Papers.arxiv_2105_07457.Order.isInterpolative_largestInterpolative`,
  `Papers.arxiv_2105_07457.Order.le_largestInterpolative`.
- **Strong regularity and bases**: `Papers.arxiv_2105_07457.Order.StrongRatherBelow`,
  `Papers.arxiv_2105_07457.Order.StrongRatherBelowOn`,
  `Papers.arxiv_2105_07457.Order.StrongRatherBelowOn.mono`,
  `Papers.arxiv_2105_07457.Order.IsStronglyRegular`,
  `Papers.arxiv_2105_07457.Order.isStronglyRegular_iff`,
  `Papers.arxiv_2105_07457.Order.isStronglyRegular_iff_forall_eq_sSup_strongRatherBelow`,
  `Papers.arxiv_2105_07457.Order.IsStronglyRegularBasis`,
  `Papers.arxiv_2105_07457.Order.IsStronglyRegularBasis.isStronglyRegular`,
  `Papers.arxiv_2105_07457.Order.exists_isStronglyRegularBasis_of_isStronglyRegular`,
  `Papers.arxiv_2105_07457.Order.IsStronglyRegularBasis.mono`.
- **Pseudocomplemented distributive lattices and `B^*`**:
  `Papers.arxiv_2105_07457.Order.PcdLattice`,
  `Papers.arxiv_2105_07457.Order.instPcdLatticeOfHeytingAlgebra`,
  `Papers.arxiv_2105_07457.Order.IsSubPcdLattice`,
  `Papers.arxiv_2105_07457.Order.SubpcdLattice`,
  `Papers.arxiv_2105_07457.Order.SubpcdLattice.instPcdLatticeCoe`,
  `Papers.arxiv_2105_07457.Order.SubpcdLattice.closure`,
  `Papers.arxiv_2105_07457.Order.SubpcdLattice.InductiveMem`,
  `Papers.arxiv_2105_07457.Order.SubpcdLattice.mem_closure_iff_inductiveMem`,
  `Papers.arxiv_2105_07457.Order.SubpcdLattice.isSuplatticeBase_closure`.
- **Compact regular sublattice interpolation**:
  `Papers.arxiv_2105_07457.Order.exists_finset_ratherBelow_chain_of_ratherBelow_sSup`,
  `Papers.arxiv_2105_07457.Order.exists_ratherBelow_chain_of_ratherBelow_on_sublattice`,
  `Papers.arxiv_2105_07457.Order.IsStronglyRegularBasis.of_isCompact_of_isRegular_sublattice`.
- **Witnesses**: `Papers.arxiv_2105_07457.Order.isStronglyRegularBasis_univ_bool`,
  `Papers.arxiv_2105_07457.Order.isStronglyRegular_univ_bool`,
  `Papers.arxiv_2105_07457.Order.not_isStronglyRegular_of_isSuplatticeBase_fin_three`,
  `Papers.arxiv_2105_07457.Order.not_isStronglyRegular_univ_fin_three`,
  `Papers.arxiv_2105_07457.Order.not_isStronglyRegularBasis_univ_fin_three`,
  `Papers.arxiv_2105_07457.Order.not_isInterpolative_curiLiteralRefinement_bool`.

## Source correspondence

- `main.tex` (`arXiv:2105.07457`):
  - Section 1, `\label{largestinterpolativesubrelation}` (lines 214–220):
    `Papers.arxiv_2105_07457.Order.IsInterpolative`, `Papers.arxiv_2105_07457.Order.interpStep`,
    `Papers.arxiv_2105_07457.Order.largestInterpolative`,
    `Papers.arxiv_2105_07457.Order.largestInterpolative_eq_interiorFixedPoint`,
    `Papers.arxiv_2105_07457.Order.largestInterpolative_le`,
    `Papers.arxiv_2105_07457.Order.isInterpolative_largestInterpolative`,
    `Papers.arxiv_2105_07457.Order.le_largestInterpolative`.
  - Section 3, `\label{strongregularity}` (lines 355–421):
    `Papers.arxiv_2105_07457.Order.StrongRatherBelow`,
    `Papers.arxiv_2105_07457.Order.StrongRatherBelowOn`,
    `Papers.arxiv_2105_07457.Order.StrongRatherBelowOn.mono` (unlabelled Lemma, lines 398–402),
    `Papers.arxiv_2105_07457.Order.IsStronglyRegular`,
    `Papers.arxiv_2105_07457.Order.isStronglyRegular_iff_forall_eq_sSup_strongRatherBelow`,
    `Papers.arxiv_2105_07457.Order.IsStronglyRegularBasis`,
    `Papers.arxiv_2105_07457.Order.IsStronglyRegularBasis.isStronglyRegular`,
    `Papers.arxiv_2105_07457.Order.exists_isStronglyRegularBasis_of_isStronglyRegular`,
    `Papers.arxiv_2105_07457.Order.IsStronglyRegularBasis.mono`.
  - Section 3 & Section 4, `B^*` and pcd-lattices (lines 424–449, 489):
    `Papers.arxiv_2105_07457.Order.PcdLattice`, `Papers.arxiv_2105_07457.Order.IsSubPcdLattice`,
    `Papers.arxiv_2105_07457.Order.SubpcdLattice`,
    `Papers.arxiv_2105_07457.Order.SubpcdLattice.closure`,
    `Papers.arxiv_2105_07457.Order.SubpcdLattice.InductiveMem`,
    `Papers.arxiv_2105_07457.Order.SubpcdLattice.isSuplatticeBase_closure`.
  - Section 3, `\label{lemmacr}` (lines 453–468):
    `Papers.arxiv_2105_07457.Order.exists_finset_ratherBelow_chain_of_ratherBelow_sSup`,
    `Papers.arxiv_2105_07457.Order.exists_ratherBelow_chain_of_ratherBelow_on_sublattice`,
    `Papers.arxiv_2105_07457.Order.IsStronglyRegularBasis.of_isCompact_of_isRegular_sublattice`.

## Formalization Notes

- Section 3, lines 371–379 and 416–417 (proof of `\label{stronglyregularbase}`): the literal
  refinement condition on chains writes sets `{x_0, ..., x_n}` with unanchored
  `∀ k < n, ∃ k' < m, x_k ≺_0 y_{k'} ≺_0 x_{k+1}`. On `Bool`, the singleton family
  `S₀ = {[false, true]}` satisfies `∀ l₁ ∈ S₀, ∃ l₂ ∈ S₀, R l₁ l₂` under that literal
  condition while `R'` fails to interpolate
  (`Papers.arxiv_2105_07457.Order.not_isInterpolative_curiLiteralRefinement_bool`). Formalizing
  chains as ordered `List L` sequences and requiring a strictly monotone index embedding `φ` with
  `φ k < k' < φ (k + 1)` repairs the proof step faithfully.
- Section 3, lines 384–386: the second `∀ l₁ ∈ S, ∃ l₂ ∈ S` in the collection of `V'` is a
  typographical slip for `∀ l₁ ∈ S₀, ∃ l₂ ∈ S₀` (matching lines 382 and 414).
- Section 3, line 460 (proof of `\label{lemmacr}`): `s₀` is a finite subset of `{b^*} ∪ P` rather
  than necessarily of `P` when `b^* ∉ P`, though its `P`-part `v₀` is a finite subset of `P`.
-/

@[expose] public section

namespace Papers.arxiv_2105_07457

open FormalTopology
open _root_.Order

namespace Order

/-! ### Part 1: Largest interpolative subrelation -/

section Interpolative

variable {A : Type*}

/-- A binary relation `R` on `A` is *interpolative* if whenever `R x y`, there exists an
intermediate element `z : A` with `R x z` and `R z y`. -/
def IsInterpolative (R : A → A → Prop) : Prop :=
  ∀ x y, R x y → ∃ z, R x z ∧ R z y

/-- Definitional unfolding of `Order.IsInterpolative`. -/
theorem isInterpolative_def (R : A → A → Prop) :
    IsInterpolative R ↔ ∀ x y, R x y → ∃ z, R x z ∧ R z y := Iff.rfl

/-- Characterization of `Order.IsInterpolative`. -/
@[simp, grind =]
lemma isInterpolative_iff (R : A → A → Prop) :
    IsInterpolative R ↔ ∀ x y, R x y → ∃ z, R x z ∧ R z y := Iff.rfl

/-- One coinductive refinement step associated to a binary relation `R`:
`interpStep R Y x z` holds iff `(x, z) ∈ R` and there exists `y` with `(x, y), (y, z) ∈ R ∩ Y`. -/
def interpStep (R Y : A → A → Prop) (x z : A) : Prop :=
  R x z ∧ ∃ y, R x y ∧ R y z ∧ Y x y ∧ Y y z

/-- Definitional characterization of `Order.interpStep`. -/
theorem interpStep_def (R Y : A → A → Prop) :
    interpStep R Y = fun x z ↦ R x z ∧ ∃ y, R x y ∧ R y z ∧ Y x y ∧ Y y z := rfl

/-- Pointwise evaluation characterization of `Order.interpStep`. -/
@[simp, grind =]
lemma interpStep_apply (R Y : A → A → Prop) (x z : A) :
    interpStep R Y x z ↔ R x z ∧ ∃ y, R x y ∧ R y z ∧ Y x y ∧ Y y z := Iff.rfl

/-- `Order.interpStep R` is monotone in `Y`. -/
theorem monotone_interpStep (R : A → A → Prop) : Monotone (interpStep R) := by
  intro Y₁ Y₂ hY x z ⟨hxz, y, hxy, hyz, h1, h2⟩
  exact ⟨hxz, y, hxy, hyz, hY x y h1, hY y z h2⟩

/-- Every relation produced by `Order.interpStep R` is contained in `R`. -/
theorem interpStep_le (R Y : A → A → Prop) : interpStep R Y ≤ R :=
  fun _ _ h ↦ h.1

/-- For a subrelation `Y ≤ R`, `Y ≤ interpStep R Y` holds if and only if `Y` is interpolative. -/
theorem le_interpStep_iff_of_le {R Y : A → A → Prop} (hYR : Y ≤ R) :
    Y ≤ interpStep R Y ↔ IsInterpolative Y := by
  refine ⟨fun h x z hxz ↦ ?_, fun h x z hxz ↦ ?_⟩
  · obtain ⟨_, y, _, _, hxy, hyz⟩ := h x z hxz
    exact ⟨y, hxy, hyz⟩
  · obtain ⟨y, hxy, hyz⟩ := h x z hxz
    exact ⟨hYR x z hxz, y, hYR x y hxy, hYR y z hyz, hxy, hyz⟩

/-- `fun Y ↦ Y ⊓ interpStep R Y` is a deflationary operator on `A → A → Prop` with the same
postfixed points below `R` as `interpStep R`. -/
theorem isDeflationaryOperator_inf_interpStep (R : A → A → Prop) :
    IsDeflationaryOperator (fun Y : A → A → Prop ↦ Y ⊓ interpStep R Y) := by
  rw [isDeflationaryOperator_iff]
  refine ⟨fun Y₁ Y₂ hY ↦ ?_, fun Y ↦ inf_le_left⟩
  exact inf_le_inf hY (monotone_interpStep R hY)

/-- Non-tautology witness: `Order.interpStep` itself is not deflationary on arbitrary relations,
as shown on `Fin 3` with `R = ⊤` and `Y = {(0, 1), (1, 2)}`. -/
theorem not_isDeflationaryOperator_interpStep :
    ¬ IsDeflationaryOperator (interpStep (fun _ _ : Fin 3 ↦ True)) := by
  intro h
  rw [isDeflationaryOperator_iff] at h
  let Y : Fin 3 → Fin 3 → Prop := fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
  have hle : interpStep (fun _ _ : Fin 3 ↦ True) Y 0 2 := by
    refine ⟨trivial, 1, trivial, trivial, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  have hY : Y 0 2 := h.2 Y 0 2 hle
  rcases hY with ⟨_, h2⟩ | ⟨h0, _⟩ <;> exact absurd (by first | exact h2 | exact h0) (by decide)

/-- The largest interpolative subrelation contained in a binary relation `R`. -/
def largestInterpolative (R : A → A → Prop) : A → A → Prop :=
  ⨆ (Y : {Y : A → A → Prop // Y ≤ R ∧ IsInterpolative Y}), Y.1

/-- Definitional formula for `Order.largestInterpolative`. -/
theorem largestInterpolative_def (R : A → A → Prop) :
    largestInterpolative R = ⨆ (Y : {Y : A → A → Prop // Y ≤ R ∧ IsInterpolative Y}), Y.1 :=
  rfl

/-- Elementwise characterization of `Order.largestInterpolative`. -/
@[grind =]
theorem largestInterpolative_iff (R : A → A → Prop) (x y : A) :
    largestInterpolative R x y ↔ ∃ Y : A → A → Prop, Y ≤ R ∧ IsInterpolative Y ∧ Y x y := by
  change (⨆ (Y : {Y : A → A → Prop // Y ≤ R ∧ IsInterpolative Y}), Y.1) x y ↔ _
  simp only [iSup_apply, iSup_Prop_eq, Subtype.exists]
  exact ⟨fun ⟨Y, ⟨h1, h2⟩, h3⟩ ↦ ⟨Y, h1, h2, h3⟩, fun ⟨Y, h1, h2, h3⟩ ↦ ⟨Y, ⟨h1, h2⟩, h3⟩⟩

/-- Coinductive characterization: `Order.largestInterpolative R` coincides with
`Order.interiorFixedPoint (interpStep R) R`. -/
theorem largestInterpolative_eq_interiorFixedPoint (R : A → A → Prop) :
    largestInterpolative R = interiorFixedPoint (interpStep R) R := by
  rw [interiorFixedPoint_eq_sSup]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ⟨Y, hYR, hYI⟩ ↦ le_sSup ?_
    exact ⟨hYR, (le_interpStep_iff_of_le hYR).mpr hYI⟩
  · refine sSup_le fun Y ⟨hYR, hYstep⟩ x z hxz ↦ ?_
    rw [largestInterpolative_iff]
    exact ⟨Y, hYR, (le_interpStep_iff_of_le hYR).mp hYstep, hxz⟩

/-- Fixed-point characterization via the deflationary operator `Y ↦ Y ⊓ interpStep R Y`. -/
theorem largestInterpolative_eq_interiorFixedPoint_inf (R : A → A → Prop) :
    largestInterpolative R =
      interiorFixedPoint (fun Y : A → A → Prop ↦ Y ⊓ interpStep R Y) R := by
  rw [largestInterpolative_eq_interiorFixedPoint, interiorFixedPoint_eq_sSup,
    interiorFixedPoint_eq_sSup]
  congr 1
  ext Y
  simp [le_inf_iff]

/-- The largest interpolative subrelation of `R` is contained in `R`. -/
theorem largestInterpolative_le (R : A → A → Prop) : largestInterpolative R ≤ R := by
  rw [largestInterpolative_eq_interiorFixedPoint]
  exact interiorFixedPoint_le (interpStep R) R

/-- `Order.largestInterpolative R` is itself interpolative. -/
theorem isInterpolative_largestInterpolative (R : A → A → Prop) :
    IsInterpolative (largestInterpolative R) := by
  rw [largestInterpolative_eq_interiorFixedPoint_inf]
  have hfix := (isDeflationaryOperator_inf_interpStep R).interiorFixedPoint_fixed R
  have hle_R : interiorFixedPoint (fun Y : A → A → Prop ↦ Y ⊓ interpStep R Y) R ≤ R :=
    interiorFixedPoint_le _ R
  have hle_step :
      interiorFixedPoint (fun Y : A → A → Prop ↦ Y ⊓ interpStep R Y) R ≤
        interpStep R (interiorFixedPoint (fun Y : A → A → Prop ↦ Y ⊓ interpStep R Y) R) := by
    calc interiorFixedPoint (fun Y : A → A → Prop ↦ Y ⊓ interpStep R Y) R
      _ = interiorFixedPoint (fun Y : A → A → Prop ↦ Y ⊓ interpStep R Y) R ⊓
            interpStep R (interiorFixedPoint (fun Y : A → A → Prop ↦ Y ⊓ interpStep R Y) R) :=
          hfix.symm
      _ ≤ interpStep R (interiorFixedPoint (fun Y : A → A → Prop ↦ Y ⊓ interpStep R Y) R) :=
          inf_le_right
  exact (le_interpStep_iff_of_le hle_R).mp hle_step

/-- Every interpolative subrelation of `R` is contained in `Order.largestInterpolative R`. -/
theorem le_largestInterpolative {R Y : A → A → Prop} (hYR : Y ≤ R) (hY : IsInterpolative Y) :
    Y ≤ largestInterpolative R := by
  rw [largestInterpolative_eq_interiorFixedPoint]
  exact le_interiorFixedPoint hYR ((le_interpStep_iff_of_le hYR).mpr hY)

/-- `Order.largestInterpolative` is monotone in `R`. -/
theorem largestInterpolative_mono {R₁ R₂ : A → A → Prop} (h : R₁ ≤ R₂) :
    largestInterpolative R₁ ≤ largestInterpolative R₂ :=
  le_largestInterpolative ((largestInterpolative_le R₁).trans h)
    (isInterpolative_largestInterpolative R₁)

/-- `Order.largestInterpolative R = R` if and only if `R` is interpolative. -/
theorem largestInterpolative_eq_self_iff {R : A → A → Prop} :
    largestInterpolative R = R ↔ IsInterpolative R :=
  ⟨fun h ↦ h ▸ isInterpolative_largestInterpolative R,
    fun h ↦ le_antisymm (largestInterpolative_le R) (le_largestInterpolative le_rfl h)⟩

/-- `Order.largestInterpolative` is idempotent. -/
@[simp]
theorem largestInterpolative_idem (R : A → A → Prop) :
    largestInterpolative (largestInterpolative R) = largestInterpolative R :=
  largestInterpolative_eq_self_iff.mpr (isInterpolative_largestInterpolative R)

end Interpolative

/-! ### Part 2: Strong regularity and strongly regular bases -/

/-- The largest interpolative relation `≺₀` contained in the rather-below relation on `L`. -/
def StrongRatherBelow (L : Type*) [Order.Frame L] : L → L → Prop :=
  largestInterpolative (Order.RatherBelow (L := L))

section StrongRegularity

variable {L : Type*} [Order.Frame L]

/-- Definitional equation for `Order.StrongRatherBelow`. -/
theorem strongRatherBelow_def :
    StrongRatherBelow L = largestInterpolative (Order.RatherBelow (L := L)) := rfl

/-- `StrongRatherBelow L a b` implies `RatherBelow a b`. -/
theorem StrongRatherBelow.ratherBelow {a b : L} (h : StrongRatherBelow L a b) :
    RatherBelow a b :=
  largestInterpolative_le (Order.RatherBelow (L := L)) a b h

/-- `StrongRatherBelow L a b` implies `a ≤ b`. -/
theorem StrongRatherBelow.le {a b : L} (h : StrongRatherBelow L a b) : a ≤ b :=
  h.ratherBelow.le

/-- `Order.StrongRatherBelow L` is interpolative. -/
theorem isInterpolative_strongRatherBelow : IsInterpolative (StrongRatherBelow L) :=
  isInterpolative_largestInterpolative (Order.RatherBelow (L := L))

/-- Every interpolative subrelation of `RatherBelow` on `L` is contained in
`Order.StrongRatherBelow L`. -/
theorem le_strongRatherBelow {Y : L → L → Prop} (hYR : Y ≤ RatherBelow)
    (hY : IsInterpolative Y) : Y ≤ StrongRatherBelow L :=
  le_largestInterpolative hYR hY

/-- `Order.StrongRatherBelow L` is antitone on the left and monotone on the right. -/
theorem StrongRatherBelow.mono {u v x y : L} (hx : x ≤ u) (huv : StrongRatherBelow L u v)
    (hy : v ≤ y) : StrongRatherBelow L x y := by
  let R : L → L → Prop := fun a b ↦ ∃ u' v' : L, a ≤ u' ∧ StrongRatherBelow L u' v' ∧ v' ≤ b
  have hRle : R ≤ RatherBelow := by
    rintro a b ⟨u', v', hau, huv', hvb⟩
    exact huv'.ratherBelow.mono hau hvb
  have hRinterp : IsInterpolative R := by
    rintro a b ⟨u', v', hau, huv', hvb⟩
    obtain ⟨w, huw, hwv⟩ := isInterpolative_strongRatherBelow u' v' huv'
    exact ⟨w, ⟨u', w, hau, huw, le_rfl⟩, ⟨w, v', le_rfl, hwv, hvb⟩⟩
  exact le_strongRatherBelow hRle hRinterp x y ⟨u, v, hx, huv, hy⟩

/-- `⊥` is strongly rather below every element of `L`. -/
@[simp]
theorem bot_strongRatherBelow (a : L) : StrongRatherBelow L ⊥ a := by
  let Y : L → L → Prop := fun x _ ↦ x = ⊥
  have hYR : Y ≤ RatherBelow := by
    rintro x y rfl
    exact bot_ratherBelow y
  have hYI : IsInterpolative Y := by
    rintro x y rfl
    exact ⟨⊥, rfl, rfl⟩
  exact le_strongRatherBelow hYR hYI ⊥ a rfl

/-- The largest interpolative subrelation `≺₀'` of the restriction of `RatherBelow` to `B × B`. -/
def StrongRatherBelowOn (B : Set L) : B → B → Prop :=
  largestInterpolative (fun x y : B ↦ Order.RatherBelow (x : L) (y : L))

/-- Definitional equation for `Order.StrongRatherBelowOn`. -/
theorem strongRatherBelowOn_def (B : Set L) :
    StrongRatherBelowOn B =
      largestInterpolative (fun x y : B ↦ Order.RatherBelow (x : L) (y : L)) := rfl

/-- `StrongRatherBelowOn B x y` implies `RatherBelow (x : L) (y : L)`. -/
theorem StrongRatherBelowOn.ratherBelow {B : Set L} {x y : B}
    (h : StrongRatherBelowOn B x y) : RatherBelow (x : L) (y : L) :=
  largestInterpolative_le (fun a b : B ↦ Order.RatherBelow (a : L) (b : L)) x y h

/-- `StrongRatherBelowOn B x y` implies `(x : L) ≤ y`. -/
theorem StrongRatherBelowOn.le {B : Set L} {x y : B}
    (h : StrongRatherBelowOn B x y) : (x : L) ≤ y :=
  h.ratherBelow.le

/-- `Order.StrongRatherBelowOn B` is interpolative on `B`. -/
theorem isInterpolative_strongRatherBelowOn (B : Set L) :
    IsInterpolative (StrongRatherBelowOn B) :=
  isInterpolative_largestInterpolative (fun x y : B ↦ Order.RatherBelow (x : L) (y : L))

/-- Every interpolative subrelation of `RatherBelow` on `B` lies below `StrongRatherBelowOn B`. -/
theorem le_strongRatherBelowOn {B : Set L} {Y : B → B → Prop}
    (hYR : Y ≤ fun x y : B ↦ Order.RatherBelow (x : L) (y : L)) (hY : IsInterpolative Y) :
    Y ≤ StrongRatherBelowOn B :=
  le_largestInterpolative hYR hY

/-- `StrongRatherBelowOn B x y` implies ambient `StrongRatherBelow L (x : L) (y : L)`. -/
theorem StrongRatherBelowOn.strongRatherBelow {B : Set L} {x y : B}
    (h : StrongRatherBelowOn B x y) : StrongRatherBelow L (x : L) (y : L) := by
  let Y : L → L → Prop :=
    fun a b ↦ ∃ u v : B, (u : L) = a ∧ (v : L) = b ∧ StrongRatherBelowOn B u v
  have hYR : Y ≤ RatherBelow := by
    rintro a b ⟨u, v, rfl, rfl, huv⟩
    exact huv.ratherBelow
  have hYI : IsInterpolative Y := by
    rintro a b ⟨u, v, rfl, rfl, huv⟩
    obtain ⟨w, huw, hwv⟩ := isInterpolative_strongRatherBelowOn B u v huv
    exact ⟨(w : L), ⟨u, w, rfl, rfl, huw⟩, ⟨w, v, rfl, rfl, hwv⟩⟩
  exact le_strongRatherBelow hYR hYI (x : L) (y : L) ⟨x, y, rfl, rfl, h⟩

/-- Inclusion of subsets `B ⊆ B'` preserves `StrongRatherBelowOn`. -/
theorem StrongRatherBelowOn.of_subset {B B' : Set L} (hBB' : B ⊆ B') {x y : B}
    (h : StrongRatherBelowOn B x y) :
    StrongRatherBelowOn B' ⟨x, hBB' x.2⟩ ⟨y, hBB' y.2⟩ := by
  let Y : B' → B' → Prop := fun a b ↦
    ∃ u v : B, (u : L) = a ∧ (v : L) = b ∧ StrongRatherBelowOn B u v
  have hYR : Y ≤ fun a b : B' ↦ Order.RatherBelow (a : L) (b : L) := by
    rintro a b ⟨u, v, hu, hv, huv⟩
    exact hu ▸ hv ▸ huv.ratherBelow
  have hYI : IsInterpolative Y := by
    rintro a b ⟨u, v, hu, hv, huv⟩
    obtain ⟨w, huw, hwv⟩ := isInterpolative_strongRatherBelowOn B u v huv
    exact ⟨⟨w, hBB' w.2⟩, ⟨u, w, hu, rfl, huw⟩, ⟨w, v, rfl, hv, hwv⟩⟩
  exact le_strongRatherBelowOn hYR hYI ⟨x, hBB' x.2⟩ ⟨y, hBB' y.2⟩ ⟨x, y, rfl, rfl, h⟩

/-- `Order.StrongRatherBelowOn B` is antitone on the left and monotone on the right with respect to
the ambient order of `L`. -/
theorem StrongRatherBelowOn.mono {B : Set L} {u v x y : B} (hx : (x : L) ≤ u)
    (huv : StrongRatherBelowOn B u v) (hy : (v : L) ≤ y) :
    StrongRatherBelowOn B x y := by
  let R : B → B → Prop := fun a b ↦
    ∃ u' v' : B, (a : L) ≤ u' ∧ StrongRatherBelowOn B u' v' ∧ (v' : L) ≤ b
  have hRle : R ≤ fun a b : B ↦ Order.RatherBelow (a : L) (b : L) := by
    rintro a b ⟨u', v', hau, huv', hvb⟩
    exact huv'.ratherBelow.mono hau hvb
  have hRinterp : IsInterpolative R := by
    rintro a b ⟨u', v', hau, huv', hvb⟩
    obtain ⟨w, huw, hwv⟩ := isInterpolative_strongRatherBelowOn B u' v' huv'
    exact ⟨w, ⟨u', w, hau, huw, le_rfl⟩, ⟨w, v', le_rfl, hwv, hvb⟩⟩
  exact le_strongRatherBelowOn hRle hRinterp x y ⟨u, v, hx, huv, hy⟩

/-- Constructive strong regularity relative to a subset `B`: there exists `si : B → Set B`
covering each `a : B` by elements `b ∈ si a` satisfying `StrongRatherBelow L (b : L) a`. -/
def IsStronglyRegular (B : Set L) : Prop :=
  ∃ si : B → Set B,
    (∀ a : B, (a : L) = sSup ((↑) '' si a)) ∧
    ∀ a : B, ∀ b ∈ si a, StrongRatherBelow L (b : L) a

/-- Definitional equation for `Order.IsStronglyRegular`. -/
theorem isStronglyRegular_def (B : Set L) :
    IsStronglyRegular B ↔
      ∃ si : B → Set B,
        (∀ a : B, (a : L) = sSup ((↑) '' si a)) ∧
        ∀ a : B, ∀ b ∈ si a, StrongRatherBelow L (b : L) a := Iff.rfl

/-- Characterization of `Order.IsStronglyRegular`. -/
theorem isStronglyRegular_iff (B : Set L) :
    IsStronglyRegular B ↔
      ∃ si : B → Set B,
        (∀ a : B, (a : L) = sSup ((↑) '' si a)) ∧
        ∀ a : B, ∀ b ∈ si a, StrongRatherBelow L (b : L) a := Iff.rfl

/-- Over a suplattice base `B`, constructive strong regularity `IsStronglyRegular B` is
equivalent to the Banaschewski–Pultr characterization `∀ a : L, a = sSup {x | x ≺₀ a}`. -/
theorem isStronglyRegular_iff_forall_eq_sSup_strongRatherBelow {B : Set L}
    (hB : FormalTopology.IsSuplatticeBase B) :
    IsStronglyRegular B ↔ ∀ a : L, a = sSup {x : L | StrongRatherBelow L x a} := by
  refine ⟨fun ⟨si, hcov, hsr⟩ a ↦ le_antisymm ?_ (sSup_le fun _ hx ↦ hx.le), fun hall ↦ ?_⟩
  · conv_lhs => rw [← hB a]
    refine sSup_le fun b ⟨hbB, hba⟩ ↦ ?_
    calc b = (⟨b, hbB⟩ : B) := rfl
      _ = sSup ((↑) '' si ⟨b, hbB⟩) := hcov ⟨b, hbB⟩
      _ ≤ sSup {x : L | StrongRatherBelow L x a} := by
        refine sSup_le ?_
        rintro _ ⟨c, hc, rfl⟩
        exact le_sSup ((hsr ⟨b, hbB⟩ c hc).mono le_rfl hba)
  · refine ⟨fun a ↦ {b : B | StrongRatherBelow L (b : L) a}, fun a ↦ le_antisymm ?_ ?_,
      fun _ _ hb ↦ hb⟩
    · conv_lhs => rw [hall (a : L)]
      refine sSup_le fun y hy ↦ ?_
      obtain ⟨z, hyz, hza⟩ := isInterpolative_strongRatherBelow y (a : L) hy
      calc y ≤ z := hyz.le
        _ = sSup {b ∈ B | b ≤ z} := (hB z).symm
        _ ≤ sSup ((↑) '' {b : B | StrongRatherBelow L (b : L) a}) := by
          refine sSup_le fun b ⟨hbB, hbz⟩ ↦ le_sSup ⟨⟨b, hbB⟩, ?_, rfl⟩
          exact hza.mono hbz le_rfl
    · refine sSup_le ?_
      rintro _ ⟨b, hb, rfl⟩
      exact hb.le

/-- A subset `B` of a frame `L` is a *strongly regular basis* if it is a suplattice base of `L`
and every `a : B` is the join of `{b : B | StrongRatherBelowOn B b a}`. -/
def IsStronglyRegularBasis (B : Set L) : Prop :=
  FormalTopology.IsSuplatticeBase B ∧
    ∀ a : B,
      (a : L) = sSup {x : L | ∃ b : B, (b : L) = x ∧ StrongRatherBelowOn B b a}

/-- Definitional equation for `Order.IsStronglyRegularBasis`. -/
theorem isStronglyRegularBasis_def (B : Set L) :
    IsStronglyRegularBasis B ↔
      FormalTopology.IsSuplatticeBase B ∧
        ∀ a : B,
          (a : L) = sSup {x : L | ∃ b : B, (b : L) = x ∧ StrongRatherBelowOn B b a} :=
  Iff.rfl

/-- Characterization of `Order.IsStronglyRegularBasis`. -/
theorem isStronglyRegularBasis_iff (B : Set L) :
    IsStronglyRegularBasis B ↔
      FormalTopology.IsSuplatticeBase B ∧
        ∀ a : B,
          (a : L) = sSup {x : L | ∃ b : B, (b : L) = x ∧ StrongRatherBelowOn B b a} :=
  Iff.rfl

/-- Every strongly regular basis is strongly regular. -/
theorem IsStronglyRegularBasis.isStronglyRegular {B : Set L} (hB : IsStronglyRegularBasis B) :
    IsStronglyRegular B := by
  refine ⟨fun a ↦ {b : B | StrongRatherBelowOn B b a}, fun a ↦ ?_,
    fun _ _ hb ↦ hb.strongRatherBelow⟩
  convert hB.2 a using 2
  ext x
  simp

section ChainRefinement

private def IsStrongChain (l : List L) : Prop :=
  2 ≤ l.length ∧ ∀ (i : ℕ) (hi : i + 1 < l.length), StrongRatherBelow L l[i] l[i + 1]

private def ChainRefines (l₁ l₂ : List L) : Prop :=
  ∃ (φ : Fin l₁.length → Fin l₂.length),
    StrictMono φ ∧
    (∀ i : Fin l₁.length, l₂[φ i] = l₁[i]) ∧
    ∀ (k : ℕ) (hk : k + 1 < l₁.length),
      ∃ j : Fin l₂.length,
        φ ⟨k, Nat.lt_of_succ_lt hk⟩ < j ∧ j < φ ⟨k + 1, hk⟩

private lemma isStrongChain_ratherBelow_of_lt {l : List L} (hl : IsStrongChain l)
    {i j : ℕ} (hij : i < j) (hj : j < l.length) :
    RatherBelow l[i] l[j] := by
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero i)
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
    · have hj_lt : j < l.length := Nat.lt_of_succ_lt hj
      have h1 : l[i] ≤ l[j] := (ih hlt hj_lt).le
      have h2 : RatherBelow l[j] l[j + 1] := (hl.2 j hj).ratherBelow
      exact h2.mono h1 le_rfl
    · exact (hl.2 i hj).ratherBelow

private noncomputable def interpMid (a b : L) : L :=
  by
    classical
    exact if h : StrongRatherBelow L a b then
      (isInterpolative_strongRatherBelow a b h).choose
    else a

private noncomputable def refineList : List L → List L
  | [] => []
  | [a] => [a]
  | a :: b :: t => a :: interpMid a b :: refineList (b :: t)

private lemma refineList_head_eq (a : L) (t : List L) :
    ∃ rest : List L, refineList (a :: t) = a :: rest := by
  cases t with
  | nil => exact ⟨[], rfl⟩
  | cons b t' => exact ⟨_, rfl⟩

private lemma refineList_length (l : List L) (hl : 1 ≤ l.length) :
    (refineList l).length = 2 * l.length - 1 := by
  match l with
  | [] => simp at hl
  | [a] => simp [refineList]
  | a :: b :: t =>
    have ih := refineList_length (b :: t) (by simp)
    simp only [refineList, List.length_cons] at ih ⊢
    omega

private lemma refineList_getElem_two_mul :
    ∀ (l : List L) (i : ℕ) (hi : i < l.length) (h2 : 2 * i < (refineList l).length),
      (refineList l)[2 * i] = l[i]
  | [a], 0, _, _ => rfl
  | a :: b :: t, 0, _, _ => rfl
  | a :: b :: t, i + 1, hi, h2 => by
    have hlt_sub : i < (b :: t).length := Nat.lt_of_succ_lt_succ hi
    have hlen := refineList_length (b :: t) (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt_sub)
    have h2sub : 2 * i < (refineList (b :: t)).length := by omega
    have ih := refineList_getElem_two_mul (b :: t) i hlt_sub h2sub
    simpa only [refineList, Nat.mul_succ, List.getElem_cons_succ] using ih

private lemma refineList_isStrongChainAux :
    ∀ (l : List L),
      (∀ (i : ℕ) (hi : i + 1 < l.length), StrongRatherBelow L l[i] l[i + 1]) →
      ∀ (i : ℕ) (hi : i + 1 < (refineList l).length),
        StrongRatherBelow L (refineList l)[i] (refineList l)[i + 1]
  | [], _, i, hi => by simp [refineList] at hi
  | [a], _, i, hi => by simp [refineList] at hi
  | a :: b :: t, hchain, i, hi => by
    classical
    have hab : StrongRatherBelow L a b := hchain 0 (by simp)
    have htail : ∀ (j : ℕ) (hj : j + 1 < (b :: t).length),
        StrongRatherBelow L (b :: t)[j] (b :: t)[j + 1] :=
      fun j hj ↦ hchain (j + 1) (Nat.succ_lt_succ hj)
    have ihtail := refineList_isStrongChainAux (b :: t) htail
    obtain ⟨rest, hrest⟩ := refineList_head_eq b t
    have hz := (isInterpolative_strongRatherBelow a b hab).choose_spec
    have hmid : interpMid a b = (isInterpolative_strongRatherBelow a b hab).choose := by
      simp only [interpMid, hab, ↓reduceDIte]
    have href : refineList (a :: b :: t) = a :: interpMid a b :: b :: rest := by
      simp [refineList, hrest]
    have h1 : ∀ (j : ℕ) (hj : j + 1 < (b :: rest).length),
        StrongRatherBelow L (b :: rest)[j] (b :: rest)[j + 1] := by
      simpa only [hrest] using ihtail
    rcases i with _ | _ | k
    · simpa only [href, hmid, List.getElem_cons_zero, List.getElem_cons_succ] using hz.1
    · simpa only [href, hmid, List.getElem_cons_zero, List.getElem_cons_succ] using hz.2
    · have hk : k + 1 < (b :: rest).length := by
        rw [href] at hi
        exact Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)
      simpa only [href, List.getElem_cons_succ] using h1 k hk

private lemma refineList_isStrongChain {l : List L} (hl : IsStrongChain l) :
    IsStrongChain (refineList l) := by
  refine ⟨?_, refineList_isStrongChainAux l hl.2⟩
  have hlen := refineList_length l (le_trans (by decide) hl.1)
  have h2 : 2 ≤ l.length := hl.1
  omega

private lemma refineList_chainRefines {l : List L} (hl : IsStrongChain l) :
    ChainRefines l (refineList l) := by
  have hlen := refineList_length l (le_trans (by decide) hl.1)
  let φ : Fin l.length → Fin (refineList l).length :=
    fun i ↦ ⟨2 * i.1, by have := i.isLt; omega⟩
  refine ⟨φ, fun i j hij ↦ by simp [φ]; omega, fun i ↦ ?_, fun k hk ↦ ?_⟩
  · exact refineList_getElem_two_mul l i.1 i.isLt _
  · refine ⟨⟨2 * k + 1, by omega⟩, ?_, ?_⟩
    · change 2 * k < 2 * k + 1; omega
    · change 2 * k + 1 < 2 * (k + 1); omega

end ChainRefinement

/-- Every strongly regular frame `(L, B)` with suplattice base `B` admits an extending strongly
regular basis `B' ⊇ B`, constructed explicitly via finite chain refinements. -/
theorem exists_isStronglyRegularBasis_of_isStronglyRegular {B : Set L}
    (hB : FormalTopology.IsSuplatticeBase B) (hsr : IsStronglyRegular B) :
    ∃ B' : Set L, B ⊆ B' ∧ IsStronglyRegularBasis B' := by
  classical
  rcases hsr with ⟨si, hcov, hsi⟩
  let S₀ : B → B → Set (List L) :=
    fun c b ↦ {l : List L | ∃ n : ℕ, l = (refineList (L := L))^[n] [(c : L), (b : L)]}
  let V' : Set (Set (List L)) :=
    {S : Set (List L) | ∃ b : B, ∃ c ∈ si b, S = S₀ c b}
  let V : Set L := {z : L | ∃ S ∈ V', ∃ l ∈ S, z ∈ l}
  let B' : Set L := B ∪ V
  have hBB' : B ⊆ B' := Set.subset_union_left
  have hBase' : FormalTopology.IsSuplatticeBase B' := fun p ↦ le_antisymm
    (sSup_le fun _ ha ↦ ha.2)
    (calc p = sSup {a ∈ B | a ≤ p} := (hB p).symm
      _ ≤ sSup {a ∈ B' | a ≤ p} := sSup_le_sSup fun a ⟨haB, hap⟩ ↦ ⟨hBB' haB, hap⟩)
  have hS₀_chain : ∀ (b c : B), c ∈ si b → ∀ l ∈ S₀ c b, IsStrongChain l := by
    rintro b c hc l ⟨n, rfl⟩
    induction n with
    | zero =>
      refine ⟨by simp, fun i hi ↦ ?_⟩
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simpa using hsi b c hc
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact refineList_isStrongChain ih
  have hbase_mem : ∀ (b : B),
      (b : L) ≤ sSup {x : L | ∃ v : B', (v : L) = x ∧ StrongRatherBelowOn B' v ⟨b, hBB' b.2⟩} := by
    intro b
    calc (b : L) = sSup ((↑) '' si b) := hcov b
      _ ≤ sSup {x : L | ∃ v : B', (v : L) = x ∧ StrongRatherBelowOn B' v ⟨b, hBB' b.2⟩} := by
        refine sSup_le ?_
        rintro _ ⟨c, hc, rfl⟩
        let S_cb := S₀ c b
        have hS_V' : S_cb ∈ V' := ⟨b, c, hc, rfl⟩
        let R' : B' → B' → Prop := fun x y ↦
          ∃ l ∈ S_cb, ∃ i j : Fin l.length, i < j ∧ l[i] = (x : L) ∧ l[j] = (y : L)
        have hR'_le : R' ≤ fun x y : B' ↦ Order.RatherBelow (x : L) (y : L) := by
          rintro x y ⟨l, hlS, i, j, hij, hx, hy⟩
          exact hx ▸ hy ▸ isStrongChain_ratherBelow_of_lt (hS₀_chain b c hc l hlS) hij j.isLt
        have hR'_interp : IsInterpolative R' := by
          rintro x y ⟨l₁, ⟨n, rfl⟩, i, j, hij, hx, hy⟩
          have hl₁ : IsStrongChain ((refineList (L := L))^[n] [(c : L), (b : L)]) :=
            hS₀_chain b c hc _ ⟨n, rfl⟩
          obtain ⟨φ, hφ_mono, hφ_eq, hφ_mid⟩ := refineList_chainRefines hl₁
          let l₂ := refineList ((refineList (L := L))^[n] [(c : L), (b : L)])
          have hl₂S : l₂ ∈ S_cb :=
            ⟨n + 1, (Function.iterate_succ_apply' (refineList (L := L)) n _).symm⟩
          have hik : i.1 + 1 < ((refineList (L := L))^[n] [(c : L), (b : L)]).length :=
            Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Fin.lt_def.mp hij)) j.isLt
          obtain ⟨k', hk1, hk2⟩ := hφ_mid i.1 hik
          have hk2' : k' < φ j := by
            have hij_le : (⟨i.1 + 1, hik⟩ : Fin _) ≤ j :=
              Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hij))
            rcases eq_or_lt_of_le hij_le with heq | hlt
            · exact heq ▸ hk2
            · exact lt_trans hk2 (hφ_mono hlt)
          have hz_mem : l₂[k'] ∈ B' :=
            Or.inr ⟨S_cb, hS_V', l₂, hl₂S, List.getElem_mem k'.isLt⟩
          refine ⟨⟨l₂[k'], hz_mem⟩,
            ⟨l₂, hl₂S, φ i, k', hk1, (hφ_eq i).trans hx, rfl⟩,
            ⟨l₂, hl₂S, k', φ j, hk2', rfl, (hφ_eq j).trans hy⟩⟩
        have hR'_sr : R' ≤ StrongRatherBelowOn B' := le_strongRatherBelowOn hR'_le hR'_interp
        have hcb_R' : R' ⟨c, hBB' c.2⟩ ⟨b, hBB' b.2⟩ :=
          ⟨[(c : L), (b : L)], ⟨0, rfl⟩, ⟨0, by simp⟩, ⟨1, by simp⟩,
            Fin.mk_lt_mk.mpr (by decide), rfl, rfl⟩
        exact le_sSup ⟨⟨c, hBB' c.2⟩, rfl, hR'_sr _ _ hcb_R'⟩
  refine ⟨B', hBB', hBase', fun u ↦ le_antisymm ?_ (sSup_le ?_)⟩
  · conv_lhs => rw [← hB (u : L)]
    refine sSup_le fun a ⟨haB, hau⟩ ↦ ?_
    refine (hbase_mem ⟨a, haB⟩).trans (sSup_le ?_)
    rintro _ ⟨v, rfl, hva⟩
    exact le_sSup ⟨v, rfl, hva.mono le_rfl hau⟩
  · rintro _ ⟨v, rfl, hvu⟩
    exact hvu.le

/-- Any suplattice basis `B''` extending a strongly regular basis `B'` is itself strongly
regular. -/
theorem IsStronglyRegularBasis.mono {B' B'' : Set L} (hB' : IsStronglyRegularBasis B')
    (hB'' : FormalTopology.IsSuplatticeBase B'') (hsub : B' ⊆ B'') :
    IsStronglyRegularBasis B'' := by
  refine ⟨hB'', fun a ↦ le_antisymm ?_ (sSup_le ?_)⟩
  · conv_lhs => rw [← hB'.1 (a : L)]
    refine sSup_le fun c ⟨hcB', hca⟩ ↦ ?_
    let c' : B' := ⟨c, hcB'⟩
    calc c = (c' : L) := rfl
      _ = sSup {x : L | ∃ v : B', (v : L) = x ∧ StrongRatherBelowOn B' v c'} := hB'.2 c'
      _ ≤ sSup {x : L | ∃ b : B'', (b : L) = x ∧ StrongRatherBelowOn B'' b a} := by
        refine sSup_le ?_
        rintro _ ⟨v, rfl, hvc⟩
        exact le_sSup ⟨⟨v, hsub v.2⟩, rfl, (hvc.of_subset hsub).mono le_rfl hca⟩
  · rintro _ ⟨b, rfl, hba⟩
    exact hba.le

end StrongRegularity

/-! ### Part 3: Pseudocomplemented distributive lattices and sub-pcd-lattices -/

section PcdLattice

/-- A *pseudocomplemented distributive lattice* (pcd-lattice) is a bounded distributive lattice
equipped with a pseudocomplement operation `·ᶜ` satisfying `a ≤ bᶜ ↔ a ⊓ b = ⊥`. -/
class PcdLattice (P : Type*) extends DistribLattice P, BoundedOrder P, Compl P where
  /-- Pseudocomplement universal property: `a ≤ bᶜ` iff `a ⊓ b = ⊥`. -/
  le_compl_iff_disjoint_left : ∀ a b : P, a ≤ bᶜ ↔ a ⊓ b = ⊥

/-- Every Heyting algebra (and in particular every frame) is a `Order.PcdLattice`. -/
instance (priority := 100) instPcdLatticeOfHeytingAlgebra {L : Type*} [HeytingAlgebra L] :
    PcdLattice L where
  le_compl_iff_disjoint_left a b := by
    rw [le_compl_iff_disjoint_right, disjoint_iff]

end PcdLattice

section IsSubPcdLattice

variable {L : Type*} [Order.Frame L]

/-- A subset `P` of a frame `L` is a *sub-pcd-lattice* if it is a sublattice containing `⊥` and
`⊤` and closed under pseudocomplements `·ᶜ`. -/
def IsSubPcdLattice (P : Set L) : Prop :=
  IsSublattice P ∧ (⊥ : L) ∈ P ∧ (⊤ : L) ∈ P ∧ ∀ ⦃a : L⦄, a ∈ P → aᶜ ∈ P

/-- Definitional equation for `Order.IsSubPcdLattice`. -/
theorem isSubPcdLattice_def (P : Set L) :
    IsSubPcdLattice P ↔
      IsSublattice P ∧ (⊥ : L) ∈ P ∧ (⊤ : L) ∈ P ∧ ∀ ⦃a : L⦄, a ∈ P → aᶜ ∈ P := Iff.rfl

/-- Characterization of `Order.IsSubPcdLattice`. -/
@[simp, grind =]
lemma isSubPcdLattice_iff {P : Set L} :
    IsSubPcdLattice P ↔
      IsSublattice P ∧ (⊥ : L) ∈ P ∧ (⊤ : L) ∈ P ∧ ∀ ⦃a : L⦄, a ∈ P → aᶜ ∈ P := Iff.rfl

/-- Every sub-pcd-lattice is a sublattice. -/
lemma IsSubPcdLattice.isSublattice {P : Set L} (hP : IsSubPcdLattice P) : IsSublattice P := hP.1

/-- Every sub-pcd-lattice contains `⊥`. -/
lemma IsSubPcdLattice.bot_mem {P : Set L} (hP : IsSubPcdLattice P) : (⊥ : L) ∈ P := hP.2.1

/-- Every sub-pcd-lattice contains `⊤`. -/
lemma IsSubPcdLattice.top_mem {P : Set L} (hP : IsSubPcdLattice P) : (⊤ : L) ∈ P := hP.2.2.1

/-- Every sub-pcd-lattice is closed under binary joins `⊔`. -/
lemma IsSubPcdLattice.sup_mem {P : Set L} (hP : IsSubPcdLattice P) {a b : L}
    (ha : a ∈ P) (hb : b ∈ P) : a ⊔ b ∈ P := hP.1.supClosed ha hb

/-- Every sub-pcd-lattice is closed under binary meets `⊓`. -/
lemma IsSubPcdLattice.inf_mem {P : Set L} (hP : IsSubPcdLattice P) {a b : L}
    (ha : a ∈ P) (hb : b ∈ P) : a ⊓ b ∈ P := hP.1.infClosed ha hb

/-- Every sub-pcd-lattice is closed under pseudocomplements `·ᶜ`. -/
lemma IsSubPcdLattice.compl_mem {P : Set L} (hP : IsSubPcdLattice P) {a : L} (ha : a ∈ P) :
    aᶜ ∈ P := hP.2.2.2 ha

/-- The entire frame `Set.univ` is a sub-pcd-lattice. -/
lemma isSubPcdLattice_univ : IsSubPcdLattice (Set.univ : Set L) :=
  ⟨isSublattice_univ, trivial, trivial, fun _ _ ↦ trivial⟩

/-- The two-element subset `{⊥, ⊤}` is a sub-pcd-lattice of `L`. -/
lemma isSubPcdLattice_pair_bot_top : IsSubPcdLattice ({⊥, ⊤} : Set L) := by
  refine ⟨⟨?_, ?_⟩, Or.inl rfl, Or.inr rfl, ?_⟩
  · intro a ha b hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  · intro a ha b hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  · intro a ha
    rcases ha with rfl | rfl <;> simp

end IsSubPcdLattice

/-- A bundled sub-pcd-lattice of a frame `L`, extending `Sublattice L` with `⊥`, `⊤`, and
closure under pseudocomplements `·ᶜ`. -/
@[ext]
structure SubpcdLattice (L : Type*) [Order.Frame L] extends Sublattice L where
  /-- The carrier contains `⊥`. -/
  bot_mem' : (⊥ : L) ∈ carrier
  /-- The carrier contains `⊤`. -/
  top_mem' : (⊤ : L) ∈ carrier
  /-- The carrier is closed under pseudocomplements. -/
  compl_mem' : ∀ ⦃a : L⦄, a ∈ carrier → aᶜ ∈ carrier

namespace SubpcdLattice

variable {L : Type*} [Order.Frame L]

/-- Construct a `SubpcdLattice L` from a set satisfying `Order.IsSubPcdLattice`. -/
def ofSet (P : Set L) (hP : IsSubPcdLattice P) : SubpcdLattice L where
  carrier := P
  supClosed' := hP.isSublattice.supClosed
  infClosed' := hP.isSublattice.infClosed
  bot_mem' := hP.bot_mem
  top_mem' := hP.top_mem
  compl_mem' := fun _ ha ↦ hP.compl_mem ha

/-- `SetLike` instance on `SubpcdLattice L`. -/
instance instSetLike : SetLike (SubpcdLattice L) L where
  coe P := P.carrier
  coe_injective P Q h := by cases P; cases Q; congr; exact SetLike.coe_injective h

/-- Partial order on `SubpcdLattice L` by set inclusion. -/
instance instPartialOrder : PartialOrder (SubpcdLattice L) := .ofSetLike (SubpcdLattice L)

/-- Two sub-pcd-lattices are equal if and only if they have the same elements. -/
theorem ext_mem {P Q : SubpcdLattice L} (h : ∀ a, a ∈ P ↔ a ∈ Q) : P = Q := SetLike.ext h

/-- Two sub-pcd-lattices are equal if and only if their carrier sets coincide. -/
lemma coe_inj {P Q : SubpcdLattice L} : (P : Set L) = Q ↔ P = Q := SetLike.coe_set_eq

@[simp, norm_cast] lemma coe_ofSet (P : Set L) (hP : IsSubPcdLattice P) :
    (ofSet P hP : Set L) = P := rfl

@[simp] lemma mem_ofSet {P : Set L} (hP : IsSubPcdLattice P) {a : L} :
    a ∈ ofSet P hP ↔ a ∈ P := Iff.rfl

@[simp] lemma coe_toSublattice (P : SubpcdLattice L) : (P.toSublattice : Set L) = P := rfl
@[simp] lemma mem_toSublattice {P : SubpcdLattice L} {a : L} : a ∈ P.toSublattice ↔ a ∈ P := Iff.rfl

/-- Copy of a sub-pcd-lattice with a new `carrier` equal to the old one. -/
def copy (P : SubpcdLattice L) (s : Set L) (hs : s = P) : SubpcdLattice L where
  toSublattice := P.toSublattice.copy s hs
  bot_mem' := hs.symm ▸ P.bot_mem'
  top_mem' := hs.symm ▸ P.top_mem'
  compl_mem' := hs.symm ▸ P.compl_mem'

@[simp, norm_cast] lemma coe_copy (P : SubpcdLattice L) (s : Set L) (hs : s = P) :
    (P.copy s hs : Set L) = s := rfl

/-- Copying a sub-pcd-lattice onto an equal carrier recovers the original sub-pcd-lattice. -/
theorem copy_eq (P : SubpcdLattice L) (s : Set L) (hs : s = P) : P.copy s hs = P :=
  coe_inj.mp hs

@[simp] lemma bot_mem (P : SubpcdLattice L) : (⊥ : L) ∈ P := P.bot_mem'
@[simp] lemma top_mem (P : SubpcdLattice L) : (⊤ : L) ∈ P := P.top_mem'

/-- Every `SubpcdLattice L` is closed under binary joins `⊔`. -/
lemma sup_mem {P : SubpcdLattice L} {a b : L} (ha : a ∈ P) (hb : b ∈ P) : a ⊔ b ∈ P :=
  P.supClosed' ha hb

/-- Every `SubpcdLattice L` is closed under binary meets `⊓`. -/
lemma inf_mem {P : SubpcdLattice L} {a b : L} (ha : a ∈ P) (hb : b ∈ P) : a ⊓ b ∈ P :=
  P.infClosed' ha hb

/-- Every `SubpcdLattice L` is closed under pseudocomplements `·ᶜ`. -/
lemma compl_mem {P : SubpcdLattice L} {a : L} (ha : a ∈ P) : aᶜ ∈ P :=
  P.compl_mem' ha

/-- Every bundled `SubpcdLattice L` satisfies `Order.IsSubPcdLattice`. -/
lemma isSubPcdLattice (P : SubpcdLattice L) : IsSubPcdLattice (P : Set L) :=
  ⟨P.toSublattice.isSublattice, P.bot_mem, P.top_mem, P.compl_mem'⟩

/-- Every `SubpcdLattice L` is closed under finite joins `s.sup id`. -/
theorem finset_sup_mem (P : SubpcdLattice L) (s : Finset L) (hs : ∀ u ∈ s, u ∈ P) :
    s.sup id ∈ P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.sup_insert, id_eq]
    exact P.sup_mem (hs a (Finset.mem_insert_self a s))
      (ih fun u hu ↦ hs u (Finset.mem_insert_of_mem hu))

/-- Every `SubpcdLattice L` is closed under finite meets `s.inf id`. -/
theorem finset_inf_mem (P : SubpcdLattice L) (s : Finset L) (hs : ∀ u ∈ s, u ∈ P) :
    s.inf id ∈ P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.inf_insert, id_eq]
    exact P.inf_mem (hs a (Finset.mem_insert_self a s))
      (ih fun u hu ↦ hs u (Finset.mem_insert_of_mem hu))

/-- Top element of a sub-pcd-lattice. -/
instance instTopCoe (P : SubpcdLattice L) : Top P where top := ⟨⊤, P.top_mem⟩
/-- Bottom element of a sub-pcd-lattice. -/
instance instBotCoe (P : SubpcdLattice L) : Bot P where bot := ⟨⊥, P.bot_mem⟩
/-- Binary join on a sub-pcd-lattice. -/
instance instSupCoe (P : SubpcdLattice L) : Max P where max a b := ⟨a ⊔ b, P.sup_mem a.2 b.2⟩
/-- Binary meet on a sub-pcd-lattice. -/
instance instInfCoe (P : SubpcdLattice L) : Min P where min a b := ⟨a ⊓ b, P.inf_mem a.2 b.2⟩
/-- Pseudocomplement on a sub-pcd-lattice. -/
instance instComplCoe (P : SubpcdLattice L) : Compl P where compl a := ⟨aᶜ, P.compl_mem a.2⟩

@[simp, norm_cast] lemma val_top (P : SubpcdLattice L) : ((⊤ : P) : L) = ⊤ := rfl
@[simp, norm_cast] lemma val_bot (P : SubpcdLattice L) : ((⊥ : P) : L) = ⊥ := rfl
@[simp, norm_cast] lemma val_sup {P : SubpcdLattice L} (a b : P) :
    ((a ⊔ b : P) : L) = (a : L) ⊔ b := rfl
@[simp, norm_cast] lemma val_inf {P : SubpcdLattice L} (a b : P) :
    ((a ⊓ b : P) : L) = (a : L) ⊓ b := rfl
@[simp, norm_cast] lemma val_compl {P : SubpcdLattice L} (a : P) :
    ((aᶜ : P) : L) = (a : L)ᶜ := rfl

/-- Every `SubpcdLattice L` inherits a `DistribLattice` structure from `L`. -/
instance instDistribLatticeCoe (P : SubpcdLattice L) : DistribLattice P :=
  Subtype.coe_injective.distribLattice _ .rfl .rfl val_sup val_inf

/-- Every `SubpcdLattice L` inherits a `BoundedOrder` structure from `L`. -/
instance instBoundedOrderCoe (P : SubpcdLattice L) : BoundedOrder P where
  le_top _ := Subtype.coe_le_coe.mp le_top
  bot_le _ := Subtype.coe_le_coe.mp bot_le

/-- Every `SubpcdLattice L` inherits an `Order.PcdLattice` structure from `L`. -/
instance instPcdLatticeCoe (P : SubpcdLattice L) : PcdLattice P where
  le_compl_iff_disjoint_left a b := by
    rw [← Subtype.coe_le_coe, val_compl, ← Subtype.coe_inj, val_inf, val_bot]
    exact PcdLattice.le_compl_iff_disjoint_left (a : L) (b : L)

/-- Arbitrary intersection of a family of sub-pcd-lattices. -/
instance instInfSet : InfSet (SubpcdLattice L) where
  sInf S :=
    { carrier := ⋂ P ∈ S, (P : Set L)
      supClosed' := supClosed_iInter fun P ↦ supClosed_iInter fun _ ↦ P.supClosed'
      infClosed' := infClosed_iInter fun P ↦ infClosed_iInter fun _ ↦ P.infClosed'
      bot_mem' := Set.mem_iInter₂.mpr fun P _ ↦ P.bot_mem
      top_mem' := Set.mem_iInter₂.mpr fun P _ ↦ P.top_mem
      compl_mem' := fun _ ha ↦
        Set.mem_iInter₂.mpr fun P hP ↦ P.compl_mem (Set.mem_iInter₂.mp ha P hP) }

@[simp, norm_cast] lemma coe_sInf (S : Set (SubpcdLattice L)) :
    ((sInf S : SubpcdLattice L) : Set L) = ⋂ P ∈ S, (P : Set L) := rfl

@[simp] lemma mem_sInf {S : Set (SubpcdLattice L)} {a : L} :
    a ∈ sInf S ↔ ∀ P ∈ S, a ∈ P := by
  rw [← SetLike.mem_coe, coe_sInf, Set.mem_iInter₂]; rfl

/-- Complete lattice structure on `SubpcdLattice L`. -/
instance instCompleteLattice : CompleteLattice (SubpcdLattice L) where
  top :=
    { toSublattice := ⊤
      bot_mem' := trivial
      top_mem' := trivial
      compl_mem' := fun _ _ ↦ trivial }
  bot := ofSet {⊥, ⊤} isSubPcdLattice_pair_bot_top
  inf P Q :=
    { toSublattice := P.toSublattice ⊓ Q.toSublattice
      bot_mem' := ⟨P.bot_mem, Q.bot_mem⟩
      top_mem' := ⟨P.top_mem, Q.top_mem⟩
      compl_mem' := fun _ ha ↦ ⟨P.compl_mem ha.1, Q.compl_mem ha.2⟩ }
  bot_le P _ ha := by rcases ha with rfl | rfl; exacts [P.bot_mem, P.top_mem]
  le_top _ _ _ := trivial
  le_inf _ _ _ h₁ h₂ _ ha := ⟨h₁ ha, h₂ ha⟩
  inf_le_left _ _ _ := And.left
  inf_le_right _ _ _ := And.right
  __ := completeLatticeOfInf (SubpcdLattice L)
      fun _ ↦ IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf

/-- `Inhabited` instance on `SubpcdLattice L` via `⊥`. -/
instance instInhabited : Inhabited (SubpcdLattice L) := ⟨⊥⟩

@[simp, norm_cast] lemma coe_top : ((⊤ : SubpcdLattice L) : Set L) = Set.univ := rfl
@[simp, norm_cast] lemma coe_bot : ((⊥ : SubpcdLattice L) : Set L) = {⊥, ⊤} := rfl
@[simp, norm_cast] lemma coe_inf (P Q : SubpcdLattice L) :
    ((P ⊓ Q : SubpcdLattice L) : Set L) = (P : Set L) ∩ Q := rfl
@[simp] lemma mem_top (a : L) : a ∈ (⊤ : SubpcdLattice L) := trivial
@[simp] lemma mem_bot {a : L} : a ∈ (⊥ : SubpcdLattice L) ↔ a = ⊥ ∨ a = ⊤ := Iff.rfl
@[simp] lemma mem_inf {P Q : SubpcdLattice L} {a : L} : a ∈ P ⊓ Q ↔ a ∈ P ∧ a ∈ Q := Iff.rfl

/-- The least sub-pcd-lattice `B^*` of `L` containing a subset `B : Set L`. -/
def closure (B : Set L) : SubpcdLattice L :=
  sInf {P : SubpcdLattice L | B ⊆ P}

/-- Unfolding equation for `Order.SubpcdLattice.closure`. -/
theorem closure_def (B : Set L) : closure B = sInf {P : SubpcdLattice L | B ⊆ P} := rfl

lemma mem_closure {B : Set L} {x : L} :
    x ∈ closure B ↔ ∀ ⦃P : SubpcdLattice L⦄, B ⊆ P → x ∈ P := mem_sInf

@[simp] lemma subset_closure (B : Set L) : B ⊆ closure B :=
  fun _ hx ↦ mem_closure.mpr fun _ hP ↦ hP hx

/-- Every generator `x ∈ B` belongs to `SubpcdLattice.closure B`. -/
lemma mem_closure_of_mem {B : Set L} {x : L} (hx : x ∈ B) : x ∈ closure B :=
  subset_closure B hx

/-- `SubpcdLattice.closure B ≤ P` if and only if `B ⊆ P`. -/
@[simp]
theorem closure_le {B : Set L} {P : SubpcdLattice L} : closure B ≤ P ↔ B ⊆ P :=
  ⟨(subset_closure B).trans, fun h ↦ sInf_le h⟩

/-- `SubpcdLattice.closure` is monotone with respect to set inclusion. -/
theorem closure_mono {B₁ B₂ : Set L} (h : B₁ ⊆ B₂) : closure B₁ ≤ closure B₂ :=
  closure_le.mpr (h.trans (subset_closure B₂))

/-- Taking the closure of the underlying set of `P : SubpcdLattice L` recovers `P`. -/
@[simp]
theorem closure_coe (P : SubpcdLattice L) : closure (P : Set L) = P :=
  le_antisymm (closure_le.mpr Set.Subset.rfl) (subset_closure (P : Set L))

/-- Galois insertion between `SubpcdLattice.closure` and coercion `SubpcdLattice L → Set L`. -/
def gi : GaloisInsertion (@closure L _) (↑) where
  choice B hB := (closure B).copy B (Set.Subset.antisymm hB (subset_closure B)).symm
  gc _ _ := closure_le
  le_l_u P := subset_closure (P : Set L)
  choice_eq B hB := copy_eq (closure B) B (Set.Subset.antisymm hB (subset_closure B)).symm

/-- Inductive generation of `B^*` from `B` under pseudocomplements and finite meets and joins. -/
inductive InductiveMem (B : Set L) : L → Prop
  | mem {b : L} : b ∈ B → InductiveMem B b
  | compl {u : L} : InductiveMem B u → InductiveMem B uᶜ
  | finset_inf (V : Finset L) : (∀ v ∈ V, InductiveMem B v) → InductiveMem B (V.inf id)
  | finset_sup (V : Finset L) : (∀ v ∈ V, InductiveMem B v) → InductiveMem B (V.sup id)

/-- Equivalence between `SubpcdLattice.closure B` and the inductive closure `InductiveMem B`. -/
theorem mem_closure_iff_inductiveMem (B : Set L) (x : L) :
    x ∈ closure B ↔ InductiveMem B x := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · let P : SubpcdLattice L :=
      { carrier := {y : L | InductiveMem B y}
        supClosed' := fun a ha b hb ↦ by
          classical
          have h : ({a, b} : Finset L).sup id = a ⊔ b := by simp
          rw [← h]
          exact InductiveMem.finset_sup {a, b} (by
            intro v hv
            rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact ha
            · rw [Finset.mem_singleton.mp hv']; exact hb)
        infClosed' := fun a ha b hb ↦ by
          classical
          have h : ({a, b} : Finset L).inf id = a ⊓ b := by simp
          rw [← h]
          exact InductiveMem.finset_inf {a, b} (by
            intro v hv
            rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact ha
            · rw [Finset.mem_singleton.mp hv']; exact hb)
        bot_mem' := by
          have h : (∅ : Finset L).sup id = (⊥ : L) := by simp
          rw [← h]
          exact InductiveMem.finset_sup ∅ (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
        top_mem' := by
          have h : (∅ : Finset L).inf id = (⊤ : L) := by simp
          rw [← h]
          exact InductiveMem.finset_inf ∅ (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
        compl_mem' := fun _ ha ↦ InductiveMem.compl ha }
    exact (closure_le (P := P) (B := B)).mpr (fun _ hb ↦ InductiveMem.mem hb) hx
  · induction hx with
    | mem hb => exact subset_closure B hb
    | compl _ ih => exact (closure B).compl_mem ih
    | finset_inf V _ ih => exact (closure B).finset_inf_mem V ih
    | finset_sup V _ ih => exact (closure B).finset_sup_mem V ih

/-- Set-level equality between `SubpcdLattice.closure B` and `{x | InductiveMem B x}`. -/
theorem coe_closure_eq_inductiveMem (B : Set L) :
    (closure B : Set L) = {x : L | InductiveMem B x} := by
  ext x
  exact mem_closure_iff_inductiveMem B x

/-- Structural induction principle for `SubpcdLattice.closure B`. -/
@[elab_as_elim]
theorem closure_induction {B : Set L} {p : (x : L) → x ∈ closure B → Prop}
    (mem : ∀ x (hx : x ∈ B), p x (mem_closure_of_mem hx))
    (bot : p ⊥ (closure B).bot_mem)
    (top : p ⊤ (closure B).top_mem)
    (sup : ∀ x y hx hy, p x hx → p y hy → p (x ⊔ y) ((closure B).sup_mem hx hy))
    (inf : ∀ x y hx hy, p x hx → p y hy → p (x ⊓ y) ((closure B).inf_mem hx hy))
    (compl : ∀ x hx, p x hx → p xᶜ ((closure B).compl_mem hx))
    {x : L} (hx : x ∈ closure B) : p x hx := by
  let P : SubpcdLattice L := ofSet {z : L | ∃ hz : z ∈ closure B, p z hz} (by
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨ha, pa⟩ _ ⟨hb, pb⟩
      exact ⟨(closure B).sup_mem ha hb, sup _ _ ha hb pa pb⟩
    · rintro _ ⟨ha, pa⟩ _ ⟨hb, pb⟩
      exact ⟨(closure B).inf_mem ha hb, inf _ _ ha hb pa pb⟩
    · exact ⟨(closure B).bot_mem, bot⟩
    · exact ⟨(closure B).top_mem, top⟩
    · rintro _ ⟨ha, pa⟩
      exact ⟨(closure B).compl_mem ha, compl _ ha pa⟩)
  exact ((closure_le (P := P)).mpr (fun y hy ↦ ⟨mem_closure_of_mem hy, mem y hy⟩) hx).2

/-- If `B` is a suplattice base of `L`, then its sub-pcd-lattice closure `B^*` is also a
suplattice base of `L`. -/
theorem isSuplatticeBase_closure {B : Set L} (hB : FormalTopology.IsSuplatticeBase B) :
    FormalTopology.IsSuplatticeBase (closure B : Set L) := by
  intro p
  refine le_antisymm (sSup_le fun _ ha ↦ ha.2) ?_
  calc p = sSup {a ∈ B | a ≤ p} := (hB p).symm
    _ ≤ sSup {a ∈ (closure B : Set L) | a ≤ p} :=
      sSup_le_sSup fun a ⟨haB, hap⟩ ↦ ⟨subset_closure B haB, hap⟩

end SubpcdLattice

/-! ### Part 4: Interpolation in sublattice bases of compact regular frames -/

section CompactRegularSublattice

variable {L : Type*} [Order.Frame L]

private lemma ratherBelow_iSup_left {n : ℕ} {f : Fin (n + 1) → L} {c : L}
    (hf : ∀ i : Fin (n + 1), RatherBelow (f i) c) :
    RatherBelow (⨆ i : Fin (n + 1), f i) c := by
  have hsup : (⨆ i : Fin (n + 1), f i) = Finset.univ.sup f := by
    refine le_antisymm (iSup_le fun i ↦ Finset.le_sup (Finset.mem_univ i))
      (Finset.sup_le fun i _ ↦ le_iSup f i)
  rw [hsup]
  classical
  have hfin : ∀ s : Finset (Fin (n + 1)), RatherBelow (s.sup f) c := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s _ ih =>
      rw [Finset.sup_insert]
      exact (hf a).sup_left ih
  exact hfin Finset.univ

/-- In a compact regular frame `L` with a sublattice base `P`, if `b ≺ sSup U` for `U ⊆ P`,
then either `b = ⊥` or there exist nonempty finite families `p, p', p'' : Fin (n + 1) → P` with
`p'' i ∈ U`, `p i ≺ p' i ≺ p'' i`, `b ≤ ⨆ i, p i`, `⨆ i, p i ≺ ⨆ i, p' i`, and
`⨆ i, p' i ≺ sSup U`. -/
theorem exists_finset_ratherBelow_chain_of_ratherBelow_sSup [IsRegularFrame L]
    (htop : IsCompactElement (⊤ : L))
    {P : Sublattice L} (hP : FormalTopology.IsSuplatticeBase (P : Set L))
    {b : L} {U : Set L} (hU : U ⊆ (P : Set L))
    (hbU : RatherBelow b (sSup U)) :
    b = ⊥ ∨ ∃ (n : ℕ) (p p' p'' : Fin (n + 1) → P),
      (∀ i, (p'' i : L) ∈ U ∧ RatherBelow (p i : L) (p' i) ∧
        RatherBelow (p' i : L) (p'' i)) ∧
      b ≤ ⨆ i, (p i : L) ∧
      RatherBelow (⨆ i, (p i : L)) (⨆ i, (p' i : L)) ∧
      RatherBelow (⨆ i, (p' i : L)) (sSup U) := by
  classical
  let W : Set L :=
    {p ∈ (P : Set L) | ∃ p' ∈ (P : Set L), ∃ p'' ∈ U, RatherBelow p p' ∧ RatherBelow p' p''}
  have hUW : sSup U ≤ sSup W := by
    refine sSup_le fun u huU ↦ ?_
    rw [IsRegularFrame.eq_sSup_ratherBelow u]
    refine sSup_le fun y hyu ↦ ?_
    rw [IsRegularFrame.eq_sSup_ratherBelow y]
    refine sSup_le fun z hzy ↦ ?_
    have htop_le : (⊤ : L) ≤ sSup (insert zᶜ {q ∈ (P : Set L) | q ≤ y}) := by
      calc (⊤ : L) = zᶜ ⊔ y := hzy.symm
        _ = zᶜ ⊔ sSup {q ∈ (P : Set L) | q ≤ y} := by rw [hP y]
        _ ≤ sSup (insert zᶜ {q ∈ (P : Set L) | q ≤ y}) := sup_le
          (le_sSup (Set.mem_insert _ _))
          (sSup_le fun q hq ↦ le_sSup (Set.mem_insert_of_mem _ hq))
    obtain ⟨F, hFsub, hFtop⟩ :=
      (_root_.isCompactElement_iff_exists_le_sSup_of_le_sSup (⊤ : L)).mp htop _ htop_le
    let F' : Finset L := F.erase zᶜ
    have hF'sub : (F' : Set L) ⊆ {q ∈ (P : Set L) | q ≤ y} := by
      intro q hq
      exact (hFsub (Finset.mem_of_mem_erase hq)).resolve_left (Finset.ne_of_mem_erase hq)
    have hFtop' : (⊤ : L) ≤ zᶜ ⊔ F'.sup id := by
      refine hFtop.trans (Finset.sup_le fun a ha ↦ ?_)
      by_cases haz : a = zᶜ
      · subst haz; exact le_sup_left
      · exact le_trans (Finset.le_sup (Finset.mem_erase.mpr ⟨haz, ha⟩)) le_sup_right
    by_cases hF'ne : F'.Nonempty
    · let p' : L := F'.sup id
      have hp'P : p' ∈ (P : Set L) :=
        P.supClosed.finsetSup_mem hF'ne fun q hq ↦ (hF'sub hq).1
      have hp'y : p' ≤ y := Finset.sup_le fun q hq ↦ (hF'sub hq).2
      have hzp' : RatherBelow z p' := ratherBelow_iff.mpr (top_unique hFtop')
      have hp'u : RatherBelow p' u := hyu.mono hp'y le_rfl
      rw [← hP z]
      refine sSup_le fun p ⟨hpP, hpz⟩ ↦
        le_sSup ⟨hpP, p', hp'P, u, huU, hzp'.mono hpz le_rfl, hp'u⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF'ne, Finset.sup_empty, sup_bot_eq] at hFtop'
      have hzbot : z = ⊥ := by
        calc z = z ⊓ ⊤ := (inf_top_eq z).symm
          _ = z ⊓ zᶜ := by rw [top_unique hFtop']
          _ = ⊥ := inf_compl_eq_bot
      rw [hzbot]
      exact bot_le
  have htop_W : (⊤ : L) ≤ sSup (insert bᶜ W) := by
    calc (⊤ : L) = bᶜ ⊔ sSup U := hbU.symm
      _ ≤ bᶜ ⊔ sSup W := sup_le_sup_left hUW _
      _ ≤ sSup (insert bᶜ W) := sup_le
        (le_sSup (Set.mem_insert _ _))
        (sSup_le fun w hw ↦ le_sSup (Set.mem_insert_of_mem _ hw))
  obtain ⟨F₀, hF₀sub, hF₀top⟩ :=
    (_root_.isCompactElement_iff_exists_le_sSup_of_le_sSup (⊤ : L)).mp htop _ htop_W
  let G : Finset L := F₀.erase bᶜ
  have hGsub : (G : Set L) ⊆ W := by
    intro q hq
    exact (hF₀sub (Finset.mem_of_mem_erase hq)).resolve_left (Finset.ne_of_mem_erase hq)
  have hbG : b ≤ G.sup id := by
    have htopG : (⊤ : L) ≤ bᶜ ⊔ G.sup id := by
      refine hF₀top.trans (Finset.sup_le fun a ha ↦ ?_)
      by_cases hab : a = bᶜ
      · subst hab; exact le_sup_left
      · exact le_trans (Finset.le_sup (Finset.mem_erase.mpr ⟨hab, ha⟩)) le_sup_right
    calc b = b ⊓ ⊤ := (inf_top_eq b).symm
      _ ≤ b ⊓ (bᶜ ⊔ G.sup id) := inf_le_inf_left b htopG
      _ = (b ⊓ bᶜ) ⊔ (b ⊓ G.sup id) := inf_sup_left _ _ _
      _ = b ⊓ G.sup id := by rw [inf_compl_eq_bot, bot_sup_eq]
      _ ≤ G.sup id := inf_le_right
  by_cases hGne : G.Nonempty
  · right
    have hcard : 0 < G.card := Finset.card_pos.mpr hGne
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hcard.ne'
    let e : G ≃ Fin (n + 1) := G.equivFin.trans (Equiv.cast (congrArg Fin hn))
    let p : Fin (n + 1) → P := fun i ↦
      ⟨(e.symm i).1, (hGsub (e.symm i).2).1⟩
    have hpW : ∀ i : Fin (n + 1),
        ∃ q' q'' : P, (q'' : L) ∈ U ∧ RatherBelow (p i : L) q' ∧ RatherBelow (q' : L) q'' := by
      intro i
      obtain ⟨_, p', hp'P, p'', hp''U, hpp', hp'p''⟩ := hGsub (e.symm i).2
      exact ⟨⟨p', hp'P⟩, ⟨p'', hU hp''U⟩, hp''U, hpp', hp'p''⟩
    let p' : Fin (n + 1) → P := fun i ↦ (hpW i).choose
    let p'' : Fin (n + 1) → P := fun i ↦ (hpW i).choose_spec.choose
    refine ⟨n, p, p', p'', fun i ↦ (hpW i).choose_spec.choose_spec, ?_, ?_, ?_⟩
    · refine hbG.trans (Finset.sup_le fun g hg ↦ ?_)
      have hge : (p (e ⟨g, hg⟩) : L) = g := by simp [p]
      rw [← hge]
      exact le_iSup (fun i ↦ (p i : L)) (e ⟨g, hg⟩)
    · exact ratherBelow_iSup_left fun i ↦
        ((hpW i).choose_spec.choose_spec.2.1).mono le_rfl (le_iSup (fun j ↦ (p' j : L)) i)
    · exact ratherBelow_iSup_left fun i ↦
        ((hpW i).choose_spec.choose_spec.2.2).mono le_rfl
          (le_sSup (hpW i).choose_spec.choose_spec.1)
  · left
    rw [Finset.not_nonempty_iff_eq_empty.mp hGne, Finset.sup_empty] at hbG
    exact le_bot_iff.mp hbG

private lemma sublattice_coe_sup'_le (P : Sublattice L) {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (f : ι → P) (c : L) (hc : ∀ i ∈ s, (f i : L) ≤ c) :
    ((s.sup' hs f : P) : L) ≤ c := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hc i (Finset.mem_singleton_self i)
  | cons a s ha hs ih =>
    rw [Finset.sup'_cons hs, Sublattice.coe_sup]
    exact sup_le (hc a (Finset.mem_cons_self a s))
      (ih fun i hi ↦ hc i (Finset.mem_cons_of_mem hi))

/-- In a compact regular frame `L` with a sublattice base `P`, `RatherBelow` on `P`
interpolates via elements of `P`: whenever `b ≺ a` for `a, b : P`, there exist `p, q : P` with
`b ≤ p ≺ q ≺ a`. -/
theorem exists_ratherBelow_chain_of_ratherBelow_on_sublattice [IsRegularFrame L]
    (htop : IsCompactElement (⊤ : L))
    {P : Sublattice L} (hP : FormalTopology.IsSuplatticeBase (P : Set L)) :
    ∀ a b : P, RatherBelow (b : L) a →
      ∃ p q : P, (b : L) ≤ p ∧ RatherBelow (p : L) q ∧ RatherBelow (q : L) a := by
  intro a b hba
  have hba' : RatherBelow (b : L) (sSup {(a : L)}) := by simpa using hba
  rcases exists_finset_ratherBelow_chain_of_ratherBelow_sSup htop hP
      (Set.singleton_subset_iff.mpr a.2) hba' with
    hbot | ⟨n, p, p', _, _, hbp, hpp', hp'U⟩
  · refine ⟨b, b, le_rfl, ?_, hba⟩
    rw [hbot]
    exact bot_ratherBelow _
  · classical
    let p₀ : P := Finset.univ.sup' Finset.univ_nonempty p
    let q₀ : P := Finset.univ.sup' Finset.univ_nonempty p'
    have hp₀ : (p₀ : L) = ⨆ i : Fin (n + 1), (p i : L) := by
      refine le_antisymm ?_ (iSup_le fun i ↦ ?_)
      · exact sublattice_coe_sup'_le P Finset.univ Finset.univ_nonempty p _ fun i _ ↦
          le_iSup (fun j ↦ (p j : L)) i
      · exact Subtype.coe_le_coe.mp (Finset.le_sup' p (Finset.mem_univ i))
    have hq₀ : (q₀ : L) = ⨆ i : Fin (n + 1), (p' i : L) := by
      refine le_antisymm ?_ (iSup_le fun i ↦ ?_)
      · exact sublattice_coe_sup'_le P Finset.univ Finset.univ_nonempty p' _ fun i _ ↦
          le_iSup (fun j ↦ (p' j : L)) i
      · exact Subtype.coe_le_coe.mp (Finset.le_sup' p' (Finset.mem_univ i))
    rw [sSup_singleton] at hp'U
    exact ⟨p₀, q₀, hp₀ ▸ hbp, hp₀ ▸ hq₀ ▸ hpp', hq₀ ▸ hp'U⟩

/-- Every sublattice base `P` of a compact regular frame `L` is a strongly regular basis of
`L`. -/
theorem IsStronglyRegularBasis.of_isCompact_of_isRegular_sublattice [IsRegularFrame L]
    (htop : IsCompactElement (⊤ : L))
    {P : Sublattice L} (hP : FormalTopology.IsSuplatticeBase (P : Set L)) :
    IsStronglyRegularBasis (P : Set L) := by
  have hinterp : IsInterpolative (fun x y : P ↦ Order.RatherBelow (x : L) (y : L)) := by
    intro b a hba
    obtain ⟨p, q, hbp, hpq, hqa⟩ :=
      exists_ratherBelow_chain_of_ratherBelow_on_sublattice htop hP a b hba
    exact ⟨q, hpq.mono hbp le_rfl, hqa⟩
  have hstrong : ∀ b a : P, StrongRatherBelowOn (P : Set L) b a ↔ RatherBelow (b : L) a := by
    intro b a
    have heq := largestInterpolative_eq_self_iff.mpr hinterp
    exact ⟨StrongRatherBelowOn.ratherBelow, fun h ↦ by
      change largestInterpolative (fun x y : P ↦ Order.RatherBelow (x : L) (y : L)) b a
      rw [heq]
      exact h⟩
  refine ⟨hP, fun a ↦ le_antisymm ?_ (sSup_le ?_)⟩
  · conv_lhs => rw [IsRegularFrame.eq_sSup_ratherBelow (a : L)]
    refine sSup_le fun y hy ↦ ?_
    rw [← hP y]
    refine sSup_le fun c ⟨hcP, hcy⟩ ↦ ?_
    let c' : P := ⟨c, hcP⟩
    exact le_sSup ⟨c', rfl, (hstrong c' a).mpr (hy.mono hcy le_rfl)⟩
  · rintro _ ⟨b, rfl, hba⟩
    exact hba.le

/-- Every sub-pcd-lattice closure `(SubpcdLattice.closure B : Set L)` of a suplattice base `B`
in a compact regular frame `L` is a strongly regular basis of `L`. -/
theorem IsStronglyRegularBasis.of_isCompact_of_isRegular_closure [IsRegularFrame L]
    (htop : IsCompactElement (⊤ : L))
    {B : Set L} (hB : FormalTopology.IsSuplatticeBase B) :
    IsStronglyRegularBasis ((SubpcdLattice.closure B : SubpcdLattice L) : Set L) :=
  IsStronglyRegularBasis.of_isCompact_of_isRegular_sublattice htop
    (P := (SubpcdLattice.closure B).toSublattice) (SubpcdLattice.isSuplatticeBase_closure hB)

end CompactRegularSublattice

/-! ### Part 5: Positive, negative, and source-discrepancy witnesses -/

section Witnesses

/-- Positive witness: `Set.univ : Set Bool` is a strongly regular basis of the compact regular
frame `Bool`. -/
theorem isStronglyRegularBasis_univ_bool :
    IsStronglyRegularBasis (Set.univ : Set Bool) :=
  IsStronglyRegularBasis.of_isCompact_of_isRegular_sublattice
    (IsCompactElement.of_wellFoundedGT (⊤ : Bool)) (P := (⊤ : Sublattice Bool))
    FormalTopology.isSuplatticeBase_univ

/-- Positive witness: `Set.univ : Set Bool` is strongly regular. -/
theorem isStronglyRegular_univ_bool : IsStronglyRegular (Set.univ : Set Bool) :=
  isStronglyRegularBasis_univ_bool.isStronglyRegular

/-- Positive `SubpcdLattice` witness: in `Bool × Bool`, `{(false, false), (true, true)}` is a
proper sub-pcd-lattice while `SubpcdLattice.closure {(true, false)} = ⊤`. -/
theorem subpcdLattice_witness_bool_prod :
    IsSubPcdLattice ({(false, false), (true, true)} : Set (Bool × Bool)) ∧
      ({(false, false), (true, true)} : Set (Bool × Bool)) ≠ Set.univ ∧
      SubpcdLattice.closure ({(true, false)} : Set (Bool × Bool)) = ⊤ := by
  refine ⟨isSubPcdLattice_pair_bot_top, fun h ↦ ?_, le_antisymm le_top fun p _ ↦ ?_⟩
  · have hmem : ((true, false) : Bool × Bool) ∈
        ({(false, false), (true, true)} : Set (Bool × Bool)) := h ▸ trivial
    rcases Set.mem_insert_iff.mp hmem with h0 | h1
    · exact absurd h0 (by decide)
    · exact absurd (Set.mem_singleton_iff.mp h1) (by decide)
  · have htf : ((true, false) : Bool × Bool) ∈
        SubpcdLattice.closure ({(true, false)} : Set (Bool × Bool)) :=
      SubpcdLattice.mem_closure_of_mem rfl
    have hft : ((false, true) : Bool × Bool) ∈
        SubpcdLattice.closure ({(true, false)} : Set (Bool × Bool)) := by
      have hc : ((true, false) : Bool × Bool)ᶜ = (false, true) :=
        compl_unique rfl rfl
      exact hc ▸ (SubpcdLattice.closure ({(true, false)} : Set (Bool × Bool))).compl_mem htf
    rcases p with ⟨a, b⟩
    cases a <;> cases b
    · exact (SubpcdLattice.closure _).bot_mem
    · exact hft
    · exact htf
    · exact (SubpcdLattice.closure _).top_mem

/-- Negative witness: `Fin 3` fails strong regularity for every suplattice base `B`. -/
theorem not_isStronglyRegular_of_isSuplatticeBase_fin_three {B : Set (Fin 3)}
    (hB : FormalTopology.IsSuplatticeBase B) : ¬ IsStronglyRegular B := by
  intro hsr
  have h1 := ((isStronglyRegular_iff_forall_eq_sSup_strongRatherBelow hB).mp hsr) (1 : Fin 3)
  have hsub : {x : Fin 3 | StrongRatherBelow (Fin 3) x 1} ⊆ ({0} : Set (Fin 3)) := by
    intro x hx
    rw [← setOf_ratherBelow_one_fin_three]
    exact hx.ratherBelow
  have hle : (1 : Fin 3) ≤ 0 := by
    calc (1 : Fin 3) = sSup {x : Fin 3 | StrongRatherBelow (Fin 3) x 1} := h1
      _ ≤ sSup ({0} : Set (Fin 3)) := sSup_le_sSup hsub
      _ = 0 := sSup_singleton
  exact absurd hle (by decide)

/-- Negative witness: `Set.univ : Set (Fin 3)` is not strongly regular. -/
theorem not_isStronglyRegular_univ_fin_three : ¬ IsStronglyRegular (Set.univ : Set (Fin 3)) :=
  not_isStronglyRegular_of_isSuplatticeBase_fin_three FormalTopology.isSuplatticeBase_univ

/-- Negative witness: `Set.univ : Set (Fin 3)` is not a strongly regular basis. -/
theorem not_isStronglyRegularBasis_univ_fin_three :
    ¬ IsStronglyRegularBasis (Set.univ : Set (Fin 3)) :=
  fun h ↦ not_isStronglyRegular_univ_fin_three h.isStronglyRegular

/-- Source erratum witness (Section 3, lines 371–379 & 416–417): Curi's literal unanchored
refinement condition `R_lit` allows `S₀ = {[false, true]}` on `Bool` to satisfy
`∀ l₁ ∈ S₀, ∃ l₂ ∈ S₀, R_lit l₁ l₂` while the induced relation `R'` fails to interpolate. -/
theorem not_isInterpolative_curiLiteralRefinement_bool :
    let R_lit : List Bool → List Bool → Prop := fun l₁ l₂ ↦
      ∃ (_ : 2 ≤ l₁.length) (_ : 2 ≤ l₂.length),
        l₁[0] = l₂[0] ∧
        l₁[l₁.length - 1] = l₂[l₂.length - 1] ∧
        (∀ x ∈ l₁, x ∈ l₂) ∧
        ∀ (k : ℕ) (hk : k + 1 < l₁.length),
          ∃ (k' : ℕ) (hk' : k' < l₂.length - 1),
            StrongRatherBelow Bool l₁[k] l₂[k'] ∧
            StrongRatherBelow Bool l₂[k'] l₁[k + 1]
    let S₀ : Set (List Bool) := {[false, true]}
    let R' : Bool → Bool → Prop := fun u v ↦
      ∃ l ∈ S₀, ∃ (i j : ℕ) (_ : i < j) (hj : j < l.length), l[i] = u ∧ l[j] = v
    (∀ l₁ ∈ S₀, ∃ l₂ ∈ S₀, R_lit l₁ l₂) ∧ ¬ IsInterpolative R' := by
  intro R_lit S₀ R'
  refine ⟨?_, ?_⟩
  · rintro l₁ rfl
    refine ⟨[false, true], rfl, by decide, by decide, rfl, rfl, fun _ hx ↦ hx, fun k hk ↦ ?_⟩
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    refine ⟨0, by decide, bot_strongRatherBelow false, bot_strongRatherBelow true⟩
  · intro hinterp
    have hft : R' false true :=
      ⟨[false, true], rfl, 0, 1, by decide, by decide, rfl, rfl⟩
    obtain ⟨y, ⟨l₁, hl₁, i₁, j₁, hij₁, hj₁, hi₁, hy₁⟩,
      ⟨l₂, hl₂, i₂, j₂, hij₂, hj₂, hy₂, hi₂⟩⟩ := hinterp false true hft
    rcases Set.mem_singleton_iff.mp hl₁
    rcases Set.mem_singleton_iff.mp hl₂
    have hi₁0 : i₁ = 0 := by simp at hj₁; omega
    have hj₁1 : j₁ = 1 := by simp at hj₁; omega
    have hi₂0 : i₂ = 0 := by simp at hj₂; omega
    have hj₂1 : j₂ = 1 := by simp at hj₂; omega
    subst hi₁0 hj₁1 hi₂0 hj₂1
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hy₁ hy₂
    exact absurd (hy₁.trans hy₂.symm) (by decide)

end Witnesses

end Order

end Papers.arxiv_2105_07457
