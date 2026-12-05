module

/- Source paper attribution (adapted work):
   Adapted from: Michał Boczek, Ondrej Hutník, Marek Kaluszka,
   "Choquet-Sugeno-like operator based on relation and conditional aggregation operators",
   arXiv:2102.00064 (v1), https://arxiv.org/abs/2102.00064.
   Copyright (c) 2021 Michał Boczek, Ondrej Hutník, Marek Kaluszka,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Indicator
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.SetNotation

import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.Order.Bounds.OrderIso
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Foundations for the Choquet–Sugeno-Like Operator

This module formalizes the foundational objects from Sections 2 and 3 of Boczek, Hutník, and
Kaluszka, *Choquet-Sugeno-like operator based on relation and conditional aggregation operators*
(`arXiv:2102.00064v1`), under standard Lean axioms:

- measurable spaces `(X, Σ)` and the family `nonemptyMeasurableSets X` (`Σ₀ = Σ \ {∅}`);
- monotone measures (`MonotoneMeasure X`, $\mathbf{M}$), capacities (`IsCapacity`, $\mathbf{M}^1$),
  symmetric monotone measures on finite spaces (`IsSymmetric`), and signed set functions
  (`SignedSetFun X`, $\widehat{\mathbf{M}}$);
- nonnegative bounded measurable functions (`NonnegBddMeasFun X`, $\mathbf{F}$) and unit-bounded
  functions (`IsUnitBounded`, $\mathbf{F}^1$), together with order, addition, scalar
  multiplication, indicators, and $t$-level sets;
- conditional aggregation operators (`CondAggOp X D`) and families of conditional aggregation
  operators (`CondAggFamily X`, FCA), including the canonical `infFamily` ($\mathscr{A}^{\inf}$)
  and `supFamily` ($\mathscr{A}^{\sup}$), as well as homogeneity, subadditivity, convexity,
  idempotency, and conjunctivity;
- collections, decomposition systems (`DecompSystem X`), canonical systems `decompOne`,
  `decompPart`, `decompChain`, relations on `𝒟 ∪ {∅}`, and the Choquet–Sugeno-like operator
  `choquetSugenoOp` ($\mathrm{CS}^{\mathrm{L}}_{\mathcal{H},\mathscr{A},\widehat{\mathscr{A}}}$)
  with its four-part decomposition along empty/nonempty pairs.

## Main declarations

- `nonemptyMeasurableSets`: $\Sigma_0 = \Sigma \setminus \{\emptyset\}$.
- `MonotoneMeasure`, `MonotoneMeasure.IsCapacity`, `MonotoneMeasure.IsSymmetric`,
  `SignedSetFun`: monotone measures, capacities, symmetry, and signed set functions.
- `NonnegBddMeasFun`, `NonnegBddMeasFun.levelSet`: nonnegative bounded measurable functions and
  $t$-level sets.
- `CondAggOp`, `CondAggFamily`, `infFamily`, `supFamily`: conditional aggregation operators and
  canonical families.
- `DecompSystem`, `decompOne`, `decompPart`, `decompChain`: decomposition systems.
- `choquetSugenoOp`, `choquetSugenoOp_eq_sSup_four_sums`: the Choquet–Sugeno-like operator and
  its split-sum representation.

## Source correspondence

All anchors refer to `main.tex` (`arXiv:2102.00064v1`):

- Section 2 (`Basic notations`): `nonemptyMeasurableSets`, `MonotoneMeasure`, `SignedSetFun`,
  `NonnegBddMeasFun`, `NonnegBddMeasFun.levelSet`, `NonnegBddMeasFun.indicator`.
- `\label{def:conagr}`: `CondAggOp`, `CondAggOp.apply_restrictIndicator`, `CondAggFamily`,
  `infFamily`, `supFamily`.
- `\label{ex:3.1}`: `decompOne`, `decompPart`, `decompChain`.
- `\label{def:choqsug}` (`\label{n:cs1}`): `choquetSugenoOp`, `choquetSugenoOp_def`,
  `choquetSugenoOp_eq_sSup_four_sums` (`\label{pro:n1}`).
-/

@[expose] public section

open Set

namespace Papers.arxiv_2102_00064

/-! ### Measurable sets, monotone measures, and signed set functions -/

/-- The family $\Sigma_0 = \Sigma \setminus \{\emptyset\}$ of nonempty measurable subsets of `X`. -/
def nonemptyMeasurableSets (X : Type*) [MeasurableSpace X] : Set (Set X) :=
  {D : Set X | MeasurableSet D ∧ D.Nonempty}

/-- Definitional unfolding of `nonemptyMeasurableSets`. -/
theorem nonemptyMeasurableSets_def (X : Type*) [MeasurableSpace X] :
    nonemptyMeasurableSets X = {D : Set X | MeasurableSet D ∧ D.Nonempty} := rfl

/-- Membership in `nonemptyMeasurableSets X`. -/
@[simp, grind =]
theorem mem_nonemptyMeasurableSets_iff {X : Type*} [MeasurableSpace X] {D : Set X} :
    D ∈ nonemptyMeasurableSets X ↔ MeasurableSet D ∧ D.Nonempty := Iff.rfl

/-- Positive part $(x)_+ = \max(x, 0)$ for a real number $x$. -/
def posPart (x : ℝ) : ℝ := max x 0

/-- Definitional unfolding of `posPart`. -/
theorem posPart_def (x : ℝ) : posPart x = max x 0 := rfl

/-- Evaluation of `posPart`. -/
@[simp, grind =]
theorem posPart_apply (x : ℝ) : posPart x = max x 0 := rfl

/-- `posPart x` is always nonnegative. -/
theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_right x 0

/-- `posPart x = x` when `0 ≤ x`. -/
theorem posPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : posPart x = x := max_eq_left hx

/-- `posPart x = 0` when `x ≤ 0`. -/
theorem posPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : posPart x = 0 := max_eq_right hx

/-- `posPart` is monotone. -/
theorem posPart_mono : Monotone posPart := fun _ _ h ↦ max_le_max_right 0 h

/-- `posPart` is subadditive: $(x + y)_+ \le x_+ + y_+$. -/
theorem posPart_add_le (x y : ℝ) : posPart (x + y) ≤ posPart x + posPart y := by
  simp only [posPart_apply]
  exact max_le (add_le_add (le_max_left x 0) (le_max_left y 0))
    (add_nonneg (le_max_right x 0) (le_max_right y 0))

/-- `posPart` is positively homogeneous. -/
theorem posPart_mul_of_nonneg {α : ℝ} (hα : 0 ≤ α) (x : ℝ) :
    posPart (α * x) = α * posPart x := by
  simp only [posPart_apply]
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_left (mul_nonneg hα hx)]
  · rw [max_eq_right hx, mul_zero, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hα hx)]

/-- A finite signed set function $\widehat{\mu} : \Sigma \to \mathbb{R}$ vanishing on $\emptyset$
(an element of $\widehat{\mathbf{M}}$). Values on non-measurable sets are not constrained by the
axioms, and extensionality compares values on measurable sets via the canonical extension by `0` off
$\Sigma$ when needed, or directly on all sets. -/
structure SignedSetFun (X : Type*) [MeasurableSpace X] where
  /-- The underlying set function `Set X → ℝ`. -/
  toFun : Set X → ℝ
  /-- Vanishing on the empty set: $\widehat{\mu}(\emptyset) = 0$. -/
  map_empty' : toFun ∅ = 0

namespace SignedSetFun

variable {X : Type*} [MeasurableSpace X]

/-- Coercion of a signed set function to `Set X → ℝ`. -/
instance instFunLike : FunLike (SignedSetFun X) (Set X) ℝ where
  coe μ := μ.toFun
  coe_injective μ ν h := by cases μ; cases ν; congr

@[simp, grind =]
theorem toFun_eq_coe (μ : SignedSetFun X) : μ.toFun = ⇑μ := rfl

/-- Extensionality for signed set functions. -/
@[ext]
theorem ext {μ ν : SignedSetFun X} (h : ∀ D, μ D = ν D) : μ = ν :=
  DFunLike.ext μ ν h

/-- Every signed set function vanishes on $\emptyset$. -/
@[simp, grind =]
theorem map_empty (μ : SignedSetFun X) : μ ∅ = 0 := μ.map_empty'

end SignedSetFun

/-- A finite monotone (nonadditive) measure $\mu : \Sigma \to [0, \infty)$ with $\mu(\emptyset) = 0$
and $\mu(C) \le \mu(D)$ whenever $C, D \in \Sigma$ and $C \subseteq D$ (an element of
$\mathbf{M}$). -/
structure MonotoneMeasure (X : Type*) [MeasurableSpace X] where
  /-- The underlying set function `Set X → ℝ`. -/
  toFun : Set X → ℝ
  /-- Vanishing on the empty set: $\mu(\emptyset) = 0$. -/
  map_empty' : toFun ∅ = 0
  /-- Nonnegativity on measurable sets. -/
  nonneg' : ∀ ⦃D : Set X⦄, MeasurableSet D → 0 ≤ toFun D
  /-- Monotonicity with respect to inclusion on measurable sets. -/
  mono' : ∀ ⦃C D : Set X⦄, MeasurableSet C → MeasurableSet D → C ⊆ D → toFun C ≤ toFun D

namespace MonotoneMeasure

variable {X : Type*} [MeasurableSpace X]

/-- Coercion of a monotone measure to `Set X → ℝ`. -/
instance instFunLike : FunLike (MonotoneMeasure X) (Set X) ℝ where
  coe μ := μ.toFun
  coe_injective μ ν h := by cases μ; cases ν; congr

@[simp, grind =]
theorem toFun_eq_coe (μ : MonotoneMeasure X) : μ.toFun = ⇑μ := rfl

/-- Extensionality for monotone measures. -/
@[ext]
theorem ext {μ ν : MonotoneMeasure X} (h : ∀ D, μ D = ν D) : μ = ν :=
  DFunLike.ext μ ν h

/-- Every monotone measure vanishes on $\emptyset$. -/
@[simp, grind =]
theorem map_empty (μ : MonotoneMeasure X) : μ ∅ = 0 := μ.map_empty'

/-- Every monotone measure is nonnegative on measurable sets. -/
theorem nonneg (μ : MonotoneMeasure X) {D : Set X} (hD : MeasurableSet D) : 0 ≤ μ D :=
  μ.nonneg' hD

/-- Every monotone measure is nondecreasing under set inclusion on measurable sets. -/
theorem mono (μ : MonotoneMeasure X) {C D : Set X} (hC : MeasurableSet C) (hD : MeasurableSet D)
    (hCD : C ⊆ D) : μ C ≤ μ D :=
  μ.mono' hC hD hCD

/-- Coercion of a monotone measure to a signed set function $\widehat{\mathbf{M}}$. -/
def toSignedSetFun (μ : MonotoneMeasure X) : SignedSetFun X :=
  ⟨μ.toFun, μ.map_empty'⟩

/-- Definitional unfolding of `MonotoneMeasure.toSignedSetFun`. -/
theorem toSignedSetFun_def (μ : MonotoneMeasure X) :
    μ.toSignedSetFun = ⟨μ.toFun, μ.map_empty'⟩ := rfl

@[simp, grind =]
theorem toSignedSetFun_apply (μ : MonotoneMeasure X) (D : Set X) :
    μ.toSignedSetFun D = μ D := rfl

/-- Pointwise dominance relation $\mu \le \nu$ on measurable sets. -/
def LeOnMeas (μ ν : MonotoneMeasure X) : Prop :=
  ∀ ⦃D : Set X⦄, MeasurableSet D → μ D ≤ ν D

/-- Characterization of `LeOnMeas`. -/
@[simp, grind =]
theorem leOnMeas_iff {μ ν : MonotoneMeasure X} :
    LeOnMeas μ ν ↔ ∀ ⦃D : Set X⦄, MeasurableSet D → μ D ≤ ν D := Iff.rfl

/-- `LeOnMeas` is reflexive. -/
theorem leOnMeas_refl (μ : MonotoneMeasure X) : LeOnMeas μ μ :=
  fun _ _ ↦ le_rfl

/-- `LeOnMeas` is transitive. -/
theorem leOnMeas_trans {μ ν ρ : MonotoneMeasure X} (h1 : LeOnMeas μ ν) (h2 : LeOnMeas ν ρ) :
    LeOnMeas μ ρ :=
  fun _ hD ↦ (h1 hD).trans (h2 hD)

/-- A monotone measure $\mu \in \mathbf{M}$ is a *capacity* ($\mu \in \mathbf{M}^1$) if
$\mu(X) = 1$. -/
def IsCapacity (μ : MonotoneMeasure X) : Prop := μ Set.univ = 1

/-- Characterization of `MonotoneMeasure.IsCapacity`. -/
@[simp, grind =]
theorem isCapacity_iff {μ : MonotoneMeasure X} : μ.IsCapacity ↔ μ Set.univ = 1 := Iff.rfl

/-- Every capacity takes values in $[0, 1]$ on measurable sets. -/
theorem le_one_of_isCapacity {μ : MonotoneMeasure X} (hμ : μ.IsCapacity) {D : Set X}
    (hD : MeasurableSet D) : μ D ≤ 1 :=
  (μ.mono hD MeasurableSet.univ (Set.subset_univ D)).trans_eq hμ

/-- A monotone measure $\mu$ is *symmetric* if $|C| = |D|$ implies $\mu(C) = \mu(D)$ for all
subsets $C, D \subseteq X$ (where $|E|$ denotes `Set.ncard E`). -/
def IsSymmetric (μ : MonotoneMeasure X) : Prop :=
  ∀ ⦃C D : Set X⦄, C.ncard = D.ncard → μ C = μ D

/-- Characterization of `MonotoneMeasure.IsSymmetric`. -/
@[simp, grind =]
theorem isSymmetric_iff {μ : MonotoneMeasure X} :
    μ.IsSymmetric ↔ ∀ ⦃C D : Set X⦄, C.ncard = D.ncard → μ C = μ D := Iff.rfl

/-- A symmetric monotone measure depends only on `Finset` cardinality. -/
theorem eq_of_finset_card_eq {μ : MonotoneMeasure X} (hμ : μ.IsSymmetric)
    {C D : Finset X} (hcard : C.card = D.card) : μ (C : Set X) = μ (D : Set X) := by
  apply hμ
  rw [Set.ncard_coe_finset, Set.ncard_coe_finset, hcard]

/-- On a discrete measurable space, a symmetric monotone measure is monotone in `Finset`
cardinality. -/
theorem le_of_finset_card_le [MeasurableSingletonClass X] {μ : MonotoneMeasure X}
    (hμ : μ.IsSymmetric) {C D : Finset X} (hcard : C.card ≤ D.card) :
    μ (C : Set X) ≤ μ (D : Set X) := by
  obtain ⟨E, hED, hEcard⟩ := Finset.exists_subset_card_eq hcard
  rw [eq_of_finset_card_eq hμ hEcard.symm]
  exact μ.mono (Finset.measurableSet E) (Finset.measurableSet D) (Finset.coe_subset.mpr hED)

/-- The counting monotone measure $\mu(D) = |D|$ on a finite space. -/
noncomputable def counting [Fintype X] : MonotoneMeasure X where
  toFun D := (D.ncard : ℝ)
  map_empty' := by simp
  nonneg' _ _ := Nat.cast_nonneg _
  mono' C D _ _ hCD := Nat.cast_le.mpr (Set.ncard_le_ncard hCD (Set.toFinite D))

/-- Evaluation of `MonotoneMeasure.counting`. -/
@[simp, grind =]
theorem counting_apply [Fintype X] (D : Set X) :
    (counting (X := X)) D = (D.ncard : ℝ) := rfl

/-- The counting measure on a finite space is symmetric. -/
theorem isSymmetric_counting [Fintype X] : (counting (X := X)).IsSymmetric :=
  fun _ _ h ↦ by simp [h]

/-- The uniform probability capacity $\mu(D) = |D| / |X|$ on a finite space. -/
noncomputable def uniformCapacity [Fintype X] : MonotoneMeasure X where
  toFun D := (D.ncard : ℝ) / (Fintype.card X : ℝ)
  map_empty' := by simp
  nonneg' _ _ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  mono' C D _ _ hCD :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard hCD (Set.toFinite D)))
      (Nat.cast_nonneg _)

/-- Evaluation of `MonotoneMeasure.uniformCapacity`. -/
@[simp, grind =]
theorem uniformCapacity_apply [Fintype X] (D : Set X) :
    (uniformCapacity (X := X)) D = (D.ncard : ℝ) / (Fintype.card X : ℝ) := rfl

/-- The uniform capacity on a nonempty finite space is a capacity. -/
theorem isCapacity_uniformCapacity [Fintype X] [Nonempty X] :
    (uniformCapacity (X := X)).IsCapacity := by
  rw [isCapacity_iff, uniformCapacity_apply, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact div_self (ne_of_gt hpos)

/-- The uniform capacity on a finite space is symmetric. -/
theorem isSymmetric_uniformCapacity [Fintype X] :
    (uniformCapacity (X := X)).IsSymmetric :=
  fun _ _ h ↦ by simp [h]

end MonotoneMeasure

/-! ### Nonnegative bounded measurable functions $\mathbf{F}$ -/

/-- A nonnegative bounded $\Sigma$-measurable function $f : X \to [0, \infty)$ (an element of
$\mathbf{F}$). -/
structure NonnegBddMeasFun (X : Type*) [MeasurableSpace X] where
  /-- The underlying real-valued function `X → ℝ`. -/
  toFun : X → ℝ
  /-- $\Sigma$-measurability of $f$. -/
  measurable' : Measurable toFun
  /-- Nonnegativity: $0 \le f(x)$ for all $x \in X$. -/
  nonneg' : ∀ x, 0 ≤ toFun x
  /-- Uniform upper bound: $\exists M, \forall x, f(x) \le M$. -/
  bddAbove' : BddAbove (Set.range toFun)

namespace NonnegBddMeasFun

variable {X : Type*} [MeasurableSpace X]

/-- Coercion of a nonnegative bounded measurable function to `X → ℝ`. -/
instance instFunLike : FunLike (NonnegBddMeasFun X) X ℝ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =]
theorem toFun_eq_coe (f : NonnegBddMeasFun X) : f.toFun = ⇑f := rfl

/-- Extensionality for `NonnegBddMeasFun`. -/
@[ext]
theorem ext {f g : NonnegBddMeasFun X} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Every $f \in \mathbf{F}$ is measurable. -/
theorem measurable (f : NonnegBddMeasFun X) : Measurable f := f.measurable'

/-- Every $f \in \mathbf{F}$ is pointwise nonnegative. -/
theorem nonneg (f : NonnegBddMeasFun X) (x : X) : 0 ≤ f x := f.nonneg' x

/-- The range of $f \in \mathbf{F}$ is bounded above. -/
theorem bddAbove_range (f : NonnegBddMeasFun X) : BddAbove (Set.range f) := f.bddAbove'

/-- The image of any set under $f \in \mathbf{F}$ is bounded below by `0`. -/
theorem bddBelow_image (f : NonnegBddMeasFun X) (D : Set X) : BddBelow (f '' D) :=
  ⟨0, by rintro _ ⟨x, -, rfl⟩; exact f.nonneg x⟩

/-- The image of any set under $f \in \mathbf{F}$ is bounded above. -/
theorem bddAbove_image (f : NonnegBddMeasFun X) (D : Set X) : BddAbove (f '' D) :=
  f.bddAbove_range.mono (Set.image_subset_range f D)

/-- Pointwise partial order on $\mathbf{F}$. -/
instance instPartialOrder : PartialOrder (NonnegBddMeasFun X) where
  le f g := ∀ x, f x ≤ g x
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 x := (h1 x).trans (h2 x)
  le_antisymm _ _ h1 h2 := ext fun x ↦ le_antisymm (h1 x) (h2 x)

/-- Characterization of the pointwise order on $\mathbf{F}$. -/
theorem le_def {f g : NonnegBddMeasFun X} : f ≤ g ↔ ∀ x, f x ≤ g x := Iff.rfl

/-- The constant function $c \cdot \mathbf{1}_X \in \mathbf{F}$ for $c \ge 0$. -/
def const (c : ℝ) (hc : 0 ≤ c) : NonnegBddMeasFun X where
  toFun _ := c
  measurable' := measurable_const
  nonneg' _ := hc
  bddAbove' := ⟨c, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩

/-- Evaluation of `NonnegBddMeasFun.const`. -/
@[simp, grind =]
theorem const_apply (c : ℝ) (hc : 0 ≤ c) (x : X) : const (X := X) c hc x = c := rfl

/-- The zero function $0_X \in \mathbf{F}$. -/
instance instZero : Zero (NonnegBddMeasFun X) := ⟨const 0 le_rfl⟩

/-- Evaluation of `0 : NonnegBddMeasFun X`. -/
@[simp, grind =]
theorem zero_apply (x : X) : (0 : NonnegBddMeasFun X) x = 0 := rfl

/-- Pointwise addition on $\mathbf{F}$. -/
instance instAdd : Add (NonnegBddMeasFun X) where
  add f g :=
    { toFun := fun x ↦ f x + g x
      measurable' := f.measurable.add g.measurable
      nonneg' := fun x ↦ add_nonneg (f.nonneg x) (g.nonneg x)
      bddAbove' := by
        obtain ⟨Mf, hMf⟩ := f.bddAbove_range
        obtain ⟨Mg, hMg⟩ := g.bddAbove_range
        refine ⟨Mf + Mg, ?_⟩
        rintro _ ⟨x, rfl⟩
        exact add_le_add (hMf ⟨x, rfl⟩) (hMg ⟨x, rfl⟩) }

/-- Evaluation of pointwise addition on $\mathbf{F}$. -/
@[simp, grind =]
theorem add_apply (f g : NonnegBddMeasFun X) (x : X) : (f + g) x = f x + g x := rfl

/-- Nonnegative scalar multiplication $\alpha f \in \mathbf{F}$ for $\alpha \ge 0$. -/
def smul (α : ℝ) (hα : 0 ≤ α) (f : NonnegBddMeasFun X) : NonnegBddMeasFun X where
  toFun x := α * f x
  measurable' := measurable_const.mul f.measurable
  nonneg' x := mul_nonneg hα (f.nonneg x)
  bddAbove' := by
    obtain ⟨M, hM⟩ := f.bddAbove_range
    refine ⟨α * M, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact mul_le_mul_of_nonneg_left (hM ⟨x, rfl⟩) hα

/-- Evaluation of `NonnegBddMeasFun.smul`. -/
@[simp, grind =]
theorem smul_apply (α : ℝ) (hα : 0 ≤ α) (f : NonnegBddMeasFun X) (x : X) :
    f.smul α hα x = α * f x := rfl

/-- Convex combination $\lambda f + (1 - \lambda) g \in \mathbf{F}$ for $\lambda \in [0, 1]$. -/
def convexComb (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (f g : NonnegBddMeasFun X) :
    NonnegBddMeasFun X :=
  f.smul lam h0 + g.smul (1 - lam) (sub_nonneg.mpr h1)

/-- Evaluation of `NonnegBddMeasFun.convexComb`. -/
@[simp, grind =]
theorem convexComb_apply (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (f g : NonnegBddMeasFun X) (x : X) :
    convexComb lam h0 h1 f g x = lam * f x + (1 - lam) * g x := rfl

/-- Indicator function $\mathbf{1}_D \in \mathbf{F}$ of a measurable set $D \in \Sigma$. -/
noncomputable def indicator (D : Set X) (hD : MeasurableSet D) : NonnegBddMeasFun X where
  toFun := D.indicator (fun _ ↦ (1 : ℝ))
  measurable' := measurable_const.indicator hD
  nonneg' x := by
    classical
    by_cases hx : x ∈ D <;> simp [Set.indicator, hx]
  bddAbove' := ⟨1, by
    rintro _ ⟨x, rfl⟩
    classical
    by_cases hx : x ∈ D <;> simp [Set.indicator, hx]⟩

/-- Evaluation of `NonnegBddMeasFun.indicator`. -/
@[simp, grind =]
theorem indicator_apply (D : Set X) (hD : MeasurableSet D) (x : X) :
    indicator D hD x = D.indicator (fun _ ↦ (1 : ℝ)) x := rfl

/-- Indicator evaluation at $x \in D$. -/
theorem indicator_of_mem {D : Set X} (hD : MeasurableSet D) {x : X} (hx : x ∈ D) :
    indicator D hD x = 1 := by simp [Set.indicator_of_mem hx]

/-- Indicator evaluation at $x \notin D$. -/
theorem indicator_of_notMem {D : Set X} (hD : MeasurableSet D) {x : X} (hx : x ∉ D) :
    indicator D hD x = 0 := by simp [Set.indicator_of_notMem hx]

/-- Product $f \cdot \mathbf{1}_D \in \mathbf{F}$ for $f \in \mathbf{F}$ and $D \in \Sigma$. -/
noncomputable def restrictIndicator (f : NonnegBddMeasFun X) (D : Set X) (hD : MeasurableSet D) :
    NonnegBddMeasFun X where
  toFun := D.indicator f
  measurable' := f.measurable.indicator hD
  nonneg' x := by
    classical
    by_cases hx : x ∈ D
    · simp [Set.indicator_of_mem hx, f.nonneg x]
    · simp [Set.indicator_of_notMem hx]
  bddAbove' := by
    obtain ⟨M, hM⟩ := f.bddAbove_range
    refine ⟨max M 0, ?_⟩
    rintro _ ⟨x, rfl⟩
    classical
    by_cases hx : x ∈ D
    · simp only [Set.indicator_of_mem hx]
      exact (hM ⟨x, rfl⟩).trans (le_max_left M 0)
    · simp [Set.indicator_of_notMem hx]

/-- Evaluation of `NonnegBddMeasFun.restrictIndicator`. -/
@[simp, grind =]
theorem restrictIndicator_apply (f : NonnegBddMeasFun X) (D : Set X) (hD : MeasurableSet D)
    (x : X) : f.restrictIndicator D hD x = D.indicator f x := rfl

/-- Predicate $f \in \mathbf{F}^1$, i.e., $f(x) \le 1$ for all $x \in X$. -/
def IsUnitBounded (f : NonnegBddMeasFun X) : Prop := ∀ x, f x ≤ 1

/-- Characterization of `NonnegBddMeasFun.IsUnitBounded`. -/
@[simp, grind =]
theorem isUnitBounded_iff {f : NonnegBddMeasFun X} : f.IsUnitBounded ↔ ∀ x, f x ≤ 1 := Iff.rfl

/-- The $t$-level set $\{f \ge t\} = \{x \in X : f(x) \ge t\}$. -/
def levelSet (f : NonnegBddMeasFun X) (t : ℝ) : Set X := {x : X | t ≤ f x}

/-- Definitional unfolding of `NonnegBddMeasFun.levelSet`. -/
theorem levelSet_def (f : NonnegBddMeasFun X) (t : ℝ) :
    f.levelSet t = {x : X | t ≤ f x} := rfl

/-- Membership in `f.levelSet t`. -/
@[simp, grind =]
theorem mem_levelSet_iff (f : NonnegBddMeasFun X) (t : ℝ) (x : X) :
    x ∈ f.levelSet t ↔ t ≤ f x := Iff.rfl

/-- Every $t$-level set of $f \in \mathbf{F}$ is measurable. -/
theorem measurableSet_levelSet (f : NonnegBddMeasFun X) (t : ℝ) :
    MeasurableSet (f.levelSet t) :=
  f.measurable measurableSet_Ici

/-- On a finite discrete space, any nonnegative function `f : X → ℝ` belongs to $\mathbf{F}$. -/
def ofFinite [Fintype X] [MeasurableSingletonClass X] (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    NonnegBddMeasFun X where
  toFun := f
  measurable' := Measurable.of_discrete
  nonneg' := hf
  bddAbove' := (Set.finite_range f).bddAbove

/-- Evaluation of `NonnegBddMeasFun.ofFinite`. -/
@[simp, grind =]
theorem ofFinite_apply [Fintype X] [MeasurableSingletonClass X] (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (x : X) : ofFinite f hf x = f x := rfl

end NonnegBddMeasFun

/-! ### Conditional aggregation operators and FCAs -/

/-- A *conditional aggregation operator* $\mathsf{A}(\cdot \mid D) : \mathbf{F} \to [0, \infty)$
with respect to a conditional set $D \in \Sigma_0$:
- `(C1)` $\mathsf{A}(f \mid D) \le \mathsf{A}(g \mid D)$ whenever $f(x) \le g(x)$ for all $x \in D$;
- `(C2)` $\mathsf{A}(\mathbf{1}_{D^c} \mid D) = 0$. -/
structure CondAggOp (X : Type*) [MeasurableSpace X] (D : Set X) (hD : D ∈ nonemptyMeasurableSets X)
    where
  /-- The underlying functional $\mathbf{F} \to \mathbb{R}$. -/
  toFun : NonnegBddMeasFun X → ℝ
  /-- Nonnegativity of values. -/
  nonneg' : ∀ f, 0 ≤ toFun f
  /-- `(C1)`: monotonicity with respect to pointwise order restricted to $D$. -/
  mono_on' : ∀ ⦃f g : NonnegBddMeasFun X⦄, (∀ x ∈ D, f x ≤ g x) → toFun f ≤ toFun g
  /-- `(C2)`: vanishing on $\mathbf{1}_{D^c}$. -/
  map_indicator_compl' : toFun (NonnegBddMeasFun.indicator Dᶜ hD.1.compl) = 0

namespace CondAggOp

variable {X : Type*} [MeasurableSpace X] {D : Set X} {hD : D ∈ nonemptyMeasurableSets X}

/-- Coercion of a conditional aggregation operator to `NonnegBddMeasFun X → ℝ`. -/
instance instFunLike : FunLike (CondAggOp X D hD) (NonnegBddMeasFun X) ℝ where
  coe A := A.toFun
  coe_injective A B h := by cases A; cases B; congr

@[simp, grind =]
theorem toFun_eq_coe (A : CondAggOp X D hD) : A.toFun = ⇑A := rfl

/-- Extensionality for conditional aggregation operators. -/
@[ext]
theorem ext {A B : CondAggOp X D hD} (h : ∀ f, A f = B f) : A = B :=
  DFunLike.ext A B h

/-- Values of a conditional aggregation operator are nonnegative. -/
theorem nonneg (A : CondAggOp X D hD) (f : NonnegBddMeasFun X) : 0 ≤ A f := A.nonneg' f

/-- Axiom `(C1)`: monotonicity on $D$. -/
theorem mono_on (A : CondAggOp X D hD) {f g : NonnegBddMeasFun X} (hfg : ∀ x ∈ D, f x ≤ g x) :
    A f ≤ A g := A.mono_on' hfg

/-- Monotonicity with respect to the global pointwise order on $\mathbf{F}$. -/
theorem mono (A : CondAggOp X D hD) {f g : NonnegBddMeasFun X} (hfg : f ≤ g) : A f ≤ A g :=
  A.mono_on fun x _ ↦ hfg x

/-- Axiom `(C2)`: $\mathsf{A}(\mathbf{1}_{D^c} \mid D) = 0$. -/
@[simp, grind =]
theorem map_indicator_compl (A : CondAggOp X D hD) :
    A (NonnegBddMeasFun.indicator Dᶜ hD.1.compl) = 0 := A.map_indicator_compl'

/-- Consequences of `(C1)`: $\mathsf{A}(f \mid D)$ depends only on $f|_D$. -/
theorem congr_on (A : CondAggOp X D hD) {f g : NonnegBddMeasFun X} (hfg : ∀ x ∈ D, f x = g x) :
    A f = A g :=
  le_antisymm (A.mono_on fun x hx ↦ (hfg x hx).le) (A.mono_on fun x hx ↦ (hfg x hx).symm.le)

/-- Restriction invariance $\mathsf{A}(f \mid D) = \mathsf{A}(f \mathbf{1}_D \mid D)$
for any $f \in \mathbf{F}$. -/
theorem apply_restrictIndicator (A : CondAggOp X D hD) (f : NonnegBddMeasFun X) :
    A f = A (f.restrictIndicator D hD.1) :=
  A.congr_on fun x hx ↦ by simp [Set.indicator_of_mem hx]

/-- Every conditional aggregation operator vanishes on $0_X$. -/
@[simp, grind =]
theorem map_zero (A : CondAggOp X D hD) : A 0 = 0 := by
  have h1 : A 0 ≤ A (NonnegBddMeasFun.indicator Dᶜ hD.1.compl) :=
    A.mono_on fun x hx ↦ by simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
  rw [A.map_indicator_compl] at h1
  exact le_antisymm h1 (A.nonneg 0)

/-- Positive homogeneity of a conditional aggregation operator. -/
def IsHomogeneous (A : CondAggOp X D hD) : Prop :=
  ∀ (α : ℝ) (hα : 0 ≤ α) (f : NonnegBddMeasFun X), A (f.smul α hα) = α * A f

/-- Characterization of `CondAggOp.IsHomogeneous`. -/
@[simp, grind =]
theorem isHomogeneous_iff {A : CondAggOp X D hD} :
    A.IsHomogeneous ↔
      ∀ (α : ℝ) (hα : 0 ≤ α) (f : NonnegBddMeasFun X), A (f.smul α hα) = α * A f := Iff.rfl

/-- Subadditivity of a conditional aggregation operator. -/
def IsSubadditive (A : CondAggOp X D hD) : Prop :=
  ∀ f g : NonnegBddMeasFun X, A (f + g) ≤ A f + A g

/-- Characterization of `CondAggOp.IsSubadditive`. -/
@[simp, grind =]
theorem isSubadditive_iff {A : CondAggOp X D hD} :
    A.IsSubadditive ↔ ∀ f g : NonnegBddMeasFun X, A (f + g) ≤ A f + A g := Iff.rfl

/-- Convexity of a conditional aggregation operator. -/
def IsConvex (A : CondAggOp X D hD) : Prop :=
  ∀ (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (f g : NonnegBddMeasFun X),
    A (NonnegBddMeasFun.convexComb lam h0.le h1.le f g) ≤ lam * A f + (1 - lam) * A g

/-- Characterization of `CondAggOp.IsConvex`. -/
@[simp, grind =]
theorem isConvex_iff {A : CondAggOp X D hD} :
    A.IsConvex ↔ ∀ (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (f g : NonnegBddMeasFun X),
      A (NonnegBddMeasFun.convexComb lam h0.le h1.le f g) ≤ lam * A f + (1 - lam) * A g := Iff.rfl

/-- Idempotency of a conditional aggregation operator: $\mathsf{A}(b \mathbf{1}_X \mid D) = b$
for all $b \ge 0$. -/
def IsIdempotent (A : CondAggOp X D hD) : Prop :=
  ∀ (b : ℝ) (hb : 0 ≤ b), A (NonnegBddMeasFun.const b hb) = b

/-- Characterization of `CondAggOp.IsIdempotent`. -/
@[simp, grind =]
theorem isIdempotent_iff {A : CondAggOp X D hD} :
    A.IsIdempotent ↔ ∀ (b : ℝ) (hb : 0 ≤ b), A (NonnegBddMeasFun.const b hb) = b := Iff.rfl

end CondAggOp

/-- A *family of conditional aggregation operators* (FCA, denoted $\mathscr{A}$) on $(X, \Sigma)$,
assigning a conditional aggregation operator $\mathsf{A}(\cdot \mid D)$ to every nonempty
measurable set $D \in \Sigma_0$, with the paper's standing convention
$\mathsf{A}(f \mid \emptyset) = 0$. -/
structure CondAggFamily (X : Type*) [MeasurableSpace X] where
  /-- Conditional aggregation operator indexed by nonempty measurable sets $D \in \Sigma_0$. -/
  op : ∀ (D : Set X) (hD : D ∈ nonemptyMeasurableSets X), CondAggOp X D hD

namespace CondAggFamily

variable {X : Type*} [MeasurableSpace X]

/-- Evaluate an FCA $\mathscr{A}$ on $(f, D)$: returns $\mathsf{A}(f \mid D)$ for $D \in \Sigma_0$
and $0$ for $D = \emptyset$ (and off $\Sigma_0$). -/
noncomputable def eval (𝒜 : CondAggFamily X) (D : Set X) (f : NonnegBddMeasFun X) : ℝ :=
  by
    classical
    exact if hD : D ∈ nonemptyMeasurableSets X then 𝒜.op D hD f else 0

/-- Definitional unfolding of `CondAggFamily.eval`. -/
theorem eval_def (𝒜 : CondAggFamily X) (D : Set X) (f : NonnegBddMeasFun X) :
    𝒜.eval D f =
      by classical exact if hD : D ∈ nonemptyMeasurableSets X then 𝒜.op D hD f else 0 := rfl

/-- Evaluation of an FCA at a nonempty measurable set $D \in \Sigma_0$. -/
@[simp, grind =]
theorem eval_of_mem (𝒜 : CondAggFamily X) {D : Set X} (hD : D ∈ nonemptyMeasurableSets X)
    (f : NonnegBddMeasFun X) : 𝒜.eval D f = 𝒜.op D hD f := by
  classical
  simp [eval, hD]

/-- Convention $\mathsf{A}(f \mid \emptyset) = 0$ for any FCA $\mathscr{A}$. -/
@[simp, grind =]
theorem eval_empty (𝒜 : CondAggFamily X) (f : NonnegBddMeasFun X) : 𝒜.eval ∅ f = 0 := by
  classical
  have h : (∅ : Set X) ∉ nonemptyMeasurableSets X := fun hc ↦ by
    obtain ⟨x, hx⟩ := hc.2
    exact hx
  simp [eval, h]

/-- Nonnegativity of FCA evaluations. -/
theorem eval_nonneg (𝒜 : CondAggFamily X) (D : Set X) (f : NonnegBddMeasFun X) :
    0 ≤ 𝒜.eval D f := by
  classical
  by_cases hD : D ∈ nonemptyMeasurableSets X
  · rw [eval_of_mem _ hD]; exact (𝒜.op D hD).nonneg f
  · simp [eval, hD]

/-- Monotonicity of FCA evaluations in $f$. -/
theorem eval_mono (𝒜 : CondAggFamily X) (D : Set X) {f g : NonnegBddMeasFun X} (hfg : f ≤ g) :
    𝒜.eval D f ≤ 𝒜.eval D g := by
  classical
  by_cases hD : D ∈ nonemptyMeasurableSets X
  · rw [eval_of_mem _ hD, eval_of_mem _ hD]; exact (𝒜.op D hD).mono hfg
  · simp [eval, hD]

/-- Evaluation of any FCA on the zero function is `0`. -/
@[simp, grind =]
theorem eval_zero (𝒜 : CondAggFamily X) (D : Set X) : 𝒜.eval D 0 = 0 := by
  classical
  by_cases hD : D ∈ nonemptyMeasurableSets X
  · rw [eval_of_mem _ hD]; exact (𝒜.op D hD).map_zero
  · simp [eval, hD]

/-- Positive homogeneity of an FCA. -/
def IsHomogeneous (𝒜 : CondAggFamily X) : Prop :=
  ∀ (D : Set X) (hD : D ∈ nonemptyMeasurableSets X), (𝒜.op D hD).IsHomogeneous

/-- Characterization of `CondAggFamily.IsHomogeneous`. -/
@[simp, grind =]
theorem isHomogeneous_iff {𝒜 : CondAggFamily X} :
    𝒜.IsHomogeneous ↔
      ∀ (D : Set X) (hD : D ∈ nonemptyMeasurableSets X), (𝒜.op D hD).IsHomogeneous := Iff.rfl

/-- Homogeneous FCAs satisfy $\mathsf{A}(\alpha f \mid D) = \alpha \mathsf{A}(f \mid D)$ for all
sets $D$ (including $D = \emptyset$). -/
theorem eval_smul_of_isHomogeneous {𝒜 : CondAggFamily X} (h𝒜 : 𝒜.IsHomogeneous) (D : Set X)
    (α : ℝ) (hα : 0 ≤ α) (f : NonnegBddMeasFun X) :
    𝒜.eval D (f.smul α hα) = α * 𝒜.eval D f := by
  classical
  by_cases hD : D ∈ nonemptyMeasurableSets X
  · rw [eval_of_mem _ hD, eval_of_mem _ hD]; exact h𝒜 D hD α hα f
  · simp [eval, hD]

/-- Subadditivity of an FCA. -/
def IsSubadditive (𝒜 : CondAggFamily X) : Prop :=
  ∀ (D : Set X) (hD : D ∈ nonemptyMeasurableSets X), (𝒜.op D hD).IsSubadditive

/-- Characterization of `CondAggFamily.IsSubadditive`. -/
@[simp, grind =]
theorem isSubadditive_iff {𝒜 : CondAggFamily X} :
    𝒜.IsSubadditive ↔
      ∀ (D : Set X) (hD : D ∈ nonemptyMeasurableSets X), (𝒜.op D hD).IsSubadditive := Iff.rfl

/-- Subadditive FCAs satisfy
$\mathsf{A}(f + g \mid D) \le \mathsf{A}(f \mid D) + \mathsf{A}(g \mid D)$ for all sets $D$. -/
theorem eval_add_le_of_isSubadditive {𝒜 : CondAggFamily X} (h𝒜 : 𝒜.IsSubadditive) (D : Set X)
    (f g : NonnegBddMeasFun X) : 𝒜.eval D (f + g) ≤ 𝒜.eval D f + 𝒜.eval D g := by
  classical
  by_cases hD : D ∈ nonemptyMeasurableSets X
  · rw [eval_of_mem _ hD, eval_of_mem _ hD, eval_of_mem _ hD]; exact h𝒜 D hD f g
  · simp [eval, hD]

/-- Convexity of an FCA. -/
def IsConvex (𝒜 : CondAggFamily X) : Prop :=
  ∀ (D : Set X) (hD : D ∈ nonemptyMeasurableSets X), (𝒜.op D hD).IsConvex

/-- Characterization of `CondAggFamily.IsConvex`. -/
@[simp, grind =]
theorem isConvex_iff {𝒜 : CondAggFamily X} :
    𝒜.IsConvex ↔
      ∀ (D : Set X) (hD : D ∈ nonemptyMeasurableSets X), (𝒜.op D hD).IsConvex := Iff.rfl

/-- Convex FCAs satisfy convexity for all sets $D$ (including $D = \emptyset$). -/
theorem eval_convexComb_le_of_isConvex {𝒜 : CondAggFamily X} (h𝒜 : 𝒜.IsConvex) (D : Set X)
    (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (f g : NonnegBddMeasFun X) :
    𝒜.eval D (NonnegBddMeasFun.convexComb lam h0.le h1.le f g) ≤
      lam * 𝒜.eval D f + (1 - lam) * 𝒜.eval D g := by
  classical
  by_cases hD : D ∈ nonemptyMeasurableSets X
  · rw [eval_of_mem _ hD, eval_of_mem _ hD, eval_of_mem _ hD]; exact h𝒜 D hD lam h0 h1 f g
  · simp [eval, hD]

/-- Idempotency of an FCA. -/
def IsIdempotent (𝒜 : CondAggFamily X) : Prop :=
  ∀ (D : Set X) (hD : D ∈ nonemptyMeasurableSets X), (𝒜.op D hD).IsIdempotent

/-- Characterization of `CondAggFamily.IsIdempotent`. -/
@[simp, grind =]
theorem isIdempotent_iff {𝒜 : CondAggFamily X} :
    𝒜.IsIdempotent ↔
      ∀ (D : Set X) (hD : D ∈ nonemptyMeasurableSets X), (𝒜.op D hD).IsIdempotent := Iff.rfl

/-- Idempotent FCAs evaluate to $b$ on $b \mathbf{1}_X$ for every $D \in \Sigma_0$. -/
theorem eval_const_of_isIdempotent {𝒜 : CondAggFamily X} (h𝒜 : 𝒜.IsIdempotent)
    {D : Set X} (hD : D ∈ nonemptyMeasurableSets X) (b : ℝ) (hb : 0 ≤ b) :
    𝒜.eval D (NonnegBddMeasFun.const b hb) = b := by
  rw [eval_of_mem _ hD]; exact h𝒜 D hD b hb

end CondAggFamily

/-! ### Canonical FCAs $\mathscr{A}^{\inf}$ and $\mathscr{A}^{\sup}$ -/

/-- The infimum conditional aggregation operator $\mathsf{A}^{\inf}(f \mid D) = \inf_{x \in D} f(x)$
for $D \in \Sigma_0$. -/
noncomputable def infCondAggOp {X : Type*} [MeasurableSpace X]
    (D : Set X) (hD : D ∈ nonemptyMeasurableSets X) : CondAggOp X D hD where
  toFun f := sInf (f '' D)
  nonneg' f := le_csInf (hD.2.image f) (by rintro _ ⟨x, -, rfl⟩; exact f.nonneg x)
  mono_on' f g hfg := by
    refine le_csInf (hD.2.image g) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (csInf_le (f.bddBelow_image D) ⟨x, hx, rfl⟩).trans (hfg x hx)
  map_indicator_compl' := by
    obtain ⟨x₀, hx₀⟩ := hD.2
    apply le_antisymm
    · refine (csInf_le ((NonnegBddMeasFun.indicator Dᶜ hD.1.compl).bddBelow_image D)
        ⟨x₀, hx₀, rfl⟩).trans_eq ?_
      simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx₀)]
    · exact le_csInf (hD.2.image _) (by rintro _ ⟨x, -, rfl⟩; exact NonnegBddMeasFun.nonneg _ x)

/-- Evaluation of `infCondAggOp`. -/
@[simp, grind =]
theorem infCondAggOp_apply {X : Type*} [MeasurableSpace X]
    {D : Set X} (hD : D ∈ nonemptyMeasurableSets X) (f : NonnegBddMeasFun X) :
    infCondAggOp D hD f = sInf (f '' D) := rfl

/-- The canonical infimum FCA $\mathscr{A}^{\inf}$. -/
noncomputable def infFamily (X : Type*) [MeasurableSpace X] : CondAggFamily X where
  op D hD := infCondAggOp D hD

/-- Projection of `infFamily` to `infCondAggOp`. -/
@[simp, grind =]
theorem infFamily_op {X : Type*} [MeasurableSpace X]
    {D : Set X} (hD : D ∈ nonemptyMeasurableSets X) :
    (infFamily X).op D hD = infCondAggOp D hD := rfl

/-- Evaluation of `infFamily` on $D \in \Sigma_0$. -/
theorem infFamily_eval_of_mem {X : Type*} [MeasurableSpace X]
    {D : Set X} (hD : D ∈ nonemptyMeasurableSets X) (f : NonnegBddMeasFun X) :
    (infFamily X).eval D f = sInf (f '' D) := by
  rw [CondAggFamily.eval_of_mem _ hD, infFamily_op, infCondAggOp_apply]

/-- The supremum conditional aggregation operator
$\mathsf{A}^{\sup}(f \mid D) = \sup_{x \in D} f(x)$ for $D \in \Sigma_0$. -/
noncomputable def supCondAggOp {X : Type*} [MeasurableSpace X]
    (D : Set X) (hD : D ∈ nonemptyMeasurableSets X) : CondAggOp X D hD where
  toFun f := sSup (f '' D)
  nonneg' f := by
    obtain ⟨x₀, hx₀⟩ := hD.2
    exact (f.nonneg x₀).trans (le_csSup (f.bddAbove_image D) ⟨x₀, hx₀, rfl⟩)
  mono_on' f g hfg := by
    refine csSup_le (hD.2.image f) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (hfg x hx).trans (le_csSup (g.bddAbove_image D) ⟨x, hx, rfl⟩)
  map_indicator_compl' := by
    apply le_antisymm
    · refine csSup_le (hD.2.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
    · obtain ⟨x₀, hx₀⟩ := hD.2
      exact (NonnegBddMeasFun.nonneg _ x₀).trans
        (le_csSup ((NonnegBddMeasFun.indicator Dᶜ hD.1.compl).bddAbove_image D) ⟨x₀, hx₀, rfl⟩)

/-- Evaluation of `supCondAggOp`. -/
@[simp, grind =]
theorem supCondAggOp_apply {X : Type*} [MeasurableSpace X]
    {D : Set X} (hD : D ∈ nonemptyMeasurableSets X) (f : NonnegBddMeasFun X) :
    supCondAggOp D hD f = sSup (f '' D) := rfl

/-- The canonical supremum FCA $\mathscr{A}^{\sup}$. -/
noncomputable def supFamily (X : Type*) [MeasurableSpace X] : CondAggFamily X where
  op D hD := supCondAggOp D hD

/-- Projection of `supFamily` to `supCondAggOp`. -/
@[simp, grind =]
theorem supFamily_op {X : Type*} [MeasurableSpace X]
    {D : Set X} (hD : D ∈ nonemptyMeasurableSets X) :
    (supFamily X).op D hD = supCondAggOp D hD := rfl

/-- Evaluation of `supFamily` on $D \in \Sigma_0$. -/
theorem supFamily_eval_of_mem {X : Type*} [MeasurableSpace X]
    {D : Set X} (hD : D ∈ nonemptyMeasurableSets X) (f : NonnegBddMeasFun X) :
    (supFamily X).eval D f = sSup (f '' D) := by
  rw [CondAggFamily.eval_of_mem _ hD, supFamily_op, supCondAggOp_apply]

/-- $\mathscr{A}^{\inf}$ is idempotent. -/
theorem isIdempotent_infFamily (X : Type*) [MeasurableSpace X] :
    (infFamily X).IsIdempotent := by
  intro D hD b hb
  rw [infFamily_op, infCondAggOp_apply]
  have himg : (NonnegBddMeasFun.const (X := X) b hb) '' D = {b} := by
    ext y
    simp only [Set.mem_image, NonnegBddMeasFun.const_apply, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ let ⟨x, hx⟩ := hD.2; ⟨x, hx, h.symm⟩⟩
  rw [himg, csInf_singleton]

/-- $\mathscr{A}^{\sup}$ is idempotent. -/
theorem isIdempotent_supFamily (X : Type*) [MeasurableSpace X] :
    (supFamily X).IsIdempotent := by
  intro D hD b hb
  rw [supFamily_op, supCondAggOp_apply]
  have himg : (NonnegBddMeasFun.const (X := X) b hb) '' D = {b} := by
    ext y
    simp only [Set.mem_image, NonnegBddMeasFun.const_apply, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ let ⟨x, hx⟩ := hD.2; ⟨x, hx, h.symm⟩⟩
  rw [himg, csSup_singleton]

/-- $\mathscr{A}^{\inf}$ is homogeneous. -/
theorem isHomogeneous_infFamily (X : Type*) [MeasurableSpace X] :
    (infFamily X).IsHomogeneous := by
  intro D hD α hα f
  rw [infFamily_op, infCondAggOp_apply, infCondAggOp_apply]
  rcases hα.eq_or_lt with rfl | hαpos
  · have himg : (f.smul 0 le_rfl) '' D = {0} := by
      ext y
      simp only [Set.mem_image, NonnegBddMeasFun.smul_apply, zero_mul, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ let ⟨x, hx⟩ := hD.2; ⟨x, hx, h.symm⟩⟩
    rw [himg, csInf_singleton, zero_mul]
  · apply le_antisymm
    · refine (div_le_iff₀' hαpos).mp ?_
      refine le_csInf (hD.2.image f) ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [div_le_iff₀' hαpos]
      exact csInf_le ((f.smul α hα).bddBelow_image D) ⟨x, hx, rfl⟩
    · refine le_csInf (hD.2.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le (f.bddBelow_image D) ⟨x, hx, rfl⟩) hα

/-- $\mathscr{A}^{\sup}$ is homogeneous. -/
theorem isHomogeneous_supFamily (X : Type*) [MeasurableSpace X] :
    (supFamily X).IsHomogeneous := by
  intro D hD α hα f
  rw [supFamily_op, supCondAggOp_apply, supCondAggOp_apply]
  rcases hα.eq_or_lt with rfl | hαpos
  · have himg : (f.smul 0 le_rfl) '' D = {0} := by
      ext y
      simp only [Set.mem_image, NonnegBddMeasFun.smul_apply, zero_mul, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ let ⟨x, hx⟩ := hD.2; ⟨x, hx, h.symm⟩⟩
    rw [himg, csSup_singleton, zero_mul]
  · apply le_antisymm
    · refine csSup_le (hD.2.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup (f.bddAbove_image D) ⟨x, hx, rfl⟩) hα
    · refine (le_div_iff₀' hαpos).mp ?_
      refine csSup_le (hD.2.image f) ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [le_div_iff₀' hαpos]
      exact le_csSup ((f.smul α hα).bddAbove_image D) ⟨x, hx, rfl⟩

/-- $\mathscr{A}^{\sup}$ is subadditive. -/
theorem isSubadditive_supFamily (X : Type*) [MeasurableSpace X] :
    (supFamily X).IsSubadditive := by
  intro D hD f g
  rw [supFamily_op, supCondAggOp_apply, supCondAggOp_apply, supCondAggOp_apply]
  refine csSup_le (hD.2.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact add_le_add (le_csSup (f.bddAbove_image D) ⟨x, hx, rfl⟩)
    (le_csSup (g.bddAbove_image D) ⟨x, hx, rfl⟩)

/-- $\mathscr{A}^{\sup}$ is convex. -/
theorem isConvex_supFamily (X : Type*) [MeasurableSpace X] :
    (supFamily X).IsConvex := by
  intro D hD lam h0 h1 f g
  calc
    (supFamily X).op D hD (NonnegBddMeasFun.convexComb lam h0.le h1.le f g)
        ≤ (supFamily X).op D hD (f.smul lam h0.le) +
          (supFamily X).op D hD (g.smul (1 - lam) (sub_nonneg.mpr h1.le)) :=
      isSubadditive_supFamily X D hD _ _
    _ = lam * (supFamily X).op D hD f + (1 - lam) * (supFamily X).op D hD g := by
      rw [isHomogeneous_supFamily X D hD lam h0.le f,
        isHomogeneous_supFamily X D hD (1 - lam) (sub_nonneg.mpr h1.le) g]

/-- Conjunctivity of an FCA $\mathscr{A}$: $\mathsf{A}(f \mid D) \le \mathsf{A}^{\inf}(f \mid D)$
for all $D \in \Sigma_0$ and $f \in \mathbf{F}$. -/
def CondAggFamily.IsConjunctive {X : Type*} [MeasurableSpace X] (𝒜 : CondAggFamily X) : Prop :=
  ∀ (D : Set X) (hD : D ∈ nonemptyMeasurableSets X) (f : NonnegBddMeasFun X),
    𝒜.op D hD f ≤ infCondAggOp D hD f

/-- Characterization of `CondAggFamily.IsConjunctive`. -/
@[simp, grind =]
theorem CondAggFamily.isConjunctive_iff {X : Type*} [MeasurableSpace X] {𝒜 : CondAggFamily X} :
    𝒜.IsConjunctive ↔
      ∀ (D : Set X) (hD : D ∈ nonemptyMeasurableSets X) (f : NonnegBddMeasFun X),
        𝒜.op D hD f ≤ infCondAggOp D hD f := Iff.rfl

/-- $\mathscr{A}^{\inf}$ is conjunctive. -/
theorem isConjunctive_infFamily (X : Type*) [MeasurableSpace X] :
    (infFamily X).IsConjunctive :=
  fun _ _ _ ↦ le_rfl

/-- On a finite nonempty set $D$, `sInf (f '' D)` equals `D.inf' _ f`. -/
theorem infFamily_eval_finset {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (D : Finset X) (hD : D.Nonempty) (f : NonnegBddMeasFun X) :
    (infFamily X).eval (D : Set X) f = D.inf' hD f := by
  have hmem : (D : Set X) ∈ nonemptyMeasurableSets X :=
    ⟨Finset.measurableSet D, Finset.coe_nonempty.mpr hD⟩
  rw [infFamily_eval_of_mem hmem]
  apply le_antisymm
  · obtain ⟨x, hx, hmin⟩ := Finset.exists_mem_eq_inf' hD f
    rw [hmin]
    exact csInf_le (f.bddBelow_image (D : Set X)) ⟨x, hx, rfl⟩
  · refine le_csInf ((Finset.coe_nonempty.mpr hD).image f) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Finset.inf'_le f hx

/-- On a finite nonempty set $D$, `sSup (f '' D)` equals `D.sup' _ f`. -/
theorem supFamily_eval_finset {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (D : Finset X) (hD : D.Nonempty) (f : NonnegBddMeasFun X) :
    (supFamily X).eval (D : Set X) f = D.sup' hD f := by
  have hmem : (D : Set X) ∈ nonemptyMeasurableSets X :=
    ⟨Finset.measurableSet D, Finset.coe_nonempty.mpr hD⟩
  rw [supFamily_eval_of_mem hmem]
  apply le_antisymm
  · refine csSup_le ((Finset.coe_nonempty.mpr hD).image f) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Finset.le_sup' f hx
  · obtain ⟨x, hx, hmax⟩ := Finset.exists_mem_eq_sup' hD f
    rw [hmax]
    exact le_csSup (f.bddAbove_image (D : Set X)) ⟨x, hx, rfl⟩

/-! ### Decomposition systems, relations, and the Choquet–Sugeno-like operator -/

/-- A *decomposition system* $\mathcal{H} \subseteq 2^{\Sigma_0} \setminus \{\emptyset\}$ is a
nonempty family of collections $\mathcal{D} \subseteq \Sigma_0$. -/
structure DecompSystem (X : Type*) [MeasurableSpace X] where
  /-- The set of collections $\mathcal{D} \subseteq \Sigma_0$. -/
  collections : Set (Set (Set X))
  /-- Nonemptiness of $\mathcal{H}$. -/
  nonempty' : collections.Nonempty
  /-- Every collection $\mathcal{D} \in \mathcal{H}$ consists of nonempty measurable sets. -/
  subset_sigma0' : ∀ ⦃𝒟 : Set (Set X)⦄, 𝒟 ∈ collections → 𝒟 ⊆ nonemptyMeasurableSets X

namespace DecompSystem

variable {X : Type*} [MeasurableSpace X]

/-- Membership of collections in a decomposition system. -/
instance instSetLike : SetLike (DecompSystem X) (Set (Set X)) where
  coe ℋ := ℋ.collections
  coe_injective ℋ₁ ℋ₂ h := by cases ℋ₁; cases ℋ₂; congr

/-- Extensionality for decomposition systems. -/
@[ext]
theorem ext {ℋ₁ ℋ₂ : DecompSystem X} (h : ∀ 𝒟, 𝒟 ∈ ℋ₁ ↔ 𝒟 ∈ ℋ₂) : ℋ₁ = ℋ₂ :=
  SetLike.ext h

/-- Every decomposition system is nonempty. -/
theorem nonempty (ℋ : DecompSystem X) : (ℋ : Set (Set (Set X))).Nonempty := ℋ.nonempty'

/-- Every set in any collection of $\mathcal{H}$ belongs to $\Sigma_0$. -/
theorem mem_sigma0 {ℋ : DecompSystem X} {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ ℋ) {D : Set X}
    (hD : D ∈ 𝒟) : D ∈ nonemptyMeasurableSets X :=
  ℋ.subset_sigma0' h𝒟 hD

end DecompSystem

/-- The singleton decomposition system $\mathcal{H}_{\text{one}} = \{\Sigma_0\}$ containing the
maximal collection. -/
def decompOne (X : Type*) [MeasurableSpace X] : DecompSystem X where
  collections := {nonemptyMeasurableSets X}
  nonempty' := ⟨nonemptyMeasurableSets X, rfl⟩
  subset_sigma0' := by rintro _ rfl; exact Set.Subset.rfl

/-- Membership in `decompOne X`. -/
@[simp, grind =]
theorem mem_decompOne_iff {X : Type*} [MeasurableSpace X] {𝒟 : Set (Set X)} :
    𝒟 ∈ decompOne X ↔ 𝒟 = nonemptyMeasurableSets X := Iff.rfl

/-- Predicate characterizing a finite measurable partition of `X`. -/
def IsFinitePartition {X : Type*} [MeasurableSpace X] (P : Set (Set X)) : Prop :=
  P.Finite ∧ P ⊆ nonemptyMeasurableSets X ∧ ⋃₀ P = Set.univ ∧
    P.PairwiseDisjoint id

/-- Characterization of `IsFinitePartition`. -/
@[simp, grind =]
theorem isFinitePartition_iff {X : Type*} [MeasurableSpace X] {P : Set (Set X)} :
    IsFinitePartition P ↔
      P.Finite ∧ P ⊆ nonemptyMeasurableSets X ∧ ⋃₀ P = Set.univ ∧ P.PairwiseDisjoint id :=
  Iff.rfl

/-- The partition decomposition system $\mathcal{H}_{\text{part}}$ of all finite measurable
partitions of a nonempty space `X`. -/
def decompPart (X : Type*) [MeasurableSpace X] [Nonempty X] : DecompSystem X where
  collections := {P : Set (Set X) | IsFinitePartition P}
  nonempty' := by
    refine ⟨{Set.univ}, Set.finite_singleton _, ?_, Set.sUnion_singleton _,
      Set.pairwiseDisjoint_singleton _ _⟩
    rintro D rfl
    exact ⟨MeasurableSet.univ, Set.univ_nonempty⟩
  subset_sigma0' _ hP := hP.2.1

/-- Membership in `decompPart X`. -/
@[simp, grind =]
theorem mem_decompPart_iff {X : Type*} [MeasurableSpace X] [Nonempty X] {P : Set (Set X)} :
    P ∈ decompPart X ↔ IsFinitePartition P := Iff.rfl

/-- Predicate characterizing a finite nonempty chain of sets in $\Sigma_0$: a finite nonempty
subset $\mathcal{D} \subseteq \Sigma_0$ totally ordered by inclusion. -/
def IsFiniteChain {X : Type*} [MeasurableSpace X] (𝒟 : Set (Set X)) : Prop :=
  𝒟.Finite ∧ 𝒟.Nonempty ∧ 𝒟 ⊆ nonemptyMeasurableSets X ∧ IsChain (· ⊆ ·) 𝒟

/-- Characterization of `IsFiniteChain`. -/
@[simp, grind =]
theorem isFiniteChain_iff {X : Type*} [MeasurableSpace X] {𝒟 : Set (Set X)} :
    IsFiniteChain 𝒟 ↔
      𝒟.Finite ∧ 𝒟.Nonempty ∧ 𝒟 ⊆ nonemptyMeasurableSets X ∧ IsChain (· ⊆ ·) 𝒟 := Iff.rfl

/-- The chain decomposition system $\mathcal{H}_{\text{chain}}$ of all finite nonempty chains of
sets from $\Sigma_0$, on a nonempty space `X`. -/
def decompChain (X : Type*) [MeasurableSpace X] [Nonempty X] : DecompSystem X where
  collections := {𝒟 : Set (Set X) | IsFiniteChain 𝒟}
  nonempty' := by
    refine ⟨{Set.univ}, Set.finite_singleton _, Set.singleton_nonempty _, ?_,
      Set.subsingleton_singleton.isChain⟩
    rintro D rfl
    exact ⟨MeasurableSet.univ, Set.univ_nonempty⟩
  subset_sigma0' _ h𝒟 := h𝒟.2.2.1

/-- Membership in `decompChain X`. -/
@[simp, grind =]
theorem mem_decompChain_iff {X : Type*} [MeasurableSpace X] [Nonempty X] {𝒟 : Set (Set X)} :
    𝒟 ∈ decompChain X ↔ IsFiniteChain 𝒟 := Iff.rfl

/-- The singleton-collection decomposition system
$\mathcal{H}_{\text{sing}} = \{\{D\} : D \in \Sigma_0\}$. -/
def decompSingleton (X : Type*) [MeasurableSpace X] [Nonempty X] : DecompSystem X where
  collections := {𝒟 : Set (Set X) | ∃ D ∈ nonemptyMeasurableSets X, 𝒟 = {D}}
  nonempty' := ⟨{Set.univ}, Set.univ, ⟨MeasurableSet.univ, Set.univ_nonempty⟩, rfl⟩
  subset_sigma0' := by
    rintro _ ⟨D, hD, rfl⟩ E rfl
    exact hD

/-- Membership in `decompSingleton X`. -/
@[simp, grind =]
theorem mem_decompSingleton_iff {X : Type*} [MeasurableSpace X] [Nonempty X] {𝒟 : Set (Set X)} :
    𝒟 ∈ decompSingleton X ↔ ∃ D ∈ nonemptyMeasurableSets X, 𝒟 = {D} := Iff.rfl

/-- A *dependence relation assignment* $\mathcal{R}$ on a decomposition system $\mathcal{H}$:
to each collection $\mathcal{D} \in \mathcal{H}$, it assigns a finite relation
$\mathcal{R}(\mathcal{D}) \subseteq (\mathcal{D} \cup \{\emptyset\})^2$. -/
structure RelationFamily {X : Type*} [MeasurableSpace X] (ℋ : DecompSystem X) where
  /-- The finite relation $\mathcal{R}(\mathcal{D})$ attached to each collection $\mathcal{D}$. -/
  rel : Set (Set X) → Finset (Set X × Set X)
  /-- Every pair $(C, D) \in \mathcal{R}(\mathcal{D})$ lies in
  $(\mathcal{D} \cup \{\emptyset\}) \times (\mathcal{D} \cup \{\emptyset\})$. -/
  mem_domain' : ∀ ⦃𝒟 : Set (Set X)⦄, 𝒟 ∈ ℋ →
    ∀ ⦃p : Set X × Set X⦄, p ∈ rel 𝒟 →
      (p.1 ∈ 𝒟 ∨ p.1 = ∅) ∧ (p.2 ∈ 𝒟 ∨ p.2 = ∅)

namespace RelationFamily

variable {X : Type*} [MeasurableSpace X] {ℋ : DecompSystem X}

/-- Pairs in `ℛ.rel 𝒟` belong to `(𝒟 ∪ {∅}) × (𝒟 ∪ {∅})`. -/
theorem mem_domain (ℛ : RelationFamily ℋ) {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ ℋ)
    {C D : Set X} (hp : (C, D) ∈ ℛ.rel 𝒟) :
    (C ∈ 𝒟 ∨ C = ∅) ∧ (D ∈ 𝒟 ∨ D = ∅) :=
  ℛ.mem_domain' h𝒟 hp

/-- The diagonal relation $\mathcal{R}(\mathcal{D}) = \{(D, D) : D \in \mathcal{D}\}$ on a
decomposition system of finite collections. -/
noncomputable def diagonal (ℋ : DecompSystem X)
    (hfin : ∀ ⦃𝒟 : Set (Set X)⦄, 𝒟 ∈ ℋ → 𝒟.Finite) : RelationFamily ℋ where
  rel 𝒟 := by
    classical
    exact if h : 𝒟 ∈ ℋ then (hfin h).toFinset.image (fun D ↦ (D, D)) else ∅
  mem_domain' 𝒟 h𝒟 p hp := by
    classical
    simp only [h𝒟, ↓reduceDIte, Finset.mem_image, Finite.mem_toFinset] at hp
    obtain ⟨D, hD, rfl⟩ := hp
    exact ⟨Or.inl hD, Or.inl hD⟩

/-- Evaluation of `RelationFamily.diagonal` on $\mathcal{D} \in \mathcal{H}$. -/
theorem diagonal_rel_eq (ℋ : DecompSystem X) (hfin : ∀ ⦃𝒟 : Set (Set X)⦄, 𝒟 ∈ ℋ → 𝒟.Finite)
    {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ ℋ) :
    (diagonal ℋ hfin).rel 𝒟 = (hfin h𝒟).toFinset.image (fun D ↦ (D, D)) := by
  classical
  simp [diagonal, h𝒟]

end RelationFamily

/-- The sum attached to a single collection $\mathcal{D} \in \mathcal{H}$ in the
Choquet–Sugeno-like operator:
$\sum_{(C, D) \in \mathcal{R}(\mathcal{D})}
\mathrm{L}(\mathsf{A}(f \mid C), \widehat{\mathsf{A}}(f \mid D), \mu(C), \widehat{\mu}(D))$. -/
noncomputable def choquetSugenoTerm {X : Type*} [MeasurableSpace X]
    {ℋ : DecompSystem X} (ℛ : RelationFamily ℋ) (L : ℝ → ℝ → ℝ → ℝ → ℝ)
    (𝒜 𝒜hat : CondAggFamily X) (μ : MonotoneMeasure X) (μhat : SignedSetFun X)
    (f : NonnegBddMeasFun X) (𝒟 : Set (Set X)) : ℝ :=
  ∑ p ∈ ℛ.rel 𝒟, L (𝒜.eval p.1 f) (𝒜hat.eval p.2 f) (μ p.1) (μhat p.2)

/-- Definitional unfolding of `choquetSugenoTerm`. -/
theorem choquetSugenoTerm_def {X : Type*} [MeasurableSpace X]
    {ℋ : DecompSystem X} (ℛ : RelationFamily ℋ) (L : ℝ → ℝ → ℝ → ℝ → ℝ)
    (𝒜 𝒜hat : CondAggFamily X) (μ : MonotoneMeasure X) (μhat : SignedSetFun X)
    (f : NonnegBddMeasFun X) (𝒟 : Set (Set X)) :
    choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat f 𝒟 =
      ∑ p ∈ ℛ.rel 𝒟, L (𝒜.eval p.1 f) (𝒜hat.eval p.2 f) (μ p.1) (μhat p.2) := rfl

/-- The *Choquet–Sugeno-like operator*:
$$\mathrm{CS}^{\mathrm{L}}_{\mathcal{H},\mathscr{A},\widehat{\mathscr{A}}}(f,\mu,\widehat{\mu})
= \sup_{\mathcal{D} \in \mathcal{H}} \sum_{(C, D) \in \mathcal{R}(\mathcal{D})}
\mathrm{L}\bigl(\mathsf{A}(f \mid C), \widehat{\mathsf{A}}(f \mid D),
\mu(C), \widehat{\mu}(D)\bigr).$$ -/
noncomputable def choquetSugenoOp {X : Type*} [MeasurableSpace X]
    (ℋ : DecompSystem X) (ℛ : RelationFamily ℋ) (L : ℝ → ℝ → ℝ → ℝ → ℝ)
    (𝒜 𝒜hat : CondAggFamily X) (μ : MonotoneMeasure X) (μhat : SignedSetFun X)
    (f : NonnegBddMeasFun X) : ℝ :=
  sSup ((choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat f) '' (ℋ : Set (Set (Set X))))

/-- Definitional unfolding of `choquetSugenoOp`. -/
theorem choquetSugenoOp_def {X : Type*} [MeasurableSpace X]
    (ℋ : DecompSystem X) (ℛ : RelationFamily ℋ) (L : ℝ → ℝ → ℝ → ℝ → ℝ)
    (𝒜 𝒜hat : CondAggFamily X) (μ : MonotoneMeasure X) (μhat : SignedSetFun X)
    (f : NonnegBddMeasFun X) :
    choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat f =
      sSup ((choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat f) '' (ℋ : Set (Set (Set X)))) := rfl

/-- When the collection sums are bounded above, every collection sum is bounded by
`choquetSugenoOp`. -/
theorem choquetSugenoTerm_le_choquetSugenoOp {X : Type*} [MeasurableSpace X]
    {ℋ : DecompSystem X} {ℛ : RelationFamily ℋ} {L : ℝ → ℝ → ℝ → ℝ → ℝ}
    {𝒜 𝒜hat : CondAggFamily X} {μ : MonotoneMeasure X} {μhat : SignedSetFun X}
    {f : NonnegBddMeasFun X}
    (hbdd : BddAbove ((choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat f) '' (ℋ : Set (Set (Set X)))))
    {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ ℋ) :
    choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat f 𝒟 ≤ choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat f :=
  le_csSup hbdd ⟨𝒟, h𝒟, rfl⟩

/-- Upper bound for `choquetSugenoOp` from a uniform upper bound on collection sums. -/
theorem choquetSugenoOp_le {X : Type*} [MeasurableSpace X]
    {ℋ : DecompSystem X} {ℛ : RelationFamily ℋ} {L : ℝ → ℝ → ℝ → ℝ → ℝ}
    {𝒜 𝒜hat : CondAggFamily X} {μ : MonotoneMeasure X} {μhat : SignedSetFun X}
    {f : NonnegBddMeasFun X} {c : ℝ}
    (hc : ∀ 𝒟 ∈ ℋ, choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat f 𝒟 ≤ c) :
    choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat f ≤ c := by
  refine csSup_le (ℋ.nonempty.image _) ?_
  rintro _ ⟨𝒟, h𝒟, rfl⟩
  exact hc 𝒟 h𝒟

/-- Four-part decomposition of `choquetSugenoTerm` splitting pairs $(C, D)$ in
$\mathcal{R}(\mathcal{D})$ according to whether $C$ and $D$ are empty or nonempty. -/
theorem choquetSugenoTerm_eq_four_sums {X : Type*} [MeasurableSpace X]
    {ℋ : DecompSystem X} (ℛ : RelationFamily ℋ) (L : ℝ → ℝ → ℝ → ℝ → ℝ)
    (𝒜 𝒜hat : CondAggFamily X) (μ : MonotoneMeasure X) (μhat : SignedSetFun X)
    (f : NonnegBddMeasFun X) (𝒟 : Set (Set X)) :
    choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat f 𝒟 =
      (∑ p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 ≠ ∅ ∧ p.2 ≠ ∅),
          L (𝒜.eval p.1 f) (𝒜hat.eval p.2 f) (μ p.1) (μhat p.2)) +
      (∑ p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 ≠ ∅ ∧ p.2 = ∅),
          L (𝒜.eval p.1 f) 0 (μ p.1) 0) +
      (∑ p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 = ∅ ∧ p.2 ≠ ∅),
          L 0 (𝒜hat.eval p.2 f) 0 (μhat p.2)) +
      (∑ _p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 = ∅ ∧ p.2 = ∅),
          L 0 0 0 0) := by
  classical
  let g : Set X × Set X → ℝ :=
    fun p ↦ L (𝒜.eval p.1 f) (𝒜hat.eval p.2 f) (μ p.1) (μhat p.2)
  change ∑ p ∈ ℛ.rel 𝒟, g p = _
  rw [← Finset.sum_filter_add_sum_filter_not (ℛ.rel 𝒟) (fun p ↦ p.1 ≠ ∅)]
  rw [← Finset.sum_filter_add_sum_filter_not ((ℛ.rel 𝒟).filter (fun p ↦ p.1 ≠ ∅))
      (fun p ↦ p.2 ≠ ∅)]
  rw [← Finset.sum_filter_add_sum_filter_not ((ℛ.rel 𝒟).filter (fun p ↦ ¬p.1 ≠ ∅))
      (fun p ↦ p.2 ≠ ∅)]
  simp only [Finset.filter_filter, not_not]
  have h2 : ∑ p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 ≠ ∅ ∧ p.2 = ∅), g p =
      ∑ p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 ≠ ∅ ∧ p.2 = ∅), L (𝒜.eval p.1 f) 0 (μ p.1) 0 := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_filter] at hp
    simp only [g, hp.2.2, CondAggFamily.eval_empty, SignedSetFun.map_empty]
  have h3 : ∑ p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 = ∅ ∧ p.2 ≠ ∅), g p =
      ∑ p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 = ∅ ∧ p.2 ≠ ∅), L 0 (𝒜hat.eval p.2 f) 0 (μhat p.2) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_filter] at hp
    simp only [g, hp.2.1, CondAggFamily.eval_empty, MonotoneMeasure.map_empty]
  have h4 : ∑ p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 = ∅ ∧ p.2 = ∅), g p =
      ∑ _p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 = ∅ ∧ p.2 = ∅), L 0 0 0 0 := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_filter] at hp
    simp only [g, hp.2.1, hp.2.2, CondAggFamily.eval_empty, MonotoneMeasure.map_empty,
      SignedSetFun.map_empty]
  rw [h2, h3, h4]
  ring

/-- Four-part decomposition of `choquetSugenoOp` along empty and nonempty pair slots. -/
theorem choquetSugenoOp_eq_sSup_four_sums {X : Type*} [MeasurableSpace X]
    (ℋ : DecompSystem X) (ℛ : RelationFamily ℋ) (L : ℝ → ℝ → ℝ → ℝ → ℝ)
    (𝒜 𝒜hat : CondAggFamily X) (μ : MonotoneMeasure X) (μhat : SignedSetFun X)
    (f : NonnegBddMeasFun X) :
    choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat f =
      sSup ((fun 𝒟 ↦
        (∑ p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 ≠ ∅ ∧ p.2 ≠ ∅),
            L (𝒜.eval p.1 f) (𝒜hat.eval p.2 f) (μ p.1) (μhat p.2)) +
        (∑ p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 ≠ ∅ ∧ p.2 = ∅),
            L (𝒜.eval p.1 f) 0 (μ p.1) 0) +
        (∑ p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 = ∅ ∧ p.2 ≠ ∅),
            L 0 (𝒜hat.eval p.2 f) 0 (μhat p.2)) +
        (∑ _p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 = ∅ ∧ p.2 = ∅),
            L 0 0 0 0)) '' (ℋ : Set (Set (Set X)))) := by
  classical
  rw [choquetSugenoOp_def]
  congr 1
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨𝒟, h𝒟, rfl⟩
    exact ⟨𝒟, h𝒟, (choquetSugenoTerm_eq_four_sums ℛ L 𝒜 𝒜hat μ μhat f 𝒟).symm⟩
  · rintro ⟨𝒟, h𝒟, rfl⟩
    exact ⟨𝒟, h𝒟, choquetSugenoTerm_eq_four_sums ℛ L 𝒜 𝒜hat μ μhat f 𝒟⟩

end Papers.arxiv_2102_00064
