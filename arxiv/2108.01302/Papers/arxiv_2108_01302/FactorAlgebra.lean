/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Bohr Neighborhoods in
   Generalized Difference Sets", arXiv:2108.01302, https://arxiv.org/abs/2108.01302, DOI:
   https://doi.org/10.37236/10622. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Dynamics.Ergodic.Function

/-!
# Invariant Subspaces, Ergodic Components, and Factor Systems from Invariant $\sigma$-Algebras

Formalization of the measure-preserving action machinery, finite-index ergodic component bounds,
finite-component orthogonal projection formulas, and factor constructions from invariant
sub-$\sigma$-algebras in Griesmer, *Bohr neighborhoods in generalized difference sets*
(`arXiv:2108.01302`, `BohrNhoodsGeneralDiffs.tex`, Section 3).

## Main declarations

- **Unitary and Koopman invariant subspaces**:
  `unitaryInvariantSubspace`, `unitaryInvariantSubspace_def`,
  `mem_unitaryInvariantSubspace_iff`,
  `isClosed_unitaryInvariantSubspace`,
  `instHasOrthogonalProjectionUnitaryInvariantSubspace`,
  `unitaryInvariantProjection`, `unitaryInvariantProjection_def`,
  `unitaryInvariantProjection_mem`,
  `unitaryInvariantProjection_eq_self_iff`,
  `koopmanUnitary`, `koopmanUnitary_apply`,
  `koopmanUnitary_symm_apply`, `koopmanUnitary_apply_coeFn`,
  `actionInvariantSubspace`, `actionInvariantSubspace_def`,
  `mem_actionInvariantSubspace_iff`, `actionInvariantProjection`,
  `actionInvariantProjection_def`, `actionInvariantProjection_mem`,
  `actionInvariantProjection_eq_self_iff`,
  `HasFinitelyManyErgodicComponents`,
  `hasFinitelyManyErgodicComponents_def`,
  `hasFinitelyManyErgodicComponents_iff`.
- **Finite-index subgroups and finite-component projection**:
  `indicatorLpTwo`, `indicatorLpTwo_def`,
  `indicatorLpTwo_eq_indicatorConstLp`, `indicatorLpTwo_coeFn`,
  `hasFinitelyManyErgodicComponents_of_finiteIndex`,
  `finrank_actionInvariantSubspace_le_index`,
  `exists_invariant_partition_projection_eq`.
- **Factor maps and invariant sub-$\sigma$-algebra factors**:
  `IsFactorMap`, `isFactorMap_def`, `isFactorMap_iff`,
  `FactorCounterexamples.instAddActionPUnitBool`,
  `FactorCounterexamples.instMeasurableConstVAddPUnitBool`,
  `FactorCounterexamples.instErgodicVAddPUnitDiracTrue`,
  `bot_le_and_preimage_vadd_bot_bool`,
  `not_exists_factor_iff_of_incomplete_sigmaAlgebra`,
  `exists_factor_ae_eq_subSigmaAlgebra`,
  `exists_factor_measurableSet_iff_of_nullComplete`,
  `exists_factor_measurableSet_iff_of_measure_eq_zero`.

## Source correspondence

Corresponds to `BohrNhoodsGeneralDiffs.tex`:

- `\label{sec:MeasurePreserving}` (lines 346–356):
  `unitaryInvariantSubspace`, `unitaryInvariantProjection`,
  `koopmanUnitary`, `actionInvariantSubspace`,
  `actionInvariantProjection`, `HasFinitelyManyErgodicComponents`.
- `\label{lem:FinIndexFinComponents}` (Lemma 3.1, lines 357–364):
  `hasFinitelyManyErgodicComponents_of_finiteIndex`,
  `finrank_actionInvariantSubspace_le_index`.
- `\label{obs:PIfinite}` (Observation 3.4, lines 386–390):
  `indicatorLpTwo`, `exists_invariant_partition_projection_eq`.
- `\label{thm:FactorFromAlgebra}` (Section 3.4, lines 473–483):
  `IsFactorMap`, `bot_le_and_preimage_vadd_bot_bool`,
  `not_exists_factor_iff_of_incomplete_sigmaAlgebra`,
  `exists_factor_ae_eq_subSigmaAlgebra`,
  `exists_factor_measurableSet_iff_of_nullComplete`,
  `exists_factor_measurableSet_iff_of_measure_eq_zero`.

## Formalization notes

- `\label{thm:FactorFromAlgebra}` (`BohrNhoodsGeneralDiffs.tex`, lines 481–482):
  The first sentence asserts that for every ergodic $G$-system $(X, \mu, T)$ and every
  $T$-invariant $\sigma$-algebra $\mathcal{A}$ of $\mu$-measurable sets, there exists a factor
  $(Y, \nu, S)$ with factor map $\pi : X \to Y$ such that $A \in \mathcal{A}$ holds if and only if
  there exists a $\nu$-measurable $B \subseteq Y$ with $\mu(A \triangle \pi^{-1}(B)) = 0$.
  Taken literally without requiring $\mathcal{A}$ to contain all $\mu$-null measurable sets, the
  reverse implication fails: on $X = \mathrm{Bool}$ with the discrete $\sigma$-algebra $\top$,
  $\mu = \delta_{\mathrm{true}}$, trivial group $G = \mathrm{PUnit}$, and invariant
  sub-$\sigma$-algebra $\mathcal{A} = \perp = \{\emptyset, X\}$, the $\mu$-null measurable set
  $A = \{\mathrm{false}\}$ satisfies $\mu(A \triangle \pi^{-1}(\emptyset)) = 0$ for every map
  $\pi : \mathrm{Bool} \to Y$, yet $A \notin \mathcal{A}$.
  We formalize this counterexample in
  `not_exists_factor_iff_of_incomplete_sigmaAlgebra` (with hypothesis witnesses in
  `FactorCounterexamples.instErgodicVAddPUnitDiracTrue` and
  `bot_le_and_preimage_vadd_bot_bool`), prove the second sentence of
  `\label{thm:FactorFromAlgebra}` (agreement of $\mathcal{A}$ and $\{\pi^{-1}(B)\}$ up to
  $\mu$-null sets) unconditionally in `exists_factor_ae_eq_subSigmaAlgebra`, and
  prove the sharp null-complete characterization in
  `exists_factor_measurableSet_iff_of_nullComplete` and
  `exists_factor_measurableSet_iff_of_measure_eq_zero`.
-/

public section

universe u

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Pointwise symmDiff

namespace Papers.arxiv_2108_01302

/-! ### 1. Unitary and Koopman Invariant Subspaces -/

section UnitaryInvariant

variable {G ℋ : Type*} [AddCommGroup G] [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- Subspace of vectors in a complex inner product space `ℋ` fixed by every operator in a unitary
representation `U : Multiplicative G →* (ℋ ≃ₗᵢ[ℂ] ℋ)`. -/
def unitaryInvariantSubspace (U : Multiplicative G →* (ℋ ≃ₗᵢ[ℂ] ℋ)) : Submodule ℂ ℋ where
  carrier := {v : ℋ | ∀ g : G, U (Multiplicative.ofAdd g) v = v}
  add_mem' ha hb g := by simp [map_add, ha g, hb g]
  zero_mem' g := map_zero _
  smul_mem' c x hx g := by simp [hx g]

/-- Definitional unfolding of `unitaryInvariantSubspace`. -/
theorem unitaryInvariantSubspace_def (U : Multiplicative G →* (ℋ ≃ₗᵢ[ℂ] ℋ)) :
    (unitaryInvariantSubspace U : Set ℋ) =
      {v : ℋ | ∀ g : G, U (Multiplicative.ofAdd g) v = v} := by rfl

@[simp, grind =]
theorem mem_unitaryInvariantSubspace_iff {U : Multiplicative G →* (ℋ ≃ₗᵢ[ℂ] ℋ)} {v : ℋ} :
    v ∈ unitaryInvariantSubspace U ↔ ∀ g : G, U (Multiplicative.ofAdd g) v = v := by rfl

/-- The invariant subspace `unitaryInvariantSubspace U` is norm-closed in `ℋ`. -/
theorem isClosed_unitaryInvariantSubspace (U : Multiplicative G →* (ℋ ≃ₗᵢ[ℂ] ℋ)) :
    IsClosed (unitaryInvariantSubspace U : Set ℋ) := by
  have heq : (unitaryInvariantSubspace U : Set ℋ) =
      ⋂ g : G, {v : ℋ | U (Multiplicative.ofAdd g) v = v} := by ext v; simp
  rw [heq]
  exact isClosed_iInter fun g ↦ isClosed_eq (U (Multiplicative.ofAdd g)).continuous continuous_id

section CompleteSpace

variable [CompleteSpace ℋ]

/-- The closed invariant subspace `unitaryInvariantSubspace U` admits an orthogonal
projection in a complete complex inner product space `ℋ`. -/
instance instHasOrthogonalProjectionUnitaryInvariantSubspace
    (U : Multiplicative G →* (ℋ ≃ₗᵢ[ℂ] ℋ)) :
    (unitaryInvariantSubspace U).HasOrthogonalProjection := by
  have : CompleteSpace (unitaryInvariantSubspace U) :=
    (isClosed_unitaryInvariantSubspace U).completeSpace_coe
  infer_instance

/-- Orthogonal projection of a Hilbert space `ℋ` onto `unitaryInvariantSubspace U`. -/
noncomputable def unitaryInvariantProjection (U : Multiplicative G →* (ℋ ≃ₗᵢ[ℂ] ℋ)) :
    ℋ →L[ℂ] ℋ :=
  (unitaryInvariantSubspace U).starProjection

/-- Definitional unfolding of `unitaryInvariantProjection`. -/
theorem unitaryInvariantProjection_def (U : Multiplicative G →* (ℋ ≃ₗᵢ[ℂ] ℋ)) :
    unitaryInvariantProjection U = (unitaryInvariantSubspace U).starProjection := by rfl

/-- `unitaryInvariantProjection U v` belongs to `unitaryInvariantSubspace U`. -/
theorem unitaryInvariantProjection_mem (U : Multiplicative G →* (ℋ ≃ₗᵢ[ℂ] ℋ)) (v : ℋ) :
    unitaryInvariantProjection U v ∈ unitaryInvariantSubspace U := by
  rw [unitaryInvariantProjection_def]
  exact Submodule.starProjection_apply_mem _ v

@[simp]
theorem unitaryInvariantProjection_eq_self_iff (U : Multiplicative G →* (ℋ ≃ₗᵢ[ℂ] ℋ)) {v : ℋ} :
    unitaryInvariantProjection U v = v ↔ v ∈ unitaryInvariantSubspace U := by
  rw [unitaryInvariantProjection_def]
  exact Submodule.starProjection_eq_self_iff

end CompleteSpace

end UnitaryInvariant

section Koopman

private lemma compMeasurePreserving_vadd_comp {G X : Type*} [AddGroup G] [MeasurableSpace X]
    (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    (g₁ g₂ : G) (f : Lp ℂ 2 μ) :
    Lp.compMeasurePreserving (g₁ +ᵥ ·) (measurePreserving_vadd g₁ μ)
      (Lp.compMeasurePreserving (g₂ +ᵥ ·) (measurePreserving_vadd g₂ μ) f) =
      Lp.compMeasurePreserving ((g₂ + g₁) +ᵥ ·) (measurePreserving_vadd (g₂ + g₁) μ) f := by
  apply Lp.ext
  have h0 := Lp.coeFn_compMeasurePreserving f (measurePreserving_vadd (g₂ + g₁) μ)
  have h1 := Lp.coeFn_compMeasurePreserving
    (Lp.compMeasurePreserving (g₂ +ᵥ ·) (measurePreserving_vadd g₂ μ) f)
    (measurePreserving_vadd g₁ μ)
  have h2 := (measurePreserving_vadd g₁ μ).quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving f (measurePreserving_vadd g₂ μ))
  filter_upwards [h0, h1, h2] with x hx0 hx1 hx2
  rw [hx0, hx1]
  dsimp only [Function.comp_apply] at hx2 ⊢
  rw [hx2, ← add_vadd]

private lemma compMeasurePreserving_zero_vadd {G X : Type*} [AddGroup G] [MeasurableSpace X]
    (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    (f : Lp ℂ 2 μ) :
    Lp.compMeasurePreserving ((0 : G) +ᵥ ·) (measurePreserving_vadd 0 μ) f = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving f (measurePreserving_vadd (0 : G) μ)] with x hx
  rw [hx, Function.comp_apply, zero_vadd]

/-- Single-element Koopman linear isometric equivalence `f ↦ f ∘ (g +ᵥ ·)` on `Lp ℂ 2 μ` with
explicit inverse `f ↦ f ∘ ((-g) +ᵥ ·)`. -/
private noncomputable def koopmanEquiv {G X : Type*} [AddGroup G] [MeasurableSpace X]
    (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    (g : G) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofLinearIsometry
    (Lp.compMeasurePreservingₗᵢ ℂ (g +ᵥ ·) (measurePreserving_vadd g μ))
    (Lp.compMeasurePreservingₗᵢ ℂ ((-g) +ᵥ ·) (measurePreserving_vadd (-g) μ)).toLinearMap
    (LinearMap.ext fun f ↦ by
      change Lp.compMeasurePreserving (g +ᵥ ·) (measurePreserving_vadd g μ)
        (Lp.compMeasurePreserving ((-g) +ᵥ ·) (measurePreserving_vadd (-g) μ) f) = f
      rw [compMeasurePreserving_vadd_comp, neg_add_cancel, compMeasurePreserving_zero_vadd])
    (LinearMap.ext fun f ↦ by
      change Lp.compMeasurePreserving ((-g) +ᵥ ·) (measurePreserving_vadd (-g) μ)
        (Lp.compMeasurePreserving (g +ᵥ ·) (measurePreserving_vadd g μ) f) = f
      rw [compMeasurePreserving_vadd_comp, add_neg_cancel, compMeasurePreserving_zero_vadd])

/-- Unitary Koopman representation `g ↦ (f ↦ f ∘ (g +ᵥ ·))` of an additive commutative group `G`
acting measure-preservingly on `(X, μ)`. -/
noncomputable def koopmanUnitary (G X : Type*) [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] :
    Multiplicative G →* (Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) where
  toFun u := koopmanEquiv μ (Multiplicative.toAdd u)
  map_one' := LinearIsometryEquiv.ext (compMeasurePreserving_zero_vadd μ)
  map_mul' u₁ u₂ := LinearIsometryEquiv.ext fun f ↦ by
    let g₁ : G := Multiplicative.toAdd u₁
    let g₂ : G := Multiplicative.toAdd u₂
    change Lp.compMeasurePreserving ((g₁ + g₂) +ᵥ ·) (measurePreserving_vadd (g₁ + g₂) μ) f =
      Lp.compMeasurePreserving (g₁ +ᵥ ·) (measurePreserving_vadd g₁ μ)
        (Lp.compMeasurePreserving (g₂ +ᵥ ·) (measurePreserving_vadd g₂ μ) f)
    rw [compMeasurePreserving_vadd_comp, add_comm g₂ g₁]

section KoopmanAPI

variable {G X : Type*} [AddCommGroup G] [MeasurableSpace X] (μ : Measure X)
  [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]

@[simp, grind =]
theorem koopmanUnitary_apply (g : G) (f : Lp ℂ 2 μ) :
    koopmanUnitary G X μ (Multiplicative.ofAdd g) f =
      Lp.compMeasurePreserving (g +ᵥ ·) (measurePreserving_vadd g μ) f := by rfl

@[simp, grind =]
theorem koopmanUnitary_symm_apply (g : G) (f : Lp ℂ 2 μ) :
    (koopmanUnitary G X μ (Multiplicative.ofAdd g)).symm f =
      Lp.compMeasurePreserving ((-g) +ᵥ ·) (measurePreserving_vadd (-g) μ) f := by rfl

/-- Almost-everywhere evaluation of `koopmanUnitary` as precomposition by `(g +ᵥ ·)`.
-/
theorem koopmanUnitary_apply_coeFn (g : G) (f : Lp ℂ 2 μ) :
    (koopmanUnitary G X μ (Multiplicative.ofAdd g) f : X → ℂ) =ᵐ[μ]
      fun x ↦ (f : X → ℂ) (g +ᵥ x) := by
  rw [koopmanUnitary_apply]
  exact Lp.coeFn_compMeasurePreserving f (measurePreserving_vadd g μ)

end KoopmanAPI

/-- Closed subspace of `Lp ℂ 2 μ` consisting of `G`-invariant `L²` functions under a
measure-preserving additive action of `G` on `(X, μ)`. -/
noncomputable def actionInvariantSubspace (G X : Type*) [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] :
    Submodule ℂ (Lp ℂ 2 μ) :=
  unitaryInvariantSubspace (koopmanUnitary G X μ)

/-- Definitional unfolding of `actionInvariantSubspace`. -/
theorem actionInvariantSubspace_def (G X : Type*) [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] :
    actionInvariantSubspace G X μ = unitaryInvariantSubspace (koopmanUnitary G X μ) := by rfl

@[simp, grind =]
theorem mem_actionInvariantSubspace_iff {G X : Type*} [AddCommGroup G] [MeasurableSpace X]
    {μ : Measure X} [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    {f : Lp ℂ 2 μ} :
    f ∈ actionInvariantSubspace G X μ ↔
      ∀ g : G, koopmanUnitary G X μ (Multiplicative.ofAdd g) f = f := by
  rw [actionInvariantSubspace_def, mem_unitaryInvariantSubspace_iff]

/-- Orthogonal projection `Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ` onto `actionInvariantSubspace`.
-/
noncomputable def actionInvariantProjection (G X : Type*) [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  unitaryInvariantProjection (koopmanUnitary G X μ)

/-- Definitional unfolding of `actionInvariantProjection`. -/
theorem actionInvariantProjection_def (G X : Type*) [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] :
    actionInvariantProjection G X μ = unitaryInvariantProjection (koopmanUnitary G X μ) := by rfl

/-- `actionInvariantProjection G X μ f` belongs to `actionInvariantSubspace G X μ`. -/
theorem actionInvariantProjection_mem {G X : Type*} [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    (f : Lp ℂ 2 μ) :
    actionInvariantProjection G X μ f ∈ actionInvariantSubspace G X μ := by
  rw [actionInvariantProjection_def, actionInvariantSubspace_def]
  exact unitaryInvariantProjection_mem (koopmanUnitary G X μ) f

@[simp]
theorem actionInvariantProjection_eq_self_iff {G X : Type*} [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    {f : Lp ℂ 2 μ} :
    actionInvariantProjection G X μ f = f ↔ f ∈ actionInvariantSubspace G X μ := by
  rw [actionInvariantProjection_def, actionInvariantSubspace_def]
  exact unitaryInvariantProjection_eq_self_iff (koopmanUnitary G X μ)

/-- A measure-preserving `G`-action on `(X, μ)` has *finitely many ergodic components* when the
invariant `L²` subspace `actionInvariantSubspace G X μ` is finite-dimensional over
`ℂ`. -/
def HasFinitelyManyErgodicComponents (G X : Type*) [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] :
    Prop :=
  FiniteDimensional ℂ (actionInvariantSubspace G X μ)

/-- Definitional unfolding of `HasFinitelyManyErgodicComponents`. -/
theorem hasFinitelyManyErgodicComponents_def (G X : Type*) [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] :
    HasFinitelyManyErgodicComponents G X μ =
      FiniteDimensional ℂ (actionInvariantSubspace G X μ) := by rfl

@[simp, grind =]
theorem hasFinitelyManyErgodicComponents_iff {G X : Type*} [AddCommGroup G] [MeasurableSpace X]
    {μ : Measure X} [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] :
    HasFinitelyManyErgodicComponents G X μ ↔
      FiniteDimensional ℂ (actionInvariantSubspace G X μ) := by rfl

end Koopman

/-! ### 2. Finite-Index Subgroups and Finite-Component Orthogonal Projections -/

section IndicatorLpTwo

/-- Indicator function `1_s` of a measurable set `s` on a finite measure space as an element of
`Lp ℂ 2 μ`. -/
noncomputable def indicatorLpTwo {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (s : Set X) (hs : MeasurableSet s) : Lp ℂ 2 μ :=
  (memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top μ s))).toLp
    (s.indicator 1)

/-- Definitional unfolding of `indicatorLpTwo`. -/
theorem indicatorLpTwo_def {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (s : Set X) (hs : MeasurableSet s) :
    indicatorLpTwo μ s hs =
      (memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top μ s))).toLp
        (s.indicator 1) := by rfl

/-- Agreement of `indicatorLpTwo` with `indicatorConstLp`. -/
theorem indicatorLpTwo_eq_indicatorConstLp {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (s : Set X) (hs : MeasurableSet s) :
    indicatorLpTwo μ s hs = indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ) := by rfl

/-- Almost-everywhere evaluation of `indicatorLpTwo` as `s.indicator 1`. -/
theorem indicatorLpTwo_coeFn {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (s : Set X) (hs : MeasurableSet s) :
    (indicatorLpTwo μ s hs : X → ℂ) =ᵐ[μ] s.indicator 1 := by
  rw [indicatorLpTwo_def]
  exact (memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℂ)
    (Or.inr (measure_ne_top μ s))).coeFn_toLp

end IndicatorLpTwo

section InvariantPartition

private def IsAEInvMeasurableSet (G : Type*) {X : Type*} [VAdd G X] [MeasurableSpace X]
    (μ : Measure X) (s : Set X) : Prop :=
  MeasurableSet s ∧ ∀ g : G, μ (s ∆ (g +ᵥ s)) = 0

private lemma mem_vadd_set_iff {G X : Type*} [AddGroup G] [AddAction G X] (g : G) (s : Set X)
    (x : X) : x ∈ g +ᵥ s ↔ (-g) +ᵥ x ∈ s := by
  refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ ⟨(-g) +ᵥ x, hx, ?_⟩⟩
  · subst hxy; simpa [← add_vadd] using hy
  · dsimp only; rw [← add_vadd, add_neg_cancel, zero_vadd]

private lemma vadd_set_eq_preimage_neg {G X : Type*} [AddGroup G] [AddAction G X] (g : G)
    (s : Set X) : g +ᵥ s = ((-g) +ᵥ ·) ⁻¹' s := by
  ext x; simp [mem_vadd_set_iff]

private lemma isAEInvMeasurableSet_univ {G X : Type*} [AddGroup G] [MeasurableSpace X]
    (μ : Measure X) [AddAction G X] : IsAEInvMeasurableSet G μ Set.univ := by
  refine ⟨MeasurableSet.univ, fun g ↦ ?_⟩
  rw [vadd_set_eq_preimage_neg, preimage_univ, symmDiff_self]
  simp

private lemma IsAEInvMeasurableSet.compl {G X : Type*} [AddGroup G] [MeasurableSpace X]
    {μ : Measure X} [AddAction G X] {s : Set X} (hs : IsAEInvMeasurableSet G μ s) :
    IsAEInvMeasurableSet G μ sᶜ := by
  refine ⟨hs.1.compl, fun g ↦ ?_⟩
  rw [vadd_set_eq_preimage_neg, preimage_compl, ← vadd_set_eq_preimage_neg, compl_symmDiff_compl]
  exact hs.2 g

private lemma IsAEInvMeasurableSet.inter {G X : Type*} [AddGroup G] [MeasurableSpace X]
    {μ : Measure X} [AddAction G X] {s t : Set X} (hs : IsAEInvMeasurableSet G μ s)
    (ht : IsAEInvMeasurableSet G μ t) : IsAEInvMeasurableSet G μ (s ∩ t) := by
  refine ⟨hs.1.inter ht.1, fun g ↦ ?_⟩
  rw [vadd_set_eq_preimage_neg, preimage_inter, ← vadd_set_eq_preimage_neg,
    ← vadd_set_eq_preimage_neg]
  refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null (hs.2 g) (ht.2 g))
  simp only [mem_symmDiff, mem_inter_iff, mem_union] at hx ⊢
  tauto

private lemma IsAEInvMeasurableSet.diff {G X : Type*} [AddGroup G] [MeasurableSpace X]
    {μ : Measure X} [AddAction G X] {s t : Set X} (hs : IsAEInvMeasurableSet G μ s)
    (ht : IsAEInvMeasurableSet G μ t) : IsAEInvMeasurableSet G μ (s \ t) := by
  rw [Set.sdiff_eq]
  exact hs.inter ht.compl

private lemma indicatorLpTwo_mem_actionInvariantSubspace {G X : Type*} [AddCommGroup G]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] {s : Set X}
    (hs : IsAEInvMeasurableSet G μ s) :
    indicatorLpTwo μ s hs.1 ∈ actionInvariantSubspace G X μ := by
  rw [mem_actionInvariantSubspace_iff]
  intro g
  apply Lp.ext
  have h1 := koopmanUnitary_apply_coeFn μ g (indicatorLpTwo μ s hs.1)
  have h2 := (measurePreserving_vadd g μ).quasiMeasurePreserving.ae_eq_comp
    (indicatorLpTwo_coeFn μ s hs.1)
  have h3 := indicatorLpTwo_coeFn μ s hs.1
  have hnull : ∀ᵐ x ∂μ, x ∉ s ∆ ((-g) +ᵥ s) := by rw [ae_iff]; simpa using hs.2 (-g)
  filter_upwards [h1, h2, h3, hnull] with x hx1 hx2 hx3 hxnull
  dsimp only [Function.comp_apply] at hx2
  rw [hx1, hx2, hx3]
  have hiff : g +ᵥ x ∈ s ↔ x ∈ s := by
    have hm := mem_vadd_set_iff (-g) s x
    rw [neg_neg] at hm
    by_contra hne
    apply hxnull
    simp only [mem_symmDiff, hm]; tauto
  by_cases hxs : x ∈ s <;> simp [hxs, hiff]

private lemma inner_indicatorLpTwo_right {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {s : Set X} (hs : MeasurableSet s) (f : Lp ℂ 2 μ) :
    ⟪indicatorLpTwo μ s hs, f⟫_ℂ = ∫ x in s, (f : X → ℂ) x ∂μ := by
  rw [indicatorLpTwo_eq_indicatorConstLp]
  exact L2.inner_indicatorConstLp_one hs (measure_ne_top μ s) f

private lemma inner_indicatorLpTwo_self {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {s : Set X} (hs : MeasurableSet s) :
    ⟪indicatorLpTwo μ s hs, indicatorLpTwo μ s hs⟫_ℂ = (μ.real s : ℂ) := by
  rw [inner_indicatorLpTwo_right]
  have hae : ∀ᵐ x ∂μ.restrict s, (indicatorLpTwo μ s hs : X → ℂ) x = 1 := by
    filter_upwards [ae_restrict_of_ae (indicatorLpTwo_coeFn μ s hs),
      ae_restrict_mem hs] with x hx hxs
    simp [hx, hxs]
  rw [integral_congr_ae hae, setIntegral_const]
  simp [Complex.real_smul]

private lemma inner_indicatorLpTwo_of_disjoint {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hd : Disjoint s t) :
    ⟪indicatorLpTwo μ s hs, indicatorLpTwo μ t ht⟫_ℂ = 0 := by
  rw [inner_indicatorLpTwo_right]
  have hae : ∀ᵐ x ∂μ.restrict s, (indicatorLpTwo μ t ht : X → ℂ) x = 0 := by
    filter_upwards [ae_restrict_of_ae (indicatorLpTwo_coeFn μ t ht),
      ae_restrict_mem hs] with x hx hxs
    have hxt : x ∉ t := fun hxt ↦ hd.le_bot ⟨hxs, hxt⟩
    simp [hx, hxt]
  rw [integral_congr_ae hae, integral_zero]

private lemma linearIndependent_indicatorLpTwo {G X : Type*} [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ] {m : ℕ} {B : Fin m → Set X}
    (hinv : ∀ i, IsAEInvMeasurableSet G μ (B i)) (hpos : ∀ i, 0 < μ.real (B i))
    (hdisj : Pairwise (Disjoint on B)) :
    LinearIndependent ℂ (fun i : Fin m ↦
      (⟨indicatorLpTwo μ (B i) (hinv i).1,
        indicatorLpTwo_mem_actionInvariantSubspace μ (hinv i)⟩ :
        actionInvariantSubspace G X μ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hc' : ∑ i : Fin m, c i • indicatorLpTwo μ (B i) (hinv i).1 = 0 := by
    simpa using congrArg Subtype.val hc
  have hinner : ⟪indicatorLpTwo μ (B j) (hinv j).1,
      ∑ i : Fin m, c i • indicatorLpTwo μ (B i) (hinv i).1⟫_ℂ = 0 := by rw [hc', inner_zero_right]
  rw [inner_sum, Finset.sum_eq_single j] at hinner
  · rw [inner_smul_right, inner_indicatorLpTwo_self] at hinner
    exact (mul_eq_zero.mp hinner).resolve_right (Complex.ofReal_ne_zero.mpr (hpos j).ne')
  · intro i _ hij
    rw [inner_smul_right,
      inner_indicatorLpTwo_of_disjoint μ (hinv j).1 (hinv i).1 (hdisj hij.symm), mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private def HasInvPartitionOfSize (G : Type*) {X : Type*} [VAdd G X] [MeasurableSpace X]
    (μ : Measure X) (m : ℕ) : Prop :=
  ∃ B : Fin m → Set X,
    (∀ i, IsAEInvMeasurableSet G μ (B i)) ∧ (∀ i, 0 < μ.real (B i)) ∧
    Pairwise (Disjoint on B) ∧ (⋃ i, B i) = Set.univ

private lemma hasInvPartitionOfSize_one {G X : Type*} [AddGroup G] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X] :
    HasInvPartitionOfSize G μ 1 :=
  ⟨fun _ ↦ Set.univ, fun _ ↦ isAEInvMeasurableSet_univ μ, fun _ ↦ by simp,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij, iUnion_const Set.univ⟩

private lemma split_invPartition {G X : Type*} [AddGroup G] [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [AddAction G X] {k : ℕ} {B : Fin k → Set X}
    (hinv : ∀ i, IsAEInvMeasurableSet G μ (B i)) (hpos : ∀ i, 0 < μ.real (B i))
    (hdisj : Pairwise (Disjoint on B)) (huniv : (⋃ i, B i) = Set.univ)
    {i₀ : Fin k} {S : Set X} (hS : IsAEInvMeasurableSet G μ S)
    (h1 : 0 < μ (B i₀ ∩ S)) (h2 : 0 < μ (B i₀ \ S)) :
    HasInvPartitionOfSize G μ (k + 1) := by
  classical
  let Y : Fin k → Set X := Function.update B i₀ (B i₀ ∩ S)
  let B' : Fin (k + 1) → Set X := Fin.snoc Y (B i₀ \ S)
  have hY_sub : ∀ a : Fin k, Y a ⊆ B a := fun a ↦ by
    dsimp [Y]; by_cases ha : a = i₀ <;> simp [ha]
  refine ⟨B', ?_, ?_, ?_, ?_⟩
  · refine Fin.lastCases ?_ fun a ↦ ?_
    · dsimp [B']; rw [Fin.snoc_last]; exact (hinv i₀).diff hS
    · dsimp [B']; rw [Fin.snoc_castSucc]; dsimp [Y]
      by_cases ha : a = i₀
      · subst ha; simpa using (hinv a).inter hS
      · simpa [ha] using hinv a
  · refine Fin.lastCases ?_ fun a ↦ ?_
    · dsimp [B']; rw [Fin.snoc_last, measureReal_def]
      exact ENNReal.toReal_pos h2.ne' (measure_ne_top μ _)
    · dsimp [B']; rw [Fin.snoc_castSucc]; dsimp [Y]
      by_cases ha : a = i₀
      · subst ha; rw [Function.update_self, measureReal_def]
        exact ENNReal.toReal_pos h1.ne' (measure_ne_top μ _)
      · simpa [ha] using hpos a
  · intro r s hrs
    induction r using Fin.lastCases with
    | last =>
      induction s using Fin.lastCases with
      | last => exact absurd rfl hrs
      | cast b =>
        dsimp [Function.onFun, B']; rw [Fin.snoc_last, Fin.snoc_castSucc]; dsimp [Y]
        by_cases hb : b = i₀
        · subst hb; simpa using disjoint_sdiff_self_left.mono_right inter_subset_right
        · simp only [Function.update_of_ne hb]; exact (hdisj (Ne.symm hb)).mono_left sdiff_subset
    | cast a =>
      induction s using Fin.lastCases with
      | last =>
        dsimp [Function.onFun, B']; rw [Fin.snoc_castSucc, Fin.snoc_last]; dsimp [Y]
        by_cases ha : a = i₀
        · subst ha; simpa using disjoint_sdiff_self_right.mono_left inter_subset_right
        · simp only [Function.update_of_ne ha]; exact (hdisj ha).mono_right sdiff_subset
      | cast b =>
        have hab : a ≠ b := fun h ↦ hrs (congrArg Fin.castSucc h)
        dsimp [Function.onFun, B']; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact (hdisj hab).mono (hY_sub a) (hY_sub b)
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨a, hxa⟩ := mem_iUnion.mp (huniv ▸ mem_univ x)
    by_cases ha : a = i₀
    · subst ha
      by_cases hxS : x ∈ S
      · refine ⟨a.castSucc, ?_⟩
        dsimp [B']; rw [Fin.snoc_castSucc]; simpa [Y] using ⟨hxa, hxS⟩
      · refine ⟨Fin.last k, ?_⟩
        dsimp [B']; rw [Fin.snoc_last]; exact ⟨hxa, hxS⟩
    · refine ⟨a.castSucc, ?_⟩
      dsimp [B']; rw [Fin.snoc_castSucc]; simpa [Y, ha] using hxa

private lemma ae_const_on_atom_of_mem_actionInvariantSubspace {G X : Type*} [AddCommGroup G]
    [MeasurableSpace X] (μ : Measure X) [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] {A : Set X}
    (_hA : MeasurableSet A) (hA_pos : 0 < μ.real A)
    (hatom : ∀ S : Set X, IsAEInvMeasurableSet G μ S → μ (A ∩ S) = 0 ∨ μ (A \ S) = 0)
    {f : Lp ℂ 2 μ} (hf : f ∈ actionInvariantSubspace G X μ) :
    ∃ c : ℂ, (f : X → ℂ) =ᵐ[μ.restrict A] Function.const X c := by
  let f₀ : X → ℂ := (Lp.aestronglyMeasurable f).mk f
  have hf₀_meas : Measurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hf₀_ae : (f : X → ℂ) =ᵐ[μ] f₀ := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hμA_ne : μ A ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hA_pos
  have : NeBot (ae (μ.restrict A)) :=
    ae_neBot.mpr fun h0 ↦ hμA_ne (by simpa using congrArg (fun ν : Measure X ↦ ν Set.univ) h0)
  have hpre : ∀ U : Set ℂ, MeasurableSet U → IsAEInvMeasurableSet G μ (f₀ ⁻¹' U) := fun U hU ↦ by
    refine ⟨hf₀_meas hU, fun g ↦ ?_⟩
    have hg_inv : koopmanUnitary G X μ (Multiplicative.ofAdd (-g)) f = f :=
      (mem_actionInvariantSubspace_iff.mp hf) (-g)
    have h1 := koopmanUnitary_apply_coeFn μ (-g) f
    have h2 : (koopmanUnitary G X μ (Multiplicative.ofAdd (-g)) f : X → ℂ) =ᵐ[μ] (f : X → ℂ) := by
      rw [hg_inv]
    have h3 := (measurePreserving_vadd (-g) μ).quasiMeasurePreserving.ae_eq_comp hf₀_ae
    have hf₀_eq : (fun x ↦ f₀ ((-g) +ᵥ x)) =ᵐ[μ] f₀ :=
      (h3.symm.trans (h1.symm.trans h2)).trans hf₀_ae
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hf₀_eq)
    intro heq
    dsimp only at heq
    simp only [mem_symmDiff, mem_vadd_set_iff, mem_preimage, heq] at hx
    tauto
  obtain ⟨c, hc⟩ := Filter.exists_eventuallyEq_const_of_forall_separating
    (l := ae (μ.restrict A)) (f := f₀) MeasurableSet (fun U hU ↦ by
      rcases hatom (f₀ ⁻¹' U) (hpre U hU) with h0 | h1
      · right
        rw [ae_iff]
        have heq : {a : X | ¬ f₀ a ∉ U} = f₀ ⁻¹' U := by ext a; simp
        rw [heq, Measure.restrict_apply (hf₀_meas hU), inter_comm]
        exact h0
      · left
        rw [ae_iff]
        have heq : {a : X | f₀ a ∉ U} = (f₀ ⁻¹' U)ᶜ := rfl
        have heq2 : (f₀ ⁻¹' U)ᶜ ∩ A = A \ f₀ ⁻¹' U := by
          ext a; exact ⟨fun ⟨hxU, hxA⟩ ↦ ⟨hxA, hxU⟩, fun ⟨hxA, hxU⟩ ↦ ⟨hxU, hxA⟩⟩
        rw [heq, Measure.restrict_apply (hf₀_meas hU).compl, heq2]
        exact h1)
  have hf_rest : (f : X → ℂ) =ᵐ[μ.restrict A] f₀ := ae_restrict_of_ae hf₀_ae
  exact ⟨c, Filter.EventuallyEq.trans hf_rest hc⟩

private lemma exists_atomic_invariant_partition {G X : Type*} [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ] {N : ℕ}
    (hbound : ∀ m : ℕ, HasInvPartitionOfSize G μ m → m ≤ N) :
    ∃ k ≥ 1, ∃ (X_part : Fin k → Set X) (hmeas : ∀ i, MeasurableSet (X_part i)),
      k ≤ N ∧ (∀ i (g : G), μ (X_part i ∆ (g +ᵥ X_part i)) = 0) ∧
      (∀ i, 0 < μ.real (X_part i)) ∧ Pairwise (Disjoint on X_part) ∧
      (⋃ i, X_part i) = Set.univ ∧
      (actionInvariantSubspace G X μ =
        Submodule.span ℂ (Set.range fun i : Fin k ↦ indicatorLpTwo μ (X_part i) (hmeas i))) ∧
      ∀ f : Lp ℂ 2 μ,
        actionInvariantProjection G X μ f =
          ∑ i : Fin k,
            (((μ.real (X_part i) : ℂ))⁻¹ * ∫ x in X_part i, (f : X → ℂ) x ∂μ) •
              indicatorLpTwo μ (X_part i) (hmeas i) := by
  classical
  have h1 : HasInvPartitionOfSize G μ 1 := hasInvPartitionOfSize_one μ
  have h1N : 1 ≤ N := hbound 1 h1
  let k : ℕ := Nat.findGreatest (HasInvPartitionOfSize G μ) N
  have hk_ge : 1 ≤ k := Nat.le_findGreatest h1N h1
  have hk_le : k ≤ N := Nat.findGreatest_le N
  obtain ⟨X_part, hinv, hpos, hdisj, huniv⟩ :=
    Nat.findGreatest_spec (P := HasInvPartitionOfSize G μ) h1N h1
  have hk_max : ¬ HasInvPartitionOfSize G μ (k + 1) := fun hsucc ↦
    Nat.findGreatest_is_greatest (lt_add_one k) (hbound (k + 1) hsucc) hsucc
  let hmeas : ∀ i, MeasurableSet (X_part i) := fun i ↦ (hinv i).1
  have hatom : ∀ (i : Fin k) (S : Set X), IsAEInvMeasurableSet G μ S →
      μ (X_part i ∩ S) = 0 ∨ μ (X_part i \ S) = 0 := fun i S hS ↦ by
    by_contra! hboth
    exact hk_max (split_invPartition hinv hpos hdisj huniv hS
      (pos_iff_ne_zero.mpr hboth.1) (pos_iff_ne_zero.mpr hboth.2))
  let e : Fin k → Lp ℂ 2 μ := fun i ↦ indicatorLpTwo μ (X_part i) (hmeas i)
  have he_mem : ∀ i, e i ∈ actionInvariantSubspace G X μ :=
    fun i ↦ indicatorLpTwo_mem_actionInvariantSubspace μ (hinv i)
  have hspan : actionInvariantSubspace G X μ = Submodule.span ℂ (Set.range e) := by
    refine le_antisymm (fun f hf ↦ ?_) (Submodule.span_le.mpr (Set.range_subset_iff.mpr he_mem))
    choose c hc using fun i ↦
      ae_const_on_atom_of_mem_actionInvariantSubspace μ (hmeas i) (hpos i) (hatom i) hf
    have hf_eq : f = ∑ i : Fin k, c i • e i := by
      apply Lp.ext
      have hsum_ae : ((∑ i : Fin k, c i • e i : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
          fun x ↦ ∑ i : Fin k, c i * (X_part i).indicator (1 : X → ℂ) x := by
        have hstep : ∀ s : Finset (Fin k),
            ((∑ i ∈ s, c i • e i : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
              fun x ↦ ∑ i ∈ s, c i * (X_part i).indicator (1 : X → ℂ) x := fun s ↦ by
          induction s using Finset.cons_induction with
          | empty =>
            simp only [Finset.sum_empty]
            filter_upwards [Lp.coeFn_zero ℂ 2 μ] with _ hx using hx
          | cons a s _ ih =>
            rw [Finset.sum_cons]
            filter_upwards [Lp.coeFn_add (c a • e a) (∑ i ∈ s, c i • e i),
              Lp.coeFn_smul (c a) (e a), indicatorLpTwo_coeFn μ (X_part a) (hmeas a),
              ih] with x hadd hsmul hind hsx
            rw [Finset.sum_cons, hadd, Pi.add_apply, hsmul, Pi.smul_apply, hind, hsx, smul_eq_mul]
        exact hstep Finset.univ
      have hall : ∀ᵐ x ∂μ, ∀ i : Fin k, x ∈ X_part i → (f : X → ℂ) x = c i :=
        eventually_all.mpr fun i ↦ (ae_restrict_iff' (hmeas i)).mp (hc i)
      filter_upwards [hall, hsum_ae] with x hx hsumx
      rw [hsumx]
      obtain ⟨i₀, hxi₀⟩ := mem_iUnion.mp (huniv ▸ mem_univ x)
      rw [Finset.sum_eq_single i₀]
      · simp [hxi₀, hx i₀ hxi₀]
      · intro j _ hji₀
        have hxj : x ∉ X_part j := fun hxj ↦ (hdisj hji₀).le_bot ⟨hxj, hxi₀⟩
        simp [hxj]
      · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
    rw [hf_eq]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨k, hk_ge, X_part, hmeas, hk_le, fun i ↦ (hinv i).2, hpos, hdisj, huniv, hspan, fun f ↦ ?_⟩
  let v : Lp ℂ 2 μ :=
    ∑ i : Fin k, (((μ.real (X_part i) : ℂ))⁻¹ * ∫ x in X_part i, (f : X → ℂ) x ∂μ) • e i
  have hv_mem : v ∈ unitaryInvariantSubspace (koopmanUnitary G X μ) := by
    rw [← actionInvariantSubspace_def, hspan]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [actionInvariantProjection_def, unitaryInvariantProjection_def]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hv_mem fun w hw ↦ ?_
  rw [← actionInvariantSubspace_def, hspan] at hw
  refine Submodule.span_induction (p := fun w _ ↦ ⟪f - v, w⟫_ℂ = 0) ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
    (fun c x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hw
  rintro _ ⟨j, rfl⟩
  rw [inner_eq_zero_symm, inner_sub_right, sub_eq_zero, inner_indicatorLpTwo_right μ (hmeas j) f]
  dsimp [v]
  rw [inner_sum, Finset.sum_eq_single j]
  · rw [inner_smul_right, inner_indicatorLpTwo_self μ (hmeas j)]
    have hne : (μ.real (X_part j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos j).ne'
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  · intro i _ hij
    rw [inner_smul_right,
      inner_indicatorLpTwo_of_disjoint μ (hmeas j) (hmeas i) (hdisj hij.symm), mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma card_invPartition_le_index {G X : Type*} [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X] [MeasurableConstVAdd G X]
    [ErgodicVAdd G X μ] (H : AddSubgroup G) [H.FiniteIndex] {m : ℕ}
    (hm : HasInvPartitionOfSize H μ m) : m ≤ H.index := by
  classical
  obtain ⟨B, hinv, hpos, hdisj, _⟩ := hm
  have h0_lt : 0 < H.index := H.index_pos
  let eqv : Fin H.index ≃ (G ⧸ H) :=
    (Finite.equivFinOfCardEq (rfl : Nat.card (G ⧸ H) = H.index)).symm
  choose rep hrep using fun i : Fin H.index ↦ QuotientAddGroup.mk_surjective (eqv i)
  have hB_lb : ∀ j : Fin m, (1 : ℝ≥0∞) ≤ (H.index : ℝ≥0∞) * μ (B j) := fun j ↦ by
    let C : Set X := ⋃ i : Fin H.index, rep i +ᵥ B j
    have hC_meas : MeasurableSet C := MeasurableSet.iUnion fun i ↦ by
      rw [vadd_set_eq_preimage_neg]
      exact (hinv j).1.preimage (measurable_const_vadd (-rep i))
    have hC_inv : ∀ g : G, g +ᵥ C =ᵐ[μ] C := fun g ↦ by
      let perm : Fin H.index ≃ Fin H.index :=
        (eqv.trans (Equiv.addLeft (QuotientAddGroup.mk (s := H) g))).trans eqv.symm
      have hstep : ∀ i : Fin H.index, g +ᵥ (rep i +ᵥ B j) =ᵐ[μ] rep (perm i) +ᵥ B j := fun i ↦ by
        have hq : QuotientAddGroup.mk (s := H) (g + rep i) =
            QuotientAddGroup.mk (s := H) (rep (perm i)) := by
          rw [hrep (perm i)]; dsimp [perm]; rw [hrep i]; simp
        have hmemH : (g + rep i) - rep (perm i) ∈ H := by
          rw [QuotientAddGroup.eq] at hq
          have heq : -(g + rep i) + rep (perm i) = -((g + rep i) - rep (perm i)) := by abel
          exact H.neg_mem_iff.mp (heq ▸ hq)
        let h₀ : H := ⟨(g + rep i) - rep (perm i), hmemH⟩
        have hdecomp : g + rep i = rep (perm i) + (h₀ : G) := by
          change g + rep i = rep (perm i) + ((g + rep i) - rep (perm i)); abel
        rw [← add_vadd, hdecomp, add_vadd]
        have hB_ae : (h₀ : G) +ᵥ B j =ᵐ[μ] B j := by
          rw [← measure_symmDiff_eq_zero_iff, symmDiff_comm]; exact (hinv j).2 h₀
        exact (vadd_set_ae_eq (rep (perm i))).mpr hB_ae
      have hu1 : g +ᵥ C = ⋃ i : Fin H.index, g +ᵥ (rep i +ᵥ B j) := by
        ext x; simp [C, mem_vadd_set_iff]
      have hu2 : (⋃ i : Fin H.index, rep (perm i) +ᵥ B j) = C := by
        ext x; simp only [C, mem_iUnion]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨perm i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨perm.symm i, by simpa using hi⟩⟩
      rw [hu1, ← hu2]
      exact EventuallyEqSet.countable_iUnion hstep
    have hC_01 := aeconst_of_forall_vadd_ae_eq G hC_meas.nullMeasurableSet hC_inv
    let i₀ : Fin H.index := ⟨0, h0_lt⟩
    have hBj_pos : μ (B j) ≠ 0 := fun h0 ↦ by have := hpos j; simp [Measure.real, h0] at this
    have hC_ne0 : μ C ≠ 0 := fun hC0 ↦ by
      have hsub : rep i₀ +ᵥ B j ⊆ C := subset_iUnion (fun i : Fin H.index ↦ rep i +ᵥ B j) i₀
      have htrans : μ (rep i₀ +ᵥ B j) = μ (B j) := by
        rw [vadd_set_eq_preimage_neg]
        exact VAddInvariantMeasure.measure_preimage_vadd (-rep i₀) (hinv j).1
      exact hBj_pos (htrans ▸ measure_mono_null hsub hC0)
    have hC_univ : C =ᵐ[μ] Set.univ :=
      (eventuallyEmptyOrUniv_iff'.mp hC_01).resolve_left fun h0 ↦ hC_ne0 (ae_eq_empty.mp h0)
    calc (1 : ℝ≥0∞)
        = μ C := by rw [measure_congr hC_univ, measure_univ]
      _ ≤ ∑ i : Fin H.index, μ (rep i +ᵥ B j) := measure_iUnion_fintype_le μ _
      _ = ∑ _i : Fin H.index, μ (B j) := Finset.sum_congr rfl fun i _ ↦ by
          rw [vadd_set_eq_preimage_neg]
          exact VAddInvariantMeasure.measure_preimage_vadd (-rep i) (hinv j).1
      _ = (H.index : ℝ≥0∞) * μ (B j) := by simp
  have hsum_le : (m : ℝ≥0∞) ≤ (H.index : ℝ≥0∞) :=
    calc (m : ℝ≥0∞)
        = ∑ _j : Fin m, (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ j : Fin m, (H.index : ℝ≥0∞) * μ (B j) := Finset.sum_le_sum fun j _ ↦ hB_lb j
      _ = (H.index : ℝ≥0∞) * ∑ j : Fin m, μ (B j) := (Finset.mul_sum _ _ _).symm
      _ = (H.index : ℝ≥0∞) * μ (⋃ j : Fin m, B j) := by
          rw [measure_iUnion hdisj fun j ↦ (hinv j).1, tsum_fintype]
      _ ≤ (H.index : ℝ≥0∞) * μ Set.univ := mul_le_mul_right (measure_mono (subset_univ _)) _
      _ = (H.index : ℝ≥0∞) := by simp
  exact Nat.cast_le.mp hsum_le

end InvariantPartition

/-- Restricting an ergodic probability-preserving `G`-action to a finite-index subgroup `H ≤ G`
yields an `H`-action with finitely many ergodic components, and the complex dimension of the
`H`-invariant `L²` subspace lies between `1` and `H.index`. -/
theorem finrank_actionInvariantSubspace_le_index {G X : Type*} [AddCommGroup G]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X]
    [MeasurableConstVAdd G X] [ErgodicVAdd G X μ] (H : AddSubgroup G) [H.FiniteIndex] :
    HasFinitelyManyErgodicComponents H X μ ∧
      1 ≤ Module.finrank ℂ (actionInvariantSubspace H X μ) ∧
      Module.finrank ℂ (actionInvariantSubspace H X μ) ≤ H.index := by
  obtain ⟨k, hk1, X_part, hmeas, hk_le, hinv, hpos, hdisj, _, hspan, _⟩ :=
    exists_atomic_invariant_partition (G := H) μ (fun _ hm ↦ card_invPartition_le_index μ H hm)
  let e : Fin k → actionInvariantSubspace H X μ := fun i ↦
    ⟨indicatorLpTwo μ (X_part i) (hmeas i),
      indicatorLpTwo_mem_actionInvariantSubspace μ ⟨hmeas i, hinv i⟩⟩
  have hli : LinearIndependent ℂ e :=
    linearIndependent_indicatorLpTwo μ (fun i ↦ ⟨hmeas i, hinv i⟩) hpos hdisj
  have htop : Submodule.span ℂ (Set.range e) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : (v : Lp ℂ 2 μ) ∈ Submodule.span ℂ
        (Set.range fun i : Fin k ↦ indicatorLpTwo μ (X_part i) (hmeas i)) := hspan ▸ v.2
    have hmap : (Submodule.span ℂ (Set.range e)).map (actionInvariantSubspace H X μ).subtype =
        Submodule.span ℂ (Set.range fun i : Fin k ↦ indicatorLpTwo μ (X_part i) (hmeas i)) := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [← hmap] at hv
    obtain ⟨w, hw, hw_eq⟩ := Submodule.mem_map.mp hv
    exact Subtype.ext hw_eq ▸ hw
  let b : Module.Basis (Fin k) ℂ (actionInvariantSubspace H X μ) := Module.Basis.mk hli htop.ge
  have hfd : FiniteDimensional ℂ (actionInvariantSubspace H X μ) := Module.Finite.of_basis b
  have hfr : Module.finrank ℂ (actionInvariantSubspace H X μ) = k := by
    simpa using Module.finrank_eq_card_basis b
  exact ⟨(hasFinitelyManyErgodicComponents_iff (G := H) (X := X)).mpr hfd,
    hfr ▸ hk1, hfr ▸ hk_le⟩

/-- Restricting an ergodic probability-preserving `G`-action to a finite-index subgroup `H ≤ G`
yields an `H`-action with finitely many ergodic components. -/
theorem hasFinitelyManyErgodicComponents_of_finiteIndex {G X : Type*} [AddCommGroup G]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X]
    [MeasurableConstVAdd G X] [ErgodicVAdd G X μ] (H : AddSubgroup G) [H.FiniteIndex] :
    HasFinitelyManyErgodicComponents H X μ :=
  (finrank_actionInvariantSubspace_le_index μ H).1

/-- Any probability-preserving `G`-action with finitely many ergodic components admits a finite
measurable partition `X_part : Fin k → Set X` (`1 ≤ k`) into positive-measure `G`-almost-invariant
pieces on which the orthogonal projection `actionInvariantProjection` is given by
piecewise conditional averages. -/
theorem exists_invariant_partition_projection_eq {G X : Type*} [AddCommGroup G]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    (hfin : HasFinitelyManyErgodicComponents G X μ) :
    ∃ k ≥ 1, ∃ (X_part : Fin k → Set X) (hmeas : ∀ i, MeasurableSet (X_part i)),
      (∀ i (g : G), μ (X_part i ∆ (g +ᵥ X_part i)) = 0) ∧
      (∀ i, 0 < μ.real (X_part i)) ∧
      Pairwise (Disjoint on X_part) ∧
      (⋃ i, X_part i) = Set.univ ∧
      ∀ f : Lp ℂ 2 μ,
        actionInvariantProjection G X μ f =
          ∑ i : Fin k,
            (((μ.real (X_part i) : ℂ))⁻¹ * ∫ x in X_part i, (f : X → ℂ) x ∂μ) •
              indicatorLpTwo μ (X_part i) (hmeas i) := by
  rw [hasFinitelyManyErgodicComponents_iff] at hfin
  have hbound : ∀ m : ℕ, HasInvPartitionOfSize G μ m →
      m ≤ Module.finrank ℂ (actionInvariantSubspace G X μ) := fun m ⟨_, hinv, hpos, hdisj, _⟩ ↦ by
    simpa using (linearIndependent_indicatorLpTwo μ hinv hpos hdisj).fintype_card_le_finrank
  obtain ⟨k, hk1, X_part, hmeas, _, hinv, hpos, hdisj, huniv, _, hproj⟩ :=
    exists_atomic_invariant_partition μ hbound
  exact ⟨k, hk1, X_part, hmeas, hinv, hpos, hdisj, huniv, hproj⟩

/-! ### 3. Factor Maps and Factors Associated to Invariant Sub-$\sigma$-Algebras -/

section FactorMap

/-- A map `π : X → Y` between `G`-spaces equipped with measures `μ` and `ν` is a *factor map* when
`π` is measure-preserving from `(X, μ)` to `(Y, ν)` and almost-everywhere `G`-equivariant for each
`g : G`. -/
def IsFactorMap (G : Type*) {X Y : Type*} [VAdd G X] [VAdd G Y] {_ : MeasurableSpace X}
    {_ : MeasurableSpace Y} (μ : Measure X) (ν : Measure Y) (π : X → Y) : Prop :=
  MeasurePreserving π μ ν ∧ ∀ g : G, (fun x ↦ π (g +ᵥ x)) =ᵐ[μ] (fun x ↦ g +ᵥ π x)

/-- Definitional unfolding of `IsFactorMap`. -/
theorem isFactorMap_def (G : Type*) {X Y : Type*} [VAdd G X] [VAdd G Y] {_ : MeasurableSpace X}
    {_ : MeasurableSpace Y} (μ : Measure X) (ν : Measure Y) (π : X → Y) :
    IsFactorMap G μ ν π =
      (MeasurePreserving π μ ν ∧ ∀ g : G, (fun x ↦ π (g +ᵥ x)) =ᵐ[μ] (fun x ↦ g +ᵥ π x)) := by rfl

@[simp, grind =]
theorem isFactorMap_iff {G X Y : Type*} [VAdd G X] [VAdd G Y] {mX : MeasurableSpace X}
    {mY : MeasurableSpace Y} {μ : Measure X} {ν : Measure Y} {π : X → Y} :
    IsFactorMap G μ ν π ↔
      @Measurable X Y mX mY π ∧
      (∀ B : Set Y, MeasurableSet[mY] B → μ (π ⁻¹' B) = ν B) ∧
      ∀ g : G, (fun x ↦ π (g +ᵥ x)) =ᵐ[μ] (fun x ↦ g +ᵥ π x) := by
  rw [isFactorMap_def]
  refine ⟨fun ⟨hmp, heq⟩ ↦ ⟨hmp.measurable, fun B hB ↦ ?_, heq⟩,
    fun ⟨hmeas, hpre, heq⟩ ↦ ⟨⟨hmeas, @Measure.ext Y mY _ _ fun B hB ↦ ?_⟩, heq⟩⟩
  · rw [← @Measure.map_apply X Y mX mY μ π hmp.measurable B hB, hmp.map_eq]
  · rw [@Measure.map_apply X Y mX mY μ π hmeas B hB, hpre B hB]

end FactorMap

section FactorCounterexample

namespace FactorCounterexamples

/-- Trivial additive group action of `PUnit` on `Bool`. -/
scoped instance instAddActionPUnitBool : AddAction PUnit.{1} Bool where
  zero_vadd _ := rfl
  add_vadd _ _ _ := rfl

/-- Measurability of the trivial `PUnit`-action on `Bool`. -/
scoped instance instMeasurableConstVAddPUnitBool : MeasurableConstVAdd PUnit.{1} Bool :=
  ⟨fun _ ↦ measurable_id⟩

/-- Ergodicity of the trivial `PUnit`-action on `(Bool, Measure.dirac true)`. -/
scoped instance instErgodicVAddPUnitDiracTrue :
    ErgodicVAdd PUnit.{1} Bool (Measure.dirac true) where
  measure_preimage_vadd _ _ _ := rfl
  aeconst_of_forall_preimage_vadd_ae_eq {s} _ _ := by
    rw [eventuallyEmptyOrUniv_iff']
    by_cases ht : true ∈ s
    · right; rw [ae_eq_univ, Measure.dirac_apply' _ .of_discrete]; simp [ht]
    · left; rw [ae_eq_empty, Measure.dirac_apply' _ .of_discrete]; simp [ht]

end FactorCounterexamples

open scoped FactorCounterexamples

/-- The trivial `σ`-algebra `⊥` on `Bool` is a `PUnit`-invariant sub-`σ`-algebra of the discrete
`σ`-algebra on `Bool`. -/
theorem bot_le_and_preimage_vadd_bot_bool :
    (⊥ : MeasurableSpace Bool) ≤ (inferInstance : MeasurableSpace Bool) ∧
      ∀ (g : PUnit.{1}) (A : Set Bool),
        MeasurableSet[(⊥ : MeasurableSpace Bool)] A →
          MeasurableSet[(⊥ : MeasurableSpace Bool)] ((g +ᵥ ·) ⁻¹' A) :=
  ⟨bot_le, fun _ _ hA ↦ hA⟩

/-- **Counterexample**: on `X = Bool` with discrete measurable space `⊤`, ergodic Dirac
probability measure `μ = Measure.dirac true`, trivial group `PUnit`, and `PUnit`-invariant
sub-`σ`-algebra `𝒜 = ⊥`, no factor `(Y, mY, ν, π)` satisfies the uncompleted biconditional
`∀ A : Set Bool, MeasurableSet[⊥] A ↔ ∃ B : Set Y, MeasurableSet[mY] B ∧ μ (A ∆ (π ⁻¹' B)) = 0`. -/
theorem not_exists_factor_iff_of_incomplete_sigmaAlgebra :
    ¬ ∃ (Y : Type) (mY : MeasurableSpace Y) (ν : Measure Y) (_ : IsProbabilityMeasure ν)
        (_ : AddAction PUnit.{1} Y) (_ : MeasurableConstVAdd PUnit.{1} Y)
        (_ : VAddInvariantMeasure PUnit.{1} Y ν) (π : Bool → Y),
        IsFactorMap PUnit.{1} (Measure.dirac true) ν π ∧
        ∀ A : Set Bool,
          MeasurableSet[(⊥ : MeasurableSpace Bool)] A ↔
            ∃ B : Set Y, MeasurableSet[mY] B ∧
              (Measure.dirac true) (A ∆ (π ⁻¹' B)) = 0 := by
  rintro ⟨Y, mY, _, _, _, _, _, π, _, hiff⟩
  have hfalse_not : ¬ MeasurableSet[(⊥ : MeasurableSpace Bool)] ({false} : Set Bool) := by
    rw [MeasurableSpace.measurableSet_bot_iff]
    rintro (h0 | huniv)
    · exact Set.notMem_empty false (h0 ▸ Set.mem_singleton false)
    · have ht : true ∈ ({false} : Set Bool) := huniv.symm ▸ Set.mem_univ true
      simp at ht
  have hfalse_rhs : ∃ B : Set Y, MeasurableSet[mY] B ∧
      (Measure.dirac true) (({false} : Set Bool) ∆ (π ⁻¹' B)) = 0 := by
    refine ⟨∅, @MeasurableSet.empty Y mY, ?_⟩
    have heq : ({false} : Set Bool) ∆ (π ⁻¹' (∅ : Set Y)) = {false} := by
      ext b; simp [Set.mem_symmDiff]
    rw [heq, Measure.dirac_apply' _ .of_discrete]; simp
  exact hfalse_not ((hiff {false}).mpr hfalse_rhs)

end FactorCounterexample

section SubSigmaFactor

@[ext]
private structure SubSigmaCarrier {X : Type u} (_ : MeasurableSpace X) : Type u where
  ofVal ::
  val : X

private def toSubSigmaCarrier {X : Type u} (𝒜 : MeasurableSpace X) (x : X) :
    SubSigmaCarrier 𝒜 :=
  ⟨x⟩

private instance instMeasurableSpaceSubSigmaCarrier {X : Type u} (𝒜 : MeasurableSpace X) :
    MeasurableSpace (SubSigmaCarrier 𝒜) :=
  MeasurableSpace.comap SubSigmaCarrier.val 𝒜

private instance instVAddSubSigmaCarrier {G : Type*} {X : Type u} [VAdd G X]
    (𝒜 : MeasurableSpace X) : VAdd G (SubSigmaCarrier 𝒜) where
  vadd g y := ⟨g +ᵥ y.val⟩

private instance instAddActionSubSigmaCarrier {G : Type*} {X : Type u} [AddMonoid G]
    [AddAction G X] (𝒜 : MeasurableSpace X) : AddAction G (SubSigmaCarrier 𝒜) where
  zero_vadd y := SubSigmaCarrier.ext (zero_vadd G y.val)
  add_vadd g₁ g₂ y := SubSigmaCarrier.ext (add_vadd g₁ g₂ y.val)

private lemma measurableSet_subSigmaCarrier_iff {X : Type u} {𝒜 : MeasurableSpace X}
    {B : Set (SubSigmaCarrier 𝒜)} :
    MeasurableSet B ↔ MeasurableSet[𝒜] (toSubSigmaCarrier 𝒜 ⁻¹' B) :=
  ⟨fun ⟨_, hA, hB⟩ ↦ hB ▸ hA,
    fun hB ↦ ⟨toSubSigmaCarrier 𝒜 ⁻¹' B, hB, Set.ext fun ⟨_⟩ ↦ Iff.rfl⟩⟩

private lemma measurable_toSubSigmaCarrier {X : Type u} {mX 𝒜 : MeasurableSpace X}
    (h𝒜 : 𝒜 ≤ mX) : @Measurable X (SubSigmaCarrier 𝒜) mX _ (toSubSigmaCarrier 𝒜) :=
  fun _ hB ↦ h𝒜 _ (measurableSet_subSigmaCarrier_iff.mp hB)

private noncomputable def subSigmaFactorMeasure {X : Type u} {mX : MeasurableSpace X}
    (μ : Measure X) (𝒜 : MeasurableSpace X) : Measure (SubSigmaCarrier 𝒜) :=
  @Measure.map X (SubSigmaCarrier 𝒜) mX _ (toSubSigmaCarrier 𝒜) μ

private lemma subSigmaFactorMeasure_apply {X : Type u} {mX : MeasurableSpace X}
    (μ : Measure X) {𝒜 : MeasurableSpace X} (h𝒜 : 𝒜 ≤ mX) {B : Set (SubSigmaCarrier 𝒜)}
    (hB : MeasurableSet B) :
    subSigmaFactorMeasure μ 𝒜 B = μ (toSubSigmaCarrier 𝒜 ⁻¹' B) :=
  @Measure.map_apply X (SubSigmaCarrier 𝒜) mX _ μ (toSubSigmaCarrier 𝒜)
    (measurable_toSubSigmaCarrier h𝒜) B hB

private lemma build_subSigmaCarrier_factor {G : Type*} {X : Type u} [AddMonoid G]
    {mX : MeasurableSpace X} (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X]
    [ErgodicVAdd G X μ] (𝒜 : MeasurableSpace X) (h𝒜 : 𝒜 ≤ mX)
    (hinv : ∀ (g : G) (A : Set X), MeasurableSet[𝒜] A → MeasurableSet[𝒜] ((g +ᵥ ·) ⁻¹' A)) :
    IsProbabilityMeasure (subSigmaFactorMeasure μ 𝒜) ∧
      MeasurableConstVAdd G (SubSigmaCarrier 𝒜) ∧
      ErgodicVAdd G (SubSigmaCarrier 𝒜) (subSigmaFactorMeasure μ 𝒜) ∧
      IsFactorMap G μ (subSigmaFactorMeasure μ 𝒜) (toSubSigmaCarrier 𝒜) := by
  let π : X → SubSigmaCarrier 𝒜 := toSubSigmaCarrier 𝒜
  have hπ : @Measurable X (SubSigmaCarrier 𝒜) mX _ π := measurable_toSubSigmaCarrier h𝒜
  let ν : Measure (SubSigmaCarrier 𝒜) := subSigmaFactorMeasure μ 𝒜
  have hprob : IsProbabilityMeasure ν :=
    ⟨by rw [subSigmaFactorMeasure_apply μ h𝒜 MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hmeas_vadd : MeasurableConstVAdd G (SubSigmaCarrier 𝒜) :=
    ⟨fun g B hB ↦ measurableSet_subSigmaCarrier_iff.mpr
      (hinv g (π ⁻¹' B) (measurableSet_subSigmaCarrier_iff.mp hB))⟩
  have hinv_meas : VAddInvariantMeasure G (SubSigmaCarrier 𝒜) ν :=
    ⟨fun g B hB ↦ by
      have hgB : MeasurableSet ((g +ᵥ ·) ⁻¹' B) := hmeas_vadd.measurable_const_vadd g hB
      rw [subSigmaFactorMeasure_apply μ h𝒜 hgB, subSigmaFactorMeasure_apply μ h𝒜 hB]
      exact VAddInvariantMeasure.measure_preimage_vadd g (hπ hB)⟩
  have herg : ErgodicVAdd G (SubSigmaCarrier 𝒜) ν :=
    { toVAddInvariantMeasure := hinv_meas
      aeconst_of_forall_preimage_vadd_ae_eq := fun {B} hB hB_inv ↦ by
        have hpre_inv : ∀ g : G, (g +ᵥ ·) ⁻¹' (π ⁻¹' B) =ᵐ[μ] π ⁻¹' B := fun g ↦ by
          have hgB : MeasurableSet ((g +ᵥ ·) ⁻¹' B) := hmeas_vadd.measurable_const_vadd g hB
          have hsymm : ν (((g +ᵥ ·) ⁻¹' B) ∆ B) = 0 :=
            measure_symmDiff_eq_zero_iff.mpr (hB_inv g)
          rw [subSigmaFactorMeasure_apply μ h𝒜 (hgB.symmDiff hB)] at hsymm
          exact measure_symmDiff_eq_zero_iff.mp hsymm
        have h01 := @ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq G X _ mX μ _
          (π ⁻¹' B) (hπ hB) hpre_inv
        rw [eventuallyEmptyOrUniv_iff'] at h01 ⊢
        rcases h01 with h0 | huniv
        · left; rw [ae_eq_empty] at h0 ⊢; rwa [subSigmaFactorMeasure_apply μ h𝒜 hB]
        · right; rw [ae_eq_univ] at huniv ⊢; rwa [subSigmaFactorMeasure_apply μ h𝒜 hB.compl] }
  have hfactor : IsFactorMap G μ ν π := by
    rw [isFactorMap_iff]
    exact ⟨hπ, fun B hB ↦ (subSigmaFactorMeasure_apply μ h𝒜 hB).symm, fun _ ↦ EventuallyEq.rfl⟩
  exact ⟨hprob, hmeas_vadd, herg, hfactor⟩

private lemma exists_preimage_subSigma_of_measurableSet {X : Type u} {mX : MeasurableSpace X}
    (μ : Measure X) {𝒜 : MeasurableSpace X} {A : Set X} (hA : MeasurableSet[𝒜] A) :
    ∃ B : Set (SubSigmaCarrier 𝒜),
      MeasurableSet B ∧ μ (A ∆ (toSubSigmaCarrier 𝒜 ⁻¹' B)) = 0 := by
  refine ⟨SubSigmaCarrier.val ⁻¹' A, ⟨A, hA, rfl⟩, ?_⟩
  change μ (A ∆ A) = 0
  simp

private lemma measurableSet_of_symmDiff_subSigma {X : Type u} {𝒜 : MeasurableSpace X} {A : Set X}
    {B : Set (SubSigmaCarrier 𝒜)} (hB : MeasurableSet B)
    (hN : MeasurableSet[𝒜] (A ∆ (toSubSigmaCarrier 𝒜 ⁻¹' B))) : MeasurableSet[𝒜] A := by
  let C : Set X := toSubSigmaCarrier 𝒜 ⁻¹' B
  have hC : MeasurableSet[𝒜] C := measurableSet_subSigmaCarrier_iff.mp hB
  have heq : A = C ∆ (A ∆ C) := by rw [symmDiff_comm A C, symmDiff_symmDiff_cancel_left]
  exact heq ▸ @MeasurableSet.symmDiff X 𝒜 C (A ∆ C) hC hN

/-- Unconditional factor construction from a `G`-invariant sub-`σ`-algebra `𝒜 ≤ mX`: there exists
an ergodic probability-preserving factor `(Y, ν, π)` whose measurable pullbacks `π ⁻¹' B` agree up
to `μ`-null sets with the `𝒜`-measurable subsets of `X`. -/
theorem exists_factor_ae_eq_subSigmaAlgebra {G : Type*} {X : Type u} [AddMonoid G]
    [mX : MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X]
    [ErgodicVAdd G X μ] (𝒜 : MeasurableSpace X) (h𝒜 : 𝒜 ≤ mX)
    (hinv : ∀ (g : G) (A : Set X), MeasurableSet[𝒜] A → MeasurableSet[𝒜] ((g +ᵥ ·) ⁻¹' A)) :
    ∃ (Y : Type u) (_ : MeasurableSpace Y) (ν : Measure Y) (_ : IsProbabilityMeasure ν)
      (_ : AddAction G Y) (_ : MeasurableConstVAdd G Y) (_ : ErgodicVAdd G Y ν) (π : X → Y),
      IsFactorMap G μ ν π ∧
      (∀ A : Set X, MeasurableSet[𝒜] A → ∃ B : Set Y, MeasurableSet B ∧ μ (A ∆ (π ⁻¹' B)) = 0) ∧
      (∀ B : Set Y, MeasurableSet B → ∃ A : Set X, MeasurableSet[𝒜] A ∧ μ (A ∆ (π ⁻¹' B)) = 0) := by
  obtain ⟨hprob, hmeas_vadd, herg, hfactor⟩ := build_subSigmaCarrier_factor μ 𝒜 h𝒜 hinv
  exact ⟨SubSigmaCarrier 𝒜, inferInstance, subSigmaFactorMeasure μ 𝒜, hprob,
    inferInstance, hmeas_vadd, herg, toSubSigmaCarrier 𝒜, hfactor,
    fun _ hA ↦ exists_preimage_subSigma_of_measurableSet μ hA,
    fun B hB ↦ ⟨toSubSigmaCarrier 𝒜 ⁻¹' B, measurableSet_subSigmaCarrier_iff.mp hB, by simp⟩⟩

/-- Sharp repaired factor theorem for `mX`-null-complete `G`-invariant sub-`σ`-algebras `𝒜 ≤ mX`:
when `𝒜` contains all `mX`-measurable `μ`-null sets, an `mX`-measurable set `A` belongs to `𝒜` if
and only if `A` agrees up to `μ`-measure `0` with the preimage of a measurable subset of the
factor. -/
theorem exists_factor_measurableSet_iff_of_nullComplete {G : Type*} {X : Type u} [AddMonoid G]
    [mX : MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X]
    [ErgodicVAdd G X μ] (𝒜 : MeasurableSpace X) (h𝒜 : 𝒜 ≤ mX)
    (hinv : ∀ (g : G) (A : Set X), MeasurableSet[𝒜] A → MeasurableSet[𝒜] ((g +ᵥ ·) ⁻¹' A))
    (hnull : ∀ N : Set X, MeasurableSet[mX] N → μ N = 0 → MeasurableSet[𝒜] N) :
    ∃ (Y : Type u) (_ : MeasurableSpace Y) (ν : Measure Y) (_ : IsProbabilityMeasure ν)
      (_ : AddAction G Y) (_ : MeasurableConstVAdd G Y) (_ : ErgodicVAdd G Y ν) (π : X → Y),
      IsFactorMap G μ ν π ∧
      ∀ A : Set X, MeasurableSet[mX] A →
        (MeasurableSet[𝒜] A ↔ ∃ B : Set Y, MeasurableSet B ∧ μ (A ∆ (π ⁻¹' B)) = 0) := by
  obtain ⟨hprob, hmeas_vadd, herg, hfactor⟩ := build_subSigmaCarrier_factor μ 𝒜 h𝒜 hinv
  refine ⟨SubSigmaCarrier 𝒜, inferInstance, subSigmaFactorMeasure μ 𝒜, hprob,
    inferInstance, hmeas_vadd, herg, toSubSigmaCarrier 𝒜, hfactor, fun A hAmX ↦
    ⟨exists_preimage_subSigma_of_measurableSet μ, fun ⟨B, hB, hsymm⟩ ↦ ?_⟩⟩
  exact measurableSet_of_symmDiff_subSigma hB
    (hnull _ (hAmX.symmDiff (h𝒜 _ (measurableSet_subSigmaCarrier_iff.mp hB))) hsymm)

/-- Sharp repaired factor theorem for ambient-null-complete `G`-invariant sub-`σ`-algebras
`𝒜 ≤ mX`: when every `μ`-null subset of `X` belongs to `𝒜`, an arbitrary subset `A : Set X` belongs
to `𝒜` if and only if `A` agrees up to `μ`-measure `0` with the preimage of a measurable subset of
the factor. -/
theorem exists_factor_measurableSet_iff_of_measure_eq_zero {G : Type*} {X : Type u} [AddMonoid G]
    [mX : MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X]
    [ErgodicVAdd G X μ] (𝒜 : MeasurableSpace X) (h𝒜 : 𝒜 ≤ mX)
    (hinv : ∀ (g : G) (A : Set X), MeasurableSet[𝒜] A → MeasurableSet[𝒜] ((g +ᵥ ·) ⁻¹' A))
    (hnull : ∀ N : Set X, μ N = 0 → MeasurableSet[𝒜] N) :
    ∃ (Y : Type u) (_ : MeasurableSpace Y) (ν : Measure Y) (_ : IsProbabilityMeasure ν)
      (_ : AddAction G Y) (_ : MeasurableConstVAdd G Y) (_ : ErgodicVAdd G Y ν) (π : X → Y),
      IsFactorMap G μ ν π ∧
      ∀ A : Set X,
        MeasurableSet[𝒜] A ↔ ∃ B : Set Y, MeasurableSet B ∧ μ (A ∆ (π ⁻¹' B)) = 0 := by
  obtain ⟨hprob, hmeas_vadd, herg, hfactor⟩ := build_subSigmaCarrier_factor μ 𝒜 h𝒜 hinv
  exact ⟨SubSigmaCarrier 𝒜, inferInstance, subSigmaFactorMeasure μ 𝒜, hprob,
    inferInstance, hmeas_vadd, herg, toSubSigmaCarrier 𝒜, hfactor, fun _ ↦
    ⟨exists_preimage_subSigma_of_measurableSet μ,
      fun ⟨_, hB, hsymm⟩ ↦ measurableSet_of_symmDiff_subSigma hB (hnull _ hsymm)⟩⟩

end SubSigmaFactor

end Papers.arxiv_2108_01302
