module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlie Vanaret, "Interval constraint
   programming for globally solving catalog-based categorical optimization", arXiv:2104.03652
   (arXiv:2104.03652v5), https://arxiv.org/abs/2104.03652, DOI:
   https://doi.org/10.1007/s10898-023-01362-0. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Topology.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.DenselyOrdered
public import Papers.arxiv_2104_03652.Defs

/-!
# Property-Space Reformulation, Multi-Catalog Reduction, and Global Attainment

Mathematical properties of the numerical property-space reformulation of mixed categorical
optimization problems (`arXiv:2104.03652v5`):

1. **Product-box compactness and interior**: Tychonoff compactness of arbitrary product boxes
   (`isCompact_coe_pi_nonemptyInterval`, `isCompact_coe_pi_interval`) and coordinatewise open-box
   interior in finite dimensions (`interior_coe_pi_nonemptyInterval`).
2. **Discrete-to-property global optimality and multi-categorical product reduction**: equivalence
   between discrete catalog global minimizers (`DiscreteCatalogProblem.IsDiscreteGlobalMin`,
   `DiscreteCatalogProblem.discreteGlobalMinVal`) and property-space global minimizers
   (`DiscreteCatalogProblem.isDiscreteGlobalMin_iff_isGlobalMin`,
   `DiscreteCatalogProblem.discreteGlobalMinVal_eq_globalMinVal`), together with the Cartesian
   product reduction (`multiBoxY`, `multiCategoricalProblem`) for multiple non-mutually exclusive
   categorical variables.
3. **Compactness of the feasible set and global attainment**: compactness of `P.feasibleSet`
   (`MixedCategoricalProblem.isCompact_feasibleSet`) and Weierstrass global minimum attainment
   (`MixedCategoricalProblem.exists_isGlobalMin_of_nonempty`).

## Main declarations

- `isCompact_coe_pi_nonemptyInterval`, `interior_coe_pi_nonemptyInterval`,
  `isCompact_coe_pi_interval`.
- `DiscreteCatalogProblem.IsDiscreteGlobalMin`, `DiscreteCatalogProblem.discreteGlobalMinVal`,
  `DiscreteCatalogProblem.isDiscreteGlobalMin_iff_isGlobalMin`,
  `DiscreteCatalogProblem.exists_isDiscreteGlobalMin_iff_exists_isGlobalMin`,
  `DiscreteCatalogProblem.discreteGlobalMinVal_eq_globalMinVal`, `multiBoxY`,
  `multiCategoricalProblem`, `isGlobalMin_multiCategoricalProblem_symm_iff`,
  `globalMinVal_multiCategoricalProblem`.
- `MixedCategoricalProblem.isCompact_feasibleSet`,
  `MixedCategoricalProblem.continuousOn_obj_feasibleSet`,
  `MixedCategoricalProblem.exists_isGlobalMin_of_nonempty`.

## Source correspondence

Anchored to `Vanaret.tex` (`arXiv:2104.03652v5`):

- `\label{eq:original-problem}` (Sections 1.2, 1.4, 3.5): `isCompact_coe_pi_nonemptyInterval`,
  `interior_coe_pi_nonemptyInterval`, `isCompact_coe_pi_interval`,
  `DiscreteCatalogProblem.IsDiscreteGlobalMin`, `DiscreteCatalogProblem.discreteGlobalMinVal`,
  `DiscreteCatalogProblem.isDiscreteFeasible_iff_mem_and_isFeasible`,
  `DiscreteCatalogProblem.isDiscreteGlobalMin_iff_isGlobalMin`,
  `DiscreteCatalogProblem.exists_isDiscreteGlobalMin_iff_isGlobalMin`,
  `DiscreteCatalogProblem.exists_isDiscreteGlobalMin_iff_exists_isGlobalMin`,
  `DiscreteCatalogProblem.discreteGlobalMinVal_eq_globalMinVal`, `multiBoxY`,
  `multiCategoricalProblem`, `isFeasible_multiCategoricalProblem_symm_iff`,
  `isGlobalMin_multiCategoricalProblem_symm_iff`, `globalMinVal_multiCategoricalProblem`,
  `MixedCategoricalProblem.isCompact_feasibleSet`,
  `MixedCategoricalProblem.exists_isGlobalMin_of_nonempty`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_03652

open Function Set Optimization

/-! ### Part 1: Compactness and interior of product boxes in `ι → ℝ` -/

/-- Every nonempty closed box in `ι → ℝ` is compact in the product topology. -/
theorem isCompact_coe_pi_nonemptyInterval {ι : Type*} (B : NonemptyInterval (ι → ℝ)) :
    IsCompact (B : Set (ι → ℝ)) := by
  have hcoe : (B : Set (ι → ℝ)) = Set.univ.pi fun i ↦ Set.Icc (B.fst i) (B.snd i) := by
    rw [NonemptyInterval.coe_def, Set.pi_univ_Icc]
  rw [hcoe]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- For finite index types `ι`, the interior of a nonempty closed box `B` in `ι → ℝ` is the product
of coordinatewise open intervals `Set.Ioo (B.fst i) (B.snd i)`. -/
theorem interior_coe_pi_nonemptyInterval {ι : Type*} [Finite ι] (B : NonemptyInterval (ι → ℝ)) :
    interior (B : Set (ι → ℝ)) = Set.univ.pi fun i ↦ Set.Ioo (B.fst i) (B.snd i) := by
  rw [NonemptyInterval.coe_def, ← Set.pi_univ_Icc, interior_pi_set Set.finite_univ]
  simp [interior_Icc]

/-- Every closed box in `ι → ℝ` (empty or nonempty) is compact in the product topology. -/
theorem isCompact_coe_pi_interval {ι : Type*} (B : Interval (ι → ℝ)) :
    IsCompact (B : Set (ι → ℝ)) := by
  cases B with
  | bot => exact isCompact_empty
  | coe s => exact isCompact_coe_pi_nonemptyInterval s

/-! ### Part 2: Discrete-to-property global optimality and multi-catalog product reduction -/

namespace DiscreteCatalogProblem
variable {ιₓ ιᵧ κ γ : Type*} (D : DiscreteCatalogProblem ιₓ ιᵧ κ γ)

/-- Global optimality of a continuous vector `x : ιₓ → ℝ` and discrete catalog item `u : γ` for
`D`: discrete feasibility together with objective minimality over all discretely feasible pairs. -/
def IsDiscreteGlobalMin (x : ιₓ → ℝ) (u : γ) : Prop :=
  D.IsDiscreteFeasible x u ∧
    ∀ x' u', D.IsDiscreteFeasible x' u' → D.obj x (D.propMap u) ≤ D.obj x' (D.propMap u')

/-- Unfolded definition of `DiscreteCatalogProblem.IsDiscreteGlobalMin`. -/
theorem isDiscreteGlobalMin_def (x : ιₓ → ℝ) (u : γ) :
    D.IsDiscreteGlobalMin x u =
      (D.IsDiscreteFeasible x u ∧ ∀ x' u', D.IsDiscreteFeasible x' u' →
        D.obj x (D.propMap u) ≤ D.obj x' (D.propMap u')) := rfl

/-- Characterization of `DiscreteCatalogProblem.IsDiscreteGlobalMin` by feasibility and objective
minimality. -/
@[simp, grind =] theorem isDiscreteGlobalMin_iff {x : ιₓ → ℝ} {u : γ} :
    D.IsDiscreteGlobalMin x u ↔
      D.IsDiscreteFeasible x u ∧ ∀ x' u', D.IsDiscreteFeasible x' u' →
        D.obj x (D.propMap u) ≤ D.obj x' (D.propMap u') := Iff.rfl

/-- Extended-real global optimal value of the discrete catalog problem `D`, defined as the infimum
of `(D.obj p.1 (D.propMap p.2) : EReal)` over discretely feasible pairs `(x, u)`. -/
noncomputable def discreteGlobalMinVal : EReal :=
  sInf ((fun p : (ιₓ → ℝ) × γ ↦ (D.obj p.1 (D.propMap p.2) : EReal)) ''
    {p | D.IsDiscreteFeasible p.1 p.2})

/-- Unfolded `sInf` definition of `DiscreteCatalogProblem.discreteGlobalMinVal`. -/
theorem discreteGlobalMinVal_def :
    D.discreteGlobalMinVal =
      sInf ((fun p : (ιₓ → ℝ) × γ ↦ (D.obj p.1 (D.propMap p.2) : EReal)) ''
        {p | D.IsDiscreteFeasible p.1 p.2}) := rfl

/-- Discrete feasibility of `(x, u)` holds if and only if `u ∈ D.items` and `(x, D.propMap u)` is
feasible in the associated property-space problem `D.toMixedProblem`. -/
theorem isDiscreteFeasible_iff_mem_and_isFeasible {x : ιₓ → ℝ} {u : γ} :
    D.IsDiscreteFeasible x u ↔ u ∈ D.items ∧ D.toMixedProblem.IsFeasible x (D.propMap u) := by
  refine ⟨fun h ↦ ⟨(D.isDiscreteFeasible_iff.1 h).2.2.2, D.isDiscreteFeasible_imp_isFeasible h⟩,
    fun ⟨hu, hfeas⟩ ↦ ?_⟩
  rw [MixedCategoricalProblem.isFeasible_iff,
    MixedCategoricalProblem.isConstraintFeasible_iff] at hfeas
  simp only [toMixedProblem_boxX, toMixedProblem_boxY, toMixedProblem_cLo, toMixedProblem_cHi,
    toMixedProblem_constr] at hfeas
  exact D.isDiscreteFeasible_iff.2 ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, hu⟩

/-- Exact equivalence between discrete global optimality of `(x, u)` for `D` and catalog membership
`u ∈ D.items` paired with property-space global optimality of `(x, D.propMap u)` for
`D.toMixedProblem`. -/
theorem isDiscreteGlobalMin_iff_isGlobalMin {x : ιₓ → ℝ} {u : γ} :
    D.IsDiscreteGlobalMin x u ↔ u ∈ D.items ∧ D.toMixedProblem.IsGlobalMin x (D.propMap u) := by
  rw [isDiscreteGlobalMin_iff, MixedCategoricalProblem.isGlobalMin_iff,
    isDiscreteFeasible_iff_mem_and_isFeasible]
  refine ⟨fun ⟨⟨hu, hfeas⟩, hmin⟩ ↦ ⟨hu, hfeas, fun x' y' hy' ↦ ?_⟩,
    fun ⟨hu, hfeas, hmin⟩ ↦ ⟨⟨hu, hfeas⟩, fun x' u' hu' ↦ ?_⟩⟩
  · obtain ⟨u', hu', rfl⟩ := D.exists_isDiscreteFeasible_iff_isFeasible.2 hy'
    simpa only [toMixedProblem_obj] using hmin x' u' hu'
  · simpa only [toMixedProblem_obj] using
      hmin x' (D.propMap u') (D.isDiscreteFeasible_imp_isFeasible hu')

/-- Fiberwise global-minimizer correspondence: `(x, y)` is a global minimizer of `D.toMixedProblem`
if and only if `y = D.propMap u` for some discrete global minimizer `(x, u)` of `D`. -/
theorem exists_isDiscreteGlobalMin_iff_isGlobalMin {x : ιₓ → ℝ} {y : ιᵧ → ℝ} :
    (∃ u, D.IsDiscreteGlobalMin x u ∧ D.propMap u = y) ↔ D.toMixedProblem.IsGlobalMin x y := by
  refine ⟨fun ⟨u, hu, hy⟩ ↦ hy ▸ (D.isDiscreteGlobalMin_iff_isGlobalMin.1 hu).2, fun hmin ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := D.exists_isDiscreteFeasible_iff_isFeasible.2 hmin.1
  exact ⟨u, D.isDiscreteGlobalMin_iff_isGlobalMin.2
    ⟨(D.isDiscreteFeasible_iff.1 hu).2.2.2, hmin⟩, rfl⟩

/-- Existence of a discrete global minimizer for `D` is equivalent to existence of a property-space
global minimizer for `D.toMixedProblem`. -/
theorem exists_isDiscreteGlobalMin_iff_exists_isGlobalMin :
    (∃ x u, D.IsDiscreteGlobalMin x u) ↔ ∃ x y, D.toMixedProblem.IsGlobalMin x y := by
  refine ⟨fun ⟨x, u, h⟩ ↦ ⟨x, D.propMap u, (D.isDiscreteGlobalMin_iff_isGlobalMin.1 h).2⟩, ?_⟩
  rintro ⟨x, y, h⟩; obtain ⟨u, hu, _⟩ := D.exists_isDiscreteGlobalMin_iff_isGlobalMin.2 h
  exact ⟨x, u, hu⟩

/-- Extended-real global optimal value preservation between the discrete catalog problem `D` and
its property-space reformulation `D.toMixedProblem`. -/
theorem discreteGlobalMinVal_eq_globalMinVal :
    D.discreteGlobalMinVal = D.toMixedProblem.globalMinVal := by
  rw [discreteGlobalMinVal_def, MixedCategoricalProblem.globalMinVal_def]; congr 1; ext v
  simp only [mem_image, mem_ofPred_eq, Prod.exists, MixedCategoricalProblem.mem_feasibleSet_iff,
    toMixedProblem_obj]
  refine ⟨fun ⟨x, u, hdu, hv⟩ ↦ ⟨x, D.propMap u, D.isDiscreteFeasible_imp_isFeasible hdu, hv⟩, ?_⟩
  rintro ⟨x, y, hxy, rfl⟩
  obtain ⟨u, hdu, rfl⟩ := D.exists_isDiscreteFeasible_iff_isFeasible.2 hxy
  exact ⟨x, u, hdu, rfl⟩

/-- Any discrete global minimizer `(x, u)` attains `D.discreteGlobalMinVal`. -/
theorem discreteGlobalMinVal_eq_coe_of_isDiscreteGlobalMin {x : ιₓ → ℝ} {u : γ}
    (h : D.IsDiscreteGlobalMin x u) :
    D.discreteGlobalMinVal = (D.obj x (D.propMap u) : EReal) := by
  rw [D.discreteGlobalMinVal_eq_globalMinVal,
    D.toMixedProblem.globalMinVal_eq_coe_of_isGlobalMin
      (D.isDiscreteGlobalMin_iff_isGlobalMin.1 h).2, toMixedProblem_obj]

end DiscreteCatalogProblem

section MultiCatalogReduction
variable {ιₓ ιᵧ κ m : Type*}

/-- Flattened property box in `m × ιᵧ → ℝ` combining a family `boxY : m → NonemptyInterval (ιᵧ → ℝ)`
of property bounds for `m` categorical variables sharing property index type `ιᵧ`. -/
def multiBoxY (boxY : m → NonemptyInterval (ιᵧ → ℝ)) : NonemptyInterval (m × ιᵧ → ℝ) :=
  ⟨⟨fun p ↦ (boxY p.1).fst p.2, fun p ↦ (boxY p.1).snd p.2⟩, fun p ↦ (boxY p.1).fst_le_snd p.2⟩

/-- Unfolded endpoint definition of `multiBoxY`. -/
theorem multiBoxY_def (boxY : m → NonemptyInterval (ιᵧ → ℝ)) :
    multiBoxY boxY =
      ⟨⟨fun p ↦ (boxY p.1).fst p.2, fun p ↦ (boxY p.1).snd p.2⟩,
        fun p ↦ (boxY p.1).fst_le_snd p.2⟩ := rfl

/-- Lower endpoint evaluation of `multiBoxY`. -/
@[simp] theorem fst_multiBoxY (boxY : m → NonemptyInterval (ιᵧ → ℝ)) (p : m × ιᵧ) :
    (multiBoxY boxY).fst p = (boxY p.1).fst p.2 := rfl

/-- Upper endpoint evaluation of `multiBoxY`. -/
@[simp] theorem snd_multiBoxY (boxY : m → NonemptyInterval (ιᵧ → ℝ)) (p : m × ιᵧ) :
    (multiBoxY boxY).snd p = (boxY p.1).snd p.2 := rfl

/-- Membership in `multiBoxY boxY` holds if and only if each curried property slice belongs to its
individual box `boxY a`. -/
@[simp, grind =] theorem mem_multiBoxY_iff {boxY : m → NonemptyInterval (ιᵧ → ℝ)}
    {y : m × ιᵧ → ℝ} :
    y ∈ multiBoxY boxY ↔ ∀ a : m, Equiv.curry m ιᵧ ℝ y a ∈ boxY a := by
  simp only [NonemptyInterval.mem_def, Pi.le_def, Prod.forall, fst_multiBoxY, snd_multiBoxY,
    Equiv.curry_apply]
  exact ⟨fun ⟨hl, hu⟩ a ↦ ⟨hl a, hu a⟩, fun h ↦ ⟨fun a ↦ (h a).1, fun a ↦ (h a).2⟩⟩

/-- Uncurried membership of `Y : m → ιᵧ → ℝ` in `multiBoxY boxY` is componentwise membership
`∀ a, Y a ∈ boxY a`. -/
theorem symm_curry_mem_multiBoxY_iff {boxY : m → NonemptyInterval (ιᵧ → ℝ)}
    {Y : m → ιᵧ → ℝ} :
    (Equiv.curry m ιᵧ ℝ).symm Y ∈ multiBoxY boxY ↔ ∀ a : m, Y a ∈ boxY a := by
  rw [mem_multiBoxY_iff, Equiv.apply_symm_apply]

section FintypeMulti
variable [Fintype m] [DecidableEq m]

/-- Single-variable `MixedCategoricalProblem` over product property space `m × ιᵧ → ℝ` representing
`m` non-mutually exclusive categorical variables with catalogs `C : m → Finset (ιᵧ → ℝ)`. -/
noncomputable def multiCategoricalProblem
    (boxX : NonemptyInterval (ιₓ → ℝ)) (boxY : m → NonemptyInterval (ιᵧ → ℝ))
    (obj : (ιₓ → ℝ) → (m → ιᵧ → ℝ) → ℝ) (constr : (ιₓ → ℝ) → (m → ιᵧ → ℝ) → (κ → ℝ))
    (cLo cHi : κ → ℝ) (C : m → Finset (ιᵧ → ℝ)) :
    MixedCategoricalProblem ιₓ (m × ιᵧ) κ :=
  { boxX := boxX, boxY := multiBoxY boxY, obj := fun x y ↦ obj x (Equiv.curry m ιᵧ ℝ y),
    constr := fun x y ↦ constr x (Equiv.curry m ιᵧ ℝ y), cLo := cLo, cHi := cHi,
    catalog := multiCatalog C }

/-- Unfolded construction of `multiCategoricalProblem`. -/
theorem multiCategoricalProblem_def
    (boxX : NonemptyInterval (ιₓ → ℝ)) (boxY : m → NonemptyInterval (ιᵧ → ℝ))
    (obj : (ιₓ → ℝ) → (m → ιᵧ → ℝ) → ℝ) (constr : (ιₓ → ℝ) → (m → ιᵧ → ℝ) → (κ → ℝ))
    (cLo cHi : κ → ℝ) (C : m → Finset (ιᵧ → ℝ)) :
    multiCategoricalProblem boxX boxY obj constr cLo cHi C =
      { boxX := boxX, boxY := multiBoxY boxY, obj := fun x y ↦ obj x (Equiv.curry m ιᵧ ℝ y),
        constr := fun x y ↦ constr x (Equiv.curry m ιᵧ ℝ y), cLo := cLo, cHi := cHi,
        catalog := multiCatalog C } := rfl

/-- Feasibility in `multiCategoricalProblem` of `(x, (Equiv.curry m ιᵧ ℝ).symm Y)` is equivalent to
simultaneous continuous, componentwise property-box, nonlinear, and componentwise catalog
feasibility of `(x, Y)`. -/
theorem isFeasible_multiCategoricalProblem_symm_iff
    {boxX : NonemptyInterval (ιₓ → ℝ)} {boxY : m → NonemptyInterval (ιᵧ → ℝ)}
    {obj : (ιₓ → ℝ) → (m → ιᵧ → ℝ) → ℝ} {constr : (ιₓ → ℝ) → (m → ιᵧ → ℝ) → (κ → ℝ)}
    {cLo cHi : κ → ℝ} {C : m → Finset (ιᵧ → ℝ)} {x : ιₓ → ℝ} {Y : m → ιᵧ → ℝ} :
    (multiCategoricalProblem boxX boxY obj constr cLo cHi C).IsFeasible
        x ((Equiv.curry m ιᵧ ℝ).symm Y) ↔
      x ∈ boxX ∧ (∀ a, Y a ∈ boxY a) ∧
        (∀ k, cLo k ≤ constr x Y k ∧ constr x Y k ≤ cHi k) ∧ (∀ a, Y a ∈ C a) := by
  rw [MixedCategoricalProblem.isFeasible_iff, MixedCategoricalProblem.isConstraintFeasible_iff,
    multiCategoricalProblem_def]
  simp only [symm_curry_mem_multiBoxY_iff, Equiv.apply_symm_apply, mem_multiCatalog_iff]; rfl

/-- Global optimality equivalence for `m` independent categorical variables reduced to a single
catalog `multiCatalog C` via `Equiv.curry m ιᵧ ℝ`. -/
theorem isGlobalMin_multiCategoricalProblem_symm_iff
    {boxX : NonemptyInterval (ιₓ → ℝ)} {boxY : m → NonemptyInterval (ιᵧ → ℝ)}
    {obj : (ιₓ → ℝ) → (m → ιᵧ → ℝ) → ℝ} {constr : (ιₓ → ℝ) → (m → ιᵧ → ℝ) → (κ → ℝ)}
    {cLo cHi : κ → ℝ} {C : m → Finset (ιᵧ → ℝ)} {x : ιₓ → ℝ} {Y : m → ιᵧ → ℝ} :
    (multiCategoricalProblem boxX boxY obj constr cLo cHi C).IsGlobalMin
        x ((Equiv.curry m ιᵧ ℝ).symm Y) ↔
      (x ∈ boxX ∧ (∀ a, Y a ∈ boxY a) ∧
        (∀ k, cLo k ≤ constr x Y k ∧ constr x Y k ≤ cHi k) ∧ (∀ a, Y a ∈ C a)) ∧
      ∀ x' (Y' : m → ιᵧ → ℝ),
        (x' ∈ boxX ∧ (∀ a, Y' a ∈ boxY a) ∧
          (∀ k, cLo k ≤ constr x' Y' k ∧ constr x' Y' k ≤ cHi k) ∧ (∀ a, Y' a ∈ C a)) →
        obj x Y ≤ obj x' Y' := by
  rw [MixedCategoricalProblem.isGlobalMin_iff, isFeasible_multiCategoricalProblem_symm_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x' Y' hY' ↦ ?_, fun h x' y' hy' ↦ ?_⟩
  · simpa [multiCategoricalProblem_def] using
      h x' ((Equiv.curry m ιᵧ ℝ).symm Y') (isFeasible_multiCategoricalProblem_symm_iff.2 hY')
  · let Y' : m → ιᵧ → ℝ := Equiv.curry m ιᵧ ℝ y'
    have hy_eq : (Equiv.curry m ιᵧ ℝ).symm Y' = y' := Equiv.symm_apply_apply _ y'
    rw [← hy_eq, isFeasible_multiCategoricalProblem_symm_iff] at hy'
    simpa [multiCategoricalProblem_def, Y'] using h x' Y' hy'

/-- Extended-real global optimal value identity for the multi-categorical Cartesian product
reduction `multiCategoricalProblem`. -/
theorem globalMinVal_multiCategoricalProblem
    (boxX : NonemptyInterval (ιₓ → ℝ)) (boxY : m → NonemptyInterval (ιᵧ → ℝ))
    (obj : (ιₓ → ℝ) → (m → ιᵧ → ℝ) → ℝ) (constr : (ιₓ → ℝ) → (m → ιᵧ → ℝ) → (κ → ℝ))
    (cLo cHi : κ → ℝ) (C : m → Finset (ιᵧ → ℝ)) :
    (multiCategoricalProblem boxX boxY obj constr cLo cHi C).globalMinVal =
      sInf ((fun p : (ιₓ → ℝ) × (m → ιᵧ → ℝ) ↦ (obj p.1 p.2 : EReal)) ''
        {p | p.1 ∈ boxX ∧ (∀ a, p.2 a ∈ boxY a) ∧
          (∀ k, cLo k ≤ constr p.1 p.2 k ∧ constr p.1 p.2 k ≤ cHi k) ∧ (∀ a, p.2 a ∈ C a)}) := by
  rw [MixedCategoricalProblem.globalMinVal_def]; congr 1; ext v
  simp only [mem_image, MixedCategoricalProblem.mem_feasibleSet_iff, mem_ofPred_eq, Prod.exists]
  refine ⟨?_, fun ⟨x, Y, hfeas, hv⟩ ↦ ⟨x, (Equiv.curry m ιᵧ ℝ).symm Y,
    isFeasible_multiCategoricalProblem_symm_iff.2 hfeas, by simpa [multiCategoricalProblem_def]⟩⟩
  rintro ⟨x, y, hfeas, rfl⟩
  let Y : m → ιᵧ → ℝ := Equiv.curry m ιᵧ ℝ y
  have hy_eq : (Equiv.curry m ιᵧ ℝ).symm Y = y := Equiv.symm_apply_apply _ y
  rw [← hy_eq, isFeasible_multiCategoricalProblem_symm_iff] at hfeas
  exact ⟨x, Y, hfeas, rfl⟩

end FintypeMulti
end MultiCatalogReduction

/-! ### Part 3: Compactness of feasible set and global attainment -/

namespace MixedCategoricalProblem
variable {ιₓ ιᵧ κ : Type*} (P : MixedCategoricalProblem ιₓ ιᵧ κ)

private lemma isClosed_feasibleSlice {y : ιᵧ → ℝ}
    (hy : ∀ k, ContinuousOn (fun x ↦ P.constr x y k) P.boxX) :
    IsClosed {x : ιₓ → ℝ | x ∈ P.boxX ∧ y ∈ P.boxY ∧ P.IsConstraintFeasible x y} := by
  by_cases hyB : y ∈ P.boxY
  · have hset : {x : ιₓ → ℝ | x ∈ P.boxX ∧ y ∈ P.boxY ∧ P.IsConstraintFeasible x y} =
        (P.boxX : Set (ιₓ → ℝ)) ∩ ⋂ k : κ, (P.boxX : Set (ιₓ → ℝ)) ∩
          (fun x ↦ P.constr x y k) ⁻¹' Set.Icc (P.cLo k) (P.cHi k) := by
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_Icc, SetLike.mem_coe,
        hyB, true_and, isConstraintFeasible_iff]
      exact ⟨fun ⟨hx, hc⟩ ↦ ⟨hx, fun k ↦ ⟨hx, hc k⟩⟩, fun ⟨hx, hc⟩ ↦ ⟨hx, fun k ↦ (hc k).2⟩⟩
    have hbox : IsClosed (P.boxX : Set (ιₓ → ℝ)) := by
      rw [NonemptyInterval.coe_def]; exact isClosed_Icc
    rw [hset]
    exact hbox.inter
      (isClosed_iInter fun k ↦ (hy k).preimage_isClosed_of_isClosed hbox isClosed_Icc)
  · have hemp : {x : ιₓ → ℝ | x ∈ P.boxX ∧ y ∈ P.boxY ∧ P.IsConstraintFeasible x y} = ∅ := by
      ext x; simp [hyB]
    exact hemp ▸ isClosed_empty

/-- For arbitrary continuous, property, and constraint index types, if each constraint slice
`x ↦ P.constr x y k` is continuous on `P.boxX` for every catalog item `y ∈ P.catalog`, then the
mixed categorical feasible region `P.feasibleSet` is compact. -/
theorem isCompact_feasibleSet
    (hconstr : ∀ y ∈ P.catalog, ∀ k, ContinuousOn (fun x ↦ P.constr x y k) P.boxX) :
    IsCompact P.feasibleSet := by
  have hdecomp : P.feasibleSet = ⋃ y ∈ P.catalog,
      {x : ιₓ → ℝ | x ∈ P.boxX ∧ y ∈ P.boxY ∧ P.IsConstraintFeasible x y} ×ˢ
        ({y} : Set (ιᵧ → ℝ)) := by
    ext ⟨x, y⟩; simp [mem_feasibleSet_iff, isFeasible_iff, and_comm, and_left_comm]
  rw [hdecomp]
  refine P.catalog.finite_toSet.isCompact_biUnion fun y hy ↦
    ((isCompact_coe_pi_nonemptyInterval P.boxX).of_isClosed_subset
      (P.isClosed_feasibleSlice (hconstr y hy))
      fun _ hx ↦ hx.1).prod isCompact_singleton

/-- If `x ↦ P.obj x y` is continuous on `P.boxX` for each catalog item `y ∈ P.catalog`, then the
joint objective `(x, y) ↦ P.obj x y` is continuous on `P.feasibleSet` (without requiring continuity
with respect to the categorical property vector `y`). -/
theorem continuousOn_obj_feasibleSet
    (hobj : ∀ y ∈ P.catalog, ContinuousOn (fun x ↦ P.obj x y) P.boxX) :
    ContinuousOn (fun z : (ιₓ → ℝ) × (ιᵧ → ℝ) ↦ P.obj z.1 z.2) P.feasibleSet := by
  have hbox : IsClosed (P.boxX : Set (ιₓ → ℝ)) := by
    rw [NonemptyInterval.coe_def]; exact isClosed_Icc
  suffices hsup : ∀ C : Finset (ιᵧ → ℝ), (∀ y ∈ C, ContinuousOn (fun x ↦ P.obj x y) P.boxX) →
      ContinuousOn (fun z : (ιₓ → ℝ) × (ιᵧ → ℝ) ↦ P.obj z.1 z.2)
        ((P.boxX : Set (ιₓ → ℝ)) ×ˢ (C : Set (ιᵧ → ℝ))) ∧
      IsClosed ((P.boxX : Set (ιₓ → ℝ)) ×ˢ (C : Set (ιᵧ → ℝ))) by
    refine (hsup P.catalog hobj).1.mono fun ⟨x, y⟩ hxy ↦ ?_
    rw [mem_feasibleSet_iff, isFeasible_iff] at hxy; exact ⟨hxy.1, hxy.2.2.2⟩
  intro C; classical
  induction C using Finset.induction with
  | empty => intro _; simp [continuousOn_empty]
  | insert y₀ S hy₀ ih =>
    intro hC
    obtain ⟨hS_cont, hS_closed⟩ := ih fun y hy ↦ hC y (Finset.mem_insert_of_mem hy)
    have hy₀_closed : IsClosed ((P.boxX : Set (ιₓ → ℝ)) ×ˢ ({y₀} : Set (ιᵧ → ℝ))) :=
      hbox.prod isClosed_singleton
    have hproj : ContinuousOn (fun z : (ιₓ → ℝ) × (ιᵧ → ℝ) ↦ P.obj z.1 y₀)
        ((P.boxX : Set (ιₓ → ℝ)) ×ˢ ({y₀} : Set (ιᵧ → ℝ))) :=
      (hC y₀ (Finset.mem_insert_self y₀ S)).comp continuousOn_fst fun _ hz ↦ hz.1
    have hy₀_cont : ContinuousOn (fun z : (ιₓ → ℝ) × (ιᵧ → ℝ) ↦ P.obj z.1 z.2)
        ((P.boxX : Set (ιₓ → ℝ)) ×ˢ ({y₀} : Set (ιᵧ → ℝ))) :=
      hproj.congr fun z hz ↦ congrArg (P.obj z.1) (mem_singleton_iff.1 hz.2)
    rw [Finset.coe_insert, insert_eq, prod_union]
    exact ⟨hy₀_cont.union_of_isClosed hS_cont hy₀_closed hS_closed, hy₀_closed.union hS_closed⟩

/-- Weierstrass global minimum attainment for mixed categorical optimization: whenever
`P.feasibleSet` is nonempty and the objective and constraints are continuous in `x` on `P.boxX` for
each catalog item `y ∈ P.catalog`, `P` admits a global minimizer `(x, y)` attaining
`P.globalMinVal = (P.obj x y : EReal)`. -/
theorem exists_isGlobalMin_of_nonempty (hne : P.feasibleSet.Nonempty)
    (hobj : ∀ y ∈ P.catalog, ContinuousOn (fun x ↦ P.obj x y) P.boxX)
    (hconstr : ∀ y ∈ P.catalog, ∀ k, ContinuousOn (fun x ↦ P.constr x y k) P.boxX) :
    ∃ x y, P.IsGlobalMin x y ∧ P.globalMinVal = (P.obj x y : EReal) := by
  obtain ⟨⟨x, y⟩, hxy, hmin⟩ :=
    (P.isCompact_feasibleSet hconstr).exists_isMinOn hne (P.continuousOn_obj_feasibleSet hobj)
  have hgmin : P.IsGlobalMin x y := P.isGlobalMin_iff.2 ⟨P.mem_feasibleSet_iff.1 hxy,
    fun x' y' h' ↦ isMinOn_iff.1 hmin (x', y') (P.mem_feasibleSet_iff.2 h')⟩
  exact ⟨x, y, hgmin, P.globalMinVal_eq_coe_of_isGlobalMin hgmin⟩

end MixedCategoricalProblem

end Papers.arxiv_2104_03652
