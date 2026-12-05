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

public import PaperLib.Optimization.IntervalContractor.Basic
public import Mathlib.Data.EReal.Operations

/-!
# Mixed Categorical Optimization with Catalogs: Problem Formulation and CLUTCH Operator

Problem formulation, discrete-to-property catalog reductions, extended-real bound pruning, and the
`CLUTCH` (Catalog LookUp Then Convex Hull) contractor for mixed continuous-categorical global
optimization with finite catalogs (`arXiv:2104.03652v5`):

1. **Mixed categorical optimization problems**: the property-space formulation
   (`MixedCategoricalProblem`) over continuous variables `x : ιₓ → ℝ`, numerical categorical
   property variables `y : ιᵧ → ℝ`, two-sided nonlinear constraints `cLo ≤ constr x y ≤ cHi`, and
   finite property catalog `catalog : Finset (ιᵧ → ℝ)`, together with the discrete
   catalog-assignment formulation (`DiscreteCatalogProblem`) and its property-image equivalence
   (`exists_isDiscreteFeasible_iff_isFeasible`), multi-categorical Cartesian product catalogs
   (`multiCatalog`), extended-real global optimum value (`MixedCategoricalProblem.globalMinVal`),
   dynamic objective cutoff sets (`MixedCategoricalProblem.cutoffSet`), and extended-real bound
   pruning (`IsPrunedByBound`).
2. **Catalog LookUp Then Convex Hull (`CLUTCH`) contractor**: the property-box contractor
   (`clutch`), its lift to continuous-property product boxes (`clutchProd`), and the imperative
   catalog-scan loop (`clutchStep`, `clutchLoop`) together with its equivalence to `clutch`.

## Main declarations

- `MixedCategoricalProblem`, `MixedCategoricalProblem.initialBox`,
  `MixedCategoricalProblem.IsConstraintFeasible`, `MixedCategoricalProblem.constraintSet`,
  `MixedCategoricalProblem.catalogSet`, `MixedCategoricalProblem.IsFeasible`,
  `MixedCategoricalProblem.feasibleSet`, `MixedCategoricalProblem.feasibleSet_eq_inter`,
  `MixedCategoricalProblem.IsGlobalMin`, `MixedCategoricalProblem.globalMinVal`,
  `MixedCategoricalProblem.cutoffSet`, `DiscreteCatalogProblem`,
  `DiscreteCatalogProblem.toMixedProblem`, `DiscreteCatalogProblem.IsDiscreteFeasible`,
  `DiscreteCatalogProblem.exists_isDiscreteFeasible_iff_isFeasible`, `multiCatalog`,
  `mem_multiCatalog_iff`, `IsPrunedByBound`.
- `clutch`, `isContractor_clutch`, `clutchProd`, `clutchProd_prod`, `isContractor_clutchProd`,
  `clutchStep`, `clutchLoop`, `clutchLoop_cons`, `clutchLoop_eq_clutch`.
- `FrameworkState`, `MixedCategoricalProblem.initialState`, `FrameworkStrategies`, `frameworkStep`,
  `frameworkRun`, `FrameworkReachable`, `frameworkReachable_frameworkRun`.

## Source correspondence

Anchored to `Vanaret.tex` (`arXiv:2104.03652v5`):

- `\label{eq:original-problem}` (Section 1.2): `MixedCategoricalProblem`,
  `DiscreteCatalogProblem`, `DiscreteCatalogProblem.toMixedProblem`,
  `DiscreteCatalogProblem.IsDiscreteFeasible`,
  `DiscreteCatalogProblem.exists_isDiscreteFeasible_iff_isFeasible`, `multiCatalog`,
  `mem_multiCatalog_iff`, `MixedCategoricalProblem.initialBox`,
  `MixedCategoricalProblem.IsConstraintFeasible`, `MixedCategoricalProblem.constraintSet`,
  `MixedCategoricalProblem.catalogSet`, `MixedCategoricalProblem.IsFeasible`,
  `MixedCategoricalProblem.feasibleSet`, `MixedCategoricalProblem.feasibleSet_eq_inter`,
  `MixedCategoricalProblem.IsGlobalMin`, `MixedCategoricalProblem.globalMinVal`.
- `\label{sec:icp-framework}`, `\label{alg:framework}` (Section 3, Algorithm 2):
  `MixedCategoricalProblem.cutoffSet`, `IsPrunedByBound`, `lt_add_of_isPrunedByBound`,
  `notMem_cutoffSet_of_isPrunedByBound`, `FrameworkState`,
  `MixedCategoricalProblem.initialState`, `FrameworkStrategies`, `frameworkStep`, `frameworkRun`,
  `FrameworkReachable`, `frameworkReachable_frameworkRun`.
- `\label{sec:clutch}`, `\label{alg:clutch}` (Section 2, Algorithm 1): `clutch`,
  `isContractor_clutch`, `clutchProd`, `isContractor_clutchProd`, `clutchStep`, `clutchLoop`,
  `clutchLoop_cons`, `clutchLoop_eq_clutch`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_03652

open Function Set Optimization

/-! ### Part 1: Mixed categorical optimization problem and catalog reductions -/

/-- Mixed categorical optimization problem over continuous variables `x : ιₓ → ℝ`, numerical
categorical property variables `y : ιᵧ → ℝ`, constraint indices `κ`, and finite property catalog
`catalog : Finset (ιᵧ → ℝ)`. -/
@[ext]
structure MixedCategoricalProblem (ιₓ ιᵧ κ : Type*) where
  /-- Compact closed box domain for continuous variables `x`. -/
  boxX : NonemptyInterval (ιₓ → ℝ)
  /-- Compact closed box domain for categorical property variables `y`. -/
  boxY : NonemptyInterval (ιᵧ → ℝ)
  /-- Objective function `f(x, y)`. -/
  obj : (ιₓ → ℝ) → (ιᵧ → ℝ) → ℝ
  /-- Vector-valued inequality constraint map `c(x, y)`. -/
  constr : (ιₓ → ℝ) → (ιᵧ → ℝ) → (κ → ℝ)
  /-- Componentwise lower constraint bounds. -/
  cLo : κ → ℝ
  /-- Componentwise upper constraint bounds. -/
  cHi : κ → ℝ
  /-- Finite catalog of admissible categorical property vectors. -/
  catalog : Finset (ιᵧ → ℝ)

namespace MixedCategoricalProblem
section ProblemSets
variable {ιₓ ιᵧ κ : Type*} (P : MixedCategoricalProblem ιₓ ιᵧ κ)

/-- Initial joint search box `P.boxX × P.boxY` in `(ιₓ → ℝ) × (ιᵧ → ℝ)`. -/
def initialBox : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) :=
  Interval.prod (P.boxX : Interval (ιₓ → ℝ)) (P.boxY : Interval (ιᵧ → ℝ))
/-- Unfolded product representation of `MixedCategoricalProblem.initialBox`. -/
theorem initialBox_def :
    P.initialBox = Interval.prod (P.boxX : Interval (ιₓ → ℝ)) (P.boxY : Interval (ιᵧ → ℝ)) := rfl
@[simp, norm_cast] theorem coe_initialBox :
    (P.initialBox : Set ((ιₓ → ℝ) × (ιᵧ → ℝ))) =
      (P.boxX : Set (ιₓ → ℝ)) ×ˢ (P.boxY : Set (ιᵧ → ℝ)) := by
  rw [initialBox_def, Interval.coe_prod]; rfl
@[simp, grind =] theorem mem_initialBox_iff {z : (ιₓ → ℝ) × (ιᵧ → ℝ)} :
    z ∈ P.initialBox ↔ z.1 ∈ P.boxX ∧ z.2 ∈ P.boxY := by
  rw [initialBox_def, Interval.mem_prod_iff]; rfl
@[simp] theorem initialBox_ne_bot : P.initialBox ≠ ⊥ := by
  rw [initialBox_def, ne_eq, Interval.prod_eq_bot_iff, not_or]
  exact ⟨WithBot.coe_ne_bot, WithBot.coe_ne_bot⟩

/-- Two-sided nonlinear constraint feasibility `∀ k, P.cLo k ≤ P.constr x y k ≤ P.cHi k`. -/
def IsConstraintFeasible (x : ιₓ → ℝ) (y : ιᵧ → ℝ) : Prop :=
  ∀ k, P.cLo k ≤ P.constr x y k ∧ P.constr x y k ≤ P.cHi k
/-- Unfolded definition of `MixedCategoricalProblem.IsConstraintFeasible`. -/
theorem isConstraintFeasible_def (x : ιₓ → ℝ) (y : ιᵧ → ℝ) :
    P.IsConstraintFeasible x y =
      (∀ k, P.cLo k ≤ P.constr x y k ∧ P.constr x y k ≤ P.cHi k) := rfl
@[simp, grind =] theorem isConstraintFeasible_iff {x : ιₓ → ℝ} {y : ιᵧ → ℝ} :
    P.IsConstraintFeasible x y ↔
      ∀ k, P.cLo k ≤ P.constr x y k ∧ P.constr x y k ≤ P.cHi k := Iff.rfl

/-- Set of continuous-property pairs satisfying all two-sided inequality constraints of `P`. -/
def constraintSet : Set ((ιₓ → ℝ) × (ιᵧ → ℝ)) := {z | P.IsConstraintFeasible z.1 z.2}
/-- Unfolded set-builder definition of `MixedCategoricalProblem.constraintSet`. -/
theorem constraintSet_def : P.constraintSet = {z | P.IsConstraintFeasible z.1 z.2} := rfl
@[simp, grind =] theorem mem_constraintSet_iff {z : (ιₓ → ℝ) × (ιᵧ → ℝ)} :
    z ∈ P.constraintSet ↔ P.IsConstraintFeasible z.1 z.2 := Iff.rfl

/-- Set of continuous-property pairs whose property component belongs to `P.catalog`. -/
def catalogSet : Set ((ιₓ → ℝ) × (ιᵧ → ℝ)) := {z | z.2 ∈ P.catalog}
/-- Unfolded set-builder definition of `MixedCategoricalProblem.catalogSet`. -/
theorem catalogSet_def : P.catalogSet = {z | z.2 ∈ P.catalog} := rfl
@[simp, grind =] theorem mem_catalogSet_iff {z : (ιₓ → ℝ) × (ιᵧ → ℝ)} :
    z ∈ P.catalogSet ↔ z.2 ∈ P.catalog := Iff.rfl
/-- Product-set decomposition `P.catalogSet = Set.univ ×ˢ (P.catalog : Set (ιᵧ → ℝ))`. -/
theorem catalogSet_eq_univ_prod : P.catalogSet = Set.univ ×ˢ (P.catalog : Set (ιᵧ → ℝ)) := by
  ext z; simp

/-- Full feasibility of `(x, y)` for `P`: box bounds, two-sided inequality constraints, and catalog
membership. -/
def IsFeasible (x : ιₓ → ℝ) (y : ιᵧ → ℝ) : Prop :=
  x ∈ P.boxX ∧ y ∈ P.boxY ∧ P.IsConstraintFeasible x y ∧ y ∈ P.catalog
/-- Unfolded definition of `MixedCategoricalProblem.IsFeasible`. -/
theorem isFeasible_def (x : ιₓ → ℝ) (y : ιᵧ → ℝ) :
    P.IsFeasible x y = (x ∈ P.boxX ∧ y ∈ P.boxY ∧ P.IsConstraintFeasible x y ∧ y ∈ P.catalog) := rfl
@[simp, grind =] theorem isFeasible_iff {x : ιₓ → ℝ} {y : ιᵧ → ℝ} :
    P.IsFeasible x y ↔ x ∈ P.boxX ∧ y ∈ P.boxY ∧ P.IsConstraintFeasible x y ∧ y ∈ P.catalog :=
  Iff.rfl

/-- Feasible region of `P` in `(ιₓ → ℝ) × (ιᵧ → ℝ)`. -/
def feasibleSet : Set ((ιₓ → ℝ) × (ιᵧ → ℝ)) := {z | P.IsFeasible z.1 z.2}
/-- Unfolded set-builder definition of `MixedCategoricalProblem.feasibleSet`. -/
theorem feasibleSet_def : P.feasibleSet = {z | P.IsFeasible z.1 z.2} := rfl
@[simp, grind =] theorem mem_feasibleSet_iff {z : (ιₓ → ℝ) × (ιᵧ → ℝ)} :
    z ∈ P.feasibleSet ↔ P.IsFeasible z.1 z.2 := Iff.rfl
/-- Intersection decomposition of `P.feasibleSet` into initial box, inequality constraints, and
catalog constraint. -/
theorem feasibleSet_eq_inter :
    P.feasibleSet =
      (P.initialBox : Set ((ιₓ → ℝ) × (ιᵧ → ℝ))) ∩ P.constraintSet ∩ P.catalogSet := by
  ext ⟨x, y⟩; simp [and_assoc]

/-- Global optimality of `(x, y)` for `P`: feasibility together with objective minimality over all
feasible pairs. -/
def IsGlobalMin (x : ιₓ → ℝ) (y : ιᵧ → ℝ) : Prop :=
  P.IsFeasible x y ∧ ∀ x' y', P.IsFeasible x' y' → P.obj x y ≤ P.obj x' y'
/-- Unfolded definition of `MixedCategoricalProblem.IsGlobalMin`. -/
theorem isGlobalMin_def (x : ιₓ → ℝ) (y : ιᵧ → ℝ) :
    P.IsGlobalMin x y =
      (P.IsFeasible x y ∧ ∀ x' y', P.IsFeasible x' y' → P.obj x y ≤ P.obj x' y') := rfl
@[simp, grind =] theorem isGlobalMin_iff {x : ιₓ → ℝ} {y : ιᵧ → ℝ} :
    P.IsGlobalMin x y ↔
      P.IsFeasible x y ∧ ∀ x' y', P.IsFeasible x' y' → P.obj x y ≤ P.obj x' y' := Iff.rfl

/-- Extended-real global optimal value of `P`, defined as the infimum of `(P.obj z.1 z.2 : EReal)`
over `z ∈ P.feasibleSet` (equal to `⊤` when `P.feasibleSet = ∅`). -/
noncomputable def globalMinVal : EReal :=
  sInf ((fun z : (ιₓ → ℝ) × (ιᵧ → ℝ) ↦ (P.obj z.1 z.2 : EReal)) '' P.feasibleSet)
/-- Unfolded `sInf` definition of `MixedCategoricalProblem.globalMinVal`. -/
theorem globalMinVal_def :
    P.globalMinVal =
      sInf ((fun z : (ιₓ → ℝ) × (ιᵧ → ℝ) ↦ (P.obj z.1 z.2 : EReal)) '' P.feasibleSet) := rfl
/-- When `P` has no feasible point, its extended-real global minimum value is `⊤`. -/
theorem globalMinVal_eq_top_of_empty (h : P.feasibleSet = ∅) : P.globalMinVal = ⊤ := by
  rw [globalMinVal_def, h, image_empty, sInf_empty]
/-- Every feasible pair `(x, y)` yields an upper bound `(P.obj x y : EReal)` on `P.globalMinVal`. -/
theorem globalMinVal_le_of_isFeasible {x : ιₓ → ℝ} {y : ιᵧ → ℝ} (h : P.IsFeasible x y) :
    P.globalMinVal ≤ (P.obj x y : EReal) := sInf_le ⟨(x, y), h, rfl⟩
/-- Greatest-lower-bound characterization of `P.globalMinVal`. -/
theorem le_globalMinVal_iff {b : EReal} :
    b ≤ P.globalMinVal ↔ ∀ x y, P.IsFeasible x y → b ≤ (P.obj x y : EReal) := by
  rw [globalMinVal_def, le_sInf_iff]
  refine ⟨fun h x y hxy ↦ h _ ⟨(x, y), hxy, rfl⟩, ?_⟩
  rintro h _ ⟨⟨x, y⟩, hxy, rfl⟩; exact h x y hxy
/-- Any global minimizer `(x, y)` attains `P.globalMinVal = (P.obj x y : EReal)`. -/
theorem globalMinVal_eq_coe_of_isGlobalMin {x : ιₓ → ℝ} {y : ιᵧ → ℝ} (h : P.IsGlobalMin x y) :
    P.globalMinVal = (P.obj x y : EReal) :=
  le_antisymm (P.globalMinVal_le_of_isFeasible h.1)
    (P.le_globalMinVal_iff.2 fun x' y' h' ↦ EReal.coe_le_coe_iff.2 (h.2 x' y' h'))

/-- Dynamic objective cutoff set `{z | ((P.obj z.1 z.2 + ε : ℝ) : EReal) ≤ ub}` enforcing
`f(x, y) ≤ ub - ε` when `ub` is finite and imposing no restriction when `ub = ⊤`. -/
def cutoffSet (ub : EReal) (ε : ℝ) : Set ((ιₓ → ℝ) × (ιᵧ → ℝ)) :=
  {z | ((P.obj z.1 z.2 + ε : ℝ) : EReal) ≤ ub}
/-- Unfolded set-builder definition of `MixedCategoricalProblem.cutoffSet`. -/
theorem cutoffSet_def (ub : EReal) (ε : ℝ) :
    P.cutoffSet ub ε = {z | ((P.obj z.1 z.2 + ε : ℝ) : EReal) ≤ ub} := rfl
@[grind =] theorem mem_cutoffSet_iff {ub : EReal} {ε : ℝ} {z : (ιₓ → ℝ) × (ιᵧ → ℝ)} :
    z ∈ P.cutoffSet ub ε ↔ ((P.obj z.1 z.2 + ε : ℝ) : EReal) ≤ ub := Iff.rfl
@[simp] theorem cutoffSet_top (ε : ℝ) : P.cutoffSet ⊤ ε = Set.univ := by ext z; simp [cutoffSet_def]
@[simp] theorem cutoffSet_bot (ε : ℝ) : P.cutoffSet ⊥ ε = ∅ := by ext z; simp [cutoffSet_def]
@[simp, grind =] theorem mem_cutoffSet_coe {r ε : ℝ} {z : (ιₓ → ℝ) × (ιᵧ → ℝ)} :
    z ∈ P.cutoffSet (r : EReal) ε ↔ P.obj z.1 z.2 ≤ r - ε := by
  rw [mem_cutoffSet_iff, EReal.coe_le_coe_iff, le_sub_iff_add_le]
/-- Monotonicity of `P.cutoffSet ub ε` with respect to the incumbent upper bound `ub`. -/
theorem cutoffSet_mono_ub {ub₁ ub₂ : EReal} (h : ub₁ ≤ ub₂) (ε : ℝ) :
    P.cutoffSet ub₁ ε ⊆ P.cutoffSet ub₂ ε := fun _ hz ↦ hz.trans h

end ProblemSets
end MixedCategoricalProblem

/-! ### Discrete categorical catalog formulation and multi-categorical reduction -/

/-- Mixed optimization problem over continuous variables `x : ιₓ → ℝ` and a discrete categorical
variable `u : γ` selected from a finite set `items : Finset γ` with numerical property map
`propMap : γ → (ιᵧ → ℝ)`. -/
@[ext]
structure DiscreteCatalogProblem (ιₓ ιᵧ κ γ : Type*) where
  /-- Compact closed box domain for continuous variables `x`. -/
  boxX : NonemptyInterval (ιₓ → ℝ)
  /-- Compact closed box domain for categorical property vectors `y = propMap u`. -/
  boxY : NonemptyInterval (ιᵧ → ℝ)
  /-- Objective function `f(x, y)` evaluated on continuous variables and item properties. -/
  obj : (ιₓ → ℝ) → (ιᵧ → ℝ) → ℝ
  /-- Vector-valued inequality constraint map `c(x, y)`. -/
  constr : (ιₓ → ℝ) → (ιᵧ → ℝ) → (κ → ℝ)
  /-- Componentwise lower constraint bounds. -/
  cLo : κ → ℝ
  /-- Componentwise upper constraint bounds. -/
  cHi : κ → ℝ
  /-- Finite catalog of discrete categorical items. -/
  items : Finset γ
  /-- Numerical property map sending each categorical item `u : γ` to its property vector. -/
  propMap : γ → (ιᵧ → ℝ)

namespace DiscreteCatalogProblem
variable {ιₓ ιᵧ κ γ : Type*} (D : DiscreteCatalogProblem ιₓ ιᵧ κ γ)

/-- Property-space `MixedCategoricalProblem` associated to `D` with catalog
`D.items.image D.propMap`. -/
noncomputable def toMixedProblem : MixedCategoricalProblem ιₓ ιᵧ κ :=
  { boxX := D.boxX, boxY := D.boxY, obj := D.obj, constr := D.constr,
    cLo := D.cLo, cHi := D.cHi, catalog := by classical exact D.items.image D.propMap }

@[simp] theorem toMixedProblem_boxX : D.toMixedProblem.boxX = D.boxX := rfl
@[simp] theorem toMixedProblem_boxY : D.toMixedProblem.boxY = D.boxY := rfl
@[simp] theorem toMixedProblem_obj : D.toMixedProblem.obj = D.obj := rfl
@[simp] theorem toMixedProblem_constr : D.toMixedProblem.constr = D.constr := rfl
@[simp] theorem toMixedProblem_cLo : D.toMixedProblem.cLo = D.cLo := rfl
@[simp] theorem toMixedProblem_cHi : D.toMixedProblem.cHi = D.cHi := rfl
@[simp] theorem toMixedProblem_catalog [DecidableEq (ιᵧ → ℝ)] :
    D.toMixedProblem.catalog = D.items.image D.propMap := by ext y; unfold toMixedProblem; simp
/-- Unfolded construction of `DiscreteCatalogProblem.toMixedProblem` for any decidable equality on
`ιᵧ → ℝ`. -/
theorem toMixedProblem_def [DecidableEq (ιᵧ → ℝ)] :
    D.toMixedProblem =
      { boxX := D.boxX, boxY := D.boxY, obj := D.obj, constr := D.constr,
        cLo := D.cLo, cHi := D.cHi, catalog := D.items.image D.propMap } := by ext1 <;> simp

/-- Feasibility of a continuous vector `x : ιₓ → ℝ` and discrete categorical choice `u : γ`. -/
def IsDiscreteFeasible (x : ιₓ → ℝ) (u : γ) : Prop :=
  x ∈ D.boxX ∧ D.propMap u ∈ D.boxY ∧
    (∀ k, D.cLo k ≤ D.constr x (D.propMap u) k ∧ D.constr x (D.propMap u) k ≤ D.cHi k) ∧
    u ∈ D.items
/-- Unfolded definition of `DiscreteCatalogProblem.IsDiscreteFeasible`. -/
theorem isDiscreteFeasible_def (x : ιₓ → ℝ) (u : γ) :
    D.IsDiscreteFeasible x u =
      (x ∈ D.boxX ∧ D.propMap u ∈ D.boxY ∧
        (∀ k, D.cLo k ≤ D.constr x (D.propMap u) k ∧ D.constr x (D.propMap u) k ≤ D.cHi k) ∧
        u ∈ D.items) := rfl
@[simp, grind =] theorem isDiscreteFeasible_iff {x : ιₓ → ℝ} {u : γ} :
    D.IsDiscreteFeasible x u ↔
      x ∈ D.boxX ∧ D.propMap u ∈ D.boxY ∧
        (∀ k, D.cLo k ≤ D.constr x (D.propMap u) k ∧ D.constr x (D.propMap u) k ≤ D.cHi k) ∧
        u ∈ D.items := Iff.rfl

/-- Every discretely feasible pair `(x, u)` induces a feasible pair `(x, D.propMap u)` of
`D.toMixedProblem`. -/
theorem isDiscreteFeasible_imp_isFeasible {x : ιₓ → ℝ} {u : γ} (h : D.IsDiscreteFeasible x u) :
    D.toMixedProblem.IsFeasible x (D.propMap u) := by
  classical
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rw [D.toMixedProblem_catalog]; exact Finset.mem_image_of_mem D.propMap h.2.2.2

/-- Exact reformulation equivalence between discrete categorical assignments `u ∈ D.items` with
`D.propMap u = y` and property-space feasibility `(x, y)` in `D.toMixedProblem`. -/
theorem exists_isDiscreteFeasible_iff_isFeasible {x : ιₓ → ℝ} {y : ιᵧ → ℝ} :
    (∃ u, D.IsDiscreteFeasible x u ∧ D.propMap u = y) ↔ D.toMixedProblem.IsFeasible x y := by
  classical
  refine ⟨?_, fun ⟨hx, hy, hc, hcat⟩ ↦ ?_⟩
  · rintro ⟨u, hu, rfl⟩; exact D.isDiscreteFeasible_imp_isFeasible hu
  · rw [D.toMixedProblem_catalog, Finset.mem_image] at hcat
    obtain ⟨u, hu, rfl⟩ := hcat; exact ⟨u, ⟨hx, hy, hc, hu⟩, rfl⟩

/-- Projection of the discrete-to-property feasibility equivalence onto continuous variables `x`. -/
theorem exists_isDiscreteFeasible_iff_exists_isFeasible {x : ιₓ → ℝ} :
    (∃ u, D.IsDiscreteFeasible x u) ↔ ∃ y, D.toMixedProblem.IsFeasible x y := by
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨D.propMap u, D.isDiscreteFeasible_imp_isFeasible hu⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨u, hu, _⟩ := D.exists_isDiscreteFeasible_iff_isFeasible.2 hy; exact ⟨u, hu⟩

end DiscreteCatalogProblem

/-- Cartesian product catalog combining a finite family `C : m → Finset (ιᵧ → ℝ)` of non-mutually
exclusive single-variable catalogs sharing property index type `ιᵧ` into a single catalog in
`m × ιᵧ → ℝ`. -/
noncomputable def multiCatalog {m ιᵧ : Type*} [Fintype m] [DecidableEq m]
    (C : m → Finset (ιᵧ → ℝ)) : Finset (m × ιᵧ → ℝ) :=
  (Fintype.piFinset C).map (Equiv.curry m ιᵧ ℝ).symm.toEmbedding
/-- Unfolded `Fintype.piFinset` definition of `multiCatalog`. -/
theorem multiCatalog_def {m ιᵧ : Type*} [Fintype m] [DecidableEq m] (C : m → Finset (ιᵧ → ℝ)) :
    multiCatalog C = (Fintype.piFinset C).map (Equiv.curry m ιᵧ ℝ).symm.toEmbedding := rfl
/-- Membership in `multiCatalog C` holds if and only if each slice `fun j ↦ y (a, j)` belongs to
its individual catalog `C a`, witnessing the reduction of multiple non-exclusive categorical
variables to a single combined property vector. -/
@[simp, grind =] theorem mem_multiCatalog_iff {m ιᵧ : Type*} [Fintype m] [DecidableEq m]
    {C : m → Finset (ιᵧ → ℝ)} {y : m × ιᵧ → ℝ} :
    y ∈ multiCatalog C ↔ ∀ a : m, (fun j ↦ y (a, j)) ∈ C a := by
  rw [multiCatalog_def, Finset.mem_map_equiv, Equiv.symm_symm, Fintype.mem_piFinset]; rfl
/-- Product cardinality formula `(multiCatalog C).card = ∏ a, (C a).card` for independent
categorical variables. -/
@[simp] theorem card_multiCatalog {m ιᵧ : Type*} [Fintype m] [DecidableEq m]
    (C : m → Finset (ιᵧ → ℝ)) : (multiCatalog C).card = ∏ a, (C a).card := by
  rw [multiCatalog_def, Finset.card_map, Fintype.card_piFinset]

/-! ### Extended-real bound pruning predicate -/

/-- Extended-real bound pruning test encoding `ub - ε < lb` without extended-real subtraction
indeterminacy: never prunes when `ub = ⊤`, always prunes when `ub = ⊥`, and tests
`((r - ε : ℝ) : EReal) < lb` when `ub = (r : ℝ)`. -/
def IsPrunedByBound (ub lb : EReal) (ε : ℝ) : Prop :=
  match ub with
  | ⊤ => False
  | ⊥ => True
  | (r : ℝ) => ((r - ε : ℝ) : EReal) < lb

/-- Unfolded match definition of `IsPrunedByBound`. -/
theorem isPrunedByBound_def (ub lb : EReal) (ε : ℝ) :
    IsPrunedByBound ub lb ε =
      match ub with | ⊤ => False | ⊥ => True | (r : ℝ) => ((r - ε : ℝ) : EReal) < lb := rfl
@[simp] theorem not_isPrunedByBound_top (lb : EReal) (ε : ℝ) : ¬ IsPrunedByBound ⊤ lb ε :=
  not_false
@[simp] theorem isPrunedByBound_bot (lb : EReal) (ε : ℝ) : IsPrunedByBound ⊥ lb ε := trivial
@[simp, grind =] theorem isPrunedByBound_coe (r : ℝ) (lb : EReal) (ε : ℝ) :
    IsPrunedByBound (r : EReal) lb ε ↔ ((r - ε : ℝ) : EReal) < lb := Iff.rfl

/-- Whenever `IsPrunedByBound ub lb ε` holds and `lb ≤ (v : EReal)`, `ub` lies strictly below
`((v + ε : ℝ) : EReal)`. -/
theorem lt_add_of_isPrunedByBound {ub lb : EReal} {ε v : ℝ}
    (hprune : IsPrunedByBound ub lb ε) (hlb : lb ≤ (v : EReal)) :
    ub < ((v + ε : ℝ) : EReal) := by
  cases ub with
  | bot => exact EReal.bot_lt_coe _
  | top => exact False.elim hprune
  | coe r =>
    have hlt : r - ε < v := EReal.coe_lt_coe_iff.1 (lt_of_lt_of_le hprune hlb)
    exact EReal.coe_lt_coe_iff.2 (sub_lt_iff_lt_add.1 hlt)

/-- Bound-pruning refutation soundness: if `IsPrunedByBound ub lb ε` and
`lb ≤ (P.obj z.1 z.2 : EReal)`, then `z` cannot belong to the dynamic cutoff set
`P.cutoffSet ub ε`. -/
theorem notMem_cutoffSet_of_isPrunedByBound {ιₓ ιᵧ κ : Type*}
    (P : MixedCategoricalProblem ιₓ ιᵧ κ) {ub lb : EReal} {ε : ℝ}
    {z : (ιₓ → ℝ) × (ιᵧ → ℝ)} (hprune : IsPrunedByBound ub lb ε)
    (hlb : lb ≤ (P.obj z.1 z.2 : EReal)) : z ∉ P.cutoffSet ub ε :=
  not_le_of_gt (lt_add_of_isPrunedByBound hprune hlb)

/-! ### Part 2: CLUTCH catalog-based contractor -/

section Clutch
variable {ιₓ ιᵧ : Type*}

/-- Catalog LookUp Then Convex Hull (`CLUTCH`) contractor on categorical property boxes
`Y : Interval (ιᵧ → ℝ)` with respect to a finite catalog `C : Finset (ιᵧ → ℝ)`. -/
noncomputable def clutch (C : Finset (ιᵧ → ℝ)) (Y : Interval (ιᵧ → ℝ)) : Interval (ιᵧ → ℝ) :=
  finsetHullContractor C Y
/-- Unfolded `finsetHullContractor` definition of `clutch`. -/
theorem clutch_def (C : Finset (ιᵧ → ℝ)) (Y : Interval (ιᵧ → ℝ)) :
    clutch C Y = finsetHullContractor C Y := rfl
/-- Explicit box-hull representation `clutch C Y = Interval.boxHull (C.filter (· ∈ Y))`. -/
theorem clutch_eq_boxHull_filter (C : Finset (ιᵧ → ℝ)) (Y : Interval (ιᵧ → ℝ))
    [DecidablePred (· ∈ Y)] : clutch C Y = Interval.boxHull (C.filter (· ∈ Y)) :=
  finsetHullContractor_def C Y
@[simp] theorem clutch_bot (C : Finset (ιᵧ → ℝ)) : clutch C ⊥ = ⊥ := finsetHullContractor_bot C
@[simp] theorem clutch_empty (Y : Interval (ιᵧ → ℝ)) : clutch (∅ : Finset (ιᵧ → ℝ)) Y = ⊥ :=
  finsetHullContractor_empty Y
/-- Contractiveness `clutch C Y ≤ Y` of the `CLUTCH` operator. -/
theorem clutch_le (C : Finset (ιᵧ → ℝ)) (Y : Interval (ιᵧ → ℝ)) : clutch C Y ≤ Y :=
  finsetHullContractor_le C Y
/-- Completeness `(Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ)) ⊆ (clutch C Y : Set (ιᵧ → ℝ))` of the
`CLUTCH` operator. -/
theorem coe_inter_subset_clutch (C : Finset (ιᵧ → ℝ)) (Y : Interval (ιᵧ → ℝ)) :
    (Y : Set (ιᵧ → ℝ)) ∩ (C : Set (ιᵧ → ℝ)) ⊆ (clutch C Y : Set (ιᵧ → ℝ)) :=
  coe_inter_subset_finsetHullContractor C Y
/-- `clutch C` is a Chabert--Jaulin contractor for `(C : Set (ιᵧ → ℝ))`. -/
theorem isContractor_clutch (C : Finset (ιᵧ → ℝ)) : IsContractor (C : Set (ιᵧ → ℝ)) (clutch C) :=
  isContractor_finsetHullContractor C
@[simp] theorem clutch_idem (C : Finset (ιᵧ → ℝ)) (Y : Interval (ιᵧ → ℝ)) :
    clutch C (clutch C Y) = clutch C Y := finsetHullContractor_idem C Y

/-- Lift of `clutch C` to joint continuous-property boxes `B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))`,
acting as the identity on continuous variables and `clutch C` on property variables. -/
noncomputable def clutchProd (C : Finset (ιᵧ → ℝ))
    (B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) :=
  Interval.prodMap id (clutch C) B
/-- Unfolded `Interval.prodMap` definition of `clutchProd`. -/
theorem clutchProd_def (C : Finset (ιᵧ → ℝ)) (B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    clutchProd C B = Interval.prodMap id (clutch C) B := rfl
@[simp] theorem clutchProd_bot (C : Finset (ιᵧ → ℝ)) : clutchProd (ιₓ := ιₓ) C ⊥ = ⊥ := rfl
@[simp] theorem clutchProd_prod (C : Finset (ιᵧ → ℝ))
    (X : Interval (ιₓ → ℝ)) (Y : Interval (ιᵧ → ℝ)) :
    clutchProd C (X.prod Y) = X.prod (clutch C Y) := by
  cases X with
  | bot => rfl
  | coe _ => cases Y with
    | bot => simp [clutch_bot]
    | coe _ => rfl

/-- `clutchProd C` is a Chabert--Jaulin contractor for `{z : (ιₓ → ℝ) × (ιᵧ → ℝ) | z.2 ∈ C}`. -/
theorem isContractor_clutchProd (C : Finset (ιᵧ → ℝ)) :
    IsContractor {z : (ιₓ → ℝ) × (ιᵧ → ℝ) | z.2 ∈ C} (clutchProd C) := by
  have hset : {z : (ιₓ → ℝ) × (ιᵧ → ℝ) | z.2 ∈ C} = Set.univ ×ˢ (C : Set (ιᵧ → ℝ)) := by
    ext z; simp
  rw [hset]; exact (isContractor_id Set.univ).prodMap (isContractor_clutch C)
/-- Contractiveness `clutchProd C B ≤ B` on joint continuous-property boxes. -/
theorem clutchProd_le (C : Finset (ιᵧ → ℝ)) (B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    clutchProd C B ≤ B := (isContractor_clutchProd C).le B

/-- Single-item accumulator step of the imperative `CLUTCH` catalog scan. -/
def clutchStep (Y : Interval (ιᵧ → ℝ)) [DecidablePred (· ∈ Y)]
    (acc : Interval (ιᵧ → ℝ)) (y : ιᵧ → ℝ) : Interval (ιᵧ → ℝ) := finsetHullStep Y acc y
/-- Unfolded `finsetHullStep` definition of `clutchStep`. -/
theorem clutchStep_def (Y : Interval (ιᵧ → ℝ)) [DecidablePred (· ∈ Y)]
    (acc : Interval (ιᵧ → ℝ)) (y : ιᵧ → ℝ) : clutchStep Y acc y = finsetHullStep Y acc y := rfl
/-- When `y ∈ Y`, `clutchStep Y acc y` joins `Interval.pure y` onto `acc`. -/
theorem clutchStep_of_mem (Y : Interval (ιᵧ → ℝ)) [DecidablePred (· ∈ Y)]
    (acc : Interval (ιᵧ → ℝ)) {y : ιᵧ → ℝ} (hy : y ∈ Y) :
    clutchStep Y acc y = acc ⊔ Interval.pure y := finsetHullStep_of_mem Y acc hy
/-- When `y ∉ Y`, `clutchStep Y acc y` leaves `acc` unchanged. -/
theorem clutchStep_of_notMem (Y : Interval (ιᵧ → ℝ)) [DecidablePred (· ∈ Y)]
    (acc : Interval (ιᵧ → ℝ)) {y : ιᵧ → ℝ} (hy : y ∉ Y) :
    clutchStep Y acc y = acc := finsetHullStep_of_notMem Y acc hy

/-- Imperative `CLUTCH` catalog scan folding `clutchStep Y` from `⊥` across `items`. -/
def clutchLoop (Y : Interval (ιᵧ → ℝ)) [DecidablePred (· ∈ Y)]
    (items : List (ιᵧ → ℝ)) : Interval (ιᵧ → ℝ) := items.foldl (clutchStep Y) ⊥
/-- Unfolded `List.foldl` definition of `clutchLoop`. -/
theorem clutchLoop_def (Y : Interval (ιᵧ → ℝ)) [DecidablePred (· ∈ Y)]
    (items : List (ιᵧ → ℝ)) : clutchLoop Y items = items.foldl (clutchStep Y) ⊥ := rfl
@[simp] theorem clutchLoop_nil (Y : Interval (ιᵧ → ℝ)) [DecidablePred (· ∈ Y)] :
    clutchLoop Y [] = ⊥ := rfl

private lemma clutchStep_eq_sup_bot (Y : Interval (ιᵧ → ℝ)) [DecidablePred (· ∈ Y)]
    (acc : Interval (ιᵧ → ℝ)) (y : ιᵧ → ℝ) : clutchStep Y acc y = acc ⊔ clutchStep Y ⊥ y := by
  by_cases hy : y ∈ Y
  · rw [clutchStep_of_mem Y acc hy, clutchStep_of_mem Y ⊥ hy, bot_sup_eq]
  · rw [clutchStep_of_notMem Y acc hy, clutchStep_of_notMem Y ⊥ hy, sup_bot_eq]

private lemma foldl_clutchStep_eq_sup (Y : Interval (ιᵧ → ℝ)) [DecidablePred (· ∈ Y)]
    (items : List (ιᵧ → ℝ)) (acc : Interval (ιᵧ → ℝ)) :
    items.foldl (clutchStep Y) acc = acc ⊔ items.foldl (clutchStep Y) ⊥ := by
  induction items generalizing acc with
  | nil => exact (sup_bot_eq acc).symm
  | cons z tl ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, ih (clutchStep Y ⊥ z), clutchStep_eq_sup_bot,
      sup_assoc]

@[simp] theorem clutchLoop_cons (Y : Interval (ιᵧ → ℝ)) [DecidablePred (· ∈ Y)]
    (y : ιᵧ → ℝ) (items : List (ιᵧ → ℝ)) :
    clutchLoop Y (y :: items) = clutchStep Y (clutchLoop Y items) y := by
  rw [clutchLoop_def, List.foldl_cons, foldl_clutchStep_eq_sup, ← clutchLoop_def, sup_comm,
    ← clutchStep_eq_sup_bot]

/-- Imperative `clutchLoop Y items` computes `clutch items.toFinset Y`. -/
theorem clutchLoop_eq_clutch [DecidableEq (ιᵧ → ℝ)] (Y : Interval (ιᵧ → ℝ))
    [DecidablePred (· ∈ Y)] (items : List (ιᵧ → ℝ)) :
    clutchLoop Y items = clutch items.toFinset Y :=
  foldl_finsetHullStep_eq_finsetHullContractor Y items

end Clutch


/-! ### Part 3: Spatial branch-and-bound framework and strategy specifications -/

/-- Search state of the mixed categorical spatial branch-and-bound framework, storing the best
known upper bound `ub : EReal` and active worklist `queue` of box-bound pairs. -/
@[ext]
structure FrameworkState (ιₓ ιᵧ : Type*) where
  /-- Current incumbent upper bound (`⊤` prior to finding a feasible solution). -/
  ub : EReal
  /-- Active queue of candidate subspaces paired with inherited lower bounds. -/
  queue : List (Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × EReal)

namespace MixedCategoricalProblem
variable {ιₓ ιᵧ κ : Type*} (P : MixedCategoricalProblem ιₓ ιᵧ κ)

/-- Initial branch-and-bound state `(⊤, [(P.initialBox, ⊥)])` for problem `P`. -/
noncomputable def initialState : FrameworkState ιₓ ιᵧ := ⟨⊤, [(P.initialBox, ⊥)]⟩
/-- Unfolded definition of `MixedCategoricalProblem.initialState`. -/
theorem initialState_def : P.initialState = ⟨⊤, [(P.initialBox, ⊥)]⟩ := rfl
@[simp] theorem initialState_ub : P.initialState.ub = ⊤ := rfl
@[simp] theorem initialState_queue : P.initialState.queue = [(P.initialBox, ⊥)] := rfl

end MixedCategoricalProblem

/-- Pluggable algorithmic strategy operators parameterizing the mixed categorical spatial
branch-and-bound framework: queue extraction, lower bounding, dynamic filtering, upper bounding,
spatial branching, and child insertion. -/
@[ext]
structure FrameworkStrategies (ιₓ ιᵧ : Type*) where
  /-- Queue extraction strategy removing one `(B, lbPrev)` entry and returning the residual queue,
  or `none` when the queue is empty. -/
  extract :
    List (Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × EReal) →
      Option ((Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × EReal) ×
        List (Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × EReal))
  /-- Local lower-bounding strategy evaluating a lower bound of the problem on `B`. -/
  lowerBound : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → EReal
  /-- Dynamic constraint-and-cutoff filtering contractor parameterized by incumbent `ub`. -/
  filter : EReal → Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))
  /-- Incumbent upper-bounding strategy given the current bound `ub` and nonempty box `s`. -/
  upperBound : EReal → NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → EReal
  /-- Spatial branching rule partitioning a nonempty box `s` into two child sub-boxes. -/
  branch :
    NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)) →
      Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))
  /-- Queue insertion strategy inserting two contracted child nodes into the residual queue. -/
  insertChildren :
    List (Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × EReal) →
      (Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × EReal) →
      (Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × EReal) →
      List (Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × EReal)

section FrameworkExecution
variable {ιₓ ιᵧ κ : Type*}

/-- Single iteration of the mixed categorical spatial branch-and-bound loop: extracts a candidate
node, checks inherited and local lower-bound cutoffs against `st.ub` with tolerance `ε`, applies
`ops.filter st.ub` followed by `clutchProd P.catalog`, discards empty boxes, updates `st.ub` via
`ops.upperBound`, splits via `ops.branch`, applies `clutchProd P.catalog` to both child boxes, and
inserts both children paired with the local lower bound `lb`. -/
noncomputable def frameworkStep (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ε : ℝ)
    (ops : FrameworkStrategies ιₓ ιᵧ) (st : FrameworkState ιₓ ιᵧ) : FrameworkState ιₓ ιᵧ :=
  match ops.extract st.queue with
  | none => st
  | some ((B, lbPrev), rest) =>
    let lb := ops.lowerBound B
    let B₁ := ops.filter st.ub B
    let B₂ := clutchProd P.catalog B₁
    by
      classical
      exact
        if IsPrunedByBound st.ub lbPrev ε then ⟨st.ub, rest⟩
        else if IsPrunedByBound st.ub lb ε then ⟨st.ub, rest⟩
        else
          match B₂ with
          | ⊥ => ⟨st.ub, rest⟩
          | (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) =>
            ⟨ops.upperBound st.ub s,
              ops.insertChildren rest
                (clutchProd P.catalog (ops.branch s).1, lb)
                (clutchProd P.catalog (ops.branch s).2, lb)⟩

/-- Unfolded conditional definition of `frameworkStep`. -/
theorem frameworkStep_def (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ε : ℝ)
    (ops : FrameworkStrategies ιₓ ιᵧ) (st : FrameworkState ιₓ ιᵧ)
    [DecidablePred fun lb ↦ IsPrunedByBound st.ub lb ε] :
    frameworkStep P ε ops st =
      match ops.extract st.queue with
      | none => st
      | some ((B, lbPrev), rest) =>
        let lb := ops.lowerBound B
        let B₁ := ops.filter st.ub B
        let B₂ := clutchProd P.catalog B₁
        if IsPrunedByBound st.ub lbPrev ε then ⟨st.ub, rest⟩
        else if IsPrunedByBound st.ub lb ε then ⟨st.ub, rest⟩
        else
          match B₂ with
          | ⊥ => ⟨st.ub, rest⟩
          | (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) =>
            ⟨ops.upperBound st.ub s,
              ops.insertChildren rest
                (clutchProd P.catalog (ops.branch s).1, lb)
                (clutchProd P.catalog (ops.branch s).2, lb)⟩ := by
  unfold frameworkStep
  cases ops.extract st.queue with
  | none => rfl
  | some _ => dsimp only; congr!

/-- When `ops.extract st.queue = none`, `frameworkStep` leaves the state unchanged. -/
theorem frameworkStep_of_extract_eq_none (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ε : ℝ)
    (ops : FrameworkStrategies ιₓ ιᵧ) {st : FrameworkState ιₓ ιᵧ}
    (hext : ops.extract st.queue = none) : frameworkStep P ε ops st = st := by
  classical rw [frameworkStep_def, hext]

/-- Transition of `frameworkStep` when the extracted node is pruned by its inherited parent lower
bound `lbPrev`. -/
theorem frameworkStep_of_pruned_prev (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ε : ℝ)
    (ops : FrameworkStrategies ιₓ ιᵧ) {st : FrameworkState ιₓ ιᵧ}
    {B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))} {lbPrev : EReal}
    {rest : List (Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × EReal)}
    (hext : ops.extract st.queue = some ((B, lbPrev), rest))
    (hprev : IsPrunedByBound st.ub lbPrev ε) :
    frameworkStep P ε ops st = ⟨st.ub, rest⟩ := by
  classical rw [frameworkStep_def, hext]; dsimp only; split_ifs; rfl

/-- Transition of `frameworkStep` when the extracted node survives its inherited bound but is
pruned by the newly evaluated lower bound `ops.lowerBound B`. -/
theorem frameworkStep_of_pruned_curr (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ε : ℝ)
    (ops : FrameworkStrategies ιₓ ιᵧ) {st : FrameworkState ιₓ ιᵧ}
    {B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))} {lbPrev : EReal}
    {rest : List (Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × EReal)}
    (hext : ops.extract st.queue = some ((B, lbPrev), rest))
    (hprev : ¬ IsPrunedByBound st.ub lbPrev ε)
    (hcurr : IsPrunedByBound st.ub (ops.lowerBound B) ε) :
    frameworkStep P ε ops st = ⟨st.ub, rest⟩ := by
  classical rw [frameworkStep_def, hext]; dsimp only; split_ifs; rfl

/-- Transition of `frameworkStep` when filtering followed by `clutchProd` reduces the subspace to
`⊥`. -/
theorem frameworkStep_of_clutch_eq_bot (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ε : ℝ)
    (ops : FrameworkStrategies ιₓ ιᵧ) {st : FrameworkState ιₓ ιᵧ}
    {B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))} {lbPrev : EReal}
    {rest : List (Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × EReal)}
    (hext : ops.extract st.queue = some ((B, lbPrev), rest))
    (hprev : ¬ IsPrunedByBound st.ub lbPrev ε)
    (hcurr : ¬ IsPrunedByBound st.ub (ops.lowerBound B) ε)
    (hbot : clutchProd P.catalog (ops.filter st.ub B) = ⊥) :
    frameworkStep P ε ops st = ⟨st.ub, rest⟩ := by
  classical rw [frameworkStep_def, hext]; dsimp only; split_ifs; rw [hbot]; rfl

/-- Full upper-bounding, branching, and child-contraction transition of `frameworkStep` when
`clutchProd P.catalog (ops.filter st.ub B)` is a nonempty box `s`. -/
theorem frameworkStep_of_clutch_eq_coe (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ε : ℝ)
    (ops : FrameworkStrategies ιₓ ιᵧ) {st : FrameworkState ιₓ ιᵧ}
    {B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))} {lbPrev : EReal}
    {rest : List (Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × EReal)}
    {s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))}
    (hext : ops.extract st.queue = some ((B, lbPrev), rest))
    (hprev : ¬ IsPrunedByBound st.ub lbPrev ε)
    (hcurr : ¬ IsPrunedByBound st.ub (ops.lowerBound B) ε)
    (hcoe : clutchProd P.catalog (ops.filter st.ub B) = (s : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)))) :
    frameworkStep P ε ops st =
      ⟨ops.upperBound st.ub s,
        ops.insertChildren rest
          (clutchProd P.catalog (ops.branch s).1, ops.lowerBound B)
          (clutchProd P.catalog (ops.branch s).2, ops.lowerBound B)⟩ := by
  classical rw [frameworkStep_def, hext]; dsimp only; split_ifs; rw [hcoe]; rfl

/-- Bounded-step execution of the spatial branch-and-bound loop, halting early as soon as
`st.queue` becomes empty. -/
noncomputable def frameworkRun (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ε : ℝ)
    (ops : FrameworkStrategies ιₓ ιᵧ) : ℕ → FrameworkState ιₓ ιᵧ → FrameworkState ιₓ ιᵧ
  | 0, st => st
  | n + 1, st =>
    if st.queue.isEmpty then st else frameworkRun P ε ops n (frameworkStep P ε ops st)

@[simp] theorem frameworkRun_zero (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ε : ℝ)
    (ops : FrameworkStrategies ιₓ ιᵧ) (st : FrameworkState ιₓ ιᵧ) :
    frameworkRun P ε ops 0 st = st := rfl
/-- One-step unfolding of `frameworkRun`. -/
theorem frameworkRun_succ (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ε : ℝ)
    (ops : FrameworkStrategies ιₓ ιᵧ) (n : ℕ) (st : FrameworkState ιₓ ιᵧ) :
    frameworkRun P ε ops (n + 1) st =
      if st.queue.isEmpty then st else frameworkRun P ε ops n (frameworkStep P ε ops st) := rfl

/-- When `st.queue ≠ []`, `frameworkRun P ε ops (n + 1) st` advances by one `frameworkStep`. -/
theorem frameworkRun_succ_of_queue_ne_nil (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ε : ℝ)
    (ops : FrameworkStrategies ιₓ ιᵧ) (n : ℕ) {st : FrameworkState ιₓ ιᵧ} (hne : st.queue ≠ []) :
    frameworkRun P ε ops (n + 1) st = frameworkRun P ε ops n (frameworkStep P ε ops st) := by
  rw [frameworkRun_succ]; split_ifs with hemp; exacts [absurd (List.isEmpty_iff.1 hemp) hne, rfl]

/-- Once `st.queue = []`, `frameworkRun` is stationary for every step count `n`. -/
theorem frameworkRun_of_queue_nil (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ε : ℝ)
    (ops : FrameworkStrategies ιₓ ιᵧ) (n : ℕ) {st : FrameworkState ιₓ ιᵧ} (hnil : st.queue = []) :
    frameworkRun P ε ops n st = st := by
  cases n with
  | zero => rfl
  | succ _ =>
    rw [frameworkRun_succ]; split_ifs with hemp; exacts [rfl, absurd (List.isEmpty_iff.2 hnil) hemp]

@[simp] theorem frameworkRun_nil (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ε : ℝ)
    (ops : FrameworkStrategies ιₓ ιᵧ) (n : ℕ) (ub : EReal) :
    frameworkRun P ε ops n ⟨ub, []⟩ = ⟨ub, []⟩ := frameworkRun_of_queue_nil P ε ops n rfl

/-- Semigroup law for `frameworkRun` across step counts `n + m`. -/
theorem frameworkRun_add (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ε : ℝ)
    (ops : FrameworkStrategies ιₓ ιᵧ) (n m : ℕ) (st : FrameworkState ιₓ ιᵧ) :
    frameworkRun P ε ops (n + m) st = frameworkRun P ε ops m (frameworkRun P ε ops n st) := by
  induction n generalizing st with
  | zero => rw [Nat.zero_add, frameworkRun_zero]
  | succ _ ih =>
    rw [Nat.succ_add, frameworkRun_succ, frameworkRun_succ]
    split_ifs with hemp
    · exact (frameworkRun_of_queue_nil P ε ops m (List.isEmpty_iff.1 hemp)).symm
    · exact ih (frameworkStep P ε ops st)

/-- Inductive reachability of branch-and-bound states from `P.initialState` under
`frameworkStep`. -/
inductive FrameworkReachable (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ε : ℝ)
    (ops : FrameworkStrategies ιₓ ιᵧ) : FrameworkState ιₓ ιᵧ → Prop where
  /-- The initial state `(⊤, [(P.initialBox, ⊥)])` is reachable. -/
  | init : FrameworkReachable P ε ops P.initialState
  /-- Reachability is preserved by `frameworkStep P ε ops`. -/
  | step {st : FrameworkState ιₓ ιᵧ} :
      FrameworkReachable P ε ops st → FrameworkReachable P ε ops (frameworkStep P ε ops st)

/-- Running `frameworkRun` for any number of steps preserves `FrameworkReachable`. -/
theorem FrameworkReachable.frameworkRun {P : MixedCategoricalProblem ιₓ ιᵧ κ} {ε : ℝ}
    {ops : FrameworkStrategies ιₓ ιᵧ} {st : FrameworkState ιₓ ιᵧ}
    (h : FrameworkReachable P ε ops st) (n : ℕ) :
    FrameworkReachable P ε ops (frameworkRun P ε ops n st) := by
  induction n generalizing st with
  | zero => exact h
  | succ _ ih => rw [frameworkRun_succ]; split_ifs; exacts [h, ih h.step]

/-- Every state visited by `frameworkRun P ε ops n P.initialState` is reachable. -/
theorem frameworkReachable_frameworkRun (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ε : ℝ)
    (ops : FrameworkStrategies ιₓ ιᵧ) (n : ℕ) :
    FrameworkReachable P ε ops (frameworkRun P ε ops n P.initialState) :=
  FrameworkReachable.init.frameworkRun n

end FrameworkExecution


end Papers.arxiv_2104_03652
