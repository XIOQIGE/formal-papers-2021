module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kupper, José Miguel Zapata, "Weakly
   maxitive set functions and their possibility distributions", arXiv:2103.15102,
   https://arxiv.org/abs/2103.15102. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Order.UpperLower.Closure
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Core Definitions for Weakly Maxitive Set Functions and Possibility Distributions

This module defines the fundamental order-topological classes, concentrations, maxitive integrals,
minimal rate functions, weak maxitivity, tightness, monotone large deviation and Laplace principles,
sublinear expectations on Borel functions, and convex tightness used throughout the formalization
of Michael Kupper and José Miguel Zapata, *Weakly maxitive set functions and their possibility
distributions* (`arXiv:2103.15102`).

## Main declarations

- Order-topological set families: `IsOpenUpper` ($\mathcal{O}^\uparrow$), `IsClosedUpper`
  ($\mathcal{C}^\uparrow$), `IsCompactGenClosedUpper` ($\mathcal{C}_c^\uparrow$), `IsOpenLower`
  ($\mathcal{O}^\downarrow$), `IsClosedLower` ($\mathcal{C}^\downarrow$), `IsOpenOrClosedUpper`
  ($\mathcal{OC}^\uparrow$).
- Topological-order assumptions: `HasBasisUpperLower`, `HasMonotoneSeparation`.
- Function classes on a preordered topological space: `IsIncLsc` ($L^\uparrow$), `IsIncUsc`
  ($U^\uparrow$), `IsIncUscCompactGen` ($U_c^\uparrow$), `IsIncLscOrUsc` ($LU^\uparrow$),
  `IsIncLscBddAbove` ($\overline{L}^\uparrow$), `IsIncUscBddAbove` ($\overline{U}^\uparrow$),
  `IsIncLscOrUscBddAbove` ($\overline{LU}^\uparrow$), `IsIncContBdd` ($C_b^\uparrow$).
- Indicator functions: `negInfIndicator` ($-\infty 1_{A^c}$), `constNegIndicator` ($r 1_{A^c}$).
- Core maxitive objects: `Concentration`, `extendedConcentration` ($\bar J$), `maxitiveIntegral`
  ($\phi_J$), `minimalRate` ($I_{\min}$), `IsWeaklyMaxitive`, `IsWeaklyMaxitiveFunctional`,
  `IsTight`.
- Monotone large deviations and envelopes: `SatisfiesMLDP`, `SatisfiesMLP`, `incLscEnvelope`
  ($f^\uparrow$).
- Sublinear expectations and i.i.d. convex tightness: `IsBorelBddAbove`,
  `IsSublinearExpectationOnBorel`, `sublinearCapacity`, `asympConcentration`, `IsConvexTight`,
  `IsConvexInnerRegular`.

## Source correspondence

- Paper: `arXiv:2103.15102`, Sections 3–7 (`main.tex`).
- Section 3.1: `IsOpenUpper`, `IsClosedUpper`, `IsCompactGenClosedUpper`,
  `IsOpenLower`, `IsClosedLower`, `HasBasisUpperLower`, `IsIncLsc`, `IsIncUsc`,
  `IsIncUscCompactGen`.
- Section 3.2: `IsOpenOrClosedUpper`, `Concentration`, `IsIncLscOrUsc`,
  `maxitiveIntegral`, `extendedConcentration`, `negInfIndicator`, `constNegIndicator`,
  `minimalRate`.
- Section 3.3: `IsWeaklyMaxitive`, `IsWeaklyMaxitiveFunctional`,
  `IsTight`.
- Section 4: `IsIncLscBddAbove`, `IsIncUscBddAbove`, `IsIncLscOrUscBddAbove`, `IsIncContBdd`.
- Section 5: `HasMonotoneSeparation`,
  `SatisfiesMLDP`, `SatisfiesMLP`, `incLscEnvelope`.
- Section 7: `IsBorelBddAbove`,
  `IsSublinearExpectationOnBorel`, `sublinearCapacity`, `asympConcentration`, `IsConvexTight`,
  `IsConvexInnerRegular`.

## Formalization Notes

None in this definitions module.
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace Papers.arxiv_2103_15102

section SetFamilies

variable {E : Type*} [TopologicalSpace E] [Preorder E]

/-- The collection $\mathcal{O}^\uparrow$ of open upwards closed subsets of $E$. -/
def IsOpenUpper (A : Set E) : Prop :=
  IsOpen A ∧ IsUpperSet A

/-- The collection $\mathcal{C}^\uparrow$ of closed upwards closed subsets of $E$. -/
def IsClosedUpper (A : Set E) : Prop :=
  IsClosed A ∧ IsUpperSet A

/-- The collection $\mathcal{C}_c^\uparrow$ of compactly generated closed upwards closed subsets
of $E$, i.e., $C \in \mathcal{C}^\uparrow$ with $C = {\uparrow}K$ for some compact $K \subseteq E$.
-/
def IsCompactGenClosedUpper (C : Set E) : Prop :=
  IsClosedUpper C ∧ ∃ K : Set E, IsCompact K ∧ C = (upperClosure K : Set E)

/-- The collection $\mathcal{O}^\downarrow$ of open downwards closed subsets of $E$. -/
def IsOpenLower (A : Set E) : Prop :=
  IsOpen A ∧ IsLowerSet A

/-- The collection $\mathcal{C}^\downarrow$ of closed downwards closed subsets of $E$. -/
def IsClosedLower (A : Set E) : Prop :=
  IsClosed A ∧ IsLowerSet A

/-- The collection $\mathcal{OC}^\uparrow := \mathcal{O}^\uparrow \cup \mathcal{C}^\uparrow$. -/
def IsOpenOrClosedUpper (A : Set E) : Prop :=
  IsOpenUpper A ∨ IsClosedUpper A

@[simp]
lemma isOpenUpper_iff {A : Set E} : IsOpenUpper A ↔ IsOpen A ∧ IsUpperSet A :=
  Iff.rfl

@[simp]
lemma isClosedUpper_iff {A : Set E} : IsClosedUpper A ↔ IsClosed A ∧ IsUpperSet A :=
  Iff.rfl

@[simp]
lemma isCompactGenClosedUpper_iff {C : Set E} :
    IsCompactGenClosedUpper C ↔
      IsClosedUpper C ∧ ∃ K : Set E, IsCompact K ∧ C = (upperClosure K : Set E) :=
  Iff.rfl

@[simp]
lemma isOpenLower_iff {A : Set E} : IsOpenLower A ↔ IsOpen A ∧ IsLowerSet A :=
  Iff.rfl

@[simp]
lemma isClosedLower_iff {A : Set E} : IsClosedLower A ↔ IsClosed A ∧ IsLowerSet A :=
  Iff.rfl

@[simp]
lemma isOpenOrClosedUpper_iff {A : Set E} :
    IsOpenOrClosedUpper A ↔ IsOpenUpper A ∨ IsClosedUpper A :=
  Iff.rfl

lemma isOpenUpper_empty : IsOpenUpper (∅ : Set E) :=
  ⟨isOpen_empty, isUpperSet_empty⟩

lemma isOpenUpper_univ : IsOpenUpper (Set.univ : Set E) :=
  ⟨isOpen_univ, isUpperSet_univ⟩

lemma isClosedUpper_empty : IsClosedUpper (∅ : Set E) :=
  ⟨isClosed_empty, isUpperSet_empty⟩

lemma isClosedUpper_univ : IsClosedUpper (Set.univ : Set E) :=
  ⟨isClosed_univ, isUpperSet_univ⟩

lemma isOpenOrClosedUpper_empty : IsOpenOrClosedUpper (∅ : Set E) :=
  Or.inl isOpenUpper_empty

lemma isOpenOrClosedUpper_univ : IsOpenOrClosedUpper (Set.univ : Set E) :=
  Or.inl isOpenUpper_univ

lemma IsOpenUpper.isOpenOrClosedUpper {A : Set E} (h : IsOpenUpper A) :
    IsOpenOrClosedUpper A :=
  Or.inl h

lemma IsClosedUpper.isOpenOrClosedUpper {A : Set E} (h : IsClosedUpper A) :
    IsOpenOrClosedUpper A :=
  Or.inr h

lemma IsCompactGenClosedUpper.isClosedUpper {C : Set E} (h : IsCompactGenClosedUpper C) :
    IsClosedUpper C :=
  h.1

lemma IsCompactGenClosedUpper.isOpenOrClosedUpper {C : Set E} (h : IsCompactGenClosedUpper C) :
    IsOpenOrClosedUpper C :=
  Or.inr h.1

lemma IsOpenOrClosedUpper.isUpperSet {A : Set E} (h : IsOpenOrClosedUpper A) :
    IsUpperSet A :=
  h.elim (fun hO ↦ hO.2) (fun hC ↦ hC.2)

/-- Assumption 3.1: $\mathcal{U}$ is a topological base of $E$ such that for all
$x \le y$:
(A) for every $U_x \in \mathcal{U}_x$ there exists $U_y \in \mathcal{U}_y$ with
$U_y \subseteq {\uparrow}U_x$;
(B) for every $U_y \in \mathcal{U}_y$ there exists $U_x \in \mathcal{U}_x$ with
$U_x \subseteq {\downarrow}U_y$. -/
structure HasBasisUpperLower (U : Set (Set E)) : Prop where
  /-- The family $\mathcal{U}$ is a base for the topology on $E$. -/
  isBasis : TopologicalSpace.IsTopologicalBasis U
  /-- Condition (A): upper-closure compatibility along $x \le y$. -/
  upper_compat : ∀ ⦃x y : E⦄, x ≤ y → ∀ ⦃Ux : Set E⦄, Ux ∈ U → x ∈ Ux →
    ∃ Uy ∈ U, y ∈ Uy ∧ Uy ⊆ (upperClosure Ux : Set E)
  /-- Condition (B): lower-closure compatibility along $x \le y$. -/
  lower_compat : ∀ ⦃x y : E⦄, x ≤ y → ∀ ⦃Uy : Set E⦄, Uy ∈ U → y ∈ Uy →
    ∃ Ux ∈ U, x ∈ Ux ∧ Ux ⊆ (lowerClosure Uy : Set E)

end SetFamilies

/-- Assumption 5.1: separation of closed upwards (resp. downwards) closed sets
from points outside them by increasing continuous $[0,1]$-valued functions. -/
structure HasMonotoneSeparation (E : Type*) [TopologicalSpace E] [Preorder E] : Prop where
  /-- Separation of a closed upwards closed set $A$ from a point $x \notin A$. -/
  sep_closedUpper : ∀ ⦃A : Set E⦄, IsClosedUpper A → ∀ ⦃x : E⦄, x ∉ A →
    ∃ f : E → ℝ, Continuous f ∧ Monotone f ∧ (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) ∧
      f x = 0 ∧ ∀ z ∈ A, f z = 1
  /-- Separation of a closed downwards closed set $A$ from a point $x \notin A$. -/
  sep_closedLower : ∀ ⦃A : Set E⦄, IsClosedLower A → ∀ ⦃x : E⦄, x ∉ A →
    ∃ f : E → ℝ, Continuous f ∧ Monotone f ∧ (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ z ∈ A, f z = 0) ∧ f x = 1

section FunctionClasses

variable {E : Type*} [TopologicalSpace E] [Preorder E]

/-- The class $L^\uparrow$ of increasing lower semicontinuous functions
$f : E \to [-\infty, \infty)$. -/
def IsIncLsc (f : E → EReal) : Prop :=
  Monotone f ∧ LowerSemicontinuous f ∧ ∀ x, f x ≠ ⊤

/-- The class $U^\uparrow$ of increasing upper semicontinuous functions
$f : E \to [-\infty, \infty)$. -/
def IsIncUsc (f : E → EReal) : Prop :=
  Monotone f ∧ UpperSemicontinuous f ∧ ∀ x, f x ≠ ⊤

/-- The class $U_c^\uparrow$ of functions $f \in U^\uparrow$ whose closed superlevel sets
$\{f \ge c\}$ are compactly generated for every $c \in \mathbb{R}$. -/
def IsIncUscCompactGen (f : E → EReal) : Prop :=
  IsIncUsc f ∧ ∀ c : ℝ, IsCompactGenClosedUpper {x : E | (c : EReal) ≤ f x}

/-- The class $LU^\uparrow := L^\uparrow \cup U^\uparrow$. -/
def IsIncLscOrUsc (f : E → EReal) : Prop :=
  IsIncLsc f ∨ IsIncUsc f

/-- The class $\overline{L}^\uparrow$ of functions in $L^\uparrow$ that are bounded from above by a
real constant. -/
def IsIncLscBddAbove (f : E → EReal) : Prop :=
  IsIncLsc f ∧ ∃ M : ℝ, ∀ x, f x ≤ (M : EReal)

/-- The class $\overline{U}^\uparrow$ of functions in $U^\uparrow$ that are bounded from above by a
real constant. -/
def IsIncUscBddAbove (f : E → EReal) : Prop :=
  IsIncUsc f ∧ ∃ M : ℝ, ∀ x, f x ≤ (M : EReal)

/-- The class $\overline{LU}^\uparrow := \overline{L}^\uparrow \cup \overline{U}^\uparrow$. -/
def IsIncLscOrUscBddAbove (f : E → EReal) : Prop :=
  IsIncLscBddAbove f ∨ IsIncUscBddAbove f

/-- The class $C_b^\uparrow$ of increasing bounded continuous functions $f : E \to \mathbb{R}$,
represented as real-valued functions or embedded into `EReal`. -/
def IsIncContBdd (f : E → ℝ) : Prop :=
  Monotone f ∧ Continuous f ∧ ∃ a b : ℝ, ∀ x, a ≤ f x ∧ f x ≤ b

@[simp]
lemma isIncLsc_iff {f : E → EReal} :
    IsIncLsc f ↔ Monotone f ∧ LowerSemicontinuous f ∧ ∀ x, f x ≠ ⊤ :=
  Iff.rfl

@[simp]
lemma isIncUsc_iff {f : E → EReal} :
    IsIncUsc f ↔ Monotone f ∧ UpperSemicontinuous f ∧ ∀ x, f x ≠ ⊤ :=
  Iff.rfl

@[simp]
lemma isIncUscCompactGen_iff {f : E → EReal} :
    IsIncUscCompactGen f ↔
      IsIncUsc f ∧ ∀ c : ℝ, IsCompactGenClosedUpper {x : E | (c : EReal) ≤ f x} :=
  Iff.rfl

@[simp]
lemma isIncLscOrUsc_iff {f : E → EReal} :
    IsIncLscOrUsc f ↔ IsIncLsc f ∨ IsIncUsc f :=
  Iff.rfl

@[simp]
lemma isIncLscBddAbove_iff {f : E → EReal} :
    IsIncLscBddAbove f ↔ IsIncLsc f ∧ ∃ M : ℝ, ∀ x, f x ≤ (M : EReal) :=
  Iff.rfl

@[simp]
lemma isIncUscBddAbove_iff {f : E → EReal} :
    IsIncUscBddAbove f ↔ IsIncUsc f ∧ ∃ M : ℝ, ∀ x, f x ≤ (M : EReal) :=
  Iff.rfl

@[simp]
lemma isIncLscOrUscBddAbove_iff {f : E → EReal} :
    IsIncLscOrUscBddAbove f ↔ IsIncLscBddAbove f ∨ IsIncUscBddAbove f :=
  Iff.rfl

@[simp]
lemma isIncContBdd_iff {f : E → ℝ} :
    IsIncContBdd f ↔ Monotone f ∧ Continuous f ∧ ∃ a b : ℝ, ∀ x, a ≤ f x ∧ f x ≤ b :=
  Iff.rfl

lemma IsIncLsc.isIncLscOrUsc {f : E → EReal} (h : IsIncLsc f) : IsIncLscOrUsc f :=
  Or.inl h

lemma IsIncUsc.isIncLscOrUsc {f : E → EReal} (h : IsIncUsc f) : IsIncLscOrUsc f :=
  Or.inr h

lemma IsIncLscOrUsc.monotone {f : E → EReal} (h : IsIncLscOrUsc f) : Monotone f :=
  h.elim (fun hL ↦ hL.1) (fun hU ↦ hU.1)

lemma IsIncLscOrUsc.ne_top {f : E → EReal} (h : IsIncLscOrUsc f) (x : E) : f x ≠ ⊤ :=
  h.elim (fun hL ↦ hL.2.2 x) (fun hU ↦ hU.2.2 x)

lemma IsIncLscBddAbove.isIncLsc {f : E → EReal} (h : IsIncLscBddAbove f) : IsIncLsc f :=
  h.1

lemma IsIncUscBddAbove.isIncUsc {f : E → EReal} (h : IsIncUscBddAbove f) : IsIncUsc f :=
  h.1

lemma IsIncLscOrUscBddAbove.isIncLscOrUsc {f : E → EReal} (h : IsIncLscOrUscBddAbove f) :
    IsIncLscOrUsc f :=
  h.elim (fun hL ↦ Or.inl hL.1) (fun hU ↦ Or.inr hU.1)

lemma IsIncLscOrUscBddAbove.bddAbove_real {f : E → EReal} (h : IsIncLscOrUscBddAbove f) :
    ∃ M : ℝ, ∀ x, f x ≤ (M : EReal) :=
  h.elim (fun hL ↦ hL.2) (fun hU ↦ hU.2)

lemma IsIncContBdd.isIncLscBddAbove {f : E → ℝ} (hf : IsIncContBdd f) :
    IsIncLscBddAbove (fun x ↦ (f x : EReal)) := by
  rcases hf with ⟨hmono, hcont, _, b, hab⟩
  refine ⟨⟨fun x y hxy ↦ EReal.coe_le_coe_iff.mpr (hmono hxy),
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous,
    fun _ ↦ EReal.coe_ne_top _⟩, b, fun x ↦ EReal.coe_le_coe_iff.mpr (hab x).2⟩

lemma IsIncContBdd.isIncUscBddAbove {f : E → ℝ} (hf : IsIncContBdd f) :
    IsIncUscBddAbove (fun x ↦ (f x : EReal)) := by
  rcases hf with ⟨hmono, hcont, _, b, hab⟩
  refine ⟨⟨fun x y hxy ↦ EReal.coe_le_coe_iff.mpr (hmono hxy),
    (continuous_coe_real_ereal.comp hcont).upperSemicontinuous,
    fun _ ↦ EReal.coe_ne_top _⟩, b, fun x ↦ EReal.coe_le_coe_iff.mpr (hab x).2⟩

lemma isIncContBdd_const (c : ℝ) : IsIncContBdd (fun _ : E ↦ c) :=
  ⟨monotone_const, continuous_const, c, c, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩

lemma isIncLsc_const (c : ℝ) : IsIncLsc (fun _ : E ↦ (c : EReal)) :=
  (isIncContBdd_const c).isIncLscBddAbove.isIncLsc

lemma isIncUsc_const (c : ℝ) : IsIncUsc (fun _ : E ↦ (c : EReal)) :=
  (isIncContBdd_const c).isIncUscBddAbove.isIncUsc

/-- The extended-real indicator function $-\infty 1_{A^c}$, equal to $0$ on $A$ and $-\infty$ on
$A^c$. -/
noncomputable def negInfIndicator {α : Type*} (A : Set α) (x : α) : EReal := by
  classical
  exact if x ∈ A then 0 else ⊥

/-- The indicator function $r 1_{A^c}$ for $r \in \mathbb{R}$, equal to $0$ on $A$ and $r$ on
$A^c$. -/
noncomputable def constNegIndicator {α : Type*} (r : ℝ) (A : Set α) (x : α) : EReal := by
  classical
  exact if x ∈ A then 0 else (r : EReal)

lemma negInfIndicator_def {α : Type*} (A : Set α) :
    negInfIndicator A = fun x ↦ by classical exact if x ∈ A then 0 else ⊥ := by
  funext x
  unfold negInfIndicator
  split_ifs <;> rfl

@[simp]
lemma negInfIndicator_of_mem {α : Type*} {A : Set α} {x : α} (hx : x ∈ A) :
    negInfIndicator A x = 0 := by
  classical
  simp [negInfIndicator, hx]

@[simp]
lemma negInfIndicator_of_notMem {α : Type*} {A : Set α} {x : α} (hx : x ∉ A) :
    negInfIndicator A x = ⊥ := by
  classical
  simp [negInfIndicator, hx]

@[simp]
lemma negInfIndicator_ne_top {α : Type*} (A : Set α) (x : α) :
    negInfIndicator A x ≠ ⊤ := by
  by_cases hx : x ∈ A <;> simp [hx]

@[simp]
lemma negInfIndicator_le_zero {α : Type*} (A : Set α) (x : α) :
    negInfIndicator A x ≤ 0 := by
  by_cases hx : x ∈ A <;> simp [hx]

lemma constNegIndicator_def {α : Type*} (r : ℝ) (A : Set α) :
    constNegIndicator r A = fun x ↦ by classical exact if x ∈ A then 0 else (r : EReal) := by
  funext x
  unfold constNegIndicator
  split_ifs <;> rfl

@[simp]
lemma constNegIndicator_of_mem {α : Type*} (r : ℝ) {A : Set α} {x : α} (hx : x ∈ A) :
    constNegIndicator r A x = 0 := by
  classical
  simp [constNegIndicator, hx]

@[simp]
lemma constNegIndicator_of_notMem {α : Type*} (r : ℝ) {A : Set α} {x : α} (hx : x ∉ A) :
    constNegIndicator r A x = (r : EReal) := by
  classical
  simp [constNegIndicator, hx]

@[simp]
lemma constNegIndicator_ne_top {α : Type*} (r : ℝ) (A : Set α) (x : α) :
    constNegIndicator r A x ≠ ⊤ := by
  by_cases hx : x ∈ A <;> simp [hx]

lemma constNegIndicator_le_zero {α : Type*} {r : ℝ} (hr : r ≤ 0) (A : Set α) (x : α) :
    constNegIndicator r A x ≤ 0 := by
  by_cases hx : x ∈ A
  · simp [hx]
  · simp [hx, hr]

end FunctionClasses

section Concentrations

variable {E : Type*} [TopologicalSpace E] [Preorder E]

/-- A concentration on a preordered topological space $E$: a set function
$J : \mathcal{OC}^\uparrow \to [-\infty, 0]$ satisfying $J_\emptyset = -\infty$, $J_E = 0$, and
$J_A \le J_B$ whenever $A, B \in \mathcal{OC}^\uparrow$ and $A \subseteq B$. -/
@[ext]
structure Concentration (α : Type*) [TopologicalSpace α] [Preorder α] where
  /-- Underlying set function on subsets of $\alpha$. -/
  toFun : Set α → EReal
  /-- Normalization on the empty set: $J_\emptyset = -\infty$. -/
  map_empty : toFun ∅ = ⊥
  /-- Normalization on the whole space: $J_\alpha = 0$. -/
  map_univ : toFun Set.univ = 0
  /-- Upper bound $J_A \le 0$ for all $A \in \mathcal{OC}^\uparrow$. -/
  le_zero : ∀ ⦃A : Set α⦄, IsOpenOrClosedUpper A → toFun A ≤ 0
  /-- Monotonicity on $\mathcal{OC}^\uparrow$. -/
  mono : ∀ ⦃A B : Set α⦄, IsOpenOrClosedUpper A → IsOpenOrClosedUpper B →
    A ⊆ B → toFun A ≤ toFun B

instance : CoeFun (Concentration E) (fun _ ↦ Set E → EReal) :=
  ⟨Concentration.toFun⟩

@[simp]
lemma Concentration.coe_mk (f : Set E → EReal) (he hu hle hm) :
    ((Concentration.mk f he hu hle hm : Concentration E) : Set E → EReal) = f :=
  rfl

@[simp]
lemma Concentration.apply_empty (J : Concentration E) : J ∅ = ⊥ :=
  J.map_empty

@[simp]
lemma Concentration.apply_univ (J : Concentration E) : J Set.univ = 0 :=
  J.map_univ

/-- The extended concentration
$\bar{J}_A := \inf \{ J_B : B \in \mathcal{OC}^\uparrow,\, A \subseteq B \}$
defined for every subset $A \subseteq E$. -/
noncomputable def extendedConcentration (J : Concentration E) (A : Set E) : EReal :=
  ⨅ (B : Set E) (_ : IsOpenOrClosedUpper B) (_ : A ⊆ B), J B

lemma extendedConcentration_def (J : Concentration E) (A : Set E) :
    extendedConcentration J A =
      ⨅ (B : Set E) (_ : IsOpenOrClosedUpper B) (_ : A ⊆ B), J B := by
  unfold extendedConcentration
  rfl

lemma extendedConcentration_eq_of_mem (J : Concentration E) {A : Set E}
    (hA : IsOpenOrClosedUpper A) : extendedConcentration J A = J A := by
  apply le_antisymm
  · exact iInf_le_of_le A (iInf_le_of_le hA (iInf_le _ subset_rfl))
  · exact le_iInf fun B ↦ le_iInf fun hB ↦ le_iInf fun hAB ↦ J.mono hA hB hAB

lemma extendedConcentration_mono (J : Concentration E) {A B : Set E} (hAB : A ⊆ B) :
    extendedConcentration J A ≤ extendedConcentration J B :=
  le_iInf fun C ↦ le_iInf fun hC ↦ le_iInf fun hBC ↦
    iInf_le_of_le C (iInf_le_of_le hC (iInf_le _ (hAB.trans hBC)))

/-- The maxitive integral $\phi_J(f)$ defined in `\label{def:maxint}` as
$\sup_{c \in \mathbb{R}} \{ c + J_{\{f > c\}} \}$ when $f \in L^\uparrow$, and
$\sup_{c \in \mathbb{R}} \{ c + J_{\{f \ge c\}} \}$ otherwise. -/
noncomputable def maxitiveIntegral (J : Concentration E) (f : E → EReal) : EReal := by
  classical
  exact if IsIncLsc f then
    ⨆ c : ℝ, (c : EReal) + J {x : E | (c : EReal) < f x}
  else
    ⨆ c : ℝ, (c : EReal) + J {x : E | (c : EReal) ≤ f x}

lemma maxitiveIntegral_of_isIncLsc (J : Concentration E) {f : E → EReal} (hf : IsIncLsc f) :
    maxitiveIntegral J f = ⨆ c : ℝ, (c : EReal) + J {x : E | (c : EReal) < f x} := by
  unfold maxitiveIntegral
  split_ifs
  rfl

lemma maxitiveIntegral_of_not_isIncLsc (J : Concentration E) {f : E → EReal}
    (hf : ¬ IsIncLsc f) :
    maxitiveIntegral J f = ⨆ c : ℝ, (c : EReal) + J {x : E | (c : EReal) ≤ f x} := by
  unfold maxitiveIntegral
  split_ifs
  rfl

/-- The minimal rate function $I_{\min} : E \to [0, \infty]$ associated to a concentration $J$,
defined by $I_{\min}(x) := \sup_{f \in L^\uparrow} (f(x) - \phi_J(f))$. -/
noncomputable def minimalRate (J : Concentration E) (x : E) : ℝ≥0∞ :=
  (⨆ (f : E → EReal) (_ : IsIncLsc f), f x - maxitiveIntegral J f).toENNReal

lemma minimalRate_def (J : Concentration E) (x : E) :
    minimalRate J x =
      (⨆ (f : E → EReal) (_ : IsIncLsc f), f x - maxitiveIntegral J f).toENNReal := by
  unfold minimalRate
  rfl

/-- A concentration $J$ is weakly maxitive if $J_A \le \bigvee_{i \in s} J_{B_i}$ whenever
$A \in \mathcal{C}^\uparrow$, $B_i \in \mathcal{O}^\uparrow$ for $i \in s$ (finite), and
$A \subseteq \bigcup_{i \in s} B_i$. -/
def IsWeaklyMaxitive (J : Concentration E) : Prop :=
  ∀ (n : ℕ) (A : Set E) (B : Fin n → Set E),
    IsClosedUpper A → (∀ i, IsOpenUpper (B i)) →
    A ⊆ ⋃ i, B i → J A ≤ ⨆ i, J (B i)

lemma isWeaklyMaxitive_iff {J : Concentration E} :
    IsWeaklyMaxitive J ↔
      ∀ (n : ℕ) (A : Set E) (B : Fin n → Set E),
        IsClosedUpper A → (∀ i, IsOpenUpper (B i)) →
        A ⊆ ⋃ i, B i → J A ≤ ⨆ i, J (B i) :=
  Iff.rfl

/-- A functional $\phi$ on $LU^\uparrow$ (or $\overline{LU}^\uparrow$) is weakly maxitive with
respect to upper/lower function classes $P_U, P_L$ if $\phi(f) \le \bigvee_{i=1}^n \phi(g_i)$
whenever $f \in P_U$, $g_1, \dots, g_n \in P_L$, and $f \le \bigvee_{i=1}^n g_i$. -/
def IsWeaklyMaxitiveFunctionalOn (P_U P_L : (E → EReal) → Prop)
    (φ : (E → EReal) → EReal) : Prop :=
  ∀ (n : ℕ) (f : E → EReal) (g : Fin n → E → EReal),
    P_U f → (∀ i, P_L (g i)) →
    (∀ x, f x ≤ ⨆ i, g i x) → φ f ≤ ⨆ i, φ (g i)

/-- Weak maxitivity of a functional $\phi : LU^\uparrow \to [-\infty, \infty]$. -/
def IsWeaklyMaxitiveFunctional (φ : (E → EReal) → EReal) : Prop :=
  IsWeaklyMaxitiveFunctionalOn IsIncUsc IsIncLsc φ

/-- Weak maxitivity of a functional $\psi : \overline{LU}^\uparrow \to [-\infty, \infty)$. -/
def IsWeaklyMaxitiveBddFunctional (ψ : (E → EReal) → EReal) : Prop :=
  IsWeaklyMaxitiveFunctionalOn IsIncUscBddAbove IsIncLscBddAbove ψ

lemma isWeaklyMaxitiveFunctional_iff {φ : (E → EReal) → EReal} :
    IsWeaklyMaxitiveFunctional φ ↔
      ∀ (n : ℕ) (f : E → EReal) (g : Fin n → E → EReal),
        IsIncUsc f → (∀ i, IsIncLsc (g i)) →
        (∀ x, f x ≤ ⨆ i, g i x) → φ f ≤ ⨆ i, φ (g i) :=
  Iff.rfl

lemma isWeaklyMaxitiveBddFunctional_iff {ψ : (E → EReal) → EReal} :
    IsWeaklyMaxitiveBddFunctional ψ ↔
      ∀ (n : ℕ) (f : E → EReal) (g : Fin n → E → EReal),
        IsIncUscBddAbove f → (∀ i, IsIncLscBddAbove (g i)) →
        (∀ x, f x ≤ ⨆ i, g i x) → ψ f ≤ ⨆ i, ψ (g i) :=
  Iff.rfl

/-- Tightness of a concentration $J$: for all $C \in \mathcal{C}^\uparrow$
and $\varepsilon > 0$, there exists compact $K \subseteq E$ with
${\uparrow}(C \cap K) \in \mathcal{C}^\uparrow$ such that
$J_C \le (J_{{\uparrow}(C \cap K)} + \varepsilon) \vee (-\varepsilon^{-1})$. -/
def IsTight (J : Concentration E) : Prop :=
  ∀ ⦃C : Set E⦄, IsClosedUpper C → ∀ ⦃ε : ℝ⦄, 0 < ε →
    ∃ K : Set E, IsCompact K ∧ IsClosedUpper (upperClosure (C ∩ K) : Set E) ∧
      J C ≤ (J (upperClosure (C ∩ K) : Set E) + (ε : EReal)) ⊔ ((-(ε⁻¹) : ℝ) : EReal)

lemma isTight_iff {J : Concentration E} :
    IsTight J ↔
      ∀ ⦃C : Set E⦄, IsClosedUpper C → ∀ ⦃ε : ℝ⦄, 0 < ε →
        ∃ K : Set E, IsCompact K ∧ IsClosedUpper (upperClosure (C ∩ K) : Set E) ∧
          J C ≤ (J (upperClosure (C ∩ K) : Set E) + (ε : EReal)) ⊔ ((-(ε⁻¹) : ℝ) : EReal) :=
  Iff.rfl

/-- Monotone large deviation principle (mLDP):
$-\inf_{x \in O} I(x) \le J_O$ for all $O \in \mathcal{O}^\uparrow$ and
$J_C \le -\inf_{x \in C} I(x)$ for all $C \in \mathcal{C}^\uparrow$. -/
def SatisfiesMLDP (J : Concentration E) (I : E → ℝ≥0∞) : Prop :=
  (∀ ⦃O : Set E⦄, IsOpenUpper O → -((⨅ x ∈ O, I x : ℝ≥0∞) : EReal) ≤ J O) ∧
  (∀ ⦃C : Set E⦄, IsClosedUpper C → J C ≤ -((⨅ x ∈ C, I x : ℝ≥0∞) : EReal))

/-- Monotone Laplace principle (mLP):
$\phi_J(f) = \sup_{x \in E} \{ f(x) - I(x) \}$ for all $f \in C_b^\uparrow$. -/
def SatisfiesMLP (J : Concentration E) (I : E → ℝ≥0∞) : Prop :=
  ∀ ⦃f : E → ℝ⦄, IsIncContBdd f →
    maxitiveIntegral J (fun x ↦ (f x : EReal)) = ⨆ x : E, (f x : EReal) - (I x : EReal)

@[simp]
lemma satisfiesMLDP_iff {J : Concentration E} {I : E → ℝ≥0∞} :
    SatisfiesMLDP J I ↔
      (∀ ⦃O : Set E⦄, IsOpenUpper O → -((⨅ x ∈ O, I x : ℝ≥0∞) : EReal) ≤ J O) ∧
      (∀ ⦃C : Set E⦄, IsClosedUpper C → J C ≤ -((⨅ x ∈ C, I x : ℝ≥0∞) : EReal)) :=
  Iff.rfl

@[simp]
lemma satisfiesMLP_iff {J : Concentration E} {I : E → ℝ≥0∞} :
    SatisfiesMLP J I ↔
      ∀ ⦃f : E → ℝ⦄, IsIncContBdd f →
        maxitiveIntegral J (fun x ↦ (f x : EReal)) = ⨆ x : E, (f x : EReal) - (I x : EReal) :=
  Iff.rfl

/-- The increasing lower semicontinuous envelope $f^\uparrow$ of $f : E \to [-\infty, \infty]$,
defined by $f^\uparrow(x) := \sup \{ g(x) : g \in L^\uparrow,\, g \le f \}$. -/
noncomputable def incLscEnvelope (f : E → EReal) (x : E) : EReal :=
  ⨆ (g : E → EReal) (_ : IsIncLsc g) (_ : g ≤ f), g x

lemma incLscEnvelope_def (f : E → EReal) (x : E) :
    incLscEnvelope f x = ⨆ (g : E → EReal) (_ : IsIncLsc g) (_ : g ≤ f), g x := by
  unfold incLscEnvelope
  rfl

/-- The nonnegative increasing lower semicontinuous envelope $I^\uparrow : E \to [0, \infty]$ of a
rate function $I : E \to [0, \infty]$. -/
noncomputable def rateIncLscEnvelope (I : E → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  (incLscEnvelope (fun y ↦ (I y : EReal)) x).toENNReal

lemma rateIncLscEnvelope_def (I : E → ℝ≥0∞) (x : E) :
    rateIncLscEnvelope I x = (incLscEnvelope (fun y ↦ (I y : EReal)) x).toENNReal := by
  unfold rateIncLscEnvelope
  rfl

end Concentrations

section SublinearAndTightness

/-- The set $\overline{B}(E)$ of Borel measurable functions $f : E \to [-\infty, \infty)$ that are
bounded from above. -/
def IsBorelBddAbove {E : Type*} [MeasurableSpace E] (f : E → EReal) : Prop :=
  Measurable f ∧ (∀ x, f x ≠ ⊤) ∧ ∃ M : ℝ, ∀ x, f x ≤ (M : EReal)

@[simp]
lemma isBorelBddAbove_iff {E : Type*} [MeasurableSpace E] {f : E → EReal} :
    IsBorelBddAbove f ↔ Measurable f ∧ (∀ x, f x ≠ ⊤) ∧ ∃ M : ℝ, ∀ x, f x ≤ (M : EReal) :=
  Iff.rfl

/-- A sublinear expectation $\mathcal{E} : \overline{B}(E) \to [-\infty, \infty)$ in the sense of
Section 7.1: monotone, subadditive, translation invariant, positively homogeneous, and finite
above. -/
structure IsSublinearExpectationOnBorel {E : Type*} [MeasurableSpace E]
    (ℰ : (E → EReal) → EReal) : Prop where
  /-- Values on $\overline{B}(E)$ lie in $[-\infty, \infty)$. -/
  ne_top : ∀ ⦃f : E → EReal⦄, IsBorelBddAbove f → ℰ f ≠ ⊤
  /-- Monotonicity: $\mathcal{E}(f) \le \mathcal{E}(g)$ whenever $f \le g$. -/
  mono : ∀ ⦃f g : E → EReal⦄, IsBorelBddAbove f → IsBorelBddAbove g → f ≤ g → ℰ f ≤ ℰ g
  /-- Subadditivity: $\mathcal{E}(f + g) \le \mathcal{E}(f) + \mathcal{E}(g)$. -/
  add_le : ∀ ⦃f g : E → EReal⦄, IsBorelBddAbove f → IsBorelBddAbove g →
    ℰ (fun x ↦ f x + g x) ≤ ℰ f + ℰ g
  /-- Translation equivariance: $\mathcal{E}(f + c) = \mathcal{E}(f) + c$ for all
  $c \in \mathbb{R}$. -/
  map_add_const : ∀ ⦃f : E → EReal⦄, IsBorelBddAbove f → ∀ c : ℝ,
    ℰ (fun x ↦ f x + (c : EReal)) = ℰ f + (c : EReal)
  /-- Positive homogeneity: $\mathcal{E}(\lambda f) = \lambda \mathcal{E}(f)$ for all
  $\lambda \ge 0$. -/
  map_smul_nonneg : ∀ ⦃f : E → EReal⦄, IsBorelBddAbove f → ∀ ⦃lam : ℝ⦄, 0 ≤ lam →
    ℰ (fun x ↦ (lam : EReal) * f x) = (lam : EReal) * ℰ f

/-- The capacity $\mu(A) := \mathcal{E}(1_A) \in [0, \infty]$ associated to a sublinear expectation
$\mathcal{E}$. -/
noncomputable def sublinearCapacity {E : Type*} (ℰ : (E → EReal) → EReal) (A : Set E) : ℝ≥0∞ :=
  (ℰ (fun x ↦ by classical exact if x ∈ A then 1 else 0)).toENNReal

lemma sublinearCapacity_def {E : Type*} (ℰ : (E → EReal) → EReal) (A : Set E) :
    sublinearCapacity ℰ A =
      (ℰ (fun x ↦ by classical exact if x ∈ A then 1 else 0)).toENNReal := by
  unfold sublinearCapacity
  rfl

/-- The asymptotic set function $A \mapsto \limsup_{n \to \infty} \frac{1}{n} \log \mu_n(A)$
associated to a sequence of $[0, \infty]$-valued capacities (indexed by `n : ℕ` with denominator
`n + 1`, matching $\mathbb{N} = \{1, 2, \dots\}$ in the paper). -/
noncomputable def asympLogRate {E : Type*} (μ : ℕ → Set E → ℝ≥0∞) (A : Set E) : EReal :=
  limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n A)) atTop

lemma asympLogRate_def {E : Type*} (μ : ℕ → Set E → ℝ≥0∞) (A : Set E) :
    asympLogRate μ A =
      limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n A)) atTop := by
  unfold asympLogRate
  rfl

/-- Convex tightness of an $E$-valued random variable $\xi$ under a probability measure
$\mathbb{P}$: for every $\varepsilon > 0$ there exists a convex compact $K \subseteq E$ with
$\mathbb{P}(\xi \in K) \ge 1 - \varepsilon$. -/
def IsConvexTight {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] (P : MeasureTheory.Measure Ω) (ξ : Ω → E) : Prop :=
  ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ K : Set E, Convex ℝ K ∧ IsCompact K ∧
    ENNReal.ofReal (1 - ε) ≤ P (ξ ⁻¹' K)

/-- Convex inner regularity of an $E$-valued random variable $\xi$ under $\mathbb{P}$: for every
$\varepsilon > 0$ and every convex open $O \subseteq E$, there exists a convex compact
$K \subseteq O$ such that $\mathbb{P}(\xi \in K) \ge \mathbb{P}(\xi \in O) - \varepsilon$. -/
def IsConvexInnerRegular {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] (P : MeasureTheory.Measure Ω) (ξ : Ω → E) : Prop :=
  ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃O : Set E⦄, Convex ℝ O → IsOpen O →
    ∃ K : Set E, Convex ℝ K ∧ IsCompact K ∧ K ⊆ O ∧
      P (ξ ⁻¹' O) ≤ P (ξ ⁻¹' K) + ENNReal.ofReal ε

lemma isConvexTight_iff {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] {P : MeasureTheory.Measure Ω} {ξ : Ω → E} :
    IsConvexTight P ξ ↔
      ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ K : Set E, Convex ℝ K ∧ IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ P (ξ ⁻¹' K) :=
  Iff.rfl

lemma isConvexInnerRegular_iff {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [AddCommMonoid E] [Module ℝ E] {P : MeasureTheory.Measure Ω} {ξ : Ω → E} :
    IsConvexInnerRegular P ξ ↔
      ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃O : Set E⦄, Convex ℝ O → IsOpen O →
        ∃ K : Set E, Convex ℝ K ∧ IsCompact K ∧ K ⊆ O ∧
          P (ξ ⁻¹' O) ≤ P (ξ ⁻¹' K) + ENNReal.ofReal ε :=
  Iff.rfl

end SublinearAndTightness

end Papers.arxiv_2103_15102
