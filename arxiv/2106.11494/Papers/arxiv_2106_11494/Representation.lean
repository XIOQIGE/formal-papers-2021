module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adam Bjorndahl and Joseph Y. Halpern, "Language-based Decisions", arXiv:2106.11494 (v1),
https://arxiv.org/abs/2106.11494 (EPTCS 335, 2021, pp. 55-67, DOI: 10.4204/EPTCS.335.5).
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2106_11494.Axioms

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Papers.arxiv_2106_11494.Models

/-!
# Canonical Model and Language-Based SEU Representation Theorem

This module formalizes the canonical selection model construction, well-definedness of the
canonical state-only utility function, and the main language-based subjective expected utility
(SEU) representation theorem from Adam Bjorndahl and Joseph Y. Halpern, *Language-based Decisions*
(`language-based_decisions.tex`, `arXiv:2106.11494v1`).

## Main declarations

- **State-dependent additive utility (`Section 3.3`)**:
  - `Papers.arxiv_2106_11494.inducedActPref`: preference relation $\succeq^*$ induced on
    `Set.range actionProfile`.
  - `Papers.arxiv_2106_11494.exists_stateDependentUtility`,
    `Papers.arxiv_2106_11494.exists_stateDependentUtility_inducedActPref`: existence of a
    state-dependent additive utility $u^* : 2^\Phi \times F \to \mathbb{R}$ from completeness and
    `(Canc)`.
- **Canonical basic model, well-orders, and selection function**:
  - `Papers.arxiv_2106_11494.canonicalModel`: basic model on $2^\Phi \times 2^\Phi$ with
    valuation depending only on the first coordinate (`canonicalModel_val_iff`,
    `canonicalModel_truthSet_iff`, `canonicalModel_mem_truthSet_atomFormula_iff`,
    `canonicalModel_theoryEquiv_iff`, `canonicalModel_isRich`).
  - `Papers.arxiv_2106_11494.canonicalOrder`: parametrized well-order family on
    $2^\Phi \times 2^\Phi$ refining atom orders on the first coordinate with $(X, W)$ least in
    each fiber (`canonicalOrder_fiber_least`, `canonicalOrder_diag_least`,
    `canonicalOrder_isLanguageBased`).
  - `Papers.arxiv_2106_11494.canonicalSelection`: canonical selection function satisfying
    $c((W, W'), \varphi) = (\mathrm{min}_\le(W, \varphi), W)$ (`canonicalSelection_select_eq`,
    `evalAction_doAct_canonicalSelection`, `evalAction_canonicalSelection`,
    `canonicalSelection_theoryEquiv_of_mem`, `canonicalSelection_select_diag_of_mem`).
- **Canonical utility and well-definedness**:
  - `Papers.arxiv_2106_11494.fiberMass`, `Papers.arxiv_2106_11494.canonicalUtility`,
    `Papers.arxiv_2106_11494.stateDependentUtility_eq_atomFormula_minAtom`,
    `Papers.arxiv_2106_11494.stateDependentUtility_eq_of_minAtom_eq`,
    `Papers.arxiv_2106_11494.canonicalUtility_eq_div_of_minAtom_eq`,
    `Papers.arxiv_2106_11494.canonicalUtility_wellDefined`,
    `Papers.arxiv_2106_11494.expectedUtility_canonicalModel_eq`: fiber mass, independence of
    $u^*(W, \varphi)$ from the choice of $\varphi$ with $\mathrm{min}_\le(W, \varphi) = X$, and
    expected utility reduction.
- **Canonical distributions and Representation Theorem**:
  - `Papers.arxiv_2106_11494.uniformProb`, `Papers.arxiv_2106_11494.diagonalProb`: uniform and
    diagonal probability distributions on $2^\Phi \times 2^\Phi$ with positive fiber masses.
  - `Papers.arxiv_2106_11494.canonicalSEURep_of_axioms`,
    `Papers.arxiv_2106_11494.canonicalSEURep_of_isProbDist`,
    `Papers.arxiv_2106_11494.exists_languageBasedSEURep`,
    `Papers.arxiv_2106_11494.exists_languageBasedSEURep_with_languageBasedOrder`: existence of a
    language-based SEU representation from completeness, `(Canc)`, `(Cent)`, `(SSC)`, and
    `(Trans)`.

## Source correspondence

References are to `language-based_decisions.tex`
(`arXiv:2106.11494v1`), Section 3.3 (`\label{sec:thm}`, lines 905–999) and Appendix A (lines
1199–1217):
- BEH Theorem 2 (lines 912–923): `inducedActPref`,
  `exists_stateDependentUtility`, `exists_stateDependentUtility_inducedActPref`.
- Canonical model and well-orders (lines 937–964): `canonicalModel_*`, `canonicalOrder_*`.
- Canonical selection function and `\label{eqn:move}` (lines 965–969): `canonicalSelection*`,
  `evalAction_doAct_canonicalSelection`, `evalAction_canonicalSelection`.
- Canonical utility and Lemma 6 (`\label{lem:wdf}`, lines 971–977, 1199–1217): `fiberMass`,
  `canonicalUtility*`, `stateDependentUtility_eq_*`.
- Theorem 1 (lines 907–999): `expectedUtility_canonicalModel_eq`, `canonicalSEURep_of_*`,
  `exists_languageBasedSEURep`, `exists_languageBasedSEURep_with_languageBasedOrder`.

## Formalization notes

See `Papers/arxiv_2106_11494/README.md` (`## Formalization Notes`).
-/

public section

universe u

namespace Papers.arxiv_2106_11494

open PropositionalLogic Order ProbabilityTheory

section StateDependentUtility

variable {Φ : Type*}

/-- The preference relation `succeq*` induced by `R` on the range of `actionProfile`:
`f succeq* g` holds iff there exist actions `α, β` with `actionProfile α = f`,
`actionProfile β = g`, and `R α β`. -/
def inducedActPref [Fintype Φ] {F : Finset (PropFormula Φ)}
    (R : Action F → Action F → Prop) (f g : Set.range (actionProfile (F := F))) : Prop :=
  ∃ α β : Action F, actionProfile α = f.1 ∧ actionProfile β = g.1 ∧ R α β

/-- Definitional equality unfolding `inducedActPref`. -/
lemma inducedActPref_def [Fintype Φ] {F : Finset (PropFormula Φ)}
    (R : Action F → Action F → Prop) (f g : Set.range (actionProfile (F := F))) :
    inducedActPref R f g =
      ∃ α β : Action F, actionProfile α = f.1 ∧ actionProfile β = g.1 ∧ R α β := by
  delta inducedActPref; rfl

@[simp, grind =]
lemma inducedActPref_iff [Fintype Φ] {F : Finset (PropFormula Φ)}
    {R : Action F → Action F → Prop} {f g : Set.range (actionProfile (F := F))} :
    inducedActPref R f g ↔
      ∃ α β : Action F, actionProfile α = f.1 ∧ actionProfile β = g.1 ∧ R α β := by
  rw [inducedActPref_def]

/-- Under `(Canc)`, the induced relation `inducedActPref R` is well-defined on `actionProfile`
representatives: `f_α succeq* f_β ↔ α succeq β`. -/
theorem inducedActPref_mk_iff [Fintype Φ] {F : Finset (PropFormula Φ)}
    {R : Action F → Action F → Prop} (hCanc : SatisfiesCanc R) (α β : Action F) :
    inducedActPref R ⟨actionProfile α, α, rfl⟩ ⟨actionProfile β, β, rfl⟩ ↔ R α β := by
  rw [inducedActPref_iff]
  refine ⟨?_, fun h ↦ ⟨α, β, rfl, rfl, h⟩⟩
  rintro ⟨α', β', hα, hβ, hR⟩
  have hα_ind : Indiff R α α' := hCanc.indiff_of_actionProfile_eq hα.symm
  have hβ_ind : Indiff R β' β := hCanc.indiff_of_actionProfile_eq hβ
  exact hCanc.trans (hCanc.trans (indiff_iff.mp hα_ind).1 hR) (indiff_iff.mp hβ_ind).1

/-- Under completeness and `(Canc)`, there exists a state-dependent real-valued utility function
`uStar : Finset Φ → F → ℝ` representing `R` additively along `actionProfile`. -/
theorem exists_stateDependentUtility [Fintype Φ] {F : Finset (PropFormula Φ)}
    {R : Action F → Action F → Prop}
    (hTot : ∀ α β : Action F, R α β ∨ R β α) (hCanc : SatisfiesCanc R) :
    ∃ uStar : Finset Φ → F → ℝ, ∀ α β : Action F,
      R α β ↔ ∑ W : Finset Φ, uStar W (actionProfile α W) ≥
        ∑ W : Finset Φ, uStar W (actionProfile β W) := by
  rw [satisfiesCanc_def] at hCanc
  exact (exists_additiveUtility_along_iff (actionProfile (F := F)) R).mpr ⟨hTot, hCanc⟩

/-- Under completeness and `(Canc)`, there exists a state-dependent real-valued utility function
`uStar : Finset Φ → F → ℝ` representing `inducedActPref R` additively on the range of
`actionProfile`. -/
theorem exists_stateDependentUtility_inducedActPref [Fintype Φ] {F : Finset (PropFormula Φ)}
    {R : Action F → Action F → Prop}
    (hTot : ∀ α β : Action F, R α β ∨ R β α) (hCanc : SatisfiesCanc R) :
    ∃ uStar : Finset Φ → F → ℝ, ∀ f g : Set.range (actionProfile (F := F)),
      inducedActPref R f g ↔
        ∑ W : Finset Φ, uStar W (f.1 W) ≥ ∑ W : Finset Φ, uStar W (g.1 W) := by
  obtain ⟨uStar, huStar⟩ := exists_stateDependentUtility hTot hCanc
  refine ⟨uStar, fun f g ↦ ?_⟩
  rcases f with ⟨_, α, rfl⟩
  rcases g with ⟨_, β, rfl⟩
  rw [inducedActPref_mk_iff hCanc α β, huStar α β]

end StateDependentUtility

section CanonicalModel

variable {Φ : Type*}

/-- The canonical basic model on `Finset Φ × Finset Φ` (pairs of atoms), where proposition `p`
holds at `(X, Y)` iff `atomFormula X` entails `.var p`. -/
def canonicalModel (Φ : Type*) [Fintype Φ] : BasicModel Φ (Finset Φ × Finset Φ) where
  nonempty := ⟨(∅, ∅)⟩
  val p := {ω : Finset Φ × Finset Φ | Entails (atomFormula ω.1) (.var p)}

/-- Definitional equality unfolding `canonicalModel`. -/
lemma canonicalModel_def (Φ : Type*) [Fintype Φ] :
    canonicalModel Φ =
      { nonempty := ⟨(∅, ∅)⟩
        val := fun p ↦ {ω : Finset Φ × Finset Φ | Entails (atomFormula ω.1) (.var p)} } := by
  delta canonicalModel; rfl

@[simp, grind =]
lemma canonicalModel_val_iff [Fintype Φ] (p : Φ) (ω : Finset Φ × Finset Φ) :
    ω ∈ (canonicalModel Φ).val p ↔ p ∈ ω.1 := by
  rw [canonicalModel_def]
  exact entails_atomFormula_var_iff ω.1 p

/-- In `canonicalModel Φ`, a state `ω = (X, Y)` satisfies `φ` iff `atomFormula X` entails `φ`. -/
@[simp, grind =]
theorem canonicalModel_truthSet_iff [Fintype Φ] (ω : Finset Φ × Finset Φ)
    (φ : PropFormula Φ) :
    ω ∈ (canonicalModel Φ).truthSet φ ↔ Entails (atomFormula ω.1) φ := by
  have hvalAt : valAt (canonicalModel Φ).val ω = indicator ω.1 := by
    funext p
    by_cases hp : p ∈ ω.1
    · rw [(valAt_eq_true_iff _ _ _).mpr ((canonicalModel_val_iff p ω).mpr hp),
        (indicator_eq_true_iff _ _).mpr hp]
    · rw [Bool.eq_false_iff.mpr (mt (valAt_eq_true_iff _ _ _).mp
          (mt (canonicalModel_val_iff p ω).mp hp)),
        (indicator_eq_false_iff _ _).mpr hp]
  rw [BasicModel.truthSet_def, mem_truthSet_iff_eval, hvalAt, entails_atomFormula_iff_eval]

/-- In `canonicalModel Φ`, a state `ω` satisfies `atomFormula X` iff `ω.1 = X`. -/
theorem canonicalModel_mem_truthSet_atomFormula_iff [Fintype Φ] (ω : Finset Φ × Finset Φ)
    (X : Finset Φ) :
    ω ∈ (canonicalModel Φ).truthSet (atomFormula X) ↔ ω.1 = X := by
  rw [canonicalModel_truthSet_iff, entails_atomFormula_atomFormula_iff]

/-- In `canonicalModel Φ`, two states are theory-equivalent iff their first coordinates agree. -/
@[simp, grind =]
theorem canonicalModel_theoryEquiv_iff [Fintype Φ] (ω₁ ω₂ : Finset Φ × Finset Φ) :
    (canonicalModel Φ).TheoryEquiv ω₁ ω₂ ↔ ω₁.1 = ω₂.1 := by
  rw [BasicModel.theoryEquiv_iff_forall_var]
  simp only [canonicalModel_val_iff, Finset.ext_iff]

/-- Whenever every formula in `F` is classically satisfiable, `canonicalModel Φ` is `F`-rich. -/
theorem canonicalModel_isRich [Fintype Φ] {F : Finset (PropFormula Φ)}
    (hSat : ∀ φ ∈ F, IsSatisfiable φ) :
    (canonicalModel Φ).IsRich F := by
  rw [BasicModel.isRich_iff]
  intro φ hφ
  obtain ⟨X, hX⟩ := (compatibleAtoms_nonempty_iff φ).mpr (hSat φ hφ)
  exact ⟨(X, ∅), (canonicalModel_truthSet_iff (X, ∅) φ).mpr ((mem_compatibleAtoms_iff X φ).mp hX)⟩

/-- Canonical parametrized linear order on `Finset Φ × Finset Φ` extending `leAtom ω.1` on the
first coordinate with `(X, ω.1)` least in every fiber `{X} × Finset Φ`. -/
noncomputable def canonicalOrder [Fintype Φ]
    (leAtom : Finset Φ → Finset Φ → Finset Φ → Prop)
    (hleAtom : ∀ W : Finset Φ, IsLinearOrder (Finset Φ) (leAtom W))
    (ω : Finset Φ × Finset Φ) :
    (Finset Φ × Finset Φ) → (Finset Φ × Finset Φ) → Prop :=
  Classical.choose (exists_isLinearOrder_prod_fst_with_fiber_least (hleAtom ω.1) ω.1)

/-- Definitional equality unfolding `canonicalOrder`. -/
lemma canonicalOrder_def [Fintype Φ]
    (leAtom : Finset Φ → Finset Φ → Finset Φ → Prop)
    (hleAtom : ∀ W : Finset Φ, IsLinearOrder (Finset Φ) (leAtom W))
    (ω : Finset Φ × Finset Φ) :
    canonicalOrder leAtom hleAtom ω =
      Classical.choose (exists_isLinearOrder_prod_fst_with_fiber_least (hleAtom ω.1) ω.1) := by
  delta canonicalOrder; rfl

/-- `canonicalOrder leAtom hleAtom ω` depends only on the first coordinate `ω.1`. -/
theorem canonicalOrder_eq_of_fst_eq [Fintype Φ]
    (leAtom : Finset Φ → Finset Φ → Finset Φ → Prop)
    (hleAtom : ∀ W : Finset Φ, IsLinearOrder (Finset Φ) (leAtom W))
    {ω₁ ω₂ : Finset Φ × Finset Φ} (h : ω₁.1 = ω₂.1) :
    canonicalOrder leAtom hleAtom ω₁ = canonicalOrder leAtom hleAtom ω₂ := by
  simp only [canonicalOrder_def, h]

/-- Each relation `canonicalOrder leAtom hleAtom ω` is a linear order on `Finset Φ × Finset Φ`. -/
theorem canonicalOrder_isLinearOrder [Fintype Φ]
    (leAtom : Finset Φ → Finset Φ → Finset Φ → Prop)
    (hleAtom : ∀ W : Finset Φ, IsLinearOrder (Finset Φ) (leAtom W))
    (ω : Finset Φ × Finset Φ) :
    IsLinearOrder (Finset Φ × Finset Φ) (canonicalOrder leAtom hleAtom ω) := by
  rw [canonicalOrder_def]
  exact (Classical.choose_spec
    (exists_isLinearOrder_prod_fst_with_fiber_least (hleAtom ω.1) ω.1)).1

/-- Each relation `canonicalOrder leAtom hleAtom ω` is a well-order on `Finset Φ × Finset Φ`. -/
theorem canonicalOrder_isWellOrderRel [Fintype Φ]
    (leAtom : Finset Φ → Finset Φ → Finset Φ → Prop)
    (hleAtom : ∀ W : Finset Φ, IsLinearOrder (Finset Φ) (leAtom W))
    (ω : Finset Φ × Finset Φ) :
    IsWellOrderRel (canonicalOrder leAtom hleAtom ω) :=
  isWellOrderRel_of_finite (canonicalOrder_isLinearOrder leAtom hleAtom ω)

/-- `canonicalOrder` projects weakly to `leAtom` on first coordinates. -/
theorem canonicalOrder_fst [Fintype Φ]
    (leAtom : Finset Φ → Finset Φ → Finset Φ → Prop)
    (hleAtom : ∀ W : Finset Φ, IsLinearOrder (Finset Φ) (leAtom W))
    {W W' X X' Y Y' : Finset Φ} (h : canonicalOrder leAtom hleAtom (W, W') (X, X') (Y, Y')) :
    leAtom W X Y := by
  rw [canonicalOrder_def] at h
  exact (Classical.choose_spec
    (exists_isLinearOrder_prod_fst_with_fiber_least (hleAtom W) W)).2.1 (X, X') (Y, Y') h

/-- Strict comparisons in `leAtom W` lift to strict comparisons in `canonicalOrder`. -/
theorem canonicalOrder_strict_fst [Fintype Φ]
    (leAtom : Finset Φ → Finset Φ → Finset Φ → Prop)
    (hleAtom : ∀ W : Finset Φ, IsLinearOrder (Finset Φ) (leAtom W))
    {W W' X X' Y Y' : Finset Φ} (h : StrictPart (leAtom W) X Y) :
    StrictPart (canonicalOrder leAtom hleAtom (W, W')) (X, X') (Y, Y') := by
  rw [canonicalOrder_def]
  exact (Classical.choose_spec
    (exists_isLinearOrder_prod_fst_with_fiber_least (hleAtom W) W)).2.2.1 (X, X') (Y, Y') h

/-- In `canonicalOrder` indexed by `(W, W')`, the state `(X, W)` is least in the fiber
`{X} × Finset Φ`. -/
theorem canonicalOrder_fiber_least [Fintype Φ]
    (leAtom : Finset Φ → Finset Φ → Finset Φ → Prop)
    (hleAtom : ∀ W : Finset Φ, IsLinearOrder (Finset Φ) (leAtom W))
    (W W' X Y : Finset Φ) :
    canonicalOrder leAtom hleAtom (W, W') (X, W) (X, Y) := by
  rw [canonicalOrder_def]
  exact (Classical.choose_spec
    (exists_isLinearOrder_prod_fst_with_fiber_least (hleAtom W) W)).2.2.2 X Y

/-- When `W` is `leAtom W`-least in `Finset Φ`, `(W, W)` is `canonicalOrder`-least in
`Finset Φ × Finset Φ`. -/
theorem canonicalOrder_diag_least [Fintype Φ]
    (leAtom : Finset Φ → Finset Φ → Finset Φ → Prop)
    (hleAtom : ∀ W : Finset Φ, IsLinearOrder (Finset Φ) (leAtom W))
    {W : Finset Φ} (hLeast : ∀ X : Finset Φ, leAtom W W X) (W' X Y : Finset Φ) :
    canonicalOrder leAtom hleAtom (W, W') (W, W) (X, Y) := by
  by_cases hne : W = X
  · subst hne
    exact canonicalOrder_fiber_least leAtom hleAtom W W' W Y
  · exact (canonicalOrder_strict_fst leAtom hleAtom (W' := W') (X' := W) (Y' := Y)
      ⟨hLeast X, fun hXW ↦ hne ((hleAtom W).antisymm W X (hLeast X) hXW)⟩).1

/-- The canonical well-order family `canonicalOrder` is language-based relative to
`canonicalModel Φ`. -/
theorem canonicalOrder_isLanguageBased [Fintype Φ]
    (leAtom : Finset Φ → Finset Φ → Finset Φ → Prop)
    (hleAtom : ∀ W : Finset Φ, IsLinearOrder (Finset Φ) (leAtom W)) :
    IsLanguageBased (canonicalModel Φ) (canonicalOrder leAtom hleAtom) := by
  refine isLanguageBased_of_convex
    (fun ω ↦ canonicalOrder_isWellOrderRel leAtom hleAtom ω) ?_ ?_
  · rintro ⟨W, W'⟩ ⟨X₁, Y₁⟩ ⟨X₂, Y₂⟩ ⟨X₃, Y₃⟩ h12 h13 h32
    rw [canonicalModel_theoryEquiv_iff] at h12 ⊢
    dsimp only at h12 ⊢
    have hle13 : leAtom W X₁ X₃ := canonicalOrder_fst leAtom hleAtom h13
    have hle32 : leAtom W X₃ X₂ := canonicalOrder_fst leAtom hleAtom h32
    rw [← h12] at hle32
    exact (hleAtom W).antisymm X₃ X₁ hle32 hle13
  · intro ω ω' ω₁ ω₂ hω _
    rw [canonicalModel_theoryEquiv_iff] at hω
    rw [canonicalOrder_eq_of_fst_eq leAtom hleAtom hω]

/-- The canonical selection function on `canonicalModel Φ` induced by `canonicalOrder`. -/
noncomputable def canonicalSelection [Fintype Φ] {F : Finset (PropFormula Φ)}
    (hSat : ∀ φ ∈ F, IsSatisfiable φ) (leAtom : Finset Φ → Finset Φ → Finset Φ → Prop)
    (hleAtom : ∀ W : Finset Φ, IsLinearOrder (Finset Φ) (leAtom W)) :
    SelectionFunction (canonicalModel Φ) F :=
  SelectionFunction.ofWellOrders (canonicalModel Φ) F (canonicalOrder leAtom hleAtom)
    (fun ω ↦ canonicalOrder_isWellOrderRel leAtom hleAtom ω) (canonicalModel_isRich hSat)

/-- `canonicalSelection` is induced by `canonicalOrder`. -/
theorem canonicalSelection_inducedBy [Fintype Φ] {F : Finset (PropFormula Φ)}
    (hSat : ∀ φ ∈ F, IsSatisfiable φ) (leAtom : Finset Φ → Finset Φ → Finset Φ → Prop)
    (hleAtom : ∀ W : Finset Φ, IsLinearOrder (Finset Φ) (leAtom W)) :
    (canonicalSelection hSat leAtom hleAtom).InducedBy (canonicalOrder leAtom hleAtom) := by
  delta canonicalSelection
  exact SelectionFunction.ofWellOrders_inducedBy (canonicalModel Φ) F
    (canonicalOrder leAtom hleAtom) (fun ω ↦ canonicalOrder_isWellOrderRel leAtom hleAtom ω)
    (canonicalModel_isRich hSat)

/-- Transition identity for `canonicalSelection`: from any state `(W, W')`, selecting for `φ ∈ F`
yields `(minAtom (leAtom W) (hleAtom W) φ, W)`. -/
theorem canonicalSelection_select_eq [Fintype Φ] {F : Finset (PropFormula Φ)}
    (hSat : ∀ φ ∈ F, IsSatisfiable φ) (leAtom : Finset Φ → Finset Φ → Finset Φ → Prop)
    (hleAtom : ∀ W : Finset Φ, IsLinearOrder (Finset Φ) (leAtom W))
    (W W' : Finset Φ) (φ : F) :
    (canonicalSelection hSat leAtom hleAtom).select (W, W') φ =
      (minAtom (leAtom W) (hleAtom W) φ.1 (hSat φ.1 φ.2), W) := by
  let X : Finset Φ := minAtom (leAtom W) (hleAtom W) φ.1 (hSat φ.1 φ.2)
  have hmem : (X, W) ∈ (canonicalModel Φ).truthSet φ.1 :=
    (canonicalModel_truthSet_iff (X, W) φ.1).mpr
      (minAtom_entails (leAtom W) (hleAtom W) φ.1 (hSat φ.1 φ.2))
  refine (canonicalSelection_inducedBy hSat leAtom hleAtom).select_eq_of_isLeast
    (W, W') φ hmem ?_
  rintro ⟨Y, Y'⟩ hY
  have hYent : Entails (atomFormula Y) φ.1 := (canonicalModel_truthSet_iff (Y, Y') φ.1).mp hY
  have hleXY : leAtom W X Y := minAtom_le_of_entails (leAtom W) (hleAtom W) (hSat φ.1 φ.2) hYent
  by_cases hXY : X = Y
  · subst hXY
    exact canonicalOrder_fiber_least leAtom hleAtom W W' X Y'
  · have hstrict : StrictPart (leAtom W) X Y :=
      ⟨hleXY, fun hYX ↦ hXY ((hleAtom W).antisymm X Y hleXY hYX)⟩
    exact (canonicalOrder_strict_fst leAtom hleAtom (W' := W') (X' := W) (Y' := Y') hstrict).1

/-- Evaluation of a primitive action `do(φ)` under `canonicalSelection`. -/
theorem evalAction_doAct_canonicalSelection [Fintype Φ] {F : Finset (PropFormula Φ)}
    (hSat : ∀ φ ∈ F, IsSatisfiable φ) (leAtom : Finset Φ → Finset Φ → Finset Φ → Prop)
    (hleAtom : ∀ W : Finset Φ, IsLinearOrder (Finset Φ) (leAtom W))
    (W W' : Finset Φ) (φ : F) :
    evalAction (canonicalSelection hSat leAtom hleAtom) (.doAct φ) (W, W') =
      (minAtom (leAtom W) (hleAtom W) φ.1 (hSat φ.1 φ.2), W) := by
  rw [evalAction_doAct, canonicalSelection_select_eq]

/-- Evaluation of an arbitrary action `α : Action F` under `canonicalSelection`. -/
theorem evalAction_canonicalSelection [Fintype Φ] {F : Finset (PropFormula Φ)}
    (hSat : ∀ φ ∈ F, IsSatisfiable φ) (leAtom : Finset Φ → Finset Φ → Finset Φ → Prop)
    (hleAtom : ∀ W : Finset Φ, IsLinearOrder (Finset Φ) (leAtom W))
    (α : Action F) (W W' : Finset Φ) :
    evalAction (canonicalSelection hSat leAtom hleAtom) α (W, W') =
      (minAtom (leAtom W) (hleAtom W) (actionProfile α W).1
        (hSat _ (actionProfile α W).2), W) := by
  have hW : (W, W') ∈ (canonicalModel Φ).truthSet (atomFormula W) :=
    (canonicalModel_mem_truthSet_atomFormula_iff (W, W') W).mpr rfl
  rw [evalAction_eq_select_actionProfile _ α hW, canonicalSelection_select_eq]

private lemma minAtom_eq_of_least_of_entails [Fintype Φ]
    {le : Finset Φ → Finset Φ → Prop} (hle : IsLinearOrder (Finset Φ) le)
    {W : Finset Φ} (hW : ∀ X : Finset Φ, le W X)
    {φ : PropFormula Φ} (hSat : IsSatisfiable φ) (hent : Entails (atomFormula W) φ) :
    minAtom le hle φ hSat = W :=
  minAtom_eq_of_isLeast hle hSat ((mem_compatibleAtoms_iff W φ).mpr hent) fun Y _ ↦ hW Y

/-- When `W` is `leAtom W`-minimal for every `W`, `canonicalSelection` preserves theory equivalence
whenever `φ` already holds at `ω`. -/
theorem canonicalSelection_theoryEquiv_of_mem [Fintype Φ] {F : Finset (PropFormula Φ)}
    (hSat : ∀ φ ∈ F, IsSatisfiable φ) (leAtom : Finset Φ → Finset Φ → Finset Φ → Prop)
    (hleAtom : ∀ W : Finset Φ, IsLinearOrder (Finset Φ) (leAtom W))
    (hLeast : ∀ W X : Finset Φ, leAtom W W X) (ω : Finset Φ × Finset Φ) (φ : F)
    (hω : ω ∈ (canonicalModel Φ).truthSet φ.1) :
    (canonicalModel Φ).TheoryEquiv
      ((canonicalSelection hSat leAtom hleAtom).select ω φ) ω := by
  rcases ω with ⟨W, W'⟩
  have hent : Entails (atomFormula W) φ.1 := (canonicalModel_truthSet_iff (W, W') φ.1).mp hω
  rw [canonicalSelection_select_eq, canonicalModel_theoryEquiv_iff]
  exact minAtom_eq_of_least_of_entails (hleAtom W) (hLeast W) (hSat φ.1 φ.2) hent

/-- When `W` is `leAtom W`-minimal for every `W`, `canonicalSelection` is strictly centered on
diagonal states `(W, W)`. -/
theorem canonicalSelection_select_diag_of_mem [Fintype Φ] {F : Finset (PropFormula Φ)}
    (hSat : ∀ φ ∈ F, IsSatisfiable φ) (leAtom : Finset Φ → Finset Φ → Finset Φ → Prop)
    (hleAtom : ∀ W : Finset Φ, IsLinearOrder (Finset Φ) (leAtom W))
    (hLeast : ∀ W X : Finset Φ, leAtom W W X) (W : Finset Φ) (φ : F)
    (hW : (W, W) ∈ (canonicalModel Φ).truthSet φ.1) :
    (canonicalSelection hSat leAtom hleAtom).select (W, W) φ = (W, W) := by
  have hent : Entails (atomFormula W) φ.1 := (canonicalModel_truthSet_iff (W, W) φ.1).mp hW
  rw [canonicalSelection_select_eq,
    minAtom_eq_of_least_of_entails (hleAtom W) (hLeast W) (hSat φ.1 φ.2) hent]

end CanonicalModel

section CanonicalUtilityAndWellDefinedness

variable {Φ : Type*}

/-- Under `(SSC)` and an additive state-dependent utility `uStar` representing `R` along
`actionProfile`, any linear order `leW` refining `atomPreorder ... R W` yields
`uStar W φ = uStar W (atomFormula (minAtom leW hleW φ))` for every satisfiable `φ ∈ F`. -/
theorem stateDependentUtility_eq_atomFormula_minAtom [Fintype Φ] {F : Finset (PropFormula Φ)}
    {hTop : (.top : PropFormula Φ) ∈ F} {hAtoms : ∀ X : Finset Φ, atomFormula X ∈ F}
    {hDisj : ∀ X Y : Finset Φ, .or (atomFormula X) (atomFormula Y) ∈ F}
    {R : Action F → Action F → Prop} {uStar : Finset Φ → F → ℝ}
    (huStar : ∀ α β : Action F, R α β ↔
      ∑ Z : Finset Φ, uStar Z (actionProfile α Z) ≥ ∑ Z : Finset Φ, uStar Z (actionProfile β Z))
    (hSSC : SatisfiesSSC hTop R) (W : Finset Φ) (leW : Finset Φ → Finset Φ → Prop)
    (hleW : IsLinearOrder (Finset Φ) leW)
    (href : ∀ X Y : Finset Φ, leW X Y → atomPreorder hTop hAtoms hDisj R W X Y)
    (φ : F) (hSatφ : IsSatisfiable φ.1) :
    uStar W φ = uStar W ⟨atomFormula (minAtom leW hleW φ.1 hSatφ), hAtoms _⟩ := by
  classical
  have htrans : ∀ a b c : Action F, R a b → R b c → R a c := fun a b c hab hbc ↦
    (huStar a c).mpr (((huStar b c).mp hbc).trans ((huStar a b).mp hab))
  let X : Finset Φ := minAtom leW hleW φ.1 hSatφ
  let φX : F := ⟨atomFormula X, hAtoms X⟩
  have hind : CondIndiff hTop R (atomFormula W) (.doAct φ) (.doAct φX) :=
    condIndiff_do_minAtom hSSC htrans W leW hleW href φ hSatφ
  rw [condIndiff_iff, indiff_iff] at hind
  let α : Action F := Action.ifThen hTop (atomFormula W) (.doAct φ)
  let β : Action F := Action.ifThen hTop (atomFormula W) (.doAct φX)
  have hsum_eq : ∑ Z : Finset Φ, uStar Z (actionProfile α Z) =
      ∑ Z : Finset Φ, uStar Z (actionProfile β Z) :=
    le_antisymm ((huStar β α).mp hind.2) ((huStar α β).mp hind.1)
  have hsplit : ∀ γ : Action F,
      uStar W (actionProfile γ W) +
          ∑ Z ∈ (Finset.univ : Finset (Finset Φ)).erase W, uStar Z (actionProfile γ Z) =
        ∑ Z : Finset Φ, uStar Z (actionProfile γ Z) := fun γ ↦
    Finset.add_sum_erase Finset.univ (fun Z ↦ uStar Z (actionProfile γ Z)) (Finset.mem_univ W)
  have herase_eq :
      ∑ Z ∈ (Finset.univ : Finset (Finset Φ)).erase W, uStar Z (actionProfile α Z) =
        ∑ Z ∈ (Finset.univ : Finset (Finset Φ)).erase W, uStar Z (actionProfile β Z) := by
    refine Finset.sum_congr rfl fun Z hZ ↦ ?_
    have hnot : ¬ Entails (atomFormula Z) (atomFormula W) :=
      (entails_atomFormula_atomFormula_iff Z W).not.mpr (Finset.mem_erase.mp hZ).1
    simp only [α, β, actionProfile_ifThen_of_not_entails hTop _ hnot]
  have hW_eq : uStar W (actionProfile α W) = uStar W (actionProfile β W) := by
    have h1 := hsplit α
    have h2 := hsplit β
    linarith
  simpa only [α, β, actionProfile_ifThen_of_entails hTop _ (Entails.refl _),
    actionProfile_doAct] using hW_eq

/-- Under `(SSC)` and an additive state-dependent utility `uStar` representing `R`, any two
satisfiable formulas `φ, φ' ∈ F` sharing the same `leW`-minimal compatible atom have equal
state-dependent utility at `W`. -/
theorem stateDependentUtility_eq_of_minAtom_eq [Fintype Φ] {F : Finset (PropFormula Φ)}
    {hTop : (.top : PropFormula Φ) ∈ F} {hAtoms : ∀ X : Finset Φ, atomFormula X ∈ F}
    {hDisj : ∀ X Y : Finset Φ, .or (atomFormula X) (atomFormula Y) ∈ F}
    {R : Action F → Action F → Prop} {uStar : Finset Φ → F → ℝ}
    (huStar : ∀ α β : Action F, R α β ↔
      ∑ Z : Finset Φ, uStar Z (actionProfile α Z) ≥ ∑ Z : Finset Φ, uStar Z (actionProfile β Z))
    (hSSC : SatisfiesSSC hTop R) (W : Finset Φ) (leW : Finset Φ → Finset Φ → Prop)
    (hleW : IsLinearOrder (Finset Φ) leW)
    (href : ∀ X Y : Finset Φ, leW X Y → atomPreorder hTop hAtoms hDisj R W X Y)
    {φ φ' : F} {hSatφ : IsSatisfiable φ.1} {hSatφ' : IsSatisfiable φ'.1}
    (hmin : minAtom leW hleW φ.1 hSatφ = minAtom leW hleW φ'.1 hSatφ') :
    uStar W φ = uStar W φ' := by
  rw [stateDependentUtility_eq_atomFormula_minAtom huStar hSSC W leW hleW href φ hSatφ,
    stateDependentUtility_eq_atomFormula_minAtom huStar hSSC W leW hleW href φ' hSatφ', hmin]

/-- Total probability mass `π(Ω_W) = ∑ W', π(W, W')` assigned to the fiber
`Ω_W = {(W, W') | W' ∈ 2^Φ}`. -/
def fiberMass [Fintype Φ] (π : (Finset Φ × Finset Φ) → ℝ) (W : Finset Φ) : ℝ :=
  ∑ W' : Finset Φ, π (W, W')

/-- Definitional equality unfolding `fiberMass`. -/
lemma fiberMass_def [Fintype Φ] (π : (Finset Φ × Finset Φ) → ℝ) (W : Finset Φ) :
    fiberMass π W = ∑ W' : Finset Φ, π (W, W') := by
  delta fiberMass; rfl

/-- Canonical state-only utility function `u(X, W) = uStar W (atomFormula X) / fiberMass π W` on
`Finset Φ × Finset Φ`. -/
noncomputable def canonicalUtility [Fintype Φ] {F : Finset (PropFormula Φ)}
    (uStar : Finset Φ → F → ℝ) (hAtoms : ∀ X : Finset Φ, atomFormula X ∈ F)
    (π : (Finset Φ × Finset Φ) → ℝ) (ω : Finset Φ × Finset Φ) : ℝ :=
  uStar ω.2 ⟨atomFormula ω.1, hAtoms ω.1⟩ / fiberMass π ω.2

/-- Definitional equality unfolding `canonicalUtility`. -/
lemma canonicalUtility_def [Fintype Φ] {F : Finset (PropFormula Φ)}
    (uStar : Finset Φ → F → ℝ) (hAtoms : ∀ X : Finset Φ, atomFormula X ∈ F)
    (π : (Finset Φ × Finset Φ) → ℝ) (ω : Finset Φ × Finset Φ) :
    canonicalUtility uStar hAtoms π ω =
      uStar ω.2 ⟨atomFormula ω.1, hAtoms ω.1⟩ / fiberMass π ω.2 := by
  delta canonicalUtility; rfl

/-- For any satisfiable `φ ∈ F` with `minAtom leW hleW φ = X`, the canonical utility at `(X, W)`
equals `uStar W φ / fiberMass π W`. -/
theorem canonicalUtility_eq_div_of_minAtom_eq [Fintype Φ] {F : Finset (PropFormula Φ)}
    {hTop : (.top : PropFormula Φ) ∈ F} {hAtoms : ∀ X : Finset Φ, atomFormula X ∈ F}
    {hDisj : ∀ X Y : Finset Φ, .or (atomFormula X) (atomFormula Y) ∈ F}
    {R : Action F → Action F → Prop} {uStar : Finset Φ → F → ℝ}
    (huStar : ∀ α β : Action F, R α β ↔
      ∑ Z : Finset Φ, uStar Z (actionProfile α Z) ≥ ∑ Z : Finset Φ, uStar Z (actionProfile β Z))
    (hSSC : SatisfiesSSC hTop R) (W : Finset Φ) (leW : Finset Φ → Finset Φ → Prop)
    (hleW : IsLinearOrder (Finset Φ) leW)
    (href : ∀ X Y : Finset Φ, leW X Y → atomPreorder hTop hAtoms hDisj R W X Y)
    (π : (Finset Φ × Finset Φ) → ℝ) (φ : F) (hSatφ : IsSatisfiable φ.1) {X : Finset Φ}
    (hX : minAtom leW hleW φ.1 hSatφ = X) :
    canonicalUtility uStar hAtoms π (X, W) = uStar W φ / fiberMass π W := by
  rw [canonicalUtility_def, ← hX,
    ← stateDependentUtility_eq_atomFormula_minAtom huStar hSSC W leW hleW href φ hSatφ]

/-- Well-definedness of the canonical utility specification: for every pair of atoms `(X, W)`,
there exists a satisfiable `φ ∈ F` with `minAtom leW hleW φ = X`, and the ratio
`uStar W φ / fiberMass π W` is independent of the choice of such `φ`. -/
theorem canonicalUtility_wellDefined [Fintype Φ] {F : Finset (PropFormula Φ)}
    {hTop : (.top : PropFormula Φ) ∈ F} {hAtoms : ∀ X : Finset Φ, atomFormula X ∈ F}
    {hDisj : ∀ X Y : Finset Φ, .or (atomFormula X) (atomFormula Y) ∈ F}
    {R : Action F → Action F → Prop} {uStar : Finset Φ → F → ℝ}
    (huStar : ∀ α β : Action F, R α β ↔
      ∑ Z : Finset Φ, uStar Z (actionProfile α Z) ≥ ∑ Z : Finset Φ, uStar Z (actionProfile β Z))
    (hSSC : SatisfiesSSC hTop R) (W : Finset Φ) (leW : Finset Φ → Finset Φ → Prop)
    (hleW : IsLinearOrder (Finset Φ) leW)
    (href : ∀ X Y : Finset Φ, leW X Y → atomPreorder hTop hAtoms hDisj R W X Y)
    (π : (Finset Φ × Finset Φ) → ℝ) (X : Finset Φ) :
    (∃ (φ : F) (hSatφ : IsSatisfiable φ.1), minAtom leW hleW φ.1 hSatφ = X) ∧
      ∀ (φ φ' : F) (hSatφ : IsSatisfiable φ.1) (hSatφ' : IsSatisfiable φ'.1),
        minAtom leW hleW φ.1 hSatφ = X → minAtom leW hleW φ'.1 hSatφ' = X →
        uStar W φ / fiberMass π W = uStar W φ' / fiberMass π W := by
  refine ⟨⟨⟨atomFormula X, hAtoms X⟩,
    ⟨indicator X, (eval_indicator_atomFormula_iff X X).mpr rfl⟩,
    minAtom_atomFormula leW hleW X _⟩, fun φ φ' hSatφ hSatφ' hφ hφ' ↦ ?_⟩
  rw [stateDependentUtility_eq_of_minAtom_eq huStar hSSC W leW hleW href (hφ.trans hφ'.symm)]

/-- Expected utility of any action `α` in the canonical selection model with `canonicalUtility`
equals the additive state-dependent utility sum `∑ W, uStar W (actionProfile α W)`. -/
theorem expectedUtility_canonicalModel_eq [Fintype Φ] {F : Finset (PropFormula Φ)}
    (hSat : ∀ φ ∈ F, IsSatisfiable φ) {hTop : (.top : PropFormula Φ) ∈ F}
    (hAtoms : ∀ X : Finset Φ, atomFormula X ∈ F)
    {hDisj : ∀ X Y : Finset Φ, .or (atomFormula X) (atomFormula Y) ∈ F}
    {R : Action F → Action F → Prop} {uStar : Finset Φ → F → ℝ}
    (huStar : ∀ α β : Action F, R α β ↔
      ∑ Z : Finset Φ, uStar Z (actionProfile α Z) ≥ ∑ Z : Finset Φ, uStar Z (actionProfile β Z))
    (hSSC : SatisfiesSSC hTop R) (leAtom : Finset Φ → Finset Φ → Finset Φ → Prop)
    (hleAtom : ∀ W : Finset Φ, IsLinearOrder (Finset Φ) (leAtom W))
    (href : ∀ W X Y : Finset Φ, leAtom W X Y → atomPreorder hTop hAtoms hDisj R W X Y)
    {π : (Finset Φ × Finset Φ) → ℝ} (hπPos : ∀ W : Finset Φ, 0 < fiberMass π W)
    (α : Action F) :
    expectedUtility (canonicalSelection hSat leAtom hleAtom) π
        (canonicalUtility uStar hAtoms π) α =
      ∑ W : Finset Φ, uStar W (actionProfile α W) := by
  rw [expectedUtility_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  have hconst : ∀ W' : Finset Φ,
      canonicalUtility uStar hAtoms π
          (evalAction (canonicalSelection hSat leAtom hleAtom) α (W, W')) =
        uStar W (actionProfile α W) / fiberMass π W := fun W' ↦ by
    rw [evalAction_canonicalSelection]
    exact canonicalUtility_eq_div_of_minAtom_eq huStar hSSC W (leAtom W) (hleAtom W) (href W) π
      (actionProfile α W) (hSat _ (actionProfile α W).2) rfl
  simp_rw [hconst, ← Finset.sum_mul, ← fiberMass_def]
  exact mul_div_cancel₀ _ (hπPos W).ne'

end CanonicalUtilityAndWellDefinedness

section CanonicalProbabilitiesAndTheorem

variable {Φ : Type u}

/-- The uniform probability distribution on `Finset Φ × Finset Φ`. -/
noncomputable def uniformProb (Φ : Type*) [Fintype Φ] : (Finset Φ × Finset Φ) → ℝ :=
  fun _ ↦ (1 : ℝ) / (Fintype.card (Finset Φ × Finset Φ) : ℝ)

/-- Definitional equality unfolding `uniformProb`. -/
lemma uniformProb_def (Φ : Type*) [Fintype Φ] (ω : Finset Φ × Finset Φ) :
    uniformProb Φ ω = (1 : ℝ) / (Fintype.card (Finset Φ × Finset Φ) : ℝ) := by
  delta uniformProb; rfl

/-- Every state has strictly positive probability under `uniformProb Φ`. -/
theorem uniformProb_pos (Φ : Type*) [Fintype Φ] (ω : Finset Φ × Finset Φ) :
    0 < uniformProb Φ ω := by
  have _ : Nonempty (Finset Φ × Finset Φ) := ⟨(∅, ∅)⟩
  rw [uniformProb_def]
  exact div_pos one_pos (Nat.cast_pos.mpr Fintype.card_pos)

/-- `uniformProb Φ` is everywhere nonnegative. -/
theorem uniformProb_nonneg (Φ : Type*) [Fintype Φ] (ω : Finset Φ × Finset Φ) :
    0 ≤ uniformProb Φ ω :=
  (uniformProb_pos Φ ω).le

/-- The probabilities under `uniformProb Φ` sum to `1`. -/
theorem sum_uniformProb (Φ : Type*) [Fintype Φ] :
    ∑ ω : Finset Φ × Finset Φ, uniformProb Φ ω = 1 := by
  have _ : Nonempty (Finset Φ × Finset Φ) := ⟨(∅, ∅)⟩
  have hne : (Fintype.card (Finset Φ × Finset Φ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [uniformProb_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div,
    div_self hne]

/-- Every fiber has strictly positive mass under `uniformProb Φ`. -/
theorem fiberMass_uniformProb_pos (Φ : Type*) [Fintype Φ] (W : Finset Φ) :
    0 < fiberMass (uniformProb Φ) W := by
  rw [fiberMass_def]
  exact Finset.sum_pos (fun W' _ ↦ uniformProb_pos Φ (W, W')) ⟨∅, Finset.mem_univ _⟩

/-- The diagonal probability distribution on `Finset Φ × Finset Φ`, placing uniform mass
`1 / |2^Φ|` on each diagonal state `(W, W)` and `0` off the diagonal. -/
noncomputable def diagonalProb (Φ : Type*) [Fintype Φ] : (Finset Φ × Finset Φ) → ℝ :=
  fun ω ↦ by
    classical exact if ω.1 = ω.2 then (1 : ℝ) / (Fintype.card (Finset Φ) : ℝ) else 0

/-- Definitional equality unfolding `diagonalProb`. -/
lemma diagonalProb_def (Φ : Type*) [Fintype Φ] (ω : Finset Φ × Finset Φ) :
    diagonalProb Φ ω = by
      classical exact if ω.1 = ω.2 then (1 : ℝ) / (Fintype.card (Finset Φ) : ℝ) else 0 := by
  delta diagonalProb; rfl

/-- `diagonalProb Φ` is everywhere nonnegative. -/
theorem diagonalProb_nonneg (Φ : Type*) [Fintype Φ] (ω : Finset Φ × Finset Φ) :
    0 ≤ diagonalProb Φ ω := by
  classical
  rw [diagonalProb_def]
  split_ifs
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · exact le_rfl

/-- A state `ω` has strictly positive probability under `diagonalProb Φ` iff it lies on the
diagonal `ω.1 = ω.2`. -/
theorem diagonalProb_pos_iff (Φ : Type*) [Fintype Φ] (ω : Finset Φ × Finset Φ) :
    0 < diagonalProb Φ ω ↔ ω.1 = ω.2 := by
  classical
  have _ : Nonempty (Finset Φ) := ⟨∅⟩
  have hpos : (0 : ℝ) < (1 : ℝ) / (Fintype.card (Finset Φ) : ℝ) :=
    div_pos one_pos (Nat.cast_pos.mpr Fintype.card_pos)
  rw [diagonalProb_def]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ hpos⟩
  · exact ⟨fun h0 ↦ absurd h0 (lt_irrefl _), fun heq ↦ absurd heq h⟩

/-- The fiber mass of `diagonalProb Φ` at any atom `W` equals `1 / |2^Φ|`. -/
theorem fiberMass_diagonalProb (Φ : Type*) [Fintype Φ] (W : Finset Φ) :
    fiberMass (diagonalProb Φ) W = (1 : ℝ) / (Fintype.card (Finset Φ) : ℝ) := by
  classical
  rw [fiberMass_def]
  simp only [diagonalProb_def, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Every fiber has strictly positive mass under `diagonalProb Φ`. -/
theorem fiberMass_diagonalProb_pos (Φ : Type*) [Fintype Φ] (W : Finset Φ) :
    0 < fiberMass (diagonalProb Φ) W := by
  have _ : Nonempty (Finset Φ) := ⟨∅⟩
  rw [fiberMass_diagonalProb]
  exact div_pos one_pos (Nat.cast_pos.mpr Fintype.card_pos)

/-- The probabilities under `diagonalProb Φ` sum to `1`. -/
theorem sum_diagonalProb (Φ : Type*) [Fintype Φ] :
    ∑ ω : Finset Φ × Finset Φ, diagonalProb Φ ω = 1 := by
  have _ : Nonempty (Finset Φ) := ⟨∅⟩
  have hne : (Fintype.card (Finset Φ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Fintype.sum_prod_type]
  simp only [← fiberMass_def, fiberMass_diagonalProb, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one_div, div_self hne]

/-- Canonical language-based SEU representation on `canonicalModel Φ` for any probability
distribution `π` on `Finset Φ × Finset Φ` assigning strictly positive mass to every fiber
`{W} × Finset Φ`. -/
theorem canonicalSEURep_of_axioms [Fintype Φ] {F : Finset (PropFormula Φ)}
    (hSat : ∀ φ ∈ F, IsSatisfiable φ) (hTop : (.top : PropFormula Φ) ∈ F)
    (hAtoms : ∀ X : Finset Φ, atomFormula X ∈ F)
    (hDisj : ∀ X Y : Finset Φ, .or (atomFormula X) (atomFormula Y) ∈ F)
    {R : Action F → Action F → Prop} (hTot : ∀ α β : Action F, R α β ∨ R β α)
    (hCanc : SatisfiesCanc R) (hCent : SatisfiesCent hTop R) (hSSC : SatisfiesSSC hTop R)
    (hTrans : SatisfiesTrans hTop hAtoms hDisj R) {π : (Finset Φ × Finset Φ) → ℝ}
    (hπNonneg : ∀ ω, 0 ≤ π ω) (hπSum : ∑ ω, π ω = 1) (hπFiber : ∀ W, 0 < fiberMass π W) :
    ∃ (le : (Finset Φ × Finset Φ) → (Finset Φ × Finset Φ) → (Finset Φ × Finset Φ) → Prop)
      (c : SelectionFunction (canonicalModel Φ) F) (u : (Finset Φ × Finset Φ) → ℝ),
      c.InducedBy le ∧ IsLanguageBased (canonicalModel Φ) le ∧
      (∀ (ω : Finset Φ × Finset Φ) (φ : F), ω ∈ (canonicalModel Φ).truthSet φ.1 →
        (canonicalModel Φ).TheoryEquiv (c.select ω φ) ω) ∧
      (∀ (W : Finset Φ) (φ : F), (W, W) ∈ (canonicalModel Φ).truthSet φ.1 →
        c.select (W, W) φ = (W, W)) ∧
      IsLanguageBasedSEURep R (canonicalModel Φ) c π u := by
  obtain ⟨uStar, huStar⟩ := exists_stateDependentUtility hTot hCanc
  choose leAtom hwoAtom hrefAtom _ hleastAtom using
    fun W ↦ exists_wellOrder_extending_atomPreorder_with_least_of_canc
      hCanc hSSC hTrans hCent W
  let hleAtom : ∀ W : Finset Φ, IsLinearOrder (Finset Φ) (leAtom W) :=
    fun W ↦ (hwoAtom W).isLinearOrder
  refine ⟨canonicalOrder leAtom hleAtom, canonicalSelection hSat leAtom hleAtom,
    canonicalUtility uStar hAtoms π,
    canonicalSelection_inducedBy hSat leAtom hleAtom,
    canonicalOrder_isLanguageBased leAtom hleAtom,
    fun ω φ hω ↦ canonicalSelection_theoryEquiv_of_mem hSat leAtom hleAtom hleastAtom ω φ hω,
    fun W φ hW ↦ canonicalSelection_select_diag_of_mem hSat leAtom hleAtom hleastAtom W φ hW,
    (isLanguageBasedSEURep_def _ _ _ _ _).mpr ⟨isProbDist_iff.mpr ⟨hπNonneg, hπSum⟩, fun α β ↦ ?_⟩⟩
  rw [expectedUtility_canonicalModel_eq hSat hAtoms huStar hSSC leAtom hleAtom hrefAtom hπFiber α,
    expectedUtility_canonicalModel_eq hSat hAtoms huStar hSSC leAtom hleAtom hrefAtom hπFiber β,
    huStar α β]

/-- Canonical language-based SEU representation on `canonicalModel Φ` for any probability
distribution `π : (Finset Φ × Finset Φ) → ℝ` (`IsProbDist π`) assigning strictly positive mass to
every fiber `{W} × Finset Φ`. -/
theorem canonicalSEURep_of_isProbDist [Fintype Φ] {F : Finset (PropFormula Φ)}
    (hSat : ∀ φ ∈ F, IsSatisfiable φ) (hTop : (.top : PropFormula Φ) ∈ F)
    (hAtoms : ∀ X : Finset Φ, atomFormula X ∈ F)
    (hDisj : ∀ X Y : Finset Φ, .or (atomFormula X) (atomFormula Y) ∈ F)
    {R : Action F → Action F → Prop} (hTot : ∀ α β : Action F, R α β ∨ R β α)
    (hCanc : SatisfiesCanc R) (hCent : SatisfiesCent hTop R) (hSSC : SatisfiesSSC hTop R)
    (hTrans : SatisfiesTrans hTop hAtoms hDisj R) {π : (Finset Φ × Finset Φ) → ℝ}
    (hπ : IsProbDist π) (hπFiber : ∀ W, 0 < fiberMass π W) :
    ∃ (le : (Finset Φ × Finset Φ) → (Finset Φ × Finset Φ) → (Finset Φ × Finset Φ) → Prop)
      (c : SelectionFunction (canonicalModel Φ) F) (u : (Finset Φ × Finset Φ) → ℝ),
      c.InducedBy le ∧ IsLanguageBased (canonicalModel Φ) le ∧
      (∀ (ω : Finset Φ × Finset Φ) (φ : F), ω ∈ (canonicalModel Φ).truthSet φ.1 →
        (canonicalModel Φ).TheoryEquiv (c.select ω φ) ω) ∧
      (∀ (W : Finset Φ) (φ : F), (W, W) ∈ (canonicalModel Φ).truthSet φ.1 →
        c.select (W, W) φ = (W, W)) ∧
      IsLanguageBasedSEURep R (canonicalModel Φ) c π u :=
  canonicalSEURep_of_axioms hSat hTop hAtoms hDisj hTot hCanc hCent hSSC hTrans
    hπ.nonneg hπ.sum_eq_one hπFiber

/-- Every complete preference relation on `Action F` satisfying `(Canc)`, `(Cent)`, `(SSC)`, and
`(Trans)` admits a language-based SEU representation. -/
theorem exists_languageBasedSEURep [Fintype Φ] {F : Finset (PropFormula Φ)}
    (hSat : ∀ φ ∈ F, IsSatisfiable φ) (hTop : (.top : PropFormula Φ) ∈ F)
    (hAtoms : ∀ X : Finset Φ, atomFormula X ∈ F)
    (hDisj : ∀ X Y : Finset Φ, .or (atomFormula X) (atomFormula Y) ∈ F)
    {R : Action F → Action F → Prop} (hTot : ∀ α β : Action F, R α β ∨ R β α)
    (hCanc : SatisfiesCanc R) (hCent : SatisfiesCent hTop R) (hSSC : SatisfiesSSC hTop R)
    (hTrans : SatisfiesTrans hTop hAtoms hDisj R) :
    HasLanguageBasedSEURep R := by
  obtain ⟨_, _, _, _, _, _, _, hrep⟩ :=
    canonicalSEURep_of_axioms hSat hTop hAtoms hDisj hTot hCanc hCent hSSC hTrans
      (uniformProb_nonneg Φ) (sum_uniformProb Φ) (fiberMass_uniformProb_pos Φ)
  exact hrep.hasLanguageBasedSEURep

/-- Strengthened representation result: every complete preference relation on `Action F` satisfying
`(Canc)`, `(Cent)`, `(SSC)`, and `(Trans)` admits a finite language-based SEU representation whose
selection function is induced by a language-based family of well-orders, preserves theory
equivalence on satisfied formulas, and is strictly centered on the support of the probability
measure. -/
theorem exists_languageBasedSEURep_with_languageBasedOrder [Fintype Φ]
    {F : Finset (PropFormula Φ)}
    (hSat : ∀ φ ∈ F, IsSatisfiable φ) (hTop : (.top : PropFormula Φ) ∈ F)
    (hAtoms : ∀ X : Finset Φ, atomFormula X ∈ F)
    (hDisj : ∀ X Y : Finset Φ, .or (atomFormula X) (atomFormula Y) ∈ F)
    {R : Action F → Action F → Prop} (hTot : ∀ α β : Action F, R α β ∨ R β α)
    (hCanc : SatisfiesCanc R) (hCent : SatisfiesCent hTop R) (hSSC : SatisfiesSSC hTop R)
    (hTrans : SatisfiesTrans hTop hAtoms hDisj R) :
    ∃ (Ω : Type u) (_ : Fintype Ω) (M : BasicModel Φ Ω)
      (c : SelectionFunction M F) (le : Ω → Ω → Ω → Prop) (π : Ω → ℝ) (u : Ω → ℝ),
      c.InducedBy le ∧ IsLanguageBased M le ∧
      (∀ (ω : Ω) (φ : F), ω ∈ M.truthSet φ.1 → M.TheoryEquiv (c.select ω φ) ω) ∧
      (∀ (ω : Ω) (φ : F), 0 < π ω → ω ∈ M.truthSet φ.1 → c.select ω φ = ω) ∧
      IsLanguageBasedSEURep R M c π u := by
  obtain ⟨le, c, u, hind, hlang, hteqv, hdiag, hrep⟩ :=
    canonicalSEURep_of_axioms hSat hTop hAtoms hDisj hTot hCanc hCent hSSC hTrans
      (diagonalProb_nonneg Φ) (sum_diagonalProb Φ) (fiberMass_diagonalProb_pos Φ)
  refine ⟨Finset Φ × Finset Φ, inferInstance, canonicalModel Φ, c, le, diagonalProb Φ, u,
    hind, hlang, hteqv, ?_, hrep⟩
  rintro ⟨W, W'⟩ φ hpos hmem
  have hWW' : W = W' := (diagonalProb_pos_iff Φ (W, W')).mp hpos
  subst hWW'
  exact hdiag W φ hmem

end CanonicalProbabilitiesAndTheorem

end Papers.arxiv_2106_11494
