module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Guillot, El-Houssaine Aghezzaf,
   Nour-Eddin El Faouzi, Angelo Furno, "Optimal Subgraph on Disturbed Network", arXiv:2105.02600
   (v1), https://arxiv.org/abs/2105.02600. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GomoryCut.Disjunction
public import Papers.arxiv_2105_02600.Problem

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed-Integer Linear Programming Formulation `(P)`

This module formalizes Section 4 (`\label{MILP}`, lines 164–217) of Guillot, Aghezzaf,
El Faouzi, and Furno (`arXiv:2105.02600v1`), defining the mathematical program `(P)` (`\label{PL}`),
proving the big-`M'` auxiliary-variable linearization of the minimum access-time constraint
(Proposition, lines 189–216), and realizing the linearized program explicitly inside
`Optimization.milpFeasibleSet`.

## Main declarations

- `Papers.«arxiv-2105.02600».SubgraphProblem.admissibleStops`: candidate stop set
  `D_u^k = {v ∈ V | d(u, v) ≤ k[u] d_{acc}(u)}`.
- `Papers.«arxiv-2105.02600».SubgraphProblem.programObjective`,
  `Papers.«arxiv-2105.02600».SubgraphProblem.IsProgramFeasible`,
  `Papers.«arxiv-2105.02600».SubgraphProblem.IsProgramOptimal`: objective function and feasible /
  optimal solutions of `(P)`.
- `Papers.«arxiv-2105.02600».SubgraphProblem.IsLinearizedFeasible`,
  `Papers.«arxiv-2105.02600».SubgraphProblem.proposition_linearization_iff`: linearized constraint
  system with binary selection variables `y_{u,v}` and equivalence with `(P)`.
- `Papers.«arxiv-2105.02600».SubgraphProblem.linearized_iff_mem_milpFeasibleSet`: realization of
  the linearized program inside `Optimization.milpFeasibleSet`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2105.02600v1`), Section 4
(`\label{MILP}`, lines 164–217):

- Line 167 (`D_u^k` and big-`M`): `SubgraphProblem.admissibleStops`, `SubgraphProblem.bigMExpr`.
- Display `\label{PL}` (lines 172–187): `SubgraphProblem.programObjective`,
  `SubgraphProblem.IsProgramFeasible`, `SubgraphProblem.IsProgramOptimal`.
- Proposition and proof (lines 189–216, `\label{linearization}`):
  `SubgraphProblem.IsLinearizedFeasible`, `SubgraphProblem.proposition_linearization_iff`,
  `SubgraphProblem.linearized_iff_mem_milpFeasibleSet`.

## Formalization notes

- In `main.tex` line 180 (Program `(P)`), the decision vector `x` is written `$x \in {\Z^+}^{n_t}$`
  without an upper bound `$x(v) \leq 1$`, whereas the proof on lines 230 and 259 treats `x` as a
  binary `$0/1$` vector (`V_{sol} = {v ∈ V | x(v) = 1}`). Here `IsProgramFeasible` enforces
  `∀ v, x v ≤ 1`.
- `proposition_linearization_iff` requires `M ≤ M'` in addition to `∀ u v, accessTime u v ≤ M`,
  whereas `main.tex` line 199 asks only for `d(u, v) ≤ M'` while suggesting `M' = M`. See
  `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2105_02600

open Finset

noncomputable section

namespace SubgraphProblem

section ProgramDef

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-- Objective function `∑_{(u₁, u₂) ∈ U²} OD[u₁][u₂] (d_{acc}^x(u₁) + d_{acc}^x(u₂))` of `(P)`. -/
def programObjective (I : SubgraphProblem U V) (dVar : U → ℝ) : ℝ :=
  ∑ u₁ : U, ∑ u₂ : U, (I.net.demand u₁ u₂ : ℝ) * (dVar u₁ + dVar u₂)

/-- Definitional equality for `programObjective`. -/
lemma programObjective_def (I : SubgraphProblem U V) (dVar : U → ℝ) :
    I.programObjective dVar =
      ∑ u₁ : U, ∑ u₂ : U, (I.net.demand u₁ u₂ : ℝ) * (dVar u₁ + dVar u₂) :=
  rfl

/-- Auxiliary big-`M` expression `X_{u,v} = d(u, v) + (1 - x(v)) M`. -/
def bigMExpr (I : SubgraphProblem U V) (M : ℝ) (x : V → ℕ) (u : U) (v : V) : ℝ :=
  I.net.accessTime u v + (1 - (x v : ℝ)) * M

/-- Definitional equality for `bigMExpr`. -/
lemma bigMExpr_def (I : SubgraphProblem U V) (M : ℝ) (x : V → ℕ) (u : U) (v : V) :
    I.bigMExpr M x u v = I.net.accessTime u v + (1 - (x v : ℝ)) * M :=
  rfl

section NonemptyStops

variable [Nonempty V]

/-- Admissible candidate stops `D_u^k = {v ∈ V | d(u, v) ≤ k[u] d_{acc}(u)}` for centroid `u`. -/
def admissibleStops (I : SubgraphProblem U V) (u : U) : Finset V :=
  Finset.univ.filter (fun v ↦ I.net.accessTime u v ≤ I.accessFactor u * I.net.dAcc u)

/-- Definitional equality for `admissibleStops`. -/
lemma admissibleStops_def (I : SubgraphProblem U V) (u : U) :
    I.admissibleStops u =
      Finset.univ.filter (fun v ↦ I.net.accessTime u v ≤ I.accessFactor u * I.net.dAcc u) :=
  rfl

/-- Membership characterization for `admissibleStops`. -/
@[simp, grind =]
lemma mem_admissibleStops_iff (I : SubgraphProblem U V) {u : U} {v : V} :
    v ∈ I.admissibleStops u ↔ I.net.accessTime u v ≤ I.accessFactor u * I.net.dAcc u := by
  simp [admissibleStops_def]

/-- Feasibility predicate `(x, dVar) ∈ P_F` for mathematical program `(P)` (`\label{PL}`),
with binary stop-selection variables `x : V → ℕ` (`x v ≤ 1`) and continuous access variables
`dVar : U → ℝ` (`0 ≤ dVar u`). -/
def IsProgramFeasible (I : SubgraphProblem U V) (M : ℝ) (x : V → ℕ) (dVar : U → ℝ) : Prop :=
  (∀ v : V, x v ≤ 1) ∧
  (∀ u : U, 0 ≤ dVar u) ∧
  (∀ u : U, (1 : ℝ) ≤ ∑ v ∈ I.admissibleStops u, (x v : ℝ)) ∧
  (∀ u : U, ∃ hDu : (I.admissibleStops u).Nonempty,
    dVar u = (I.admissibleStops u).inf' hDu (fun v ↦ I.bigMExpr M x u v)) ∧
  (∀ u₁ u₂ : U,
    dVar u₁ + dVar u₂ + I.net.shortestPathCost (I.net.acc u₁) (I.net.acc u₂) ≤
      I.alpha * (I.net.dAcc u₁ + I.net.dAcc u₂ +
        I.net.shortestPathCost (I.net.acc u₁) (I.net.acc u₂))) ∧
  (∑ v : V, (x v : ℝ) ≤ (1 - I.pElim) * (Fintype.card V : ℝ))

/-- Definitional equality for `IsProgramFeasible`. -/
lemma isProgramFeasible_def (I : SubgraphProblem U V) (M : ℝ) (x : V → ℕ) (dVar : U → ℝ) :
    I.IsProgramFeasible M x dVar =
      ((∀ v : V, x v ≤ 1) ∧
      (∀ u : U, 0 ≤ dVar u) ∧
      (∀ u : U, (1 : ℝ) ≤ ∑ v ∈ I.admissibleStops u, (x v : ℝ)) ∧
      (∀ u : U, ∃ hDu : (I.admissibleStops u).Nonempty,
        dVar u = (I.admissibleStops u).inf' hDu (fun v ↦ I.bigMExpr M x u v)) ∧
      (∀ u₁ u₂ : U,
        dVar u₁ + dVar u₂ + I.net.shortestPathCost (I.net.acc u₁) (I.net.acc u₂) ≤
          I.alpha * (I.net.dAcc u₁ + I.net.dAcc u₂ +
            I.net.shortestPathCost (I.net.acc u₁) (I.net.acc u₂))) ∧
      (∑ v : V, (x v : ℝ) ≤ (1 - I.pElim) * (Fintype.card V : ℝ))) :=
  rfl

/-- Optimality predicate for `(xStar, dStar)` in mathematical program `(P)`. -/
def IsProgramOptimal (I : SubgraphProblem U V) (M : ℝ) (xStar : V → ℕ) (dStar : U → ℝ) : Prop :=
  I.IsProgramFeasible M xStar dStar ∧
    ∀ (x : V → ℕ) (dVar : U → ℝ), I.IsProgramFeasible M x dVar →
      I.programObjective dStar ≤ I.programObjective dVar

/-- Definitional equality for `IsProgramOptimal`. -/
lemma isProgramOptimal_def (I : SubgraphProblem U V) (M : ℝ) (xStar : V → ℕ) (dStar : U → ℝ) :
    I.IsProgramOptimal M xStar dStar =
      (I.IsProgramFeasible M xStar dStar ∧
        ∀ (x : V → ℕ) (dVar : U → ℝ), I.IsProgramFeasible M x dVar →
          I.programObjective dStar ≤ I.programObjective dVar) :=
  rfl

/-- Linearized mixed-integer constraint system obtained by introducing binary selection variables
`y u v ∈ {0, 1}` for `u ∈ U`, `v ∈ D_u^k` (`\label{linearization}`, lines 204–210). -/
def IsLinearizedFeasible (I : SubgraphProblem U V) (M M' : ℝ) (x : V → ℕ) (dVar : U → ℝ)
    (y : U → V → ℕ) : Prop :=
  (∀ v : V, x v ≤ 1) ∧
  (∀ u : U, 0 ≤ dVar u) ∧
  (∀ u : U, ∀ v : V, y u v ≤ 1) ∧
  (∀ u : U, ∀ v : V, v ∉ I.admissibleStops u → y u v = 0) ∧
  (∀ u : U, (1 : ℝ) ≤ ∑ v ∈ I.admissibleStops u, (x v : ℝ)) ∧
  (∀ u : U, ∀ v ∈ I.admissibleStops u, dVar u ≤ I.bigMExpr M x u v) ∧
  (∀ u : U, ∀ v ∈ I.admissibleStops u,
    I.bigMExpr M x u v - M' * (1 - (y u v : ℝ)) -
      ∑ v' ∈ (I.admissibleStops u).erase v, M' * (y u v' : ℝ) ≤ dVar u) ∧
  (∀ u : U, ∑ v ∈ I.admissibleStops u, (y u v : ℝ) = 1) ∧
  (∀ u₁ u₂ : U,
    dVar u₁ + dVar u₂ + I.net.shortestPathCost (I.net.acc u₁) (I.net.acc u₂) ≤
      I.alpha * (I.net.dAcc u₁ + I.net.dAcc u₂ +
        I.net.shortestPathCost (I.net.acc u₁) (I.net.acc u₂))) ∧
  (∑ v : V, (x v : ℝ) ≤ (1 - I.pElim) * (Fintype.card V : ℝ))

end NonemptyStops

end ProgramDef

section LinearizationHelper

private lemma exists_unique_one_of_sum_eq_one {V : Type*} {s : Finset V} {f : V → ℕ}
    (hfLe : ∀ v, f v ≤ 1) (hSum : ∑ v ∈ s, (f v : ℝ) = 1) :
    ∃ vStar ∈ s, f vStar = 1 ∧ ∀ v ∈ s, v ≠ vStar → f v = 0 := by
  classical
  have hNatSum : ∑ v ∈ s, f v = 1 := by exact_mod_cast hSum
  have hExists : ∃ vStar ∈ s, 0 < f vStar := by
    by_contra hAll
    push Not at hAll
    have hZero : ∑ v ∈ s, f v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ Nat.eq_zero_of_le_zero (hAll v hv)
    omega
  obtain ⟨vStar, hvStarMem, hvStarPos⟩ := hExists
  have hvStarEq : f vStar = 1 := Nat.le_antisymm (hfLe vStar) hvStarPos
  refine ⟨vStar, hvStarMem, hvStarEq, fun v hvMem hvNe ↦ ?_⟩
  have hSplit := Finset.add_sum_erase s f hvStarMem
  rw [hvStarEq] at hSplit
  have hRestZero : ∑ w ∈ s.erase vStar, f w = 0 := by omega
  have hvErase : v ∈ s.erase vStar := Finset.mem_erase.2 ⟨hvNe, hvMem⟩
  exact (Finset.sum_eq_zero_iff.1 hRestZero) v hvErase

end LinearizationHelper

section LinearizationProp

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Nonempty V]

/-- Proposition (`\label{MILP}`, lines 189–216): `(P)` is equivalent to the mixed-integer linear
program `IsLinearizedFeasible` obtained by introducing auxiliary binary variables `y u v` for
each `u ∈ U` and `v ∈ D_u^k`. -/
theorem proposition_linearization_iff (I : SubgraphProblem U V) {M M' : ℝ}
    (hM : ∀ u v, I.net.accessTime u v ≤ M) (hM' : M ≤ M') (x : V → ℕ) (dVar : U → ℝ) :
    I.IsProgramFeasible M x dVar ↔ ∃ y : U → V → ℕ, I.IsLinearizedFeasible M M' x dVar y := by
  constructor
  · rintro ⟨hxBin, hdNonneg, hC1, hC2, hC3, hC4⟩
    have hStar : ∀ u : U, ∃ vStar ∈ I.admissibleStops u,
        I.bigMExpr M x u vStar = dVar u ∧
        ∀ v ∈ I.admissibleStops u, dVar u ≤ I.bigMExpr M x u v := by
      intro u
      obtain ⟨hDu, hdEq⟩ := hC2 u
      obtain ⟨vStar, hvStarMem, hvStarMin⟩ :=
        Set.exists_min_image ((I.admissibleStops u : Set V)) (fun v ↦ I.bigMExpr M x u v)
          (I.admissibleStops u).finite_toSet hDu
      have hInfEq : I.bigMExpr M x u vStar = dVar u := by
        rw [hdEq]
        refine le_antisymm ?_ (Finset.inf'_le (fun v ↦ I.bigMExpr M x u v) hvStarMem)
        exact (Finset.le_inf'_iff hDu (fun v ↦ I.bigMExpr M x u v)).2 hvStarMin
      refine ⟨vStar, hvStarMem, hInfEq, fun v hvMem ↦ ?_⟩
      rw [← hInfEq]
      exact hvStarMin v hvMem
    choose vStar hvStarMem hvStarEq hvStarLe using hStar
    let y : U → V → ℕ := fun u v ↦ if v = vStar u then 1 else 0
    refine ⟨y, hxBin, hdNonneg, ?_, ?_, hC1, hvStarLe, ?_, ?_, hC3, hC4⟩
    · intro u v
      dsimp only [y]
      split_ifs <;> omega
    · intro u v hvNotMem
      dsimp only [y]
      have hNe : v ≠ vStar u := fun hEq ↦ hvNotMem (hEq ▸ hvStarMem u)
      simp [hNe]
    · intro u v hvMem
      by_cases hEq : v = vStar u
      · rw [hEq]
        have hEraseZero :
            ∑ v' ∈ (I.admissibleStops u).erase (vStar u), M' * (y u v' : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun v' hv' ↦ ?_
          have hNe : v' ≠ vStar u := (Finset.mem_erase.1 hv').1
          simp [y, hNe]
        have hyOne : (y u (vStar u) : ℝ) = 1 := by simp [y]
        rw [hyOne, hEraseZero]
        linarith [hvStarEq u]
      · have hvStarErase : vStar u ∈ (I.admissibleStops u).erase v :=
          Finset.mem_erase.2 ⟨Ne.symm hEq, hvStarMem u⟩
        have hEraseSum :
            ∑ v' ∈ (I.admissibleStops u).erase v, M' * (y u v' : ℝ) = M' := by
          rw [← Finset.add_sum_erase _ _ hvStarErase]
          have hRest : ∑ v' ∈ ((I.admissibleStops u).erase v).erase (vStar u),
              M' * (y u v' : ℝ) = 0 := by
            refine Finset.sum_eq_zero fun v' hv' ↦ ?_
            have hNe' : v' ≠ vStar u := (Finset.mem_erase.1 hv').1
            simp [y, hNe']
          rw [hRest]
          simp [y]
        have hyZero : (y u v : ℝ) = 0 := by simp [y, hEq]
        have hxNonneg : (0 : ℝ) ≤ (x v : ℝ) := Nat.cast_nonneg _
        have hMNonneg : 0 ≤ M := le_trans (I.net.accessTime_nonneg u v) (hM u v)
        have hXUpper : I.bigMExpr M x u v ≤ 2 * M' := by
          simp only [bigMExpr_def]
          nlinarith [hM u v]
        have hXStarNonneg : 0 ≤ I.bigMExpr M x u (vStar u) := by
          simp only [bigMExpr_def]
          have hxStarLe : (x (vStar u) : ℝ) ≤ 1 := by exact_mod_cast hxBin (vStar u)
          nlinarith [I.net.accessTime_nonneg u (vStar u)]
        rw [hyZero, hEraseSum, ← hvStarEq u]
        linarith
    · intro u
      rw [← Finset.add_sum_erase _ _ (hvStarMem u)]
      have hRest : ∑ v' ∈ (I.admissibleStops u).erase (vStar u), (y u v' : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun v' hv' ↦ ?_
        have hNe' : v' ≠ vStar u := (Finset.mem_erase.1 hv').1
        simp [y, hNe']
      rw [hRest]
      simp [y]
  · rintro ⟨y, hxBin, hdNonneg, hyBin, _, hC1, hLinA, hLinB, hLinSum, hC3, hC4⟩
    refine ⟨hxBin, hdNonneg, hC1, fun u ↦ ?_, hC3, hC4⟩
    obtain ⟨vStar, hvStarMem, hvStarOne, hvStarRest⟩ :=
      exists_unique_one_of_sum_eq_one (hyBin u) (hLinSum u)
    have hDu : (I.admissibleStops u).Nonempty := ⟨vStar, hvStarMem⟩
    refine ⟨hDu, le_antisymm ?_ ?_⟩
    · exact (Finset.le_inf'_iff hDu (fun v ↦ I.bigMExpr M x u v)).2 (hLinA u)
    · refine le_trans (Finset.inf'_le (fun v ↦ I.bigMExpr M x u v) hvStarMem) ?_
      have hB := hLinB u vStar hvStarMem
      have hEraseZero :
          ∑ v' ∈ (I.admissibleStops u).erase vStar, M' * (y u v' : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun v' hv' ↦ ?_
        rcases Finset.mem_erase.1 hv' with ⟨hNe, hv'Mem⟩
        simp [hvStarRest v' hv'Mem hNe]
      rw [hvStarOne, hEraseZero] at hB
      simpa using hB

end LinearizationProp

section PolyhedralEmbedding

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Nonempty V]

/-- Coordinate index type `(x, dVar, y)` realizing `(P)` inside `Optimization.milpFeasibleSet`. -/
abbrev MilpVar (U V : Type*) := V ⊕ U ⊕ (U × V)

/-- Linear inequality row index type for the linearized mixed-integer program. -/
abbrev MilpRow (U V : Type*) := U ⊕ (U × V) ⊕ (U × V) ⊕ U ⊕ U ⊕ (U × U) ⊕ Unit

/-- Embed `(x, dVar, y)` into the Euclidean coordinate space `MilpVar U V → ℝ`. -/
def encodeMilpVec (x : V → ℕ) (dVar : U → ℝ) (y : U → V → ℕ) : MilpVar U V → ℝ
  | Sum.inl v => (x v : ℝ)
  | Sum.inr (Sum.inl u) => dVar u
  | Sum.inr (Sum.inr (u, v)) => (y u v : ℝ)

/-- Integer-constrained coordinate set `J` for `Optimization.milpFeasibleSet` (`x` and `y`). -/
def milpIntSet (U V : Type*) : Set (MilpVar U V) :=
  {z | match z with
    | Sum.inl _ => True
    | Sum.inr (Sum.inl _) => False
    | Sum.inr (Sum.inr _) => True}

/-- Lower box bounds `0` on all coordinates of `MilpVar U V`. -/
def milpLower (U V : Type*) : MilpVar U V → EReal := fun _ ↦ (0 : ℝ)

/-- Upper box bounds (`1` on `x`, `⊤` on `dVar`, `1` on `y` inside `D_u^k` and `0` outside). -/
def milpUpper (I : SubgraphProblem U V) : MilpVar U V → EReal
  | Sum.inl _ => (1 : ℝ)
  | Sum.inr (Sum.inl _) => ⊤
  | Sum.inr (Sum.inr (u, v)) => if v ∈ I.admissibleStops u then (1 : ℝ) else (0 : ℝ)

/-- Constraint matrix `A` for the linearized program `A *ᵥ z ≤ b`. -/
def milpMatrix (I : SubgraphProblem U V) (M M' : ℝ) : Matrix (MilpRow U V) (MilpVar U V) ℝ
  | Sum.inl u, Sum.inl v => if v ∈ I.admissibleStops u then -1 else 0
  | Sum.inl _, Sum.inr _ => 0
  | Sum.inr (Sum.inl (u, v)), Sum.inl w =>
      if v ∈ I.admissibleStops u ∧ w = v then M else 0
  | Sum.inr (Sum.inl (u, v)), Sum.inr (Sum.inl u') =>
      if v ∈ I.admissibleStops u ∧ u' = u then 1 else 0
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => 0
  | Sum.inr (Sum.inr (Sum.inl (u, v))), Sum.inl w =>
      if v ∈ I.admissibleStops u ∧ w = v then -M else 0
  | Sum.inr (Sum.inr (Sum.inl (u, v))), Sum.inr (Sum.inl u') =>
      if v ∈ I.admissibleStops u ∧ u' = u then -1 else 0
  | Sum.inr (Sum.inr (Sum.inl (u, v))), Sum.inr (Sum.inr (u', v')) =>
      if v ∈ I.admissibleStops u ∧ u' = u then
        if v' = v then M' else if v' ∈ I.admissibleStops u then -M' else 0
      else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl u))), Sum.inr (Sum.inr (u', v')) =>
      if u' = u ∧ v' ∈ I.admissibleStops u then 1 else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))), _ => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl u)))), Sum.inr (Sum.inr (u', v')) =>
      if u' = u ∧ v' ∈ I.admissibleStops u then -1 else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))), _ => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (u₁, u₂)))))), Sum.inr (Sum.inl u') =>
      (if u' = u₁ then 1 else 0) + (if u' = u₂ then 1 else 0)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))), _ => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))), Sum.inl _ => 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))), Sum.inr _ => 0

/-- Right-hand side vector `b` for the linearized program `A *ᵥ z ≤ b`. -/
def milpRhs (I : SubgraphProblem U V) (M M' : ℝ) : MilpRow U V → ℝ
  | Sum.inl _ => -1
  | Sum.inr (Sum.inl (u, v)) =>
      if v ∈ I.admissibleStops u then I.net.accessTime u v + M else 0
  | Sum.inr (Sum.inr (Sum.inl (u, v))) =>
      if v ∈ I.admissibleStops u then -(I.net.accessTime u v + M) + M' else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => -1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (u₁, u₂)))))) =>
      I.alpha * (I.net.dAcc u₁ + I.net.dAcc u₂ +
        I.net.shortestPathCost (I.net.acc u₁) (I.net.acc u₂)) -
        I.net.shortestPathCost (I.net.acc u₁) (I.net.acc u₂)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) =>
      (1 - I.pElim) * (Fintype.card V : ℝ)

/-- Objective cost vector `c` for `Optimization.milpOptValue` realizing `programObjective`. -/
def milpCost (I : SubgraphProblem U V) : MilpVar U V → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl u) =>
      ∑ u₂ : U, ((I.net.demand u u₂ : ℝ) + (I.net.demand u₂ u : ℝ))
  | Sum.inr (Sum.inr _) => 0

omit [Nonempty V] in
/-- Inner product of `milpCost` with `encodeMilpVec x dVar y` equals `programObjective dVar`. -/
theorem milpCost_dotProduct_encodeMilpVec (I : SubgraphProblem U V) (x : V → ℕ) (dVar : U → ℝ)
    (y : U → V → ℕ) :
    dotProduct I.milpCost (encodeMilpVec x dVar y) = I.programObjective dVar := by
  simp only [dotProduct, Fintype.sum_sum_type, milpCost, encodeMilpVec, zero_mul,
    Finset.sum_const_zero, zero_add, add_zero, programObjective_def]
  simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  rw [Finset.sum_comm]

private lemma box_iff_encodeMilpVec (I : SubgraphProblem U V) (x : V → ℕ) (dVar : U → ℝ)
    (y : U → V → ℕ) :
    (∀ z : MilpVar U V, milpLower U V z ≤ (encodeMilpVec x dVar y z : EReal) ∧
        (encodeMilpVec x dVar y z : EReal) ≤ I.milpUpper z) ↔
      (∀ v : V, x v ≤ 1) ∧
      (∀ u : U, 0 ≤ dVar u) ∧
      (∀ u : U, ∀ v : V, y u v ≤ 1) ∧
      (∀ u : U, ∀ v : V, v ∉ I.admissibleStops u → y u v = 0) := by
  constructor
  · intro hBox
    refine ⟨fun v ↦ ?_, fun u ↦ ?_, fun u v ↦ ?_, fun u v hv ↦ ?_⟩
    · have h1 := (hBox (Sum.inl v)).2
      simp only [milpUpper, encodeMilpVec] at h1
      norm_cast at h1
    · have h0 := (hBox (Sum.inr (Sum.inl u))).1
      simp only [milpLower, encodeMilpVec] at h0
      norm_cast at h0
    · have h1 := (hBox (Sum.inr (Sum.inr (u, v)))).2
      simp only [milpUpper, encodeMilpVec] at h1
      split_ifs at h1 with hvMem
      · norm_cast at h1
      · norm_cast at h1
        omega
    · have h1 := (hBox (Sum.inr (Sum.inr (u, v)))).2
      simp only [milpUpper, hv, ↓reduceIte, encodeMilpVec] at h1
      norm_cast at h1
      omega
  · rintro ⟨hx, hd, hy, hyZero⟩ z
    rcases z with v | u | ⟨u, v⟩
    · simp only [milpLower, milpUpper, encodeMilpVec]
      norm_cast
      exact ⟨Nat.zero_le _, hx v⟩
    · simp only [milpLower, milpUpper, encodeMilpVec, le_top, and_true]
      norm_cast
      exact hd u
    · simp only [milpLower, milpUpper, encodeMilpVec]
      refine ⟨by norm_cast; exact Nat.zero_le _, ?_⟩
      split_ifs with hvMem
      · norm_cast
        exact hy u v
      · simp only [hyZero u v hvMem, Nat.cast_zero, le_refl]

end PolyhedralEmbedding

section MixedIntHelper

private lemma encodeMilpVec_mem_mixedIntPoints {U V : Type*} (x : V → ℕ) (dVar : U → ℝ)
    (y : U → V → ℕ) :
    encodeMilpVec x dVar y ∈ mixedIntPoints (milpIntSet U V) := by
  rw [mem_mixedIntPoints_iff]
  rintro (v | u | ⟨u, v⟩) hz
  · exact ⟨(x v : ℤ), by simp [encodeMilpVec]⟩
  · simp [milpIntSet] at hz
  · exact ⟨(y u v : ℤ), by simp [encodeMilpVec]⟩

end MixedIntHelper

section LinearizedPolyhedron

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Nonempty V]

private lemma sum_ite_mem_admissible (I : SubgraphProblem U V) (u : U) (c : ℝ)
    (y : U → V → ℕ) :
    ∑ u' : U, ∑ v' : V, (if u' = u ∧ v' ∈ I.admissibleStops u then c else 0) * (y u' v' : ℝ) =
      c * ∑ v' ∈ I.admissibleStops u, (y u v' : ℝ) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  have hOther :
      ∑ u' ∈ Finset.univ.erase u, ∑ v' : V,
        (if u' = u ∧ v' ∈ I.admissibleStops u then c else 0) * (y u' v' : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun u' hu' ↦ Finset.sum_eq_zero fun v' _ ↦ ?_
    have hNe : u' ≠ u := (Finset.mem_erase.1 hu').1
    simp [hNe]
  rw [hOther, add_zero]
  simp only [true_and, ite_mul, zero_mul, ← Finset.sum_filter, Finset.mul_sum]
  have hFilt : Finset.univ.filter (fun v' ↦ v' ∈ I.admissibleStops u) = I.admissibleStops u := by
    ext v'; simp
  rw [hFilt]

private lemma sum_row_linB (I : SubgraphProblem U V) (M' : ℝ) (u : U) (v : V)
    (y : U → V → ℕ) :
    (∑ u' : U, ∑ v' : V,
      (if u' = u then
        if v' = v then M' * (y u' v' : ℝ)
        else if v' ∈ I.admissibleStops u then -(M' * (y u' v' : ℝ)) else 0
       else 0)) =
      M' * (y u v : ℝ) - ∑ v' ∈ (I.admissibleStops u).erase v, M' * (y u v' : ℝ) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  have hOtherU :
      ∑ u' ∈ Finset.univ.erase u, ∑ v' : V,
        (if u' = u then
          if v' = v then M' * (y u' v' : ℝ)
          else if v' ∈ I.admissibleStops u then -(M' * (y u' v' : ℝ)) else 0
         else 0) = 0 := by
    refine Finset.sum_eq_zero fun u' hu' ↦ Finset.sum_eq_zero fun v' _ ↦ ?_
    have hNe : u' ≠ u := (Finset.mem_erase.1 hu').1
    simp [hNe]
  rw [hOtherU, add_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  simp only [↓reduceIte]
  have hEraseV :
      ∑ v' ∈ Finset.univ.erase v,
        (if v' = v then M' * (y u v' : ℝ)
         else if v' ∈ I.admissibleStops u then -(M' * (y u v' : ℝ)) else 0) =
        -(∑ v' ∈ (I.admissibleStops u).erase v, M' * (y u v' : ℝ)) := by
    have hFilt : (Finset.univ.erase v).filter (fun v' ↦ v' ∈ I.admissibleStops u) =
        (I.admissibleStops u).erase v := by
      ext v'; simp [and_comm]
    rw [← hFilt, Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr (rfl : Finset.univ.erase v = Finset.univ.erase v) fun v' hv' ↦ ?_
    have hNe : v' ≠ v := (Finset.mem_erase.1 hv').1
    simp only [hNe, ↓reduceIte]
    split_ifs <;> ring
  rw [hEraseV]
  ring

/-- The linearized constraint system `IsLinearizedFeasible` coincides with membership of
`encodeMilpVec x dVar y` in `Optimization.milpFeasibleSet`. -/
theorem linearized_iff_mem_milpFeasibleSet (I : SubgraphProblem U V) (M M' : ℝ)
    (x : V → ℕ) (dVar : U → ℝ) (y : U → V → ℕ) :
    I.IsLinearizedFeasible M M' x dVar y ↔
      encodeMilpVec x dVar y ∈
        Optimization.milpFeasibleSet (I.milpMatrix M M') (I.milpRhs M M')
          (milpLower U V) I.milpUpper (milpIntSet U V) := by
  rw [Optimization.mem_milpFeasibleSet_iff, Optimization.mem_lpRelaxSet_iff]
  refine ⟨fun hLin ↦ ?_, fun ⟨⟨hMat, hBox⟩, _⟩ ↦ ?_⟩
  · rcases hLin with ⟨hx, hd, hy, hyZero, hC1, hLinA, hLinB, hLinSum, hC3, hC4⟩
    refine ⟨⟨fun r ↦ ?_, (box_iff_encodeMilpVec I x dVar y).2 ⟨hx, hd, hy, hyZero⟩⟩,
      encodeMilpVec_mem_mixedIntPoints x dVar y⟩
    rcases r with u | ⟨u, v⟩ | ⟨u, v⟩ | u | u | ⟨u₁, u₂⟩ | ⟨⟩
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, milpMatrix, milpRhs,
        encodeMilpVec, zero_mul, Finset.sum_const_zero, add_zero, ite_mul, neg_mul, one_mul,
        ← Finset.sum_filter]
      have hFilt : Finset.univ.filter (fun v ↦ v ∈ I.admissibleStops u) = I.admissibleStops u := by
        ext v; simp
      rw [hFilt, Finset.sum_neg_distrib]
      linarith [hC1 u]
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, milpMatrix, milpRhs,
        encodeMilpVec, zero_mul, Finset.sum_const_zero, add_zero]
      by_cases hv : v ∈ I.admissibleStops u
      · simp only [hv, true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
        have hA := hLinA u v hv
        simp only [bigMExpr_def] at hA
        linarith
      · simp [hv]
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        milpMatrix, milpRhs, encodeMilpVec]
      by_cases hv : v ∈ I.admissibleStops u
      · simp only [hv, true_and, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        rw [sum_row_linB I M' u v y]
        have hB := hLinB u v hv
        simp only [bigMExpr_def] at hB
        linarith
      · simp [hv]
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        milpMatrix, milpRhs, encodeMilpVec, zero_mul, Finset.sum_const_zero, zero_add]
      rw [sum_ite_mem_admissible I u 1 y, one_mul]
      exact le_of_eq (hLinSum u)
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        milpMatrix, milpRhs, encodeMilpVec, zero_mul, Finset.sum_const_zero, zero_add]
      rw [sum_ite_mem_admissible I u (-1) y]
      linarith [hLinSum u]
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, milpMatrix, milpRhs,
        encodeMilpVec, zero_mul, Finset.sum_const_zero, zero_add, add_zero, add_mul, ite_mul,
        one_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      linarith [hC3 u₁ u₂]
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, milpMatrix, milpRhs,
        encodeMilpVec, one_mul, zero_mul, Finset.sum_const_zero, add_zero]
      exact hC4
  · obtain ⟨hx, hd, hy, hyZero⟩ := (box_iff_encodeMilpVec I x dVar y).1 hBox
    refine ⟨hx, hd, hy, hyZero, fun u ↦ ?_, fun u v hv ↦ ?_, fun u v hv ↦ ?_, fun u ↦ ?_,
      fun u₁ u₂ ↦ ?_, ?_⟩
    · have hR := hMat (Sum.inl u)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, milpMatrix, milpRhs,
        encodeMilpVec, zero_mul, Finset.sum_const_zero, add_zero, ite_mul, neg_mul, one_mul,
        ← Finset.sum_filter] at hR
      have hFilt : Finset.univ.filter (fun v ↦ v ∈ I.admissibleStops u) = I.admissibleStops u := by
        ext v; simp
      rw [hFilt, Finset.sum_neg_distrib] at hR
      linarith
    · have hR := hMat (Sum.inr (Sum.inl (u, v)))
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, milpMatrix, milpRhs,
        encodeMilpVec, hv, true_and, ite_mul, one_mul, zero_mul, Finset.sum_const_zero, add_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hR
      simp only [bigMExpr_def]
      linarith
    · have hR := hMat (Sum.inr (Sum.inr (Sum.inl (u, v))))
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        milpMatrix, milpRhs, encodeMilpVec, hv, true_and, ite_mul, neg_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hR
      rw [sum_row_linB I M' u v y] at hR
      simp only [bigMExpr_def]
      linarith
    · have hLe := hMat (Sum.inr (Sum.inr (Sum.inr (Sum.inl u))))
      have hGe := hMat (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl u)))))
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        milpMatrix, milpRhs, encodeMilpVec, zero_mul, Finset.sum_const_zero, zero_add] at hLe hGe
      rw [sum_ite_mem_admissible I u 1 y, one_mul] at hLe
      rw [sum_ite_mem_admissible I u (-1) y] at hGe
      linarith
    · have hR := hMat (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (u₁, u₂)))))))
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, milpMatrix, milpRhs,
        encodeMilpVec, zero_mul, Finset.sum_const_zero, zero_add, add_zero, add_mul, ite_mul,
        one_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hR
      linarith
    · have hR := hMat (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, milpMatrix, milpRhs,
        encodeMilpVec, one_mul, zero_mul, Finset.sum_const_zero, add_zero] at hR
      exact hR

end LinearizedPolyhedron

end SubgraphProblem

end

end Papers.arxiv_2105_02600
