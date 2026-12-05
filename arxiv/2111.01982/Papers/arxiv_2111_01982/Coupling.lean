module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Lanchier, Axel La Salle, "First and
   second moments of the size distribution of bond percolation clusters on regular graphs",
   arXiv:2111.01982, https://arxiv.org/abs/2111.01982. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01982.BirthProcess
public import Papers.arxiv_2111_01982.BranchingMoments
public import Papers.arxiv_2111_01982.Model

import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Monotone Branching Coupling Construction and Pathwise Domination

This module constructs the explicit monotone coupling between the sequential discrete-time birth
process $(Y_n)_{n \ge 0}$ on a finite $D$-regular graph $G$ and a two-stage Ulam–Harris offspring
configuration `coupledTree r G D x ω : List ℕ → ℕ`, and establishes deterministic pathwise
domination $Y_n(\omega_1) \le X_n(\tau(\omega))$ for every sample point $\omega$.

## Main declarations

- `Papers.arxiv_2111_01982.CoupledSpace`, `Papers.arxiv_2111_01982.coupledMeasure`,
  `Papers.arxiv_2111_01982.coupledMeasure_def`,
  `Papers.arxiv_2111_01982.instIsProbabilityMeasureCoupledMeasure`: product probability space
  combining `G.bondMeasure p` with an auxiliary i.i.d. $\mathrm{Ber}(p)$ array on
  `List ℕ × ℕ`.
- `Papers.arxiv_2111_01982.ExploreState`, `Papers.arxiv_2111_01982.stepExploreState`,
  `Papers.arxiv_2111_01982.exploreTrace`, `Papers.arxiv_2111_01982.coupledTree`,
  `Papers.arxiv_2111_01982.coupledTree_def`: step-by-step adaptive exploration state machine and
  coupled Ulam–Harris offspring configuration `coupledTree r G D x`.
- `Papers.arxiv_2111_01982.birthGenCount_le_branchingGen`: deterministic pathwise domination
  `birthGenCount r G ω.1 x n ≤ branchingGen (coupledTree r G D x ω) n`.

## Source correspondence

- `lanchier_lasalle.tex`, Section 3 (`\label{sec:branching}`,
  lines 177–208):
  - Coupled exploration construction and pathwise domination:
    `CoupledSpace`, `coupledMeasure`, `ExploreState`, `stepExploreState`, `exploreTrace`,
    `coupledTree`, `birthGenCount_le_branchingGen`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_01982

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal

/-! ### 1. Coupled probability space and adaptive exploration state machine -/

section CouplingConstruction

/-- Product probability space pairing bond percolation edge states on `G` with an independent
countably infinite array of auxiliary Bernoulli trials indexed by `List ℕ × ℕ`. -/
abbrev CoupledSpace {V : Type*} (G : SimpleGraph V) : Type _ :=
  (G.edgeSet → Bool) × (List ℕ × ℕ → Bool)

/-- Product probability measure on `CoupledSpace G` with parameter `p : unitInterval`. -/
noncomputable def coupledMeasure {V : Type*} (G : SimpleGraph V) (p : unitInterval) :
    Measure (CoupledSpace G) :=
  (G.bondMeasure p).prod
    (Measure.infinitePi fun _ : List ℕ × ℕ ↦ ProbabilityTheory.bernoulliMeasure true false p)

/-- Definitional expansion of `coupledMeasure`. -/
theorem coupledMeasure_def {V : Type*} (G : SimpleGraph V) (p : unitInterval) :
    coupledMeasure G p =
      (G.bondMeasure p).prod
        (Measure.infinitePi fun _ : List ℕ × ℕ ↦
          ProbabilityTheory.bernoulliMeasure true false p) := rfl

/-- `coupledMeasure G p` is a probability measure. -/
instance instIsProbabilityMeasureCoupledMeasure {V : Type*} (G : SimpleGraph V)
    (p : unitInterval) : IsProbabilityMeasure (coupledMeasure G p) := by
  rw [coupledMeasure_def]
  infer_instance

/-- Finite-state exploration snapshot recording the occupied vertices `occ`, the remaining queue
`curQueue` of `(vertex, ulamHarrisWord)` pairs in the active generation `gen`, the accumulated queue
`nextQueue` for generation `gen + 1`, and the offspring count `lastCount` produced at the most
recent active step. -/
@[ext]
structure ExploreState (V : Type*) where
  /-- Set of vertices already occupied up to the current exploration step. -/
  occ : Finset V
  /-- Queue of `(vertex, ulamHarrisWord)` pairs remaining to be processed in generation `gen`. -/
  curQueue : List (V × List ℕ)
  /-- Queue of `(vertex, ulamHarrisWord)` pairs accumulated for generation `gen + 1`. -/
  nextQueue : List (V × List ℕ)
  /-- Index of the currently active breadth-first generation. -/
  gen : ℕ
  /-- Number of offspring produced at the most recently processed active step. -/
  lastCount : ℕ
  deriving DecidableEq

private def exploreStateEquiv (V : Type*) :
    ExploreState V ≃ Finset V × List (V × List ℕ) × List (V × List ℕ) × ℕ × ℕ where
  toFun st := (st.occ, st.curQueue, st.nextQueue, st.gen, st.lastCount)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instCountableExploreState {V : Type*} [Countable V] : Countable (ExploreState V) :=
  Countable.of_equiv _ (exploreStateEquiv V).symm

/-- Initial exploration state starting with a single particle at `x` at the root `[]`. -/
def initExploreState {V : Type*} (x : V) : ExploreState V where
  occ := {x}
  curQueue := [(x, [])]
  nextQueue := []
  gen := 0
  lastCount := 1

/-- Target number of Bernoulli trials for Ulam–Harris word `u`: `D` at root `[]` and `D - 1`
at non-root words. -/
def targetTrialCount (D : ℕ) (u : List ℕ) : ℕ :=
  if u = [] then D else D - 1

/-- Definitional expansion of `targetTrialCount`. -/
theorem targetTrialCount_def (D : ℕ) (u : List ℕ) :
    targetTrialCount D u = if u = [] then D else D - 1 := rfl

/-- Sorted list of unoccupied neighbors of `z` in `G` with respect to `r.le`. -/
noncomputable def candNeighbors {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (occ : Finset V) (z : V) : List V := by
  let _ := r
  classical
  exact (Finset.univ.filter fun y ↦ y ∉ occ ∧ G.Adj z y).sort r.le

/-- Membership characterization for `candNeighbors`. -/
lemma mem_candNeighbors {V : Type*} [Fintype V] (r : LinearOrder V) (G : SimpleGraph V)
    (occ : Finset V) (z y : V) :
    y ∈ candNeighbors r G occ z ↔ y ∉ occ ∧ G.Adj z y := by
  let _ := r
  classical
  simp [candNeighbors]

/-- `candNeighbors r G occ z` has no duplicate vertices. -/
lemma candNeighbors_nodup {V : Type*} [Fintype V] (r : LinearOrder V) (G : SimpleGraph V)
    (occ : Finset V) (z : V) :
    (candNeighbors r G occ z).Nodup := by
  let _ := r
  classical
  exact Finset.sort_nodup _ _

/-- `candNeighbors r G occ z` is sorted with respect to `r.le`. -/
lemma candNeighbors_pairwise {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (occ : Finset V) (z : V) :
    (candNeighbors r G occ z).Pairwise r.le := by
  let _ := r
  classical
  exact Finset.pairwise_sort _ _

/-- Source coordinate in `G.edgeSet ⊕ (List ℕ × ℕ)` inspected at the `j`-th trial of particle
`(z, u)` given occupied vertex set `occ`. -/
noncomputable def trialCoord {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (occ : Finset V) (z : V) (u : List ℕ)
    (j : Fin (targetTrialCount D u)) : G.edgeSet ⊕ (List ℕ × ℕ) :=
  let cand := candNeighbors r G occ z
  if hj : j.1 < cand.length then
    let y := cand[j.1]'hj
    have hadj : G.Adj z y := ((mem_candNeighbors r G occ z y).mp (List.getElem_mem hj)).2
    Sum.inl ⟨s(z, y), G.mem_edgeSet.mpr hadj⟩
  else
    Sum.inr (u, j.1)

/-- Definitional expansion of `trialCoord`. -/
theorem trialCoord_def {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (occ : Finset V) (z : V) (u : List ℕ)
    (j : Fin (targetTrialCount D u)) :
    trialCoord r G D occ z u j =
      let cand := candNeighbors r G occ z
      if hj : j.1 < cand.length then
        let y := cand[j.1]'hj
        have hadj : G.Adj z y := ((mem_candNeighbors r G occ z y).mp (List.getElem_mem hj)).2
        Sum.inl ⟨s(z, y), G.mem_edgeSet.mpr hadj⟩
      else
        Sum.inr (u, j.1) := rfl

/-- Injectivity of `trialCoord r G D occ z u` across trial indices `j`. -/
lemma trialCoord_injective {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (occ : Finset V) (z : V) (u : List ℕ) :
    Function.Injective (trialCoord r G D occ z u) := by
  intro j₁ j₂ h
  dsimp only [trialCoord] at h
  split_ifs at h with h₁ h₂ <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq, Sym2.eq_iff, Prod.mk.injEq] at h
  · rcases h with ⟨_, hy⟩ | ⟨hzy, _⟩
    · exact Fin.ext ((candNeighbors_nodup r G occ z).getElem_inj_iff.mp hy)
    · have hadj : G.Adj z ((candNeighbors r G occ z)[j₂.1]'h₂) :=
        ((mem_candNeighbors r G occ z _).mp (List.getElem_mem h₂)).2
      exact False.elim (G.ne_of_adj hadj hzy)
  · exact Fin.ext h.2

/-- Finite set of source coordinates in `G.edgeSet ⊕ (List ℕ × ℕ)` read at state `st`. -/
noncomputable def stepSrc {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (st : ExploreState V) :
    Finset (G.edgeSet ⊕ (List ℕ × ℕ)) :=
  match st.curQueue with
  | (z, u) :: _ => Finset.univ.image (trialCoord r G D st.occ z u)
  | [] => ∅

/-- Definitional expansion of `stepSrc`. -/
theorem stepSrc_def {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (st : ExploreState V) :
    stepSrc r G D st =
      match st.curQueue with
      | (z, u) :: _ => Finset.univ.image (trialCoord r G D st.occ z u)
      | [] => ∅ := rfl

/-- Singleton (or empty) Ulam–Harris word assigned at state `st`. -/
def stepOut {V : Type*} (st : ExploreState V) : Finset (List ℕ) :=
  match st.curQueue with
  | (_, u) :: _ => {u}
  | [] => ∅

/-- Definitional expansion of `stepOut`. -/
theorem stepOut_def {V : Type*} (st : ExploreState V) :
    stepOut st =
      match st.curQueue with
      | (_, u) :: _ => {u}
      | [] => ∅ := rfl

/-- Single-step state transition of the coupled adaptive exploration under Boolean oracle
`coins : G.edgeSet ⊕ (List ℕ × ℕ) → Bool`. -/
noncomputable def stepExploreState {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (st : ExploreState V)
    (coins : G.edgeSet ⊕ (List ℕ × ℕ) → Bool) : ExploreState V :=
  match st.curQueue with
  | (z, u) :: rest =>
    let M := targetTrialCount D u
    let cand := candNeighbors r G st.occ z
    let tc := trialCoord r G D st.occ z u
    let cnt := ∑ j : Fin M, if coins (tc j) then 1 else 0
    let born : List V := (List.finRange M).filterMap fun j ↦
      if hj : j.1 < cand.length then
        if coins (tc j) then some (cand[j.1]'hj) else none
      else none
    let bornPairs : List (V × List ℕ) :=
      (List.finRange born.length).map fun m ↦ (born[m.1]'m.isLt, u ++ [m.1])
    { occ := st.occ ∪ born.toFinset
      curQueue := rest
      nextQueue := st.nextQueue ++ bornPairs
      gen := st.gen
      lastCount := cnt }
  | [] =>
    match st.nextQueue with
    | _ :: _ =>
      { occ := st.occ
        curQueue := st.nextQueue
        nextQueue := []
        gen := st.gen + 1
        lastCount := 0 }
    | [] => st

/-- Definitional expansion of `stepExploreState`. -/
theorem stepExploreState_def {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (st : ExploreState V)
    (coins : G.edgeSet ⊕ (List ℕ × ℕ) → Bool) :
    stepExploreState r G D st coins =
      match st.curQueue with
      | (z, u) :: rest =>
        let M := targetTrialCount D u
        let cand := candNeighbors r G st.occ z
        let tc := trialCoord r G D st.occ z u
        let cnt := ∑ j : Fin M, if coins (tc j) then 1 else 0
        let born : List V := (List.finRange M).filterMap fun j ↦
          if hj : j.1 < cand.length then
            if coins (tc j) then some (cand[j.1]'hj) else none
          else none
        let bornPairs : List (V × List ℕ) :=
          (List.finRange born.length).map fun m ↦ (born[m.1]'m.isLt, u ++ [m.1])
        { occ := st.occ ∪ born.toFinset
          curQueue := rest
          nextQueue := st.nextQueue ++ bornPairs
          gen := st.gen
          lastCount := cnt }
      | [] =>
        match st.nextQueue with
        | _ :: _ =>
          { occ := st.occ
            curQueue := st.nextQueue
            nextQueue := []
            gen := st.gen + 1
            lastCount := 0 }
        | [] => st := rfl

/-- Combined Boolean source family on `G.edgeSet ⊕ (List ℕ × ℕ)` extracted from
`ω : CoupledSpace G`. -/
def coupledCoins {V : Type*} (G : SimpleGraph V) (ω : CoupledSpace G) :
    G.edgeSet ⊕ (List ℕ × ℕ) → Bool :=
  Sum.elim ω.1 ω.2

/-- Definitional expansion of `coupledCoins`. -/
theorem coupledCoins_def {V : Type*} (G : SimpleGraph V) (ω : CoupledSpace G) :
    coupledCoins G ω = Sum.elim ω.1 ω.2 := rfl

/-- Sequence of exploration states `(exploreTrace r G D x ω t)_{t ≥ 0}` driven by
`ω : CoupledSpace G`. -/
noncomputable def exploreTrace {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (x : V) (ω : CoupledSpace G) : ℕ → ExploreState V
  | 0 => initExploreState x
  | t + 1 => stepExploreState r G D (exploreTrace r G D x ω t) (coupledCoins G ω)

/-- Zero-step evaluation of `exploreTrace`. -/
theorem exploreTrace_zero {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (x : V) (ω : CoupledSpace G) :
    exploreTrace r G D x ω 0 = initExploreState x := rfl

/-- Successor-step evaluation of `exploreTrace`. -/
theorem exploreTrace_succ {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (x : V) (ω : CoupledSpace G) (t : ℕ) :
    exploreTrace r G D x ω (t + 1) =
      stepExploreState r G D (exploreTrace r G D x ω t) (coupledCoins G ω) := rfl

/-- Auxiliary lookup returning the assigned offspring count of `u` along the finite horizon
`3 * Fintype.card V` of `exploreTrace`, or `none` if `u` is never visited. -/
noncomputable def findAssignedCount {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (x : V) (ω : CoupledSpace G) (u : List ℕ) : Option ℕ :=
  (List.range (3 * Fintype.card V)).findSome? fun t ↦
    match (exploreTrace r G D x ω t).curQueue with
    | (_, v) :: _ => if v = u then some (exploreTrace r G D x ω (t + 1)).lastCount else none
    | [] => none

/-- Definitional expansion of `findAssignedCount`. -/
theorem findAssignedCount_def {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (x : V) (ω : CoupledSpace G) (u : List ℕ) :
    findAssignedCount r G D x ω u =
      (List.range (3 * Fintype.card V)).findSome? fun t ↦
        match (exploreTrace r G D x ω t).curQueue with
        | (_, v) :: _ => if v = u then some (exploreTrace r G D x ω (t + 1)).lastCount else none
        | [] => none := rfl

/-- Coupled two-stage Ulam–Harris tree configuration `coupledTree r G D x ω : List ℕ → ℕ`
constructed from `ω = (ω₁, ω₂) : CoupledSpace G` by sequentially inspecting unrevealed graph edges
along the birth process starting at `x` and padding with independent auxiliary trials from `ω₂`. -/
noncomputable def coupledTree {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (x : V) (ω : CoupledSpace G) (u : List ℕ) : ℕ :=
  match findAssignedCount r G D x ω u with
  | some c => c
  | none => ∑ j : Fin (targetTrialCount D u), if ω.2 (u, j.1) then 1 else 0

/-- Definitional expansion of `coupledTree`. -/
theorem coupledTree_def {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (x : V) (ω : CoupledSpace G) (u : List ℕ) :
    coupledTree r G D x ω u =
      match findAssignedCount r G D x ω u with
      | some c => c
      | none => ∑ j : Fin (targetTrialCount D u), if ω.2 (u, j.1) then 1 else 0 := rfl

end CouplingConstruction

/-! ### 2. Exploration invariants, termination, and source-block disjointness -/

section ExplorationInvariants

private structure ExploreStateValid {V : Type*} (G : SimpleGraph V) (x : V)
    (st : ExploreState V) : Prop where
  x_mem : x ∈ st.occ
  mem_occ : ∀ p ∈ st.curQueue ++ st.nextQueue, p.1 ∈ st.occ
  nodup_vert : ((st.curQueue ++ st.nextQueue).map Prod.fst).Nodup
  nodup_word : ((st.curQueue ++ st.nextQueue).map Prod.snd).Nodup
  cur_len : ∀ p ∈ st.curQueue, p.2.length = st.gen
  next_len : ∀ p ∈ st.nextQueue, p.2.length = st.gen + 1
  gen_zero : st.gen = 0 → ∀ p ∈ st.curQueue, p = (x, [])
  cur_adj : 0 < st.gen → ∀ p ∈ st.curQueue, ∃ w ∈ st.occ, G.Adj w p.1
  next_adj : ∀ p ∈ st.nextQueue, ∃ w ∈ st.occ, G.Adj w p.1
  next_parent : ∀ p ∈ st.nextQueue, ∃ u' m', p.2 = u' ++ [m'] ∧ ∀ q ∈ st.curQueue, q.2 ≠ u'

private lemma initExploreState_valid {V : Type*} (G : SimpleGraph V) (x : V) :
    ExploreStateValid G x (initExploreState x) where
  x_mem := Finset.mem_singleton_self x
  mem_occ := by simp [initExploreState]
  nodup_vert := by simp [initExploreState]
  nodup_word := by simp [initExploreState]
  cur_len := by simp [initExploreState]
  next_len := by simp [initExploreState]
  gen_zero := by simp [initExploreState]
  cur_adj := by simp [initExploreState]
  next_adj := by simp [initExploreState]
  next_parent := by simp [initExploreState]

private lemma born_nodup_and_spec {V : Type*} [Fintype V] (r : LinearOrder V) (G : SimpleGraph V)
    (D : ℕ) (occ : Finset V) (z : V) (u : List ℕ)
    (coins : G.edgeSet ⊕ (List ℕ × ℕ) → Bool) :
    let M := targetTrialCount D u
    let cand := candNeighbors r G occ z
    let tc := trialCoord r G D occ z u
    let born : List V := (List.finRange M).filterMap fun j ↦
      if hj : j.1 < cand.length then
        if coins (tc j) then some (cand[j.1]'hj) else none
      else none
    born.Nodup ∧ (∀ y ∈ born, y ∉ occ ∧ G.Adj z y) ∧
      born.length ≤ ∑ j : Fin M, if coins (tc j) then 1 else 0 := by
  intro M cand tc born
  let f : Fin M → Option V := fun j ↦
    if hj : j.1 < cand.length then
      if coins (tc j) then some (cand[j.1]'hj) else none
    else none
  have hnodup : born.Nodup := by
    refine List.Nodup.filterMap ?_ (List.nodup_finRange M)
    intro j₁ j₂ y h₁ h₂
    by_cases hj₁ : j₁.1 < cand.length <;> by_cases hc₁ : coins (tc j₁) = true <;>
      simp only [hj₁, hc₁, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, Option.mem_def,
        Option.some.injEq, reduceCtorEq] at h₁
    by_cases hj₂ : j₂.1 < cand.length <;> by_cases hc₂ : coins (tc j₂) = true <;>
      simp only [hj₂, hc₂, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, Option.mem_def,
        Option.some.injEq, reduceCtorEq] at h₂
    subst y
    exact Fin.ext ((candNeighbors_nodup r G occ z).getElem_inj_iff.mp (Eq.symm h₂))
  have hmem : ∀ y ∈ born, y ∉ occ ∧ G.Adj z y := by
    intro y hy
    rw [List.mem_filterMap] at hy
    rcases hy with ⟨j, _, hj⟩
    by_cases hjc : j.1 < cand.length <;> by_cases hc : coins (tc j) = true <;>
      simp only [hjc, hc, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, Option.some.injEq,
        reduceCtorEq] at hj
    subst y
    exact (mem_candNeighbors r G occ z _).mp (List.getElem_mem hjc)
  have hlen : born.length ≤ ∑ j : Fin M, if coins (tc j) then 1 else 0 := by
    have haux : ∀ l : List (Fin M),
        (l.filterMap f).length ≤ (l.map fun j ↦ if coins (tc j) then 1 else 0).sum := by
      intro l
      induction l with
      | nil => simp
      | cons j l ih =>
        rw [List.filterMap_cons, List.map_cons, List.sum_cons]
        by_cases hjc : j.1 < cand.length
        · by_cases hc : coins (tc j) = true
          · have hfj : f j = some (cand[j.1]'hjc) := by simp [f, hjc, hc]
            rw [hfj]
            simp only [hc, ↓reduceIte, List.length_cons]
            omega
          · have hfj : f j = none := by simp [f, hjc, hc]
            rw [hfj]
            simp only [hc, Bool.false_eq_true, ↓reduceIte]
            omega
        · have hfj : f j = none := by simp [f, hjc]
          rw [hfj]
          by_cases hc : coins (tc j) = true
          · simp only [hc, ↓reduceIte]
            omega
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            omega
    have hsum : ((List.finRange M).map fun j ↦ if coins (tc j) then 1 else 0).sum =
        ∑ j : Fin M, if coins (tc j) then 1 else 0 := by
      rw [Fin.sum_univ_def]
    exact (haux (List.finRange M)).trans_eq hsum
  exact ⟨hnodup, hmem, hlen⟩

private lemma stepExploreState_valid {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (x : V) {st : ExploreState V}
    (hst : ExploreStateValid G x st) (coins : G.edgeSet ⊕ (List ℕ × ℕ) → Bool) :
    ExploreStateValid G x (stepExploreState r G D st coins) := by
  rcases hcq : st.curQueue with _ | ⟨⟨z, u⟩, rest⟩
  · rcases hnq : st.nextQueue with _ | ⟨hd, tl⟩
    · simpa [stepExploreState, hcq, hnq] using hst
    · simp only [stepExploreState, hcq, hnq]
      refine
        { x_mem := hst.x_mem
          mem_occ := fun p hp ↦ hst.mem_occ p (by
            simp only [hcq, hnq, List.nil_append, List.append_nil] at hp ⊢; exact hp)
          nodup_vert := by simpa [hcq, hnq] using hst.nodup_vert
          nodup_word := by simpa [hcq, hnq] using hst.nodup_word
          cur_len := fun p hp ↦ hst.next_len p (by simp [hnq, hp])
          next_len := by simp
          gen_zero := by simp
          cur_adj := fun _ p hp ↦ hst.next_adj p (by simp [hnq, hp])
          next_adj := by simp
          next_parent := by simp }
  · obtain ⟨hborn_nodup, hborn_spec, _⟩ := born_nodup_and_spec r G D st.occ z u coins
    set M := targetTrialCount D u
    set cand := candNeighbors r G st.occ z
    set tc := trialCoord r G D st.occ z u
    set born : List V := (List.finRange M).filterMap fun j ↦
      if hj : j.1 < cand.length then
        if coins (tc j) then some (cand[j.1]'hj) else none
      else none
    set bornPairs : List (V × List ℕ) :=
      (List.finRange born.length).map fun m ↦ (born[m.1]'m.isLt, u ++ [m.1])
    have hbp_fst : bornPairs.map Prod.fst = born := by
      rw [List.map_map]; exact List.ext_getElem (by simp) fun i _ _ ↦ by simp
    have hbp_snd : bornPairs.map Prod.snd =
        (List.finRange born.length).map fun m ↦ u ++ [m.1] := by rw [List.map_map]; rfl
    have hbp_snd_nodup : (bornPairs.map Prod.snd).Nodup := by
      rw [hbp_snd]
      exact (List.nodup_finRange born.length).map fun m₁ m₂ h ↦
        Fin.ext (List.singleton_inj.mp (List.append_cancel_left h))
    have htail_vert : ((rest ++ st.nextQueue).map Prod.fst).Nodup := by
      have h := hst.nodup_vert; rw [hcq, List.cons_append, List.map_cons, List.nodup_cons] at h
      exact h.2
    have htail_word_cons : (u :: (rest ++ st.nextQueue).map Prod.snd).Nodup := by
      have h := hst.nodup_word; rw [hcq, List.cons_append, List.map_cons] at h; exact h
    have htail_word : ((rest ++ st.nextQueue).map Prod.snd).Nodup :=
      (List.nodup_cons.mp htail_word_cons).2
    have hu_notMem : u ∉ (rest ++ st.nextQueue).map Prod.snd :=
      (List.nodup_cons.mp htail_word_cons).1
    simp only [stepExploreState, hcq]
    refine
      { x_mem := Finset.mem_union_left _ hst.x_mem
        mem_occ := ?_
        nodup_vert := ?_
        nodup_word := ?_
        cur_len := fun p hp ↦ hst.cur_len p (by simp [hcq, hp])
        next_len := ?_
        gen_zero := fun h0 p hp ↦ hst.gen_zero h0 p (by simp [hcq, hp])
        cur_adj := fun h0 p hp ↦ by
          obtain ⟨w, hw, hadj⟩ := hst.cur_adj h0 p (by simp [hcq, hp])
          exact ⟨w, Finset.mem_union_left _ hw, hadj⟩
        next_adj := ?_
        next_parent := ?_ }
    · intro p hp
      simp only [List.mem_append, List.mem_map, List.mem_finRange] at hp
      rcases hp with hp | (hp | ⟨m, _, rfl⟩)
      · exact Finset.mem_union_left _ (hst.mem_occ p (by simp [hcq, hp]))
      · exact Finset.mem_union_left _ (hst.mem_occ p (by simp [hcq, hp]))
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem m.isLt))
    · dsimp only
      rw [← List.append_assoc, List.map_append, hbp_fst]
      refine List.nodup_append.mpr ⟨htail_vert, hborn_nodup, ?_⟩
      intro y hy1 y' hy2 rfl
      rw [List.mem_map] at hy1
      rcases hy1 with ⟨p, hp, rfl⟩
      have hp_occ : p.1 ∈ st.occ := hst.mem_occ p (by simp [hcq] at hp ⊢; tauto)
      exact (hborn_spec p.1 hy2).1 hp_occ
    · dsimp only
      rw [← List.append_assoc, List.map_append]
      refine List.nodup_append.mpr ⟨htail_word, hbp_snd_nodup, ?_⟩
      intro w hw1 w' hw2 rfl
      rw [hbp_snd, List.mem_map] at hw2
      rcases hw2 with ⟨m, _, rfl⟩
      rw [List.mem_map] at hw1
      rcases hw1 with ⟨q, hq, hqw⟩
      rw [List.mem_append] at hq
      rcases hq with hq | hq
      · have hlen := hst.cur_len q (by simp [hcq, hq])
        have hulen := hst.cur_len (z, u) (by simp [hcq])
        simp only [hqw, List.length_append, List.length_singleton] at hlen hulen
        omega
      · obtain ⟨u', m', hq2, hne⟩ := hst.next_parent q hq
        rw [hq2] at hqw
        have hu_eq : u' = u := by
          simpa using congrArg List.dropLast hqw
        exact hne (z, u) (by simp [hcq]) hu_eq.symm
    · intro p hp
      rw [List.mem_append] at hp
      rcases hp with hp | hp
      · exact hst.next_len p hp
      · rw [List.mem_map] at hp
        rcases hp with ⟨m, _, rfl⟩
        have hulen := hst.cur_len (z, u) (by simp [hcq])
        simp [hulen]
    · intro p hp
      rw [List.mem_append] at hp
      rcases hp with hp | hp
      · obtain ⟨w, hw, hadj⟩ := hst.next_adj p hp
        exact ⟨w, Finset.mem_union_left _ hw, hadj⟩
      · rw [List.mem_map] at hp
        rcases hp with ⟨m, _, rfl⟩
        exact ⟨z, Finset.mem_union_left _ (hst.mem_occ (z, u) (by simp [hcq])),
          (hborn_spec _ (List.getElem_mem m.isLt)).2⟩
    · intro p hp
      rw [List.mem_append] at hp
      rcases hp with hp | hp
      · obtain ⟨u', m', hp2, hne⟩ := hst.next_parent p hp
        exact ⟨u', m', hp2, fun q hq ↦ hne q (by simp [hcq, hq])⟩
      · rw [List.mem_map] at hp
        rcases hp with ⟨m, _, rfl⟩
        refine ⟨u, m.1, rfl, fun q hq heq ↦ hu_notMem ?_⟩
        simp only at hq
        exact List.mem_map.mpr ⟨q, List.mem_append_left _ hq, heq⟩

private lemma exploreTrace_valid {V : Type*} [Fintype V] (r : LinearOrder V) (G : SimpleGraph V)
    (D : ℕ) (x : V) (ω : CoupledSpace G) (t : ℕ) :
    ExploreStateValid G x (exploreTrace r G D x ω t) := by
  induction t with
  | zero => exact initExploreState_valid G x
  | succ t ih => exact stepExploreState_valid r G D x ih (coupledCoins G ω)

private lemma exploreTrace_occ_mono {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (x : V) (ω : CoupledSpace G) :
    Monotone (fun t ↦ (exploreTrace r G D x ω t).occ) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  dsimp only [exploreTrace]
  rcases hcq : (exploreTrace r G D x ω t).curQueue with _ | ⟨⟨z, u⟩, rest⟩
  · rcases hnq : (exploreTrace r G D x ω t).nextQueue with _ | ⟨hd, tl⟩ <;>
      simp [stepExploreState, hcq, hnq]
  · simp [stepExploreState, hcq]

private lemma exploreTrace_gen_mono {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (x : V) (ω : CoupledSpace G) :
    Monotone (fun t ↦ (exploreTrace r G D x ω t).gen) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  dsimp only [exploreTrace]
  rcases hcq : (exploreTrace r G D x ω t).curQueue with _ | ⟨⟨z, u⟩, rest⟩
  · rcases hnq : (exploreTrace r G D x ω t).nextQueue with _ | ⟨hd, tl⟩ <;>
      simp [stepExploreState, hcq, hnq]
  · simp [stepExploreState, hcq]

private def explorePotential {V : Type*} [Fintype V] (st : ExploreState V) : ℕ :=
  3 * (Fintype.card V - st.occ.card) + 2 * st.curQueue.length + 3 * st.nextQueue.length

private lemma explorePotential_step_lt {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (st : ExploreState V)
    (coins : G.edgeSet ⊕ (List ℕ × ℕ) → Bool)
    (hne : st.curQueue ≠ [] ∨ st.nextQueue ≠ []) :
    explorePotential (stepExploreState r G D st coins) + 1 ≤ explorePotential st := by
  rcases hcq : st.curQueue with _ | ⟨⟨z, u⟩, rest⟩
  · rcases hnq : st.nextQueue with _ | ⟨hd, tl⟩
    · simp [hcq, hnq] at hne
    · simp only [stepExploreState, hcq, hnq, explorePotential, List.length_cons, List.length_nil,
        mul_zero, add_zero]
      omega
  · obtain ⟨hborn_nodup, hborn_spec, _⟩ := born_nodup_and_spec r G D st.occ z u coins
    set M := targetTrialCount D u
    set cand := candNeighbors r G st.occ z
    set tc := trialCoord r G D st.occ z u
    set born : List V := (List.finRange M).filterMap fun j ↦
      if hj : j.1 < cand.length then
        if coins (tc j) then some (cand[j.1]'hj) else none
      else none
    have hdisj : Disjoint st.occ born.toFinset := Finset.disjoint_left.mpr fun y hy1 hy2 ↦
      (hborn_spec y (List.mem_toFinset.mp hy2)).1 hy1
    have hcard_union : (st.occ ∪ born.toFinset).card = st.occ.card + born.length := by
      rw [Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hborn_nodup]
    have hcard_le : st.occ.card + born.length ≤ Fintype.card V :=
      hcard_union ▸ Finset.card_le_univ _
    have hstep_eq : stepExploreState r G D st coins =
        { occ := st.occ ∪ born.toFinset
          curQueue := rest
          nextQueue := st.nextQueue ++
            ((List.finRange born.length).map fun m ↦ (born[m.1]'m.isLt, u ++ [m.1]))
          gen := st.gen
          lastCount := ∑ j : Fin M, if coins (tc j) then 1 else 0 } := by
      simp [stepExploreState, hcq, M, cand, tc, born]
    rw [hstep_eq]
    simp only [explorePotential, hcard_union, List.length_append, List.length_map,
      List.length_finRange, hcq, List.length_cons]
    omega

/-- After at most `3 * Fintype.card V` steps, both `curQueue` and `nextQueue` of `exploreTrace`
are empty. -/
lemma exploreTrace_terminal_of_le {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (x : V) (ω : CoupledSpace G) {t : ℕ}
    (ht : 3 * Fintype.card V ≤ t) :
    (exploreTrace r G D x ω t).curQueue = [] ∧
      (exploreTrace r G D x ω t).nextQueue = [] := by
  by_contra hne
  rw [not_and_or] at hne
  have hpot : ∀ s ≤ t, explorePotential (exploreTrace r G D x ω s) + s ≤
      explorePotential (initExploreState x) := by
    intro s hs
    induction s with
    | zero => simp [exploreTrace]
    | succ s ih =>
      have hne_s : (exploreTrace r G D x ω s).curQueue ≠ [] ∨
          (exploreTrace r G D x ω s).nextQueue ≠ [] := by
        by_contra hterm
        rw [not_or, not_ne_iff, not_ne_iff] at hterm
        have hconst : ∀ m, exploreTrace r G D x ω (s + m) = exploreTrace r G D x ω s := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [Nat.add_succ, exploreTrace, ihm]
            simp [stepExploreState, hterm.1, hterm.2]
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hs
        rw [Nat.add_assoc] at hk
        rw [hk, hconst (1 + k)] at hne
        exact hne.elim (fun h ↦ h hterm.1) (fun h ↦ h hterm.2)
      have hstep := explorePotential_step_lt r G D (exploreTrace r G D x ω s)
        (coupledCoins G ω) hne_s
      have ih' := ih (Nat.le_of_succ_le hs)
      change explorePotential (exploreTrace r G D x ω (s + 1)) + 1 ≤
        explorePotential (exploreTrace r G D x ω s) at hstep
      omega
  have h0 : explorePotential (initExploreState x) = 3 * (Fintype.card V - 1) + 2 := by
    simp [explorePotential, initExploreState]
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  have hle := hpot t le_rfl
  omega

private lemma exploreTrace_curQueue_suffix_of_gen_eq {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (x : V) (ω : CoupledSpace G) {s k : ℕ}
    (hgen : (exploreTrace r G D x ω (s + k)).gen = (exploreTrace r G D x ω s).gen)
    (hne : (exploreTrace r G D x ω (s + k)).curQueue ≠ []) :
    (exploreTrace r G D x ω (s + k)).curQueue = (exploreTrace r G D x ω s).curQueue.drop k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmono1 : (exploreTrace r G D x ω s).gen ≤ (exploreTrace r G D x ω (s + k)).gen :=
      exploreTrace_gen_mono r G D x ω (Nat.le_add_right s k)
    have hmono2 : (exploreTrace r G D x ω (s + k)).gen ≤
        (exploreTrace r G D x ω (s + (k + 1))).gen :=
      exploreTrace_gen_mono r G D x ω (Nat.le_succ _)
    have hgen_k : (exploreTrace r G D x ω (s + k)).gen = (exploreTrace r G D x ω s).gen := by
      omega
    rcases hcq : (exploreTrace r G D x ω (s + k)).curQueue with _ | ⟨hd, tl⟩
    · rcases hnq : (exploreTrace r G D x ω (s + k)).nextQueue with _ | ⟨hd', tl'⟩
      · have hemp : (exploreTrace r G D x ω (s + (k + 1))).curQueue = [] := by
          simp [exploreTrace, stepExploreState, hcq, hnq]
        exact False.elim (hne hemp)
      · have hgen_inc : (exploreTrace r G D x ω (s + (k + 1))).gen =
            (exploreTrace r G D x ω (s + k)).gen + 1 := by
          simp [exploreTrace, stepExploreState, hcq, hnq]
        omega
    · have ih' := ih hgen_k (by simp [hcq])
      rw [hcq] at ih'
      have hsucc : (exploreTrace r G D x ω (s + (k + 1))).curQueue = tl := by
        simp [exploreTrace, stepExploreState, hcq]
      rw [hsucc, ← List.tail_drop, ← ih', List.tail_cons]

private lemma stepExploreState_notMem_queue {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (st : ExploreState V)
    (coins : G.edgeSet ⊕ (List ℕ × ℕ) → Bool) {z : V}
    (hz_occ : z ∈ st.occ) (hz_not : z ∉ (st.curQueue.tail ++ st.nextQueue).map Prod.fst) :
    z ∉ ((stepExploreState r G D st coins).curQueue ++
      (stepExploreState r G D st coins).nextQueue).map Prod.fst := by
  rcases hcq : st.curQueue with _ | ⟨⟨z', u'⟩, rest'⟩
  · rcases hnq : st.nextQueue with _ | ⟨hd, tl⟩
    · simp [stepExploreState, hcq, hnq]
    · rw [hcq, hnq, List.tail_nil, List.nil_append] at hz_not
      simpa [stepExploreState, hcq, hnq] using hz_not
  · obtain ⟨_, hborn_spec, _⟩ := born_nodup_and_spec r G D st.occ z' u' coins
    set M := targetTrialCount D u'
    set cand := candNeighbors r G st.occ z'
    set tc := trialCoord r G D st.occ z' u'
    set born : List V := (List.finRange M).filterMap fun j ↦
      if hj : j.1 < cand.length then
        if coins (tc j) then some (cand[j.1]'hj) else none
      else none
    have hstep_eq : stepExploreState r G D st coins =
        { occ := st.occ ∪ born.toFinset
          curQueue := rest'
          nextQueue := st.nextQueue ++
            ((List.finRange born.length).map fun m ↦ (born[m.1]'m.isLt, u' ++ [m.1]))
          gen := st.gen
          lastCount := ∑ j : Fin M, if coins (tc j) then 1 else 0 } := by
      simp [stepExploreState, hcq, M, cand, tc, born]
    rw [hstep_eq]
    rw [hcq, List.tail_cons, List.map_append, List.mem_append, not_or] at hz_not
    simp only [List.map_append, List.mem_append, not_or]
    refine ⟨hz_not.1, hz_not.2, ?_⟩
    simp only [List.mem_map, List.mem_finRange]
    rintro ⟨p, ⟨m, _, rfl⟩, rfl⟩
    exact (hborn_spec _ (List.getElem_mem m.isLt)).1 hz_occ

private lemma exploreTrace_notMem_queue_after {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (x : V) (ω : CoupledSpace G) {s : ℕ} {z : V} {u : List ℕ}
    {rest : List (V × List ℕ)}
    (hcq : (exploreTrace r G D x ω s).curQueue = (z, u) :: rest) (k : ℕ) :
    z ∉ ((exploreTrace r G D x ω (s + 1 + k)).curQueue ++
      (exploreTrace r G D x ω (s + 1 + k)).nextQueue).map Prod.fst := by
  have hz_occ : z ∈ (exploreTrace r G D x ω s).occ :=
    (exploreTrace_valid r G D x ω s).mem_occ (z, u) (by simp [hcq])
  induction k with
  | zero =>
    have hnodup := (exploreTrace_valid r G D x ω s).nodup_vert
    rw [hcq, List.cons_append, List.map_cons, List.nodup_cons] at hnodup
    refine stepExploreState_notMem_queue r G D (exploreTrace r G D x ω s) (coupledCoins G ω)
      hz_occ ?_
    simp only [hcq, List.tail_cons]
    exact hnodup.1
  | succ k ih =>
    rw [show s + 1 + (k + 1) = (s + 1 + k) + 1 from rfl, exploreTrace]
    refine stepExploreState_notMem_queue r G D (exploreTrace r G D x ω (s + 1 + k))
      (coupledCoins G ω) (exploreTrace_occ_mono r G D x ω (by omega) hz_occ) ?_
    intro hmem
    apply ih
    rcases hcqk : (exploreTrace r G D x ω (s + 1 + k)).curQueue with _ | ⟨hd, tl⟩
    · simpa [hcqk] using hmem
    · simp only [hcqk, List.tail_cons, List.cons_append, List.map_cons, List.mem_cons] at hmem ⊢
      exact Or.inr hmem

private lemma exploreTrace_curQueue_head_ne_of_lt {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (x : V) (ω : CoupledSpace G) {s t : ℕ} (hst : s < t)
    {z₁ z₂ : V} {u₁ u₂ : List ℕ} {rest₁ rest₂ : List (V × List ℕ)}
    (hs : (exploreTrace r G D x ω s).curQueue = (z₁, u₁) :: rest₁)
    (ht : (exploreTrace r G D x ω t).curQueue = (z₂, u₂) :: rest₂) :
    z₁ ≠ z₂ ∧ u₁ ≠ u₂ := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hst)
    have ht_eq : t = s + 1 + k := by omega
    subst ht_eq
    have hnot := exploreTrace_notMem_queue_after r G D x ω hs k
    apply hnot
    simp [ht]
  · have hgen_le : (exploreTrace r G D x ω s).gen ≤ (exploreTrace r G D x ω t).gen :=
      exploreTrace_gen_mono r G D x ω hst.le
    rcases lt_or_eq_of_le hgen_le with hgen_lt | hgen_eq
    · have hlen₁ : u₁.length = (exploreTrace r G D x ω s).gen :=
        (exploreTrace_valid r G D x ω s).cur_len (z₁, u₁) (by simp [hs])
      have hlen₂ : u₂.length = (exploreTrace r G D x ω t).gen :=
        (exploreTrace_valid r G D x ω t).cur_len (z₂, u₂) (by simp [ht])
      intro heq
      rw [heq] at hlen₁
      omega
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hst.le
      have hk_pos : 0 < k := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk_pos
      have ht_eq : t = s + 1 + m := by omega
      subst ht_eq
      have hgen_eq' : (exploreTrace r G D x ω (s + (1 + m))).gen =
          (exploreTrace r G D x ω s).gen := by
        rw [← Nat.add_assoc, ← hgen_eq]
      have hsuf := exploreTrace_curQueue_suffix_of_gen_eq r G D x ω hgen_eq'
        (by rw [← Nat.add_assoc]; simp [ht])
      rw [hs, ← Nat.add_assoc, ht, Nat.add_comm 1 m, List.drop_succ_cons] at hsuf
      have hmem : (z₂, u₂) ∈ rest₁ :=
        List.drop_subset m rest₁ (hsuf ▸ List.mem_cons_self)
      have hnodup := (exploreTrace_valid r G D x ω s).nodup_word
      rw [hs, List.cons_append, List.map_cons, List.nodup_cons] at hnodup
      intro heq
      apply hnodup.1
      exact List.mem_map.mpr ⟨(z₂, u₂), List.mem_append_left _ hmem, heq.symm⟩

/-- Source blocks read at distinct trace steps `s < t` are disjoint. -/
lemma disjoint_stepSrc_of_lt {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (x : V) (ω : CoupledSpace G) {s t : ℕ} (hst : s < t) :
    Disjoint (stepSrc r G D (exploreTrace r G D x ω s))
      (stepSrc r G D (exploreTrace r G D x ω t)) := by
  rw [Finset.disjoint_left]
  intro i his hit
  rcases hcs : (exploreTrace r G D x ω s).curQueue with _ | ⟨⟨z₁, u₁⟩, rest₁⟩
  · simp [stepSrc, hcs] at his
  · rcases hct : (exploreTrace r G D x ω t).curQueue with _ | ⟨⟨z₂, u₂⟩, rest₂⟩
    · simp [stepSrc, hct] at hit
    · simp only [stepSrc, hcs, hct, Finset.mem_image, Finset.mem_univ, true_and] at his hit
      rcases his with ⟨j₁, rfl⟩
      rcases hit with ⟨j₂, hj₂⟩
      obtain ⟨hz_ne, hu_ne⟩ := exploreTrace_curQueue_head_ne_of_lt r G D x ω hst hcs hct
      dsimp only [trialCoord] at hj₂
      split_ifs at hj₂ with hj₂_c hj₁_c <;>
        simp only [Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq, Sym2.eq_iff,
          Prod.mk.injEq] at hj₂
      · rcases hj₂ with ⟨hz_eq, _⟩ | ⟨_, hy_eq⟩
        · exact hz_ne hz_eq.symm
        · have hz₁_occ : z₁ ∈ (exploreTrace r G D x ω t).occ :=
            exploreTrace_occ_mono r G D x ω hst.le
              ((exploreTrace_valid r G D x ω s).mem_occ (z₁, u₁) (by simp [hcs]))
          have hy₂_not : (candNeighbors r G (exploreTrace r G D x ω t).occ z₂)[j₂.1]'hj₂_c ∉
              (exploreTrace r G D x ω t).occ :=
            ((mem_candNeighbors r G _ z₂ _).mp (List.getElem_mem hj₂_c)).1
          rw [hy_eq] at hy₂_not
          exact hy₂_not hz₁_occ
      · exact hu_ne hj₂.1.symm

/-- Output Ulam–Harris words assigned at distinct trace steps `s < t` are disjoint. -/
lemma disjoint_stepOut_of_lt {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (x : V) (ω : CoupledSpace G) {s t : ℕ} (hst : s < t) :
    Disjoint (stepOut (exploreTrace r G D x ω s))
      (stepOut (exploreTrace r G D x ω t)) := by
  rw [Finset.disjoint_left]
  intro u hus hut
  rcases hcs : (exploreTrace r G D x ω s).curQueue with _ | ⟨⟨z₁, u₁⟩, rest₁⟩
  · simp [stepOut, hcs] at hus
  · rcases hct : (exploreTrace r G D x ω t).curQueue with _ | ⟨⟨z₂, u₂⟩, rest₂⟩
    · simp [stepOut, hct] at hut
    · simp only [stepOut, hcs, hct, Finset.mem_singleton] at hus hut
      subst hus hut
      exact (exploreTrace_curQueue_head_ne_of_lt r G D x ω hst hcs hct).2 rfl

private lemma findSome?_eq_some_of_unique {α β : Type*} {l : List α} (hnodup : l.Nodup)
    (f : α → Option β) {a : α} {b : β} (ha : a ∈ l) (hfa : f a = some b)
    (huniq : ∀ x ∈ l, ∀ b', f x = some b' → x = a) :
    l.findSome? f = some b := by
  rw [List.findSome?_eq_some_iff]
  obtain ⟨l₁, l₂, rfl⟩ := List.mem_iff_append.mp ha
  refine ⟨l₁, a, l₂, rfl, hfa, fun x hx ↦ ?_⟩
  cases hfx : f x with
  | none => rfl
  | some b' =>
    exfalso
    have heq := huniq x (by simp [hx]) b' hfx
    subst heq
    rw [List.nodup_append] at hnodup
    exact hnodup.2.2 x hx x (by simp) rfl

private lemma findAssignedCount_eq_some {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (x : V) (ω : CoupledSpace G) {t : ℕ} {z : V} {u : List ℕ}
    {rest : List (V × List ℕ)}
    (ht : (exploreTrace r G D x ω t).curQueue = (z, u) :: rest) :
    findAssignedCount r G D x ω u = some (exploreTrace r G D x ω (t + 1)).lastCount := by
  have ht_lt : t < 3 * Fintype.card V := by
    by_contra! hle
    have hemp := (exploreTrace_terminal_of_le r G D x ω hle).1
    simp [ht] at hemp
  have huniq : ∀ s ∈ List.range (3 * Fintype.card V), ∀ b',
      (match (exploreTrace r G D x ω s).curQueue with
        | (_, v) :: _ =>
          if v = u then some (exploreTrace r G D x ω (s + 1)).lastCount else none
        | [] => none) = some b' → s = t := by
    intro s _ b' hfs
    rcases hcs : (exploreTrace r G D x ω s).curQueue with _ | ⟨⟨z', v⟩, rest'⟩
    · simp [hcs] at hfs
    · simp only [hcs] at hfs
      split_ifs at hfs with hv
      subst hv
      rcases lt_trichotomy s t with hst | rfl | hts
      · exact False.elim ((exploreTrace_curQueue_head_ne_of_lt r G D x ω hst hcs ht).2 rfl)
      · rfl
      · exact False.elim ((exploreTrace_curQueue_head_ne_of_lt r G D x ω hts ht hcs).2 rfl)
  exact findSome?_eq_some_of_unique List.nodup_range _ (List.mem_range.mpr ht_lt)
    (by simp [ht]) huniq

/-- When particle `(z, u)` sits at the head of `curQueue` at step `t`, `coupledTree r G D x ω u`
equals `(exploreTrace r G D x ω (t + 1)).lastCount`. -/
lemma coupledTree_eq_lastCount {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (x : V) (ω : CoupledSpace G) {t : ℕ} {z : V} {u : List ℕ}
    {rest : List (V × List ℕ)}
    (ht : (exploreTrace r G D x ω t).curQueue = (z, u) :: rest) :
    coupledTree r G D x ω u = (exploreTrace r G D x ω (t + 1)).lastCount := by
  dsimp only [coupledTree]
  rw [findAssignedCount_eq_some r G D x ω ht]

private lemma findAssignedCount_eq_none_of_notMem {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (x : V) (ω : CoupledSpace G) {u : List ℕ}
    (hu : ∀ t, u ∉ stepOut (exploreTrace r G D x ω t)) :
    findAssignedCount r G D x ω u = none := by
  rw [findAssignedCount, List.findSome?_eq_none_iff]
  intro s _
  cases hcs : (exploreTrace r G D x ω s).curQueue with
  | nil => rfl
  | cons hd tl =>
    rcases hd with ⟨z, v⟩
    simp only
    split_ifs with hv
    · subst hv
      exact False.elim (hu s (by simp [stepOut, hcs]))
    · rfl

/-- When Ulam–Harris word `u` is never visited by `exploreTrace`, `coupledTree r G D x ω u`
reduces to the auxiliary Bernoulli sum from `ω.2`. -/
lemma coupledTree_eq_aux_of_notMem {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (x : V) (ω : CoupledSpace G) {u : List ℕ}
    (hu : ∀ t, u ∉ stepOut (exploreTrace r G D x ω t)) :
    coupledTree r G D x ω u =
      ∑ j : Fin (targetTrialCount D u), if ω.2 (u, j.1) then 1 else 0 := by
  dsimp only [coupledTree]
  rw [findAssignedCount_eq_none_of_notMem r G D x ω hu]

/-- Single-step state transition `stepExploreState` depends on `coins` only through
`stepSrc r G D st`. -/
lemma stepExploreState_congr_stepSrc {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (st : ExploreState V)
    {coins₁ coins₂ : G.edgeSet ⊕ (List ℕ × ℕ) → Bool}
    (hcongr : ∀ i ∈ stepSrc r G D st, coins₁ i = coins₂ i) :
    stepExploreState r G D st coins₁ = stepExploreState r G D st coins₂ := by
  rcases hcq : st.curQueue with _ | ⟨⟨z, u⟩, rest⟩
  · rcases hnq : st.nextQueue with _ | ⟨hd, tl⟩ <;> simp [stepExploreState, hcq, hnq]
  · have htc : ∀ j : Fin (targetTrialCount D u),
        coins₁ (trialCoord r G D st.occ z u j) = coins₂ (trialCoord r G D st.occ z u j) :=
      fun j ↦ hcongr _ (by simp [stepSrc, hcq])
    have hborn : ((List.finRange (targetTrialCount D u)).filterMap fun j ↦
        if hj : j.1 < (candNeighbors r G st.occ z).length then
          if coins₁ (trialCoord r G D st.occ z u j) then
            some ((candNeighbors r G st.occ z)[j.1]'hj)
          else none
        else none) =
        ((List.finRange (targetTrialCount D u)).filterMap fun j ↦
          if hj : j.1 < (candNeighbors r G st.occ z).length then
            if coins₂ (trialCoord r G D st.occ z u j) then
              some ((candNeighbors r G st.occ z)[j.1]'hj)
            else none
          else none) := by
      congr 1
      ext j
      by_cases hj : j.1 < (candNeighbors r G st.occ z).length <;> simp [hj, htc]
    simp only [stepExploreState, hcq]
    ext1 <;> dsimp only
    · rw [hborn]
    · congr 1
      refine List.ext_getElem (by simp only [List.length_map, List.length_finRange, hborn])
        fun i hi1 hi2 ↦ ?_
      simp [hborn]
    · exact Finset.sum_congr rfl fun j _ ↦ by simp [htc j]

/-- `exploreTrace` stabilizes identically after step `3 * Fintype.card V`. -/
lemma exploreTrace_add_eq_of_terminal {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (D : ℕ) (x : V) (ω : CoupledSpace G) (k : ℕ) :
    exploreTrace r G D x ω (3 * Fintype.card V + k) =
      exploreTrace r G D x ω (3 * Fintype.card V) := by
  obtain ⟨hcq, hnq⟩ := exploreTrace_terminal_of_le r G D x ω le_rfl
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, exploreTrace, ih]
    simp [stepExploreState, hcq, hnq]

end ExplorationInvariants

/-! ### 3. Pathwise domination of the birth process by the coupled branching tree -/

section PathwiseDomination

private lemma filterMap_finRange_eq_filter {V : Type*} (L : List V) (p : V → Bool) {M : ℕ}
    (hLM : L.length ≤ M) :
    ((List.finRange M).filterMap fun j ↦
      if hj : j.1 < L.length then
        if p (L[j.1]'hj) then some (L[j.1]'hj) else none
      else none) = L.filter p := by
  induction L generalizing M with
  | nil =>
    simp
  | cons a L ih =>
    obtain ⟨M', rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ M by simp at hLM; omega)
    rw [add_comm 1 M', List.finRange_succ, List.filterMap_cons]
    simp only [Fin.val_zero, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte,
      List.getElem_cons_zero, List.filter_cons]
    have hM' : L.length ≤ M' := by simp at hLM; omega
    have htail : ((List.finRange M').map Fin.succ |>.filterMap fun j ↦
        if hj : j.1 < L.length + 1 then
          if p ((a :: L)[j.1]'hj) then some ((a :: L)[j.1]'hj) else none
        else none) = L.filter p := by
      rw [List.filterMap_map]
      simpa [Function.comp_def] using ih hM'
    rw [htail]
    rcases Bool.dichotomy (p a) with hpa | hpa <;> simp [hpa]

private lemma candNeighbors_filter_eq_birthChildren {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (ω₁ : G.edgeSet → Bool) (occ : Finset V) (z : V) :
    (candNeighbors r G occ z).filter (fun y ↦
      @decide (∃ h : G.Adj z y, ω₁ ⟨s(z, y), G.mem_edgeSet.mpr h⟩ = true)
        (Classical.propDecidable _)) =
      birthChildren r G ω₁ occ z := by
  classical
  let p : V → Bool := fun y ↦
    @decide (∃ h : G.Adj z y, ω₁ ⟨s(z, y), G.mem_edgeSet.mpr h⟩ = true)
      (Classical.propDecidable _)
  have hperm : List.Perm ((candNeighbors r G occ z).filter p) (birthChildren r G ω₁ occ z) := by
    rw [List.perm_iff_count]
    intro y
    rw [((candNeighbors_nodup r G occ z).filter p).count,
      (birthChildren_nodup r G ω₁ occ z).count]
    simp only [List.mem_filter, mem_candNeighbors, mem_birthChildren,
      SimpleGraph.bondOpenGraph_adj, p, decide_eq_true_eq]
    split_ifs <;> tauto
  exact List.Perm.eq_of_pairwise (fun a b _ _ hab hba ↦ r.le_antisymm a b hab hba)
    ((candNeighbors_pairwise r G occ z).filter p) (birthChildren_pairwise r G ω₁ occ z) hperm

private lemma candNeighbors_length_le_targetTrialCount {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) [G.LocallyFinite] (D : ℕ) (hreg : G.IsRegularOfDegree D) (x : V)
    {st : ExploreState V} (hst : ExploreStateValid G x st) {z : V} {u : List ℕ}
    {rest : List (V × List ℕ)} (hcq : st.curQueue = (z, u) :: rest) :
    (candNeighbors r G st.occ z).length ≤ targetTrialCount D u := by
  classical
  have hlen_card : (candNeighbors r G st.occ z).length =
      (Finset.univ.filter fun y ↦ y ∉ st.occ ∧ G.Adj z y).card := by
    let _ := r
    simp [candNeighbors]
  have hsub : (Finset.univ.filter fun y ↦ y ∉ st.occ ∧ G.Adj z y) =
      G.neighborFinset z \ st.occ := by
    ext y
    simp [G.mem_neighborFinset, and_comm]
  rw [hlen_card, hsub]
  rcases Nat.eq_zero_or_pos st.gen with hgen0 | hgen_pos
  · have hu_eq : u = [] := (Prod.ext_iff.mp (hst.gen_zero hgen0 (z, u) (by simp [hcq]))).2
    rw [hu_eq]
    simp only [targetTrialCount, ↓reduceIte]
    exact (Finset.card_le_card Finset.sdiff_subset).trans_eq
      (by rw [G.card_neighborFinset_eq_degree, hreg z])
  · have hulen : u.length = st.gen := hst.cur_len (z, u) (by simp [hcq])
    have hune : u ≠ [] := by
      intro h
      rw [h] at hulen
      simp only [List.length_nil] at hulen
      omega
    by_cases hu : u = []
    · exact False.elim (hune hu)
    · simp only [targetTrialCount, hu, ↓reduceIte]
      obtain ⟨w, hw_occ, hadj_wz⟩ := hst.cur_adj hgen_pos (z, u) (by simp [hcq])
      have hw_nb : w ∈ G.neighborFinset z := (G.mem_neighborFinset z w).mpr hadj_wz.symm
      have hw_not : w ∉ G.neighborFinset z \ st.occ := by simp [hw_occ]
      have hcard_lt : (G.neighborFinset z \ st.occ).card < (G.neighborFinset z).card :=
        Finset.card_lt_card ⟨Finset.sdiff_subset, fun h ↦ hw_not (h hw_nb)⟩
      rw [G.card_neighborFinset_eq_degree, hreg z] at hcard_lt
      omega

private lemma stepExploreState_of_regular {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) [G.LocallyFinite] (D : ℕ) (hreg : G.IsRegularOfDegree D) (x : V)
    (ω : CoupledSpace G) {t : ℕ} {z : V} {u : List ℕ} {rest : List (V × List ℕ)}
    (hcq : (exploreTrace r G D x ω t).curQueue = (z, u) :: rest) :
    let st := exploreTrace r G D x ω t
    let children := birthChildren r G ω.1 st.occ z
    let cnt := coupledTree r G D x ω u
    children.length ≤ cnt ∧
      exploreTrace r G D x ω (t + 1) =
        { occ := st.occ ∪ children.toFinset
          curQueue := rest
          nextQueue := st.nextQueue ++
            ((List.finRange children.length).map fun m ↦ (children[m.1]'m.isLt, u ++ [m.1]))
          gen := st.gen
          lastCount := cnt } := by
  intro st children cnt
  have hvalid := exploreTrace_valid r G D x ω t
  have hcand_le := candNeighbors_length_le_targetTrialCount r G D hreg x hvalid hcq
  set M := targetTrialCount D u
  set cand := candNeighbors r G st.occ z
  set tc := trialCoord r G D st.occ z u
  set coins := coupledCoins G ω
  set born : List V := (List.finRange M).filterMap fun j ↦
    if hj : j.1 < cand.length then
      if coins (tc j) then some (cand[j.1]'hj) else none
    else none
  have hborn_eq : born = children := by
    let p : V → Bool := fun y ↦
      @decide (∃ h : G.Adj z y, ω.1 ⟨s(z, y), G.mem_edgeSet.mpr h⟩ = true)
        (Classical.propDecidable _)
    have hcoin : ∀ (j : Fin M) (hj : j.1 < cand.length),
        coins (tc j) = p (cand[j.1]'hj) := by
      intro j hj
      have hadj : G.Adj z (cand[j.1]'hj) :=
        ((mem_candNeighbors r G st.occ z _).mp (List.getElem_mem hj)).2
      dsimp only [tc, trialCoord, coins, coupledCoins, p]
      split_ifs with hj'
      · simp only [Sum.elim_inl]
        have hex : (∃ h : G.Adj z (cand[j.1]'hj),
            ω.1 ⟨s(z, cand[j.1]'hj), G.mem_edgeSet.mpr h⟩ = true) ↔
            ω.1 ⟨s(z, cand[j.1]'hj), G.mem_edgeSet.mpr hadj⟩ = true :=
          ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hadj, h⟩⟩
        by_cases hω : ω.1 ⟨s(z, cand[j.1]'hj), G.mem_edgeSet.mpr hadj⟩ = true
        · rw [hω]
          symm
          exact @decide_eq_true _ (Classical.propDecidable _) (hex.mpr hω)
        · have hfalse : ω.1 ⟨s(z, cand[j.1]'hj), G.mem_edgeSet.mpr hadj⟩ = false :=
            Bool.eq_false_iff.mpr hω
          rw [hfalse]
          symm
          exact @decide_eq_false _ (Classical.propDecidable _) (mt hex.mp hω)
      · exact False.elim (hj' hj)
    have hfn : (fun j : Fin M ↦
        if hj : j.1 < cand.length then
          if coins (tc j) then some (cand[j.1]'hj) else none
        else none) =
        (fun j : Fin M ↦
          if hj : j.1 < cand.length then
            if p (cand[j.1]'hj) then some (cand[j.1]'hj) else none
          else none) := by
      ext j
      by_cases hj : j.1 < cand.length
      · simp only [hj, ↓reduceDIte, hcoin j hj]
      · simp only [hj, ↓reduceDIte]
    have hfilter_eq : born = cand.filter p := by
      rw [show born = (List.finRange M).filterMap _ from rfl, hfn,
        filterMap_finRange_eq_filter cand p hcand_le]
    exact hfilter_eq.trans (candNeighbors_filter_eq_birthChildren r G ω.1 st.occ z)
  obtain ⟨_, _, hlen_le⟩ := born_nodup_and_spec r G D st.occ z u coins
  have hcnt_eq : cnt = (exploreTrace r G D x ω (t + 1)).lastCount :=
    coupledTree_eq_lastCount r G D x ω hcq
  have hstep : exploreTrace r G D x ω (t + 1) =
      { occ := st.occ ∪ born.toFinset
        curQueue := rest
        nextQueue := st.nextQueue ++
          ((List.finRange born.length).map fun m ↦ (born[m.1]'m.isLt, u ++ [m.1]))
        gen := st.gen
        lastCount := ∑ j : Fin M, if coins (tc j) then 1 else 0 } := by
    simp [exploreTrace, stepExploreState, st, hcq, M, cand, tc, coins, born]
  have hlast : (exploreTrace r G D x ω (t + 1)).lastCount =
      ∑ j : Fin M, if coins (tc j) then 1 else 0 := by
    rw [hstep]
  refine ⟨?_, ?_⟩
  · rw [← hborn_eq, hcnt_eq, hlast]
    exact hlen_le
  · rw [hstep, hborn_eq, hcnt_eq, hlast]

private lemma exploreTrace_fold_queue {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) [G.LocallyFinite] (D : ℕ) (hreg : G.IsRegularOfDegree D) (x : V)
    (ω : CoupledSpace G) (q : List (V × List ℕ)) :
    ∀ (t : ℕ) (nq : List (V × List ℕ)) (g : ℕ),
      (exploreTrace r G D x ω t).curQueue = q →
      (exploreTrace r G D x ω t).nextQueue = nq →
      (exploreTrace r G D x ω t).gen = g →
      (∀ p ∈ q, ulamHarrisAlive (coupledTree r G D x ω) p.2 = true) →
      (∀ p ∈ nq, ulamHarrisAlive (coupledTree r G D x ω) p.2 = true) →
      let t' := t + q.length
      let foldRes := birthGenFold r G ω.1 (exploreTrace r G D x ω t).occ (q.map Prod.fst)
      (exploreTrace r G D x ω t').occ = foldRes.1 ∧
        (exploreTrace r G D x ω t').curQueue = [] ∧
        (exploreTrace r G D x ω t').nextQueue.map Prod.fst = nq.map Prod.fst ++ foldRes.2 ∧
        (exploreTrace r G D x ω t').gen = g ∧
        ∀ p ∈ (exploreTrace r G D x ω t').nextQueue,
          ulamHarrisAlive (coupledTree r G D x ω) p.2 = true := by
  classical
  induction q with
  | nil =>
    intro t nq g hcq hnq hgen _ hnq_alive t' foldRes
    refine ⟨?_, hcq, ?_, hgen, fun p hp ↦ hnq_alive p (hnq ▸ hp)⟩ <;> simp [t', foldRes, hnq]
  | cons p rest ih =>
    rcases p with ⟨z, u⟩
    intro t nq g hcq hnq hgen hq_alive hnq_alive
    obtain ⟨hlen_le, hstep⟩ := stepExploreState_of_regular r G D hreg x ω hcq
    set children := birthChildren r G ω.1 (exploreTrace r G D x ω t).occ z
    set bornPairs : List (V × List ℕ) :=
      (List.finRange children.length).map fun m ↦ (children[m.1]'m.isLt, u ++ [m.1])
    have hu_alive : ulamHarrisAlive (coupledTree r G D x ω) u = true :=
      hq_alive (z, u) (by simp)
    have hbp_alive : ∀ p ∈ nq ++ bornPairs,
        ulamHarrisAlive (coupledTree r G D x ω) p.2 = true := by
      intro p hp
      rw [List.mem_append] at hp
      rcases hp with hp | hp
      · exact hnq_alive p hp
      · rw [List.mem_map] at hp
        rcases hp with ⟨m, _, rfl⟩
        rw [ulamHarrisAlive_snoc, hu_alive, Bool.true_and, decide_eq_true_eq]
        exact Nat.lt_of_lt_of_le m.isLt hlen_le
    have hcq1 : (exploreTrace r G D x ω (t + 1)).curQueue = rest := by rw [hstep]
    have hnq1 : (exploreTrace r G D x ω (t + 1)).nextQueue = nq ++ bornPairs := by
      rw [hstep, hnq]
    have hgen1 : (exploreTrace r G D x ω (t + 1)).gen = g := by rw [hstep, hgen]
    have hocc1 : (exploreTrace r G D x ω (t + 1)).occ =
        (exploreTrace r G D x ω t).occ ∪ children.toFinset := by rw [hstep]
    have ih' := ih (t + 1) (nq ++ bornPairs) g hcq1 hnq1 hgen1
      (fun p hp ↦ hq_alive p (by simp [hp])) hbp_alive
    have ht_eq : t + 1 + rest.length = t + ((z, u) :: rest).length := by
      simp only [List.length_cons]
      omega
    rw [ht_eq] at ih'
    rcases ih' with ⟨ih_occ, ih_cq, ih_nq, ih_gen, ih_alive⟩
    have hbp_fst : bornPairs.map Prod.fst = children := by
      rw [List.map_map]
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
      simp
    refine ⟨?_, ih_cq, ?_, ih_gen, ih_alive⟩
    · rw [ih_occ, hocc1]
      simp [birthGenFold_cons, children]
    · rw [ih_nq, List.map_append, hbp_fst, List.append_assoc]
      simp [birthGenFold_cons, children, hocc1]

private lemma birthFrontierList_nil_persist {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) (ω₁ : G.edgeSet → Bool) (x : V) {n : ℕ}
    (hn : birthFrontierList r G ω₁ x n = []) (k : ℕ) :
    birthFrontierList r G ω₁ x (n + k) = [] := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    rw [Nat.add_succ, birthFrontierList_succ, ih, birthGenFold_nil]

private lemma exists_exploreTrace_at_gen {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) [G.LocallyFinite] (D : ℕ) (hreg : G.IsRegularOfDegree D) (x : V)
    (ω : CoupledSpace G) (n : ℕ) :
    birthFrontierList r G ω.1 x n = [] ∨
      ∃ t : ℕ,
        (exploreTrace r G D x ω t).gen = n ∧
        (exploreTrace r G D x ω t).occ = birthOccupied r G ω.1 x n ∧
        (exploreTrace r G D x ω t).curQueue.map Prod.fst = birthFrontierList r G ω.1 x n ∧
        (exploreTrace r G D x ω t).nextQueue = [] ∧
        ∀ p ∈ (exploreTrace r G D x ω t).curQueue,
          ulamHarrisAlive (coupledTree r G D x ω) p.2 = true := by
  induction n with
  | zero =>
    refine Or.inr ⟨0, ?_⟩
    simp [exploreTrace, initExploreState, birthOccupied_zero, birthFrontierList_zero]
  | succ n ih =>
    rcases ih with hn_nil | ⟨t, hgen, hocc, hcq_map, hnq, halive⟩
    · exact Or.inl (birthFrontierList_nil_persist r G ω.1 x hn_nil 1)
    · have hfold := exploreTrace_fold_queue r G D hreg x ω (exploreTrace r G D x ω t).curQueue
        t [] n rfl hnq hgen halive (by simp)
      set t' := t + (exploreTrace r G D x ω t).curQueue.length
      rcases hfold with ⟨hocc', hcq', hnq_map, hgen', halive'⟩
      have hocc_succ : (exploreTrace r G D x ω t').occ = birthOccupied r G ω.1 x (n + 1) := by
        rw [hocc', hocc, hcq_map, birthOccupied_succ]
      have hfl_succ : (exploreTrace r G D x ω t').nextQueue.map Prod.fst =
          birthFrontierList r G ω.1 x (n + 1) := by
        simpa [hocc, hcq_map, birthFrontierList_succ] using hnq_map
      rcases hnq' : (exploreTrace r G D x ω t').nextQueue with _ | ⟨hd, tl⟩
      · refine Or.inl ?_
        rw [← hfl_succ, hnq', List.map_nil]
      · refine Or.inr ⟨t' + 1, ?_⟩
        have hstep : exploreTrace r G D x ω (t' + 1) =
            { occ := (exploreTrace r G D x ω t').occ
              curQueue := hd :: tl
              nextQueue := []
              gen := (exploreTrace r G D x ω t').gen + 1
              lastCount := 0 } := by
          simp [exploreTrace, stepExploreState, hcq', hnq']
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hstep, hgen']
        · rw [hstep, hocc_succ]
        · rw [hstep, ← hfl_succ, hnq']
        · rw [hstep]
        · rw [hstep]
          intro p hp
          exact halive' p (by simpa [hnq'] using hp)

/-- Deterministic pathwise domination of the birth process generation counts by the coupled
branching process generation sizes: for every `n : ℕ` and `ω : CoupledSpace G`,
`birthGenCount r G ω.1 x n ≤ branchingGen (coupledTree r G D x ω) n`. -/
theorem birthGenCount_le_branchingGen {V : Type*} [Fintype V] (r : LinearOrder V)
    (G : SimpleGraph V) [G.LocallyFinite] (D : ℕ) (hreg : G.IsRegularOfDegree D) (x : V)
    (n : ℕ) (ω : CoupledSpace G) :
    birthGenCount r G ω.1 x n ≤ branchingGen (coupledTree r G D x ω) n := by
  classical
  rcases exists_exploreTrace_at_gen r G D hreg x ω n with hn_nil |
    ⟨t, hgen, _, hcq_map, hnq, halive⟩
  · rw [birthGenCount_def, hn_nil, List.length_nil]
    exact Nat.zero_le _
  · set τ := coupledTree r G D x ω
    set us := (exploreTrace r G D x ω t).curQueue.map Prod.snd
    have hus_nodup : us.Nodup := by
      have h := (exploreTrace_valid r G D x ω t).nodup_word
      simpa [us, hnq] using h
    have hsub : us.toFinset ⊆ ProbabilityTheory.ulamHarrisGenFinset τ n := by
      intro u hu
      rw [List.mem_toFinset, List.mem_map] at hu
      rcases hu with ⟨p, hp, rfl⟩
      rw [ProbabilityTheory.mem_ulamHarrisGenFinset]
      refine ⟨?_, halive p hp⟩
      rw [← hgen]
      exact (exploreTrace_valid r G D x ω t).cur_len p hp
    rw [birthGenCount_def, ← hcq_map, List.length_map, ← List.length_map Prod.snd,
      ← List.toFinset_card_of_nodup hus_nodup, branchingGen_def,
      ProbabilityTheory.ulamHarrisGenSize_apply]
    exact Finset.card_le_card hsub

end PathwiseDomination

end Papers.arxiv_2111_01982

