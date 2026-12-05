module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jackson Morris, Fang Song, "Simple vertex
   coloring algorithms", arXiv:2102.07089, https://arxiv.org/abs/2102.07089. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07089.Defs

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Greedy `(Δ + 1)`-Coloring and Binary Search for `Δ` (`arXiv:2102.07089` §2, §3.1)

This module bridges finite `Cslib.OracleComp (graphOracleSpec n)` programs to `QueryStrategy`
and formalizes two deterministic neighbor-query subroutines from Morris–Song (`arXiv:2102.07089`):

1. Binary search for vertex degrees and the maximum degree `Δ = G.maxDegree` in
   `≤ n * (Nat.log 2 n + 1)` neighbor queries (§3.1, proof of Theorem 2).
2. The classical greedy `(Δ + 1)`-coloring algorithm using only neighbor queries (§2, §3.1),
   making `∑ v, G.degree v ≤ n * Δ` queries when vertex degrees are available (and at most
   `n * (Nat.log 2 n + 1) + n * Δ` queries without prior degree information).

## Main definitions

* `Papers.arxiv_2102_07089.strategyOfOracleComp`: lifts a finite `Cslib.OracleComp` to a
  `QueryStrategy`.
* `Papers.arxiv_2102_07089.findDegreesComp` and `Papers.arxiv_2102_07089.findMaxDegreeComp`:
  binary-search computation of all vertex degrees and `G.maxDegree`.
* `Papers.arxiv_2102_07089.greedyColorWithDegsComp` and
  `Papers.arxiv_2102_07089.greedyColorComp`: greedy neighbor-query coloring algorithms.

## Main results

* `Papers.arxiv_2102_07089.evalOfOracleComp_findMaxDegreeComp` and
  `Papers.arxiv_2102_07089.costOfOracleComp_findMaxDegreeComp_le`.
* `Papers.arxiv_2102_07089.isValidColoring_greedyColorWithDegsComp` and
  `Papers.arxiv_2102_07089.costOfOracleComp_greedyColorWithDegsComp_le`.
-/

public section

namespace Papers.arxiv_2102_07089

open Finset

/-! ### Bridging `Cslib.OracleComp (graphOracleSpec n)` to `QueryStrategy` -/

/-- Deterministic evaluation of a finite `Cslib.OracleComp (graphOracleSpec n) α` against `O`. -/
noncomputable def evalOfOracleComp {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (O : GraphOracle G) : Cslib.OracleComp (graphOracleSpec n) α → α
  | .pure a => a
  | .liftBind q cont => evalOfOracleComp O (cont (O.answer q))

/-- Exact number of oracle queries made by a finite `Cslib.OracleComp` against `O`. -/
noncomputable def costOfOracleComp {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (O : GraphOracle G) : Cslib.OracleComp (graphOracleSpec n) α → ℕ
  | .pure _ => 0
  | .liftBind q cont => 1 + costOfOracleComp O (cont (O.answer q))

@[simp]
theorem evalOfOracleComp_pure {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (O : GraphOracle G) (a : α) :
    evalOfOracleComp O (pure a : Cslib.OracleComp (graphOracleSpec n) α) = a := by
  unfold evalOfOracleComp; rfl

@[simp]
theorem costOfOracleComp_pure {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (O : GraphOracle G) (a : α) :
    costOfOracleComp O (pure a : Cslib.OracleComp (graphOracleSpec n) α) = 0 := by
  unfold costOfOracleComp; rfl

/-- Step equation for `evalOfOracleComp` on `PFunctor.FreeM.liftBind`. -/
theorem evalOfOracleComp_liftBind {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (O : GraphOracle G) (q : GraphQuery n)
    (cont : (graphOracleSpec n) q → Cslib.OracleComp (graphOracleSpec n) α) :
    evalOfOracleComp O (.liftBind q cont) = evalOfOracleComp O (cont (O.answer q)) := by
  rfl

/-- Step equation for `costOfOracleComp` on `PFunctor.FreeM.liftBind`. -/
theorem costOfOracleComp_liftBind {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (O : GraphOracle G) (q : GraphQuery n)
    (cont : (graphOracleSpec n) q → Cslib.OracleComp (graphOracleSpec n) α) :
    costOfOracleComp O (.liftBind q cont) = 1 + costOfOracleComp O (cont (O.answer q)) := by
  rfl

@[simp]
theorem evalOfOracleComp_query {n : ℕ} {G : SimpleGraph (Fin n)}
    (O : GraphOracle G) (q : GraphQuery n) :
    evalOfOracleComp O (Cslib.OracleComp.query (spec := graphOracleSpec n) q) = O.answer q := by
  unfold evalOfOracleComp Cslib.OracleComp.query PFunctor.FreeM.lift
  rfl

@[simp]
theorem costOfOracleComp_query {n : ℕ} {G : SimpleGraph (Fin n)}
    (O : GraphOracle G) (q : GraphQuery n) :
    costOfOracleComp O (Cslib.OracleComp.query (spec := graphOracleSpec n) q) = 1 := by
  unfold costOfOracleComp Cslib.OracleComp.query PFunctor.FreeM.lift
  rfl

@[simp]
theorem evalOfOracleComp_bind {n : ℕ} {α β : Type} {G : SimpleGraph (Fin n)}
    (O : GraphOracle G) (p : Cslib.OracleComp (graphOracleSpec n) α)
    (f : α → Cslib.OracleComp (graphOracleSpec n) β) :
    evalOfOracleComp O (p >>= f) = evalOfOracleComp O (f (evalOfOracleComp O p)) := by
  induction p with
  | pure a => rfl
  | liftBind q cont ih => exact ih (O.answer q)

@[simp]
theorem costOfOracleComp_bind {n : ℕ} {α β : Type} {G : SimpleGraph (Fin n)}
    (O : GraphOracle G) (p : Cslib.OracleComp (graphOracleSpec n) α)
    (f : α → Cslib.OracleComp (graphOracleSpec n) β) :
    costOfOracleComp O (p >>= f) =
      costOfOracleComp O p + costOfOracleComp O (f (evalOfOracleComp O p)) := by
  induction p with
  | pure a => simp [costOfOracleComp]
  | liftBind q cont ih =>
    change 1 + costOfOracleComp O (cont (O.answer q) >>= f) =
      (1 + costOfOracleComp O (cont (O.answer q))) +
        costOfOracleComp O (f (evalOfOracleComp O (cont (O.answer q))))
    rw [ih (O.answer q), Nat.add_assoc]

@[simp]
theorem evalOfOracleComp_map {n : ℕ} {α β : Type} {G : SimpleGraph (Fin n)}
    (O : GraphOracle G) (f : α → β) (p : Cslib.OracleComp (graphOracleSpec n) α) :
    evalOfOracleComp O (f <$> p) = f (evalOfOracleComp O p) := by
  rw [map_eq_pure_bind, evalOfOracleComp_bind, evalOfOracleComp_pure]

@[simp]
theorem costOfOracleComp_map {n : ℕ} {α β : Type} {G : SimpleGraph (Fin n)}
    (O : GraphOracle G) (f : α → β) (p : Cslib.OracleComp (graphOracleSpec n) α) :
    costOfOracleComp O (f <$> p) = costOfOracleComp O p := by
  rw [map_eq_pure_bind, costOfOracleComp_bind, costOfOracleComp_pure, add_zero]

/-- Lift a finite `Cslib.OracleComp (graphOracleSpec n) α` into an adaptive `QueryStrategy`. -/
def strategyOfOracleComp {n : ℕ} {α : Type*}
    (p : Cslib.OracleComp (graphOracleSpec n) α) : QueryStrategy n α :=
  fun h => match p, h with
    | .pure a, _ => .inl a
    | .liftBind q _, [] => .inr q
    | .liftBind q cont, ⟨q', ans⟩ :: rest =>
        if hq : q' = q then
          strategyOfOracleComp (cont (hq ▸ ans)) rest
        else .inr q

private theorem strategyOfOracleComp_liftBind_nil {n : ℕ} {α : Type*}
    (q : GraphQuery n) (cont : graphOracleSpec n q → Cslib.OracleComp (graphOracleSpec n) α) :
    strategyOfOracleComp (.liftBind q cont) [] = .inr q := by
  rw [strategyOfOracleComp]

private theorem strategyOfOracleComp_liftBind_cons {n : ℕ} {α : Type*}
    (q : GraphQuery n) (cont : graphOracleSpec n q → Cslib.OracleComp (graphOracleSpec n) α)
    (ans : graphOracleSpec n q) (rest : QueryHistory n) :
    strategyOfOracleComp (.liftBind q cont) (⟨q, ans⟩ :: rest) =
      strategyOfOracleComp (cont ans) rest := by
  rw [strategyOfOracleComp]
  simp

private theorem runStepsFrom_strategyOfOracleComp_aux {n : ℕ} {α : Type*}
    {G : SimpleGraph (Fin n)} (O : GraphOracle G) :
    ∀ (p : Cslib.OracleComp (graphOracleSpec n) α) (prefixHist : QueryHistory n)
      (S : QueryStrategy n α),
      (∀ suffix, S (prefixHist ++ suffix) = strategyOfOracleComp p suffix) →
      runStepsFrom S O (costOfOracleComp O p) prefixHist =
        some (evalOfOracleComp O p, prefixHist.length + costOfOracleComp O p)
  | .pure a, prefixHist, S, hS => by
    have h0 : S prefixHist = .inl a := by
      have h := hS []
      rw [List.append_nil] at h
      exact h
    rw [show costOfOracleComp O (.pure a) = 0 from rfl,
      show evalOfOracleComp O (.pure a) = a from rfl, add_zero]
    exact runStepsFrom_of_inl S O 0 prefixHist h0
  | .liftBind q cont, prefixHist, S, hS => by
    have h0 : S prefixHist = .inr q := by
      have h := hS []
      rw [List.append_nil, strategyOfOracleComp_liftBind_nil] at h
      exact h
    let step : (q : GraphQuery n) × graphOracleSpec n q := ⟨q, O.answer q⟩
    have hcost : costOfOracleComp O (.liftBind q cont) =
        costOfOracleComp O (cont (O.answer q)) + 1 := by
      change 1 + costOfOracleComp O (cont (O.answer q)) = _
      omega
    rw [hcost, runStepsFrom_succ_of_inr S O _ prefixHist h0]
    have hS' : ∀ suffix, S ((prefixHist ++ [step]) ++ suffix) =
        strategyOfOracleComp (cont (O.answer q)) suffix := by
      intro suffix
      rw [List.append_assoc, List.singleton_append, hS]
      exact strategyOfOracleComp_liftBind_cons q cont (O.answer q) suffix
    have ih := runStepsFrom_strategyOfOracleComp_aux O (cont (O.answer q))
      (prefixHist ++ [step]) S hS'
    rw [ih]
    have hlen : (prefixHist ++ [step]).length + costOfOracleComp O (cont (O.answer q)) =
        prefixHist.length + (costOfOracleComp O (cont (O.answer q)) + 1) := by
      simp only [List.length_append, List.length_singleton]
      omega
    exact congrArg some (Prod.ext rfl hlen)

/-- Executing `strategyOfOracleComp p` against `O` halts in exactly `costOfOracleComp O p`
queries with output `evalOfOracleComp O p`. -/
theorem runSteps_strategyOfOracleComp {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (O : GraphOracle G) (p : Cslib.OracleComp (graphOracleSpec n) α) :
    runSteps (strategyOfOracleComp p) O (costOfOracleComp O p) =
      some (evalOfOracleComp O p, costOfOracleComp O p) := by
  rw [runSteps_eq_runStepsFrom]
  simpa using
    runStepsFrom_strategyOfOracleComp_aux O p [] (strategyOfOracleComp p) (fun _ => rfl)

/-- Deterministic lift of a finite `Cslib.OracleComp` to a `RandomizedQueryAlg` on `Unit`. -/
noncomputable def detRandomizedAlg {n : ℕ} {α : Type*}
    (p : Cslib.OracleComp (graphOracleSpec n) α) : RandomizedQueryAlg Unit n α where
  μ := MeasureTheory.Measure.dirac ()
  isProb := inferInstance
  strat := fun _ => strategyOfOracleComp p
  measurable_runSteps := fun _ _ _ => MeasurableSet.of_discrete

/-! ### Binary Search for Vertex Degrees and `Δ = G.maxDegree` -/

/-- Binary-search loop over `[lo, lo + w]` (`lo + w ≤ n`) returning the degree of `v`. -/
def binarySearchDegreeAux {n : ℕ} (v : Fin n) :
    (steps lo w : ℕ) → (lo + w ≤ n) → Cslib.OracleComp (graphOracleSpec n) ℕ
  | 0, lo, _, _ => pure lo
  | steps + 1, lo, w, hle =>
    if hw : w = 0 then
      pure lo
    else
      let mid : ℕ := lo + w / 2
      have hmid : mid < n := by omega
      do
        let ans ← Cslib.OracleComp.query (spec := graphOracleSpec n) (.neighbor v ⟨mid, hmid⟩)
        if ans.isSome then
          binarySearchDegreeAux v steps (mid + 1) (lo + w - (mid + 1)) (by omega)
        else
          binarySearchDegreeAux v steps lo (w / 2) (by omega)

/-- Binary search for `G.degree v` using at most `Nat.log 2 n + 1` neighbor queries. -/
def binarySearchDegreeComp {n : ℕ} (v : Fin n) : Cslib.OracleComp (graphOracleSpec n) ℕ :=
  binarySearchDegreeAux v (Nat.log 2 n + 1) 0 n (by omega)

private theorem binarySearchDegreeAux_spec {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (O : GraphOracle G) (v : Fin n) :
    ∀ (steps lo w : ℕ) (hle : lo + w ≤ n),
      w < 2 ^ steps → lo ≤ G.degree v → G.degree v ≤ lo + w →
      evalOfOracleComp O (binarySearchDegreeAux v steps lo w hle) = G.degree v ∧
      costOfOracleComp O (binarySearchDegreeAux v steps lo w hle) ≤ steps
  | 0, lo, w, hle, hpow, hlo, hhi => by
    have hw : w = 0 := by simp at hpow; omega
    subst hw
    simp [binarySearchDegreeAux]
    omega
  | steps + 1, lo, w, hle, hpow, hlo, hhi => by
    by_cases hw : w = 0
    · subst hw
      simp only [binarySearchDegreeAux, ↓reduceDIte, evalOfOracleComp_pure, costOfOracleComp_pure]
      exact ⟨by omega, Nat.zero_le _⟩
    · simp only [binarySearchDegreeAux, hw, ↓reduceDIte, evalOfOracleComp_bind,
        evalOfOracleComp_query, costOfOracleComp_bind, costOfOracleComp_query]
      let mid : ℕ := lo + w / 2
      have hmid_lt : mid < n := by omega
      have hpow' : w / 2 < 2 ^ steps := by
        rw [pow_succ] at hpow
        omega
      cases hsome : (O.answer (.neighbor v ⟨mid, hmid_lt⟩)).isSome with
      | true =>
        simp only [↓reduceIte]
        have hlt : mid < G.degree v := by
          rw [GraphOracle.answer_neighbor, O.adjList.isSome_iff_lt_degree] at hsome
          exact hsome
        have hw' : lo + w - (lo + w / 2 + 1) < 2 ^ steps := by omega
        obtain ⟨heval, hcost⟩ :=
          binarySearchDegreeAux_spec O v steps (lo + w / 2 + 1) (lo + w - (lo + w / 2 + 1))
            (by omega) hw' (by omega) (by omega)
        exact ⟨heval, by omega⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hge : G.degree v ≤ mid := by
          have hnot : ¬ (O.adjList.nbr v ⟨mid, hmid_lt⟩).isSome = true := by
            rw [← GraphOracle.answer_neighbor, hsome]
            decide
          rw [O.adjList.isSome_iff_lt_degree] at hnot
          exact Nat.le_of_not_lt hnot
        obtain ⟨heval, hcost⟩ :=
          binarySearchDegreeAux_spec O v steps lo (w / 2) (by omega) hpow' hlo hge
        exact ⟨heval, by omega⟩

/-- `binarySearchDegreeComp v` returns `G.degree v` exactly. -/
theorem evalOfOracleComp_binarySearchDegreeComp {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (O : GraphOracle G) (v : Fin n) :
    evalOfOracleComp O (binarySearchDegreeComp v) = G.degree v := by
  have hpow : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hdeg : G.degree v ≤ n := by
    have hlt := G.degree_lt_card_verts v
    rw [Fintype.card_fin] at hlt
    omega
  exact (binarySearchDegreeAux_spec O v (Nat.log 2 n + 1) 0 n (by omega) hpow
    (Nat.zero_le _) (by simpa using hdeg)).1

/-- `binarySearchDegreeComp v` makes at most `Nat.log 2 n + 1` neighbor queries. -/
theorem costOfOracleComp_binarySearchDegreeComp_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (O : GraphOracle G) (v : Fin n) :
    costOfOracleComp O (binarySearchDegreeComp v) ≤ Nat.log 2 n + 1 := by
  classical
  have hpow : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hdeg : G.degree v ≤ n := by
    have hlt := G.degree_lt_card_verts v
    rw [Fintype.card_fin] at hlt
    omega
  exact (binarySearchDegreeAux_spec O v (Nat.log 2 n + 1) 0 n (by omega) hpow
    (Nat.zero_le _) (by simpa using hdeg)).2

/-- Sequentially compute the degrees of vertices `0, …, k - 1`. -/
def findDegreesAux (n : ℕ) : (k : ℕ) → Cslib.OracleComp (graphOracleSpec n) (Fin n → ℕ)
  | 0 => pure (fun _ => 0)
  | k + 1 =>
    if hk : k < n then do
      let f ← findDegreesAux n k
      let d ← binarySearchDegreeComp (⟨k, hk⟩ : Fin n)
      pure (Function.update f ⟨k, hk⟩ d)
    else
      findDegreesAux n k

/-- Compute all vertex degrees `v ↦ G.degree v` via binary search on neighbor queries. -/
def findDegreesComp (n : ℕ) : Cslib.OracleComp (graphOracleSpec n) (Fin n → ℕ) :=
  findDegreesAux n n

/-- Compute `G.maxDegree` by finding all vertex degrees and taking their maximum (§3.1). -/
def findMaxDegreeComp (n : ℕ) : Cslib.OracleComp (graphOracleSpec n) ℕ := do
  let degs ← findDegreesComp n
  pure (Finset.univ.sup degs)

private theorem findDegreesAux_spec {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (O : GraphOracle G) :
    ∀ (k : ℕ), k ≤ n →
      (∀ v : Fin n, v.val < k → evalOfOracleComp O (findDegreesAux n k) v = G.degree v) ∧
      costOfOracleComp O (findDegreesAux n k) ≤ k * (Nat.log 2 n + 1)
  | 0, _ => ⟨fun _ hv => by omega, by simp [findDegreesAux]⟩
  | k + 1, hk => by
    have hlt : k < n := by omega
    obtain ⟨heval, hcost⟩ := findDegreesAux_spec O k (by omega)
    have hd := evalOfOracleComp_binarySearchDegreeComp O (⟨k, hlt⟩ : Fin n)
    have hcd := costOfOracleComp_binarySearchDegreeComp_le O (⟨k, hlt⟩ : Fin n)
    constructor
    · intro v hv
      simp only [findDegreesAux, hlt, ↓reduceDIte, evalOfOracleComp_bind, evalOfOracleComp_pure]
      by_cases hvk : v = ⟨k, hlt⟩
      · rw [hvk, Function.update_self]
        exact hd
      · rw [Function.update_of_ne hvk]
        exact heval v (by
          have : v.val ≠ k := fun h => hvk (Fin.ext h)
          omega)
    · simp only [findDegreesAux, hlt, ↓reduceDIte, costOfOracleComp_bind, costOfOracleComp_pure,
        add_zero]
      calc costOfOracleComp O (findDegreesAux n k) +
            costOfOracleComp O (binarySearchDegreeComp ⟨k, hlt⟩)
          ≤ k * (Nat.log 2 n + 1) + (Nat.log 2 n + 1) := Nat.add_le_add hcost hcd
        _ = (k + 1) * (Nat.log 2 n + 1) := by ring

/-- `findDegreesComp n` returns `fun v => G.degree v` exactly. -/
theorem evalOfOracleComp_findDegreesComp {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (O : GraphOracle G) :
    evalOfOracleComp O (findDegreesComp n) = fun v => G.degree v := by
  funext v
  exact (findDegreesAux_spec O n le_rfl).1 v v.isLt

/-- `findDegreesComp n` makes at most `n * (Nat.log 2 n + 1)` neighbor queries. -/
theorem costOfOracleComp_findDegreesComp_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (O : GraphOracle G) :
    costOfOracleComp O (findDegreesComp n) ≤ n * (Nat.log 2 n + 1) := by
  classical
  exact (findDegreesAux_spec O n le_rfl).2

/-- `findMaxDegreeComp n` returns `G.maxDegree` exactly. -/
theorem evalOfOracleComp_findMaxDegreeComp {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (O : GraphOracle G) :
    evalOfOracleComp O (findMaxDegreeComp n) = G.maxDegree := by
  simp only [findMaxDegreeComp, evalOfOracleComp_bind, evalOfOracleComp_pure,
    evalOfOracleComp_findDegreesComp]
  refine le_antisymm ?_ ?_
  · exact Finset.sup_le fun v _ => G.degree_le_maxDegree v
  · exact G.maxDegree_le_of_forall_degree_le _ fun v =>
      Finset.le_sup (f := fun w => G.degree w) (Finset.mem_univ v)

/-- `findMaxDegreeComp n` makes at most `n * (Nat.log 2 n + 1)` neighbor queries. -/
theorem costOfOracleComp_findMaxDegreeComp_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (O : GraphOracle G) :
    costOfOracleComp O (findMaxDegreeComp n) ≤ n * (Nat.log 2 n + 1) := by
  simp only [findMaxDegreeComp, costOfOracleComp_bind, costOfOracleComp_pure, add_zero]
  exact costOfOracleComp_findDegreesComp_le O

/-! ### Greedy `(Δ + 1)`-Coloring via Neighbor Queries (§2) -/

/-- Pick a color in `Fin L` not belonging to `used`, defaulting to `0` if `used = univ`
(which never happens when `used.card < L`). -/
def pickFreeColor {L : ℕ} (hL : 0 < L) (used : Finset (Fin L)) : Fin L :=
  if h : (Finset.univ \ used).Nonempty then
    (Finset.univ \ used).min' h
  else
    ⟨0, hL⟩

/-- Whenever `used.card < L`, `pickFreeColor` returns a color outside `used`. -/
theorem pickFreeColor_not_mem {L : ℕ} (hL : 0 < L) {used : Finset (Fin L)}
    (hcard : used.card < L) : pickFreeColor hL used ∉ used := by
  have hne : (Finset.univ \ used).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin L)) ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  simp only [pickFreeColor, hne, ↓reduceDIte]
  exact (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).2

/-- Query the first `d` neighbors of vertex `v` (`d ≤ n`) and collect the colors already
assigned to them by `col`. -/
def collectNeighborColors {n L : ℕ} (v : Fin n) (col : Fin n → Option (Fin L)) :
    ℕ → Cslib.OracleComp (graphOracleSpec n) (Finset (Fin L))
  | 0 => pure ∅
  | d + 1 =>
    if hd : d < n then do
      let used ← collectNeighborColors v col d
      let ans ← Cslib.OracleComp.query (spec := graphOracleSpec n) (.neighbor v ⟨d, hd⟩)
      match ans with
      | none => pure used
      | some u =>
        match col u with
        | none => pure used
        | some c => pure (insert c used)
    else
      collectNeighborColors v col d

private theorem collectNeighborColors_spec {n L : ℕ} {G : SimpleGraph (Fin n)}
    (O : GraphOracle G) (v : Fin n) (col : Fin n → Option (Fin L)) :
    ∀ (d : ℕ), d ≤ n →
      (∀ c ∈ evalOfOracleComp O (collectNeighborColors v col d),
        ∃ j : Fin n, j.val < d ∧ ∃ u, O.adjList.nbr v j = some u ∧ col u = some c) ∧
      (∀ (j : Fin n), j.val < d → ∀ u c, O.adjList.nbr v j = some u → col u = some c →
        c ∈ evalOfOracleComp O (collectNeighborColors v col d)) ∧
      (evalOfOracleComp O (collectNeighborColors v col d)).card ≤ d ∧
      costOfOracleComp O (collectNeighborColors v col d) = d
  | 0, _ => by
    refine ⟨fun _ hc => by simp [collectNeighborColors] at hc,
      fun _ hj => by omega, by simp [collectNeighborColors], by simp [collectNeighborColors]⟩
  | d + 1, hd => by
    have hlt : d < n := by omega
    obtain ⟨hmem_only, hmem_all, hcard, hcost⟩ :=
      collectNeighborColors_spec O v col d (by omega)
    simp only [collectNeighborColors, hlt, ↓reduceDIte, evalOfOracleComp_bind,
      evalOfOracleComp_query, GraphOracle.answer_neighbor, costOfOracleComp_bind,
      costOfOracleComp_query]
    cases hnbr : O.adjList.nbr v ⟨d, hlt⟩ with
    | none =>
      simp only [evalOfOracleComp_pure, costOfOracleComp_pure, add_zero]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro c hc
        obtain ⟨j, hj, u, hu, hcu⟩ := hmem_only c hc
        exact ⟨j, by omega, u, hu, hcu⟩
      · intro j hj u c hu hcu
        by_cases hjd : j.val = d
        · have hj_eq : j = ⟨d, hlt⟩ := Fin.ext hjd
          rw [hj_eq, hnbr] at hu
          cases hu
        · exact hmem_all j (by omega) u c hu hcu
      · exact hcard.trans (Nat.le_succ d)
      · exact congrArg (· + 1) hcost
    | some u₀ =>
      cases hcu₀ : col u₀ with
      | none =>
        simp only [hcu₀, evalOfOracleComp_pure, costOfOracleComp_pure, add_zero]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro c hc
          obtain ⟨j, hj, u, hu, hcu⟩ := hmem_only c hc
          exact ⟨j, by omega, u, hu, hcu⟩
        · intro j hj u c hu hcu
          by_cases hjd : j.val = d
          · have hj_eq : j = ⟨d, hlt⟩ := Fin.ext hjd
            rw [hj_eq, hnbr] at hu
            cases Option.some.inj hu
            rw [hcu₀] at hcu
            cases hcu
          · exact hmem_all j (by omega) u c hu hcu
        · exact hcard.trans (Nat.le_succ d)
        · exact congrArg (· + 1) hcost
      | some c₀ =>
        simp only [hcu₀, evalOfOracleComp_pure, costOfOracleComp_pure, add_zero]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro c hc
          rw [mem_insert] at hc
          rcases hc with rfl | hc'
          · exact ⟨⟨d, hlt⟩, Nat.lt_succ_self d, u₀, hnbr, hcu₀⟩
          · obtain ⟨j, hj, u, hu, hcu⟩ := hmem_only c hc'
            exact ⟨j, by omega, u, hu, hcu⟩
        · intro j hj u c hu hcu
          rw [mem_insert]
          by_cases hjd : j.val = d
          · have hj_eq : j = ⟨d, hlt⟩ := Fin.ext hjd
            rw [hj_eq, hnbr] at hu
            cases Option.some.inj hu
            rw [hcu₀] at hcu
            exact Or.inl (Option.some.inj hcu).symm
          · exact Or.inr (hmem_all j (by omega) u c hu hcu)
        · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hcard 1)
        · exact congrArg (· + 1) hcost

/-- Greedy partial coloring of vertices `0, …, k - 1` using known vertex degrees `degs`
(clamped to `n`). -/
def greedyColorWithDegsAux {n L : ℕ} (hL : 0 < L) (degs : Fin n → ℕ) :
    ℕ → Cslib.OracleComp (graphOracleSpec n) (Fin n → Option (Fin L))
  | 0 => pure (fun _ => none)
  | k + 1 =>
    if hk : k < n then do
      let col ← greedyColorWithDegsAux hL degs k
      let v : Fin n := ⟨k, hk⟩
      let used ← collectNeighborColors v col (min (degs v) n)
      let c := pickFreeColor hL used
      pure (Function.update col v (some c))
    else
      greedyColorWithDegsAux hL degs k

/-- Greedy `L`-coloring algorithm using known vertex degrees `degs` and neighbor queries (§2):
for each vertex `v`, inspects its `degs v` neighbors and picks the least unused color in `Fin L`. -/
def greedyColorWithDegsComp {n L : ℕ} (hL : 0 < L) (degs : Fin n → ℕ) :
    Cslib.OracleComp (graphOracleSpec n) (Fin n → Fin L) := do
  let col ← greedyColorWithDegsAux hL degs n
  pure (fun v => (col v).getD ⟨0, hL⟩)

private theorem greedyColorWithDegsAux_spec {n L : ℕ} (hL : 0 < L) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (O : GraphOracle G) (hΔ : G.maxDegree < L) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (∀ v : Fin n, v.val < k → (evalOfOracleComp O
        (greedyColorWithDegsAux hL (fun w => G.degree w) k) v).isSome) ∧
      (∀ v : Fin n, k ≤ v.val → evalOfOracleComp O
        (greedyColorWithDegsAux hL (fun w => G.degree w) k) v = none) ∧
      (∀ u v : Fin n, G.Adj u v → ∀ cu cv,
        evalOfOracleComp O (greedyColorWithDegsAux hL (fun w => G.degree w) k) u = some cu →
        evalOfOracleComp O (greedyColorWithDegsAux hL (fun w => G.degree w) k) v = some cv →
        cu ≠ cv) ∧
      costOfOracleComp O (greedyColorWithDegsAux hL (fun w => G.degree w) k) =
        ∑ i : Fin k, G.degree ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
  | 0, _ => by
    refine ⟨fun _ hv => by omega, fun _ _ => rfl,
      fun _ _ _ _ _ hu => by simp [greedyColorWithDegsAux] at hu,
      by simp [greedyColorWithDegsAux]⟩
  | k + 1, hk => by
    have hlt : k < n := by omega
    obtain ⟨hsome, hnone, hvalid, hcost⟩ := greedyColorWithDegsAux_spec hL O hΔ k (by omega)
    let v : Fin n := ⟨k, hlt⟩
    have hdv_le : G.degree v ≤ n := by
      have hltv := G.degree_lt_card_verts v
      rw [Fintype.card_fin] at hltv
      omega
    have hmin : min (G.degree v) n = G.degree v := Nat.min_eq_left hdv_le
    set col := evalOfOracleComp O (greedyColorWithDegsAux hL (fun w => G.degree w) k)
    obtain ⟨_, hmem_all, hcard, hccost⟩ :=
      collectNeighborColors_spec O v col (min (G.degree v) n) (Nat.min_le_right _ _)
    set used := evalOfOracleComp O
      (collectNeighborColors v col (min (G.degree v) n))
    have hdv_lt_L : G.degree v < L := lt_of_le_of_lt (G.degree_le_maxDegree v) hΔ
    have hcard_lt : used.card < L := lt_of_le_of_lt (hmin ▸ hcard) hdv_lt_L
    have hnotmem : pickFreeColor hL used ∉ used := pickFreeColor_not_mem hL hcard_lt
    simp only [greedyColorWithDegsAux, hlt, ↓reduceDIte, evalOfOracleComp_bind,
      evalOfOracleComp_pure, costOfOracleComp_bind, costOfOracleComp_pure, add_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w hw
      by_cases hwv : w = v
      · rw [hwv, Function.update_self]; rfl
      · rw [Function.update_of_ne hwv]
        exact hsome w (by
          have : w.val ≠ k := fun h => hwv (Fin.ext h)
          omega)
    · intro w hw
      have hwv : w ≠ v := fun h => by
        have : w.val = k := congrArg Fin.val h
        omega
      rw [Function.update_of_ne hwv]
      exact hnone w (by omega)
    · intro u w hadj cu cw hu hw
      by_cases huv : u = v
      · have hwv : w ≠ v := huv ▸ hadj.ne'
        rw [huv, Function.update_self] at hu
        rw [Function.update_of_ne hwv] at hw
        cases Option.some.inj hu
        obtain ⟨j, hj⟩ := (O.adjList.mem_iff_adj v w).mpr (huv ▸ hadj)
        have hj_lt : j.val < G.degree v :=
          (O.adjList.isSome_iff_lt_degree v j).mp (by simp [hj])
        have hc_mem : cw ∈ used := hmem_all j (hmin.symm ▸ hj_lt) w cw hj hw
        intro heq
        exact hnotmem (heq ▸ hc_mem)
      · by_cases hwv : w = v
        · rw [Function.update_of_ne huv] at hu
          rw [hwv, Function.update_self] at hw
          cases Option.some.inj hw
          obtain ⟨j, hj⟩ := (O.adjList.mem_iff_adj v u).mpr (hwv ▸ hadj.symm)
          have hj_lt : j.val < G.degree v :=
            (O.adjList.isSome_iff_lt_degree v j).mp (by simp [hj])
          have hc_mem : cu ∈ used := hmem_all j (hmin.symm ▸ hj_lt) u cu hj hu
          intro heq
          exact hnotmem (heq.symm ▸ hc_mem)
        · rw [Function.update_of_ne huv] at hu
          rw [Function.update_of_ne hwv] at hw
          exact hvalid u w hadj cu cw hu hw
    · rw [hcost, hccost, hmin, Fin.sum_univ_castSucc]
      rfl

/-- `greedyColorWithDegsComp` always produces a valid `L`-coloring whenever `G.maxDegree < L`. -/
theorem isValidColoring_greedyColorWithDegsComp {n L : ℕ} (hL : 0 < L)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (O : GraphOracle G)
    (hΔ : G.maxDegree < L) :
    IsValidColoring G (evalOfOracleComp O (greedyColorWithDegsComp hL (fun w => G.degree w))) := by
  obtain ⟨hsome, _, hvalid, _⟩ := greedyColorWithDegsAux_spec hL O hΔ n le_rfl
  rw [isValidColoring_iff]
  intro u v huv
  simp only [greedyColorWithDegsComp, evalOfOracleComp_bind, evalOfOracleComp_pure]
  obtain ⟨cu, hcu⟩ := Option.isSome_iff_exists.mp (hsome u u.isLt)
  obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp (hsome v v.isLt)
  simpa [hcu, hcv] using hvalid u v huv cu cv hcu hcv

/-- `greedyColorWithDegsComp` makes exactly `∑ v, G.degree v` neighbor queries, which is at
most `n * G.maxDegree`. -/
theorem costOfOracleComp_greedyColorWithDegsComp_le {n L : ℕ} (hL : 0 < L)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (O : GraphOracle G)
    (hΔ : G.maxDegree < L) :
    costOfOracleComp O (greedyColorWithDegsComp hL (fun w => G.degree w)) ≤ n * G.maxDegree := by
  obtain ⟨_, _, _, hcost⟩ := greedyColorWithDegsAux_spec hL O hΔ n le_rfl
  simp only [greedyColorWithDegsComp, costOfOracleComp_bind, costOfOracleComp_pure, add_zero]
  rw [hcost]
  calc ∑ i : Fin n, G.degree i
      ≤ ∑ _i : Fin n, G.maxDegree :=
        Finset.sum_le_sum fun i _ => G.degree_le_maxDegree i
    _ = n * G.maxDegree := by simp

/-- Self-contained greedy `L`-coloring without prior degree knowledge: first discovers all
vertex degrees via binary search (`≤ n * (Nat.log 2 n + 1)` queries), then colors greedily
(`≤ n * G.maxDegree` queries). -/
def greedyColorComp {n L : ℕ} (hL : 0 < L) :
    Cslib.OracleComp (graphOracleSpec n) (Fin n → Fin L) := do
  let degs ← findDegreesComp n
  greedyColorWithDegsComp hL degs

/-- `greedyColorComp` always produces a valid `L`-coloring whenever `G.maxDegree < L`. -/
theorem isValidColoring_greedyColorComp {n L : ℕ} (hL : 0 < L)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (O : GraphOracle G)
    (hΔ : G.maxDegree < L) :
    IsValidColoring G (evalOfOracleComp O (greedyColorComp hL)) := by
  simp only [greedyColorComp, evalOfOracleComp_bind, evalOfOracleComp_findDegreesComp]
  exact isValidColoring_greedyColorWithDegsComp hL O hΔ

/-- `greedyColorComp` makes at most `n * (Nat.log 2 n + 1) + n * G.maxDegree` neighbor queries. -/
theorem costOfOracleComp_greedyColorComp_le {n L : ℕ} (hL : 0 < L)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (O : GraphOracle G)
    (hΔ : G.maxDegree < L) :
    costOfOracleComp O (greedyColorComp hL) ≤
      n * (Nat.log 2 n + 1) + n * G.maxDegree := by
  simp only [greedyColorComp, costOfOracleComp_bind, evalOfOracleComp_findDegreesComp]
  exact Nat.add_le_add (costOfOracleComp_findDegreesComp_le O)
    (costOfOracleComp_greedyColorWithDegsComp_le hL O hΔ)

end Papers.arxiv_2102_07089
