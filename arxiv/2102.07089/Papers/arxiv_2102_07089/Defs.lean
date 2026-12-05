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

public import CslibFrontier.Computability.QueryComplexity.Quantum.Search
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Languages.Probabilistic.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Positivity

/-!
# Query Models and Preliminaries for Vertex Coloring (`arXiv:2102.07089` §2)

This module defines the classical and quantum graph query models and graph coloring
predicates used throughout the formalization of Jackson Morris and Fang Song,
*"Simple vertex coloring algorithms"* (`arXiv:2102.07089`, Section 2).

## Main definitions

* `Papers.arxiv_2102_07089.IsValidColoring`: proper vertex coloring predicate on `Fin n → Fin L`,
  bridged to Mathlib's `SimpleGraph.Coloring`.
* `Papers.arxiv_2102_07089.GraphQuery`: pair queries `M[u, v]` and neighbor queries `(v, j)`.
* `Papers.arxiv_2102_07089.AdjacencyList` and `Papers.arxiv_2102_07089.GraphOracle`:
  valid adjacency-list representations and combined pair/neighbor graph oracles.
* `Papers.arxiv_2102_07089.QueryStrategy` and `Papers.arxiv_2102_07089.RandomizedQueryAlg`:
  adaptive deterministic, Las Vegas, and bounded-query Monte Carlo graph query algorithms.
* `Papers.arxiv_2102_07089.AdjState`, `Papers.arxiv_2102_07089.adjPhaseOracle`, and
  `Papers.arxiv_2102_07089.runAdjQuantum`: the quantum adjacency-matrix phase oracle
  `O_M |i, j⟩ = (-1)^{M(i, j)} |i, j⟩` and quantum query executions.
-/

public section

namespace Papers.arxiv_2102_07089

open MeasureTheory Finset

/-! ### Proper Vertex Colorings -/

/-- A color assignment `c : Fin n → Fin L` is a valid `L`-coloring of `G` if no edge of `G`
is monochromatic. -/
def IsValidColoring {n L : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin L) : Prop :=
  ∀ u v : Fin n, G.Adj u v → c u ≠ c v

/-- Characterization of `IsValidColoring`. -/
theorem isValidColoring_iff {n L : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → Fin L} :
    IsValidColoring G c ↔ ∀ u v : Fin n, G.Adj u v → c u ≠ c v :=
  Iff.rfl

/-- Convert a valid coloring function into a Mathlib `SimpleGraph.Coloring`. -/
def IsValidColoring.toColoring {n L : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → Fin L}
    (hc : IsValidColoring G c) : G.Coloring (Fin L) :=
  SimpleGraph.Coloring.mk c fun h => hc _ _ h

/-- Every Mathlib `SimpleGraph.Coloring` satisfies `IsValidColoring`. -/
theorem isValidColoring_of_coloring {n L : ℕ} {G : SimpleGraph (Fin n)}
    (C : G.Coloring (Fin L)) : IsValidColoring G C :=
  fun _ _ h => C.valid h

/-- `IsValidColoring G c` holds iff `c` is the underlying function of a Mathlib
`G.Coloring (Fin L)`. -/
theorem isValidColoring_iff_exists_coloring {n L : ℕ} {G : SimpleGraph (Fin n)}
    {c : Fin n → Fin L} :
    IsValidColoring G c ↔ ∃ C : G.Coloring (Fin L), ⇑C = c := by
  constructor
  · intro hc
    exact ⟨hc.toColoring, rfl⟩
  · rintro ⟨C, rfl⟩
    exact isValidColoring_of_coloring C

/-- Monotonicity of valid colorings under palette enlargement via `Fin.castLE`. -/
theorem IsValidColoring.castLE {n L L' : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → Fin L}
    (hc : IsValidColoring G c) (hL : L ≤ L') :
    IsValidColoring G (fun v => Fin.castLE hL (c v)) :=
  fun u v huv h => hc u v huv (Fin.castLE_injective hL h)

/-! ### Classical Graph Query Model (Pair Queries and Neighbor Queries) -/

/-- Queries supported by the standard graph query model (§2): adjacency-matrix pair queries
`pair u v` and adjacency-list neighbor queries `neighbor v j`. -/
public inductive GraphQuery (n : ℕ) : Type
  | pair (u v : Fin n) : GraphQuery n
  | neighbor (v j : Fin n) : GraphQuery n
  deriving DecidableEq

/-- The Cslib `OracleSpec` assigning response types to `GraphQuery n`: pair queries return
`Bool` (`M[u, v]`), and neighbor queries return `Option (Fin n)` (`none` for `Null`). -/
@[expose]
public def graphOracleSpec (n : ℕ) : Cslib.OracleSpec (GraphQuery n)
  | .pair _ _ => Bool
  | .neighbor _ _ => Option (Fin n)

/-- A valid adjacency-list representation of a simple graph `G` on `Fin n`: for each vertex `v`,
`nbr v 0, …, nbr v (deg v - 1)` enumerates the neighbors of `v` without duplicates, and
`nbr v j = none` for `j ≥ deg v`. -/
@[ext]
public structure AdjacencyList {n : ℕ} (G : SimpleGraph (Fin n)) where
  /-- `nbr v j` is the `j`-th neighbor of `v`, or `none` if `j ≥ deg(v)`. -/
  nbr : Fin n → Fin n → Option (Fin n)
  /-- Non-null entries form a downward-closed prefix of `Fin n`. -/
  isSome_mono : ∀ v j₁ j₂, j₁ ≤ j₂ → (nbr v j₂).isSome → (nbr v j₁).isSome
  /-- A vertex `u` appears in `v`'s list iff `u` is adjacent to `v`. -/
  mem_iff_adj : ∀ v u, (∃ j, nbr v j = some u) ↔ G.Adj v u
  /-- Distinct list positions hold distinct neighbors. -/
  injective : ∀ v j₁ j₂ u, nbr v j₁ = some u → nbr v j₂ = some u → j₁ = j₂

/-- Every simple graph on `Fin n` admits a canonical sorted adjacency-list representation. -/
noncomputable def AdjacencyList.canonical {n : ℕ} (G : SimpleGraph (Fin n)) :
    AdjacencyList G := by
  classical
  let L : Fin n → List (Fin n) := fun v => (G.neighborFinset v).sort (· ≤ ·)
  refine
    { nbr := fun v j => (L v)[j.val]?
      isSome_mono := fun v j₁ j₂ hle hs => by
        rw [Option.isSome_iff_exists] at hs ⊢
        obtain ⟨u, hu⟩ := hs
        have hlt : j₂.val < (L v).length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hu
          cases hu
        have hlt₁ : j₁.val < (L v).length := lt_of_le_of_lt hle hlt
        exact ⟨(L v)[j₁.val], List.getElem?_eq_getElem hlt₁⟩
      mem_iff_adj := fun v u => by
        constructor
        · rintro ⟨j, hj⟩
          have hmem : u ∈ L v := List.mem_of_getElem? hj
          simpa [L, SimpleGraph.mem_neighborFinset] using hmem
        · intro hadj
          have hmem : u ∈ L v := by simpa [L, SimpleGraph.mem_neighborFinset] using hadj
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
          have hlen : (L v).length ≤ n := by
            have hcard : (L v).length = (G.neighborFinset v).card := Finset.length_sort _
            rw [hcard]
            exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
          exact ⟨⟨i, lt_of_lt_of_le hi hlen⟩, List.getElem?_eq_getElem hi⟩
      injective := fun v j₁ j₂ u h₁ h₂ => by
        have hnd : (L v).Nodup := Finset.sort_nodup _ _
        have hlt₁ : j₁.val < (L v).length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h₁
          cases h₁
        have hlt₂ : j₂.val < (L v).length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h₂
          cases h₂
        rw [List.getElem?_eq_getElem hlt₁] at h₁
        rw [List.getElem?_eq_getElem hlt₂] at h₂
        have heq : (L v)[j₁.val] = (L v)[j₂.val] :=
          Option.some.inj (h₁.trans h₂.symm)
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq) }

/-- In any valid adjacency list, `nbr v j` is `some _` iff `j < G.degree v`. -/
theorem AdjacencyList.isSome_iff_lt_degree {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (A : AdjacencyList G) (v j : Fin n) :
    (A.nbr v j).isSome ↔ j.val < G.degree v := by
  classical
  let s : Finset (Fin n) := univ.filter fun k => (A.nbr v k).isSome
  have hcard : s.card = G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun k hk => Option.get _ (mem_filter.mp hk).2) ?_ ?_ ?_
    · intro k hk
      rw [SimpleGraph.mem_neighborFinset, ← A.mem_iff_adj]
      exact ⟨k, (Option.some_get _).symm⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      have h₁ : A.nbr v k₁ = some (Option.get _ (mem_filter.mp hk₁).2) :=
        (Option.some_get _).symm
      have h₂ : A.nbr v k₂ = some (Option.get _ (mem_filter.mp hk₁).2) := by
        rw [heq]; exact (Option.some_get _).symm
      exact A.injective v k₁ k₂ _ h₁ h₂
    · intro u hu
      rw [SimpleGraph.mem_neighborFinset, ← A.mem_iff_adj] at hu
      obtain ⟨k, hk⟩ := hu
      have hsome : (A.nbr v k).isSome := by simp [hk]
      refine ⟨k, mem_filter.mpr ⟨mem_univ _, hsome⟩, ?_⟩
      simp [hk]
  have hdown : ∀ k₁ k₂ : Fin n, k₁ ≤ k₂ → k₂ ∈ s → k₁ ∈ s := by
    intro k₁ k₂ hle hk₂
    exact mem_filter.mpr ⟨mem_univ _, A.isSome_mono v k₁ k₂ hle (mem_filter.mp hk₂).2⟩
  have hmem_iff : ∀ k : Fin n, k ∈ s ↔ k.val < s.card := by
    intro k
    constructor
    · intro hk
      have hsub : Finset.Iic k ⊆ s := fun x hx => hdown x k (mem_Iic.mp hx) hk
      have hle := Finset.card_le_card hsub
      have hIic : (Finset.Iic k).card = k.val + 1 := Fin.card_Iic k
      omega
    · intro hlt
      by_contra hk
      have hsub : s ⊆ Finset.Iio k := by
        intro x hx
        rw [mem_Iio]
        by_contra hge
        exact hk (hdown k x (le_of_not_gt hge) hx)
      have hle := Finset.card_le_card hsub
      have hIio : (Finset.Iio k).card = k.val := Fin.card_Iio k
      omega
  rw [← hcard, ← hmem_iff j]
  simp [s]

/-- A graph oracle for `G` combines `G` with a valid adjacency-list representation. -/
@[ext]
public structure GraphOracle {n : ℕ} (G : SimpleGraph (Fin n)) where
  /-- The adjacency-list ordering backing neighbor queries. -/
  adjList : AdjacencyList G

/-- The canonical graph oracle of `G` using sorted adjacency lists. -/
noncomputable def GraphOracle.canonical {n : ℕ} (G : SimpleGraph (Fin n)) : GraphOracle G :=
  ⟨AdjacencyList.canonical G⟩

/-- The deterministic answer of a `GraphOracle G` to a query `q : GraphQuery n`. -/
noncomputable def GraphOracle.answer {n : ℕ} {G : SimpleGraph (Fin n)}
    (O : GraphOracle G) : (q : GraphQuery n) → graphOracleSpec n q
  | .pair u v => @decide (G.Adj u v) (Classical.propDecidable _)
  | .neighbor v j => O.adjList.nbr v j

/-- Pair query answers match graph adjacency. -/
theorem GraphOracle.answer_pair_eq_true_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    (O : GraphOracle G) (u v : Fin n) :
    O.answer (.pair u v) = true ↔ G.Adj u v := by
  change @decide (G.Adj u v) (Classical.propDecidable _) = true ↔ G.Adj u v
  exact @decide_eq_true_iff (G.Adj u v) (Classical.propDecidable _)

/-- Neighbor query answers match `O.adjList.nbr`. -/
@[simp]
theorem GraphOracle.answer_neighbor {n : ℕ} {G : SimpleGraph (Fin n)}
    (O : GraphOracle G) (v j : Fin n) :
    O.answer (.neighbor v j) = O.adjList.nbr v j := by
  unfold GraphOracle.answer
  rfl

/-! ### Adaptive Query Strategies, Las Vegas, and Monte Carlo Algorithms -/

/-- A finite transcript of `(query, answer)` pairs observed so far. -/
public abbrev QueryHistory (n : ℕ) : Type :=
  List ((q : GraphQuery n) × graphOracleSpec n q)

/-- A deterministic adaptive graph query strategy: given the query/answer history so far,
either halts and returns a value of type `α`, or emits the next `GraphQuery n`. -/
public abbrev QueryStrategy (n : ℕ) (α : Type*) : Type _ :=
  QueryHistory n → α ⊕ GraphQuery n

/-- Execute a `QueryStrategy` against `O` for up to `fuel` query steps starting from history `h`,
returning `some (a, queriesMade)` if it halts within `fuel` queries. -/
noncomputable def runStepsFrom {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (S : QueryStrategy n α) (O : GraphOracle G) :
    ℕ → QueryHistory n → Option (α × ℕ)
  | 0, h =>
    match S h with
    | .inl a => some (a, h.length)
    | .inr _ => none
  | fuel + 1, h =>
    match S h with
    | .inl a => some (a, h.length)
    | .inr q => runStepsFrom S O fuel (h ++ [⟨q, O.answer q⟩])

/-- Execute a `QueryStrategy` against `O` from the empty history for up to `fuel` queries. -/
noncomputable def runSteps {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (S : QueryStrategy n α) (O : GraphOracle G) (fuel : ℕ) : Option (α × ℕ) :=
  runStepsFrom S O fuel []

/-- Equation lemma relating `runSteps` to `runStepsFrom` at the empty history. -/
theorem runSteps_eq_runStepsFrom {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (S : QueryStrategy n α) (O : GraphOracle G) (fuel : ℕ) :
    runSteps S O fuel = runStepsFrom S O fuel [] := by
  unfold runSteps
  rfl

/-- Equation lemma for `runStepsFrom` when the strategy immediately halts. -/
theorem runStepsFrom_of_inl {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (S : QueryStrategy n α) (O : GraphOracle G) (fuel : ℕ) (h : QueryHistory n) {a : α}
    (hS : S h = .inl a) :
    runStepsFrom S O fuel h = some (a, h.length) := by
  cases fuel <;> simp [runStepsFrom, hS]

/-- Equation lemma for `runStepsFrom` when the strategy emits a query with positive fuel. -/
theorem runStepsFrom_succ_of_inr {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (S : QueryStrategy n α) (O : GraphOracle G) (fuel : ℕ) (h : QueryHistory n)
    {q : GraphQuery n} (hS : S h = .inr q) :
    runStepsFrom S O (fuel + 1) h = runStepsFrom S O fuel (h ++ [⟨q, O.answer q⟩]) := by
  simp [runStepsFrom, hS]

/-- Equation lemma for `runStepsFrom` at zero fuel when the strategy emits a query. -/
theorem runStepsFrom_zero_of_inr {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (S : QueryStrategy n α) (O : GraphOracle G) (h : QueryHistory n)
    {q : GraphQuery n} (hS : S h = .inr q) :
    runStepsFrom S O 0 h = none := by
  simp [runStepsFrom, hS]

/-- If `runStepsFrom` halts within `fuel` queries, it returns the same `(output, count)` for
every larger fuel. -/
theorem runStepsFrom_mono {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (S : QueryStrategy n α) (O : GraphOracle G) :
    ∀ {fuel₁ fuel₂ : ℕ} {h : QueryHistory n} {r : α × ℕ},
      fuel₁ ≤ fuel₂ → runStepsFrom S O fuel₁ h = some r →
      runStepsFrom S O fuel₂ h = some r
  | 0, fuel₂, h, r, _, hrun => by
    cases fuel₂ with
    | zero => exact hrun
    | succ fuel₂ =>
      simp only [runStepsFrom] at hrun ⊢
      cases hS : S h with
      | inl a => simpa [hS] using hrun
      | inr q => simp [hS] at hrun
  | fuel₁ + 1, fuel₂, h, r, hle, hrun => by
    cases fuel₂ with
    | zero => omega
    | succ fuel₂ =>
      simp only [runStepsFrom] at hrun ⊢
      cases hS : S h with
      | inl a => simpa [hS] using hrun
      | inr q =>
        rw [hS] at hrun
        exact runStepsFrom_mono S O (Nat.le_of_succ_le_succ hle) hrun

/-- If `runStepsFrom` halts with `(a, k)`, then `h.length ≤ k` and `k ≤ h.length + fuel`. -/
theorem runStepsFrom_snd_bounds {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (S : QueryStrategy n α) (O : GraphOracle G) :
    ∀ {fuel : ℕ} {h : QueryHistory n} {a : α} {k : ℕ},
      runStepsFrom S O fuel h = some (a, k) → h.length ≤ k ∧ k ≤ h.length + fuel
  | 0, h, a, k, hrun => by
    simp only [runStepsFrom] at hrun
    cases hS : S h with
    | inl a' =>
      simp only [hS, Option.some.injEq, Prod.mk.injEq] at hrun
      omega
    | inr q => simp [hS] at hrun
  | fuel + 1, h, a, k, hrun => by
    simp only [runStepsFrom] at hrun
    cases hS : S h with
    | inl a' =>
      simp only [hS, Option.some.injEq, Prod.mk.injEq] at hrun
      omega
    | inr q =>
      rw [hS] at hrun
      have ih := runStepsFrom_snd_bounds S O hrun
      simp only [List.length_append, List.length_singleton] at ih
      omega

/-- Monotonicity of `runSteps` in the fuel parameter. -/
theorem runSteps_mono {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (S : QueryStrategy n α) (O : GraphOracle G) {fuel₁ fuel₂ : ℕ} {r : α × ℕ}
    (hle : fuel₁ ≤ fuel₂) (hrun : runSteps S O fuel₁ = some r) :
    runSteps S O fuel₂ = some r :=
  runStepsFrom_mono S O hle hrun

/-- If `runSteps S O fuel = some (a, k)`, then `k ≤ fuel`. -/
theorem runSteps_snd_le {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (S : QueryStrategy n α) (O : GraphOracle G) {fuel : ℕ} {a : α} {k : ℕ}
    (hrun : runSteps S O fuel = some (a, k)) : k ≤ fuel := by
  simpa using (runStepsFrom_snd_bounds S O hrun).2

/-- Exact-fuel execution lemma: if `runStepsFrom S O fuel h = some (a, k)`, then `k - h.length`
fuel already suffices. -/
theorem runStepsFrom_exact_fuel {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (S : QueryStrategy n α) (O : GraphOracle G) :
    ∀ {fuel : ℕ} {h : QueryHistory n} {a : α} {k : ℕ},
      runStepsFrom S O fuel h = some (a, k) →
      runStepsFrom S O (k - h.length) h = some (a, k)
  | 0, h, a, k, hrun => by
    simp only [runStepsFrom] at hrun
    cases hS : S h with
    | inl a' =>
      simp only [hS, Option.some.injEq, Prod.mk.injEq] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      simp [runStepsFrom, hS]
    | inr q => simp [hS] at hrun
  | fuel + 1, h, a, k, hrun => by
    simp only [runStepsFrom] at hrun
    cases hS : S h with
    | inl a' =>
      simp only [hS, Option.some.injEq, Prod.mk.injEq] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      simp [runStepsFrom, hS]
    | inr q =>
      rw [hS] at hrun
      have hbounds := runStepsFrom_snd_bounds S O hrun
      simp only [List.length_append, List.length_singleton] at hbounds
      let step : (q : GraphQuery n) × graphOracleSpec n q := ⟨q, O.answer q⟩
      have hsub : k - h.length = (k - (h ++ [step]).length) + 1 := by
        simp only [List.length_append, List.length_singleton]
        omega
      rw [hsub, runStepsFrom, hS]
      exact runStepsFrom_exact_fuel S O hrun

/-- A strategy halts on `O` if it produces an output in finitely many queries. -/
@[expose]
def QueryStrategy.Halts {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (S : QueryStrategy n α) (O : GraphOracle G) : Prop :=
  ∃ fuel, (runSteps S O fuel).isSome

/-- The number of queries made by `S` on `O` (in `ℝ≥0∞`, taking `⊤` if `S` never halts). -/
noncomputable def QueryStrategy.queryCount {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (S : QueryStrategy n α) (O : GraphOracle G) : ENNReal := by
  classical
  exact if h : S.Halts O then
    ((Option.get _ (Nat.find_spec h)).2 : ENNReal)
  else ⊤

/-- The output produced by a halting strategy `S` on `O`. -/
noncomputable def QueryStrategy.output {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (S : QueryStrategy n α) (O : GraphOracle G) (h : S.Halts O) : α := by
  classical
  exact (Option.get _ (Nat.find_spec h)).1

/-- Whenever `runSteps S O fuel = some (a, k)`, `S` halts with output `a` and query count `k`. -/
theorem QueryStrategy.halts_output_queryCount_of_runSteps {n : ℕ} {α : Type*}
    {G : SimpleGraph (Fin n)} (S : QueryStrategy n α) (O : GraphOracle G)
    {fuel : ℕ} {a : α} {k : ℕ} (hrun : runSteps S O fuel = some (a, k)) :
    ∃ h : S.Halts O, S.output O h = a ∧ S.queryCount O = (k : ENNReal) := by
  classical
  have hH : S.Halts O := ⟨fuel, by simp [hrun]⟩
  have hspec := Nat.find_spec hH
  have hm_le : Nat.find hH ≤ fuel := Nat.find_min' hH (by simp [hrun])
  have heq : runSteps S O fuel = some (Option.get _ hspec) :=
    runSteps_mono S O hm_le (Option.some_get hspec).symm
  have hpair : Option.get _ hspec = (a, k) := Option.some.inj (heq.symm.trans hrun)
  exact ⟨hH, by simp [QueryStrategy.output, hpair],
    by simp [QueryStrategy.queryCount, hH, hpair]⟩

/-- If `S.queryCount O ≤ B` (for `B : ℕ`), then `runSteps S O B` already halts with the
same output and query count `k ≤ B`. -/
theorem QueryStrategy.runSteps_eq_some_of_queryCount_le {n : ℕ} {α : Type*}
    {G : SimpleGraph (Fin n)} (S : QueryStrategy n α) (O : GraphOracle G) {B : ℕ}
    (hle : S.queryCount O ≤ (B : ENNReal)) :
    ∃ (h : S.Halts O) (k : ℕ), k ≤ B ∧ runSteps S O B = some (S.output O h, k) ∧
      S.queryCount O = (k : ENNReal) := by
  classical
  have hH : S.Halts O := by
    by_contra hnot
    simp only [QueryStrategy.queryCount, hnot, ↓reduceDIte, top_le_iff] at hle
    exact ENNReal.natCast_ne_top B hle
  have hspec := Nat.find_spec hH
  obtain ⟨⟨a, k⟩, hrun_find⟩ := Option.isSome_iff_exists.mp hspec
  have hget : Option.get _ hspec = (a, k) :=
    Option.some.inj ((Option.some_get hspec).trans hrun_find)
  have hk_le : k ≤ B := by
    have : (k : ENNReal) ≤ (B : ENNReal) := by
      simpa [QueryStrategy.queryCount, hH, hget] using hle
    exact Nat.cast_le.mp this
  have hrun_k : runSteps S O k = some (a, k) := by
    simpa [runSteps] using runStepsFrom_exact_fuel S O hrun_find
  have hrun_B : runSteps S O B = some (a, k) := runSteps_mono S O hk_le hrun_k
  refine ⟨hH, k, hk_le, ?_, ?_⟩
  · simpa [QueryStrategy.output, hget] using hrun_B
  · simp [QueryStrategy.queryCount, hH, hget]

/-- Truncate a `QueryStrategy` after at most `B` queries: if `S` wants to halt it halts with its
output; if `S` requests another query once `B` queries have already been made, it halts and
returns `fallback`. -/
def truncateStrategy {n : ℕ} {α : Type*} (B : ℕ) (fallback : α)
    (S : QueryStrategy n α) : QueryStrategy n α :=
  fun h =>
    match S h with
    | .inl a => .inl a
    | .inr q => if h.length < B then .inr q else .inl fallback

/-- A truncated strategy always halts within `B` queries. -/
theorem truncateStrategy_halts {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (B : ℕ) (fallback : α) (S : QueryStrategy n α) (O : GraphOracle G) :
    (runSteps (truncateStrategy B fallback S) O B).isSome := by
  suffices ∀ (fuel : ℕ) (h : QueryHistory n), B ≤ h.length + fuel →
      (runStepsFrom (truncateStrategy B fallback S) O fuel h).isSome by
    exact this B [] (by simp)
  intro fuel
  induction fuel with
  | zero =>
    intro h hle
    have hnot : ¬ h.length < B := by omega
    simp only [runStepsFrom, truncateStrategy]
    cases S h <;> simp [hnot]
  | succ fuel ih =>
    intro h hle
    simp only [runStepsFrom, truncateStrategy]
    cases S h with
    | inl a => simp
    | inr q =>
      by_cases hlt : h.length < B
      · simp only [hlt, ↓reduceIte]
        apply ih
        simp only [List.length_append, List.length_singleton]
        omega
      · simp [hlt]

/-- Whenever `S` halts within `B` queries, `truncateStrategy B fallback S` produces the exact
same `(output, queryCount)` as `S`. -/
theorem runSteps_truncateStrategy_eq {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (B : ℕ) (fallback : α) (S : QueryStrategy n α) (O : GraphOracle G)
    {a : α} {k : ℕ} (hrun : runSteps S O B = some (a, k)) :
    runSteps (truncateStrategy B fallback S) O B = some (a, k) := by
  suffices ∀ (fuel : ℕ) (h : QueryHistory n), h.length + fuel ≤ B →
      runStepsFrom S O fuel h = some (a, k) →
      runStepsFrom (truncateStrategy B fallback S) O fuel h = some (a, k) by
    exact this B [] (by simp) hrun
  intro fuel
  induction fuel with
  | zero =>
    intro h hle hr
    simp only [runStepsFrom, truncateStrategy] at hr ⊢
    cases hS : S h with
    | inl a' => simpa [hS] using hr
    | inr q => simp [hS] at hr
  | succ fuel ih =>
    intro h hle hr
    have hlt : h.length < B := by omega
    simp only [runStepsFrom, truncateStrategy] at hr ⊢
    cases hS : S h with
    | inl a' => simpa [hS] using hr
    | inr q =>
      rw [hS] at hr
      simp only [hlt, ↓reduceIte]
      apply ih
      · simp only [List.length_append, List.length_singleton]; omega
      · exact hr

/-- A randomized adaptive graph query algorithm on sample space `(Ω, μ)`. -/
public structure RandomizedQueryAlg (Ω : Type*) [MeasurableSpace Ω] (n : ℕ) (α : Type*) where
  /-- Probability measure over random coins `Ω`. -/
  μ : Measure Ω
  /-- `μ` is a probability measure. -/
  isProb : IsProbabilityMeasure μ
  /-- Deterministic query strategy for each random coin sequence `ω`. -/
  strat : Ω → QueryStrategy n α
  /-- For every graph oracle and step bound, every execution-result event is measurable. -/
  measurable_runSteps : ∀ {G : SimpleGraph (Fin n)} (O : GraphOracle G) (fuel : ℕ)
    (E : Set (Option (α × ℕ))), MeasurableSet ((fun ω => runSteps (strat ω) O fuel) ⁻¹' E)

/-- Expected number of queries made by a `RandomizedQueryAlg` on `O` (in `ℝ≥0∞`). -/
noncomputable def RandomizedQueryAlg.expectedQueries {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {α : Type*} (A : RandomizedQueryAlg Ω n α) {G : SimpleGraph (Fin n)}
    (O : GraphOracle G) : ENNReal :=
  ∫⁻ ω, (A.strat ω).queryCount O ∂A.μ

/-- Integral formula for `RandomizedQueryAlg.expectedQueries`. -/
theorem RandomizedQueryAlg.expectedQueries_eq {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {α : Type*} (A : RandomizedQueryAlg Ω n α) {G : SimpleGraph (Fin n)}
    (O : GraphOracle G) :
    A.expectedQueries O = ∫⁻ ω, (A.strat ω).queryCount O ∂A.μ := by rfl

/-- Monotonicity bound for `RandomizedQueryAlg.expectedQueries` from an a.e. pointwise upper
bound on `(A.strat ω).queryCount O`. -/
theorem RandomizedQueryAlg.expectedQueries_le_of_ae {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {α : Type*} (A : RandomizedQueryAlg Ω n α) {G : SimpleGraph (Fin n)}
    (O : GraphOracle G) {f : Ω → ENNReal} (hf : ∀ᵐ ω ∂A.μ, (A.strat ω).queryCount O ≤ f ω) :
    A.expectedQueries O ≤ ∫⁻ ω, f ω ∂A.μ :=
  lintegral_mono_ae hf

/-- Measurability of `(A.strat ·).queryCount O` follows from `A.measurable_runSteps`. -/
theorem RandomizedQueryAlg.measurable_queryCount {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {α : Type*} (A : RandomizedQueryAlg Ω n α) {G : SimpleGraph (Fin n)}
    (O : GraphOracle G) :
    Measurable (fun ω => (A.strat ω).queryCount O) := by
  refine measurable_of_Ioi fun c => ?_
  have hset : {ω | c < (A.strat ω).queryCount O} =
      ⋃ k : ℕ, if c < (k : ENNReal) then
        (fun ω => runSteps (A.strat ω) O k) ⁻¹' {r | ∃ a, r = some (a, k)}
      else ∅ ∪
      (if c < ⊤ then
        ⋂ k : ℕ, (fun ω => runSteps (A.strat ω) O k) ⁻¹' {none}
      else ∅) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hlt
      by_cases hH : (A.strat ω).Halts O
      · classical
        have hspec := Nat.find_spec hH
        obtain ⟨⟨a, k⟩, hrun_find⟩ := Option.isSome_iff_exists.mp hspec
        have hget : Option.get _ hspec = (a, k) :=
          Option.some.inj ((Option.some_get hspec).trans hrun_find)
        have hrun_k : runSteps (A.strat ω) O k = some (a, k) := by
          simpa [runSteps] using runStepsFrom_exact_fuel (A.strat ω) O hrun_find
        have hq : (A.strat ω).queryCount O = (k : ENNReal) := by
          simp [QueryStrategy.queryCount, hH, hget]
        rw [hq] at hlt
        refine ⟨k, ?_⟩
        simp only [hlt, ↓reduceIte, Set.mem_preimage, Set.mem_ofPred_eq]
        exact ⟨a, hrun_k⟩
      · have hq : (A.strat ω).queryCount O = ⊤ := by
          simp [QueryStrategy.queryCount, hH]
        rw [hq] at hlt
        refine ⟨0, ?_⟩
        have h0 : ¬ c < ((0 : ℕ) : ENNReal) := by simp
        simp only [h0, ↓reduceIte, Set.empty_union, hlt, Set.mem_iInter, Set.mem_preimage,
          Set.mem_singleton_iff]
        intro k
        by_contra hne
        exact hH ⟨k, Option.isSome_iff_ne_none.mpr hne⟩
    · rintro ⟨k, hk⟩
      by_cases hck : c < (k : ENNReal)
      · simp only [hck, ↓reduceIte, Set.mem_preimage, Set.mem_ofPred_eq] at hk
        rcases hk with ⟨a, ha⟩
        obtain ⟨_, _, hq⟩ := (A.strat ω).halts_output_queryCount_of_runSteps O ha
        rwa [hq]
      · simp only [hck, ↓reduceIte, Set.empty_union] at hk
        by_cases hct : c < ⊤
        · simp only [hct, ↓reduceIte, Set.mem_iInter, Set.mem_preimage,
            Set.mem_singleton_iff] at hk
          have hnot : ¬ (A.strat ω).Halts O := by
            rintro ⟨m, hm⟩
            have hnone : runSteps (A.strat ω) O m = none := hk m
            simp [hnone] at hm
          simpa [QueryStrategy.queryCount, hnot] using hct
        · simp only [hct, ↓reduceIte] at hk
          exact False.elim hk
  rw [show (fun ω => (A.strat ω).queryCount O) ⁻¹' Set.Ioi c =
      {ω | c < (A.strat ω).queryCount O} from rfl, hset]
  refine MeasurableSet.iUnion fun k => ?_
  by_cases hck : c < (k : ENNReal)
  · simp only [hck, ↓reduceIte]
    exact A.measurable_runSteps O k _
  · simp only [hck, ↓reduceIte, Set.empty_union]
    by_cases hct : c < ⊤
    · simp only [hct, ↓reduceIte]
      exact MeasurableSet.iInter fun m => A.measurable_runSteps O m _
    · simp only [hct, ↓reduceIte]
      exact MeasurableSet.empty

/-- A Las Vegas `L`-coloring algorithm on `G` halts almost surely and every halting execution
returns a valid `L`-coloring of `G`. -/
@[expose]
def RandomizedQueryAlg.IsLasVegasColoring {Ω : Type*} [MeasurableSpace Ω] {n L : ℕ}
    (A : RandomizedQueryAlg Ω n (Fin n → Fin L)) (G : SimpleGraph (Fin n))
    (O : GraphOracle G) : Prop :=
  (∀ᵐ ω ∂A.μ, (A.strat ω).Halts O) ∧
  (∀ ω (h : (A.strat ω).Halts O), IsValidColoring G ((A.strat ω).output O h))

/-- Construct `IsLasVegasColoring` from a.e. halting and correctness on halting executions. -/
theorem RandomizedQueryAlg.isLasVegasColoring_mk {Ω : Type*} [MeasurableSpace Ω] {n L : ℕ}
    {A : RandomizedQueryAlg Ω n (Fin n → Fin L)} {G : SimpleGraph (Fin n)} {O : GraphOracle G}
    (hH : ∀ᵐ ω ∂A.μ, (A.strat ω).Halts O)
    (hV : ∀ ω (h : (A.strat ω).Halts O), IsValidColoring G ((A.strat ω).output O h)) :
    A.IsLasVegasColoring G O :=
  ⟨hH, hV⟩

/-- A Monte Carlo algorithm with worst-case query bound `B`: every strategy halts within `B`
queries on every oracle. -/
@[expose]
def RandomizedQueryAlg.IsQueryBounded {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {α : Type*}
    (A : RandomizedQueryAlg Ω n α) (B : ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin n)) (O : GraphOracle G) (ω : Ω),
    (runSteps (A.strat ω) O B).isSome

/-- Failure probability of a `B`-query-bounded coloring algorithm on `(G, O)`: the measure of
coin sequences whose output within `B` queries is either missing or an invalid coloring of `G`. -/
noncomputable def RandomizedQueryAlg.failureProb {Ω : Type*} [MeasurableSpace Ω] {n L : ℕ}
    (A : RandomizedQueryAlg Ω n (Fin n → Fin L)) (B : ℕ)
    {G : SimpleGraph (Fin n)} (O : GraphOracle G) : ENNReal :=
  A.μ {ω | ¬ ∃ (c : Fin n → Fin L) (k : ℕ),
    runSteps (A.strat ω) O B = some (c, k) ∧ IsValidColoring G c}

/-- Express `RandomizedQueryAlg.failureProb` as the Lebesgue integral of the failure indicator. -/
theorem RandomizedQueryAlg.failureProb_eq_lintegral {Ω : Type*} [MeasurableSpace Ω] {n L : ℕ}
    (A : RandomizedQueryAlg Ω n (Fin n → Fin L)) (B : ℕ)
    {G : SimpleGraph (Fin n)} (O : GraphOracle G) :
    A.failureProb B O =
      ∫⁻ ω, ({ω | ¬ ∃ (c : Fin n → Fin L) (k : ℕ),
        runSteps (A.strat ω) O B = some (c, k) ∧ IsValidColoring G c}).indicator 1 ω ∂A.μ := by
  have hm : MeasurableSet {ω | ¬ ∃ (c : Fin n → Fin L) (k : ℕ),
      runSteps (A.strat ω) O B = some (c, k) ∧ IsValidColoring G c} :=
    A.measurable_runSteps O B
      {r | ¬ ∃ (c : Fin n → Fin L) (k : ℕ), r = some (c, k) ∧ IsValidColoring G c}
  exact (lintegral_indicator_one hm).symm

/-- Truncating a `RandomizedQueryAlg` at query budget `B` yields a `B`-query-bounded
`RandomizedQueryAlg`. -/
def RandomizedQueryAlg.truncate {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {α : Type*}
    (A : RandomizedQueryAlg Ω n α) (B : ℕ) (fallback : α) : RandomizedQueryAlg Ω n α where
  μ := A.μ
  isProb := A.isProb
  strat := fun ω => truncateStrategy B fallback (A.strat ω)
  measurable_runSteps := by
    intro G O fuel E
    -- Note: `runSteps (truncateStrategy B fallback S) O fuel` is completely determined by
    -- `runSteps S O (min fuel B)`? Wait: if `fuel < B`, it equals `runSteps S O fuel`!
    -- If `B ≤ fuel`, it equals `some (a, k)` when `runSteps S O B = some (a, k)` else
    -- `some (fallback, B)`!
    have hdet : ∀ ω, runSteps (truncateStrategy B fallback (A.strat ω)) O fuel =
        if fuel < B then runSteps (A.strat ω) O fuel
        else match runSteps (A.strat ω) O B with
          | some r => some r
          | none => some (fallback, B) := by
      intro ω
      by_cases hlt : fuel < B
      · simp only [hlt, ↓reduceIte]
        suffices ∀ (f : ℕ) (h : QueryHistory n), h.length + f < B →
            runStepsFrom (truncateStrategy B fallback (A.strat ω)) O f h =
              runStepsFrom (A.strat ω) O f h by
          exact this fuel [] (by simpa using hlt)
        intro f
        induction f with
        | zero =>
          intro h hf
          simp only [runStepsFrom, truncateStrategy]
          cases A.strat ω h with
          | inl a => rfl
          | inr q => simp [show h.length < B by omega]
        | succ f ih =>
          intro h hf
          simp only [runStepsFrom, truncateStrategy]
          cases A.strat ω h with
          | inl a => rfl
          | inr q =>
            have hlen : h.length < B := by omega
            simp only [hlen, ↓reduceIte]
            apply ih
            simp only [List.length_append, List.length_singleton]
            omega
      · simp only [hlt, ↓reduceIte]
        have hge : B ≤ fuel := le_of_not_gt hlt
        cases hB : runSteps (A.strat ω) O B with
        | some r =>
          rcases r with ⟨a, k⟩
          have htB := runSteps_truncateStrategy_eq B fallback (A.strat ω) O hB
          exact runSteps_mono _ O hge htB
        | none =>
          have htruncB : runSteps (truncateStrategy B fallback (A.strat ω)) O B =
              some (fallback, B) := by
            suffices ∀ (f : ℕ) (h : QueryHistory n), h.length + f = B →
                runStepsFrom (A.strat ω) O f h = none →
                runStepsFrom (truncateStrategy B fallback (A.strat ω)) O f h =
                  some (fallback, B) by
              exact this B [] (by simp) hB
            intro f
            induction f with
            | zero =>
              intro h hf hr
              simp only [runStepsFrom, truncateStrategy] at hr ⊢
              cases hS : A.strat ω h with
              | inl a => simp [hS] at hr
              | inr q =>
                have hnot : ¬ h.length < B := by omega
                have heq : h.length = B := by omega
                simp [heq]
            | succ f ih =>
              intro h hf hr
              simp only [runStepsFrom, truncateStrategy] at hr ⊢
              cases hS : A.strat ω h with
              | inl a => simp [hS] at hr
              | inr q =>
                rw [hS] at hr
                have hlen : h.length < B := by omega
                simp only [hlen, ↓reduceIte]
                apply ih
                · simp only [List.length_append, List.length_singleton]; omega
                · exact hr
          exact runSteps_mono _ O hge htruncB
    let post : Option (α × ℕ) → Option (α × ℕ) := fun r =>
      if fuel < B then r else match r with | some x => some x | none => some (fallback, B)
    have hfun : (fun ω => runSteps (truncateStrategy B fallback (A.strat ω)) O fuel) =
        post ∘ (fun ω => runSteps (A.strat ω) O (if fuel < B then fuel else B)) := by
      ext ω
      by_cases hlt : fuel < B <;> simp [hdet, hlt, post]
    rw [hfun, Set.preimage_comp]
    exact A.measurable_runSteps O (if fuel < B then fuel else B) _

/-- The truncated algorithm is `B`-query-bounded. -/
theorem RandomizedQueryAlg.truncate_isQueryBounded {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {α : Type*} (A : RandomizedQueryAlg Ω n α) (B : ℕ) (fallback : α) :
    (A.truncate B fallback).IsQueryBounded B :=
  fun _ O ω => truncateStrategy_halts B fallback (A.strat ω) O

/-- **Markov truncation lemma** (used in Corollary 1 and the Monte Carlo conversion of Theorem 2):
truncating a Las Vegas coloring algorithm `A` at budget `B ≥ 1` yields a `B`-query-bounded
algorithm whose failure probability is at most `expectedQueries A O / (B + 1)` (and hence at most
`expectedQueries A O / B`). -/
theorem RandomizedQueryAlg.failureProb_truncate_le {Ω : Type*} [MeasurableSpace Ω]
    {n L : ℕ} (A : RandomizedQueryAlg Ω n (Fin n → Fin L)) (B : ℕ) (hB : 0 < B)
    (fallback : Fin n → Fin L) {G : SimpleGraph (Fin n)} (O : GraphOracle G)
    (hLV : A.IsLasVegasColoring G O) :
    (A.truncate B fallback).failureProb B O ≤ A.expectedQueries O / (B : ENNReal) := by
  have hsub : {ω | ¬ ∃ (c : Fin n → Fin L) (k : ℕ),
      runSteps ((A.truncate B fallback).strat ω) O B = some (c, k) ∧ IsValidColoring G c} ⊆
      {ω | (B : ENNReal) ≤ (A.strat ω).queryCount O} := by
    intro ω hfail
    by_contra hlt
    have hle : (A.strat ω).queryCount O ≤ (B : ENNReal) := le_of_lt (lt_of_not_ge hlt)
    obtain ⟨hH, k, _, hrun, _⟩ := (A.strat ω).runSteps_eq_some_of_queryCount_le O hle
    have hvalid : IsValidColoring G ((A.strat ω).output O hH) := hLV.2 ω hH
    have htrunc : runSteps ((A.truncate B fallback).strat ω) O B =
        some ((A.strat ω).output O hH, k) :=
      runSteps_truncateStrategy_eq B fallback (A.strat ω) O hrun
    exact hfail ⟨(A.strat ω).output O hH, k, htrunc, hvalid⟩
  have hBne0 : (B : ENNReal) ≠ 0 := by exact_mod_cast hB.ne'
  have hBnetop : (B : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top B
  calc (A.truncate B fallback).failureProb B O
      ≤ A.μ {ω | (B : ENNReal) ≤ (A.strat ω).queryCount O} := measure_mono hsub
    _ ≤ A.expectedQueries O / (B : ENNReal) := by
        rw [RandomizedQueryAlg.expectedQueries]
        exact meas_ge_le_lintegral_div (A.measurable_queryCount O).aemeasurable hBne0 hBnetop

/-! ### Quantum Adjacency-Matrix Query Model (§2, `O_M |i, j⟩ = (-1)^{M(i, j)} |i, j⟩`) -/

/-- The Hilbert state space `ℂ^{(Fin n × Fin n) × W}` for a quantum query algorithm accessing
the adjacency matrix of a graph on `Fin n` with workspace `W` (§2). -/
public abbrev AdjState (n : ℕ) (W : Type*) : Type _ :=
  EuclideanSpace ℂ ((Fin n × Fin n) × W)

/-- The quantum adjacency-matrix phase oracle `O_M : |i, j, w⟩ ↦ (-1)^{M(i, j)} |i, j, w⟩` (§2). -/
noncomputable def adjPhaseOracle {n : ℕ} {W : Type*} [Fintype W]
    (G : SimpleGraph (Fin n)) : AdjState n W →ₗᵢ[ℂ] AdjState n W where
  toFun ψ := by
    classical
    exact WithLp.toLp 2 fun p => (if G.Adj p.1.1 p.1.2 then (-1 : ℂ) else 1) * ψ.ofLp p
  map_add' ψ φ := by
    classical
    ext p
    simp [mul_add]
  map_smul' c ψ := by
    classical
    ext p
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  norm_map' ψ := by
    classical
    have h : ‖(WithLp.toLp 2 fun p : (Fin n × Fin n) × W =>
        (if G.Adj p.1.1 p.1.2 then (-1 : ℂ) else 1) * ψ.ofLp p : AdjState n W)‖ ^ 2 =
        ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun p _ => ?_
      simp only [norm_mul]
      split_ifs <;> simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Coordinate formula for `adjPhaseOracle`. -/
theorem adjPhaseOracle_apply {n : ℕ} {W : Type*} [Fintype W]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ψ : AdjState n W)
    (p : (Fin n × Fin n) × W) :
    (adjPhaseOracle G ψ).ofLp p = (if G.Adj p.1.1 p.1.2 then (-1 : ℂ) else 1) * ψ.ofLp p := by
  classical
  simp only [adjPhaseOracle, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply]
  split_ifs <;> rfl

/-- On the empty graph `⊥`, the adjacency-matrix phase oracle is the identity. -/
@[simp]
theorem adjPhaseOracle_bot {n : ℕ} {W : Type*} [Fintype W] (ψ : AdjState n W) :
    adjPhaseOracle (⊥ : SimpleGraph (Fin n)) ψ = ψ := by
  ext p
  simp [adjPhaseOracle_apply]

/-- State after `t` quantum adjacency-matrix queries of algorithm `(U, ψ₀)` on graph `G`:
`U_t O_G U_{t-1} ⋯ O_G U_0 ψ₀`. -/
noncomputable def runAdjQuantum {n : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → AdjState n W →ₗᵢ[ℂ] AdjState n W) (ψ₀ : AdjState n W)
    (G : SimpleGraph (Fin n)) : ℕ → AdjState n W
  | 0 => U 0 ψ₀
  | t + 1 => U (t + 1) (adjPhaseOracle G (runAdjQuantum U ψ₀ G t))

/-- Zero-query equation for `runAdjQuantum`. -/
@[simp]
theorem runAdjQuantum_zero {n : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → AdjState n W →ₗᵢ[ℂ] AdjState n W) (ψ₀ : AdjState n W)
    (G : SimpleGraph (Fin n)) :
    runAdjQuantum U ψ₀ G 0 = U 0 ψ₀ := by rfl

/-- Step equation for `runAdjQuantum`. -/
@[simp]
theorem runAdjQuantum_succ {n : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → AdjState n W →ₗᵢ[ℂ] AdjState n W) (ψ₀ : AdjState n W)
    (G : SimpleGraph (Fin n)) (t : ℕ) :
    runAdjQuantum U ψ₀ G (t + 1) = U (t + 1) (adjPhaseOracle G (runAdjQuantum U ψ₀ G t)) := by rfl

/-- Quantum adjacency-matrix query algorithms preserve norms. -/
theorem norm_runAdjQuantum {n : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → AdjState n W →ₗᵢ[ℂ] AdjState n W) (ψ₀ : AdjState n W)
    (G : SimpleGraph (Fin n)) (t : ℕ) :
    ‖runAdjQuantum U ψ₀ G t‖ = ‖ψ₀‖ := by
  induction t with
  | zero => exact (U 0).norm_map ψ₀
  | succ t ih => rw [runAdjQuantum, LinearIsometry.norm_map, LinearIsometry.norm_map, ih]

end Papers.arxiv_2102_07089
