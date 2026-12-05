module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mina Roohnavazfar, Seyed Hamid Reza
   Pasandideh, "Decomposition Algorithm for the Multi-Trip Single Vehicle Routing Problem with
   AND-type Precedence Constraints", arXiv:2106.01648, https://arxiv.org/abs/2106.01648.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Logic.Relation
import Mathlib.Data.Set.Finite.List

/-!
# Multi-Trip Single Vehicle Routing Problem with AND-Type Precedence Constraints

This module formalizes the combinatorial problem description, precedence-constrained directed
acyclic graph (DAG) semantics, Euclidean and rounded-Euclidean travel costs, walk-insertion and
sublist-shortcutting identities, finiteness and attainment of optimal multi-trip schedules, and
concrete intended-domain benchmark instances for the Multi-Trip Capacitated Single Vehicle Routing
Problem with AND-Type Precedence Constraints (MTVRP-AND), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_01648.customerFinset`: customer node set `{1, ..., n}` inside `Fin (n + 1)`.
- `Papers.arxiv_2106_01648.RoutingInstance`: problem parameters (`maxTrips`, `capacity`,
  `demand`, `cost`, `andPred`) over `Fin (n + 1)` with depot `0`.
- `Papers.arxiv_2106_01648.IsAcyclicAndPred`: DAG acyclicity and depot-exclusion conditions on
  AND-type predecessor sets, together with `IsAcyclicAndPred.exists_topological_list`.
- `Papers.arxiv_2106_01648.RespectsPrecedenceOnList`: precedence preservation along a node list,
  together with `RespectsPrecedenceOnList.sublist` and `RespectsPrecedenceOnList.filter`.
- `Papers.arxiv_2106_01648.IsUpperTriangularPM` and `Papers.arxiv_2106_01648.andPredOfPM`:
  strictly upper-triangular binary precedence matrices and their induced acyclic AND-precedence
  relations (`IsUpperTriangularPM.isAcyclicAndPred`).
- `Papers.arxiv_2106_01648.IsWellFormedInstance` and `Papers.arxiv_2106_01648.IsMetricInstance`:
  nonnegativity, acyclicity, symmetry, and triangle-inequality predicates on routing instances.
- `Papers.arxiv_2106_01648.euclideanPoint`, `Papers.arxiv_2106_01648.euclideanCost`, and
  `Papers.arxiv_2106_01648.roundedEuclideanCost`: planar Euclidean coordinates in
  `EuclideanSpace ℝ (Fin 2)` and exact or nearest-integer travel distances.
- `Papers.arxiv_2106_01648.tripDemand`, `Papers.arxiv_2106_01648.chainCost`, and
  `Papers.arxiv_2106_01648.tripCost`: single-trip demand and depot-to-depot travel cost, together
  with `tripCost_insert_identity` and `tripCost_sublist_le`.
- `Papers.arxiv_2106_01648.globalVisitList`, `Papers.arxiv_2106_01648.IsFeasibleSchedule`,
  `Papers.arxiv_2106_01648.scheduleCost`, and `Papers.arxiv_2106_01648.optimalRoutingCost`:
  multi-trip schedule feasibility (with intra- and inter-trip precedence characterization
  `respectsPrecedenceOnList_globalVisitList_iff`), finiteness (`finite_isFeasibleSchedule`),
  attainment (`exists_optimal_schedule`), and single-trip feasibility
  (`exists_isFeasibleSchedule_single_trip`).
- `Papers.arxiv_2106_01648.fig1Instance` and `Papers.arxiv_2106_01648.fig1Schedule`:
  three-trip 12-customer illustrative instance realizing intra- and inter-trip AND-precedences.
- `Papers.arxiv_2106_01648.circlePts`, `Papers.arxiv_2106_01648.circleDist`,
  `Papers.arxiv_2106_01648.circlePM`, and `Papers.arxiv_2106_01648.circleInstance`:
  6-node non-collinear `[0, 100]^2` integer-Euclidean benchmark instance.

## Source correspondence

- `arXiv:2106.01648v1`, `manuscript.tex`:
  - Section 3 (``): node set `N = {0, 1, ..., n}`, travel costs `c_{ij}`,
    vehicle capacity `Q`, demands `d_i`, maximum trips `p`, AND-predecessor sets `AND_i`, and
    feasibility and minimum-cost semantics.
  - Figure 1 (``): 12-customer 3-trip illustrative schedule with intra-trip and
    inter-trip AND-type precedence constraints.
  - Section 3.4 (``) and Section 5.1 (``):
    planar coordinates in `[0, 100]^2`, rounded Euclidean distances, and strictly upper-triangular
    binary precedence matrices (`PM`).

## Formalization Notes

- In Section 3.4 (``, line 496 of `manuscript.tex`), the prose writes that
  total customer demand lies "between `(p + 1)Q` and `pQ` to ensure feasibility", which is an
  evident typographical slip for `[(p - 1)Q, pQ]` (since total demand exceeding `pQ` cannot be
  served in at most `p` trips of capacity `Q`); `circleInstance` satisfies the intended multi-trip
  regime `(p - 1)Q < ∑_{i=1}^n d_i ≤ pQ`.
- Rounding Euclidean distances to the nearest integer (`roundedEuclideanCost`) does not preserve
  the triangle inequality on arbitrary planar configurations; `circlePts` lies in `[0, 100]^2` with
  exact integer pairwise Euclidean distances (`euclideanCost circlePts = roundedEuclideanCost
  circlePts = circleDist`), so both exact and rounded Euclidean costs form a strict metric there.
-/

@[expose] public section

namespace Papers.arxiv_2106_01648

open scoped List

/-! ### 1. Node Set and Routing Instance Structure -/

/-- Customer node set `{1, ..., n}` inside `Fin (n + 1)`, excluding the depot `0`. -/
def customerFinset (n : ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.erase 0

theorem customerFinset_def (n : ℕ) : customerFinset n = Finset.univ.erase 0 :=
  rfl

@[simp, grind =]
theorem mem_customerFinset_iff {n : ℕ} {i : Fin (n + 1)} :
    i ∈ customerFinset n ↔ i ≠ 0 := by
  simp [customerFinset]

@[simp]
theorem card_customerFinset (n : ℕ) : (customerFinset n).card = n := by
  simp [customerFinset]

/-- Problem parameters for an `n`-customer Multi-Trip Single Vehicle Routing Problem with AND-type
precedence constraints on node set `Fin (n + 1)` with depot `0`. -/
@[ext]
structure RoutingInstance (n : ℕ) where
  /-- Upper bound `p` on the number of trips performed by the vehicle. -/
  maxTrips : ℕ
  /-- Vehicle capacity `Q` per trip. -/
  capacity : ℝ
  /-- Demand `d_i` at each node `i ∈ Fin (n + 1)`. -/
  demand : Fin (n + 1) → ℝ
  /-- Travel cost `c_{ij}` from node `i` to node `j`. -/
  cost : Fin (n + 1) → Fin (n + 1) → ℝ
  /-- Set `AND_j` of AND-type predecessors that must be visited strictly before node `j`. -/
  andPred : Fin (n + 1) → Finset (Fin (n + 1))

/-! ### 2. AND-Type Precedence DAGs and Upper-Triangular Precedence Matrices -/

/-- An AND-precedence assignment `andPred` on `Fin (n + 1)` is acyclic (and excludes the depot `0`
from all precedence relations) when the depot has no predecessors, is never a predecessor, and the
strict transitive closure of `(a, b) ↦ a ∈ andPred b` is irreflexive. -/
def IsAcyclicAndPred {n : ℕ} (andPred : Fin (n + 1) → Finset (Fin (n + 1))) : Prop :=
  andPred 0 = ∅ ∧ (∀ j, 0 ∉ andPred j) ∧
    ∀ i, ¬ Relation.TransGen (fun a b ↦ a ∈ andPred b) i i

theorem isAcyclicAndPred_def {n : ℕ} (andPred : Fin (n + 1) → Finset (Fin (n + 1))) :
    IsAcyclicAndPred andPred =
      (andPred 0 = ∅ ∧ (∀ j, 0 ∉ andPred j) ∧
        ∀ i, ¬ Relation.TransGen (fun a b ↦ a ∈ andPred b) i i) :=
  rfl

@[simp, grind =]
theorem isAcyclicAndPred_iff {n : ℕ} {andPred : Fin (n + 1) → Finset (Fin (n + 1))} :
    IsAcyclicAndPred andPred ↔
      andPred 0 = ∅ ∧ (∀ j, 0 ∉ andPred j) ∧
        ∀ i, ¬ Relation.TransGen (fun a b ↦ a ∈ andPred b) i i :=
  Iff.rfl

/-- Under an acyclic AND-precedence relation, no node is an immediate predecessor of itself. -/
theorem IsAcyclicAndPred.notMem_self {n : ℕ} {andPred : Fin (n + 1) → Finset (Fin (n + 1))}
    (h : IsAcyclicAndPred andPred) {i : Fin (n + 1)} : i ∉ andPred i := by
  intro hi
  exact h.2.2 i (Relation.TransGen.single hi)

/-- A node sequence `L` respects the AND-precedence relation `andPred` when every predecessor
`e ∈ andPred s` appearing in `L` has a strictly smaller first-occurrence index than `s` in `L`. -/
def RespectsPrecedenceOnList {n : ℕ} (andPred : Fin (n + 1) → Finset (Fin (n + 1)))
    (L : List (Fin (n + 1))) : Prop :=
  ∀ ⦃e s : Fin (n + 1)⦄, e ∈ L → s ∈ L → e ∈ andPred s → L.idxOf e < L.idxOf s

theorem respectsPrecedenceOnList_def {n : ℕ} (andPred : Fin (n + 1) → Finset (Fin (n + 1)))
    (L : List (Fin (n + 1))) :
    RespectsPrecedenceOnList andPred L =
      (∀ ⦃e s : Fin (n + 1)⦄, e ∈ L → s ∈ L → e ∈ andPred s → L.idxOf e < L.idxOf s) :=
  rfl

@[simp, grind =]
theorem respectsPrecedenceOnList_iff {n : ℕ} {andPred : Fin (n + 1) → Finset (Fin (n + 1))}
    {L : List (Fin (n + 1))} :
    RespectsPrecedenceOnList andPred L ↔
      ∀ ⦃e s : Fin (n + 1)⦄, e ∈ L → s ∈ L → e ∈ andPred s → L.idxOf e < L.idxOf s :=
  Iff.rfl

theorem respectsPrecedenceOnList_nil {n : ℕ} (andPred : Fin (n + 1) → Finset (Fin (n + 1))) :
    RespectsPrecedenceOnList andPred [] := by
  simp [RespectsPrecedenceOnList]

private lemma idxOf_lt_of_sublist_nodup {α : Type*} [DecidableEq α]
    {sub L : List α} (hsub : sub <+ L) (hnodup : L.Nodup) {e s : α}
    (he : e ∈ sub) (hs : s ∈ sub) (hlt : L.idxOf e < L.idxOf s) :
    sub.idxOf e < sub.idxOf s := by
  induction hsub with
  | slnil => simp at he
  | @cons l₁ l₂ a hsub ih =>
    rcases List.nodup_cons.mp hnodup with ⟨haL₂, hnodup₂⟩
    have hene : e ≠ a := fun h ↦ haL₂ (h ▸ hsub.subset he)
    have hsne : s ≠ a := fun h ↦ haL₂ (h ▸ hsub.subset hs)
    rw [List.idxOf_cons_ne _ hene.symm, List.idxOf_cons_ne _ hsne.symm] at hlt
    exact ih hnodup₂ he hs (Nat.lt_of_succ_lt_succ hlt)
  | @cons_cons l₁ l₂ a hsub ih =>
    rcases List.nodup_cons.mp hnodup with ⟨haL₂, hnodup₂⟩
    by_cases hea : e = a
    · subst hea
      have hsne : s ≠ e := by
        intro hse
        subst hse
        exact Nat.lt_irrefl _ hlt
      rcases List.mem_cons.mp hs with rfl | hs₁
      · exact (hsne rfl).elim
      · rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hsne.symm]
        exact Nat.zero_lt_succ _
    · rcases List.mem_cons.mp he with rfl | he₁
      · exact (hea rfl).elim
      · by_cases hsa : s = a
        · subst hsa
          rw [List.idxOf_cons_self] at hlt
          exact (Nat.not_lt_zero _ hlt).elim
        · rcases List.mem_cons.mp hs with rfl | hs₁
          · exact (hsa rfl).elim
          · rw [List.idxOf_cons_ne _ (Ne.symm hea), List.idxOf_cons_ne _ (Ne.symm hsa)] at hlt ⊢
            exact Nat.succ_lt_succ (ih hnodup₂ he₁ hs₁ (Nat.lt_of_succ_lt_succ hlt))

/-- Any sublist of a duplicate-free precedence-respecting list also respects `andPred`. -/
theorem RespectsPrecedenceOnList.sublist {n : ℕ} {andPred : Fin (n + 1) → Finset (Fin (n + 1))}
    {sub L : List (Fin (n + 1))} (hL : RespectsPrecedenceOnList andPred L)
    (hnodup : L.Nodup) (hsub : sub <+ L) :
    RespectsPrecedenceOnList andPred sub := by
  intro e s he hs hes
  exact idxOf_lt_of_sublist_nodup hsub hnodup he hs
    (hL (hsub.subset he) (hsub.subset hs) hes)

/-- Filtering a duplicate-free precedence-respecting list preserves `RespectsPrecedenceOnList`. -/
theorem RespectsPrecedenceOnList.filter {n : ℕ} {andPred : Fin (n + 1) → Finset (Fin (n + 1))}
    {L : List (Fin (n + 1))} (hL : RespectsPrecedenceOnList andPred L)
    (hnodup : L.Nodup) (p : Fin (n + 1) → Bool) :
    RespectsPrecedenceOnList andPred (L.filter p) :=
  hL.sublist hnodup List.filter_sublist

private lemma exists_minimal_in_finset {n : ℕ}
    {andPred : Fin (n + 1) → Finset (Fin (n + 1))} (hAcyc : IsAcyclicAndPred andPred)
    {S : Finset (Fin (n + 1))} (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, ¬ Relation.TransGen (fun a b ↦ a ∈ andPred b) x m := by
  classical
  by_contra hNoMin
  push Not at hNoMin
  let R := fun a b : Fin (n + 1) ↦ Relation.TransGen (fun u v ↦ u ∈ andPred v) a b
  have hStep : ∀ y : S, ∃ x : S, R x.1 y.1 := by
    intro ⟨y, hy⟩
    obtain ⟨x, hx, hxy⟩ := hNoMin y hy
    exact ⟨⟨x, hx⟩, hxy⟩
  choose f hf using hStep
  rcases hS with ⟨s₀, hs₀⟩
  let g : ℕ → S := fun k ↦ f^[k] ⟨s₀, hs₀⟩
  have hIter : ∀ d k, d ≠ 0 → R (g (k + d)).1 (g k).1 := by
    intro d
    induction d with
    | zero => intro _ hd; exact (hd rfl).elim
    | succ d ih =>
      intro k _
      by_cases hd0 : d = 0
      · subst hd0
        change R (f^[k + 1] ⟨s₀, hs₀⟩).1 (f^[k] ⟨s₀, hs₀⟩).1
        rw [Function.iterate_succ_apply']
        exact hf (f^[k] ⟨s₀, hs₀⟩)
      · have h1 : R (g (k + d + 1)).1 (g (k + d)).1 := by
          change R (f^[k + d + 1] ⟨s₀, hs₀⟩).1 (f^[k + d] ⟨s₀, hs₀⟩).1
          rw [Function.iterate_succ_apply']
          exact hf (f^[k + d] ⟨s₀, hs₀⟩)
        have h2 : R (g (k + d)).1 (g k).1 := ih k hd0
        have hEq : k + (d + 1) = k + d + 1 := by omega
        rw [hEq]
        exact Relation.TransGen.trans h1 h2
  let gFin : Fin (Fintype.card S + 1) → S := fun t ↦ g t.1
  have hNotInj : ¬ Function.Injective gFin := by
    intro hInj
    have hle := Fintype.card_le_of_injective gFin hInj
    simp at hle
  rw [Function.Injective] at hNotInj
  push Not at hNotInj
  obtain ⟨t₁, t₂, hEq, hNe⟩ := hNotInj
  have hValNe : t₁.1 ≠ t₂.1 := Fin.val_ne_of_ne hNe
  wlog hlt : t₁.1 < t₂.1 generalizing t₁ t₂
  · exact this t₂ t₁ hEq.symm hNe.symm hValNe.symm
      (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) hValNe.symm)
  have hd : t₂.1 - t₁.1 ≠ 0 := by omega
  have hAdd : t₁.1 + (t₂.1 - t₁.1) = t₂.1 := by omega
  have hCycle : R (g t₂.1).1 (g t₁.1).1 := by
    rw [← hAdd]
    exact hIter (t₂.1 - t₁.1) t₁.1 hd
  have hValEq : (g t₂.1).1 = (g t₁.1).1 := congrArg Subtype.val hEq.symm
  rw [hValEq] at hCycle
  exact hAcyc.2.2 (g t₁.1).1 hCycle

private lemma exists_topological_list_on_finset {n : ℕ}
    {andPred : Fin (n + 1) → Finset (Fin (n + 1))} (hAcyc : IsAcyclicAndPred andPred) :
    ∀ k : ℕ, ∀ S : Finset (Fin (n + 1)), S.card = k → 0 ∉ S →
      ∃ L : List (Fin (n + 1)),
        L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ S) ∧ L.length = k ∧
        ∀ ⦃a b : Fin (n + 1)⦄, a ∈ L → b ∈ L →
          Relation.TransGen (fun u v ↦ u ∈ andPred v) a b → L.idxOf a < L.idxOf b := by
  intro k
  induction k with
  | zero =>
    intro S hcard _
    refine ⟨[], List.nodup_nil, ?_, rfl, ?_⟩
    · intro x
      rw [Finset.card_eq_zero.mp hcard]
      simp
    · intro a _ ha
      simp at ha
  | succ k ih =>
    intro S hcard h0S
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hmS, hmMin⟩ := exists_minimal_in_finset hAcyc hS
    let S' := S.erase m
    have hcard' : S'.card = k := by
      rw [Finset.card_erase_of_mem hmS, hcard]
      omega
    have h0S' : 0 ∉ S' := fun h0 ↦ h0S (Finset.mem_of_mem_erase h0)
    obtain ⟨L', hNodup', hMem', hLen', hOrd'⟩ := ih S' hcard' h0S'
    have hmNotL' : m ∉ L' := by
      rw [hMem']
      exact Finset.notMem_erase m S
    refine ⟨m :: L', List.nodup_cons.mpr ⟨hmNotL', hNodup'⟩, ?_, ?_, ?_⟩
    · intro x
      rw [List.mem_cons, hMem', Finset.mem_erase]
      by_cases hxm : x = m
      · subst hxm
        simp [hmS]
      · simp [hxm]
    · simp [hLen']
    · intro a b ha hb hab
      have haS : a ∈ S := by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact hmS
        · exact Finset.mem_of_mem_erase ((hMem' a).mp ha')
      have hbm : b ≠ m := by
        intro hbm
        subst hbm
        exact hmMin a haS hab
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact (hbm rfl).elim
      · by_cases ham : a = m
        · subst ham
          rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hbm.symm]
          exact Nat.zero_lt_succ _
        · rcases List.mem_cons.mp ha with rfl | ha'
          · exact (ham rfl).elim
          · rw [List.idxOf_cons_ne _ (Ne.symm ham), List.idxOf_cons_ne _ (Ne.symm hbm)]
            exact Nat.succ_lt_succ (hOrd' ha' hb' hab)

/-- Every acyclic AND-precedence relation on `Fin (n + 1)` admits a duplicate-free topological
ordering of all `n` customer nodes that strictly preserves the transitive precedence relation (and
in particular satisfies `RespectsPrecedenceOnList`). -/
theorem IsAcyclicAndPred.exists_topological_list {n : ℕ}
    {andPred : Fin (n + 1) → Finset (Fin (n + 1))} (hAcyc : IsAcyclicAndPred andPred) :
    ∃ L : List (Fin (n + 1)),
      0 ∉ L ∧ L.Nodup ∧ (∀ j ≠ 0, j ∈ L) ∧ L.length = n ∧
      RespectsPrecedenceOnList andPred L ∧
      ∀ ⦃a b : Fin (n + 1)⦄, a ∈ L → b ∈ L →
        Relation.TransGen (fun x y ↦ x ∈ andPred y) a b → L.idxOf a < L.idxOf b := by
  obtain ⟨L, hNodup, hMem, hLen, hTrans⟩ :=
    exists_topological_list_on_finset hAcyc n (customerFinset n) (card_customerFinset n) (by simp)
  refine ⟨L, ?_, hNodup, ?_, hLen, ?_, hTrans⟩
  · rw [hMem]
    simp
  · intro j hj
    rw [hMem, mem_customerFinset_iff]
    exact hj
  · intro e s he hs hes
    exact hTrans he hs (Relation.TransGen.single hes)

/-- A matrix `pm` over `Fin (n + 1)` is a strictly upper-triangular binary precedence matrix (`PM`)
when all entries lie in `{0, 1}`, row `0` (depot) vanishes, and `pm i j = 0` whenever `j ≤ i`. -/
def IsUpperTriangularPM {n : ℕ} (pm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ) : Prop :=
  (∀ i j, pm i j = 0 ∨ pm i j = 1) ∧ (∀ j, pm 0 j = 0) ∧ ∀ i j, j ≤ i → pm i j = 0

theorem isUpperTriangularPM_def {n : ℕ} (pm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ) :
    IsUpperTriangularPM pm =
      ((∀ i j, pm i j = 0 ∨ pm i j = 1) ∧ (∀ j, pm 0 j = 0) ∧ ∀ i j, j ≤ i → pm i j = 0) :=
  rfl

@[simp, grind =]
theorem isUpperTriangularPM_iff {n : ℕ} {pm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ} :
    IsUpperTriangularPM pm ↔
      (∀ i j, pm i j = 0 ∨ pm i j = 1) ∧ (∀ j, pm 0 j = 0) ∧ ∀ i j, j ≤ i → pm i j = 0 :=
  Iff.rfl

/-- Predecessor set `AND_j = {i | pm i j = 1}` induced by a binary precedence matrix `pm`. -/
def andPredOfPM {n : ℕ} (pm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ)
    (j : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i ↦ pm i j = 1)

theorem andPredOfPM_def {n : ℕ} (pm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ)
    (j : Fin (n + 1)) :
    andPredOfPM pm j = Finset.univ.filter (fun i ↦ pm i j = 1) :=
  rfl

@[simp, grind =]
theorem mem_andPredOfPM_iff {n : ℕ} {pm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ}
    {i j : Fin (n + 1)} :
    i ∈ andPredOfPM pm j ↔ pm i j = 1 := by
  simp [andPredOfPM]

private lemma lt_of_transGen_andPredOfPM {n : ℕ} {pm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ}
    (hpm : IsUpperTriangularPM pm) {a b : Fin (n + 1)}
    (hab : Relation.TransGen (fun u v ↦ u ∈ andPredOfPM pm v) a b) :
    a < b := by
  induction hab with
  | @single b h1 =>
    rw [mem_andPredOfPM_iff] at h1
    by_contra hnotlt
    have hle : b ≤ a := le_of_not_gt hnotlt
    have h0 := hpm.2.2 a b hle
    omega
  | @tail b c _ hstep ih =>
    rw [mem_andPredOfPM_iff] at hstep
    have hlt2 : b < c := by
      by_contra hnotlt
      have hle : c ≤ b := le_of_not_gt hnotlt
      have h0 := hpm.2.2 b c hle
      omega
    exact lt_trans ih hlt2

/-- Every strictly upper-triangular binary precedence matrix induces an acyclic AND-precedence
relation on `Fin (n + 1)` excluding the depot `0`. -/
theorem IsUpperTriangularPM.isAcyclicAndPred {n : ℕ} {pm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ}
    (hpm : IsUpperTriangularPM pm) :
    IsAcyclicAndPred (andPredOfPM pm) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    simp only [mem_andPredOfPM_iff, Finset.notMem_empty, iff_false]
    have h0 : pm i 0 = 0 := hpm.2.2 i 0 (Fin.zero_le i)
    omega
  · intro j
    simp only [mem_andPredOfPM_iff]
    have h0 : pm 0 j = 0 := hpm.2.1 j
    omega
  · intro i hi
    exact lt_irrefl i (lt_of_transGen_andPredOfPM hpm hi)

/-! ### 3. Well-Formed, Metric, and Planar Euclidean Instances -/

/-- A routing instance `I` is well-formed when it allows at least one trip, has nonnegative
capacity and customer demands, zero depot demand, zero self-loop travel costs, nonnegative travel
costs, and an acyclic AND-precedence relation. -/
def IsWellFormedInstance {n : ℕ} (I : RoutingInstance n) : Prop :=
  0 < I.maxTrips ∧ 0 ≤ I.capacity ∧ I.demand 0 = 0 ∧ (∀ i ≠ 0, 0 ≤ I.demand i) ∧
    (∀ i, I.cost i i = 0) ∧ (∀ i j, 0 ≤ I.cost i j) ∧ IsAcyclicAndPred I.andPred

theorem isWellFormedInstance_def {n : ℕ} (I : RoutingInstance n) :
    IsWellFormedInstance I =
      (0 < I.maxTrips ∧ 0 ≤ I.capacity ∧ I.demand 0 = 0 ∧ (∀ i ≠ 0, 0 ≤ I.demand i) ∧
        (∀ i, I.cost i i = 0) ∧ (∀ i j, 0 ≤ I.cost i j) ∧ IsAcyclicAndPred I.andPred) :=
  rfl

@[simp, grind =]
theorem isWellFormedInstance_iff {n : ℕ} {I : RoutingInstance n} :
    IsWellFormedInstance I ↔
      0 < I.maxTrips ∧ 0 ≤ I.capacity ∧ I.demand 0 = 0 ∧ (∀ i ≠ 0, 0 ≤ I.demand i) ∧
        (∀ i, I.cost i i = 0) ∧ (∀ i j, 0 ≤ I.cost i j) ∧ IsAcyclicAndPred I.andPred :=
  Iff.rfl

/-- A routing instance `I` is metric when it is well-formed and its travel cost matrix is symmetric
and satisfies the triangle inequality. -/
def IsMetricInstance {n : ℕ} (I : RoutingInstance n) : Prop :=
  IsWellFormedInstance I ∧ (∀ i j, I.cost i j = I.cost j i) ∧
    ∀ i j k, I.cost i k ≤ I.cost i j + I.cost j k

theorem isMetricInstance_def {n : ℕ} (I : RoutingInstance n) :
    IsMetricInstance I =
      (IsWellFormedInstance I ∧ (∀ i j, I.cost i j = I.cost j i) ∧
        ∀ i j k, I.cost i k ≤ I.cost i j + I.cost j k) :=
  rfl

@[simp, grind =]
theorem isMetricInstance_iff {n : ℕ} {I : RoutingInstance n} :
    IsMetricInstance I ↔
      IsWellFormedInstance I ∧ (∀ i j, I.cost i j = I.cost j i) ∧
        ∀ i j k, I.cost i k ≤ I.cost i j + I.cost j k :=
  Iff.rfl

/-- Planar point `(x, y)` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def euclideanPoint (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

theorem euclideanPoint_def (x y : ℝ) :
    euclideanPoint x y = WithLp.toLp 2 ![x, y] :=
  rfl

/-- Exact Euclidean travel cost `dist (pts i) (pts j)` between planar node locations. -/
noncomputable def euclideanCost {n : ℕ} (pts : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (i j : Fin (n + 1)) : ℝ :=
  dist (pts i) (pts j)

theorem euclideanCost_def {n : ℕ} (pts : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    euclideanCost pts = fun i j ↦ dist (pts i) (pts j) :=
  rfl

@[simp, grind =]
theorem euclideanCost_apply {n : ℕ} (pts : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (i j : Fin (n + 1)) :
    euclideanCost pts i j = dist (pts i) (pts j) :=
  rfl

theorem euclideanCost_self {n : ℕ} (pts : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (i : Fin (n + 1)) :
    euclideanCost pts i i = 0 :=
  dist_self (pts i)

theorem euclideanCost_nonneg {n : ℕ} (pts : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (i j : Fin (n + 1)) :
    0 ≤ euclideanCost pts i j :=
  dist_nonneg

theorem euclideanCost_symm {n : ℕ} (pts : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (i j : Fin (n + 1)) :
    euclideanCost pts i j = euclideanCost pts j i :=
  dist_comm (pts i) (pts j)

theorem euclideanCost_triangle {n : ℕ} (pts : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (i j k : Fin (n + 1)) :
    euclideanCost pts i k ≤ euclideanCost pts i j + euclideanCost pts j k :=
  dist_triangle (pts i) (pts j) (pts k)

/-- Explicit coordinate formula `√((x₁ - x₂)^2 + (y₁ - y₂)^2)` for the Euclidean distance between
two planar points constructed via `euclideanPoint`. -/
theorem dist_euclideanPoint (x₁ y₁ x₂ y₂ : ℝ) :
    dist (euclideanPoint x₁ y₁) (euclideanPoint x₂ y₂) =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [euclideanPoint, euclideanPoint, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

/-- Coordinate formula for `euclideanCost` when two node locations are given via
`euclideanPoint`. -/
theorem euclideanCost_euclideanPoint {n : ℕ} (pts : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    {i j : Fin (n + 1)} {x₁ y₁ x₂ y₂ : ℝ}
    (hi : pts i = euclideanPoint x₁ y₁) (hj : pts j = euclideanPoint x₂ y₂) :
    euclideanCost pts i j = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [euclideanCost_apply, hi, hj, dist_euclideanPoint]

/-- Nearest-integer rounded Euclidean travel cost `⌊dist (pts i) (pts j) + 1 / 2⌋` used in the
paper's instance generation protocol. -/
noncomputable def roundedEuclideanCost {n : ℕ} (pts : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (i j : Fin (n + 1)) : ℝ :=
  (⌊dist (pts i) (pts j) + 1 / 2⌋ : ℝ)

theorem roundedEuclideanCost_def {n : ℕ} (pts : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    roundedEuclideanCost pts = fun i j ↦ (⌊dist (pts i) (pts j) + 1 / 2⌋ : ℝ) :=
  rfl

@[simp, grind =]
theorem roundedEuclideanCost_apply {n : ℕ} (pts : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (i j : Fin (n + 1)) :
    roundedEuclideanCost pts i j = (⌊dist (pts i) (pts j) + 1 / 2⌋ : ℝ) :=
  rfl

/-- Whenever the Euclidean distance between `pts i` and `pts j` is an integer `k`, the rounded
Euclidean travel cost equals the exact Euclidean travel cost. -/
theorem roundedEuclideanCost_eq_of_int_dist {n : ℕ}
    (pts : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) {i j : Fin (n + 1)} {k : ℤ}
    (hk : dist (pts i) (pts j) = (k : ℝ)) :
    roundedEuclideanCost pts i j = dist (pts i) (pts j) := by
  rw [roundedEuclideanCost_apply, hk]
  have hfloor : ⌊(k : ℝ) + 1 / 2⌋ = k := by
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  rw [hfloor]

/-! ### 4. Single-Trip and Multi-Trip Combinatorial Routing Semantics -/

/-- Total customer demand `(route.map d).sum` along a single-trip customer visit sequence. -/
def tripDemand {n : ℕ} (d : Fin (n + 1) → ℝ) (route : List (Fin (n + 1))) : ℝ :=
  (route.map d).sum

theorem tripDemand_def {n : ℕ} (d : Fin (n + 1) → ℝ) (route : List (Fin (n + 1))) :
    tripDemand d route = (route.map d).sum :=
  rfl

@[simp, grind =]
theorem tripDemand_nil {n : ℕ} (d : Fin (n + 1) → ℝ) :
    tripDemand d [] = 0 :=
  rfl

@[simp, grind =]
theorem tripDemand_cons {n : ℕ} (d : Fin (n + 1) → ℝ) (v : Fin (n + 1))
    (vs : List (Fin (n + 1))) :
    tripDemand d (v :: vs) = d v + tripDemand d vs := by
  simp [tripDemand]

@[simp, grind =]
theorem tripDemand_append {n : ℕ} (d : Fin (n + 1) → ℝ)
    (L₁ L₂ : List (Fin (n + 1))) :
    tripDemand d (L₁ ++ L₂) = tripDemand d L₁ + tripDemand d L₂ := by
  simp [tripDemand]

/-- Internal arc-chain travel cost along consecutive vertices of a list. -/
def chainCost {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ) : List (Fin (n + 1)) → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => c a b + chainCost c (b :: rest)

theorem chainCost_def {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∀ L : List (Fin (n + 1)),
      chainCost c L =
        match L with
        | [] => 0
        | [_] => 0
        | a :: b :: rest => c a b + chainCost c (b :: rest)
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

@[simp, grind =]
theorem chainCost_nil {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ) :
    chainCost c [] = 0 :=
  rfl

@[simp, grind =]
theorem chainCost_singleton {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ) (v : Fin (n + 1)) :
    chainCost c [v] = 0 :=
  rfl

@[simp, grind =]
theorem chainCost_cons_cons {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    (a b : Fin (n + 1)) (rest : List (Fin (n + 1))) :
    chainCost c (a :: b :: rest) = c a b + chainCost c (b :: rest) :=
  rfl

private lemma chainCost_nonneg {n : ℕ} {c : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hc : ∀ i j, 0 ≤ c i j) : ∀ L : List (Fin (n + 1)), 0 ≤ chainCost c L
  | [] => le_rfl
  | [_] => le_rfl
  | a :: b :: rest => add_nonneg (hc a b) (chainCost_nonneg hc (b :: rest))

private lemma chainCost_append_cons {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∀ (L₁ : List (Fin (n + 1))) (hL₁ : L₁ ≠ []) (x : Fin (n + 1)) (L₂ : List (Fin (n + 1))),
      chainCost c (L₁ ++ x :: L₂) =
        chainCost c L₁ + c (L₁.getLast hL₁) x + chainCost c (x :: L₂)
  | [], hL₁, _, _ => (hL₁ rfl).elim
  | [a], _, x, L₂ => by simp
  | a :: b :: rest, _, x, L₂ => by
    have hne : b :: rest ≠ [] := List.cons_ne_nil b rest
    have ih := chainCost_append_cons c (b :: rest) hne x L₂
    simp only [List.cons_append, chainCost_cons_cons, List.getLast_cons hne] at ih ⊢
    linarith

/-- Single-trip travel cost starting and ending at depot `0`: zero for an unused (`[]`) trip, and
`c 0 v + chainCost c (v :: vs) + c (last (v :: vs)) 0` for a nonempty customer route `v :: vs`. -/
def tripCost {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ) : List (Fin (n + 1)) → ℝ
  | [] => 0
  | v :: vs => c 0 v + chainCost c (v :: vs) + c ((v :: vs).getLast (by simp)) 0

theorem tripCost_def {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∀ route : List (Fin (n + 1)),
      tripCost c route =
        match route with
        | [] => 0
        | v :: vs => c 0 v + chainCost c (v :: vs) + c ((v :: vs).getLast (by simp)) 0
  | [] => rfl
  | _ :: _ => rfl

@[simp, grind =]
theorem tripCost_nil {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ) :
    tripCost c [] = 0 :=
  rfl

@[simp, grind =]
theorem tripCost_singleton {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ) (v : Fin (n + 1)) :
    tripCost c [v] = c 0 v + c v 0 := by
  simp [tripCost]

@[simp, grind =]
theorem tripCost_cons_cons {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    (a b : Fin (n + 1)) (rest : List (Fin (n + 1))) :
    tripCost c (a :: b :: rest) =
      c 0 a + c a b + chainCost c (b :: rest) + c ((b :: rest).getLast (by simp)) 0 := by
  simp only [tripCost, chainCost_cons_cons, List.getLast_cons (List.cons_ne_nil b rest)]
  ring

/-- Nonnegative arc costs imply nonnegative single-trip travel cost. -/
theorem tripCost_nonneg {n : ℕ} {c : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hc : ∀ i j, 0 ≤ c i j) (route : List (Fin (n + 1))) :
    0 ≤ tripCost c route := by
  cases route with
  | nil => simp
  | cons v vs =>
    simp only [tripCost]
    exact add_nonneg (add_nonneg (hc 0 v) (chainCost_nonneg hc (v :: vs))) (hc _ 0)

private lemma tripCost_eq_chainCost_framed {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    {route : List (Fin (n + 1))} (hNe : route ≠ []) :
    tripCost c route = chainCost c (0 :: route ++ [0]) := by
  cases route with
  | nil => exact (hNe rfl).elim
  | cons v vs =>
    have h1 : v :: vs ≠ [] := List.cons_ne_nil v vs
    have happ := chainCost_append_cons c (v :: vs) h1 0 []
    have hcons : (0 :: (v :: vs) ++ [0]) = 0 :: v :: (vs ++ [0]) := rfl
    have happ' : (v :: vs ++ [0]) = v :: (vs ++ [0]) := rfl
    rw [happ'] at happ
    rw [hcons, chainCost_cons_cons, happ, chainCost_singleton, tripCost]
    ring

/-- Exact walk-insertion / walk-erasure identity: inserting customer `i` between prefix `L₁` and
suffix `L₂` of a nonempty route `L₁ ++ L₂` replaces the arc `(g, o)` from the predecessor
`g = (0 :: L₁).getLast _` to the successor `o = (L₂ ++ [0]).head _` by `(g, i)` and `(i, o)`. -/
theorem tripCost_insert_identity {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    (L₁ L₂ : List (Fin (n + 1))) (hNe : L₁ ++ L₂ ≠ []) (i : Fin (n + 1)) :
    let g := (0 :: L₁).getLast (by simp)
    let o := (L₂ ++ [0]).head (by simp)
    tripCost c (L₁ ++ i :: L₂) + c g o = tripCost c (L₁ ++ L₂) + c g i + c i o := by
  intro g o
  have hNeIns : L₁ ++ i :: L₂ ≠ [] := by simp
  rw [tripCost_eq_chainCost_framed c hNeIns, tripCost_eq_chainCost_framed c hNe]
  have h0L₁ : 0 :: L₁ ≠ [] := List.cons_ne_nil 0 L₁
  have hL₂0 : L₂ ++ [0] ≠ [] := by simp
  obtain ⟨o', tail, hL₂eq⟩ := List.exists_cons_of_ne_nil hL₂0
  have ho : o = o' := by
    change (L₂ ++ [0]).head (by simp) = o'
    simp [hL₂eq]
  have hSplit1 : (0 :: (L₁ ++ i :: L₂) ++ [0]) = (0 :: L₁) ++ i :: (L₂ ++ [0]) := by simp
  have hSplit2 : (0 :: (L₁ ++ L₂) ++ [0]) = (0 :: L₁) ++ (L₂ ++ [0]) := by simp
  rw [hSplit1, hSplit2, hL₂eq, ho]
  rw [chainCost_append_cons c (0 :: L₁) h0L₁ i (o' :: tail)]
  rw [chainCost_append_cons c (0 :: L₁) h0L₁ o' tail]
  simp only [chainCost_cons_cons]
  change chainCost c (0 :: L₁) + c g i + (c i o' + chainCost c (o' :: tail)) + c g o' =
    chainCost c (0 :: L₁) + c g o' + chainCost c (o' :: tail) + c g i + c i o'
  ring

private lemma chainCost_framed_sublist_le {n : ℕ} {c : Fin (n + 1) → Fin (n + 1) → ℝ}
    (htri : ∀ i j k, c i k ≤ c i j + c j k) :
    ∀ {l₁ l₂ : List (Fin (n + 1))} (_ : l₁ <+ l₂) (u v : Fin (n + 1)),
      chainCost c (u :: l₁ ++ [v]) ≤ chainCost c (u :: l₂ ++ [v]) := by
  intro l₁ l₂ hsub
  induction hsub with
  | slnil => intro u v; exact le_rfl
  | @cons l₁ l₂ a _ ih =>
    intro u v
    have ih1 := ih a v
    obtain ⟨w, tail, hEq⟩ := List.exists_cons_of_ne_nil (by simp : l₁ ++ [v] ≠ [])
    have hL : (u :: l₁ ++ [v]) = u :: w :: tail := by simp [hEq]
    have hM : (a :: l₁ ++ [v]) = a :: w :: tail := by simp [hEq]
    obtain ⟨w₂, tail₂, hEq₂⟩ := List.exists_cons_of_ne_nil (by simp : l₂ ++ [v] ≠ [])
    have hR₁ : (a :: l₂ ++ [v]) = a :: w₂ :: tail₂ := by simp [hEq₂]
    have hR₂ : (u :: (a :: l₂) ++ [v]) = u :: a :: w₂ :: tail₂ := by simp [hEq₂]
    rw [hL, hR₂]
    rw [hM, hR₁] at ih1
    simp only [chainCost_cons_cons] at ih1 ⊢
    linarith [htri u a w]
  | @cons_cons l₁ l₂ a _ ih =>
    intro u v
    have ih1 := ih a v
    obtain ⟨w₁, tail₁, hEq₁⟩ := List.exists_cons_of_ne_nil (by simp : l₁ ++ [v] ≠ [])
    obtain ⟨w₂, tail₂, hEq₂⟩ := List.exists_cons_of_ne_nil (by simp : l₂ ++ [v] ≠ [])
    have hL : (u :: (a :: l₁) ++ [v]) = u :: a :: w₁ :: tail₁ := by simp [hEq₁]
    have hR : (u :: (a :: l₂) ++ [v]) = u :: a :: w₂ :: tail₂ := by simp [hEq₂]
    have hL' : (a :: l₁ ++ [v]) = a :: w₁ :: tail₁ := by simp [hEq₁]
    have hR' : (a :: l₂ ++ [v]) = a :: w₂ :: tail₂ := by simp [hEq₂]
    rw [hL, hR]
    rw [hL', hR'] at ih1
    simp only [chainCost_cons_cons] at ih1 ⊢
    linarith

/-- Under nonnegative arc costs satisfying the triangle inequality, single-trip travel cost is
monotone with respect to taking sublists (`sub <+ full`). -/
theorem tripCost_sublist_le {n : ℕ} {c : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hnonneg : ∀ i j, 0 ≤ c i j)
    (htri : ∀ i j k, c i k ≤ c i j + c j k)
    {sub full : List (Fin (n + 1))} (hsub : sub <+ full) :
    tripCost c sub ≤ tripCost c full := by
  cases sub with
  | nil =>
    rw [tripCost_nil]
    exact tripCost_nonneg hnonneg full
  | cons x xs =>
    have hNeSub : x :: xs ≠ [] := List.cons_ne_nil x xs
    have hNeFull : full ≠ [] := by
      intro hnil
      rw [hnil] at hsub
      cases hsub
    rw [tripCost_eq_chainCost_framed c hNeSub, tripCost_eq_chainCost_framed c hNeFull]
    exact chainCost_framed_sublist_le htri hsub 0 0

/-- Global customer visit sequence `(List.ofFn trips).flatten` obtained by concatenating the `p`
sequential vehicle trips in order. -/
def globalVisitList {n p : ℕ} (trips : Fin p → List (Fin (n + 1))) : List (Fin (n + 1)) :=
  (List.ofFn trips).flatten

theorem globalVisitList_def {n p : ℕ} (trips : Fin p → List (Fin (n + 1))) :
    globalVisitList trips = (List.ofFn trips).flatten :=
  rfl

@[simp, grind =]
theorem mem_globalVisitList_iff {n p : ℕ} {trips : Fin p → List (Fin (n + 1))}
    {v : Fin (n + 1)} :
    v ∈ globalVisitList trips ↔ ∃ r : Fin p, v ∈ trips r := by
  simp [globalVisitList]

/-- Combinatorial feasibility of a multi-trip schedule `trips : Fin I.maxTrips → List (Fin (n + 1))`
for `I : RoutingInstance n`:
1. no trip visits the depot `0` as an intermediate customer;
2. every customer node `j ≠ 0` is visited at most once (`Nodup`) and at least once across all trips;
3. each trip's total demand is at most `I.capacity`;
4. nonempty trips form an initial prefix of `Fin I.maxTrips` (if trip `r` is used and `r' < r`,
   then trip `r'` is also used);
5. the global visit sequence respects all AND-type precedence constraints within and among trips. -/
def IsFeasibleSchedule {n : ℕ} (I : RoutingInstance n)
    (trips : Fin I.maxTrips → List (Fin (n + 1))) : Prop :=
  (∀ r, ∀ v ∈ trips r, v ≠ 0) ∧
    (globalVisitList trips).Nodup ∧
    (∀ j ≠ 0, j ∈ globalVisitList trips) ∧
    (∀ r, tripDemand I.demand (trips r) ≤ I.capacity) ∧
    (∀ r' r : Fin I.maxTrips, r' < r → trips r ≠ [] → trips r' ≠ []) ∧
    RespectsPrecedenceOnList I.andPred (globalVisitList trips)

theorem isFeasibleSchedule_def {n : ℕ} (I : RoutingInstance n)
    (trips : Fin I.maxTrips → List (Fin (n + 1))) :
    IsFeasibleSchedule I trips =
      ((∀ r, ∀ v ∈ trips r, v ≠ 0) ∧
        (globalVisitList trips).Nodup ∧
        (∀ j ≠ 0, j ∈ globalVisitList trips) ∧
        (∀ r, tripDemand I.demand (trips r) ≤ I.capacity) ∧
        (∀ r' r : Fin I.maxTrips, r' < r → trips r ≠ [] → trips r' ≠ []) ∧
        RespectsPrecedenceOnList I.andPred (globalVisitList trips)) :=
  rfl

@[simp, grind =]
theorem isFeasibleSchedule_iff {n : ℕ} {I : RoutingInstance n}
    {trips : Fin I.maxTrips → List (Fin (n + 1))} :
    IsFeasibleSchedule I trips ↔
      (∀ r, ∀ v ∈ trips r, v ≠ 0) ∧
        (globalVisitList trips).Nodup ∧
        (∀ j ≠ 0, j ∈ globalVisitList trips) ∧
        (∀ r, tripDemand I.demand (trips r) ≤ I.capacity) ∧
        (∀ r' r : Fin I.maxTrips, r' < r → trips r ≠ [] → trips r' ≠ []) ∧
        RespectsPrecedenceOnList I.andPred (globalVisitList trips) :=
  Iff.rfl

private lemma sublist_globalVisitList {n p : ℕ} (trips : Fin p → List (Fin (n + 1)))
    (r : Fin p) : trips r <+ globalVisitList trips := by
  rw [globalVisitList]
  exact List.sublist_flatten_of_mem (List.mem_ofFn.mpr ⟨r, rfl⟩)

/-- Every individual trip in a feasible schedule is duplicate-free. -/
theorem IsFeasibleSchedule.nodup_trip {n : ℕ} {I : RoutingInstance n}
    {trips : Fin I.maxTrips → List (Fin (n + 1))} (h : IsFeasibleSchedule I trips)
    (r : Fin I.maxTrips) :
    (trips r).Nodup :=
  h.2.1.sublist (sublist_globalVisitList trips r)

private lemma idxOf_append_of_mem_left {α : Type*} [DecidableEq α]
    {L₁ L₂ : List α} {x : α} (hx : x ∈ L₁) :
    (L₁ ++ L₂).idxOf x = L₁.idxOf x :=
  List.idxOf_append_of_mem hx

private lemma idxOf_append_of_notMem_left {α : Type*} [DecidableEq α]
    {L₁ L₂ : List α} {x : α} (hx : x ∉ L₁) :
    (L₁ ++ L₂).idxOf x = L₁.length + L₂.idxOf x := by
  induction L₁ with
  | nil => simp
  | cons a as ih =>
    have hxa : x ≠ a := fun h ↦ hx (h ▸ List.mem_cons_self)
    have hxas : x ∉ as := fun h ↦ hx (List.mem_cons_of_mem a h)
    simp only [List.cons_append, List.idxOf_cons_ne _ hxa.symm, ih hxas, List.length_cons]
    omega

private lemma globalVisitList_split {n p : ℕ} (trips : Fin p → List (Fin (n + 1)))
    (r : Fin p) :
    globalVisitList trips =
      ((List.ofFn trips).take r.1).flatten ++ trips r ++
        ((List.ofFn trips).drop (r.1 + 1)).flatten := by
  rw [globalVisitList]
  have hlt : r.1 < (List.ofFn trips).length := by simp
  have hsplit : List.ofFn trips =
      (List.ofFn trips).take r.1 ++ (List.ofFn trips)[r.1] :: (List.ofFn trips).drop (r.1 + 1) := by
    rw [List.cons_getElem_drop_succ, List.take_append_drop]
  conv_lhs => rw [hsplit]
  simp [List.flatten_append, List.append_assoc]

private lemma globalVisitList_idxOf_eq {n p : ℕ} {trips : Fin p → List (Fin (n + 1))}
    (hNodup : (globalVisitList trips).Nodup) {r : Fin p} {v : Fin (n + 1)} (hv : v ∈ trips r) :
    (globalVisitList trips).idxOf v =
      ((List.ofFn trips).take r.1).flatten.length + (trips r).idxOf v := by
  have hsplit := globalVisitList_split trips r
  rw [hsplit] at hNodup ⊢
  rw [List.append_assoc] at hNodup ⊢
  rcases List.nodup_append.mp hNodup with ⟨_, _, hDisj⟩
  have hvNotLeft : v ∉ ((List.ofFn trips).take r.1).flatten := by
    intro hvLeft
    exact hDisj v hvLeft v (List.mem_append_left _ hv) rfl
  rw [idxOf_append_of_notMem_left hvNotLeft, idxOf_append_of_mem_left hv]

private lemma prefix_flatten_length_lt {n p : ℕ} (trips : Fin p → List (Fin (n + 1)))
    {r₁ r₂ : Fin p} (hlt : r₁ < r₂) :
    ((List.ofFn trips).take r₁.1).flatten.length + (trips r₁).length ≤
      ((List.ofFn trips).take r₂.1).flatten.length := by
  have hle : r₁.1 + 1 ≤ r₂.1 := hlt
  have htake : (List.ofFn trips).take r₂.1 =
      (List.ofFn trips).take (r₁.1 + 1) ++
        ((List.ofFn trips).drop (r₁.1 + 1)).take (r₂.1 - (r₁.1 + 1)) := by
    rw [← List.take_add]
    congr 1
    omega
  have htake1 : (List.ofFn trips).take (r₁.1 + 1) =
      (List.ofFn trips).take r₁.1 ++ [trips r₁] := by
    rw [List.take_add_one]
    simp
  rw [htake, htake1, List.flatten_append, List.flatten_append]
  simp only [List.length_append, List.flatten_cons, List.flatten_nil, List.append_nil]
  omega

/-- Within- and among-trip characterization of `RespectsPrecedenceOnList`: for any duplicate-free
schedule `trips` (whose concatenated visit sequence `globalVisitList trips` has no duplicate nodes),
`globalVisitList trips` respects `andPred` if and only if for every pair of assigned nodes
`e ∈ trips r_e` and `s ∈ trips r_s` with `e ∈ andPred s`, either `r_e < r_s` (inter-trip
precedence) or `r_e = r_s` and `(trips r_s).idxOf e < (trips r_s).idxOf s` (intra-trip
precedence). -/
theorem respectsPrecedenceOnList_globalVisitList_iff {n p : ℕ}
    {andPred : Fin (n + 1) → Finset (Fin (n + 1))}
    {trips : Fin p → List (Fin (n + 1))}
    (hNodup : (globalVisitList trips).Nodup) :
    RespectsPrecedenceOnList andPred (globalVisitList trips) ↔
      ∀ (r_e r_s : Fin p) ⦃e s : Fin (n + 1)⦄,
        e ∈ trips r_e → s ∈ trips r_s → e ∈ andPred s →
          r_e < r_s ∨ (r_e = r_s ∧ (trips r_s).idxOf e < (trips r_s).idxOf s) := by
  constructor
  · intro hResp r_e r_s e s he hs hes
    have heGlob : e ∈ globalVisitList trips := mem_globalVisitList_iff.mpr ⟨r_e, he⟩
    have hsGlob : s ∈ globalVisitList trips := mem_globalVisitList_iff.mpr ⟨r_s, hs⟩
    have hIdx := hResp heGlob hsGlob hes
    rw [globalVisitList_idxOf_eq hNodup he, globalVisitList_idxOf_eq hNodup hs] at hIdx
    rcases lt_trichotomy r_e r_s with hlt | rfl | hgt
    · exact Or.inl hlt
    · exact Or.inr ⟨rfl, by omega⟩
    · exfalso
      have hpre := prefix_flatten_length_lt trips hgt
      have hsLen : (trips r_s).idxOf s < (trips r_s).length := List.idxOf_lt_length_of_mem hs
      omega
  · intro hCond e s heGlob hsGlob hes
    obtain ⟨r_e, he⟩ := mem_globalVisitList_iff.mp heGlob
    obtain ⟨r_s, hs⟩ := mem_globalVisitList_iff.mp hsGlob
    rw [globalVisitList_idxOf_eq hNodup he, globalVisitList_idxOf_eq hNodup hs]
    rcases hCond r_e r_s he hs hes with hlt | ⟨rfl, hIdx⟩
    · have hpre := prefix_flatten_length_lt trips hlt
      have heLen : (trips r_e).idxOf e < (trips r_e).length := List.idxOf_lt_length_of_mem he
      omega
    · omega

/-- Total travel cost `∑ r, tripCost c (trips r)` of a multi-trip schedule. -/
def scheduleCost {n p : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    (trips : Fin p → List (Fin (n + 1))) : ℝ :=
  ∑ r : Fin p, tripCost c (trips r)

theorem scheduleCost_def {n p : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    (trips : Fin p → List (Fin (n + 1))) :
    scheduleCost c trips = ∑ r : Fin p, tripCost c (trips r) :=
  rfl

@[simp, grind =]
theorem scheduleCost_apply {n p : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    (trips : Fin p → List (Fin (n + 1))) :
    scheduleCost c trips = ∑ r : Fin p, tripCost c (trips r) :=
  rfl

/-- Nonnegative arc costs imply nonnegative multi-trip schedule cost. -/
theorem scheduleCost_nonneg {n p : ℕ} {c : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hc : ∀ i j, 0 ≤ c i j) (trips : Fin p → List (Fin (n + 1))) :
    0 ≤ scheduleCost c trips :=
  Finset.sum_nonneg fun r _ ↦ tripCost_nonneg hc (trips r)

/-- Optimal multi-trip routing cost
`sInf (scheduleCost I.cost '' {trips | IsFeasibleSchedule I trips})`. -/
noncomputable def optimalRoutingCost {n : ℕ} (I : RoutingInstance n) : ℝ :=
  sInf (scheduleCost I.cost '' {trips | IsFeasibleSchedule I trips})

theorem optimalRoutingCost_def {n : ℕ} (I : RoutingInstance n) :
    optimalRoutingCost I =
      sInf (scheduleCost I.cost '' {trips | IsFeasibleSchedule I trips}) :=
  rfl

@[simp, grind =]
theorem optimalRoutingCost_apply {n : ℕ} (I : RoutingInstance n) :
    optimalRoutingCost I =
      sInf (scheduleCost I.cost '' {trips | IsFeasibleSchedule I trips}) :=
  rfl

/-- The set of feasible multi-trip schedules for `I : RoutingInstance n` is finite, because every
trip in a feasible schedule is duplicate-free and therefore has length at most `n + 1`. -/
theorem finite_isFeasibleSchedule {n : ℕ} (I : RoutingInstance n) :
    {trips | IsFeasibleSchedule I trips}.Finite := by
  let S : Set (List (Fin (n + 1))) := {L | L.length ≤ n + 1}
  have hS : S.Finite := List.finite_length_le (Fin (n + 1)) (n + 1)
  have hPi : (Set.univ.pi fun (_ : Fin I.maxTrips) ↦ S).Finite := Set.Finite.pi fun _ ↦ hS
  refine hPi.subset ?_
  intro trips hFeas r _
  change (trips r).length ≤ n + 1
  have hNodup : (trips r).Nodup := hFeas.nodup_trip r
  simpa using hNodup.length_le_card

/-- Every feasible schedule's travel cost bounds `optimalRoutingCost I` from above. -/
theorem optimalRoutingCost_le_of_feasible {n : ℕ} {I : RoutingInstance n}
    {trips : Fin I.maxTrips → List (Fin (n + 1))} (hFeas : IsFeasibleSchedule I trips) :
    optimalRoutingCost I ≤ scheduleCost I.cost trips := by
  have hFin : (scheduleCost I.cost '' {t | IsFeasibleSchedule I t}).Finite :=
    (finite_isFeasibleSchedule I).image (scheduleCost I.cost)
  exact csInf_le hFin.bddBelow ⟨trips, hFeas, rfl⟩

/-- Any lower bound valid across all feasible schedules is at most `optimalRoutingCost I` whenever
at least one feasible schedule exists. -/
theorem le_optimalRoutingCost {n : ℕ} {I : RoutingInstance n}
    (hNe : {trips | IsFeasibleSchedule I trips}.Nonempty) {b : ℝ}
    (hb : ∀ trips, IsFeasibleSchedule I trips → b ≤ scheduleCost I.cost trips) :
    b ≤ optimalRoutingCost I := by
  rcases hNe with ⟨t₀, ht₀⟩
  refine le_csInf ⟨scheduleCost I.cost t₀, ⟨t₀, ht₀, rfl⟩⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hb t ht

/-- Attainment of `optimalRoutingCost`: whenever `{trips | IsFeasibleSchedule I trips}` is nonempty,
there exists an optimal feasible schedule achieving `optimalRoutingCost I`. -/
theorem exists_optimal_schedule {n : ℕ} {I : RoutingInstance n}
    (hNe : {trips | IsFeasibleSchedule I trips}.Nonempty) :
    ∃ trips, IsFeasibleSchedule I trips ∧
      scheduleCost I.cost trips = optimalRoutingCost I ∧
      ∀ trips', IsFeasibleSchedule I trips' →
        scheduleCost I.cost trips ≤ scheduleCost I.cost trips' := by
  have hImgFin : (scheduleCost I.cost '' {t | IsFeasibleSchedule I t}).Finite :=
    (finite_isFeasibleSchedule I).image (scheduleCost I.cost)
  have hImgNe : (scheduleCost I.cost '' {t | IsFeasibleSchedule I t}).Nonempty :=
    hNe.image (scheduleCost I.cost)
  have hMem : optimalRoutingCost I ∈ scheduleCost I.cost '' {t | IsFeasibleSchedule I t} :=
    hImgFin.isCompact.isClosed.csInf_mem hImgNe hImgFin.bddBelow
  rcases hMem with ⟨trips, hFeas, hEq⟩
  refine ⟨trips, hFeas, hEq, ?_⟩
  intro trips' hFeas'
  rw [hEq]
  exact optimalRoutingCost_le_of_feasible hFeas'

private lemma tripDemand_eq_sum_toFinset {n : ℕ} (d : Fin (n + 1) → ℝ)
    {L : List (Fin (n + 1))} (hNodup : L.Nodup) :
    tripDemand d L = ∑ x ∈ L.toFinset, d x := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rcases List.nodup_cons.mp hNodup with ⟨ha, hNodup'⟩
    have haNot : a ∉ as.toFinset := by simp [ha]
    rw [tripDemand_cons, ih hNodup', List.toFinset_cons, Finset.sum_insert haNot]

/-- Single-trip feasibility criterion: if `I` is well-formed and the total demand of all customers
is at most `I.capacity`, then placing a topological ordering of all customers in trip `0` (and
leaving subsequent trips empty) yields a feasible schedule. -/
theorem exists_isFeasibleSchedule_single_trip {n : ℕ} {I : RoutingInstance n}
    (hWF : IsWellFormedInstance I)
    (hCap : ∑ j ∈ customerFinset n, I.demand j ≤ I.capacity) :
    {trips | IsFeasibleSchedule I trips}.Nonempty := by
  obtain ⟨L, h0NotL, hNodup, hCover, _, hResp, _⟩ := hWF.2.2.2.2.2.2.exists_topological_list
  have hp : 0 < I.maxTrips := hWF.1
  let r₀ : Fin I.maxTrips := ⟨0, hp⟩
  let trips : Fin I.maxTrips → List (Fin (n + 1)) := fun r ↦ if r = r₀ then L else []
  have hGlobal : globalVisitList trips = L := by
    have hsplit := globalVisitList_split trips r₀
    have htake : ((List.ofFn trips).take r₀.1).flatten = [] := by simp [r₀]
    have hdrop : ((List.ofFn trips).drop (r₀.1 + 1)).flatten = [] := by
      rw [List.flatten_eq_nil_iff]
      intro l hl
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
      simp only [List.getElem_drop, List.getElem_ofFn]
      have hne : (⟨r₀.1 + 1 + i, by simp at hi; omega⟩ : Fin I.maxTrips) ≠ r₀ := by
        intro hEq
        have hVal := congrArg Fin.val hEq
        simp [r₀] at hVal
      simp [trips, hne]
    rw [hsplit, htake, hdrop]
    simp [trips, r₀]
  have hToFinset : L.toFinset = customerFinset n := by
    ext x
    simp only [List.mem_toFinset, mem_customerFinset_iff]
    exact ⟨fun hx hx0 ↦ h0NotL (hx0 ▸ hx), hCover x⟩
  refine ⟨trips, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r v hv
    by_cases hr : r = r₀
    · subst hr
      simp only [trips, ↓reduceIte] at hv
      exact fun hv0 ↦ h0NotL (hv0 ▸ hv)
    · simp [trips, hr] at hv
  · rw [hGlobal]
    exact hNodup
  · intro j hj
    rw [hGlobal]
    exact hCover j hj
  · intro r
    by_cases hr : r = r₀
    · subst hr
      simp only [trips, ↓reduceIte]
      rw [tripDemand_eq_sum_toFinset I.demand hNodup, hToFinset]
      exact hCap
    · simp only [trips, hr, ↓reduceIte, tripDemand_nil]
      exact hWF.2.1
  · intro r' r hlt hrNe
    have hr0 : r = r₀ := by
      by_contra hne
      simp [trips, hne] at hrNe
    subst hr0
    exact (Nat.not_lt_zero r'.1 hlt).elim
  · rw [hGlobal]
    exact hResp

/-! ### 5. Intended-Domain Benchmarks: Section 3 / Figure 1 and 6-Node Circle Instance -/

/-- Planar coordinates in `[0, 100]^2` for the 13-node (depot `0` plus 12 customers) illustrative
instance from Figure 1 (``): Trip 1 (`1 = g`, `2 = m`, `3 = c`, `4 = r`),
Trip 2 (`5 = k`, `6 = p`, `7 = a`, `8 = h`), and Trip 3 (`9 = w`, `10 = j`, `11 = u`, `12 = t`).
-/
noncomputable def fig1Pts : Fin 13 → EuclideanSpace ℝ (Fin 2) :=
  ![euclideanPoint 50 50,
    euclideanPoint 20 65,
    euclideanPoint 30 92,
    euclideanPoint 55 85,
    euclideanPoint 55 62,
    euclideanPoint 62 56,
    euclideanPoint 82 60,
    euclideanPoint 88 38,
    euclideanPoint 68 25,
    euclideanPoint 52 26,
    euclideanPoint 38 12,
    euclideanPoint 15 22,
    euclideanPoint 18 42]

/-- Binary precedence matrix for the 12-customer Figure 1 illustrative example:
`AND_4 = {1, 3}` (`{g, c}` before `r`), `AND_7 = {2, 5}` (`{m, k}` before `a`), and
`AND_11 = {6, 8}` (`{p, h}` before `u`). -/
def fig1PM : Matrix (Fin 13) (Fin 13) ℕ :=
  Matrix.of fun i j ↦
    if (i = 1 ∧ j = 4) ∨ (i = 3 ∧ j = 4) ∨
       (i = 2 ∧ j = 7) ∨ (i = 5 ∧ j = 7) ∨
       (i = 6 ∧ j = 11) ∨ (i = 8 ∧ j = 11) then 1 else 0

/-- The precedence matrix `fig1PM` is strictly upper-triangular with binary entries and zero
depot row. -/
theorem isUpperTriangularPM_fig1PM : IsUpperTriangularPM fig1PM := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp only [fig1PM, Matrix.of_apply]
    split_ifs <;> simp
  · intro j
    simp [fig1PM]
  · intro i j hij
    simp only [fig1PM, Matrix.of_apply, ite_eq_right_iff]
    intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact absurd hij (by decide)

/-- Concrete 12-customer, 3-trip `RoutingInstance 12` realizing Figure 1 (``)
with intra-trip and inter-trip AND-type precedence constraints and planar Euclidean travel costs in
`[0, 100]^2` (`maxTrips = 3`, `capacity = 30`, total demand `90`). -/
noncomputable def fig1Instance : RoutingInstance 12 where
  maxTrips := 3
  capacity := 30
  demand := ![0, 5, 5, 10, 10, 5, 10, 5, 10, 5, 5, 10, 10]
  cost := euclideanCost fig1Pts
  andPred := andPredOfPM fig1PM

/-- In `fig1Instance`, customer `4` (`r`) has AND-predecessors `{1, 3}` (`{g, c}`), customer `7`
(`a`) has AND-predecessors `{2, 5}` (`{m, k}`), and customer `11` (`u`) has AND-predecessors
`{6, 8}` (`{p, h}`). -/
theorem fig1Instance_andPred_sets :
    fig1Instance.andPred 4 = ({1, 3} : Finset (Fin 13)) ∧
      fig1Instance.andPred 7 = ({2, 5} : Finset (Fin 13)) ∧
      fig1Instance.andPred 11 = ({6, 8} : Finset (Fin 13)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · ext i
      fin_cases i <;> decide

/-- All 13 planar node coordinates of `fig1Pts` lie in `[0, 100]^2`. -/
theorem fig1Pts_mem_box (i : Fin 13) (coord : Fin 2) :
    fig1Pts i coord ∈ Set.Icc (0 : ℝ) 100 := by
  fin_cases i <;> fin_cases coord <;>
    simp [fig1Pts, euclideanPoint] <;> norm_num

/-- `fig1Instance` is a metric routing instance. -/
theorem isMetricInstance_fig1Instance : IsMetricInstance fig1Instance := by
  refine ⟨⟨by decide, by dsimp [fig1Instance]; norm_num, by simp [fig1Instance],
    fun i hi ↦ by fin_cases i <;> simp_all [fig1Instance],
    fun i ↦ euclideanCost_self fig1Pts i,
    fun i j ↦ euclideanCost_nonneg fig1Pts i j,
    isUpperTriangularPM_fig1PM.isAcyclicAndPred⟩,
    fun i j ↦ euclideanCost_symm fig1Pts i j,
    fun i j k ↦ euclideanCost_triangle fig1Pts i j k⟩

/-- Three-trip customer schedule for `fig1Instance` matching Figure 1 (``):
- Trip `0` (`D → g → m → c → r → D`) visits `[1, 2, 3, 4]`, satisfying `AND_4 = {1, 3}`
  intra-trip in Trip `0` and visiting `2 = m` prior to Trip `1`;
- Trip `1` (`D → k → p → a → h → D`) visits `[5, 6, 7, 8]`, satisfying `AND_7 = {2, 5}` (`2 = m`
  inter-trip from Trip `0` and `5 = k` intra-trip in Trip `1`) and visiting `{6, 8} = {p, h}`
  prior to Trip `2`;
- Trip `2` (`D → w → j → u → t → D`) visits `[9, 10, 11, 12]`, satisfying `AND_11 = {6, 8}`
  inter-trip from Trip `1`. -/
def fig1Schedule : Fin 3 → List (Fin 13) :=
  ![[1, 2, 3, 4], [5, 6, 7, 8], [9, 10, 11, 12]]

/-- `fig1Schedule` is a feasible 3-trip schedule for `fig1Instance`, simultaneously witnessing
purely intra-trip (`{1, 3} → 4` in Trip `0`), mixed inter- and intra-trip (`2` in Trip `0` and `5`
in Trip `1` before `7` in Trip `1`), and purely inter-trip (`{6, 8}` in Trip `1` before `11` in
Trip `2`) AND-precedence constraints. -/
theorem isFeasibleSchedule_fig1Schedule : IsFeasibleSchedule fig1Instance fig1Schedule := by
  refine ⟨fun r v hv ↦ by fin_cases r <;> revert v hv <;> decide, by decide,
    fun j hj ↦ by fin_cases j <;> simp_all [globalVisitList, fig1Schedule, fig1Instance],
    fun r ↦ by fin_cases r <;> simp [fig1Schedule, fig1Instance, tripDemand] <;> norm_num,
    fun r' _ _ _ ↦ by fin_cases r' <;> decide, ?_⟩
  intro e s _ _ hes
  have hes' : fig1PM e s = 1 := by simpa [fig1Instance, mem_andPredOfPM_iff] using hes
  have hcases : (e = 1 ∧ s = 4) ∨ (e = 3 ∧ s = 4) ∨
      (e = 2 ∧ s = 7) ∨ (e = 5 ∧ s = 7) ∨
      (e = 6 ∧ s = 11) ∨ (e = 8 ∧ s = 11) := by
    by_contra hnot
    simp [fig1PM, hnot] at hes'
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    decide

/-- Planar coordinates of the 6-node circle benchmark in `[0, 100]^2`: every point lies on the
circle `(x - 50)^2 + (y - 50)^2 = 50^2` with Pythagorean chords yielding exact integer pairwise
Euclidean distances. -/
noncomputable def circlePts : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
  ![euclideanPoint 36 98, euclideanPoint 64 2, euclideanPoint 64 98,
    euclideanPoint 100 50, euclideanPoint 0 50, euclideanPoint 36 2]

private def circleDistInt : Fin 6 → Fin 6 → ℤ :=
  ![![0, 100, 28, 80, 60, 96], ![100, 0, 96, 60, 80, 28],
    ![28, 96, 0, 60, 80, 100], ![80, 60, 60, 0, 100, 80],
    ![60, 80, 80, 100, 0, 60], ![96, 28, 100, 80, 60, 0]]

/-- Explicit symmetric integer distance matrix for the 6-node circle benchmark `circlePts`. -/
def circleDist : Fin 6 → Fin 6 → ℝ :=
  ![![0, 100, 28, 80, 60, 96],
    ![100, 0, 96, 60, 80, 28],
    ![28, 96, 0, 60, 80, 100],
    ![80, 60, 60, 0, 100, 80],
    ![60, 80, 80, 100, 0, 60],
    ![96, 28, 100, 80, 60, 0]]

theorem circleDist_def :
    circleDist =
      ![![0, 100, 28, 80, 60, 96],
        ![100, 0, 96, 60, 80, 28],
        ![28, 96, 0, 60, 80, 100],
        ![80, 60, 60, 0, 100, 80],
        ![60, 80, 80, 100, 0, 60],
        ![96, 28, 100, 80, 60, 0]] := rfl

private lemma circleDist_eq_int_cast (i j : Fin 6) :
    circleDist i j = (circleDistInt i j : ℝ) := by
  fin_cases i <;> fin_cases j <;> simp [circleDist, circleDistInt]

/-- Every planar coordinate of `circlePts` lies in `[0, 100]` and satisfies the circle equation
`(x - 50)^2 + (y - 50)^2 = 50^2`. -/
theorem circlePts_mem_box_and_on_circle (i : Fin 6) :
    circlePts i 0 ∈ Set.Icc (0 : ℝ) 100 ∧
      circlePts i 1 ∈ Set.Icc (0 : ℝ) 100 ∧
      (circlePts i 0 - 50) ^ 2 + (circlePts i 1 - 50) ^ 2 = 50 ^ 2 := by
  fin_cases i <;> simp [circlePts, euclideanPoint] <;> norm_num

private lemma sqrt_eq_of_sq_eq {a b : ℝ} (hb : 0 ≤ b) (h : a = b ^ 2) : Real.sqrt a = b := by
  rw [h, Real.sqrt_sq hb]

/-- The exact Euclidean distance matrix `euclideanCost circlePts` equals the integer matrix
`circleDist`. -/
theorem euclideanCost_circlePts : euclideanCost circlePts = circleDist := by
  ext i j
  rw [euclideanCost_apply]
  fin_cases i <;> fin_cases j <;>
    (dsimp [circlePts, circleDist]; rw [dist_euclideanPoint];
      exact sqrt_eq_of_sq_eq (by norm_num) (by norm_num))

/-- Because all pairwise Euclidean distances of `circlePts` are exact integers, the rounded
Euclidean travel cost `roundedEuclideanCost circlePts` also equals `circleDist`. -/
theorem roundedEuclideanCost_circlePts : roundedEuclideanCost circlePts = circleDist := by
  ext i j
  have hDist : dist (circlePts i) (circlePts j) = (circleDistInt i j : ℝ) := by
    rw [← euclideanCost_apply, euclideanCost_circlePts, circleDist_eq_int_cast]
  rw [roundedEuclideanCost_eq_of_int_dist circlePts hDist, hDist, ← circleDist_eq_int_cast]

/-- Strict triangle inequality on `circlePts`: no three distinct nodes are collinear, so
`circleDist i k < circleDist i j + circleDist j k` whenever `i, j, k` are pairwise distinct. -/
theorem circleDist_strict_triangle {i j k : Fin 6}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    circleDist i k < circleDist i j + circleDist j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    try (exfalso; first | exact hij rfl | exact hjk rfl | exact hik rfl)
  all_goals dsimp [circleDist]; norm_num

/-- Strictly upper-triangular binary precedence matrix on `Fin 6` specifying `1 ∈ AND_2`
(`circlePM 1 2 = 1`) and `3 ∈ AND_5` (`circlePM 3 5 = 1`). -/
def circlePM : Matrix (Fin 6) (Fin 6) ℕ :=
  Matrix.of fun i j ↦ if (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 5) then 1 else 0

theorem circlePM_apply (i j : Fin 6) :
    circlePM i j = if (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 5) then 1 else 0 := rfl

/-- `circlePM` is a strictly upper-triangular binary precedence matrix. -/
theorem isUpperTriangularPM_circlePM : IsUpperTriangularPM circlePM := by
  refine ⟨fun i j ↦ by simp only [circlePM, Matrix.of_apply]; split_ifs <;> simp,
    fun j ↦ by simp [circlePM], fun i j hij ↦ ?_⟩
  simp only [circlePM, Matrix.of_apply, ite_eq_right_iff]
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact absurd hij (by decide)

/-- The 5-customer (6-node) planar Euclidean routing benchmark `circleInstance` on `[0, 100]^2`
with `maxTrips = 2`, `capacity = 100`, uniform customer demand `30`, exact/rounded integer
Euclidean travel costs `circleDist`, and upper-triangular precedence matrix `circlePM`. -/
def circleInstance : RoutingInstance 5 where
  maxTrips := 2
  capacity := 100
  demand := ![0, 30, 30, 30, 30, 30]
  cost := circleDist
  andPred := andPredOfPM circlePM

@[simp] theorem circleInstance_maxTrips : circleInstance.maxTrips = 2 := rfl
@[simp] theorem circleInstance_capacity : circleInstance.capacity = 100 := rfl
@[simp] theorem circleInstance_demand : circleInstance.demand = ![0, 30, 30, 30, 30, 30] := rfl
@[simp] theorem circleInstance_cost : circleInstance.cost = circleDist := rfl
@[simp] theorem circleInstance_andPred : circleInstance.andPred = andPredOfPM circlePM := rfl

/-- `circleInstance` is a metric routing instance (equivalently under both `euclideanCost` and
`roundedEuclideanCost`, since both coincide with `circleDist`). -/
theorem isMetricInstance_circleInstance : IsMetricInstance circleInstance := by
  have hCost : circleInstance.cost = euclideanCost circlePts := euclideanCost_circlePts.symm
  refine ⟨⟨by decide, by dsimp [circleInstance]; norm_num, by simp [circleInstance],
    fun i hi ↦ by fin_cases i <;> simp_all [circleInstance],
    fun i ↦ by rw [hCost]; exact euclideanCost_self circlePts i,
    fun i j ↦ by rw [hCost]; exact euclideanCost_nonneg circlePts i j,
    isUpperTriangularPM_circlePM.isAcyclicAndPred⟩,
    fun i j ↦ by rw [hCost]; exact euclideanCost_symm circlePts i j,
    fun i j k ↦ by rw [hCost]; exact euclideanCost_triangle circlePts i j k⟩

/-- Total customer demand in `circleInstance` equals `150`, strictly exceeding `(maxTrips - 1) * Q`
(`100`, so no single-trip schedule is feasible) while remaining within `maxTrips * Q` (`200`). -/
theorem circleInstance_demand_bounds :
    ((circleInstance.maxTrips : ℝ) - 1) * circleInstance.capacity <
        ∑ i ∈ customerFinset 5, circleInstance.demand i ∧
      ∑ i ∈ customerFinset 5, circleInstance.demand i ≤
        (circleInstance.maxTrips : ℝ) * circleInstance.capacity := by
  have hSum : ∑ i ∈ customerFinset 5, circleInstance.demand i = 150 := by
    simp [customerFinset, Fin.sum_univ_six, circleInstance]; norm_num
  rw [hSum]; simp [circleInstance]; norm_num

/-- Two-trip reference schedule `![[3, 1, 5], [2, 4]]` for `circleInstance` achieving cost `432`
(`264` on Trip `0` plus `168` on Trip `1`). -/
def circleSchedule : Fin circleInstance.maxTrips → List (Fin 6) :=
  ![[3, 1, 5], [2, 4]]

theorem circleSchedule_def :
    circleSchedule = (![[3, 1, 5], [2, 4]] : Fin circleInstance.maxTrips → List (Fin 6)) :=
  rfl

@[simp, grind =]
theorem circleSchedule_apply (r : Fin circleInstance.maxTrips) :
    circleSchedule r = (![[3, 1, 5], [2, 4]] : Fin circleInstance.maxTrips → List (Fin 6)) r :=
  rfl

theorem circleSchedule_zero :
    circleSchedule ⟨0, by rw [circleInstance_maxTrips]; decide⟩ = [3, 1, 5] :=
  rfl

theorem circleSchedule_one :
    circleSchedule ⟨1, by rw [circleInstance_maxTrips]; decide⟩ = [2, 4] :=
  rfl

private lemma circleTwoTrip_feasible_and_cost (a b : Fin 6)
    (h : (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) :
    IsFeasibleSchedule circleInstance ![[a, b, 5], [2, 4]] ∧
      scheduleCost circleInstance.cost ![[a, b, 5], [2, 4]] =
        circleDist 0 a + circleDist a b + circleDist b 5 + circleDist 5 0 + 168 := by
  have hCost : scheduleCost circleInstance.cost ![[a, b, 5], [2, 4]] =
      circleDist 0 a + circleDist a b + circleDist b 5 + circleDist 5 0 + 168 := by
    have h0 : tripCost circleDist ([a, b, 5] : List (Fin 6)) =
        circleDist 0 a + circleDist a b + circleDist b 5 + circleDist 5 0 := by
      rw [tripCost_eq_chainCost_framed circleDist (List.cons_ne_nil a [b, 5])]
      dsimp [chainCost]; ring
    have h1 : tripCost circleDist ([2, 4] : List (Fin 6)) = 168 := by
      rw [tripCost_eq_chainCost_framed circleDist (List.cons_ne_nil 2 [4])]
      dsimp [chainCost]; simp only [circleDist_eq_int_cast]; norm_cast
    change ∑ r : Fin 2, tripCost circleDist (![[a, b, 5], [2, 4]] r) = _
    rw [Fin.sum_univ_two]
    have ht0 : (![[a, b, 5], [2, 4]] : Fin 2 → List (Fin 6)) 0 = [a, b, 5] := rfl
    have ht1 : (![[a, b, 5], [2, 4]] : Fin 2 → List (Fin 6)) 1 = [2, 4] := rfl
    rw [ht0, ht1, h0, h1]
  refine ⟨?_, hCost⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    refine ⟨fun r v hv ↦ by fin_cases r <;> revert v hv <;> decide, by decide,
      fun j hj ↦ by fin_cases j <;> simp_all [globalVisitList, circleInstance],
      fun r ↦ by fin_cases r <;> simp [circleInstance, tripDemand] <;> norm_num,
      fun r' _ _ _ ↦ by fin_cases r' <;> decide, ?_⟩
    intro e s _ _ hes
    have hes' : circlePM e s = 1 := by simpa [circleInstance, mem_andPredOfPM_iff] using hes
    have hcases : (e = 1 ∧ s = 2) ∨ (e = 3 ∧ s = 5) := by
      by_contra hnot; simp [circlePM, hnot] at hes'
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change (_ : List (Fin 6)).idxOf 1 < (_ : List (Fin 6)).idxOf 2; decide
    · change (_ : List (Fin 6)).idxOf 3 < (_ : List (Fin 6)).idxOf 5; decide

/-- The two-trip schedule `![[1, 3, 5], [2, 4]]` is feasible for `circleInstance` with travel cost
`504` (`336` on Trip `0` plus `168` on Trip `1`), while reordering Trip `0` to `[3, 1, 5]` yields
the feasible schedule `circleSchedule = ![[3, 1, 5], [2, 4]]` with strictly smaller travel cost
`432` (`264` on Trip `0` plus `168` on Trip `1`). -/
theorem isFeasibleSchedule_circleSchedule :
    (IsFeasibleSchedule circleInstance ![[1, 3, 5], [2, 4]] ∧
      scheduleCost circleInstance.cost ![[1, 3, 5], [2, 4]] = 504) ∧
    (IsFeasibleSchedule circleInstance circleSchedule ∧
      scheduleCost circleInstance.cost circleSchedule = 432) := by
  have h13 := circleTwoTrip_feasible_and_cost 1 3 (Or.inl ⟨rfl, rfl⟩)
  have h31 := circleTwoTrip_feasible_and_cost 3 1 (Or.inr ⟨rfl, rfl⟩)
  refine ⟨⟨h13.1, ?_⟩, ⟨h31.1, ?_⟩⟩
  · rw [h13.2]; simp only [circleDist_eq_int_cast]; norm_cast
  · change scheduleCost circleInstance.cost ![[3, 1, 5], [2, 4]] = 432
    rw [h31.2]; simp only [circleDist_eq_int_cast]; norm_cast

end Papers.arxiv_2106_01648
