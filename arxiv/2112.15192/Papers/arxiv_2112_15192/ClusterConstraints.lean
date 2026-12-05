module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Cook, Stephan Held, Keld Helsgaun,
   "Constrained Local Search for Last-Mile Routing", arXiv:2112.15192,
   https://arxiv.org/abs/2112.15192. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.SubtourElimination.Basic
import Mathlib.Data.List.Destutter

/-!
# Clustered ATSP and Delivery Time Windows

Formalizes the routing constraint models, single-pass penalty functions, and travel-time
transformations from Sections 4.2–4.3 of William Cook, Stephan Held, and Keld Helsgaun,
*Constrained Local Search for Last-Mile Routing* (`arXiv:2112.15192`), in Lean with standard
axioms:

1. **Rooted tours with depot and tour travel times**:
   Customer stop sequences `T : List N` anchored at the depot `none : Option N` via
   `Optimization.tourNodes T`, closed directed arc sequences `rootedTourArcs`, route-validity
   predicates `IsRouteTour` and `IsValidCustomerTour`, and total travel time `rootedTourCost` with
   an exact bridge to `Optimization.tourArcFlow`.
2. **Zone IDs, clustered ATSP, crossing excess penalty, and Big-$M$ transformation** (§4.2):
   Node-to-zone extension `nodeZone` placing the depot in its unique singleton zone `none`,
   destuttered customer zone sequence `compressedZones`, contiguous zone-clustering predicate
   `IsZoneClustered`, cluster entry count `tourCrossings`, active cluster count
   `activeClusterCount`, exact lower bound `activeClusterCount ≤ tourCrossings` with equality iff
   `IsZoneClustered`, excess crossing penalty `clusterPenalty`, and the Big-$M$ travel-time
   transformation `clusteredCost` with exact cost decomposition and optimal-tour equivalence.
3. **Delivery time windows with early-arrival waiting and late-arrival penalty** (§4.3):
   Time windows `TimeWindow`, single-stop arrival/waiting/lateness/departure propagation,
   single-pass tour schedule `tourSchedule` and `customerSchedule`, zero early-arrival violations
   at all windowed stops, nonnegativity of `timeWindowPenalty`, and exact zero-penalty
   characterization.

## Main declarations

- `Papers.arxiv_2112_15192.rootedTourArcs`, `Papers.arxiv_2112_15192.IsRouteTour`,
  `Papers.arxiv_2112_15192.IsValidCustomerTour`, `Papers.arxiv_2112_15192.rootedTourCost`,
  `Papers.arxiv_2112_15192.rootedTourCost_eq_sum_tourArcFlow_weight`
- `Papers.arxiv_2112_15192.nodeZone`, `Papers.arxiv_2112_15192.compressedZones`,
  `Papers.arxiv_2112_15192.IsZoneClustered`, `Papers.arxiv_2112_15192.tourCrossings`,
  `Papers.arxiv_2112_15192.activeClusterCount`,
  `Papers.arxiv_2112_15192.activeClusterCount_le_tourCrossings`,
  `Papers.arxiv_2112_15192.tourCrossings_eq_activeClusterCount_iff`,
  `Papers.arxiv_2112_15192.clusterPenalty`, `Papers.arxiv_2112_15192.clusteredCost`,
  `Papers.arxiv_2112_15192.rootedTourCost_clusteredCost`,
  `Papers.arxiv_2112_15192.isZoneClustered_of_rootedTourCost_clusteredCost_le`,
  `Papers.arxiv_2112_15192.isOptimalClusteredTour_iff_isOptimalTransformedTour`
- `Papers.arxiv_2112_15192.TimeWindow`, `Papers.arxiv_2112_15192.ScheduleRecord`,
  `Papers.arxiv_2112_15192.tourSchedule`, `Papers.arxiv_2112_15192.customerSchedule`,
  `Papers.arxiv_2112_15192.timeWindowPenalty`,
  `Papers.arxiv_2112_15192.zero_early_violation_of_mem_tourSchedule`,
  `Papers.arxiv_2112_15192.timeWindowPenalty_nonneg`,
  `Papers.arxiv_2112_15192.timeWindowPenalty_eq_zero_iff_arrival_le_latest`,
  `Papers.arxiv_2112_15192.timeWindowPenalty_eq_zero_iff_start_mem_window`

## Source correspondence

- `jpt.tex`:
  ,  (lines 410–485), and
   (lines 488–525).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_15192

open PaperLib

/-! ### Rooted tours with depot and tour travel cost -/

/-- Directed arc sequence along the closed depot-anchored tour `Optimization.tourNodes T`
(`none :: T.map some ++ [none]`). -/
def rootedTourArcs {N : Type*} (T : List N) : List (Option N × Option N) :=
  (Optimization.tourNodes T).zip (Optimization.tourNodes T).tail

lemma rootedTourArcs_def {N : Type*} (T : List N) :
    rootedTourArcs T = (Optimization.tourNodes T).zip (Optimization.tourNodes T).tail := rfl

@[simp, grind =] lemma rootedTourArcs_nil {N : Type*} :
    rootedTourArcs ([] : List N) = [(none, none)] := rfl

@[simp, grind =] lemma length_rootedTourArcs {N : Type*} (T : List N) :
    (rootedTourArcs T).length = T.length + 1 := by simp [rootedTourArcs_def]

@[simp] lemma rootedTourArcs_getElem {N : Type*} (T : List N) {k : ℕ} (hk : k < T.length + 1) :
    (rootedTourArcs T)[k]'(by simp [hk]) =
      ((Optimization.tourNodes T)[k]'(by simp; omega),
       (Optimization.tourNodes T)[k + 1]'(by simp; omega)) := by simp [rootedTourArcs_def]

/-- Predicate asserting that `T` is a duplicate-free customer sequence visiting `stops`. -/
def IsRouteTour {N : Type*} (stops : Finset N) (T : List N) : Prop :=
  T.Nodup ∧ ∀ v : N, v ∈ T ↔ v ∈ stops

lemma isRouteTour_def {N : Type*} (stops : Finset N) (T : List N) :
    IsRouteTour stops T = (T.Nodup ∧ ∀ v : N, v ∈ T ↔ v ∈ stops) := rfl

@[simp, grind =] lemma isRouteTour_iff {N : Type*} {stops : Finset N} {T : List N} :
    IsRouteTour stops T ↔ T.Nodup ∧ ∀ v : N, v ∈ T ↔ v ∈ stops := Iff.rfl

lemma isRouteTour_iff_toFinset {N : Type*} [DecidableEq N] {stops : Finset N} {T : List N} :
    IsRouteTour stops T ↔ T.Nodup ∧ T.toFinset = stops := by simp [IsRouteTour, Finset.ext_iff]

/-- Predicate asserting that `T` is a Hamiltonian customer tour visiting every stop in `N`. -/
def IsValidCustomerTour {N : Type*} (T : List N) : Prop := T.Nodup ∧ ∀ v : N, v ∈ T

lemma isValidCustomerTour_def {N : Type*} (T : List N) :
    IsValidCustomerTour T = (T.Nodup ∧ ∀ v : N, v ∈ T) := rfl

@[simp, grind =] lemma isValidCustomerTour_iff {N : Type*} {T : List N} :
    IsValidCustomerTour T ↔ T.Nodup ∧ ∀ v : N, v ∈ T := Iff.rfl

lemma isValidCustomerTour_iff_isRouteTour_univ {N : Type*} [Fintype N] {T : List N} :
    IsValidCustomerTour T ↔ IsRouteTour Finset.univ T := by simp [IsValidCustomerTour, IsRouteTour]

lemma IsRouteTour.length_eq_card {N : Type*} {stops : Finset N} {T : List N}
    (hT : IsRouteTour stops T) : T.length = stops.card := by
  classical
  obtain ⟨hnd, hmem⟩ := isRouteTour_iff_toFinset.mp hT
  rw [← hmem, List.toFinset_card_of_nodup hnd]

lemma IsValidCustomerTour.length_eq_card {N : Type*} [Fintype N] {T : List N}
    (hT : IsValidCustomerTour T) : T.length = Fintype.card N :=
  (isValidCustomerTour_iff_isRouteTour_univ.mp hT).length_eq_card

lemma IsValidCustomerTour.ne_nil {N : Type*} [Nonempty N] {T : List N}
    (hT : IsValidCustomerTour T) : T ≠ [] :=
  let ⟨v⟩ := ‹Nonempty N›; List.ne_nil_of_mem (hT.2 v)

/-- Every valid customer tour on a nonempty type `N` forms a directed cycle in
`Optimization.completeLooplessDigraph (Option N)` anchored at the depot `none`. -/
theorem IsValidCustomerTour.isDirectedCycle {N : Type*} [Nonempty N] {T : List N}
    (hT : IsValidCustomerTour T) :
    (Optimization.completeLooplessDigraph (Option N)).IsDirectedCycle (none :: T.map some) :=
  Optimization.isDirectedCycle_none_cons_map_some hT.ne_nil hT.1

/-- Total travel time around the closed rooted tour `Optimization.tourNodes T` under `cost`. -/
def rootedTourCost {N : Type*} (cost : Option N → Option N → ℝ) (T : List N) : ℝ :=
  ((rootedTourArcs T).map (fun e ↦ cost e.1 e.2)).sum

lemma rootedTourCost_def {N : Type*} (cost : Option N → Option N → ℝ) (T : List N) :
    rootedTourCost cost T = ((rootedTourArcs T).map (fun e ↦ cost e.1 e.2)).sum := rfl

@[simp, grind =] lemma rootedTourCost_nil {N : Type*} (cost : Option N → Option N → ℝ) :
    rootedTourCost cost [] = cost none none := by simp [rootedTourCost_def]

@[simp, grind =] lemma rootedTourCost_singleton {N : Type*} (cost : Option N → Option N → ℝ)
    (v : N) : rootedTourCost cost [v] = cost none (some v) + cost (some v) none := by
  simp [rootedTourCost_def, rootedTourArcs_def, Optimization.tourNodes_def]

/-- Decomposition of `rootedTourCost` under pointwise arc-cost addition. -/
theorem rootedTourCost_add {N : Type*} (c₁ c₂ : Option N → Option N → ℝ) (T : List N) :
    rootedTourCost (fun u v ↦ c₁ u v + c₂ u v) T =
      rootedTourCost c₁ T + rootedTourCost c₂ T := by
  simp only [rootedTourCost_def]
  induction rootedTourArcs T with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma rootedTourCost_ite_const {N : Type*} (p : Option N × Option N → Bool) (M : ℝ)
    (T : List N) :
    rootedTourCost (fun u v ↦ if p (u, v) then M else 0) T =
      M * ((rootedTourArcs T).countP p : ℝ) := by
  rw [rootedTourCost_def]
  induction rootedTourArcs T with
  | nil => simp
  | cons x _ ih =>
    rcases x with ⟨u, v⟩
    cases hp : p (u, v)
    · simp [hp, ih]
    · simp [hp, ih]; ring

private lemma list_sum_map_eq_sum_fin {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map f).sum = ∑ k : Fin l.length, f (l[k.1]'k.2) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ fun k : Fin (x :: xs).length ↦ f ((x :: xs)[k.1]'k.2)).symm

/-- Exact bridge between `rootedTourCost` and `Optimization.tourArcFlow` on duplicate-free `T`. -/
theorem rootedTourCost_eq_sum_tourArcFlow_weight {N : Type*} [Fintype N]
    (cost : Option N → Option N → ℝ) {T : List N} (hnd : T.Nodup) :
    rootedTourCost cost T =
      ∑ u : Option N, ∑ v : Option N, cost u v * Optimization.tourArcFlow T u v := by
  rw [Optimization.sum_tourArcFlow_weight hnd cost, rootedTourCost_def, list_sum_map_eq_sum_fin,
    Finset.sum_fin_eq_sum_range]
  simp only [length_rootedTourArcs]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k < T.length + 1 := Finset.mem_range.mp hk
  have hlt : k + 1 < (Optimization.tourNodes T).length := by simp; omega
  split_ifs; exact congrArg (fun e ↦ cost e.1 e.2) (rootedTourArcs_getElem T hk')

/-! ### Shared destuttering and chain-counting helpers -/

private lemma destutter_ne_cons_same {α : Type*} [DecidableEq α] (x : α) (xs : List α) :
    (x :: x :: xs).destutter (· ≠ ·) = (x :: xs).destutter (· ≠ ·) := by simp [List.destutter_cons']

private lemma destutter_ne_cons_ne {α : Type*} [DecidableEq α] {x y : α} (hxy : x ≠ y)
    (xs : List α) : (x :: y :: xs).destutter (· ≠ ·) = x :: (y :: xs).destutter (· ≠ ·) := by
  simp [List.destutter_cons', hxy]

private lemma head_destutter_ne {α : Type*} [DecidableEq α] (x : α) (xs : List α) :
    ∃ tl : List α, (x :: xs).destutter (· ≠ ·) = x :: tl := by
  induction xs generalizing x with
  | nil => exact ⟨[], rfl⟩
  | cons y ys ih =>
    by_cases hxy : x = y
    · subst hxy; rw [destutter_ne_cons_same]; exact ih x
    · rw [destutter_ne_cons_ne hxy]; exact ⟨(y :: ys).destutter (· ≠ ·), rfl⟩

private lemma mem_destutter_ne {α : Type*} [DecidableEq α] {z : α} {l : List α} :
    z ∈ l.destutter (· ≠ ·) ↔ z ∈ l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      by_cases hxy : x = y
      · subst hxy; rw [destutter_ne_cons_same, ih]; simp
      · rw [destutter_ne_cons_ne hxy]; simp [ih]

private def listContiguous {α : Type*} (l : List α) : Prop :=
  ∀ ⦃i j k : ℕ⦄ (hi : i < l.length) (hj : j < l.length) (hk : k < l.length),
    i < j → j < k → l[i] = l[k] → l[i] = l[j]

private lemma listContiguous_cons_same {α : Type*} (x : α) (ys : List α) :
    listContiguous (x :: x :: ys) ↔ listContiguous (x :: ys) := by
  refine ⟨fun h i j k hi hj hk hij hjk heq ↦ h (i := i + 1) (j := j + 1) (k := k + 1)
    (by simp at hi ⊢; omega) (by simp at hj ⊢; omega) (by simp at hk ⊢; omega)
    (by omega) (by omega) heq, fun h i j k hi hj hk hij hjk heq ↦ ?_⟩
  match i, j, k with
  | 0, 1, _ => rfl
  | 0, j' + 2, k' + 2 =>
    exact h (i := 0) (j := j' + 1) (k := k' + 1) (by simp)
      (by simp only [List.length_cons] at hj ⊢; omega)
      (by simp only [List.length_cons] at hk ⊢; omega) (by omega) (by omega) heq
  | i' + 1, j' + 1, k' + 1 =>
    exact h (by simp only [List.length_cons] at hi ⊢; omega)
      (by simp only [List.length_cons] at hj ⊢; omega)
      (by simp only [List.length_cons] at hk ⊢; omega) (by omega) (by omega) heq

private lemma listContiguous_cons_ne {α : Type*} {x y : α} (hxy : x ≠ y) (ys : List α) :
    listContiguous (x :: y :: ys) ↔ x ∉ y :: ys ∧ listContiguous (y :: ys) := by
  refine ⟨fun h ↦ ⟨fun hxmem ↦ ?_, fun i j k hi hj hk hij hjk heq ↦
    h (i := i + 1) (j := j + 1) (k := k + 1) (by simp at hi ⊢; omega) (by simp at hj ⊢; omega)
      (by simp at hk ⊢; omega) (by omega) (by omega) heq⟩,
    fun ⟨hxnot, htail⟩ i j k hi hj hk hij hjk heq ↦ ?_⟩
  · rcases List.mem_cons.mp hxmem with rfl | hxys
    · exact hxy rfl
    · obtain ⟨m, hm, hget⟩ := List.getElem_of_mem hxys
      have h0 : 0 < (x :: y :: ys).length := by simp
      have h1 : 1 < (x :: y :: ys).length := by simp
      have hm2 : m + 2 < (x :: y :: ys).length := by simp; omega
      have heq' : (x :: y :: ys)[0] = (x :: y :: ys)[m + 2] := by simp [hget]
      have hc := h h0 h1 hm2 (by omega) (by omega) heq'
      exact hxy (by simpa using hc)
  · cases i with
    | zero =>
      cases k with
      | zero => omega
      | succ k' =>
        have hk0 : k' < (y :: ys).length := by simp only [List.length_cons] at hk ⊢; omega
        have hxk : x = (y :: ys)[k'] := heq
        exact False.elim (hxnot (hxk ▸ List.getElem_mem hk0))
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        cases k with
        | zero => omega
        | succ k' =>
          exact htail (by simp only [List.length_cons] at hi ⊢; omega)
            (by simp only [List.length_cons] at hj ⊢; omega)
            (by simp only [List.length_cons] at hk ⊢; omega) (by omega) (by omega) heq

private lemma listContiguous_iff_nodup_destutter_ne {α : Type*} [DecidableEq α] (l : List α) :
    listContiguous l ↔ (l.destutter (· ≠ ·)).Nodup := by
  induction l with
  | nil => simp [listContiguous]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.destutter_singleton, List.nodup_singleton, iff_true]
      intro i j k hi hj hk _ _ _; simp at hi hj hk; omega
    | cons y ys =>
      by_cases hxy : x = y
      · subst hxy; rw [destutter_ne_cons_same, ← ih, listContiguous_cons_same]
      · rw [destutter_ne_cons_ne hxy, List.nodup_cons, mem_destutter_ne, ← ih,
          listContiguous_cons_ne hxy]

/-- Count consecutive pairs `(x, y)` in `l` satisfying predicate `f x y`. -/
def countChain {α : Type*} (f : α → α → Bool) (l : List α) : ℕ :=
  (l.zip l.tail).countP (fun p ↦ f p.1 p.2)

lemma countChain_def {α : Type*} (f : α → α → Bool) (l : List α) :
    countChain f l = (l.zip l.tail).countP (fun p ↦ f p.1 p.2) := rfl

@[simp, grind =] lemma countChain_nil {α : Type*} (f : α → α → Bool) :
    countChain f [] = 0 := rfl

@[simp, grind =] lemma countChain_singleton {α : Type*} (f : α → α → Bool) (x : α) :
    countChain f [x] = 0 := rfl

@[simp, grind =] lemma countChain_cons_cons {α : Type*} (f : α → α → Bool) (x y : α)
    (ys : List α) :
    countChain f (x :: y :: ys) = (if f x y then 1 else 0) + countChain f (y :: ys) := by
  simp only [countChain, List.tail_cons, List.zip_cons_cons, List.countP_cons]; omega

lemma countChain_eq_destutter_ne {α : Type*} [DecidableEq α] (f : α → α → Bool)
    (hdiag : ∀ x : α, f x x = false) (l : List α) :
    countChain f l = countChain f (l.destutter (· ≠ ·)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      by_cases hxy : x = y
      · subst hxy; rw [destutter_ne_cons_same, ← ih, countChain_cons_cons, hdiag]; simp
      · rw [destutter_ne_cons_ne hxy]
        obtain ⟨tl, htl⟩ := head_destutter_ne y ys
        rw [htl, countChain_cons_cons, countChain_cons_cons, ih, htl]

lemma destutter_ne_map_some_append_none {Z : Type*} [DecidableEq Z] (zs : List Z) :
    (zs.map some ++ [none]).destutter (· ≠ ·) = (zs.destutter (· ≠ ·)).map some ++ [none] := by
  induction zs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp [List.destutter_pair]
    | cons y ys =>
      by_cases hxy : x = y
      · subst hxy
        change (some x :: some x :: (ys.map some ++ [none])).destutter (· ≠ ·) = _
        rw [destutter_ne_cons_same, destutter_ne_cons_same]; exact ih
      · have hsome : (some x : Option Z) ≠ some y := by simpa using hxy
        change (some x :: some y :: (ys.map some ++ [none])).destutter (· ≠ ·) = _
        rw [destutter_ne_cons_ne hsome, destutter_ne_cons_ne hxy]
        simpa using congrArg (some x :: ·) ih

lemma destutter_ne_none_cons_map_some_append_none {Z : Type*} [DecidableEq Z]
    {zs : List Z} (hzs : zs ≠ []) :
    (none :: zs.map some ++ [none]).destutter (· ≠ ·) =
      none :: (zs.destutter (· ≠ ·)).map some ++ [none] := by
  cases zs with
  | nil => exact False.elim (hzs rfl)
  | cons z rest =>
    have hne : (none : Option Z) ≠ some z := (Option.some_ne_none z).symm
    change (none :: some z :: (rest.map some ++ [none])).destutter (· ≠ ·) = _
    rw [destutter_ne_cons_ne hne]
    exact congrArg (none :: ·) (destutter_ne_map_some_append_none (z :: rest))

private lemma countChain_ne_of_isChain {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l ≠ [] → l.IsChain (· ≠ ·) →
      countChain (fun a b ↦ decide (a ≠ b)) l + 1 = l.length
  | [], hne, _ => False.elim (hne rfl)
  | [_], _, _ => rfl
  | x :: y :: ys, _, hch => by
    obtain ⟨hxy, htail⟩ := List.isChain_cons_cons.mp hch
    have ih := countChain_ne_of_isChain (List.cons_ne_nil y ys) htail
    rw [countChain_cons_cons]
    simp only [decide_eq_true_eq.mpr hxy, ↓reduceIte, List.length_cons] at ih ⊢; omega

private lemma isChain_ne_none_cons_map_some_append_none {Z : Type*} {cs : List Z}
    (hc : cs ≠ []) (hch : cs.IsChain (· ≠ ·)) :
    (none :: cs.map some ++ [none]).IsChain (· ≠ ·) := by
  cases cs with
  | nil => exact False.elim (hc rfl)
  | cons z zs =>
    simp only [List.cons_append, List.map_cons, List.isChain_cons_cons, ne_eq,
      reduceCtorEq, not_false_eq_true, true_and]
    clear hc
    induction zs generalizing z with
    | nil => simp
    | cons w _ ih =>
      obtain ⟨hzw, htail⟩ := List.isChain_cons_cons.mp hch
      simp only [List.map_cons, List.cons_append, List.isChain_cons_cons, Option.some.injEq]
      exact ⟨hzw, ih w htail⟩

lemma countChain_map_pair {α β : Type*} (g : α → β) (f : β → β → Bool) (l : List α) :
    (l.zip l.tail).countP (fun p ↦ f (g p.1) (g p.2)) = countChain f (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [List.map_cons] at ih ⊢
      rw [countChain_cons_cons, ← ih]
      simp only [List.tail_cons, List.zip_cons_cons, List.countP_cons]; omega

/-! ### §4.2 Zone IDs, Clustered ATSP, Crossing Excess Penalty, and Big-M Transformation -/

/-- Node-to-zone assignment extending `zoneOf : N → Z` to `Option N → Option Z`, placing the
depot `none` in its dedicated singleton zone `none`. -/
def nodeZone {N Z : Type*} (zoneOf : N → Z) : Option N → Option Z := Option.map zoneOf

lemma nodeZone_def {N Z : Type*} (zoneOf : N → Z) : nodeZone zoneOf = Option.map zoneOf := rfl

@[simp, grind =] lemma nodeZone_none {N Z : Type*} (zoneOf : N → Z) :
    nodeZone zoneOf none = none := rfl

@[simp, grind =] lemma nodeZone_some {N Z : Type*} (zoneOf : N → Z) (v : N) :
    nodeZone zoneOf (some v) = some (zoneOf v) := rfl

/-- The depot `none` is the unique node mapped to the depot zone `none`. -/
@[simp, grind =] theorem nodeZone_eq_none_iff {N Z : Type*} (zoneOf : N → Z) {x : Option N} :
    nodeZone zoneOf x = none ↔ x = none := by cases x <;> simp

@[simp, grind =] theorem nodeZone_eq_some_iff {N Z : Type*} (zoneOf : N → Z) {x : Option N}
    {z : Z} : nodeZone zoneOf x = some z ↔ ∃ v : N, x = some v ∧ zoneOf v = z := by
  cases x <;> simp [eq_comm]

theorem preimage_nodeZone_none {N Z : Type*} (zoneOf : N → Z) :
    nodeZone zoneOf ⁻¹' ({none} : Set (Option Z)) = {none} := by ext x; simp

/-- Compressed sequence of customer zones traversed along `T`, collapsing consecutive stops that
share a zone ID. -/
def compressedZones {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (T : List N) : List Z :=
  (T.map zoneOf).destutter (· ≠ ·)

lemma compressedZones_def {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (T : List N) :
    compressedZones zoneOf T = (T.map zoneOf).destutter (· ≠ ·) := rfl

@[simp, grind =] lemma compressedZones_nil {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) :
    compressedZones zoneOf [] = [] := rfl

@[simp, grind =] lemma compressedZones_singleton {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    (v : N) : compressedZones zoneOf [v] = [zoneOf v] := rfl

@[simp, grind =] lemma compressedZones_eq_nil_iff {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    {T : List N} : compressedZones zoneOf T = [] ↔ T = [] := by simp [compressedZones_def]

@[simp, grind =] lemma mem_compressedZones_iff {N Z : Type*} [DecidableEq Z] {zoneOf : N → Z}
    {T : List N} {z : Z} : z ∈ compressedZones zoneOf T ↔ z ∈ T.map zoneOf := mem_destutter_ne

@[simp, grind =] lemma toFinset_compressedZones {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    (T : List N) : (compressedZones zoneOf T).toFinset = (T.map zoneOf).toFinset := by ext z; simp

theorem isChain_ne_compressedZones {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (T : List N) :
    (compressedZones zoneOf T).IsChain (· ≠ ·) := List.isChain_destutter _ _

/-- Zone-clustering property: all stops belonging to each zone appear contiguously in `T`. -/
def IsZoneClustered {N Z : Type*} (zoneOf : N → Z) (T : List N) : Prop :=
  ∀ ⦃i j k : ℕ⦄ (hi : i < T.length) (hj : j < T.length) (hk : k < T.length),
    i < j → j < k → zoneOf T[i] = zoneOf T[k] → zoneOf T[i] = zoneOf T[j]

lemma isZoneClustered_def {N Z : Type*} (zoneOf : N → Z) (T : List N) :
    IsZoneClustered zoneOf T =
      ∀ ⦃i j k : ℕ⦄ (hi : i < T.length) (hj : j < T.length) (hk : k < T.length),
        i < j → j < k → zoneOf T[i] = zoneOf T[k] → zoneOf T[i] = zoneOf T[j] := rfl

@[simp] lemma isZoneClustered_nil {N Z : Type*} (zoneOf : N → Z) : IsZoneClustered zoneOf [] := by
  intro i _ _ hi; simp at hi

@[simp] lemma isZoneClustered_singleton {N Z : Type*} (zoneOf : N → Z) (v : N) :
    IsZoneClustered zoneOf [v] := by intro i j k hi hj hk _ _; simp at hi hj hk; omega

/-- Exact characterization: `T` is zone-clustered iff `compressedZones zoneOf T` is `Nodup`. -/
theorem isZoneClustered_iff_nodup_compressedZones {N Z : Type*} [DecidableEq Z]
    (zoneOf : N → Z) (T : List N) :
    IsZoneClustered zoneOf T ↔ (compressedZones zoneOf T).Nodup := by
  rw [compressedZones_def, ← listContiguous_iff_nodup_destutter_ne]
  simp [IsZoneClustered, listContiguous]

instance decidableIsZoneClustered {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (T : List N) :
    Decidable (IsZoneClustered zoneOf T) :=
  decidable_of_iff' (compressedZones zoneOf T).Nodup (isZoneClustered_iff_nodup_compressedZones _ _)

/-- Number of directed transitions around `Optimization.tourNodes T` entering a distinct cluster. -/
def tourCrossings {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (T : List N) : ℕ :=
  (rootedTourArcs T).countP (fun e ↦ decide (nodeZone zoneOf e.1 ≠ nodeZone zoneOf e.2))

lemma tourCrossings_def {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (T : List N) :
    tourCrossings zoneOf T =
      (rootedTourArcs T).countP (fun e ↦ decide (nodeZone zoneOf e.1 ≠ nodeZone zoneOf e.2)) := rfl

@[simp, grind =] lemma tourCrossings_nil {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) :
    tourCrossings zoneOf [] = 0 := rfl

/-- For every nonempty tour `T`, `tourCrossings` equals `(compressedZones zoneOf T).length + 1`. -/
theorem tourCrossings_eq_length_compressedZones_add_one {N Z : Type*} [DecidableEq Z]
    (zoneOf : N → Z) {T : List N} (hT : T ≠ []) :
    tourCrossings zoneOf T = (compressedZones zoneOf T).length + 1 := by
  rw [tourCrossings_def, rootedTourArcs_def,
    countChain_map_pair (nodeZone zoneOf) (fun a b ↦ decide (a ≠ b))]
  have hmap : (Optimization.tourNodes T).map (nodeZone zoneOf) =
      none :: (T.map zoneOf).map some ++ [none] := by
    simp [Optimization.tourNodes_def, nodeZone_def, List.map_map]
  rw [hmap, countChain_eq_destutter_ne _ (fun _ ↦ by simp),
    destutter_ne_none_cons_map_some_append_none (by simp [hT]), ← compressedZones_def]
  have hcnt := countChain_ne_of_isChain (by simp)
    (isChain_ne_none_cons_map_some_append_none (by simp [hT]) (isChain_ne_compressedZones zoneOf T))
  have hlen : (none :: (compressedZones zoneOf T).map some ++ [none]).length =
      (compressedZones zoneOf T).length + 2 := by simp
  omega

/-- Number of inhabited zone clusters traversed by `T` (including the depot singleton when `T ≠ []`,
and `0` on `[]`). -/
def activeClusterCount {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (T : List N) : ℕ :=
  if T.isEmpty then 0 else (T.map zoneOf).toFinset.card + 1

lemma activeClusterCount_def {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (T : List N) :
    activeClusterCount zoneOf T = if T.isEmpty then 0 else (T.map zoneOf).toFinset.card + 1 := rfl

@[simp, grind =] lemma activeClusterCount_nil {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) :
    activeClusterCount zoneOf [] = 0 := rfl

@[simp, grind =] lemma activeClusterCount_of_ne_nil {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    {T : List N} (hT : T ≠ []) :
    activeClusterCount zoneOf T = (T.map zoneOf).toFinset.card + 1 := by
  simp [activeClusterCount_def, hT]

/-- For nonempty `T`, `activeClusterCount` equals the cardinality of visited `nodeZone` clusters. -/
theorem activeClusterCount_eq_card_nodeZone {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    {T : List N} (hT : T ≠ []) :
    activeClusterCount zoneOf T =
      ((Optimization.tourNodes T).map (nodeZone zoneOf)).toFinset.card := by
  rw [activeClusterCount_of_ne_nil zoneOf hT]
  have hset : ((Optimization.tourNodes T).map (nodeZone zoneOf)).toFinset =
      insert none ((T.map zoneOf).toFinset.map ⟨some, Option.some_injective Z⟩) := by
    ext oz; cases oz <;> simp [Optimization.tourNodes_def]
  rw [hset, Finset.card_insert_of_notMem (by simp), Finset.card_map, add_comm]

/-- Any two tours visiting the exact same customer stops have identical `activeClusterCount`. -/
theorem activeClusterCount_eq_of_mem_iff {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    {T₁ T₂ : List N} (hmem : ∀ v : N, v ∈ T₁ ↔ v ∈ T₂) :
    activeClusterCount zoneOf T₁ = activeClusterCount zoneOf T₂ := by
  by_cases h₁ : T₁ = []
  · have h₂ : T₂ = [] := by
      cases T₂ with
      | nil => rfl
      | cons v _ => exact False.elim (by simpa [h₁] using (hmem v).mpr (List.mem_cons_self ..))
    simp [h₁, h₂]
  · have h₂ : T₂ ≠ [] := by
      cases T₁ with
      | nil => exact False.elim (h₁ rfl)
      | cons v _ => exact List.ne_nil_of_mem ((hmem v).mp (List.mem_cons_self ..))
    have hfin : (T₁.map zoneOf).toFinset = (T₂.map zoneOf).toFinset := by ext z; simp [hmem]
    rw [activeClusterCount_of_ne_nil zoneOf h₁, activeClusterCount_of_ne_nil zoneOf h₂, hfin]

/-- Cluster crossing lower bound: every tour enters a cluster at least `activeClusterCount`
times. -/
theorem activeClusterCount_le_tourCrossings {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    (T : List N) : activeClusterCount zoneOf T ≤ tourCrossings zoneOf T := by
  by_cases hT : T = []
  · simp [hT]
  · rw [activeClusterCount_of_ne_nil zoneOf hT,
      tourCrossings_eq_length_compressedZones_add_one zoneOf hT, ← toFinset_compressedZones]
    exact Nat.add_le_add_right (List.toFinset_card_le _) 1

/-- Nonempty-tour crossing lower bound `(T.map zoneOf).toFinset.card + 1 ≤ tourCrossings`. -/
theorem card_zones_add_one_le_tourCrossings {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    {T : List N} (hT : T ≠ []) :
    (T.map zoneOf).toFinset.card + 1 ≤ tourCrossings zoneOf T := by
  simpa [hT] using activeClusterCount_le_tourCrossings zoneOf T

/-- Exactness: `tourCrossings` attains `activeClusterCount` iff `T` is zone-clustered. -/
theorem tourCrossings_eq_activeClusterCount_iff {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    (T : List N) :
    tourCrossings zoneOf T = activeClusterCount zoneOf T ↔ IsZoneClustered zoneOf T := by
  by_cases hT : T = []
  · simp [hT]
  · rw [activeClusterCount_of_ne_nil zoneOf hT,
      tourCrossings_eq_length_compressedZones_add_one zoneOf hT, ← toFinset_compressedZones,
      isZoneClustered_iff_nodup_compressedZones, Nat.add_right_cancel_iff, eq_comm,
      List.card_toFinset]
    exact ⟨fun h ↦ List.dedup_eq_self.mp (List.Sublist.eq_of_length (List.dedup_sublist _) h),
      fun h ↦ by rw [List.Nodup.dedup h]⟩

/-- Nonempty-tour crossing exactness in terms of `(T.map zoneOf).toFinset.card + 1`. -/
theorem tourCrossings_eq_card_zones_add_one_iff {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    {T : List N} (hT : T ≠ []) :
    tourCrossings zoneOf T = (T.map zoneOf).toFinset.card + 1 ↔ IsZoneClustered zoneOf T := by
  simpa [hT] using tourCrossings_eq_activeClusterCount_iff zoneOf T

theorem excessCrossings_int_nonneg {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (T : List N) :
    (0 : ℤ) ≤ (tourCrossings zoneOf T : ℤ) - (activeClusterCount zoneOf T : ℤ) := by
  have hle := activeClusterCount_le_tourCrossings zoneOf T; omega

/-- Excess inter-cluster crossing penalty `ρ * (crossing(T) - z)` evaluated over `ℝ`. -/
def clusterPenalty {N Z : Type*} [DecidableEq Z] (ρ : ℝ) (zoneOf : N → Z) (T : List N) : ℝ :=
  ρ * ((tourCrossings zoneOf T : ℝ) - (activeClusterCount zoneOf T : ℝ))

lemma clusterPenalty_def {N Z : Type*} [DecidableEq Z] (ρ : ℝ) (zoneOf : N → Z) (T : List N) :
    clusterPenalty ρ zoneOf T =
      ρ * ((tourCrossings zoneOf T : ℝ) - (activeClusterCount zoneOf T : ℝ)) := rfl

@[simp, grind =] lemma clusterPenalty_nil {N Z : Type*} [DecidableEq Z] (ρ : ℝ) (zoneOf : N → Z) :
    clusterPenalty ρ zoneOf [] = 0 := by simp [clusterPenalty_def]

/-- Nonnegativity of `clusterPenalty` for any nonnegative penalty weight `0 ≤ ρ`. -/
theorem clusterPenalty_nonneg {N Z : Type*} [DecidableEq Z] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (zoneOf : N → Z) (T : List N) : 0 ≤ clusterPenalty ρ zoneOf T := by
  rw [clusterPenalty_def]
  have hle : (activeClusterCount zoneOf T : ℝ) ≤ (tourCrossings zoneOf T : ℝ) := by
    exact_mod_cast activeClusterCount_le_tourCrossings zoneOf T
  exact mul_nonneg hρ (sub_nonneg.mpr hle)

/-- For `0 < ρ`, `clusterPenalty ρ zoneOf T = 0` holds iff `T` is zone-clustered. -/
theorem clusterPenalty_eq_zero_iff {N Z : Type*} [DecidableEq Z] {ρ : ℝ} (hρ : 0 < ρ)
    (zoneOf : N → Z) (T : List N) :
    clusterPenalty ρ zoneOf T = 0 ↔ IsZoneClustered zoneOf T := by
  rw [clusterPenalty_def, mul_eq_zero, or_iff_right hρ.ne', sub_eq_zero]
  norm_cast; exact tourCrossings_eq_activeClusterCount_iff zoneOf T

/-- For `0 < ρ`, `clusterPenalty ρ zoneOf T` is positive iff `T` splits at least one zone. -/
theorem clusterPenalty_pos_iff {N Z : Type*} [DecidableEq Z] {ρ : ℝ} (hρ : 0 < ρ)
    (zoneOf : N → Z) (T : List N) :
    0 < clusterPenalty ρ zoneOf T ↔ ¬ IsZoneClustered zoneOf T := by
  rw [← clusterPenalty_eq_zero_iff hρ]
  have hnn := clusterPenalty_nonneg hρ.le zoneOf T
  exact ⟨fun hp heq ↦ hp.ne' heq, fun hne ↦ lt_of_le_of_ne hnn (Ne.symm hne)⟩

/-- Big-$M$ travel-time transformation for the clustered ATSP, adding `M` to inter-cluster arcs. -/
def clusteredCost {N Z : Type*} [DecidableEq Z] (cost : Option N → Option N → ℝ)
    (zoneOf : N → Z) (M : ℝ) (u v : Option N) : ℝ :=
  cost u v + if nodeZone zoneOf u = nodeZone zoneOf v then 0 else M

lemma clusteredCost_def {N Z : Type*} [DecidableEq Z] (cost : Option N → Option N → ℝ)
    (zoneOf : N → Z) (M : ℝ) (u v : Option N) :
    clusteredCost cost zoneOf M u v =
      cost u v + if nodeZone zoneOf u = nodeZone zoneOf v then 0 else M := rfl

@[simp, grind =] lemma clusteredCost_of_eq {N Z : Type*} [DecidableEq Z]
    (cost : Option N → Option N → ℝ) (zoneOf : N → Z) (M : ℝ) {u v : Option N}
    (h : nodeZone zoneOf u = nodeZone zoneOf v) :
    clusteredCost cost zoneOf M u v = cost u v := by simp [clusteredCost_def, h]

@[simp, grind =] lemma clusteredCost_of_ne {N Z : Type*} [DecidableEq Z]
    (cost : Option N → Option N → ℝ) (zoneOf : N → Z) (M : ℝ) {u v : Option N}
    (h : nodeZone zoneOf u ≠ nodeZone zoneOf v) :
    clusteredCost cost zoneOf M u v = cost u v + M := by simp [clusteredCost_def, h]

/-- Exact cost decomposition: transformed cost equals `rootedTourCost cost T + M * crossings`. -/
theorem rootedTourCost_clusteredCost {N Z : Type*} [DecidableEq Z]
    (cost : Option N → Option N → ℝ) (zoneOf : N → Z) (M : ℝ) (T : List N) :
    rootedTourCost (clusteredCost cost zoneOf M) T =
      rootedTourCost cost T + M * (tourCrossings zoneOf T : ℝ) := by
  have hfun : clusteredCost cost zoneOf M = fun u v ↦
      cost u v + if decide (nodeZone zoneOf u ≠ nodeZone zoneOf v) then M else 0 := by
    ext u v; by_cases h : nodeZone zoneOf u = nodeZone zoneOf v <;> simp [h]
  rw [hfun, rootedTourCost_add,
    rootedTourCost_ite_const (fun e ↦ decide (nodeZone zoneOf e.1 ≠ nodeZone zoneOf e.2)),
    ← tourCrossings_def]

/-- Among zone-clustered tours of `stops`, transformed cost differences match original ones. -/
theorem rootedTourCost_clusteredCost_sub_eq_of_isZoneClustered {N Z : Type*} [DecidableEq Z]
    {stops : Finset N} (cost : Option N → Option N → ℝ) (zoneOf : N → Z) (M : ℝ)
    {T₁ T₂ : List N} (hT₁ : IsRouteTour stops T₁) (hT₂ : IsRouteTour stops T₂)
    (hC₁ : IsZoneClustered zoneOf T₁) (hC₂ : IsZoneClustered zoneOf T₂) :
    rootedTourCost (clusteredCost cost zoneOf M) T₁ -
        rootedTourCost (clusteredCost cost zoneOf M) T₂ =
      rootedTourCost cost T₁ - rootedTourCost cost T₂ := by
  have hz := activeClusterCount_eq_of_mem_iff zoneOf fun v ↦ (hT₁.2 v).trans (hT₂.2 v).symm
  rw [rootedTourCost_clusteredCost, rootedTourCost_clusteredCost,
    (tourCrossings_eq_activeClusterCount_iff zoneOf T₁).mpr hC₁,
    (tourCrossings_eq_activeClusterCount_iff zoneOf T₂).mpr hC₂, hz]; ring

/-- Among zone-clustered tours of `stops`, minimizing `clusteredCost` is equivalent to `cost`. -/
theorem rootedTourCost_clusteredCost_le_iff_of_isZoneClustered {N Z : Type*} [DecidableEq Z]
    {stops : Finset N} (cost : Option N → Option N → ℝ) (zoneOf : N → Z) (M : ℝ)
    {T₁ T₂ : List N} (hT₁ : IsRouteTour stops T₁) (hT₂ : IsRouteTour stops T₂)
    (hC₁ : IsZoneClustered zoneOf T₁) (hC₂ : IsZoneClustered zoneOf T₂) :
    rootedTourCost (clusteredCost cost zoneOf M) T₁ ≤
        rootedTourCost (clusteredCost cost zoneOf M) T₂ ↔
      rootedTourCost cost T₁ ≤ rootedTourCost cost T₂ := by
  have hdiff :=
    rootedTourCost_clusteredCost_sub_eq_of_isZoneClustered cost zoneOf M hT₁ hT₂ hC₁ hC₂
  constructor <;> intro h <;> linarith

/-- Big-$M$ exactness theorem: if `T₀` is a zone-clustered tour of `stops`, every tour of `stops`
has travel time at least `L_min`, and `M > rootedTourCost cost T₀ - L_min`, then any tour `T` of
`stops` with `rootedTourCost (clusteredCost cost zoneOf M) T ≤ ... T₀` is zone-clustered. -/
theorem isZoneClustered_of_rootedTourCost_clusteredCost_le {N Z : Type*} [DecidableEq Z]
    {stops : Finset N} {cost : Option N → Option N → ℝ} {zoneOf : N → Z} {M L_min : ℝ}
    {T₀ T : List N} (hT₀ : IsRouteTour stops T₀) (hClust₀ : IsZoneClustered zoneOf T₀)
    (hLmin : ∀ T', IsRouteTour stops T' → L_min ≤ rootedTourCost cost T')
    (hM : rootedTourCost cost T₀ - L_min < M) (hT : IsRouteTour stops T)
    (hle : rootedTourCost (clusteredCost cost zoneOf M) T ≤
      rootedTourCost (clusteredCost cost zoneOf M) T₀) :
    IsZoneClustered zoneOf T := by
  by_contra hnot
  have hz := activeClusterCount_eq_of_mem_iff zoneOf fun v ↦ (hT.2 v).trans (hT₀.2 v).symm
  have hc₀ := (tourCrossings_eq_activeClusterCount_iff zoneOf T₀).mpr hClust₀
  have hlt_c := lt_of_le_of_ne (activeClusterCount_le_tourCrossings zoneOf T) fun heq ↦
    hnot ((tourCrossings_eq_activeClusterCount_iff zoneOf T).mp heq.symm)
  have hstep_real : (1 : ℝ) ≤ (tourCrossings zoneOf T : ℝ) - (tourCrossings zoneOf T₀ : ℝ) := by
    have hcast : (tourCrossings zoneOf T₀ : ℝ) + 1 ≤ (tourCrossings zoneOf T : ℝ) := by
      exact_mod_cast (show tourCrossings zoneOf T₀ + 1 ≤ tourCrossings zoneOf T by omega)
    linarith
  have hM_pos : 0 < M := by linarith [hLmin T₀ hT₀]
  rw [rootedTourCost_clusteredCost, rootedTourCost_clusteredCost] at hle
  nlinarith [hLmin T hT]

/-- Full-instance Big-$M$ exactness corollary for `IsValidCustomerTour` on a finite stop set `N`. -/
theorem isZoneClustered_of_validCustomerTour_clusteredCost_le {N Z : Type*} [Finite N]
    [DecidableEq Z] {cost : Option N → Option N → ℝ} {zoneOf : N → Z} {M L_min : ℝ}
    {T₀ T : List N} (hT₀ : IsValidCustomerTour T₀) (hClust₀ : IsZoneClustered zoneOf T₀)
    (hLmin : ∀ T', IsValidCustomerTour T' → L_min ≤ rootedTourCost cost T')
    (hM : rootedTourCost cost T₀ - L_min < M) (hT : IsValidCustomerTour T)
    (hle : rootedTourCost (clusteredCost cost zoneOf M) T ≤
      rootedTourCost (clusteredCost cost zoneOf M) T₀) :
    IsZoneClustered zoneOf T := by
  let _ := Fintype.ofFinite N
  exact isZoneClustered_of_rootedTourCost_clusteredCost_le
    (isValidCustomerTour_iff_isRouteTour_univ.mp hT₀) hClust₀
    (fun T' hT' ↦ hLmin T' (isValidCustomerTour_iff_isRouteTour_univ.mpr hT')) hM
    (isValidCustomerTour_iff_isRouteTour_univ.mp hT) hle

/-- Exact optimality equivalence for the Big-$M$ clustered ATSP transformation. -/
theorem isOptimalClusteredTour_iff_isOptimalTransformedTour {N Z : Type*} [DecidableEq Z]
    {stops : Finset N} {cost : Option N → Option N → ℝ} {zoneOf : N → Z} {M L_min : ℝ}
    {T₀ Tstar : List N} (hT₀ : IsRouteTour stops T₀) (hClust₀ : IsZoneClustered zoneOf T₀)
    (hLmin : ∀ T', IsRouteTour stops T' → L_min ≤ rootedTourCost cost T')
    (hM : rootedTourCost cost T₀ - L_min < M) (hTstar : IsRouteTour stops Tstar) :
    (IsZoneClustered zoneOf Tstar ∧
        ∀ T, IsRouteTour stops T → IsZoneClustered zoneOf T →
          rootedTourCost cost Tstar ≤ rootedTourCost cost T) ↔
      (∀ T, IsRouteTour stops T →
        rootedTourCost (clusteredCost cost zoneOf M) Tstar ≤
          rootedTourCost (clusteredCost cost zoneOf M) T) := by
  refine ⟨fun ⟨hCstar, hopt⟩ T hT ↦ ?_, fun hopt ↦ ?_⟩
  · by_cases hCT : IsZoneClustered zoneOf T
    · exact (rootedTourCost_clusteredCost_le_iff_of_isZoneClustered
        cost zoneOf M hTstar hT hCstar hCT).mpr (hopt T hT hCT)
    · have hle₀ := (rootedTourCost_clusteredCost_le_iff_of_isZoneClustered
        cost zoneOf M hTstar hT₀ hCstar hClust₀).mpr (hopt T₀ hT₀ hClust₀)
      have hgt : rootedTourCost (clusteredCost cost zoneOf M) T₀ <
          rootedTourCost (clusteredCost cost zoneOf M) T := by
        by_contra hng; push Not at hng
        exact hCT (isZoneClustered_of_rootedTourCost_clusteredCost_le hT₀ hClust₀ hLmin hM hT hng)
      linarith
  · have hCstar := isZoneClustered_of_rootedTourCost_clusteredCost_le
      hT₀ hClust₀ hLmin hM hTstar (hopt T₀ hT₀)
    exact ⟨hCstar, fun T hT hCT ↦ (rootedTourCost_clusteredCost_le_iff_of_isZoneClustered
      cost zoneOf M hTstar hT hCstar hCT).mp (hopt T hT)⟩

/-! ### §4.3 Delivery Time Windows with Early-Arrival Waiting and Late-Arrival Penalty -/

/-- Delivery time window `[earliest, latest]` with `earliest ≤ latest`. -/
@[ext]
structure TimeWindow where
  /-- Window opening time before which early arrivals wait. -/
  earliest : ℝ
  /-- Window closing time after which late arrivals incur penalty seconds. -/
  latest : ℝ
  /-- Well-formedness condition `earliest ≤ latest`. -/
  earliest_le_latest : by exact earliest ≤ latest

/-- Service start time at stop `u` upon arriving at `arr`, waiting until `w.earliest` if early. -/
def stopStartTime {N : Type*} (window : Option N → Option TimeWindow) (u : Option N)
    (arr : ℝ) : ℝ :=
  match window u with | none => arr | some w => max arr w.earliest

lemma stopStartTime_def {N : Type*} (window : Option N → Option TimeWindow) (u : Option N)
    (arr : ℝ) :
    stopStartTime window u arr =
      match window u with | none => arr | some w => max arr w.earliest := rfl

@[simp, grind =] lemma stopStartTime_of_none {N : Type*} {window : Option N → Option TimeWindow}
    {u : Option N} (h : window u = none) (arr : ℝ) : stopStartTime window u arr = arr := by
  simp [stopStartTime_def, h]

@[simp] lemma stopStartTime_of_some {N : Type*} {window : Option N → Option TimeWindow}
    {u : Option N} {w : TimeWindow} (h : window u = some w) (arr : ℝ) :
    stopStartTime window u arr = max arr w.earliest := by simp [stopStartTime_def, h]

/-- Early-arrival waiting time at stop `u` upon arriving at time `arr`. -/
def stopWaitTime {N : Type*} (window : Option N → Option TimeWindow) (u : Option N) (arr : ℝ) : ℝ :=
  match window u with | none => 0 | some w => max 0 (w.earliest - arr)

lemma stopWaitTime_def {N : Type*} (window : Option N → Option TimeWindow) (u : Option N)
    (arr : ℝ) :
    stopWaitTime window u arr =
      match window u with | none => 0 | some w => max 0 (w.earliest - arr) := rfl

@[simp, grind =] lemma stopWaitTime_of_none {N : Type*} {window : Option N → Option TimeWindow}
    {u : Option N} (h : window u = none) (arr : ℝ) : stopWaitTime window u arr = 0 := by
  simp [stopWaitTime_def, h]

@[simp] lemma stopWaitTime_of_some {N : Type*} {window : Option N → Option TimeWindow}
    {u : Option N} {w : TimeWindow} (h : window u = some w) (arr : ℝ) :
    stopWaitTime window u arr = max 0 (w.earliest - arr) := by simp [stopWaitTime_def, h]

/-- Late-arrival violation in seconds at stop `u` upon arriving at time `arr`. -/
def stopLateSeconds {N : Type*} (window : Option N → Option TimeWindow) (u : Option N)
    (arr : ℝ) : ℝ :=
  match window u with | none => 0 | some w => max 0 (arr - w.latest)

lemma stopLateSeconds_def {N : Type*} (window : Option N → Option TimeWindow) (u : Option N)
    (arr : ℝ) :
    stopLateSeconds window u arr =
      match window u with | none => 0 | some w => max 0 (arr - w.latest) := rfl

@[simp, grind =] lemma stopLateSeconds_of_none {N : Type*} {window : Option N → Option TimeWindow}
    {u : Option N} (h : window u = none) (arr : ℝ) : stopLateSeconds window u arr = 0 := by
  simp [stopLateSeconds_def, h]

@[simp] lemma stopLateSeconds_of_some {N : Type*} {window : Option N → Option TimeWindow}
    {u : Option N} {w : TimeWindow} (h : window u = some w) (arr : ℝ) :
    stopLateSeconds window u arr = max 0 (arr - w.latest) := by simp [stopLateSeconds_def, h]

/-- Departure time from stop `u` after any early-arrival waiting plus `service u`. -/
def stopDepartureTime {N : Type*} (service : Option N → ℝ) (window : Option N → Option TimeWindow)
    (u : Option N) (arr : ℝ) : ℝ := stopStartTime window u arr + service u

lemma stopDepartureTime_def {N : Type*} (service : Option N → ℝ)
    (window : Option N → Option TimeWindow) (u : Option N) (arr : ℝ) :
    stopDepartureTime service window u arr = stopStartTime window u arr + service u := rfl

theorem stopWaitTime_nonneg {N : Type*} (window : Option N → Option TimeWindow) (u : Option N)
    (arr : ℝ) : 0 ≤ stopWaitTime window u arr := by cases h : window u <;> simp [h]

theorem stopLateSeconds_nonneg {N : Type*} (window : Option N → Option TimeWindow) (u : Option N)
    (arr : ℝ) : 0 ≤ stopLateSeconds window u arr := by cases h : window u <;> simp [h]

/-- Service start time equals arrival time plus early-arrival waiting time. -/
theorem stopStartTime_eq_add_stopWaitTime {N : Type*} (window : Option N → Option TimeWindow)
    (u : Option N) (arr : ℝ) :
    stopStartTime window u arr = arr + stopWaitTime window u arr := by
  cases h : window u with
  | none => simp [h]
  | some w =>
    simp only [stopStartTime_of_some h, stopWaitTime_of_some h]
    rcases le_total arr w.earliest with hle | hge
    · rw [max_eq_right hle, max_eq_right (sub_nonneg.mpr hle)]; ring
    · rw [max_eq_left hge, max_eq_left (sub_nonpos.mpr hge)]; ring

/-- Early arrivals never cause an early violation: service begins no earlier than `w.earliest`. -/
theorem earliest_le_stopStartTime {N : Type*} {window : Option N → Option TimeWindow}
    {u : Option N} {w : TimeWindow} (hw : window u = some w) (arr : ℝ) :
    w.earliest ≤ stopStartTime window u arr := by simp [hw]

theorem stopLateSeconds_eq_zero_iff {N : Type*} (window : Option N → Option TimeWindow)
    (u : Option N) (arr : ℝ) :
    stopLateSeconds window u arr = 0 ↔ ∀ w : TimeWindow, window u = some w → arr ≤ w.latest := by
  cases h : window u with
  | none => simp [h]
  | some w =>
    simp only [stopLateSeconds_of_some h, max_eq_left_iff, sub_nonpos, Option.some.injEq,
      forall_eq']

/-- Arriving by `w.latest` is equivalent to starting service in `[w.earliest, w.latest]`. -/
theorem arrival_le_latest_iff_stopStartTime_mem {N : Type*}
    {window : Option N → Option TimeWindow} {u : Option N} {w : TimeWindow}
    (hw : window u = some w) (arr : ℝ) :
    arr ≤ w.latest ↔ w.earliest ≤ stopStartTime window u arr ∧
      stopStartTime window u arr ≤ w.latest := by
  rw [stopStartTime_of_some hw, max_le_iff]
  exact ⟨fun h ↦ ⟨le_max_right _ _, h, w.earliest_le_latest⟩, fun h ↦ h.2.1⟩

/-- Per-step schedule record produced during a single pass along a tour. -/
@[ext]
structure ScheduleRecord (N : Type*) where
  /-- Visited node (`some v` for customer stop `v`, `none` on depot return). -/
  node : Option N
  /-- Arrival timestamp at `node`. -/
  arrival : ℝ
  /-- Service start timestamp at `node` after early-arrival waiting. -/
  start : ℝ
  /-- Waiting duration incurred before service starts. -/
  wait : ℝ
  /-- Late-arrival violation in seconds at `node`. -/
  lateness : ℝ
  /-- Departure timestamp from `node` after service completion. -/
  departure : ℝ

/-- Single-stop schedule step upon reaching `u` at timestamp `arr`. -/
def stepScheduleRecord {N : Type*} (service : Option N → ℝ)
    (window : Option N → Option TimeWindow) (u : Option N) (arr : ℝ) : ScheduleRecord N :=
  ⟨u, arr, stopStartTime window u arr, stopWaitTime window u arr, stopLateSeconds window u arr,
    stopDepartureTime service window u arr⟩

lemma stepScheduleRecord_def {N : Type*} (service : Option N → ℝ)
    (window : Option N → Option TimeWindow) (u : Option N) (arr : ℝ) :
    stepScheduleRecord service window u arr =
      ⟨u, arr, stopStartTime window u arr, stopWaitTime window u arr, stopLateSeconds window u arr,
        stopDepartureTime service window u arr⟩ := rfl

@[simp, grind =] lemma stepScheduleRecord_node {N : Type*} (service : Option N → ℝ)
    (window : Option N → Option TimeWindow) (u : Option N) (arr : ℝ) :
    (stepScheduleRecord service window u arr).node = u := rfl

@[simp, grind =] lemma stepScheduleRecord_wait {N : Type*} (service : Option N → ℝ)
    (window : Option N → Option TimeWindow) (u : Option N) (arr : ℝ) :
    (stepScheduleRecord service window u arr).wait = stopWaitTime window u arr := rfl

@[simp, grind =] lemma stepScheduleRecord_lateness {N : Type*} (service : Option N → ℝ)
    (window : Option N → Option TimeWindow) (u : Option N) (arr : ℝ) :
    (stepScheduleRecord service window u arr).lateness = stopLateSeconds window u arr := rfl

@[simp, grind =] lemma stepScheduleRecord_departure {N : Type*} (service : Option N → ℝ)
    (window : Option N → Option TimeWindow) (u : Option N) (arr : ℝ) :
    (stepScheduleRecord service window u arr).departure =
      stopDepartureTime service window u arr := rfl

/-- Single-pass schedule propagation from `(prev, dep)` across a list of target nodes. -/
def propagateSchedule {N : Type*} (cost : Option N → Option N → ℝ) (service : Option N → ℝ)
    (window : Option N → Option TimeWindow) :
    Option N → ℝ → List (Option N) → List (ScheduleRecord N)
  | _, _, [] => []
  | prev, dep, u :: us =>
      let r := stepScheduleRecord service window u (dep + cost prev u)
      r :: propagateSchedule cost service window u r.departure us

@[simp, grind =] lemma propagateSchedule_nil {N : Type*} (cost : Option N → Option N → ℝ)
    (service : Option N → ℝ) (window : Option N → Option TimeWindow) (prev : Option N) (dep : ℝ) :
    propagateSchedule cost service window prev dep [] = [] := rfl

@[simp, grind =] lemma propagateSchedule_cons {N : Type*} (cost : Option N → Option N → ℝ)
    (service : Option N → ℝ) (window : Option N → Option TimeWindow) (prev u : Option N)
    (dep : ℝ) (us : List (Option N)) :
    propagateSchedule cost service window prev dep (u :: us) =
      let r := stepScheduleRecord service window u (dep + cost prev u)
      r :: propagateSchedule cost service window u r.departure us := rfl

@[simp, grind =] lemma map_node_propagateSchedule {N : Type*} (cost : Option N → Option N → ℝ)
    (service : Option N → ℝ) (window : Option N → Option TimeWindow) (prev : Option N)
    (dep : ℝ) (us : List (Option N)) :
    (propagateSchedule cost service window prev dep us).map ScheduleRecord.node = us := by
  induction us generalizing prev dep with
  | nil => rfl
  | cons _ _ ih => simp [ih, stepScheduleRecord]

@[simp, grind =] lemma length_propagateSchedule {N : Type*} (cost : Option N → Option N → ℝ)
    (service : Option N → ℝ) (window : Option N → Option TimeWindow) (prev : Option N)
    (dep : ℝ) (us : List (Option N)) :
    (propagateSchedule cost service window prev dep us).length = us.length := by
  induction us generalizing prev dep with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private lemma mem_propagateSchedule_eq_step {N : Type*} {cost : Option N → Option N → ℝ}
    {service : Option N → ℝ} {window : Option N → Option TimeWindow} {prev : Option N}
    {dep : ℝ} {us : List (Option N)} {r : ScheduleRecord N}
    (hr : r ∈ propagateSchedule cost service window prev dep us) :
    r = stepScheduleRecord service window r.node r.arrival := by
  induction us generalizing prev dep with
  | nil => simp at hr
  | cons _ _ ih =>
    simp only [propagateSchedule_cons, List.mem_cons] at hr
    rcases hr with rfl | htail <;> [rfl; exact ih htail]

/-- Single-pass schedule along customer stops `T` starting from `none` at departure time `t₀`. -/
def customerSchedule {N : Type*} (cost : Option N → Option N → ℝ) (service : Option N → ℝ)
    (window : Option N → Option TimeWindow) (t₀ : ℝ) (T : List N) : List (ScheduleRecord N) :=
  propagateSchedule cost service window none t₀ (T.map some)

lemma customerSchedule_def {N : Type*} (cost : Option N → Option N → ℝ) (service : Option N → ℝ)
    (window : Option N → Option TimeWindow) (t₀ : ℝ) (T : List N) :
    customerSchedule cost service window t₀ T =
      propagateSchedule cost service window none t₀ (T.map some) := rfl

/-- Single-pass schedule along `(Optimization.tourNodes T).tail` (`T.map some ++ [none]`). -/
def tourSchedule {N : Type*} (cost : Option N → Option N → ℝ) (service : Option N → ℝ)
    (window : Option N → Option TimeWindow) (t₀ : ℝ) (T : List N) : List (ScheduleRecord N) :=
  propagateSchedule cost service window none t₀ (Optimization.tourNodes T).tail

lemma tourSchedule_def {N : Type*} (cost : Option N → Option N → ℝ) (service : Option N → ℝ)
    (window : Option N → Option TimeWindow) (t₀ : ℝ) (T : List N) :
    tourSchedule cost service window t₀ T =
      propagateSchedule cost service window none t₀ (Optimization.tourNodes T).tail := rfl

@[simp, grind =] lemma length_customerSchedule {N : Type*} (cost : Option N → Option N → ℝ)
    (service : Option N → ℝ) (window : Option N → Option TimeWindow) (t₀ : ℝ) (T : List N) :
    (customerSchedule cost service window t₀ T).length = T.length := by simp [customerSchedule_def]

@[simp, grind =] lemma length_tourSchedule {N : Type*} (cost : Option N → Option N → ℝ)
    (service : Option N → ℝ) (window : Option N → Option TimeWindow) (t₀ : ℝ) (T : List N) :
    (tourSchedule cost service window t₀ T).length = T.length + 1 := by
  simp [tourSchedule_def, Optimization.tourNodes_def]

/-- Total late-arrival penalty in seconds accumulated across a single pass through `T`. -/
def timeWindowPenalty {N : Type*} (cost : Option N → Option N → ℝ) (service : Option N → ℝ)
    (window : Option N → Option TimeWindow) (t₀ : ℝ) (T : List N) : ℝ :=
  ((tourSchedule cost service window t₀ T).map ScheduleRecord.lateness).sum

lemma timeWindowPenalty_def {N : Type*} (cost : Option N → Option N → ℝ) (service : Option N → ℝ)
    (window : Option N → Option TimeWindow) (t₀ : ℝ) (T : List N) :
    timeWindowPenalty cost service window t₀ T =
      ((tourSchedule cost service window t₀ T).map ScheduleRecord.lateness).sum := rfl

private lemma propagateSchedule_lateness_append_none {N : Type*}
    (cost : Option N → Option N → ℝ) (service : Option N → ℝ)
    {window : Option N → Option TimeWindow} (hw_none : window none = none) :
    ∀ (us : List (Option N)) (prev : Option N) (dep : ℝ),
      ((propagateSchedule cost service window prev dep (us ++ [none])).map
        ScheduleRecord.lateness).sum =
      ((propagateSchedule cost service window prev dep us).map ScheduleRecord.lateness).sum
  | [], _, _ => by simp [stepScheduleRecord, stopLateSeconds_of_none hw_none]
  | _ :: us, _, _ => by
    simp only [List.cons_append, propagateSchedule_cons, List.map_cons, List.sum_cons]
    rw [propagateSchedule_lateness_append_none cost service hw_none us]

/-- When `window none = none`, `timeWindowPenalty` equals the customer-stop lateness sum. -/
theorem timeWindowPenalty_eq_customerSchedule_sum {N : Type*} (cost : Option N → Option N → ℝ)
    (service : Option N → ℝ) {window : Option N → Option TimeWindow} (hw_none : window none = none)
    (t₀ : ℝ) (T : List N) :
    timeWindowPenalty cost service window t₀ T =
      ((customerSchedule cost service window t₀ T).map ScheduleRecord.lateness).sum :=
  propagateSchedule_lateness_append_none cost service hw_none (T.map some) none t₀

/-- Zero early-arrival violations: at every windowed stop in `tourSchedule`,
`w.earliest ≤ r.start`. -/
theorem zero_early_violation_of_mem_tourSchedule {N : Type*} {cost : Option N → Option N → ℝ}
    {service : Option N → ℝ} {window : Option N → Option TimeWindow} {t₀ : ℝ} {T : List N}
    {r : ScheduleRecord N} (hr : r ∈ tourSchedule cost service window t₀ T) {w : TimeWindow}
    (hw : window r.node = some w) : w.earliest ≤ r.start := by
  have hstart : r.start = stopStartTime window r.node r.arrival :=
    congrArg ScheduleRecord.start (mem_propagateSchedule_eq_step hr)
  rw [hstart]; exact earliest_le_stopStartTime hw r.arrival

/-- Zero early-arrival violations across all customer stops in `customerSchedule`. -/
theorem zero_early_violation_of_mem_customerSchedule {N : Type*} {cost : Option N → Option N → ℝ}
    {service : Option N → ℝ} {window : Option N → Option TimeWindow} {t₀ : ℝ} {T : List N}
    {r : ScheduleRecord N} (hr : r ∈ customerSchedule cost service window t₀ T) {w : TimeWindow}
    (hw : window r.node = some w) : w.earliest ≤ r.start := by
  have hstart : r.start = stopStartTime window r.node r.arrival :=
    congrArg ScheduleRecord.start (mem_propagateSchedule_eq_step hr)
  rw [hstart]; exact earliest_le_stopStartTime hw r.arrival

/-- Nonnegativity of `timeWindowPenalty` on every tour. -/
theorem timeWindowPenalty_nonneg {N : Type*} (cost : Option N → Option N → ℝ)
    (service : Option N → ℝ) (window : Option N → Option TimeWindow) (t₀ : ℝ) (T : List N) :
    0 ≤ timeWindowPenalty cost service window t₀ T := by
  rw [timeWindowPenalty_def]
  refine List.sum_nonneg fun x hx ↦ ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  have hlate : r.lateness = stopLateSeconds window r.node r.arrival :=
    congrArg ScheduleRecord.lateness (mem_propagateSchedule_eq_step hr)
  rw [hlate]; exact stopLateSeconds_nonneg window r.node r.arrival

private lemma sum_nonneg_eq_zero_iff {l : List ℝ} (hnn : ∀ x ∈ l, 0 ≤ x) :
    l.sum = 0 ↔ ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : 0 ≤ x := hnn x (List.mem_cons_self ..)
    have hxs_nn : ∀ y ∈ xs, 0 ≤ y := fun y hy ↦ hnn y (List.mem_cons_of_mem x hy)
    have hsum_nn : 0 ≤ xs.sum := List.sum_nonneg hxs_nn
    simp only [List.sum_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun h ↦ ⟨by linarith, (ih hxs_nn).mp (by linarith)⟩,
      fun ⟨hx0, hxs0⟩ ↦ by rw [hx0, (ih hxs_nn).mpr hxs0, add_zero]⟩

/-- `timeWindowPenalty` vanishes iff every windowed stop is reached on or before `w.latest`. -/
theorem timeWindowPenalty_eq_zero_iff_arrival_le_latest {N : Type*}
    (cost : Option N → Option N → ℝ) (service : Option N → ℝ)
    (window : Option N → Option TimeWindow) (t₀ : ℝ) (T : List N) :
    timeWindowPenalty cost service window t₀ T = 0 ↔
      ∀ r ∈ tourSchedule cost service window t₀ T,
        ∀ w : TimeWindow, window r.node = some w → r.arrival ≤ w.latest := by
  rw [timeWindowPenalty_def, sum_nonneg_eq_zero_iff]
  · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun r hr ↦ ?_
    have hlate : r.lateness = stopLateSeconds window r.node r.arrival :=
      congrArg ScheduleRecord.lateness (mem_propagateSchedule_eq_step hr)
    rw [hlate, stopLateSeconds_eq_zero_iff]
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have hlate : r.lateness = stopLateSeconds window r.node r.arrival :=
      congrArg ScheduleRecord.lateness (mem_propagateSchedule_eq_step hr)
    rw [hlate]; exact stopLateSeconds_nonneg window r.node r.arrival

/-- `timeWindowPenalty = 0` iff service starts in `[w.earliest, w.latest]` at windowed stops. -/
theorem timeWindowPenalty_eq_zero_iff_start_mem_window {N : Type*}
    (cost : Option N → Option N → ℝ) (service : Option N → ℝ)
    (window : Option N → Option TimeWindow) (t₀ : ℝ) (T : List N) :
    timeWindowPenalty cost service window t₀ T = 0 ↔
      ∀ r ∈ tourSchedule cost service window t₀ T,
        ∀ w : TimeWindow, window r.node = some w →
          w.earliest ≤ r.start ∧ r.start ≤ w.latest := by
  rw [timeWindowPenalty_eq_zero_iff_arrival_le_latest]
  refine forall₂_congr fun r hr ↦ forall₂_congr fun w hw ↦ ?_
  have hstart : r.start = stopStartTime window r.node r.arrival :=
    congrArg ScheduleRecord.start (mem_propagateSchedule_eq_step hr)
  rw [hstart, arrival_le_latest_iff_stopStartTime_mem hw]

end Papers.arxiv_2112_15192
