module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "Probabilistic
   Analysis of Euclidean Capacitated Vehicle Routing", arXiv:2109.06958,
   https://arxiv.org/abs/2109.06958, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2021.43. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Semantic API for Euclidean CVRP

This module defines the Euclidean and general metric Capacitated Vehicle Routing Problem (CVRP),
Traveling Salesman Problem (TSP) tours, the Iterated Tour Partitioning (ITP) algorithm,
multiple-depot CVRP, nearest-neighbor distances, and the random i.i.d. uniform point model on
bounded measurable subsets of `ℝ²` (`EuclideanSpace ℝ (Fin 2)`), following Sections 1–2 and 4.4 of
Mathieu and Zhou (`arXiv:2109.06958`).

## Main definitions

- `pathCost`, `depotTourCost`, `cycleCost`: lengths of paths, depot routes, and closed tours.
- `IsTSPTour`, `tspCost`: traveling salesman tours and optimal TSP cost on a finite point set.
- `radialCost`, `IsCVRPSolution`, `IsPartitionCVRPSolution`, `cvrpCost`, `cvrpOpt`: single-depot
  CVRP instances, solutions, and optimal cost.
- `splitChunks`, `itpRoutes`, `splitWeight`, `itpCost`: Altinkemer–Gavish ITP algorithm.
- `nnDist`, `nearestDepotDist`: nearest-neighbor distance to a finite set.
- `MultiDepotRoute`, `multiDepotRadialCost`, `IsMultiDepotCVRPSolution`, `multiDepotCvrpCost`,
  `multiDepotCvrpOpt`, `IsClosestDepotAssignment`, `multiDepotItpCost`: multiple-depot CVRP.
- `Plane`, `unitSquare`, `uniformMeasure`, `IsUniformIID`, `sampleFinset`, `EventAAS`, `xi`,
  `betaLower`, `betaUpper`: 2D Euclidean probabilistic setting and analytical constants.
-/

public section

namespace Papers.arxiv_2109_06958

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

section MetricDefinitions

variable {X : Type*} [PseudoMetricSpace X]

/-- Euclidean or metric length of a polygonal path `x₁, x₂, …, xₘ`. -/
def pathCost : List X → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => dist a b + pathCost (b :: rest)

/-- Cost of a vehicle route starting and ending at depot `O` and visiting customers `r`. -/
def depotTourCost (O : X) (r : List X) : ℝ :=
  pathCost (O :: r ++ [O])

/-- Cost of a closed tour visiting the vertices of `t` in cyclic order. -/
def cycleCost : List X → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => pathCost (a :: b :: rest ++ [a])

/-- A list `t` is a traveling salesman tour on a finite set `S` if it has no duplicate vertices and
visits every point of `S`. -/
def IsTSPTour (S : Finset X) (t : List X) : Prop :=
  t.Nodup ∧ ∀ x, x ∈ t ↔ x ∈ S

/-- Optimal traveling salesman tour cost on a finite set `S`. -/
noncomputable def tspCost (S : Finset X) : ℝ :=
  sInf { c : ℝ | ∃ t, IsTSPTour S t ∧ cycleCost t = c }

/-- Radial cost `(2 / k) * ∑_{x ∈ V} dist O x` for customer set `V`, depot `O`, and capacity `k`. -/
noncomputable def radialCost (O : X) (k : ℕ) (V : Finset X) : ℝ :=
  (2 / (k : ℝ)) * ∑ x ∈ V, dist O x

/-- A list of customer routes is a feasible CVRP solution for capacity `k` and customer set `V` if
every route visits at most `k` customers from `V` and every customer in `V` is visited. -/
def IsCVRPSolution (k : ℕ) (V : Finset X) (routes : List (List X)) : Prop :=
  (∀ r ∈ routes, r.length ≤ k ∧ ∀ x ∈ r, x ∈ V) ∧
  (∀ x ∈ V, ∃ r ∈ routes, x ∈ r)

/-- A canonical partitioning CVRP solution consists of nonempty, duplicate-free, pairwise disjoint
routes of length at most `k` whose union is `V`. -/
def IsPartitionCVRPSolution (k : ℕ) (V : Finset X) (routes : List (List X)) : Prop :=
  IsCVRPSolution k V routes ∧
  (∀ r ∈ routes, r ≠ [] ∧ r.Nodup) ∧
  routes.flatten.Nodup

/-- Total cost of a collection of vehicle routes starting and ending at depot `O`. -/
def cvrpCost (O : X) (routes : List (List X)) : ℝ :=
  (routes.map (depotTourCost O)).sum

/-- Optimal CVRP cost for depot `O`, capacity `k`, and customer set `V`. -/
noncomputable def cvrpOpt (O : X) (k : ℕ) (V : Finset X) : ℝ :=
  sInf { c : ℝ | ∃ routes, IsCVRPSolution k V routes ∧ cvrpCost O routes = c }

/-- Split a list into consecutive nonempty segments of length at most `k` (when `0 < k`). -/
def splitChunks (k : ℕ) : List X → List (List X)
  | [] => []
  | a :: rest =>
    if _hk : 0 < k then
      (a :: rest).take k :: splitChunks k ((a :: rest).drop k)
    else
      [a :: rest]
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- Candidate solution `S_s` (`1 ≤ s ≤ k`) produced by the Iterated Tour Partitioning algorithm on
customer order `c`: first segment of length `s`, followed by segments of length `k`. -/
def itpRoutes (k s : ℕ) (c : List X) : List (List X) :=
  match c with
  | [] => []
  | a :: rest => (a :: rest).take s :: splitChunks k ((a :: rest).drop s)

/-- Weight `dist O u + dist O v - dist u v` of a splitting pair `(u, v)` with respect to depot `O`.
-/
def splitWeight (O u v : X) : ℝ :=
  dist O u + dist O v - dist u v

/-- Cost of the Iterated Tour Partitioning (ITP) algorithm on customer order `c` (representing the
tour `(O, c₁, …, cₙ, O)`), taking the minimum over all shifts `s ∈ {1, …, k}`. -/
noncomputable def itpCost (O : X) (k : ℕ) (c : List X) : ℝ :=
  if hk : 0 < k then
    Finset.inf' (Finset.univ : Finset (Fin k)) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      (fun i ↦ cvrpCost O (itpRoutes k (i.val + 1) c))
  else
    0

/-- Distance from `x` to a closest point in a finite set `S` (zero when `S` is empty; callers guard
nonemptiness explicitly). -/
noncomputable def nnDist (x : X) (S : Finset X) : ℝ :=
  if h : S.Nonempty then S.inf' h (fun y ↦ dist x y) else 0

/-- A route in a multiple-depot CVRP solution specifies its home depot and its customer list. -/
@[ext]
structure MultiDepotRoute (X : Type*) where
  /-- Home depot where the route begins and ends. -/
  depot : X
  /-- Ordered list of customers visited on the route. -/
  customers : List X

/-- Distance from `x` to the nearest depot in a finite depot set `S`. -/
noncomputable def nearestDepotDist (S : Finset X) (x : X) : ℝ :=
  nnDist x S

/-- Generalized radial cost `(2 / k) * ∑_{x ∈ V} min_{O ∈ S} dist O x` for multiple depots `S`. -/
noncomputable def multiDepotRadialCost (S : Finset X) (k : ℕ) (V : Finset X) : ℝ :=
  (2 / (k : ℝ)) * ∑ x ∈ V, nearestDepotDist S x

/-- Feasibility of a multiple-depot CVRP solution with depot set `S`, capacity `k`, and customer
set `V`: every route starts and ends at a depot in `S` and visits at most `k` customers from `V`,
and every customer in `V` is covered. -/
def IsMultiDepotCVRPSolution (S : Finset X) (k : ℕ) (V : Finset X)
    (routes : List (MultiDepotRoute X)) : Prop :=
  (∀ r ∈ routes, r.depot ∈ S ∧ r.customers.length ≤ k ∧ ∀ x ∈ r.customers, x ∈ V) ∧
  (∀ x ∈ V, ∃ r ∈ routes, x ∈ r.customers)

/-- Total cost of a multiple-depot CVRP solution. -/
def multiDepotCvrpCost (routes : List (MultiDepotRoute X)) : ℝ :=
  (routes.map (fun r ↦ depotTourCost r.depot r.customers)).sum

/-- Optimal multiple-depot CVRP cost for depot set `S`, capacity `k`, and customer set `V`. -/
noncomputable def multiDepotCvrpOpt (S : Finset X) (k : ℕ) (V : Finset X) : ℝ :=
  sInf { c : ℝ | ∃ routes, IsMultiDepotCVRPSolution S k V routes ∧ multiDepotCvrpCost routes = c }

/-- A valid Voronoi assignment partitions `V` among the depots `S` by sending each customer `x ∈ V`
to a closest depot in `S`. -/
def IsClosestDepotAssignment (S : Finset X) (V : Finset X) (assign : X → X) : Prop :=
  ∀ x ∈ V, assign x ∈ S ∧ dist (assign x) x = nearestDepotDist S x

/-- Total cost of the generalized multiple-depot ITP algorithm of Bompadre–Dror–Orlin given a
closest-depot assignment and one customer tour `tours O` per depot `O ∈ S`. -/
noncomputable def multiDepotItpCost (S : Finset X) (k : ℕ) (tours : X → List X) : ℝ :=
  ∑ O ∈ S, itpCost O k (tours O)

/-! ### Path, depot-tour, and cycle cost API -/

@[simp]
theorem pathCost_nil : pathCost ([] : List X) = 0 := by rw [pathCost]

@[simp]
theorem pathCost_singleton (a : X) : pathCost [a] = 0 := by rw [pathCost]

@[simp]
theorem pathCost_cons_cons (a b : X) (rest : List X) :
    pathCost (a :: b :: rest) = dist a b + pathCost (b :: rest) := by rw [pathCost]

theorem pathCost_nonneg : ∀ l : List X, 0 ≤ pathCost l
  | [] => by simp
  | [_] => by simp
  | _ :: b :: rest => add_nonneg dist_nonneg (pathCost_nonneg (b :: rest))

theorem depotTourCost_eq (O : X) (r : List X) :
    depotTourCost O r = pathCost (O :: r ++ [O]) := by rw [depotTourCost]

theorem depotTourCost_nonneg (O : X) (r : List X) : 0 ≤ depotTourCost O r :=
  pathCost_nonneg _

@[simp]
theorem depotTourCost_nil (O : X) : depotTourCost O [] = 0 := by
  simp [depotTourCost]

@[simp]
theorem depotTourCost_singleton (O x : X) : depotTourCost O [x] = 2 * dist O x := by
  simp [depotTourCost, dist_comm, two_mul]

@[simp]
theorem cycleCost_nil : cycleCost ([] : List X) = 0 := by rw [cycleCost]

@[simp]
theorem cycleCost_singleton (a : X) : cycleCost [a] = 0 := by rw [cycleCost]

theorem cycleCost_cons_cons (a b : X) (rest : List X) :
    cycleCost (a :: b :: rest) = pathCost (a :: b :: rest ++ [a]) := by rw [cycleCost]

@[simp]
theorem cycleCost_pair (a b : X) : cycleCost [a, b] = 2 * dist a b := by
  simp [cycleCost, dist_comm, two_mul]

theorem cycleCost_nonneg : ∀ l : List X, 0 ≤ cycleCost l
  | [] => by simp
  | [_] => by simp
  | _ :: _ :: _ => by rw [cycleCost]; exact pathCost_nonneg _

theorem cycleCost_cons_eq_depotTourCost (O : X) (r : List X) :
    cycleCost (O :: r) = depotTourCost O r := by
  cases r with
  | nil => simp [cycleCost, depotTourCost]
  | cons a rest => simp [cycleCost, depotTourCost]

theorem pathCost_append_cons (l₁ : List X) (a : X) (l₂ : List X) :
    pathCost (l₁ ++ a :: l₂) = pathCost (l₁ ++ [a]) + pathCost (a :: l₂) := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp [pathCost]
    | cons y ys =>
      simp only [List.cons_append, pathCost_cons_cons] at ih ⊢
      linarith

theorem pathCost_cons_append_singleton (a b : X) (l : List X) :
    pathCost ((a :: l) ++ [b]) =
      pathCost (a :: l) + dist ((a :: l).getLast (List.cons_ne_nil a l)) b := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, pathCost_cons_cons]
    have hlast : (a :: x :: xs).getLast (List.cons_ne_nil _ _) =
        (x :: xs).getLast (List.cons_ne_nil _ _) := rfl
    have hih := ih x
    simp only [List.cons_append] at hih
    rw [hlast, hih]
    ring

theorem pathCost_reverse : ∀ l : List X, pathCost l.reverse = pathCost l
  | [] => by simp
  | [_] => by simp
  | a :: b :: rest => by
    have ih := pathCost_reverse (b :: rest)
    rw [List.reverse_cons]
    have h1 : pathCost ((b :: rest).reverse ++ [a]) =
        pathCost (b :: rest).reverse + dist b a := by
      obtain ⟨u, hrev⟩ : ∃ u, (b :: rest).reverse = u ++ [b] := ⟨rest.reverse, by simp⟩
      rw [hrev, List.append_assoc, List.singleton_append, pathCost_append_cons, ← hrev]
      simp [pathCost]
    rw [h1, ih, dist_comm, pathCost_cons_cons, add_comm]

theorem dist_le_pathCost_cons_append (a b : X) (l : List X) :
    dist a b ≤ pathCost ((a :: l) ++ [b]) := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, pathCost_cons_cons]
    have hih := ih x
    simp only [List.cons_append] at hih
    linarith [dist_triangle a x b]

theorem pathCost_le_of_sublist {l₁ l₂ : List X} (h : List.Sublist l₁ l₂) :
    pathCost l₁ ≤ pathCost l₂ := by
  have aux : ∀ (m : List X) (a : X) (r : List X), List.Sublist r m →
      pathCost (a :: r) ≤ pathCost (a :: m) := by
    intro m
    induction m with
    | nil =>
      intro a r hr
      cases hr
      exact le_rfl
    | cons x xs ih_m =>
      intro a r hr
      cases hr with
      | cons _ hsub =>
        cases r with
        | nil => exact pathCost_nonneg _
        | cons y ys =>
          have h1 := ih_m x (y :: ys) hsub
          simp only [pathCost_cons_cons] at h1 ⊢
          linarith [dist_triangle a x y]
      | cons_cons _ hsub =>
        simp only [pathCost_cons_cons]
        linarith [ih_m x _ hsub]
  induction h with
  | slnil => exact le_rfl
  | @cons l₁ l₂ a hsub ih =>
    cases l₂ with
    | nil =>
      cases hsub
      exact pathCost_nonneg _
    | cons b bs =>
      have : pathCost (b :: bs) ≤ pathCost (a :: b :: bs) := by
        simp only [pathCost_cons_cons]
        linarith [dist_nonneg (x := a) (y := b)]
      exact le_trans ih this
  | cons_cons _ h =>
    exact aux _ _ _ h

theorem depotTourCost_le_of_sublist (O : X) {r₁ r₂ : List X} (h : List.Sublist r₁ r₂) :
    depotTourCost O r₁ ≤ depotTourCost O r₂ :=
  pathCost_le_of_sublist (List.Sublist.cons_cons O (h.append (List.Sublist.refl [O])))

theorem depotTourCost_append_le (O : X) (c₁ c₂ : List X) :
    depotTourCost O (c₁ ++ c₂) ≤ depotTourCost O c₁ + depotTourCost O c₂ := by
  have hsub : List.Sublist (O :: (c₁ ++ c₂) ++ [O]) ((O :: c₁) ++ O :: (c₂ ++ [O])) := by
    have h1 : List.Sublist (c₁ ++ c₂ ++ [O]) (c₁ ++ O :: (c₂ ++ [O])) := by
      rw [List.append_assoc]
      exact (List.Sublist.refl c₁).append (List.Sublist.cons O (List.Sublist.refl _))
    simpa only [List.cons_append] using List.Sublist.cons_cons O h1
  have hle := pathCost_le_of_sublist hsub
  have hsplit := pathCost_append_cons (O :: c₁) O (c₂ ++ [O])
  rw [depotTourCost_eq, depotTourCost_eq, depotTourCost_eq]
  simp only [List.cons_append] at hle hsplit ⊢
  linarith

theorem cycleCost_append_comm (l₁ l₂ : List X) :
    cycleCost (l₁ ++ l₂) = cycleCost (l₂ ++ l₁) := by
  cases l₁ with
  | nil => simp
  | cons a as =>
    cases l₂ with
    | nil => simp
    | cons b bs =>
      have h1 : cycleCost ((a :: as) ++ (b :: bs)) =
          pathCost ((a :: as) ++ [b]) + pathCost ((b :: bs) ++ [a]) := by
        have hc : cycleCost ((a :: as) ++ (b :: bs)) =
            pathCost (((a :: as) ++ (b :: bs)) ++ [a]) := by
          cases as <;> simp [cycleCost]
        rw [hc]
        have heq : ((a :: as) ++ (b :: bs)) ++ [a] = (a :: as) ++ b :: (bs ++ [a]) := by simp
        rw [heq, pathCost_append_cons]
        rfl
      have h2 : cycleCost ((b :: bs) ++ (a :: as)) =
          pathCost ((b :: bs) ++ [a]) + pathCost ((a :: as) ++ [b]) := by
        have hc : cycleCost ((b :: bs) ++ (a :: as)) =
            pathCost (((b :: bs) ++ (a :: as)) ++ [b]) := by
          cases bs <;> simp [cycleCost]
        rw [hc]
        have heq : ((b :: bs) ++ (a :: as)) ++ [b] = (b :: bs) ++ a :: (as ++ [b]) := by simp
        rw [heq, pathCost_append_cons]
        rfl
      rw [h1, h2, add_comm]

theorem cycleCost_le_of_sublist {l₁ l₂ : List X} (h : List.Sublist l₁ l₂) :
    cycleCost l₁ ≤ cycleCost l₂ := by
  cases l₁ with
  | nil => exact cycleCost_nonneg _
  | cons a l₁' =>
    cases l₁' with
    | nil => exact cycleCost_nonneg _
    | cons b r =>
      have hsplit : ∃ u v, l₂ = u ++ a :: v ∧ List.Sublist (b :: r) v := by
        induction l₂ with
        | nil => cases h
        | cons x xs ih =>
          cases h with
          | cons _ hsub =>
            obtain ⟨u, v, rfl, hv⟩ := ih hsub
            exact ⟨x :: u, v, rfl, hv⟩
          | cons_cons _ hsub =>
            exact ⟨[], xs, rfl, hsub⟩
      obtain ⟨u, v, rfl, hv⟩ := hsplit
      rw [cycleCost_append_comm]
      have h1 : List.Sublist (b :: r) (v ++ u) := hv.trans (List.sublist_append_left v u)
      have hne : v ++ u ≠ [] := by
        intro hemp
        rw [hemp] at h1
        cases h1
      obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hne
      have hL : cycleCost (a :: b :: r) = pathCost (a :: b :: r ++ [a]) := by rw [cycleCost]
      have hR : cycleCost (a :: (v ++ u)) = pathCost (a :: (v ++ u) ++ [a]) := by
        rw [hy, cycleCost]
      rw [List.cons_append, hL, hR]
      apply pathCost_le_of_sublist
      simpa only [List.cons_append] using
        List.Sublist.cons_cons a (h1.append (List.Sublist.refl [a]))

theorem two_mul_dist_le_depotTourCost (O : X) {r : List X} {x : X} (hx : x ∈ r) :
    2 * dist O x ≤ depotTourCost O r := by
  have hsub : List.Sublist [O, x, O] (O :: r ++ [O]) := by
    have h1 : List.Sublist [x] r := List.singleton_sublist.mpr hx
    have h2 : List.Sublist ([x] ++ [O]) (r ++ [O]) := h1.append (List.Sublist.refl [O])
    exact List.Sublist.cons_cons O h2
  have hle := pathCost_le_of_sublist hsub
  simpa [depotTourCost, dist_comm, two_mul] using hle

/-! ### Semantic API lemmas for TSP, CVRP, ITP, nearest neighbors, and multi-depot CVRP -/

omit [PseudoMetricSpace X] in
theorem isTSPTour_iff {S : Finset X} {t : List X} :
    IsTSPTour S t ↔ t.Nodup ∧ ∀ x, x ∈ t ↔ x ∈ S := Iff.rfl

omit [PseudoMetricSpace X] in
theorem isCVRPSolution_iff {k : ℕ} {V : Finset X} {routes : List (List X)} :
    IsCVRPSolution k V routes ↔
      (∀ r ∈ routes, r.length ≤ k ∧ ∀ x ∈ r, x ∈ V) ∧
      (∀ x ∈ V, ∃ r ∈ routes, x ∈ r) := Iff.rfl

omit [PseudoMetricSpace X] in
theorem isPartitionCVRPSolution_iff {k : ℕ} {V : Finset X} {routes : List (List X)} :
    IsPartitionCVRPSolution k V routes ↔
      IsCVRPSolution k V routes ∧
      (∀ r ∈ routes, r ≠ [] ∧ r.Nodup) ∧
      routes.flatten.Nodup := Iff.rfl

theorem radialCost_eq (O : X) (k : ℕ) (V : Finset X) :
    radialCost O k V = (2 / (k : ℝ)) * ∑ x ∈ V, dist O x := by rw [radialCost]

@[simp]
theorem cvrpCost_nil (O : X) : cvrpCost O [] = 0 := by simp [cvrpCost]

@[simp]
theorem cvrpCost_cons (O : X) (r : List X) (rs : List (List X)) :
    cvrpCost O (r :: rs) = depotTourCost O r + cvrpCost O rs := by simp [cvrpCost]

theorem cvrpCost_append (O : X) (rs₁ rs₂ : List (List X)) :
    cvrpCost O (rs₁ ++ rs₂) = cvrpCost O rs₁ + cvrpCost O rs₂ := by
  simp [cvrpCost]

theorem cvrpCost_eq_sum_map (O : X) (routes : List (List X)) :
    cvrpCost O routes = (routes.map (depotTourCost O)).sum := by rw [cvrpCost]

theorem cvrpCost_nonneg (O : X) (routes : List (List X)) : 0 ≤ cvrpCost O routes := by
  unfold cvrpCost
  exact List.sum_nonneg (fun _ hc ↦ by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hc
    exact depotTourCost_nonneg O r)

theorem cvrpOpt_eq_sInf (O : X) (k : ℕ) (V : Finset X) :
    cvrpOpt O k V =
      sInf { c : ℝ | ∃ routes, IsCVRPSolution k V routes ∧ cvrpCost O routes = c } := by
  rw [cvrpOpt]

theorem cvrpOpt_le_of_isCVRPSolution {O : X} {k : ℕ} {V : Finset X} {routes : List (List X)}
    (hsol : IsCVRPSolution k V routes) : cvrpOpt O k V ≤ cvrpCost O routes := by
  apply csInf_le
  · exact ⟨0, fun _ ⟨rs, _, h⟩ ↦ h ▸ cvrpCost_nonneg O rs⟩
  · exact ⟨routes, hsol, rfl⟩

theorem splitWeight_eq (O u v : X) : splitWeight O u v = dist O u + dist O v - dist u v := by
  rw [splitWeight]

theorem splitWeight_nonneg (O u v : X) : 0 ≤ splitWeight O u v := by
  rw [splitWeight_eq]
  linarith [dist_triangle u O v, dist_comm u O]

omit [PseudoMetricSpace X] in
@[simp]
theorem splitChunks_nil (k : ℕ) : splitChunks k ([] : List X) = [] := by rw [splitChunks]

omit [PseudoMetricSpace X] in
theorem splitChunks_cons_of_pos {k : ℕ} (hk : 0 < k) (a : X) (rest : List X) :
    splitChunks k (a :: rest) = (a :: rest).take k :: splitChunks k ((a :: rest).drop k) := by
  rw [splitChunks]
  simp only [hk, ↓reduceDIte]

omit [PseudoMetricSpace X] in
@[simp]
theorem itpRoutes_nil (k s : ℕ) : itpRoutes k s ([] : List X) = [] := by rw [itpRoutes]

omit [PseudoMetricSpace X] in
theorem itpRoutes_cons (k s : ℕ) (a : X) (rest : List X) :
    itpRoutes k s (a :: rest) = (a :: rest).take s :: splitChunks k ((a :: rest).drop s) := by
  rw [itpRoutes]

theorem itpCost_eq_inf' (O : X) {k : ℕ} (hk : 0 < k) (c : List X) :
    itpCost O k c = Finset.inf' (Finset.univ : Finset (Fin k)) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      (fun i ↦ cvrpCost O (itpRoutes k (i.val + 1) c)) := by
  unfold itpCost
  simp only [hk, ↓reduceDIte]

theorem itpCost_le_of_shift (O : X) {k : ℕ} (hk : 0 < k) (c : List X) (i : Fin k) :
    itpCost O k c ≤ cvrpCost O (itpRoutes k (i.val + 1) c) := by
  rw [itpCost_eq_inf' O hk]
  exact Finset.inf'_le _ (Finset.mem_univ i)

theorem exists_shift_itpCost_eq (O : X) {k : ℕ} (hk : 0 < k) (c : List X) :
    ∃ i : Fin k, cvrpCost O (itpRoutes k (i.val + 1) c) = itpCost O k c := by
  rw [itpCost_eq_inf' O hk]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf'
    (s := (Finset.univ : Finset (Fin k))) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    (fun i : Fin k ↦ cvrpCost O (itpRoutes k (i.val + 1) c))
  exact ⟨i, hi.symm⟩

@[simp]
theorem nnDist_empty (x : X) : nnDist x (∅ : Finset X) = 0 := by
  unfold nnDist
  simp

@[simp]
theorem nnDist_singleton (x y : X) : nnDist x ({y} : Finset X) = dist x y := by
  unfold nnDist
  simp

theorem nnDist_nonneg (x : X) (S : Finset X) : 0 ≤ nnDist x S := by
  unfold nnDist
  split_ifs with h
  · exact (Finset.le_inf'_iff h _).mpr fun _ _ ↦ dist_nonneg
  · exact le_rfl

theorem nnDist_le_dist {x y : X} {S : Finset X} (hy : y ∈ S) : nnDist x S ≤ dist x y := by
  have hne : S.Nonempty := ⟨y, hy⟩
  unfold nnDist
  simp only [hne, ↓reduceDIte]
  exact Finset.inf'_le (fun z ↦ dist x z) hy

theorem nnDist_anti {x : X} {S₁ S₂ : Finset X} (h₁ : S₁.Nonempty) (hsub : S₁ ⊆ S₂) :
    nnDist x S₂ ≤ nnDist x S₁ := by
  have h₂ : S₂.Nonempty := h₁.mono hsub
  unfold nnDist
  simp only [h₁, h₂, ↓reduceDIte]
  exact Finset.le_inf' h₁ _ fun y hy ↦ Finset.inf'_le (fun z ↦ dist x z) (hsub hy)

theorem exists_mem_nnDist_eq {x : X} {S : Finset X} (hS : S.Nonempty) :
    ∃ y ∈ S, dist x y = nnDist x S := by
  unfold nnDist
  simp only [hS, ↓reduceDIte]
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image S (fun z ↦ dist x z) hS
  refine ⟨y, hy, le_antisymm ?_ (Finset.inf'_le _ hy)⟩
  exact Finset.le_inf' hS _ hmin

/-- Explicit `Finset.inf'` characterization of `nnDist` on a nonempty finite set. -/
theorem nnDist_eq_inf' {x : X} {S : Finset X} (hS : S.Nonempty) :
    nnDist x S = S.inf' hS (fun y ↦ dist x y) := by
  unfold nnDist
  simp only [hS, ↓reduceDIte]

theorem nearestDepotDist_nonneg (S : Finset X) (x : X) : 0 ≤ nearestDepotDist S x :=
  nnDist_nonneg x S

theorem nearestDepotDist_le_dist {S : Finset X} {O : X} (hO : O ∈ S) (x : X) :
    nearestDepotDist S x ≤ dist O x := by
  rw [nearestDepotDist, dist_comm]
  exact nnDist_le_dist hO

@[simp]
theorem nearestDepotDist_singleton (O x : X) : nearestDepotDist ({O} : Finset X) x = dist O x := by
  rw [nearestDepotDist, nnDist_singleton, dist_comm]

theorem multiDepotRadialCost_eq (S : Finset X) (k : ℕ) (V : Finset X) :
    multiDepotRadialCost S k V = (2 / (k : ℝ)) * ∑ x ∈ V, nearestDepotDist S x := by
  rw [multiDepotRadialCost]

@[simp]
theorem multiDepotRadialCost_singleton (O : X) (k : ℕ) (V : Finset X) :
    multiDepotRadialCost ({O} : Finset X) k V = radialCost O k V := by
  simp [multiDepotRadialCost_eq, radialCost_eq]

omit [PseudoMetricSpace X] in
theorem isMultiDepotCVRPSolution_iff {S : Finset X} {k : ℕ} {V : Finset X}
    {routes : List (MultiDepotRoute X)} :
    IsMultiDepotCVRPSolution S k V routes ↔
      (∀ r ∈ routes, r.depot ∈ S ∧ r.customers.length ≤ k ∧ ∀ x ∈ r.customers, x ∈ V) ∧
      (∀ x ∈ V, ∃ r ∈ routes, x ∈ r.customers) := Iff.rfl

@[simp]
theorem multiDepotCvrpCost_nil : multiDepotCvrpCost ([] : List (MultiDepotRoute X)) = 0 := by
  simp [multiDepotCvrpCost]

@[simp]
theorem multiDepotCvrpCost_cons (r : MultiDepotRoute X) (rs : List (MultiDepotRoute X)) :
    multiDepotCvrpCost (r :: rs) = depotTourCost r.depot r.customers + multiDepotCvrpCost rs := by
  simp [multiDepotCvrpCost]

theorem multiDepotCvrpCost_append (rs₁ rs₂ : List (MultiDepotRoute X)) :
    multiDepotCvrpCost (rs₁ ++ rs₂) = multiDepotCvrpCost rs₁ + multiDepotCvrpCost rs₂ := by
  simp [multiDepotCvrpCost]

theorem multiDepotCvrpCost_nonneg (routes : List (MultiDepotRoute X)) :
    0 ≤ multiDepotCvrpCost routes := by
  unfold multiDepotCvrpCost
  exact List.sum_nonneg fun _ hc ↦ by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hc
    exact depotTourCost_nonneg r.depot r.customers

theorem multiDepotCvrpCost_perm {rs₁ rs₂ : List (MultiDepotRoute X)} (h : rs₁.Perm rs₂) :
    multiDepotCvrpCost rs₁ = multiDepotCvrpCost rs₂ := by
  unfold multiDepotCvrpCost
  exact (h.map (fun r ↦ depotTourCost r.depot r.customers)).sum_eq

theorem multiDepotCvrpCost_eq_sum_fin (routes : List (MultiDepotRoute X)) :
    multiDepotCvrpCost routes =
      ∑ i : Fin routes.length, depotTourCost (routes.get i).depot (routes.get i).customers := by
  unfold multiDepotCvrpCost
  have hof : routes.map (fun r ↦ depotTourCost r.depot r.customers) =
      List.ofFn (fun i : Fin routes.length ↦
        depotTourCost (routes.get i).depot (routes.get i).customers) := by
    apply List.ext_getElem <;> simp
  rw [hof, List.sum_ofFn]

theorem multiDepotCvrpOpt_eq_sInf (S : Finset X) (k : ℕ) (V : Finset X) :
    multiDepotCvrpOpt S k V =
      sInf { c : ℝ | ∃ routes, IsMultiDepotCVRPSolution S k V routes ∧
        multiDepotCvrpCost routes = c } := by rw [multiDepotCvrpOpt]

theorem multiDepotCvrpOpt_le_of_isSolution {S : Finset X} {k : ℕ} {V : Finset X}
    {routes : List (MultiDepotRoute X)} (hsol : IsMultiDepotCVRPSolution S k V routes) :
    multiDepotCvrpOpt S k V ≤ multiDepotCvrpCost routes := by
  apply csInf_le
  · exact ⟨0, fun _ ⟨rs, _, h⟩ ↦ h ▸ multiDepotCvrpCost_nonneg rs⟩
  · exact ⟨routes, hsol, rfl⟩

@[simp]
theorem multiDepotCvrpOpt_singleton (O : X) (k : ℕ) (V : Finset X) :
    multiDepotCvrpOpt ({O} : Finset X) k V = cvrpOpt O k V := by
  rw [multiDepotCvrpOpt_eq_sInf, cvrpOpt_eq_sInf]
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨rs, hsol, rfl⟩
    refine ⟨rs.map MultiDepotRoute.customers, ⟨?_, ?_⟩, ?_⟩
    · intro l hl
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
      exact (hsol.1 r hr).2
    · intro x hx
      obtain ⟨r, hr, hxr⟩ := hsol.2 x hx
      exact ⟨r.customers, List.mem_map.mpr ⟨r, hr, rfl⟩, hxr⟩
    · unfold multiDepotCvrpCost cvrpCost
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro r hr
      have hO : r.depot = O := Finset.mem_singleton.mp (hsol.1 r hr).1
      simp [hO]
  · rintro ⟨rs, hsol, rfl⟩
    refine ⟨rs.map (fun l ↦ ⟨O, l⟩), ⟨?_, ?_⟩, ?_⟩
    · intro r hr
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
      exact ⟨Finset.mem_singleton_self O, hsol.1 l hl⟩
    · intro x hx
      obtain ⟨l, hl, hxl⟩ := hsol.2 x hx
      exact ⟨⟨O, l⟩, List.mem_map.mpr ⟨l, hl, rfl⟩, hxl⟩
    · unfold multiDepotCvrpCost cvrpCost
      rw [List.map_map]
      rfl

theorem isClosestDepotAssignment_iff {S V : Finset X} {assign : X → X} :
    IsClosestDepotAssignment S V assign ↔
      ∀ x ∈ V, assign x ∈ S ∧ dist (assign x) x = nearestDepotDist S x := Iff.rfl

theorem multiDepotItpCost_eq (S : Finset X) (k : ℕ) (tours : X → List X) :
    multiDepotItpCost S k tours = ∑ O ∈ S, itpCost O k (tours O) := by rw [multiDepotItpCost]

/-! ### Optimal TSP tour existence and monotonicity -/

omit [PseudoMetricSpace X] in
/-- Every list covering a finite set `S` contains a duplicate-free sublist that is a valid TSP tour
on `S`. -/
theorem exists_sublist_isTSPTour {S : Finset X} {w : List X} (hcov : ∀ x ∈ S, x ∈ w) :
    ∃ t, List.Sublist t w ∧ IsTSPTour S t := by
  classical
  refine ⟨(w.filter (fun x ↦ decide (x ∈ S))).dedup, ?_, ?_, ?_⟩
  · exact (List.dedup_sublist _).trans List.filter_sublist
  · exact List.nodup_dedup _
  · intro x
    simp only [List.mem_dedup, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun hx ↦ ⟨hcov x hx, hx⟩⟩

/-- Existence of an optimal TSP tour on any finite set `S`. -/
theorem exists_optimal_tspTour (S : Finset X) :
    ∃ t, IsTSPTour S t ∧ cycleCost t = tspCost S := by
  classical
  let P : Set (List X) := { t | IsTSPTour S t }
  have hP_sub : P ⊆ (S.toList.permutations.toFinset : Set (List X)) := by
    intro t ht
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_permutations]
    rw [List.perm_ext_iff_of_nodup ht.1 S.nodup_toList]
    intro x
    rw [ht.2, Finset.mem_toList]
  have hP_fin : P.Finite := (Finset.finite_toSet _).subset hP_sub
  have hP_ne : P.Nonempty := ⟨S.toList, S.nodup_toList, fun _ ↦ Finset.mem_toList⟩
  let C : Set ℝ := cycleCost '' P
  have hC_eq : { c : ℝ | ∃ t, IsTSPTour S t ∧ cycleCost t = c } = C := rfl
  have hC_fin : C.Finite := hP_fin.image cycleCost
  have hC_ne : C.Nonempty := hP_ne.image cycleCost
  have hmem : sInf C ∈ C := hC_fin.isClosed.csInf_mem hC_ne hC_fin.bddBelow
  obtain ⟨t, ht, hct⟩ := hmem
  exact ⟨t, ht, by rw [tspCost, hC_eq, hct]⟩

theorem tspCost_nonneg (S : Finset X) : 0 ≤ tspCost S := by
  obtain ⟨t, _, ht⟩ := exists_optimal_tspTour S
  rw [← ht]
  exact cycleCost_nonneg t

theorem tspCost_le_of_isTSPTour {S : Finset X} {t : List X} (ht : IsTSPTour S t) :
    tspCost S ≤ cycleCost t := by
  apply csInf_le
  · exact ⟨0, fun _ ⟨u, _, hu⟩ ↦ hu ▸ cycleCost_nonneg u⟩
  · exact ⟨t, ht, rfl⟩

theorem tspCost_le_cycleCost_of_subset {S : Finset X} {w : List X} (hcov : ∀ x ∈ S, x ∈ w) :
    tspCost S ≤ cycleCost w := by
  obtain ⟨t, hsub, ht⟩ := exists_sublist_isTSPTour hcov
  exact le_trans (tspCost_le_of_isTSPTour ht) (cycleCost_le_of_sublist hsub)

theorem tspCost_mono {S₁ S₂ : Finset X} (h : S₁ ⊆ S₂) : tspCost S₁ ≤ tspCost S₂ := by
  obtain ⟨t, ht, hct⟩ := exists_optimal_tspTour S₂
  rw [← hct]
  exact tspCost_le_cycleCost_of_subset (fun x hx ↦ (ht.2 x).2 (h hx))

@[simp]
theorem tspCost_empty : tspCost (∅ : Finset X) = 0 := by
  apply le_antisymm
  · exact le_trans (tspCost_le_of_isTSPTour (t := []) ⟨List.nodup_nil, by simp⟩) (by simp)
  · exact tspCost_nonneg _

@[simp]
theorem tspCost_singleton (x : X) : tspCost ({x} : Finset X) = 0 := by
  apply le_antisymm
  · exact le_trans (tspCost_le_of_isTSPTour (t := [x]) ⟨List.nodup_singleton x, by simp⟩) (by simp)
  · exact tspCost_nonneg _

theorem exists_rotate_depotTour [DecidableEq X] {O : X} {V : Finset X} (hOV : O ∉ V)
    {t : List X} (ht : IsTSPTour (insert O V) t) :
    ∃ c, IsTSPTour V c ∧ depotTourCost O c = cycleCost t := by
  have hO : O ∈ t := (ht.2 O).2 (Finset.mem_insert_self O V)
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hO
  refine ⟨v ++ u, ?_, ?_⟩
  · have hnodup : (O :: (v ++ u)).Nodup := by
      have hperm : (O :: (v ++ u)).Perm (u ++ O :: v) := by
        simpa [List.cons_append] using (List.perm_append_comm (l₁ := u) (l₂ := O :: v)).symm
      exact hperm.nodup_iff.mpr ht.1
    refine ⟨(List.nodup_cons.mp hnodup).2, fun x ↦ ?_⟩
    have hnot : O ∉ v ++ u := (List.nodup_cons.mp hnodup).1
    constructor
    · intro hx
      have hx' : x ∈ u ++ O :: v := by
        simp only [List.mem_append, List.mem_cons] at hx ⊢
        rcases hx with hv | hu
        · exact Or.inr (Or.inr hv)
        · exact Or.inl hu
      have hmem := (ht.2 x).1 hx'
      rcases Finset.mem_insert.mp hmem with rfl | hxV
      · exact (hnot hx).elim
      · exact hxV
    · intro hxV
      have hx' : x ∈ u ++ O :: v := (ht.2 x).2 (Finset.mem_insert_of_mem hxV)
      simp only [List.mem_append, List.mem_cons] at hx' ⊢
      rcases hx' with hu | rfl | hv
      · exact Or.inr hu
      · exact (hOV hxV).elim
      · exact Or.inl hv
  · rw [← cycleCost_cons_eq_depotTourCost]
    have hcomm := cycleCost_append_comm u (O :: v)
    simpa [List.cons_append] using hcomm.symm

end MetricDefinitions

section PlaneAndProbability

/-- The 2D Euclidean plane `ℝ²` equipped with its canonical Euclidean metric and Lebesgue measure.
-/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The unit square `[0, 1]² ⊆ ℝ²`. -/
def unitSquare : Set Plane :=
  { p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1 }

/-- Uniform probability measure on a measurable subset `S ⊆ ℝ²` of positive finite Lebesgue
measure. -/
noncomputable def uniformMeasure (S : Set Plane) : Measure Plane :=
  (volume S)⁻¹ • volume.restrict S

/-- Predicate asserting that `X : ℕ → Ω → Plane` is an i.i.d. sequence of uniformly distributed
random points on `S ⊆ ℝ²` under the probability measure `P`. -/
def IsUniformIID {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → Plane) (S : Set Plane) : Prop :=
  IsProbabilityMeasure P ∧
  iIndepFun X P ∧
  ∀ i, HasLaw (X i) (uniformMeasure S) P

/-- The first `n` random points `{X 0 ω, …, X (n - 1) ω}` as a finite set in `ℝ²`. -/
noncomputable def sampleFinset {Ω : Type*} (X : ℕ → Ω → Plane) (n : ℕ) (ω : Ω) : Finset Plane :=
  by
    classical
    exact (Finset.range n).image (fun i ↦ X i ω)

/-- Asymptotically almost surely (a.a.s.): `lim_{n → ∞} P(E n) = 1`. -/
def EventAAS {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E : ℕ → Set Ω) : Prop :=
  Tendsto (fun n ↦ P.real (E n)) atTop (𝓝 1)

/-- The analytical constant `ξ_λ` from Lemma `lem:random` of `arXiv:2109.06958`:
`ξ_λ = (1/2) * erf(√(ln(1 / (1 - λ)))) - (1 - λ) * √((1 / π) * ln(1 / (1 - λ)))`. -/
noncomputable def xi (lam : ℝ) : ℝ :=
  (1 / 2) * TauCeti.Real.erf (Real.sqrt (Real.log (1 / (1 - lam)))) -
    (1 - lam) * Real.sqrt ((1 / Real.pi) * Real.log (1 / (1 - lam)))

/-- Steinerberger's lower bound `β₀ = 0.62866` on the 2D TSP constant `β`. -/
def betaLower : ℝ := 0.62866

/-- Beardwood–Halton–Hammersley upper bound `β₁ = 0.92117` on the 2D TSP constant `β`. -/
def betaUpper : ℝ := 0.92117

theorem mem_unitSquare_iff {p : Plane} :
    p ∈ unitSquare ↔ p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

theorem uniformMeasure_eq (S : Set Plane) :
    uniformMeasure S = (volume S)⁻¹ • volume.restrict S := by rw [uniformMeasure]

theorem isUniformIID_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Plane} {S : Set Plane} :
    IsUniformIID P X S ↔
      IsProbabilityMeasure P ∧ iIndepFun X P ∧ ∀ i, HasLaw (X i) (uniformMeasure S) P := Iff.rfl

theorem eventAAS_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : ℕ → Set Ω} :
    EventAAS P E ↔ Tendsto (fun n ↦ P.real (E n)) atTop (𝓝 1) := Iff.rfl

theorem xi_eq (lam : ℝ) :
    xi lam = (1 / 2) * TauCeti.Real.erf (Real.sqrt (Real.log (1 / (1 - lam)))) -
      (1 - lam) * Real.sqrt ((1 / Real.pi) * Real.log (1 / (1 - lam))) := by rw [xi]

theorem betaLower_eq : betaLower = 0.62866 := by rw [betaLower]

theorem betaUpper_eq : betaUpper = 0.92117 := by rw [betaUpper]

theorem measurableSet_unitSquare : MeasurableSet unitSquare := by
  have h0 : Measurable (fun p : Plane ↦ p 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
  have h1 : Measurable (fun p : Plane ↦ p 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  exact (h0 measurableSet_Icc).inter (h1 measurableSet_Icc)

theorem volume_unitSquare : volume unitSquare = 1 := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have mp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have hpre : unitSquare = e ⁻¹' (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    ext p
    simp only [unitSquare, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_const, Fin.forall_fin_two, e]
    rfl
  rw [hpre, mp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
  rw [volume_pi_pi]
  simp [Real.volume_Icc]

theorem uniformMeasure_unitSquare : uniformMeasure unitSquare = volume.restrict unitSquare := by
  simp [uniformMeasure, volume_unitSquare]

theorem isProbabilityMeasure_uniformMeasure {S : Set Plane} (h0 : volume S ≠ 0)
    (htop : volume S ≠ ∞) : IsProbabilityMeasure (uniformMeasure S) := by
  refine ⟨?_⟩
  simp only [uniformMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel h0 htop

theorem isProbabilityMeasure_uniformMeasure_unitSquare :
    IsProbabilityMeasure (uniformMeasure unitSquare) :=
  isProbabilityMeasure_uniformMeasure (by rw [volume_unitSquare]; exact one_ne_zero)
    (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)

theorem measureReal_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (s : Set Ω) : P.real s ≤ 1 := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := P) (s := s))

theorem EventAAS.mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E F : ℕ → Set Ω} (hE : EventAAS P E) (hsub : ∀ᶠ n in atTop, E n ⊆ F n) :
    EventAAS P F := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hE tendsto_const_nhds ?_ ?_
  · filter_upwards [hsub] with n hn
    exact measureReal_mono hn (measure_ne_top P _)
  · exact Eventually.of_forall fun n ↦ measureReal_le_one P (F n)

theorem EventAAS.inter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E F : ℕ → Set Ω} (hE : EventAAS P E) (hF : EventAAS P F)
    (hmF : ∀ n, MeasurableSet (F n)) :
    EventAAS P (fun n ↦ E n ∩ F n) := by
  have hlb : ∀ n, P.real (E n) + P.real (F n) - 1 ≤ P.real (E n ∩ F n) := by
    intro n
    have h1 : P.real (E n ∪ F n) ≤ 1 := measureReal_le_one P (E n ∪ F n)
    have h2 : P.real (E n ∪ F n) + P.real (E n ∩ F n) = P.real (E n) + P.real (F n) := by
      have := measure_union_add_inter (μ := P) (E n) (hmF n)
      have hne1 : P (E n ∪ F n) ≠ ∞ := measure_ne_top P _
      have hne2 : P (E n ∩ F n) ≠ ∞ := measure_ne_top P _
      have hne3 : P (E n) ≠ ∞ := measure_ne_top P _
      have hne4 : P (F n) ≠ ∞ := measure_ne_top P _
      simpa only [measureReal_def, ← ENNReal.toReal_add hne1 hne2,
        ← ENNReal.toReal_add hne3 hne4] using congrArg ENNReal.toReal this
    linarith
  have htend : Tendsto (fun n ↦ P.real (E n) + P.real (F n) - 1) atTop (𝓝 1) := by
    have hsub := (hE.add hF).sub (tendsto_const_nhds (x := (1 : ℝ)))
    have hval : (1 : ℝ) + 1 - 1 = 1 := by norm_num
    rwa [hval] at hsub
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend tendsto_const_nhds
    (Eventually.of_forall hlb) (Eventually.of_forall fun n ↦ measureReal_le_one P _)

/-- Intersection of two a.a.s. events when the second event sequence is null-measurable. -/
theorem EventAAS.inter₀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E F : ℕ → Set Ω} (hE : EventAAS P E) (hF : EventAAS P F)
    (hmF : ∀ n, NullMeasurableSet (F n) P) :
    EventAAS P (fun n ↦ E n ∩ F n) := by
  have hlb : ∀ n, P.real (E n) + P.real (F n) - 1 ≤ P.real (E n ∩ F n) := by
    intro n
    have h1 : P.real (E n ∪ F n) ≤ 1 := measureReal_le_one P (E n ∪ F n)
    have h2 : P.real (E n ∪ F n) + P.real (E n ∩ F n) = P.real (E n) + P.real (F n) := by
      have := measure_union_add_inter₀ (μ := P) (E n) (hmF n)
      have hne1 : P (E n ∪ F n) ≠ ∞ := measure_ne_top P _
      have hne2 : P (E n ∩ F n) ≠ ∞ := measure_ne_top P _
      have hne3 : P (E n) ≠ ∞ := measure_ne_top P _
      have hne4 : P (F n) ≠ ∞ := measure_ne_top P _
      simpa only [measureReal_def, ← ENNReal.toReal_add hne1 hne2,
        ← ENNReal.toReal_add hne3 hne4] using congrArg ENNReal.toReal this
    linarith
  have htend : Tendsto (fun n ↦ P.real (E n) + P.real (F n) - 1) atTop (𝓝 1) := by
    have hsub := (hE.add hF).sub (tendsto_const_nhds (x := (1 : ℝ)))
    have hval : (1 : ℝ) + 1 - 1 = 1 := by norm_num
    rwa [hval] at hsub
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend tendsto_const_nhds
    (Eventually.of_forall hlb) (Eventually.of_forall fun n ↦ measureReal_le_one P _)

/-- Membership characterization for `sampleFinset`. -/
theorem mem_sampleFinset_iff {Ω : Type*} {X : ℕ → Ω → Plane} {n : ℕ} {ω : Ω} {p : Plane} :
    p ∈ sampleFinset X n ω ↔ ∃ i < n, X i ω = p := by
  classical
  simp [sampleFinset]

/-- The zero-point sample is empty. -/
@[simp]
theorem sampleFinset_zero {Ω : Type*} (X : ℕ → Ω → Plane) (ω : Ω) :
    sampleFinset X 0 ω = ∅ := by
  ext p
  simp [mem_sampleFinset_iff]

/-- Monotonicity of `sampleFinset` in the sample size. -/
theorem sampleFinset_mono {Ω : Type*} (X : ℕ → Ω → Plane) {m n : ℕ} (hmn : m ≤ n) (ω : Ω) :
    sampleFinset X m ω ⊆ sampleFinset X n ω := by
  intro p hp
  rw [mem_sampleFinset_iff] at hp ⊢
  obtain ⟨i, hi, rfl⟩ := hp
  exact ⟨i, lt_of_lt_of_le hi hmn, rfl⟩

/-- `sampleFinset` expressed as the image of `Finset.range n`. -/
theorem sampleFinset_eq_image_range {Ω : Type*} [DecidableEq Plane] (X : ℕ → Ω → Plane) (n : ℕ)
    (ω : Ω) : sampleFinset X n ω = (Finset.range n).image (fun i ↦ X i ω) := by
  ext p
  simp [mem_sampleFinset_iff]

/-- `sampleFinset` expressed as the image of `Finset.univ : Finset (Fin n)`. -/
theorem sampleFinset_eq_image_fin {Ω : Type*} [DecidableEq Plane] (X : ℕ → Ω → Plane) (n : ℕ)
    (ω : Ω) :
    sampleFinset X n ω = (Finset.univ : Finset (Fin n)).image (fun i : Fin n ↦ X i.val ω) := by
  ext p
  simp only [mem_sampleFinset_iff, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨⟨k, hk⟩, h⟩, fun ⟨i, h⟩ ↦ ⟨i.val, i.isLt, h⟩⟩

/-- Cardinality of `sampleFinset X n ω` is at most `n`. -/
theorem card_sampleFinset_le {Ω : Type*} (X : ℕ → Ω → Plane) (n : ℕ) (ω : Ω) :
    (sampleFinset X n ω).card ≤ n := by
  classical
  rw [sampleFinset_eq_image_range]
  exact Finset.card_image_le.trans (by simp)

end PlaneAndProbability

end Papers.arxiv_2109_06958
