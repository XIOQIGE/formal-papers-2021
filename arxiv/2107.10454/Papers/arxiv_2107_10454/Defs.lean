module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majid Farhadi, Alejandro Toriello, Prasad
   Tetali, "The Traveling Firefighter Problem", arXiv:2107.10454,
   https://arxiv.org/abs/2107.10454. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Euler.Circuit
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Analysis.Convex.Majorization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Traveling Firefighter Problem (`arXiv:2107.10454`)

This module defines the fundamental combinatorial optimization objects from Majid Farhadi,
Alejandro Toriello, and Prasad Tetali, *The Traveling Firefighter Problem* (`arXiv:2107.10454`):

* Feasible routes (`Route`), ordered visit times $T_i^\sigma$ (`stepTime`), and per-vertex visit
  times $\ell_v^\sigma$ (`visitTime`) on a finite pseudometric space `(V, dist)` with origin `s`.
* The $L_p$-TSP objective (`lpNorm`, `lpCost`, `optLp`), specializing to the Traveling Repairman
  Problem (`trpCost`, $p = 1$), the Traveling Firefighter Problem (`tfpCost`, $p = 2$), and
  path-TSP (`pathTspCost`, $p = \infty$) (`main.tex:256-262`).
* All-norm-TSP (`IsAllNormApprox`) quantified over all symmetric gauges
  `Seminorm.IsSymmetricGauge` (`TauCeti.Analysis.Convex.Majorization`) (`main.tex:357-362`).
* Segmented-TSP (`SegmentedTSPInstance`, `SatisfiesDeadlines`, `SegmentedTSPSolver`)
  (`main.tex:388-396`).
* Optimal $k$-paths (`KPath`, `optKPath`), good $k$-trees (`GoodKTree`, `exists_goodKTree`), and
  Euler-tour / DFS tree traversal (`exists_tree_dfs_walk`, reusing
  `CslibFrontier.Algorithms.Lean.Euler`) and triangle-inequality walk shortcutting
  (`shortcutWalk`) (`main.tex:643-649`).
* Motivating separation examples from Section 1 (`fig:L2vsL1TSP`, `main.tex:334-348`).
-/

public section

namespace Papers.arxiv_2107_10454

open scoped ENNReal BigOperators

/-! ### Finite walks and first-visit deduplication -/

section FirstVisits

variable {V : Type*} [DecidableEq V]

/-- First-visit deduplication of a list, keeping the FIRST occurrence of each vertex (unlike
`List.dedup` which keeps the last). -/
def firstVisits : List V → List V
  | [] => []
  | a :: tl => a :: (firstVisits tl).filter (· ≠ a)

/-- `firstVisits w` is duplicate-free. -/
theorem nodup_firstVisits : ∀ w : List V, (firstVisits w).Nodup
  | [] => by unfold firstVisits; exact List.nodup_nil
  | a :: tl => by
    unfold firstVisits
    refine List.nodup_cons.mpr ⟨?_, (nodup_firstVisits tl).filter _⟩
    simp

/-- `firstVisits w` has the exact same elements as `w`. -/
theorem mem_firstVisits_iff {w : List V} {x : V} : x ∈ firstVisits w ↔ x ∈ w := by
  induction w with
  | nil => simp [firstVisits]
  | cons a tl ih =>
    simp only [firstVisits, List.mem_cons, List.mem_filter, decide_eq_true_eq, ih]
    by_cases hxa : x = a <;> simp [hxa]

/-- `firstVisits w` is a sublist of `w`. -/
theorem firstVisits_sublist : ∀ w : List V, (firstVisits w).Sublist w
  | [] => by unfold firstVisits; exact .slnil
  | a :: tl => by
    unfold firstVisits
    exact .cons_cons a ((List.filter_sublist).trans (firstVisits_sublist tl))

/-- `firstVisits (a :: tl)` starts with `a`. -/
theorem firstVisits_cons_head (a : V) (tl : List V) :
    (firstVisits (a :: tl)).head? = some a := by
  unfold firstVisits; rfl

/-- If `w = p ++ x :: q` with `x ∉ p`, then `firstVisits w` splits at `x` after `firstVisits p`,
and `firstVisits p ++ [x]` is a sublist of `p ++ [x]`. -/
theorem firstVisits_prefix_sublist :
    ∀ (p : List V) (x : V) (q : List V), x ∉ p →
      ∃ r : List V, firstVisits (p ++ x :: q) = firstVisits p ++ x :: r ∧
        (firstVisits p ++ [x]).Sublist (p ++ [x])
  | [], x, q, _ =>
    ⟨(firstVisits q).filter (· ≠ x), by simp [firstVisits], .cons_cons x .slnil⟩
  | a :: p, x, q, hx => by
    have hxa : x ≠ a := fun h ↦ hx (by simp [h])
    have hxp : x ∉ p := fun h ↦ hx (by simp [h])
    obtain ⟨r, hr, hsub⟩ := firstVisits_prefix_sublist p x q hxp
    refine ⟨r.filter (· ≠ a), ?_, ?_⟩
    · simp only [List.cons_append, firstVisits, hr, List.filter_append, List.filter_cons]
      have hdec : decide (x ≠ a) = true := decide_eq_true hxa
      simp [hdec]
    · simp only [List.cons_append, firstVisits]
      refine .cons_cons a ?_
      have hf : ((firstVisits p).filter (· ≠ a) ++ [x]).Sublist (firstVisits p ++ [x]) :=
        List.Sublist.append List.filter_sublist (List.Sublist.refl [x])
      exact hf.trans hsub

end FirstVisits

section Walks

variable {V : Type*} [PseudoMetricSpace V]

/-- The length of a finite walk given as a list of vertices. -/
noncomputable def walkLen : List V → ℝ
  | [] => 0
  | [_] => 0
  | u :: v :: tl => dist u v + walkLen (v :: tl)

@[simp]
theorem walkLen_nil : walkLen ([] : List V) = 0 := by
  unfold walkLen; rfl

@[simp]
theorem walkLen_singleton (u : V) : walkLen [u] = 0 := by
  unfold walkLen; rfl

@[simp]
theorem walkLen_cons_cons (u v : V) (tl : List V) :
    walkLen (u :: v :: tl) = dist u v + walkLen (v :: tl) := by
  conv_lhs => unfold walkLen

/-- Every walk has nonnegative length. -/
theorem walkLen_nonneg : ∀ w : List V, 0 ≤ walkLen w
  | [] => by rw [walkLen_nil]
  | [_] => by rw [walkLen_singleton]
  | u :: v :: tl => by
    rw [walkLen_cons_cons]
    exact add_nonneg dist_nonneg (walkLen_nonneg (v :: tl))

/-- Concatenating two walks at a shared junction vertex adds their lengths. -/
theorem walkLen_append_cons (w₁ : List V) (x : V) (w₂ : List V) :
    walkLen (w₁ ++ x :: w₂) = walkLen (w₁ ++ [x]) + walkLen (x :: w₂) := by
  induction w₁ with
  | nil => simp
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b tl' =>
      change walkLen (a :: b :: (tl' ++ x :: w₂)) =
        walkLen (a :: b :: (tl' ++ [x])) + walkLen (x :: w₂)
      rw [walkLen_cons_cons, walkLen_cons_cons]
      have ih' : walkLen (b :: (tl' ++ x :: w₂)) =
          walkLen (b :: (tl' ++ [x])) + walkLen (x :: w₂) := ih
      rw [ih']
      ring

/-- Distance between endpoints of a walk is at most its length. -/
theorem dist_le_walkLen_of_cons : ∀ (a : V) (l : List V) (b : V),
    (a :: l).getLast (List.cons_ne_nil a l) = b → dist a b ≤ walkLen (a :: l)
  | a, [], b, h => by
    simp only [List.getLast_singleton] at h
    subst h; simp
  | a, c :: l, b, h => by
    have hlast : (c :: l).getLast (List.cons_ne_nil c l) = b := by
      simpa using h
    have ih := dist_le_walkLen_of_cons c l b hlast
    have htri := dist_triangle a c b
    rw [walkLen_cons_cons]
    linarith

/-- Reversing a walk preserves its length. -/
theorem walkLen_reverse (w : List V) : walkLen w.reverse = walkLen w := by
  induction w with
  | nil => simp
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b tl' =>
      have h1 : (a :: b :: tl').reverse = (tl'.reverse ++ [b]) ++ [a] := by simp
      have h2 := walkLen_append_cons tl'.reverse b [a]
      have ih' : walkLen (tl'.reverse ++ [b]) = walkLen (b :: tl') := by
        simpa [List.reverse_cons] using ih
      rw [h1, List.append_assoc]
      change walkLen (tl'.reverse ++ b :: [a]) = walkLen (a :: b :: tl')
      rw [h2, ih', walkLen_cons_cons, walkLen_cons_cons, walkLen_singleton, add_zero,
        dist_comm b a, add_comm]

/-- A walk length equals the sum of distances along `List.consecutivePairs`. -/
theorem walkLen_eq_sum_consecutivePairs (w : List V) :
    walkLen w = (w.consecutivePairs.map fun e ↦ dist e.1 e.2).sum := by
  induction w with
  | nil => simp [List.consecutivePairs]
  | cons a tl ih =>
    cases tl with
    | nil => simp [List.consecutivePairs]
    | cons b tl' =>
      simp [List.consecutivePairs_cons_cons, ih]

/-- Shortcutting any sublist of a walk cannot increase its length (triangle inequality). -/
theorem walkLen_sublist_le : ∀ {w₁ w₂ : List V}, w₁.Sublist w₂ → walkLen w₁ ≤ walkLen w₂
  | _, _, .slnil => le_rfl
  | _, a :: w₂, .cons _ h => by
    have ih := walkLen_sublist_le h
    cases w₂ with
    | nil => exact ih
    | cons b tl =>
      rw [walkLen_cons_cons]
      linarith [dist_nonneg (x := a) (y := b)]
  | a :: w₁, _ :: w₂, .cons_cons _ h => by
    cases w₁ with
    | nil =>
      rw [walkLen_singleton]
      exact walkLen_nonneg _
    | cons b tl₁ =>
      obtain ⟨l₁, l₂, rfl, hb, hsub⟩ := List.cons_sublist_iff.mp h
      obtain ⟨P, Q, rfl⟩ := List.append_of_mem hb
      have h1 : dist a b ≤ walkLen (a :: (P ++ [b])) := by
        refine dist_le_walkLen_of_cons a (P ++ [b]) b ?_
        simp
      have h2 : walkLen (a :: (P ++ b :: (Q ++ l₂))) =
          walkLen (a :: (P ++ [b])) + walkLen (b :: (Q ++ l₂)) := by
        simpa [List.cons_append, List.append_assoc] using
          walkLen_append_cons (a :: P) b (Q ++ l₂)
      have hsub' : (b :: tl₁).Sublist (b :: (Q ++ l₂)) :=
        .cons_cons b (hsub.trans (List.sublist_append_right Q l₂))
      have h3 := walkLen_sublist_le hsub'
      rw [walkLen_cons_cons]
      have hEq : a :: (P ++ b :: Q ++ l₂) = a :: (P ++ b :: (Q ++ l₂)) := by
        simp [List.append_assoc]
      rw [hEq, h2]
      linarith

end Walks

/-! ### Routes and visit times -/

section Routes

/-- A feasible route on a finite pseudometric space `V` starting at origin `s` is a bijection
`Fin |V| ≃ V` whose initial vertex (`0`) is `s` (`main.tex:242`). -/
@[ext]
structure Route (V : Type*) [Fintype V] (s : V) where
  /-- The ordering of vertices visited by the route. -/
  order : Fin (Fintype.card V) ≃ V
  /-- The route starts at the origin `s`. -/
  start_eq : order ⟨0, Fintype.card_pos_iff.mpr ⟨s⟩⟩ = s

variable {V : Type*} [Fintype V] [PseudoMetricSpace V]

omit [PseudoMetricSpace V] in
/-- Every finite space with an origin `s` admits at least one feasible route. -/
theorem nonempty_route (s : V) : Nonempty (Route V s) := by
  classical
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
  let e := (Fintype.equivFin V).symm
  let i0 : Fin (Fintype.card V) := ⟨0, hpos⟩
  let σ : Fin (Fintype.card V) ≃ V := (Equiv.swap i0 (e.symm s)).trans e
  refine ⟨⟨σ, ?_⟩⟩
  change e (Equiv.swap i0 (e.symm s) i0) = s
  rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]

/-- The type of feasible routes starting at `s` is finite. -/
instance instFiniteRoute (s : V) : Finite (Route V s) := by
  refine Finite.of_injective Route.order ?_
  intro a b h
  exact Route.ext h

/-- The `i`-th ordered visit time $T_i^\sigma$ along route `σ`, with `stepTime σ 0 = 0` and
`stepTime σ (i + 1) = stepTime σ i + dist (σ i) (σ (i + 1))` (`main.tex:248-251`). -/
noncomputable def stepTime {s : V} (σ : Route V s) (i : Fin (Fintype.card V)) : ℝ :=
  ∑ j : Fin i.val, dist (σ.order ⟨j.val, by omega⟩) (σ.order ⟨j.val + 1, by omega⟩)

/-- The visit time $\ell_v^\sigma$ of vertex `v` along route `σ` (`main.tex:253`). -/
noncomputable def visitTime {s : V} (σ : Route V s) (v : V) : ℝ :=
  stepTime σ (σ.order.symm v)

/-- Step time at index `0` is `0`. -/
@[simp]
theorem stepTime_zero {s : V} (σ : Route V s) :
    stepTime σ ⟨0, Fintype.card_pos_iff.mpr ⟨s⟩⟩ = 0 := by
  simp [stepTime]

/-- Recurrence for consecutive step times along a route. -/
theorem stepTime_succ {s : V} (σ : Route V s) {i : ℕ} (hi : i + 1 < Fintype.card V) :
    stepTime σ ⟨i + 1, hi⟩ =
      stepTime σ ⟨i, by omega⟩ + dist (σ.order ⟨i, by omega⟩) (σ.order ⟨i + 1, hi⟩) := by
  simp [stepTime, Fin.sum_univ_castSucc]

/-- Every step time is nonnegative. -/
theorem stepTime_nonneg {s : V} (σ : Route V s) (i : Fin (Fintype.card V)) :
    0 ≤ stepTime σ i :=
  Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- Step times along a route are monotonically non-decreasing. -/
theorem stepTime_mono {s : V} (σ : Route V s) : Monotone (stepTime σ) := by
  intro a b hab
  unfold stepTime
  have hle : a.val ≤ b.val := hab
  have hsum : ∑ j : Fin a.val, dist (σ.order ⟨j.val, by omega⟩) (σ.order ⟨j.val + 1, by omega⟩) =
      ∑ j ∈ (Finset.univ : Finset (Fin b.val)).filter (fun j : Fin b.val ↦ j.val < a.val),
        dist (σ.order ⟨j.val, by omega⟩) (σ.order ⟨j.val + 1, by omega⟩) := by
    refine Finset.sum_nbij (fun j : Fin a.val ↦ ⟨j.val, lt_of_lt_of_le j.isLt hle⟩) ?_ ?_ ?_ ?_
    · intro j _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact j.isLt
    · intro x _ y _ h
      dsimp only at h
      exact Fin.ext (congrArg (Fin.val : Fin b.val → ℕ) h)
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ dist_nonneg

/-- Triangle inequality along a segment of a route. -/
theorem dist_le_stepTime_sub {s : V} (σ : Route V s) {i j : Fin (Fintype.card V)} (hij : i ≤ j) :
    dist (σ.order i) (σ.order j) ≤ stepTime σ j - stepTime σ i := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  have hle : i ≤ j := hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hij hle
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 := stepTime_succ σ (i := i + d) (by omega)
    have htri := dist_triangle (σ.order ⟨i, hi⟩) (σ.order ⟨i + d, by omega⟩)
      (σ.order ⟨i + d + 1, by omega⟩)
    have heq : (⟨i + (d + 1), hj⟩ : Fin (Fintype.card V)) = ⟨i + d + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [heq]
    linarith

/-- Distance from the origin is a lower bound on step time. -/
theorem dist_start_le_stepTime {s : V} (σ : Route V s) (i : Fin (Fintype.card V)) :
    dist s (σ.order i) ≤ stepTime σ i := by
  have h := dist_le_stepTime_sub σ (i := ⟨0, Fintype.card_pos_iff.mpr ⟨s⟩⟩) (j := i) (Nat.zero_le _)
  rw [σ.start_eq, stepTime_zero, sub_zero] at h
  exact h

/-- Explicit edge-sum formula for `stepTime σ i`. -/
theorem stepTime_eq_sum {s : V} (σ : Route V s) (i : Fin (Fintype.card V)) :
    stepTime σ i =
      ∑ j : Fin i.val, dist (σ.order ⟨j.val, by omega⟩) (σ.order ⟨j.val + 1, by omega⟩) := by
  unfold stepTime
  rfl

/-- Visit time of `v` equals the step time at its rank `σ.order.symm v`. -/
theorem visitTime_eq_stepTime_symm {s : V} (σ : Route V s) (v : V) :
    visitTime σ v = stepTime σ (σ.order.symm v) := by
  unfold visitTime
  rfl

/-- Visit time of the `i`-th vertex equals its step time. -/
@[simp]
theorem visitTime_order {s : V} (σ : Route V s) (i : Fin (Fintype.card V)) :
    visitTime σ (σ.order i) = stepTime σ i := by
  simp [visitTime]

/-- Visit time of the starting vertex is `0`. -/
@[simp]
theorem visitTime_start {s : V} (σ : Route V s) : visitTime σ s = 0 := by
  have h := visitTime_order σ ⟨0, Fintype.card_pos_iff.mpr ⟨s⟩⟩
  rw [σ.start_eq, stepTime_zero] at h
  exact h

/-- Every vertex visit time is nonnegative. -/
theorem visitTime_nonneg {s : V} (σ : Route V s) (v : V) : 0 ≤ visitTime σ v :=
  stepTime_nonneg σ _

/-- Distance from the origin is a lower bound on a vertex's visit time. -/
theorem dist_start_le_visitTime {s : V} (σ : Route V s) (v : V) :
    dist s v ≤ visitTime σ v := by
  simpa [visitTime] using dist_start_le_stepTime σ (σ.order.symm v)

/-- If vertex `u` is visited no later than `v` in route `σ`, then
`visitTime σ u + dist u v ≤ visitTime σ v`. -/
theorem visitTime_add_dist_le_of_le {s : V} (σ : Route V s) {u v : V}
    (huv : σ.order.symm u ≤ σ.order.symm v) :
    visitTime σ u + dist u v ≤ visitTime σ v := by
  have h := dist_le_stepTime_sub σ huv
  simp only [Equiv.apply_symm_apply] at h
  unfold visitTime
  linarith

/-- The sum of `f (visitTime σ v)` over `v : V` equals the sum of `f (stepTime σ i)` over `i`. -/
theorem sum_visitTime_eq_sum_stepTime {s : V} (σ : Route V s) (f : ℝ → ℝ) :
    ∑ v : V, f (visitTime σ v) = ∑ i : Fin (Fintype.card V), f (stepTime σ i) := by
  rw [← Equiv.sum_comp σ.order]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Construct a `Route V s` from any duplicate-free list `L` covering all of `V` and starting at
`s`. -/
noncomputable def routeOfList {s : V} (L : List V) (hnd : L.Nodup)
    (hcov : ∀ v : V, v ∈ L) (hhead : L.head? = some s) : Route V s := by
  have hlen : L.length = Fintype.card V := by
    have hperm : L.Perm (Finset.univ : Finset V).toList := by
      refine (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).mpr fun x ↦ ?_
      simp [hcov x]
    rw [hperm.length_eq, Finset.length_toList, Finset.card_univ]
  refine ⟨Equiv.ofBijective (fun i : Fin (Fintype.card V) ↦ L[i.val]'(by omega)) ?_, ?_⟩
  · constructor
    · intro i j hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
    · intro v
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hcov v)
      exact ⟨⟨k, by omega⟩, rfl⟩
  · cases L with
    | nil => simp at hhead
    | cons a tl =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simpa [Equiv.ofBijective] using hhead

omit [PseudoMetricSpace V] in
/-- Element access on the route produced by `routeOfList`. -/
theorem routeOfList_order_apply {s : V} (L : List V) (hnd : L.Nodup)
    (hcov : ∀ v : V, v ∈ L) (hhead : L.head? = some s)
    (i : Fin (Fintype.card V)) (hi : i.val < L.length) :
    (routeOfList L hnd hcov hhead).order i = L[i.val] := by
  rfl

/-- Step time of `routeOfList L` at index `i` equals `walkLen (L.take (i.val + 1))`. -/
theorem stepTime_routeOfList {s : V} (L : List V) (hnd : L.Nodup)
    (hcov : ∀ v : V, v ∈ L) (hhead : L.head? = some s) (i : Fin (Fintype.card V)) :
    stepTime (routeOfList L hnd hcov hhead) i = walkLen (L.take (i.val + 1)) := by
  have hlen : L.length = Fintype.card V := by
    have hperm : L.Perm (Finset.univ : Finset V).toList :=
      (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).mpr fun x ↦ by simp [hcov x]
    rw [hperm.length_eq, Finset.length_toList, Finset.card_univ]
  rcases i with ⟨i, hi⟩
  induction i with
  | zero =>
    rw [stepTime_zero]
    cases L with
    | nil => simp at hhead
    | cons a tl => simp
  | succ i ih =>
    rw [stepTime_succ _ hi, ih (by omega)]
    have htake : L.take (i + 1 + 1) = L.take (i + 1) ++ [L[i + 1]'(by omega)] :=
      List.take_succ_eq_append_getElem (l := L) (i := i + 1) (by omega)
    have htake2 : L.take (i + 1) = L.take i ++ [L[i]'(by omega)] :=
      List.take_succ_eq_append_getElem (l := L) (i := i) (by omega)
    rw [htake, htake2, List.append_assoc]
    have hlen_app := walkLen_append_cons (L.take i) (L[i]'(by omega)) [L[i + 1]'(by omega)]
    simp only [List.singleton_append] at hlen_app ⊢
    rw [hlen_app, walkLen_cons_cons, walkLen_singleton, add_zero]
    rfl

/-- Shortcut any finite walk `w` starting at `s` into a complete `Route V s` by visiting each
vertex at its first occurrence in `w` and appending any remaining unvisited vertices. -/
noncomputable def shortcutWalk {s : V} (w : List V) (hw : w.head? = some s) : Route V s := by
  classical
  let fv := firstVisits w
  let rem := ((Finset.univ : Finset V).toList).filter (· ∉ fv)
  let L := fv ++ rem
  have hnd : L.Nodup := by
    refine List.nodup_append.mpr ⟨nodup_firstVisits w, (Finset.nodup_toList _).filter _, ?_⟩
    intro x hx y hy hxy
    subst hxy
    have hfilt := (List.mem_filter.mp hy).2
    exact of_decide_eq_true hfilt hx
  have hcov : ∀ v : V, v ∈ L := by
    intro v
    by_cases hv : v ∈ fv
    · exact List.mem_append_left _ hv
    · exact List.mem_append_right _ (List.mem_filter.mpr
        ⟨Finset.mem_toList.mpr (Finset.mem_univ v), by simp [hv]⟩)
  have hhead : L.head? = some s := by
    cases w with
    | nil => simp at hw
    | cons a tl =>
      simp only [List.head?_cons, Option.some.injEq] at hw
      subst hw
      change (firstVisits (a :: tl) ++ rem).head? = some a
      rw [List.head?_append_of_ne_nil]
      · exact firstVisits_cons_head a tl
      · intro hnil
        have := firstVisits_cons_head a tl
        rw [hnil] at this
        simp at this
  exact routeOfList L hnd hcov hhead

/-- For any walk `w = p ++ x :: q` starting at `s` with `x ∉ p`, the visit time of `x` in
`shortcutWalk w` is at most `walkLen (p ++ [x])`. -/
theorem visitTime_shortcutWalk_le_of_prefix {s : V} {w p q : List V} {x : V}
    (hw : w.head? = some s) (hsplit : w = p ++ x :: q) (hxp : x ∉ p) :
    visitTime (shortcutWalk w hw) x ≤ walkLen (p ++ [x]) := by
  classical
  set fv := firstVisits w
  set rem := ((Finset.univ : Finset V).toList).filter (· ∉ fv)
  set L := fv ++ rem
  obtain ⟨r, hr, hsub⟩ := firstVisits_prefix_sublist p x q hxp
  have hfv : fv = firstVisits p ++ x :: r := by simpa [fv, hsplit] using hr
  have hL : L = firstVisits p ++ x :: (r ++ rem) := by
    simp [L, hfv, List.append_assoc]
  have hidx_lt : (firstVisits p).length < Fintype.card V := by
    have hnd : L.Nodup := by
      refine List.nodup_append.mpr ⟨nodup_firstVisits w, (Finset.nodup_toList _).filter _, ?_⟩
      intro y hy z hz hyz
      subst hyz
      have hfilt := (List.mem_filter.mp hz).2
      exact of_decide_eq_true hfilt hy
    have hcov : ∀ v : V, v ∈ L := fun v ↦ by
      by_cases hv : v ∈ fv
      · exact List.mem_append_left _ hv
      · exact List.mem_append_right _ (List.mem_filter.mpr
          ⟨Finset.mem_toList.mpr (Finset.mem_univ v), by simp [hv]⟩)
    have hperm : L.Perm (Finset.univ : Finset V).toList :=
      (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).mpr fun v ↦ by simp [hcov v]
    have hlen : L.length = Fintype.card V := by
      rw [hperm.length_eq, Finset.length_toList, Finset.card_univ]
    rw [hL, List.length_append, List.length_cons] at hlen
    omega
  have hL_eq : firstVisits w ++
      (Finset.univ : Finset V).toList.filter (· ∉ firstVisits w) =
      firstVisits p ++ x :: (r ++ rem) := hL
  have hat : (shortcutWalk w hw).order ⟨(firstVisits p).length, hidx_lt⟩ = x := by
    simp only [shortcutWalk, routeOfList, Equiv.ofBijective, Equiv.coe_fn_mk]
    have heq : (firstVisits w ++
        (Finset.univ : Finset V).toList.filter (· ∉ firstVisits w))[(firstVisits p).length]'(by
          rw [hL_eq]; simp) =
        (firstVisits p ++ x :: (r ++ rem))[(firstVisits p).length]'(by simp) :=
      List.getElem_of_eq hL_eq _
    rw [heq, List.getElem_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
  have hvt : visitTime (shortcutWalk w hw) x =
      stepTime (shortcutWalk w hw) ⟨(firstVisits p).length, hidx_lt⟩ := by
    rw [← hat, visitTime_order]
  rw [hvt]
  unfold shortcutWalk
  rw [stepTime_routeOfList]
  have htake : (firstVisits w ++
      (Finset.univ : Finset V).toList.filter (· ∉ firstVisits w)).take
      ((firstVisits p).length + 1) = firstVisits p ++ [x] := by
    rw [hL_eq, List.take_append, List.take_of_length_le (Nat.le_succ _)]
    have hsub1 : (firstVisits p).length + 1 - (firstVisits p).length = 1 := by omega
    rw [hsub1]
    simp
  rw [htake]
  exact walkLen_sublist_le hsub

private theorem exists_first_split {α : Type*} :
    ∀ {w : List α} {x : α}, x ∈ w → ∃ p q, w = p ++ x :: q ∧ x ∉ p
  | [], _, h => nomatch h
  | a :: tl, x, h => by
    classical
    by_cases hxa : x = a
    · exact ⟨[], tl, by simp [hxa], by simp⟩
    · have hx' : x ∈ tl := (List.mem_cons.mp h).resolve_left hxa
      obtain ⟨p, q, rfl, hxp⟩ := exists_first_split hx'
      exact ⟨a :: p, q, rfl, by simp [hxa, hxp]⟩

/-- If `x ∈ w` for a walk `w` starting at `s`, then
`visitTime (shortcutWalk w hw) x ≤ walkLen w`. -/
theorem visitTime_shortcutWalk_le {s : V} {w : List V} (hw : w.head? = some s)
    {x : V} (hx : x ∈ w) : visitTime (shortcutWalk w hw) x ≤ walkLen w := by
  obtain ⟨p, q, hsplit, hxp⟩ := exists_first_split hx
  calc visitTime (shortcutWalk w hw) x
      ≤ walkLen (p ++ [x]) := visitTime_shortcutWalk_le_of_prefix hw hsplit hxp
    _ ≤ walkLen (p ++ x :: q) := by
        conv_rhs => rw [walkLen_append_cons]
        linarith [walkLen_nonneg (x :: q)]
    _ = walkLen w := by rw [← hsplit]

/-- If a walk `w` starting at `s` contains at least `k` distinct vertices (`0 < k`), then the
`k`-th smallest visit time in `shortcutWalk w hw` is at most `walkLen w`. -/
theorem stepTime_shortcutWalk_le_of_card_le [DecidableEq V] {s : V} {w : List V}
    (hw : w.head? = some s) {k : ℕ} (hk : 0 < k) (hkn : k ≤ Fintype.card V)
    (hcard : k ≤ w.toFinset.card) :
    stepTime (shortcutWalk w hw) ⟨k - 1, by omega⟩ ≤ walkLen w := by
  by_contra hgt
  push Not at hgt
  set σ := shortcutWalk w hw
  have hsub : w.toFinset ⊆ Finset.univ.image
      (fun j : Fin (k - 1) ↦ σ.order ⟨j.val, by omega⟩) := by
    intro v hv
    have hvw : v ∈ w := List.mem_toFinset.mp hv
    have hle : visitTime σ v ≤ walkLen w := visitTime_shortcutWalk_le hw hvw
    have hlt : stepTime σ (σ.order.symm v) < stepTime σ ⟨k - 1, by omega⟩ :=
      lt_of_le_of_lt hle hgt
    have hidx : (σ.order.symm v).val < k - 1 := by
      by_contra hge
      push Not at hge
      exact not_le.mpr hlt (stepTime_mono σ (Fin.le_def.mpr hge))
    exact Finset.mem_image.mpr ⟨⟨(σ.order.symm v).val, hidx⟩, Finset.mem_univ _, by simp⟩
  have hc1 := Finset.card_le_card hsub
  have hc2 : (Finset.univ.image (fun j : Fin (k - 1) ↦ σ.order ⟨j.val, by omega⟩)).card ≤ k - 1 :=
    (Finset.card_image_le).trans (by simp)
  omega

end Routes

/-! ### $L_p$-TSP, TFP, TRP, Path-TSP, and All-norm-TSP -/

section LpSeminorm

variable {V : Type*} [Fintype V]

/-- The Minkowski $L_p$ norm on `V → ℝ`, defined directly via Mathlib's `PiLp p`. -/
noncomputable def lpNorm (p : ℝ≥0∞) (f : V → ℝ) : ℝ :=
  ‖WithLp.toLp p f‖

/-- `lpNorm p f` is nonnegative. -/
theorem lpNorm_nonneg (p : ℝ≥0∞) (f : V → ℝ) : 0 ≤ lpNorm p f := by
  unfold lpNorm
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [PiLp.norm_eq_card]
    positivity
  · rcases eq_or_ne p ⊤ with rfl | hpt
    · rw [PiLp.norm_eq_ciSup]
      by_cases hne : Nonempty V
      · exact Real.sSup_nonneg fun r hr ↦ by
          obtain ⟨v, rfl⟩ := hr
          exact norm_nonneg _
      · simp [not_nonempty_iff.mp hne]
    · rw [PiLp.norm_eq_sum (ENNReal.toReal_pos hp0 hpt)]
      positivity

end LpSeminorm

/-- The $L_p$-TSP norm as a `Seminorm ℝ (V → ℝ)` (`1 ≤ p ≤ ∞`). -/
noncomputable def lpSeminorm (V : Type*) [Fintype V] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Seminorm ℝ (V → ℝ) :=
  (normSeminorm ℝ (PiLp p fun _ : V ↦ ℝ)).comp (WithLp.linearEquiv p ℝ (V → ℝ)).symm.toLinearMap

section LpSeminormAPI

variable {V : Type*} [Fintype V]

/-- `lpSeminorm V p f` agrees with `lpNorm p f`. -/
@[simp]
theorem lpSeminorm_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : V → ℝ) :
    lpSeminorm V p f = lpNorm p f := by
  unfold lpSeminorm lpNorm
  rfl

/-- `lpSeminorm V p` is positive-definite (a genuine norm). -/
theorem eq_zero_of_lpSeminorm_eq_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] {f : V → ℝ}
    (hf : lpSeminorm V p f = 0) : f = 0 := by
  have hnorm0 : ‖WithLp.toLp p f‖ = 0 := by
    rw [lpSeminorm_apply] at hf
    exact hf
  have h0 : WithLp.toLp p f = 0 := norm_eq_zero.mp hnorm0
  ext i
  exact congrFun (congrArg WithLp.ofLp h0) i

/-- `lpSeminorm V p` is a symmetric gauge (via `TauCeti.Analysis.Convex.Majorization`). -/
theorem isSymmetricGauge_lpSeminorm [DecidableEq V] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (lpSeminorm V p).IsSymmetricGauge :=
  Seminorm.isSymmetricGauge_piLp p

end LpSeminormAPI

section Objectives

variable {V : Type*} [Fintype V] [PseudoMetricSpace V]

/-- The $L_p$-TSP objective value $\|\ell^\sigma\|_p$ of route `σ` (`main.tex:256-262`). -/
noncomputable def lpCost (p : ℝ≥0∞) {s : V} (σ : Route V s) : ℝ :=
  lpNorm p (visitTime σ)

/-- The Traveling Repairman Problem (TRP, $L_1$-TSP) cost of route `σ`. -/
noncomputable def trpCost {s : V} (σ : Route V s) : ℝ := lpCost 1 σ

/-- The Traveling Firefighter Problem (TFP, $L_2$-TSP) cost of route `σ`. -/
noncomputable def tfpCost {s : V} (σ : Route V s) : ℝ := lpCost 2 σ

/-- The path-TSP ($L_\infty$-TSP) cost of route `σ`. -/
noncomputable def pathTspCost {s : V} (σ : Route V s) : ℝ := lpCost ⊤ σ

/-- `trpCost σ` equals `lpCost 1 σ`. -/
theorem trpCost_eq_lpCost {s : V} (σ : Route V s) : trpCost σ = lpCost 1 σ := by
  unfold trpCost; rfl

/-- `tfpCost σ` equals `lpCost 2 σ`. -/
theorem tfpCost_eq_lpCost {s : V} (σ : Route V s) : tfpCost σ = lpCost 2 σ := by
  unfold tfpCost; rfl

/-- `pathTspCost σ` equals `lpCost ⊤ σ`. -/
theorem pathTspCost_eq_lpCost {s : V} (σ : Route V s) : pathTspCost σ = lpCost ⊤ σ := by
  unfold pathTspCost; rfl

/-- The optimal $L_p$-TSP value over all feasible routes starting at `s`. -/
noncomputable def optLp (p : ℝ≥0∞) (s : V) : ℝ :=
  ⨅ σ : Route V s, lpCost p σ

/-- `lpCost p σ` is nonnegative. -/
theorem lpCost_nonneg (p : ℝ≥0∞) {s : V} (σ : Route V s) : 0 ≤ lpCost p σ :=
  lpNorm_nonneg p _

/-- Every finite pseudometric space attains the optimal $L_p$-TSP value at some route `σ`. -/
theorem exists_optLp (p : ℝ≥0∞) (s : V) :
    ∃ σ : Route V s, lpCost p σ = optLp p s ∧ ∀ σ' : Route V s, lpCost p σ ≤ lpCost p σ' := by
  have : Nonempty (Route V s) := nonempty_route s
  obtain ⟨σ, hσ⟩ := Finite.exists_min (lpCost p (s := s))
  refine ⟨σ, ?_, hσ⟩
  exact le_antisymm (le_ciInf hσ) (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) σ)

/-- Optimal $L_p$-TSP cost is at most the cost of every feasible route. -/
theorem optLp_le (p : ℝ≥0∞) {s : V} (σ : Route V s) : optLp p s ≤ lpCost p σ := by
  obtain ⟨σ₀, h0, hmin⟩ := exists_optLp p s
  rw [← h0]
  exact hmin σ

/-- Optimal $L_p$-TSP cost is nonnegative. -/
theorem optLp_nonneg (p : ℝ≥0∞) (s : V) : 0 ≤ optLp p s := by
  obtain ⟨σ, hσ, _⟩ := exists_optLp p s
  rw [← hσ]
  exact lpCost_nonneg p σ

/-- Explicit supremum formula for `lpCost ⊤ σ`. -/
theorem lpCost_top_eq_ciSup {s : V} (σ : Route V s) :
    lpCost ⊤ σ = ⨆ v : V, visitTime σ v := by
  unfold lpCost lpNorm
  rw [PiLp.norm_eq_ciSup]
  exact iSup_congr fun v ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (visitTime_nonneg σ v)]

/-- Explicit sum formula for `lpCost p σ` when `0 < p.toReal`. -/
theorem lpCost_eq_rpow_sum {p : ℝ≥0∞} (hp0 : 0 < p.toReal)
    {s : V} (σ : Route V s) :
    lpCost p σ = (∑ v : V, (visitTime σ v) ^ p.toReal) ^ (1 / p.toReal) := by
  unfold lpCost lpNorm
  rw [PiLp.norm_eq_sum hp0]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp [abs_of_nonneg (visitTime_nonneg σ v)]

/-- The $p$-th power of `lpCost p σ` equals `∑ v, (visitTime σ v) ^ p.toReal`. -/
theorem lpCost_rpow_eq_sum {p : ℝ≥0∞} (hp0 : 0 < p.toReal)
    {s : V} (σ : Route V s) :
    (lpCost p σ) ^ p.toReal = ∑ v : V, (visitTime σ v) ^ p.toReal := by
  rw [lpCost_eq_rpow_sum hp0, ← Real.rpow_mul
    (Finset.sum_nonneg fun v _ ↦ Real.rpow_nonneg (visitTime_nonneg σ v) _)]
  rw [one_div_mul_cancel hp0.ne', Real.rpow_one]

/-- The TRP ($L_1$-TSP) cost is the sum of all visit times. -/
theorem trpCost_eq_sum {s : V} (σ : Route V s) :
    trpCost σ = ∑ v : V, visitTime σ v := by
  have h := lpCost_eq_rpow_sum (p := 1) (by simp) σ
  simpa [trpCost] using h

/-- The squared TFP ($L_2$-TSP) cost is the sum of squared visit times. -/
theorem tfpCost_sq_eq_sum {s : V} (σ : Route V s) :
    (tfpCost σ) ^ 2 = ∑ v : V, (visitTime σ v) ^ 2 := by
  have h := lpCost_rpow_eq_sum (p := 2) (by norm_num) σ
  simpa [tfpCost, Real.rpow_two] using h

/-- The path-TSP ($L_\infty$-TSP) cost equals the maximum visit time, i.e., the final step time. -/
theorem pathTspCost_eq_last_stepTime {s : V} (σ : Route V s) :
    pathTspCost σ = stepTime σ ⟨Fintype.card V - 1, by
      have := Fintype.card_pos_iff.mpr ⟨s⟩; omega⟩ := by
  have : Nonempty V := ⟨s⟩
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
  set last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  unfold pathTspCost lpCost lpNorm
  rw [PiLp.norm_eq_ciSup]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun v ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (visitTime_nonneg σ v)]
    exact stepTime_mono σ (Fin.le_def.mpr (by dsimp [last]; have := (σ.order.symm v).isLt; omega))
  · have hle := le_ciSup (f := fun v : V ↦ ‖visitTime σ v‖)
      (Set.Finite.bddAbove (Set.finite_range _)) (σ.order last)
    simpa [Real.norm_eq_abs, abs_of_nonneg (stepTime_nonneg σ last)] using hle

/-- `lpCost p σ` agrees with evaluating `lpSeminorm V p` at `visitTime σ`. -/
theorem lpCost_eq_lpSeminorm (p : ℝ≥0∞) [Fact (1 ≤ p)] {s : V} (σ : Route V s) :
    lpCost p σ = lpSeminorm V p (visitTime σ) := by
  unfold lpCost lpSeminorm lpNorm
  rfl

/-- An `α`-approximate solution to all-norm-TSP simultaneously `α`-approximates every symmetric
norm (symmetric gauge) of the visit-time vector (`main.tex:357-362`). -/
def IsAllNormApprox [DecidableEq V] (α : ℝ) {s : V} (σ : Route V s) : Prop :=
  ∀ (N : Seminorm ℝ (V → ℝ)), N.IsSymmetricGauge →
    ∀ σ' : Route V s, N (visitTime σ) ≤ α * N (visitTime σ')

/-- Any `α`-approximate all-norm-TSP route `α`-approximates $L_p$-TSP for every `1 ≤ p ≤ ∞`. -/
theorem IsAllNormApprox.lpCost_le [DecidableEq V] {α : ℝ} {s : V} {σ : Route V s}
    (h : IsAllNormApprox α σ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lpCost p σ ≤ α * optLp p s := by
  obtain ⟨σopt, hopt, _⟩ := exists_optLp p s
  rw [← hopt]
  exact h (lpSeminorm V p) (isSymmetricGauge_lpSeminorm p) σopt

/-- Coordinatewise `α`-domination of sorted visit times `stepTime σ i ≤ α * stepTime σ' i` implies
`α`-domination for every symmetric gauge (`main.tex:675-677`). -/
theorem seminorm_visitTime_le_of_stepTime_le [DecidableEq V] {α : ℝ} (hα : 0 ≤ α)
    {s : V} {σ σ' : Route V s} (hdom : ∀ i, stepTime σ i ≤ α * stepTime σ' i)
    {N : Seminorm ℝ (V → ℝ)} (hN : N.IsSymmetricGauge) :
    N (visitTime σ) ≤ α * N (visitTime σ') := by
  let π : Equiv.Perm V := σ'.order.symm.trans σ.order
  have hcomp : visitTime σ ∘ π = fun v ↦ stepTime σ (σ'.order.symm v) := by
    ext v
    simp [π, visitTime]
  have habs : |visitTime σ ∘ π| ≤ |α • visitTime σ'| := by
    intro v
    simp only [Pi.abs_apply, Pi.smul_apply, smul_eq_mul, hcomp]
    rw [abs_of_nonneg (stepTime_nonneg σ _),
      abs_of_nonneg (mul_nonneg hα (visitTime_nonneg σ' v))]
    exact hdom (σ'.order.symm v)
  calc N (visitTime σ)
      = N (visitTime σ ∘ π) := (hN.map_comp_perm π (visitTime σ)).symm
    _ ≤ N (α • visitTime σ') := hN.apply_le_of_abs_le habs
    _ = |α| * N (visitTime σ') := map_smul_eq_mul N α (visitTime σ')
    _ = α * N (visitTime σ') := by rw [abs_of_nonneg hα]

/-- If `stepTime σ i ≤ α * stepTime σ' i` for all routes `σ'` and all ranks `i`, then `σ` is an
`α`-approximate all-norm-TSP route. -/
theorem isAllNormApprox_of_stepTime_le [DecidableEq V] {α : ℝ} (hα : 0 ≤ α)
    {s : V} {σ : Route V s} (hdom : ∀ σ' : Route V s, ∀ i, stepTime σ i ≤ α * stepTime σ' i) :
    IsAllNormApprox α σ :=
  fun _ hN σ' ↦ seminorm_visitTime_le_of_stepTime_le hα (hdom σ') hN

/-- Pointwise domination `visitTime σ v ≤ α * visitTime σ' v` implies
`N (visitTime σ) ≤ α * N (visitTime σ')` for every symmetric gauge `N`. -/
theorem seminorm_visitTime_le_of_visitTime_le [DecidableEq V] {α : ℝ} (hα : 0 ≤ α)
    {s : V} {σ σ' : Route V s} (hdom : ∀ v, visitTime σ v ≤ α * visitTime σ' v)
    {N : Seminorm ℝ (V → ℝ)} (hN : N.IsSymmetricGauge) :
    N (visitTime σ) ≤ α * N (visitTime σ') := by
  have habs : |visitTime σ| ≤ |α • visitTime σ'| := by
    intro v
    simp only [Pi.abs_apply, Pi.smul_apply, smul_eq_mul]
    rw [abs_of_nonneg (visitTime_nonneg σ v),
      abs_of_nonneg (mul_nonneg hα (visitTime_nonneg σ' v))]
    exact hdom v
  calc N (visitTime σ)
      ≤ N (α • visitTime σ') := hN.apply_le_of_abs_le habs
    _ = |α| * N (visitTime σ') := map_smul_eq_mul N α (visitTime σ')
    _ = α * N (visitTime σ') := by rw [abs_of_nonneg hα]

end Objectives

/-! ### Segmented-TSP (`main.tex:388-396`) -/

section SegmentedTSP

/-- A `k`-segment segmented-TSP instance on `(V, s)` consists of non-decreasing vertex targets
`counts i ≤ |V|` and non-decreasing nonnegative deadlines `deadlines i` (`main.tex:388-390`). -/
@[ext]
structure SegmentedTSPInstance (V : Type*) [Fintype V] (s : V) (k : ℕ) where
  /-- Required number of distinct vertices visited by each deadline. -/
  counts : Fin k → ℕ
  /-- The deadline for each segment. -/
  deadlines : Fin k → ℝ
  /-- Target counts are non-decreasing. -/
  counts_mono : Monotone counts
  /-- Target counts do not exceed `|V|`. -/
  counts_le : ∀ i, counts i ≤ Fintype.card V
  /-- Deadlines are non-decreasing. -/
  deadlines_mono : Monotone deadlines
  /-- Deadlines are nonnegative. -/
  deadlines_nonneg : ∀ i, 0 ≤ deadlines i

variable {V : Type*} [Fintype V] [PseudoMetricSpace V]

/-- Route `σ` satisfies a segmented-TSP instance with deadline relaxation factor `α` if for every
segment `i`, the first `counts i` vertices are visited by time `α * deadlines i`
(`main.tex:394-396`). -/
@[expose] def SatisfiesDeadlines {s : V} {k : ℕ} (σ : Route V s)
    (inst : SegmentedTSPInstance V s k) (α : ℝ) : Prop :=
  ∀ i : Fin k, ∀ h : 0 < inst.counts i,
    stepTime σ ⟨inst.counts i - 1, lt_of_lt_of_le (Nat.sub_lt h Nat.zero_lt_one)
      (inst.counts_le i)⟩ ≤ α * inst.deadlines i

/-- Equivalent vertex-count characterization of `SatisfiesDeadlines`: for every `i`, at least
`inst.counts i` distinct vertices have visit time at most `α * inst.deadlines i`. -/
theorem satisfiesDeadlines_iff_card_le {s : V} {k : ℕ} (σ : Route V s)
    (inst : SegmentedTSPInstance V s k) (α : ℝ) :
    SatisfiesDeadlines σ inst α ↔
      ∀ i : Fin k, inst.counts i ≤
        (Finset.univ.filter fun v : V ↦ visitTime σ v ≤ α * inst.deadlines i).card := by
  classical
  constructor
  · intro h i
    rcases Nat.eq_zero_or_pos (inst.counts i) with h0 | hpos
    · simp [h0]
    · have hle := h i hpos
      let f : Fin (inst.counts i) → V := fun j ↦
        σ.order ⟨j.val, lt_of_lt_of_le j.isLt (inst.counts_le i)⟩
      have hinj : Function.Injective f := fun a b hab ↦ by
        have := σ.order.injective hab
        exact Fin.ext (by simpa using congrArg Fin.val this)
      have hsub : Finset.univ.image f ⊆
          Finset.univ.filter fun v : V ↦ visitTime σ v ≤ α * inst.deadlines i := by
        intro v hv
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, visitTime_order]
        exact (stepTime_mono σ (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt))).trans hle
      calc inst.counts i = (Finset.univ.image f).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
        _ ≤ _ := Finset.card_le_card hsub
  · intro h i hpos
    by_contra hgt
    push Not at hgt
    have hsub : (Finset.univ.filter fun v : V ↦ visitTime σ v ≤ α * inst.deadlines i) ⊆
        Finset.univ.image (fun j : Fin (inst.counts i - 1) ↦
          σ.order ⟨j.val, by have := inst.counts_le i; omega⟩) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hlt : stepTime σ (σ.order.symm v) <
          stepTime σ ⟨inst.counts i - 1, by have := inst.counts_le i; omega⟩ :=
        lt_of_le_of_lt hv hgt
      have hidx : (σ.order.symm v).val < inst.counts i - 1 := by
        by_contra hge
        push Not at hge
        exact not_le.mpr hlt (stepTime_mono σ (Fin.le_def.mpr hge))
      exact Finset.mem_image.mpr ⟨⟨(σ.order.symm v).val, hidx⟩, Finset.mem_univ _, by simp⟩
    have hc1 := h i
    have hc2 := Finset.card_le_card hsub
    have hc3 : (Finset.univ.image (fun j : Fin (inst.counts i - 1) ↦
        σ.order ⟨j.val, by have := inst.counts_le i; omega⟩)).card ≤ inst.counts i - 1 :=
      (Finset.card_image_le).trans (by simp)
    omega

/-- A segmented-TSP instance is feasible if some route satisfies all deadlines with factor `1`. -/
@[expose] def SegmentedTSPInstance.IsFeasible {s : V} {k : ℕ}
    (inst : SegmentedTSPInstance V s k) : Prop :=
  ∃ σ : Route V s, SatisfiesDeadlines σ inst 1

end SegmentedTSP

/-- An `α`-approximation algorithm for `k`-segmented TSP on `(V, s)` returns an `α`-approximate
route whenever the queried instance is feasible (`main.tex:394-404`). -/
structure SegmentedTSPSolver (V : Type*) [Fintype V] [PseudoMetricSpace V]
    (s : V) (k : ℕ) (α : ℝ) where
  /-- The underlying solver map. -/
  solve : SegmentedTSPInstance V s k → Option (Route V s)
  /-- On every feasible instance, the solver returns a route. -/
  complete : ∀ inst, inst.IsFeasible → (solve inst).isSome
  /-- Every returned route satisfies the `α`-relaxed deadlines. -/
  sound : ∀ inst σ, solve inst = some σ → SatisfiesDeadlines σ inst α

/-! ### Optimal $k$-paths, good $k$-trees, and DFS/Euler tree traversals (`main.tex:643-649`) -/

section TreeWeights

variable {V : Type*} [PseudoMetricSpace V]

/-- Total edge weight of a finite simple graph `T` on a vertex subset `S : Finset V`. -/
noncomputable def treeWeight {S : Finset V} (T : SimpleGraph S) : ℝ := by
  classical
  exact ∑ e ∈ T.edgeFinset, Sym2.lift ⟨fun x y : S ↦ dist x.1 y.1, fun x y ↦ dist_comm x.1 y.1⟩ e

/-- Express `treeWeight T` using any `DecidableRel T.Adj` instance. -/
theorem treeWeight_eq {S : Finset V} (T : SimpleGraph S) [DecidableRel T.Adj] :
    treeWeight T =
      ∑ e ∈ T.edgeFinset,
        Sym2.lift ⟨fun x y : S ↦ dist x.1 y.1, fun x y ↦ dist_comm x.1 y.1⟩ e := by
  unfold treeWeight
  congr 1
  ext e
  simp only [SimpleGraph.mem_edgeFinset]

/-- A `treeWeight` is nonnegative. -/
theorem treeWeight_nonneg {S : Finset V} (T : SimpleGraph S) : 0 ≤ treeWeight T := by
  classical
  unfold treeWeight
  refine Finset.sum_nonneg fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ x y => exact dist_nonneg

/-- Every finite tree `T` on `S : Finset V` rooted at `s ∈ S` admits an explicit Euler/DFS closed
walk starting and ending at `s`, visiting every vertex of `S`, of length exactly `2 * treeWeight T`
(constructed via `Cslib.Algorithms.Lean.Euler.eulerCircuit` on the doubled edge list). -/
theorem exists_tree_dfs_walk {S : Finset V} (T : SimpleGraph S) (hT : T.IsTree)
    {s : V} (hs : s ∈ S) :
    ∃ w : List V, w.head? = some s ∧ w.getLast? = some s ∧
      (∀ v ∈ S, v ∈ w) ∧ walkLen w = 2 * treeWeight T := by
  classical
  open Cslib.Algorithms.Lean.Euler in
  let orient : Sym2 S → S × S := fun e ↦ (e.out.1, e.out.2)
  have horient : ∀ e : Sym2 S, undirected (orient e) = e := fun e ↦ by
    change s(e.out.1, e.out.2) = e
    exact Quot.out_eq e
  let E : List (S × S) := T.edgeFinset.toList.map orient
  let H : List (S × S) := E ++ E
  have heven : ∀ x : S, Even (degree H x) := fun x ↦ by
    rw [degree_append]
    exact ⟨degree E x, rfl⟩
  have hrel_of_adj : ∀ u v : S, T.Adj u v →
      Relation.EqvGen (fun a b : S ↦ (a, b) ∈ H) u v := by
    intro u v huv
    have he : s(u, v) ∈ T.edgeFinset.toList :=
      Finset.mem_toList.mpr (SimpleGraph.mem_edgeFinset.mpr huv)
    have hmem : orient s(u, v) ∈ H :=
      List.mem_append_left _ (List.mem_map.mpr ⟨s(u, v), he, rfl⟩)
    have heq : s((orient s(u, v)).1, (orient s(u, v)).2) = s(u, v) := horient s(u, v)
    rw [Sym2.eq, Sym2.rel_iff'] at heq
    rcases heq with h1 | h1
    · have hp : (u, v) = orient s(u, v) := h1.symm
      exact Relation.EqvGen.rel _ _ (hp ▸ hmem)
    · have hp : (v, u) = orient s(u, v) := by
        simpa [Prod.swap] using h1.symm
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (hp ▸ hmem))
  have hreach_eqv : ∀ u v : S, Relation.EqvGen (fun a b : S ↦ (a, b) ∈ H) u v := by
    intro u v
    obtain ⟨p⟩ := hT.1 u v
    induction p with
    | nil => exact Relation.EqvGen.refl _
    | cons hadj _ ih => exact Relation.EqvGen.trans _ _ _ (hrel_of_adj _ _ hadj) ih
  let s' : S := ⟨s, hs⟩
  have hconn : ∀ e ∈ H, Relation.EqvGen (fun a b ↦ (a, b) ∈ H) e.1 s' :=
    fun e _ ↦ hreach_eqv e.1 s'
  let wS : List S := eulerCircuit H s'
  have hwS : IsEulerCircuit H s' wS := isEulerCircuit_eulerCircuit heven hconn
  refine ⟨wS.map Subtype.val, ?_, ?_, ?_, ?_⟩
  · rw [List.head?_map, hwS.head]; rfl
  · rw [List.getLast?_map, hwS.getLast]; rfl
  · intro v hv
    refine List.mem_map.mpr ⟨⟨v, hv⟩, ?_, rfl⟩
    exact mem_of_isEulerCircuit hwS (hreach_eqv ⟨v, hv⟩ s')
  · rw [walkLen_eq_sum_consecutivePairs]
    have hcp : ∀ l : List S, (l.map Subtype.val).consecutivePairs =
        l.consecutivePairs.map (fun e ↦ (e.1.1, e.2.1)) := by
      intro l
      induction l with
      | nil => simp [List.consecutivePairs]
      | cons a tl ih =>
        cases tl with
        | nil => simp [List.consecutivePairs]
        | cons b tl' =>
          rw [List.map_cons, List.map_cons, List.consecutivePairs_cons_cons,
            List.consecutivePairs_cons_cons, List.map_cons, ← List.map_cons, ih]
    rw [hcp wS, List.map_map]
    have hsum := sum_map_consecutivePairs_eq (δ := fun a b : S ↦ dist a.1 b.1)
      (fun a b ↦ dist_comm a.1 b.1) hwS
    change (wS.consecutivePairs.map fun e ↦ dist e.1.1 e.2.1).sum = 2 * treeWeight T
    rw [hsum]
    simp only [H, List.map_append, List.sum_append, E, List.map_map]
    have hE : (T.edgeFinset.toList.map
        ((fun e : S × S ↦ dist e.1.1 e.2.1) ∘ orient)).sum = treeWeight T := by
      unfold treeWeight
      have hlist : ∀ (s : Finset (Sym2 S)) (f : Sym2 S → ℝ),
          (s.toList.map f).sum = ∑ e ∈ s, f e := by
        intro s f
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
        rfl
      rw [hlist]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hlift : Sym2.lift ⟨fun x y : S ↦ dist x.1 y.1, fun x y ↦ dist_comm x.1 y.1⟩
          (s((orient e).1, (orient e).2)) = dist (orient e).1.1 (orient e).2.1 := rfl
      have hsym : s((orient e).1, (orient e).2) = e := horient e
      rw [Function.comp_apply, ← hlift, hsym]
    rw [hE]
    ring

end TreeWeights

section GoodKTrees

/-- A simple `k`-path starting at `s` visits `k` distinct vertices (with `0 < k ≤ |V|`). -/
@[ext]
structure KPath (V : Type*) (s : V) (k : ℕ) where
  /-- The ordered embedding of `k` distinct vertices. -/
  verts : Fin k ↪ V
  /-- `k` is positive. -/
  k_pos : 0 < k
  /-- The path starts at `s`. -/
  start_eq : verts ⟨0, k_pos⟩ = s

/-- `KPath V s k` is finite when `V` is finite. -/
instance instFiniteKPath {V : Type*} [Finite V] (s : V) (k : ℕ) : Finite (KPath V s k) := by
  refine Finite.of_injective KPath.verts ?_
  intro a b h
  exact KPath.ext h

variable {V : Type*} [Fintype V] [PseudoMetricSpace V]

/-- Length of a `k`-path. -/
noncomputable def kPathLen {s : V} {k : ℕ} (P : KPath V s k) : ℝ :=
  ∑ j : Fin (k - 1), dist (P.verts ⟨j.val, by have := P.k_pos; omega⟩)
    (P.verts ⟨j.val + 1, by have := P.k_pos; omega⟩)

/-- Every route's prefix of length `k` defines a `KPath` of length `stepTime σ (k - 1)`. -/
def Route.toKPath {s : V} (σ : Route V s) {k : ℕ} (hk : 0 < k) (hkn : k ≤ Fintype.card V) :
    KPath V s k where
  verts := ⟨fun i ↦ σ.order ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩, fun a b hab ↦
    Fin.ext (by simpa using congrArg Fin.val (σ.order.injective hab))⟩
  k_pos := hk
  start_eq := σ.start_eq

/-- The length of `σ.toKPath` equals `stepTime σ (k - 1)`. -/
theorem kPathLen_toKPath {s : V} (σ : Route V s) {k : ℕ} (hk : 0 < k)
    (hkn : k ≤ Fintype.card V) :
    kPathLen (σ.toKPath hk hkn) = stepTime σ ⟨k - 1, by omega⟩ := by
  unfold kPathLen stepTime Route.toKPath
  rfl

omit [PseudoMetricSpace V] in
/-- `KPath V s k` is nonempty whenever `0 < k ≤ |V|`. -/
theorem nonempty_kPath (s : V) {k : ℕ} (hk : 0 < k) (hkn : k ≤ Fintype.card V) :
    Nonempty (KPath V s k) :=
  let ⟨σ⟩ := nonempty_route s
  ⟨σ.toKPath hk hkn⟩

/-- The optimal $k$-TSP path length starting from `s`. -/
noncomputable def optKPath (s : V) (k : ℕ) : ℝ :=
  ⨅ P : KPath V s k, kPathLen P

/-- Every `0 < k ≤ |V|` admits a minimum-length `k`-path starting at `s`. -/
theorem exists_optKPath (s : V) {k : ℕ} (hk : 0 < k) (hkn : k ≤ Fintype.card V) :
    ∃ P : KPath V s k, kPathLen P = optKPath s k ∧
      ∀ P' : KPath V s k, kPathLen P ≤ kPathLen P' := by
  have : Nonempty (KPath V s k) := nonempty_kPath s hk hkn
  obtain ⟨P, hP⟩ := Finite.exists_min (kPathLen (s := s) (k := k))
  refine ⟨P, ?_, hP⟩
  exact le_antisymm (le_ciInf hP) (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) P)

/-- Optimal `k`-path length is at most the `k`-th step time of every route. -/
theorem optKPath_le_stepTime {s : V} (σ : Route V s) {k : ℕ} (hk : 0 < k)
    (hkn : k ≤ Fintype.card V) :
    optKPath s k ≤ stepTime σ ⟨k - 1, by omega⟩ := by
  obtain ⟨P, hP, hmin⟩ := exists_optKPath s hk hkn
  rw [← hP, ← kPathLen_toKPath σ hk hkn]
  exact hmin _

end GoodKTrees

/-- A **good $k$-tree** is a tree `T` on a set `S` of `k` vertices including `s` whose total edge
weight is at most `optKPath s k` (`main.tex:643-645`). -/
structure GoodKTree (V : Type*) [Fintype V] [PseudoMetricSpace V] (s : V) (k : ℕ) where
  /-- The vertex set of the tree. -/
  verts : Finset V
  /-- The tree graph structure on `verts`. -/
  tree : SimpleGraph verts
  /-- The origin belongs to the tree. -/
  start_mem : s ∈ verts
  /-- The tree has exactly `k` vertices. -/
  card_eq : verts.card = k
  /-- `tree` is a mathematical tree (connected and acyclic). -/
  isTree : tree.IsTree
  /-- Total edge weight is at most the optimal `k`-path length. -/
  weight_le : treeWeight tree ≤ optKPath s k

section GoodKTreeExistence

variable {V : Type*} [Fintype V] [PseudoMetricSpace V]

/-- Unconditional existence of a good $k$-tree for every `0 < k ≤ |V|`: an optimal `k`-path
itself forms a path tree of size `k` containing `s` with exact edge weight `optKPath s k`. -/
theorem exists_goodKTree (s : V) {k : ℕ} (hk : 0 < k) (hkn : k ≤ Fintype.card V) :
    Nonempty (GoodKTree V s k) := by
  classical
  obtain ⟨P, hP, _⟩ := exists_optKPath s hk hkn
  let S : Finset V := Finset.univ.image P.verts
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injective _ P.verts.injective, Finset.card_fin]
  have hsS : s ∈ S :=
    Finset.mem_image.mpr ⟨⟨0, hk⟩, Finset.mem_univ _, P.start_eq⟩
  let e : Fin k ≃ S :=
    Equiv.ofBijective (fun i ↦ ⟨P.verts i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun a b h ↦ P.verts.injective (congrArg Subtype.val h),
        fun ⟨v, hv⟩ ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
          exact ⟨i, rfl⟩⟩
  let T : SimpleGraph S := (SimpleGraph.pathGraph k).map e.toEmbedding
  have hT_iso : SimpleGraph.pathGraph k ≃g T := SimpleGraph.Iso.map e (SimpleGraph.pathGraph k)
  have hT_tree : T.IsTree := by
    have hpt : (SimpleGraph.pathGraph k).IsTree := SimpleGraph.isTree_pathGraph.mpr hk.ne'
    refine ⟨?_, ?_⟩
    · exact hT_iso.connected_iff.mp hpt.1
    · intro u c hc
      exact hpt.2 (c.map hT_iso.symm.toHom) (hc.map hT_iso.symm.injective)
  have hwt : treeWeight T = kPathLen P := by
    rw [treeWeight_eq]
    unfold kPathLen
    let f : Fin (k - 1) → Sym2 S := fun j ↦
      s(e ⟨j.val, by omega⟩, e ⟨j.val + 1, by omega⟩)
    have hmem : ∀ j : Fin (k - 1), f j ∈ T.edgeSet := by
      intro j
      change T.Adj (e ⟨j.val, by omega⟩) (e ⟨j.val + 1, by omega⟩)
      rw [SimpleGraph.map_adj]
      refine ⟨⟨j.val, by omega⟩, ⟨j.val + 1, by omega⟩, ?_, rfl, rfl⟩
      rw [SimpleGraph.pathGraph_adj]
      exact Or.inl rfl
    have hinj : Function.Injective f := by
      intro a b hab
      simp only [f, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hab
      rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.ext (by simpa using congrArg Fin.val (e.injective h1))
      · have ha := congrArg Fin.val (e.injective h1)
        have hb := congrArg Fin.val (e.injective h2)
        simp at ha hb
        omega
    have hsurj : ∀ x ∈ T.edgeSet, ∃ j : Fin (k - 1), f j = x := by
      intro x hx
      induction x using Sym2.ind with
      | _ u v =>
        change T.Adj u v at hx
        rw [SimpleGraph.map_adj] at hx
        obtain ⟨a, b, hab, rfl, rfl⟩ := hx
        rw [SimpleGraph.pathGraph_adj] at hab
        rcases hab with h | h
        · refine ⟨⟨a.val, by omega⟩, ?_⟩
          have hb : (⟨a.val + 1, by omega⟩ : Fin k) = b := Fin.ext (by dsimp; omega)
          change s(e a, e ⟨a.val + 1, by omega⟩) = s(e a, e b)
          rw [hb]
        · refine ⟨⟨b.val, by omega⟩, ?_⟩
          have ha : (⟨b.val + 1, by omega⟩ : Fin k) = a := Fin.ext (by dsimp; omega)
          change s(e b, e ⟨b.val + 1, by omega⟩) = s(e a, e b)
          rw [ha, Sym2.eq_swap]
    symm
    refine Finset.sum_nbij (fun j : Fin (k - 1) ↦ f j)
      (fun j _ ↦ Finset.mem_coe.mpr (SimpleGraph.mem_edgeFinset.mpr (hmem j)))
      (fun a _ b _ h ↦ hinj h)
      (fun x hx ↦ let ⟨j, hj⟩ := hsurj x (SimpleGraph.mem_edgeFinset.mp (Finset.mem_coe.mp hx));
        ⟨j, Finset.mem_univ _, hj⟩) ?_
    intro j _
    rfl
  exact ⟨⟨S, T, hsS, hcard, hT_tree, by rw [hwt, hP]⟩⟩

end GoodKTreeExistence

/-! ### Motivating examples from Section 1 (`main.tex:334-348`) -/

section Examples

/-- The 4-point line example from Figure 1 (`main.tex:336-338`): vertices `S, A, B, C` at
`0, -1 - ε, 1, 2` on `ℝ` with `0 < ε < 1/6`. Route `SABC` strictly beats `SBCA` in $L_2$-TSP
while `SBCA` strictly beats `SABC` in $L_1$-TSP. -/
theorem fourPointLine_l2_vs_l1_separation {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 6) :
    let l_SABC : Fin 4 → ℝ := ![0, 1 + ε, 3 + 2 * ε, 4 + 2 * ε]
    let l_SBCA : Fin 4 → ℝ := ![0, 1, 2, 5 + ε]
    (∑ i, (l_SABC i) ^ 2) < (∑ i, (l_SBCA i) ^ 2) ∧
      (∑ i, l_SBCA i) < (∑ i, l_SABC i) := by
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> nlinarith

end Examples

end Papers.arxiv_2107_10454
