module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Adam Buzzard, Nathan Shank,
"Vertex and Mixed $k$-Diameter Component Connectivity", arXiv:2111.04262 (v1),
https://arxiv.org/abs/2111.04262. Original paper copyright (c) 2021 Adam Buzzard, Nathan Shank,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2111_04262.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Abel
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Vertex, Edge, and Mixed $k$-Diameter Component Connectivity of Paths and Cycles

This module formalizes the path and cycle results of Adam Buzzard and Nathan Shank,
*Vertex and Mixed $k$-Diameter Component Connectivity* (`arXiv:2111.04262v1`): Section 3.1
(vertex deletion on path graphs $P_n$), Section 3.2 (vertex deletion on cycle graphs $C_n$),
Section 4.1 (mixed deletion on path graphs $P_n$), and Section 4.2 (mixed deletion on cycle graphs
$C_n$), together with the $k$-diameter component edge connectivity formulas $CE_k(P_n)$ and
$CE_k(C_n)$ proved directly under standard Lean axioms.

## Main declarations

* Path graph metric, disjoint $k$-paths, and vertex connectivity:
  `SimpleGraph.edist_pathGraph`, `SimpleGraph.dist_pathGraph`, `SimpleGraph.ediam_pathGraph`,
  `SimpleGraph.diam_pathGraph`, `SimpleGraph.hasVertexDisjointKPaths_pathGraph`,
  `SimpleGraph.pathGraphVertexCut`, `SimpleGraph.card_pathGraphVertexCut`,
  `SimpleGraph.isKDiameterVertexDisconnecting_pathGraphVertexCut`,
  `SimpleGraph.cvConnectivity_pathGraph`.
* Cycle graph metric, single-vertex deletion isomorphism, and vertex connectivity:
  `SimpleGraph.edist_cycleGraph`, `SimpleGraph.dist_cycleGraph`, `SimpleGraph.ediam_cycleGraph`,
  `SimpleGraph.diam_cycleGraph`, `SimpleGraph.cycleGraphInduceComplSingletonIso`,
  `SimpleGraph.cvConnectivity_cycleGraph`, `SimpleGraph.cvConnectivity_cycleGraph_of_lt`,
  `SimpleGraph.cvConnectivity_cycleGraph_of_le`.
* Path mixed-deletion component cardinality bound and edge connectivity of paths and cycles:
  `SimpleGraph.card_le_of_pathGraph_mixed_failureState`, `SimpleGraph.ceConnectivity_pathGraph`,
  `SimpleGraph.ceConnectivity_cycleGraph`, `SimpleGraph.ceConnectivity_cycleGraph_of_lt`,
  `SimpleGraph.ceConnectivity_cycleGraph_of_le`.
* Mixed $k$-diameter component connectivity of paths and cycles:
  `SimpleGraph.cmConnectivity_pathGraph`, `SimpleGraph.cmConnectivity_pathGraph_of_eq`,
  `SimpleGraph.cmConnectivity_pathGraph_of_lt`, `SimpleGraph.cmConnectivity_cycleGraph`,
  `SimpleGraph.cmConnectivity_cycleGraph_of_lt`, `SimpleGraph.cmConnectivity_cycleGraph_of_eq`,
  `SimpleGraph.cmConnectivity_cycleGraph_of_pos_of_lt`,
  `SimpleGraph.cmConnectivity_cycleGraph_of_le_of_lt`.
* Concrete non-degenerate intended-domain evaluations on $P_{10}$ and $C_{10}$:
  `SimpleGraph.pathGraph_ten_connectivity_two_one`,
  `SimpleGraph.cycleGraph_ten_connectivity_two_one`.

## Source correspondence

* Section 3.1, Path Graphs (`\label{vertexpath}`, lines 192–200):
  `SimpleGraph.edist_pathGraph`, `SimpleGraph.dist_pathGraph`, `SimpleGraph.ediam_pathGraph`,
  `SimpleGraph.diam_pathGraph`, `SimpleGraph.hasVertexDisjointKPaths_pathGraph`,
  `SimpleGraph.pathGraphVertexCut`, `SimpleGraph.card_pathGraphVertexCut`,
  `SimpleGraph.isKDiameterVertexDisconnecting_pathGraphVertexCut`,
  `SimpleGraph.cvConnectivity_pathGraph`.
* Section 3.2, Cycle Graphs (`\label{vertexcycle}`, lines 202–211):
  `SimpleGraph.edist_cycleGraph`, `SimpleGraph.dist_cycleGraph`, `SimpleGraph.ediam_cycleGraph`,
  `SimpleGraph.diam_cycleGraph`, `SimpleGraph.cycleGraphInduceComplSingletonIso`,
  `SimpleGraph.cvConnectivity_cycleGraph`, `SimpleGraph.cvConnectivity_cycleGraph_of_lt`,
  `SimpleGraph.cvConnectivity_cycleGraph_of_le`.
* Edge connectivity of paths and cycles (cited on line 378 from Buzzard and Shank 2018):
  `SimpleGraph.ceConnectivity_pathGraph`, `SimpleGraph.ceConnectivity_cycleGraph`,
  `SimpleGraph.ceConnectivity_cycleGraph_of_lt`, `SimpleGraph.ceConnectivity_cycleGraph_of_le`.
* Section 4.1, Path Graphs (`\label{mixedpaths}`, lines 355–396):
  `SimpleGraph.card_le_of_pathGraph_mixed_failureState`,
  `SimpleGraph.cmConnectivity_pathGraph`, `SimpleGraph.cmConnectivity_pathGraph_of_eq`,
  `SimpleGraph.cmConnectivity_pathGraph_of_lt`.
* Section 4.2, Cycle Graphs (`\label{mixedcycles}`, lines 400–417):
  `SimpleGraph.cmConnectivity_cycleGraph`, `SimpleGraph.cmConnectivity_cycleGraph_of_lt`,
  `SimpleGraph.cmConnectivity_cycleGraph_of_eq`,
  `SimpleGraph.cmConnectivity_cycleGraph_of_pos_of_lt`,
  `SimpleGraph.cmConnectivity_cycleGraph_of_le_of_lt`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2111_04262

open SimpleGraph

/-! ### 1. Path graph metric, disjoint $k$-paths, and vertex connectivity -/

section PathVertex

private def pathGraphWalkOfStep {n : ℕ} :
    ∀ (d : ℕ) (u v : Fin n), u.val + d = v.val → (pathGraph n).Walk u v
  | 0, u, v, huv =>
    have heq : u = v := Fin.ext (by omega)
    heq ▸ Walk.nil
  | d + 1, u, v, huv =>
    let u' : Fin n := ⟨u.val + 1, by omega⟩
    have hadj : (pathGraph n).Adj u u' := pathGraph_adj.mpr (Or.inl rfl)
    Walk.cons hadj (pathGraphWalkOfStep d u' v (by dsimp [u']; omega))

private lemma length_pathGraphWalkOfStep {n : ℕ} :
    ∀ (d : ℕ) (u v : Fin n) (huv : u.val + d = v.val),
      (pathGraphWalkOfStep d u v huv).length = d
  | 0, u, v, huv => by
    have heq : u = v := Fin.ext (by omega)
    subst heq
    rfl
  | d + 1, u, v, huv => by
    simp only [pathGraphWalkOfStep, Walk.length_cons]
    rw [length_pathGraphWalkOfStep d ⟨u.val + 1, by omega⟩ v]

private lemma mem_support_pathGraphWalkOfStep_bounds {n : ℕ} :
    ∀ (d : ℕ) (u v : Fin n) (huv : u.val + d = v.val) {z : Fin n},
      z ∈ (pathGraphWalkOfStep d u v huv).support → u.val ≤ z.val ∧ z.val ≤ v.val
  | 0, u, v, huv, z, hz => by
    have heq : u = v := Fin.ext (by omega)
    subst heq
    simp only [pathGraphWalkOfStep, Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact ⟨le_rfl, le_rfl⟩
  | d + 1, u, v, huv, z, hz => by
    simp only [pathGraphWalkOfStep, Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · omega
    · have hb := mem_support_pathGraphWalkOfStep_bounds d ⟨u.val + 1, by omega⟩ v
        (by dsimp; omega) hz'
      dsimp at hb
      omega

private lemma sub_le_walk_length_pathGraph {n : ℕ} {u v : Fin n}
    (w : (pathGraph n).Walk u v) :
    max u.val v.val - min u.val v.val ≤ w.length := by
  induction w with
  | nil => omega
  | @cons a b c hadj p ih =>
    rw [Walk.length_cons]
    have hstep := pathGraph_adj.mp hadj
    omega

/-- Exact extended shortest-path distance on `SimpleGraph.pathGraph n`: for any `u, v : Fin n`,
`(pathGraph n).edist u v = ↑(max u.val v.val - min u.val v.val)`. -/
@[simp]
theorem edist_pathGraph {n : ℕ} (u v : Fin n) :
    (pathGraph n).edist u v = (max u.val v.val - min u.val v.val : ℕ) := by
  refine le_antisymm ?_ (le_iInf fun w ↦ Nat.cast_le.mpr (sub_le_walk_length_pathGraph w))
  rcases le_total u.val v.val with huv | hvu
  · let w := pathGraphWalkOfStep (v.val - u.val) u v (by omega)
    have hw : w.length = max u.val v.val - min u.val v.val := by
      rw [length_pathGraphWalkOfStep]; omega
    exact (edist_le w).trans_eq (by rw [hw])
  · let w := (pathGraphWalkOfStep (u.val - v.val) v u (by omega)).reverse
    have hw : w.length = max u.val v.val - min u.val v.val := by
      rw [Walk.length_reverse, length_pathGraphWalkOfStep]; omega
    exact (edist_le w).trans_eq (by rw [hw])

/-- Exact `ℕ`-valued shortest-path distance on `SimpleGraph.pathGraph n`: for any `u, v : Fin n`,
`(pathGraph n).dist u v = max u.val v.val - min u.val v.val`. -/
@[simp]
theorem dist_pathGraph {n : ℕ} (u v : Fin n) :
    (pathGraph n).dist u v = max u.val v.val - min u.val v.val := by
  rw [dist, edist_pathGraph, ENat.toNat_natCast]

/-- Exact extended diameter of `SimpleGraph.pathGraph n`: equals `↑(n - 1)` for every `n : ℕ`. -/
@[simp]
theorem ediam_pathGraph (n : ℕ) : (pathGraph n).ediam = (n - 1 : ℕ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ediam_eq_zero_of_subsingleton
  · refine le_antisymm (ediam_le_of_edist_le fun u v ↦ ?_) ?_
    · rw [edist_pathGraph, Nat.cast_le]
      omega
    · calc
        ((n - 1 : ℕ) : ℕ∞) = (pathGraph n).edist ⟨0, hn⟩ ⟨n - 1, by omega⟩ := by
          rw [edist_pathGraph]; simp
        _ ≤ (pathGraph n).ediam := edist_le_ediam

/-- Exact `ℕ`-valued diameter of `SimpleGraph.pathGraph n`: equals `n - 1` for every `n : ℕ`. -/
@[simp]
theorem diam_pathGraph (n : ℕ) : (pathGraph n).diam = n - 1 := by
  have hed : ((pathGraph n).diam : ℕ∞) = (n - 1 : ℕ) := by
    rw [(pathGraph n).natCast_diam_eq_ediam_iff.mpr
      (by rw [ediam_pathGraph]; exact ENat.natCast_ne_top _), ediam_pathGraph]
  exact Nat.cast_injective hed

/-- The path graph `SimpleGraph.pathGraph n` contains `n / (k + 1)` pairwise vertex-disjoint
$k$-paths for all `n, k : ℕ`. -/
theorem hasVertexDisjointKPaths_pathGraph (n k : ℕ) :
    HasVertexDisjointKPaths (pathGraph n) k (n / (k + 1)) := by
  let m := n / (k + 1)
  have hbound : ∀ i : Fin m, i.val * (k + 1) + k < n := fun i ↦ by
    have h1 : (i.val + 1) * (k + 1) ≤ m * (k + 1) :=
      Nat.mul_le_mul_right (k + 1) (Nat.succ_le_of_lt i.isLt)
    have h2 : m * (k + 1) ≤ n := Nat.div_mul_le_self n (k + 1)
    have h3 : (i.val + 1) * (k + 1) = i.val * (k + 1) + (k + 1) := Nat.succ_mul i.val (k + 1)
    omega
  let u : Fin m → Fin n := fun i ↦ ⟨i.val * (k + 1), by have := hbound i; omega⟩
  let v : Fin m → Fin n := fun i ↦ ⟨i.val * (k + 1) + k, hbound i⟩
  let p : ∀ i : Fin m, (pathGraph n).Walk (u i) (v i) :=
    fun i ↦ pathGraphWalkOfStep k (u i) (v i) rfl
  refine ⟨u, v, p, fun i ↦ ?_, fun i j hij z hzi hzj ↦ ?_⟩
  · rw [isKPath_iff_length_and_edist]
    refine ⟨length_pathGraphWalkOfStep k (u i) (v i) rfl, ?_⟩
    rw [edist_pathGraph]
    congr 1
    dsimp [u, v]
    omega
  · have hbi := mem_support_pathGraphWalkOfStep_bounds k (u i) (v i) rfl hzi
    have hbj := mem_support_pathGraphWalkOfStep_bounds k (u j) (v j) rfl hzj
    dsimp [u, v] at hbi hbj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hle : (i.val + 1) * (k + 1) ≤ j.val * (k + 1) :=
        Nat.mul_le_mul_right (k + 1) (Nat.succ_le_of_lt hlt)
      have hmul : (i.val + 1) * (k + 1) = i.val * (k + 1) + (k + 1) := Nat.succ_mul _ _
      omega
    · have hle : (j.val + 1) * (k + 1) ≤ i.val * (k + 1) :=
        Nat.mul_le_mul_right (k + 1) (Nat.succ_le_of_lt hgt)
      have hmul : (j.val + 1) * (k + 1) = j.val * (k + 1) + (k + 1) := Nat.succ_mul _ _
      omega

/-- Explicit minimum $k$-diameter vertex disconnecting set of `SimpleGraph.pathGraph n`, consisting
of all vertices `i : Fin n` whose `1`-indexed position `i.val + 1` is a multiple of `k + 1`. -/
@[expose]
def pathGraphVertexCut (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ (k + 1) ∣ (i.val + 1)

/-- Definitional unfolding of `SimpleGraph.pathGraphVertexCut`. -/
theorem pathGraphVertexCut_def (n k : ℕ) :
    pathGraphVertexCut n k = Finset.univ.filter fun i : Fin n ↦ (k + 1) ∣ (i.val + 1) := rfl

/-- Membership in `SimpleGraph.pathGraphVertexCut n k`: `i` belongs to the cut if and only if
`(k + 1) ∣ (i.val + 1)`. -/
@[simp, grind =]
theorem mem_pathGraphVertexCut {n k : ℕ} {i : Fin n} :
    i ∈ pathGraphVertexCut n k ↔ (k + 1) ∣ (i.val + 1) := by
  simp [pathGraphVertexCut]

private lemma dvd_add_one_iff_mod_eq {m k : ℕ} :
    (k + 1) ∣ (m + 1) ↔ m % (k + 1) = k := by
  have hdiv := Nat.div_add_mod m (k + 1)
  have hmod : m % (k + 1) < k + 1 := Nat.mod_lt m (Nat.succ_pos k)
  constructor
  · rintro ⟨q, hq⟩
    have hrem : (m + 1) % (k + 1) = 0 := by rw [hq, Nat.mul_mod_right]
    have hstep : m + 1 = (k + 1) * (m / (k + 1)) + (m % (k + 1) + 1) := by omega
    by_contra hne
    have hlt : m % (k + 1) + 1 < k + 1 := by omega
    rw [hstep, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt] at hrem
    omega
  · intro hrem
    refine ⟨m / (k + 1) + 1, ?_⟩
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- The vertex cut `SimpleGraph.pathGraphVertexCut n k` has cardinality `n / (k + 1)`. -/
@[simp]
theorem card_pathGraphVertexCut (n k : ℕ) :
    (pathGraphVertexCut n k).card = n / (k + 1) := by
  have hcard : (Finset.univ : Finset (Fin (n / (k + 1)))).card = n / (k + 1) := by simp
  rw [← hcard]
  symm
  refine Finset.card_bij
    (fun (j : Fin (n / (k + 1))) _ ↦
      (⟨(j.val + 1) * (k + 1) - 1, by
        have h1 : (j.val + 1) * (k + 1) ≤ (n / (k + 1)) * (k + 1) :=
          Nat.mul_le_mul_right (k + 1) (Nat.succ_le_of_lt j.isLt)
        have h2 : (n / (k + 1)) * (k + 1) ≤ n := Nat.div_mul_le_self n (k + 1)
        have hpos : 0 < (j.val + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        omega⟩ : Fin n))
    (fun j _ ↦ ?_) (fun j₁ _ j₂ _ heq ↦ ?_) (fun i hi ↦ ?_)
  · rw [mem_pathGraphVertexCut]
    have hpos : 0 < (j.val + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    dsimp
    rw [Nat.sub_add_cancel hpos]
    exact ⟨j.val + 1, Nat.mul_comm _ _⟩
  · have hv := congrArg Fin.val heq
    dsimp at hv
    have hp₁ : 0 < (j₁.val + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hp₂ : 0 < (j₂.val + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hm : (j₁.val + 1) * (k + 1) = (j₂.val + 1) * (k + 1) := by omega
    exact Fin.ext (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_right (by omega) hm))
  · rw [mem_pathGraphVertexCut] at hi
    obtain ⟨m, hm⟩ := hi
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · omega
      · exact hpos
    have hm_le : m ≤ n / (k + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < k + 1)]
      have hcomm : m * (k + 1) = (k + 1) * m := Nat.mul_comm _ _
      omega
    refine ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
    dsimp
    have hmul : (m - 1 + 1) * (k + 1) = i.val + 1 := by
      rw [Nat.sub_add_cancel hm_pos, Nat.mul_comm, ← hm]
    omega

/-- Deleting `SimpleGraph.pathGraphVertexCut n k` from `SimpleGraph.pathGraph n` yields a
$k$-diameter component vertex disconnecting set for all `n, k : ℕ`. -/
theorem isKDiameterVertexDisconnecting_pathGraphVertexCut (n k : ℕ) :
    IsKDiameterVertexDisconnecting (pathGraph n) k (pathGraphVertexCut n k) := by
  rw [isKDiameterVertexDisconnecting_iff_failureState]
  refine isKDiameterFailureState_of_component_card_le fun c ↦ ?_
  let H := (pathGraph n).induce {x : Fin n | x ∉ pathGraphVertexCut n k}
  have hmod : ∀ u : {x : Fin n | x ∉ pathGraphVertexCut n k}, u.1.val % (k + 1) < k := by
    intro u
    have hnot : ¬ (k + 1) ∣ (u.1.val + 1) := by simpa [mem_pathGraphVertexCut] using u.2
    rw [dvd_add_one_iff_mod_eq] at hnot
    have hlt : u.1.val % (k + 1) < k + 1 := Nat.mod_lt _ (Nat.succ_pos k)
    omega
  have hdiv_adj : ∀ {u v : {x : Fin n | x ∉ pathGraphVertexCut n k}},
      H.Adj u v → u.1.val / (k + 1) = v.1.val / (k + 1) := by
    intro u v hadj
    rw [induce_adj, pathGraph_adj] at hadj
    rcases hadj with huv | hvu
    · have hu_eq := (Nat.div_add_mod u.1.val (k + 1)).symm
      have hu_lt := hmod u
      have hv_eq : v.1.val = (k + 1) * (u.1.val / (k + 1)) + (u.1.val % (k + 1) + 1) := by omega
      rw [hv_eq, Nat.mul_add_div (by omega : 0 < k + 1),
        Nat.div_eq_of_lt (by omega : u.1.val % (k + 1) + 1 < k + 1), add_zero]
    · have hv_eq := (Nat.div_add_mod v.1.val (k + 1)).symm
      have hv_lt := hmod v
      have hu_eq : u.1.val = (k + 1) * (v.1.val / (k + 1)) + (v.1.val % (k + 1) + 1) := by omega
      rw [hu_eq, Nat.mul_add_div (by omega : 0 < k + 1),
        Nat.div_eq_of_lt (by omega : v.1.val % (k + 1) + 1 < k + 1), add_zero]
  have hdiv_reach : ∀ {u v : {x : Fin n | x ∉ pathGraphVertexCut n k}},
      H.Reachable u v → u.1.val / (k + 1) = v.1.val / (k + 1) := by
    intro u v hr
    obtain ⟨w⟩ := hr
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (hdiv_adj hadj).trans ih
  let f : c.supp → Fin k := fun x ↦ ⟨x.1.1.val % (k + 1), hmod x.1⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    have hrem : x.1.1.val % (k + 1) = y.1.1.val % (k + 1) := congrArg Fin.val hxy
    have hquot : x.1.1.val / (k + 1) = y.1.1.val / (k + 1) :=
      hdiv_reach (c.reachable_of_mem_supp x.2 y.2)
    have hval : x.1.1.val = y.1.1.val := by
      rw [← Nat.div_add_mod x.1.1.val (k + 1), ← Nat.div_add_mod y.1.1.val (k + 1), hquot, hrem]
    exact Subtype.ext (Subtype.ext (Fin.ext hval))
  cases nonempty_fintype c.supp
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_le_of_injective f hinj).trans_eq (Fintype.card_fin k)

/-- For all `n, k : ℕ`, the $k$-diameter component vertex connectivity of the path graph
`SimpleGraph.pathGraph n` equals `n / (k + 1)`. -/
@[simp]
theorem cvConnectivity_pathGraph (n k : ℕ) :
    cvConnectivity (pathGraph n) k = n / (k + 1) := by
  refine le_antisymm ?_ (hasVertexDisjointKPaths_pathGraph n k).le_cvConnectivity
  rw [← card_pathGraphVertexCut n k]
  exact cvConnectivity_le_card (pathGraphVertexCut n k)
    (isKDiameterVertexDisconnecting_pathGraphVertexCut n k)

end PathVertex

/-! ### 2. Cycle graph metric, single-vertex deletion isomorphism, and vertex connectivity -/

section CycleVertex

private lemma cycleStep_bound {n : ℕ} [NeZero n] (x : Fin n) :
    min (x + 1).val (-(x + 1)).val ≤ min x.val (-x).val + 1 ∧
      min x.val (-x).val ≤ min (x + 1).val (-(x + 1)).val + 1 := by
  have hn : 0 < n := NeZero.pos n
  by_cases hn1 : n = 1
  · subst hn1
    simp [Subsingleton.elim x 0]
  · have h2 : 1 < n := by omega
    have hneg : ∀ y : Fin n, (-y).val = if y.val = 0 then 0 else n - y.val := fun y ↦ by
      rw [Fin.val_neg]
      split_ifs with h1 h0 h0
      · rfl
      · exact (h0 (by simp [h1])).elim
      · exact (h1 (Fin.ext h0)).elim
      · rfl
    have hadd : (x + 1).val = if x.val + 1 < n then x.val + 1 else 0 := by
      rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt h2]
      by_cases h : x.val + 1 < n
      · simp [h, Nat.mod_eq_of_lt h]
      · have hlast : x.val + 1 = n := by omega
        simp [hlast]
    rw [hneg x, hneg (x + 1), hadd]
    by_cases h : x.val + 1 < n
    · have hne : x.val + 1 ≠ 0 := by omega
      simp only [h, hne, ↓reduceIte]
      by_cases hx0 : x.val = 0 <;> simp only [hx0, ↓reduceIte] <;> omega
    · have hx0 : x.val ≠ 0 := by omega
      simp only [h, hx0, ↓reduceIte]
      omega

private lemma min_sub_le_walk_length_cycleGraph {n : ℕ} {i j : Fin n}
    (w : (cycleGraph n).Walk i j) :
    min (j - i).val (i - j).val ≤ w.length := by
  have : NeZero n := i.neZero
  induction w with
  | nil => simp
  | @cons a b c hadj w' ih =>
    rw [Walk.length_cons]
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · have h := (cycleStep_bound (c - (a + 1))).1
      have hsub : c - (a + 1) + 1 = c - a := by abel
      have hneg1 : -(c - a) = a - c := by abel
      have hneg2 : -(c - (a + 1)) = a + 1 - c := by abel
      rw [hsub, hneg1, hneg2] at h
      exact h.trans (Nat.add_le_add_right ih 1)
    · have h := (cycleStep_bound (c - (b + 1))).2
      have hsub : c - (b + 1) + 1 = c - b := by abel
      have hneg1 : -(c - b) = b - c := by abel
      have hneg2 : -(c - (b + 1)) = b + 1 - c := by abel
      rw [hsub, hneg1, hneg2] at h
      exact h.trans (Nat.add_le_add_right ih 1)

private lemma exists_walk_cycleGraph_add_nat {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ∀ (d : ℕ) (i : Fin n), ∃ w : (cycleGraph n).Walk i (i + Fin.ofNat n d), w.length = d
  | 0, i => ⟨Walk.nil.copy rfl (by ext; simp), by simp⟩
  | d + 1, i => by
    obtain ⟨w', hw'⟩ := exists_walk_cycleGraph_add_nat hn d (i + 1)
    have hadj : (cycleGraph n).Adj i (i + 1) := TauCeti.cycleGraph_adj_add_one hn i
    have hEq : i + 1 + Fin.ofNat n d = i + Fin.ofNat n (d + 1) := by
      rw [add_assoc]
      congr 1
      ext
      simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n),
        Nat.add_mod_mod, Nat.add_comm 1 d]
    exact ⟨(Walk.cons hadj w').copy rfl hEq, by simp [hw']⟩

/-- Exact extended shortest-path distance in `SimpleGraph.cycleGraph n`: for any `i, j : Fin n`,
`(cycleGraph n).edist i j = ↑(min (j - i).val (i - j).val)`. -/
@[simp]
theorem edist_cycleGraph {n : ℕ} (i j : Fin n) :
    (cycleGraph n).edist i j = (min (j - i).val (i - j).val : ℕ) := by
  refine le_antisymm ?_ (le_iInf fun w ↦ Nat.cast_le.mpr (min_sub_le_walk_length_cycleGraph w))
  match n with
  | 0 => exact i.elim0
  | 1 => obtain rfl := Subsingleton.elim i j; simp
  | 2 =>
    rw [cycleGraph_two_eq_top]
    rcases eq_or_ne i j with rfl | hne
    · simp
    · rw [edist_top_of_ne hne]
      fin_cases i <;> fin_cases j <;> simp_all
  | m + 3 =>
    have hn : 3 ≤ m + 3 := by omega
    have h1 : (cycleGraph (m + 3)).edist i j ≤ (j - i).val := by
      obtain ⟨w, hw⟩ := exists_walk_cycleGraph_add_nat hn (j - i).val i
      have hEq : i + Fin.ofNat (m + 3) (j - i).val = j := by
        have hfin : Fin.ofNat (m + 3) (j - i).val = j - i := by ext; simp
        rw [hfin, add_sub_cancel]
      exact (edist_le (w.copy rfl hEq)).trans_eq (by simp [hw])
    have h2 : (cycleGraph (m + 3)).edist i j ≤ (i - j).val := by
      obtain ⟨w, hw⟩ := exists_walk_cycleGraph_add_nat hn (i - j).val j
      have hEq : j + Fin.ofNat (m + 3) (i - j).val = i := by
        have hfin : Fin.ofNat (m + 3) (i - j).val = i - j := by ext; simp
        rw [hfin, add_sub_cancel]
      exact (edist_le (w.copy rfl hEq).reverse).trans_eq (by simp [hw])
    exact le_min h1 h2

/-- Exact `ℕ`-valued shortest-path distance in `SimpleGraph.cycleGraph n`: for any `i, j : Fin n`,
`(cycleGraph n).dist i j = min (j - i).val (i - j).val`. -/
@[simp]
theorem dist_cycleGraph {n : ℕ} (i j : Fin n) :
    (cycleGraph n).dist i j = min (j - i).val (i - j).val := by
  rw [dist, edist_cycleGraph, ENat.toNat_natCast]

/-- Exact extended diameter of `SimpleGraph.cycleGraph n`: equals `↑(n / 2)` for every `n : ℕ`. -/
@[simp]
theorem ediam_cycleGraph (n : ℕ) : (cycleGraph n).ediam = (n / 2 : ℕ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ediam_eq_zero_of_subsingleton
  · have : NeZero n := ⟨hn.ne'⟩
    refine le_antisymm (ediam_le_of_edist_le fun i j ↦ ?_) ?_
    · rw [edist_cycleGraph, Nat.cast_le]
      rcases eq_or_ne i j with rfl | hne
      · simp
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := Fin.coe_sub_iff_le.mpr hlt.le
          have h2 := Fin.coe_sub_iff_lt.mpr hlt
          omega
        · have h1 := Fin.coe_sub_iff_le.mpr hgt.le
          have h2 := Fin.coe_sub_iff_lt.mpr hgt
          omega
    · let u : Fin n := ⟨0, hn⟩
      let v : Fin n := ⟨n / 2, by omega⟩
      calc
        ((n / 2 : ℕ) : ℕ∞) = (cycleGraph n).edist u v := by
          rw [edist_cycleGraph]
          congr 1
          have hv : (v - u).val = n / 2 := by
            have hvu : v - u = v := sub_zero v
            rw [hvu]
          rw [hv]
          have hneg : u - v = -v := zero_sub v
          rw [hneg, Fin.val_neg]
          split_ifs with hv0
          · have hv_val : v.val = 0 := congrArg Fin.val hv0
            dsimp [v] at hv_val
            omega
          · dsimp [v]; omega
        _ ≤ (cycleGraph n).ediam := edist_le_ediam

/-- Exact `ℕ`-valued diameter of `SimpleGraph.cycleGraph n`: equals `n / 2` for every `n : ℕ`. -/
@[simp]
theorem diam_cycleGraph (n : ℕ) : (cycleGraph n).diam = n / 2 := by
  have hed : ((cycleGraph n).diam : ℕ∞) = (n / 2 : ℕ) := by
    rw [(cycleGraph n).natCast_diam_eq_ediam_iff.mpr
      (by rw [ediam_cycleGraph]; exact ENat.natCast_ne_top _), ediam_cycleGraph]
  exact Nat.cast_injective hed

/-- Deleting any single vertex `v : Fin n` from `SimpleGraph.cycleGraph n` produces an induced
subgraph isomorphic to `SimpleGraph.pathGraph (n - 1)`, numbering the remaining vertices in cyclic
order `v + 1, v + 2, …, v + (n - 1)`. -/
@[expose]
def cycleGraphInduceComplSingletonIso {n : ℕ} (v : Fin n) :
    (cycleGraph n).induce {x : Fin n | x ≠ v} ≃g pathGraph (n - 1) where
  toFun x :=
    ⟨(x.1 - v).val - 1, by
      have : NeZero n := v.neZero
      have hne : x.1 - v ≠ 0 := sub_ne_zero.mpr x.2
      have hpos : 0 < (x.1 - v).val := Fin.pos_iff_ne_zero.mpr hne
      have hlt : (x.1 - v).val < n := (x.1 - v).isLt
      omega⟩
  invFun i :=
    ⟨v + ⟨i.val + 1, by omega⟩, by
      have : NeZero n := v.neZero
      intro heq
      have h0 : (⟨i.val + 1, by omega⟩ : Fin n) = 0 := by
        have hv0 : v + ⟨i.val + 1, by omega⟩ = v + 0 := by rw [add_zero]; exact heq
        exact add_left_cancel hv0
      have hv : i.val + 1 = 0 := congrArg Fin.val h0
      omega⟩
  left_inv x := by
    have : NeZero n := v.neZero
    ext
    dsimp
    have hne : x.1 - v ≠ 0 := sub_ne_zero.mpr x.2
    have hpos : 0 < (x.1 - v).val := Fin.pos_iff_ne_zero.mpr hne
    have hstep : (⟨(x.1 - v).val - 1 + 1, by omega⟩ : Fin n) = x.1 - v := by
      ext; dsimp; omega
    rw [hstep, add_sub_cancel]
  right_inv i := by
    have : NeZero n := v.neZero
    ext
    dsimp
    rw [add_sub_cancel_left]
    dsimp
  map_rel_iff' {x y} := by
    have : NeZero n := v.neZero
    simp only [Equiv.coe_fn_mk, pathGraph_adj, induce_adj]
    have step_to_adj : ∀ {a b : {z : Fin n | z ≠ v}},
        ((a.1 - v).val - 1) + 1 = (b.1 - v).val - 1 → (cycleGraph n).Adj a.1 b.1 := by
      intro a b hab
      have ha_pos : 0 < (a.1 - v).val := Fin.pos_iff_ne_zero.mpr (sub_ne_zero.mpr a.2)
      have hb_pos : 0 < (b.1 - v).val := Fin.pos_iff_ne_zero.mpr (sub_ne_zero.mpr b.2)
      have hn : 3 ≤ n := by have := (b.1 - v).isLt; omega
      have hba_sub : b.1 - v = (a.1 - v) + 1 := by
        ext
        rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_eq_of_lt (by omega : (a.1 - v).val + 1 < n)]
        omega
      have hdiff : b.1 - a.1 = 1 := by
        calc
          b.1 - a.1 = (b.1 - v) - (a.1 - v) := by abel
          _ = ((a.1 - v) + 1) - (a.1 - v) := by rw [hba_sub]
          _ = 1 := add_sub_cancel_left _ _
      have hsum : b.1 = a.1 + 1 := by rw [← hdiff]; abel
      exact hsum ▸ TauCeti.cycleGraph_adj_add_one hn a.1
    have adj_to_step : ∀ {a b : {z : Fin n | z ≠ v}},
        b.1 = a.1 + 1 → ((a.1 - v).val - 1) + 1 = (b.1 - v).val - 1 := by
      intro a b hb
      have hn2 : 2 ≤ n := by
        by_contra hlt
        have hn1 : n = 1 := by have := v.pos; omega
        subst hn1
        exact a.2 (Subsingleton.elim a.1 v)
      have ha_pos : 0 < (a.1 - v).val := Fin.pos_iff_ne_zero.mpr (sub_ne_zero.mpr a.2)
      have hb_pos : 0 < (b.1 - v).val := Fin.pos_iff_ne_zero.mpr (sub_ne_zero.mpr b.2)
      have hb_sub : b.1 - v = (a.1 - v) + 1 := by rw [hb]; abel
      have hval := congrArg Fin.val hb_sub
      rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)] at hval
      by_cases hlt : (a.1 - v).val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have hlast : (a.1 - v).val + 1 = n := by have := (a.1 - v).isLt; omega
        rw [hlast, Nat.mod_self] at hval; omega
    constructor
    · rintro (hxy | hyx)
      · exact step_to_adj hxy
      · exact (step_to_adj hyx).symm
    · intro hadj
      have hn2 : 2 ≤ n := by
        by_contra hlt
        have hn1 : n = 1 := by have := v.pos; omega
        subst hn1
        exact x.2 (Subsingleton.elim x.1 v)
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with hy | hx
      · exact Or.inl (adj_to_step hy)
      · exact Or.inr (adj_to_step hx)

/-- Forward coordinate formula for `SimpleGraph.cycleGraphInduceComplSingletonIso`. -/
@[simp, grind =]
theorem cycleGraphInduceComplSingletonIso_apply_val {n : ℕ} (v : Fin n)
    (x : {x : Fin n | x ≠ v}) :
    (cycleGraphInduceComplSingletonIso v x).val = (x.1 - v).val - 1 := by
  simp only [cycleGraphInduceComplSingletonIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk]

/-- Inverse coordinate formula for `SimpleGraph.cycleGraphInduceComplSingletonIso`. -/
@[simp, grind =]
theorem cycleGraphInduceComplSingletonIso_symm_apply_val {n : ℕ} (v : Fin n) (i : Fin (n - 1)) :
    ((cycleGraphInduceComplSingletonIso v).symm i).1 = v + ⟨i.val + 1, by omega⟩ := by
  simp only [cycleGraphInduceComplSingletonIso, RelIso.coe_fn_symm_mk, Equiv.coe_fn_symm_mk]

private lemma isKDiameterFailureState_cycleGraph_iff {n k : ℕ} :
    IsKDiameterFailureState (cycleGraph n) k ↔ n = 0 ∨ n / 2 < k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [true_or, iff_true, isKDiameterFailureState_iff]
    exact fun c ↦ c.nonempty_supp.elim fun x ↦ x.elim0
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.succ_ne_zero, false_or]
    rw [Connected.isKDiameterFailureState_iff_diam_lt (connected_cycleGraph_add_one (n := m)),
      diam_cycleGraph]

/-- For all `n, k : ℕ`, the $k$-diameter component vertex connectivity of `SimpleGraph.cycleGraph n`
equals `0` if `n / 2 < k` and `(n + k) / (k + 1)` if `k ≤ n / 2`. -/
theorem cvConnectivity_cycleGraph (n k : ℕ) :
    cvConnectivity (cycleGraph n) k = if n / 2 < k then 0 else (n + k) / (k + 1) := by
  split_ifs with hlt
  · exact cvConnectivity_eq_zero_iff.mpr (isKDiameterFailureState_cycleGraph_iff.mpr (Or.inr hlt))
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hk0 : k = 0 := by omega
      subst hk0
      simp only [Nat.add_zero, Nat.zero_div]
      exact cvConnectivity_eq_zero_iff.mpr (isKDiameterFailureState_cycleGraph_iff.mpr (Or.inl rfl))
    · have hnotfail : ¬ IsKDiameterFailureState (cycleGraph n) k := by
        rw [isKDiameterFailureState_cycleGraph_iff]
        omega
      have hiso : ∀ v : Fin n,
          Nonempty ((cycleGraph n).induce ({v}ᶜ : Set (Fin n)) ≃g pathGraph (n - 1)) :=
        fun v ↦ ⟨cycleGraphInduceComplSingletonIso v⟩
      rw [cvConnectivity_eq_add_one_of_forall_induce_iso hnotfail hiso, cvConnectivity_pathGraph]
      have hsum : (n - 1) + (k + 1) = n + k := by omega
      rw [← hsum, Nat.add_div_right _ (Nat.succ_pos k)]

/-- When `n / 2 < k`, `SimpleGraph.cycleGraph n` is already in a $k$-diameter failure state, so its
$k$-diameter component vertex connectivity is `0`. -/
theorem cvConnectivity_cycleGraph_of_lt {n k : ℕ} (h : n / 2 < k) :
    cvConnectivity (cycleGraph n) k = 0 := by
  rw [cvConnectivity_cycleGraph]
  simp only [h, ↓reduceIte]

/-- When `k ≤ n / 2`, the $k$-diameter component vertex connectivity of `SimpleGraph.cycleGraph n`
equals `(n + k) / (k + 1)`. -/
theorem cvConnectivity_cycleGraph_of_le {n k : ℕ} (h : k ≤ n / 2) :
    cvConnectivity (cycleGraph n) k = (n + k) / (k + 1) := by
  rw [cvConnectivity_cycleGraph]
  simp only [not_lt.mpr h, ↓reduceIte]

end CycleVertex

/-! ### 3. Mixed deletion cardinality bound and edge connectivity of paths and cycles -/

section EdgeAndMixedBounds

/-- If deleting a finite vertex set `V'` and a finite set `E'` of unordered vertex pairs of the
remaining induced subgraph renders `SimpleGraph.pathGraph n` into a $k$-diameter failure state, then
`n ≤ (V'.card + E'.card + 1) * k + V'.card`. -/
theorem card_le_of_pathGraph_mixed_failureState {n k : ℕ} (V' : Finset (Fin n))
    (E' : Finset (Sym2 {x : Fin n // x ∉ V'}))
    (hfail : IsKDiameterFailureState (((pathGraph n).induce {x : Fin n | x ∉ V'}).deleteEdges
      (E' : Set (Sym2 {x : Fin n // x ∉ V'}))) k) :
    n ≤ (V'.card + E'.card + 1) * k + V'.card := by
  classical
  let U := {x : Fin n // x ∉ V'}
  let G₀ : SimpleGraph U := (pathGraph n).induce {x : Fin n | x ∉ V'}
  let G' : SimpleGraph U := G₀.deleteEdges (E' : Set (Sym2 U))
  cases nonempty_fintype G'.ConnectedComponent
  have hfail' : IsKDiameterFailureState G' k := hfail
  let φ : G' →g pathGraph n :=
    (Embedding.induce (G := pathGraph n) {x : Fin n | x ∉ V'}).toHom.comp
      (Hom.ofLE (G₀.deleteEdges_le (E' : Set (Sym2 U))))
  -- Step 1: Every connected component `c` of `G'` has at most `k` vertices.
  have hcomp_card : ∀ c : G'.ConnectedComponent, c.supp.toFinset.card ≤ k := by
    intro c
    have hne : c.supp.toFinset.Nonempty := by
      obtain ⟨x, hx⟩ := c.nonempty_supp
      exact ⟨x, Set.mem_toFinset.mpr hx⟩
    let umin : U := c.supp.toFinset.min' hne
    let umax : U := c.supp.toFinset.max' hne
    have hmin_mem : umin ∈ c.supp := Set.mem_toFinset.mp (Finset.min'_mem _ hne)
    have hmax_mem : umax ∈ c.supp := Set.mem_toFinset.mp (Finset.max'_mem _ hne)
    have hreach : G'.Reachable umin umax := c.reachable_of_mem_supp hmin_mem hmax_mem
    have hdist_lt : G'.dist umin umax < k :=
      isKDiameterFailureState_iff_forall_dist_lt.mp hfail' umin umax hreach
    have hdist_le : (pathGraph n).dist umin.1 umax.1 ≤ G'.dist umin umax := φ.dist_le hreach
    have hle_minmax : umin.1.val ≤ umax.1.val := Finset.min'_le _ umax (Finset.max'_mem _ hne)
    rw [dist_pathGraph, max_eq_right hle_minmax, min_eq_left hle_minmax] at hdist_le
    let emb : U ↪ ℕ := ⟨fun x ↦ x.1.val, fun x y hxy ↦ Subtype.ext (Fin.ext hxy)⟩
    have hsub : c.supp.toFinset.map emb ⊆ Finset.Icc umin.1.val umax.1.val := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
      rw [Finset.mem_Icc]
      exact ⟨Finset.min'_le _ x hx, Finset.le_max' _ x hx⟩
    have hcard_le := (Finset.card_map emb).symm.trans_le (Finset.card_le_card hsub)
    rw [Nat.card_Icc] at hcard_le
    omega
  -- Step 2: Inject `G'.ConnectedComponent` into `Unit ⊕ V' ⊕ E'` via component minima.
  let minVert : G'.ConnectedComponent → U := fun c ↦
    c.supp.toFinset.min' (let ⟨x, hx⟩ := c.nonempty_supp; ⟨x, Set.mem_toFinset.mpr hx⟩)
  have hmin_supp : ∀ c : G'.ConnectedComponent, minVert c ∈ c.supp :=
    fun c ↦ Set.mem_toFinset.mp (Finset.min'_mem _ _)
  have hmin_le : ∀ (c : G'.ConnectedComponent) (y : U), y ∈ c.supp → (minVert c).1.val ≤ y.1.val :=
    fun c y hy ↦ Finset.min'_le _ y (Set.mem_toFinset.mpr hy)
  have hmin_inj : Function.Injective minVert := by
    intro c₁ c₂ heq
    have h1 : G'.connectedComponentMk (minVert c₁) = c₁ :=
      (c₁.mem_supp_iff (minVert c₁)).mp (hmin_supp c₁)
    have h2 : G'.connectedComponentMk (minVert c₂) = c₂ :=
      (c₂.mem_supp_iff (minVert c₂)).mp (hmin_supp c₂)
    rw [← h1, ← h2, heq]
  have hdel_mem : ∀ (c : G'.ConnectedComponent) (h0 : (minVert c).1.val ≠ 0)
      (hp : (⟨(minVert c).1.val - 1, by omega⟩ : Fin n) ∉ V'),
      s((⟨⟨(minVert c).1.val - 1, by omega⟩, hp⟩ : U), minVert c) ∈ E' := by
    intro c h0 hp
    by_contra hnotE
    let uprev : U := ⟨⟨(minVert c).1.val - 1, by omega⟩, hp⟩
    have hadj₀ : G₀.Adj uprev (minVert c) :=
      pathGraph_adj.mpr (Or.inl (by dsimp [uprev]; omega))
    have hadj' : G'.Adj uprev (minVert c) :=
      deleteEdges_adj.mpr ⟨hadj₀, by simpa using hnotE⟩
    have hmem : uprev ∈ c.supp :=
      c.mem_supp_of_adj_mem_supp (hmin_supp c) hadj'.symm
    have hle := hmin_le c uprev hmem
    dsimp [uprev] at hle
    omega
  let ψ : G'.ConnectedComponent → Unit ⊕ {x // x ∈ V'} ⊕ {e // e ∈ E'} := fun c ↦
    if h0 : (minVert c).1.val = 0 then
      Sum.inl ()
    else if hp : (⟨(minVert c).1.val - 1, by omega⟩ : Fin n) ∈ V' then
      Sum.inr (Sum.inl ⟨⟨(minVert c).1.val - 1, by omega⟩, hp⟩)
    else
      Sum.inr (Sum.inr ⟨s(⟨⟨(minVert c).1.val - 1, by omega⟩, hp⟩, minVert c), hdel_mem c h0 hp⟩)
  have hψ_inj : Function.Injective ψ := by
    intro c₁ c₂ heq
    dsimp only [ψ] at heq
    by_cases h0₁ : (minVert c₁).1.val = 0 <;> by_cases h0₂ : (minVert c₂).1.val = 0
    · exact hmin_inj (Subtype.ext (Fin.ext (by omega)))
    · simp only [h0₁, h0₂, ↓reduceDIte] at heq
      split at heq <;> nomatch heq
    · simp only [h0₁, h0₂, ↓reduceDIte] at heq
      split at heq <;> nomatch heq
    · simp only [h0₁, h0₂, ↓reduceDIte] at heq
      by_cases hp₁ : (⟨(minVert c₁).1.val - 1, by omega⟩ : Fin n) ∈ V' <;>
        by_cases hp₂ : (⟨(minVert c₂).1.val - 1, by omega⟩ : Fin n) ∈ V'
      · simp only [hp₁, hp₂, ↓reduceDIte] at heq
        have hv : (minVert c₁).1.val - 1 = (minVert c₂).1.val - 1 :=
          congrArg (fun z : {x : Fin n // x ∈ V'} ↦ z.1.val) (Sum.inl.inj (Sum.inr.inj heq))
        exact hmin_inj (Subtype.ext (Fin.ext (by omega)))
      · simp only [hp₁, hp₂, ↓reduceDIte] at heq
        nomatch heq
      · simp only [hp₁, hp₂, ↓reduceDIte] at heq
        nomatch heq
      · simp only [hp₁, hp₂, ↓reduceDIte] at heq
        have hsym :
            s((⟨⟨(minVert c₁).1.val - 1, by omega⟩, hp₁⟩ : U), minVert c₁) =
              s((⟨⟨(minVert c₂).1.val - 1, by omega⟩, hp₂⟩ : U), minVert c₂) :=
          congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj heq))
        rcases Sym2.eq_iff.mp hsym with ⟨_, hm⟩ | ⟨hl, hr⟩
        · exact hmin_inj hm
        · have hlv : (minVert c₁).1.val - 1 = (minVert c₂).1.val :=
            congrArg (fun z : U ↦ z.1.val) hl
          have hrv : (minVert c₁).1.val = (minVert c₂).1.val - 1 :=
            congrArg (fun z : U ↦ z.1.val) hr
          omega
  have hcc_le : Fintype.card G'.ConnectedComponent ≤ V'.card + E'.card + 1 := by
    calc
      Fintype.card G'.ConnectedComponent
        ≤ Fintype.card (Unit ⊕ {x // x ∈ V'} ⊕ {e // e ∈ E'}) :=
          Fintype.card_le_of_injective ψ hψ_inj
      _ = 1 + (V'.card + E'.card) := by
          rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit,
            Fintype.card_coe, Fintype.card_coe]
      _ = V'.card + E'.card + 1 := by omega
  -- Step 3: Partition `U` into its connected components and sum component cardinalities.
  have hpart : (Finset.univ : Finset U) =
      Finset.univ.biUnion (fun c : G'.ConnectedComponent ↦ c.supp.toFinset) := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_biUnion, Set.mem_toFinset, true_and, true_iff]
    exact ⟨G'.connectedComponentMk u, ConnectedComponent.connectedComponentMk_mem⟩
  have hdisj : ∀ c₁ ∈ (Finset.univ : Finset G'.ConnectedComponent),
      ∀ c₂ ∈ (Finset.univ : Finset G'.ConnectedComponent),
        c₁ ≠ c₂ → Disjoint c₁.supp.toFinset c₂.supp.toFinset := by
    intro c₁ _ c₂ _ hne
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    have hc₁ := (c₁.mem_supp_iff u).mp (Set.mem_toFinset.mp hu₁)
    have hc₂ := (c₂.mem_supp_iff u).mp (Set.mem_toFinset.mp hu₂)
    exact hne (hc₁.symm.trans hc₂)
  have hU_card : Fintype.card U + V'.card = n := by
    have hcompl : Fintype.card U = (Finset.univ \ V').card := by
      rw [Fintype.card_of_subtype (Finset.univ \ V') (by simp)]
    rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hV_le : V'.card ≤ n := (Finset.card_le_univ V').trans_eq (Fintype.card_fin n)
    omega
  have hU_le : Fintype.card U ≤ (V'.card + E'.card + 1) * k := by
    calc
      Fintype.card U = (Finset.univ : Finset U).card := (Finset.card_univ).symm
      _ = ∑ c : G'.ConnectedComponent, c.supp.toFinset.card := by
          rw [hpart, Finset.card_biUnion hdisj]
      _ ≤ ∑ _c : G'.ConnectedComponent, k := Finset.sum_le_sum fun c _ ↦ hcomp_card c
      _ = Fintype.card G'.ConnectedComponent * k := by simp
      _ ≤ (V'.card + E'.card + 1) * k := Nat.mul_le_mul_right k hcc_le
  omega

/-- Helper constructing an explicit mixed vertex/edge cut on `SimpleGraph.pathGraph n` when
`0 < k` and `p * (k + 1) ≤ n`: deleting the `p` vertices `(j + 1) * (k + 1) - 1` (`j < p`) leaves
`((pathGraph n).induce {x | x ∉ V'}).ceConnectivity k ≤ (n - p * (k + 1) - 1) / k`. -/
private lemma exists_finset_card_eq_and_ceConnectivity_induce_le {n k p : ℕ} (hk : 0 < k)
    (hp_mul : p * (k + 1) ≤ n) :
    ∃ V' : Finset (Fin n),
      V'.card = p ∧
        ceConnectivity ((pathGraph n).induce {x : Fin n | x ∉ V'}) k ≤
          (n - p * (k + 1) - 1) / k := by
  classical
  let cutFn : Fin p → Fin n := fun j ↦
    ⟨(j.val + 1) * (k + 1) - 1, by
      have h1 : (j.val + 1) * (k + 1) ≤ p * (k + 1) :=
        Nat.mul_le_mul_right (k + 1) (Nat.succ_le_of_lt j.isLt)
      have hpos : 0 < (j.val + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      omega⟩
  have hcutFn_inj : Function.Injective cutFn := by
    intro j₁ j₂ heq
    have hv := congrArg Fin.val heq
    dsimp [cutFn] at hv
    have hp₁ : 0 < (j₁.val + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hp₂ : 0 < (j₂.val + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hm : (j₁.val + 1) * (k + 1) = (j₂.val + 1) * (k + 1) := by omega
    exact Fin.ext (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_right (by omega) hm))
  let V' : Finset (Fin n) := Finset.univ.image cutFn
  have hV'_card : V'.card = p := by
    rw [Finset.card_image_of_injective _ hcutFn_inj, Finset.card_univ, Fintype.card_fin]
  have hmem_V' : ∀ x : Fin n, x ∈ V' ↔ x.val % (k + 1) = k ∧ x.val / (k + 1) < p := by
    intro x
    simp only [V', Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff, cutFn]
    constructor
    · rintro ⟨j, hj⟩
      have hrewrite : (j.val + 1) * (k + 1) - 1 = (k + 1) * j.val + k := by
        rw [Nat.succ_mul, Nat.mul_comm]
        omega
      rw [← hj, hrewrite, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_self k),
        Nat.mul_add_div (by omega : 0 < k + 1), Nat.div_eq_of_lt (Nat.lt_succ_self k), add_zero]
      exact ⟨rfl, j.isLt⟩
    · rintro ⟨hrem, hquot⟩
      refine ⟨⟨x.val / (k + 1), hquot⟩, ?_⟩
      dsimp
      have hdiv := Nat.div_add_mod x.val (k + 1)
      have hpos : 0 < (x.val / (k + 1) + 1) * (k + 1) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      have hmul : (x.val / (k + 1) + 1) * (k + 1) = (k + 1) * (x.val / (k + 1)) + (k + 1) := by
        rw [Nat.succ_mul, Nat.mul_comm]
      omega
  let U := {x : Fin n // x ∉ V'}
  let m := n - p * (k + 1)
  let q := (m - 1) / k
  have hnotV'_of_ge : ∀ x : Fin n, p * (k + 1) ≤ x.val → x ∉ V' := by
    intro x hx hmem
    have hq := ((hmem_V' x).mp hmem).2
    have hge : p ≤ x.val / (k + 1) :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr hx
    omega
  have hq_bound : ∀ i : Fin q, p * (k + 1) + (i.val + 1) * k < n := by
    intro i
    have h1 : (i.val + 1) * k ≤ q * k := Nat.mul_le_mul_right k (Nat.succ_le_of_lt i.isLt)
    have h2 : q * k ≤ m - 1 := Nat.div_mul_le_self (m - 1) k
    have hm_pos : 0 < m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      have hq0 : q = 0 := by dsimp [q]; rw [hm_eq]; simp
      exact Fin.elim0 (hq0 ▸ i)
    dsimp [m] at h2 hm_pos
    omega
  let edgeOf : Fin q → Sym2 U := fun i ↦
    let a : Fin n := ⟨p * (k + 1) + (i.val + 1) * k - 1, by
      have hpos : 0 < (i.val + 1) * k := Nat.mul_pos (Nat.succ_pos _) hk
      have := hq_bound i
      omega⟩
    let b : Fin n := ⟨p * (k + 1) + (i.val + 1) * k, hq_bound i⟩
    have ha : a ∉ V' := hnotV'_of_ge a (by
      have hpos : 0 < (i.val + 1) * k := Nat.mul_pos (Nat.succ_pos _) hk
      dsimp [a]; omega)
    have hb : b ∉ V' := hnotV'_of_ge b (by dsimp [b]; omega)
    s(⟨a, ha⟩, ⟨b, hb⟩)
  let E' : Finset (Sym2 U) := Finset.univ.image edgeOf
  have hE'_card : E'.card ≤ q :=
    Finset.card_image_le.trans_eq (by simp)
  let G₀ : SimpleGraph U := (pathGraph n).induce {x : Fin n | x ∉ V'}
  let G' : SimpleGraph U := G₀.deleteEdges (E' : Set (Sym2 U))
  have hfail : IsKDiameterFailureState G' k := by
    refine isKDiameterFailureState_of_component_card_le fun c ↦ ?_
    let blockId : U → ℕ := fun u ↦
      if u.1.val < p * (k + 1) then u.1.val / (k + 1)
      else p + (u.1.val - p * (k + 1)) / k
    have hmod_lt : ∀ u : U, u.1.val < p * (k + 1) → u.1.val % (k + 1) < k := by
      intro u hlt
      have hq_lt : u.1.val / (k + 1) < p :=
        (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mpr hlt
      have hnot : u.1 ∉ V' := u.2
      rw [hmem_V'] at hnot
      have hlt_succ : u.1.val % (k + 1) < k + 1 := Nat.mod_lt _ (Nat.succ_pos k)
      omega
    let localIdx : U → Fin k := fun u ↦
      if hlt : u.1.val < p * (k + 1) then ⟨u.1.val % (k + 1), hmod_lt u hlt⟩
      else ⟨(u.1.val - p * (k + 1)) % k, Nat.mod_lt _ hk⟩
    have hstep_block : ∀ {u v : U}, G'.Adj u v → u.1.val + 1 = v.1.val →
        blockId u = blockId v := by
      intro u v hadj huv
      rcases deleteEdges_adj.mp hadj with ⟨_, hnotE⟩
      dsimp only [blockId]
      by_cases hu : u.1.val < p * (k + 1)
      · have hrem_u : u.1.val % (k + 1) < k := hmod_lt u hu
        have hv_lt : v.1.val < p * (k + 1) := by
          by_contra hv_ge
          rcases Nat.eq_zero_or_pos p with rfl | hp_pos
          · simp at hu
          · have heq_b : v.1.val = p * (k + 1) := by omega
            have hu_eq : u.1.val = (p - 1) * (k + 1) + k := by
              have hpmul : p * (k + 1) = (p - 1 + 1) * (k + 1) := by congr 1; omega
              rw [Nat.succ_mul] at hpmul
              omega
            rw [hu_eq, Nat.mul_comm, Nat.mul_add_mod,
              Nat.mod_eq_of_lt (Nat.lt_succ_self k)] at hrem_u
            exact (lt_irrefl k hrem_u).elim
        simp only [hu, hv_lt, ↓reduceIte]
        have hu_div := (Nat.div_add_mod u.1.val (k + 1)).symm
        have hv_eq : v.1.val = (k + 1) * (u.1.val / (k + 1)) + (u.1.val % (k + 1) + 1) := by omega
        rw [hv_eq, Nat.mul_add_div (Nat.succ_pos k),
          Nat.div_eq_of_lt (by omega : u.1.val % (k + 1) + 1 < k + 1)]
        omega
      · have hv : ¬ v.1.val < p * (k + 1) := by omega
        simp only [hu, hv, ↓reduceIte]
        congr 1
        let su := u.1.val - p * (k + 1)
        have hsv : v.1.val - p * (k + 1) = su + 1 := by dsimp [su]; omega
        rw [hsv]
        by_cases hrem : su % k + 1 < k
        · have hsu := (Nat.div_add_mod su k).symm
          have hsu1 : su + 1 = k * (su / k) + (su % k + 1) := by omega
          rw [hsu1, Nat.mul_add_div hk, Nat.div_eq_of_lt hrem, add_zero]
        · exfalso
          have hrem_eq : su % k + 1 = k := by have := Nat.mod_lt su hk; omega
          have hsu := (Nat.div_add_mod su k).symm
          let idx := su / k
          have hsu1 : su + 1 = (idx + 1) * k := by
            dsimp [idx]; rw [Nat.succ_mul, Nat.mul_comm]; omega
          have hidx_lt : idx < q := by
            dsimp [q]
            rw [Nat.lt_div_iff_mul_lt hk]
            have hv_lt_n : v.1.val < n := v.1.isLt
            have hv_m : su + 1 ≤ m - 1 := by dsimp [m, su]; omega
            have hmul_idx : idx * k + k = (idx + 1) * k := (Nat.succ_mul idx k).symm
            omega
          have hmemE : s(u, v) ∈ E' := by
            refine Finset.mem_image.mpr ⟨⟨idx, hidx_lt⟩, Finset.mem_univ _, ?_⟩
            dsimp [edgeOf]
            congr 1
            · ext; dsimp; dsimp [su] at hsu1; omega
            · ext; dsimp; dsimp [su] at hsu1; omega
          exact hnotE hmemE
    have hblock_adj : ∀ {u v : U}, G'.Adj u v → blockId u = blockId v := by
      intro u v hadj
      rcases pathGraph_adj.mp (deleteEdges_adj.mp hadj).1 with huv | hvu
      · exact hstep_block hadj huv
      · exact (hstep_block hadj.symm hvu).symm
    have hblock_reach : ∀ {u v : U}, G'.Reachable u v → blockId u = blockId v := by
      intro u v hr
      obtain ⟨w⟩ := hr
      induction w with
      | nil => rfl
      | cons hadj _ ih => exact (hblock_adj hadj).trans ih
    let f : c.supp → Fin k := fun x ↦ localIdx x.1
    have hinj : Function.Injective f := by
      intro x y hxy
      have hloc : (localIdx x.1).val = (localIdx y.1).val := congrArg Fin.val hxy
      have hblk : blockId x.1 = blockId y.1 := hblock_reach (c.reachable_of_mem_supp x.2 y.2)
      dsimp only [blockId, localIdx] at hblk hloc
      by_cases hx : x.1.1.val < p * (k + 1)
      · have hy : y.1.1.val < p * (k + 1) := by
          by_contra hy
          simp only [hx, hy, ↓reduceIte] at hblk
          have hqx : x.1.1.val / (k + 1) < p :=
            (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mpr hx
          exact absurd (hblk ▸ Nat.le_add_right p _) (not_le_of_gt hqx)
        simp only [hx, hy, ↓reduceDIte, ↓reduceIte] at hblk hloc
        have hval : x.1.1.val = y.1.1.val := by
          rw [← Nat.div_add_mod x.1.1.val (k + 1), ← Nat.div_add_mod y.1.1.val (k + 1), hblk, hloc]
        exact Subtype.ext (Subtype.ext (Fin.ext hval))
      · have hy : ¬ y.1.1.val < p * (k + 1) := by
          intro hy
          simp only [hx, hy, ↓reduceIte] at hblk
          have hqy : y.1.1.val / (k + 1) < p :=
            (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mpr hy
          exact absurd (hblk.symm ▸ Nat.le_add_right p _) (not_le_of_gt hqy)
        simp only [hx, hy, ↓reduceDIte, ↓reduceIte] at hblk hloc
        have hquot : (x.1.1.val - p * (k + 1)) / k = (y.1.1.val - p * (k + 1)) / k := by omega
        have hsub_eq : x.1.1.val - p * (k + 1) = y.1.1.val - p * (k + 1) := by
          rw [← Nat.div_add_mod (x.1.1.val - p * (k + 1)) k,
            ← Nat.div_add_mod (y.1.1.val - p * (k + 1)) k, hquot, hloc]
        exact Subtype.ext (Subtype.ext (Fin.ext (by omega)))
    cases nonempty_fintype c.supp
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_le_of_injective f hinj).trans_eq (Fintype.card_fin k)
  refine ⟨V', hV'_card, ?_⟩
  exact (ceConnectivity_le_card_of_deleteEdges_failureState (G := G₀) E' hfail).trans hE'_card

/-- For positive `k` and `p ≤ cvConnectivity (pathGraph n) k`, the mixed $k$-diameter component
connectivity of `SimpleGraph.pathGraph n` equals `0` if `p = n / (k + 1)` and
`(n - p * (k + 1) - 1) / k` otherwise. -/
theorem cmConnectivity_pathGraph {n k p : ℕ} (hk : 0 < k)
    (hp : p ≤ cvConnectivity (pathGraph n) k) :
    cmConnectivity (pathGraph n) k p =
      if p = n / (k + 1) then 0 else (n - p * (k + 1) - 1) / k := by
  have hp_div : p ≤ n / (k + 1) := by rwa [cvConnectivity_pathGraph] at hp
  split_ifs with heq
  · rw [heq, ← cvConnectivity_pathGraph n k]
    exact cmConnectivity_cvConnectivity (pathGraph n) k
  · have hlt : p < n / (k + 1) := lt_of_le_of_ne hp_div heq
    have hp_mul : p * (k + 1) ≤ n :=
      (Nat.mul_le_mul_right (k + 1) hp_div).trans (Nat.div_mul_le_self n (k + 1))
    refine le_antisymm ?_ ?_
    · obtain ⟨V', hV'card, hce⟩ := exists_finset_card_eq_and_ceConnectivity_induce_le hk hp_mul
      exact (cmConnectivity_le_ceConnectivity_induce_of_card_eq
        (G := pathGraph n) hV'card).trans hce
    · obtain ⟨V', hV'card, hopt⟩ :=
        exists_isOptimalPSet_of_le_cvConnectivity (pathGraph n) k hp
      rw [hopt]
      let H := (pathGraph n).induce {x : Fin n | x ∉ V'}
      obtain ⟨E', hE'card, hE'⟩ :=
        exists_isKDiameterEdgeDisconnecting_card_eq_ceConnectivity H hk
      rw [← hE'card]
      rw [isKDiameterEdgeDisconnecting_iff_failureState] at hE'
      have hcard_le := card_le_of_pathGraph_mixed_failureState V' E' hE'.2
      rw [hV'card] at hcard_le
      have hp1_le : (p + 1) * (k + 1) ≤ n :=
        (Nat.mul_le_mul_right (k + 1) (Nat.succ_le_of_lt hlt)).trans
          (Nat.div_mul_le_self n (k + 1))
      have hlt_mul : n - p * (k + 1) - 1 < (E'.card + 1) * k := by
        have h1 : (p + 1) * (k + 1) = p * (k + 1) + (k + 1) := Nat.succ_mul _ _
        have h2 : (p + E'.card + 1) * k + p = p * (k + 1) + (E'.card + 1) * k := by
          have hp_add : p + E'.card + 1 = p + (E'.card + 1) := by omega
          rw [hp_add, Nat.add_mul, Nat.mul_add, Nat.mul_one]
          omega
        omega
      have hdiv_lt : (n - p * (k + 1) - 1) / k < E'.card + 1 :=
        (Nat.div_lt_iff_lt_mul hk).mpr hlt_mul
      omega

/-- When `p = n / (k + 1)`, the mixed $k$-diameter component connectivity of
`SimpleGraph.pathGraph n` equals `0`. -/
theorem cmConnectivity_pathGraph_of_eq {n k p : ℕ} (hp : p = n / (k + 1)) :
    cmConnectivity (pathGraph n) k p = 0 := by
  rw [hp, ← cvConnectivity_pathGraph n k]
  exact cmConnectivity_cvConnectivity (pathGraph n) k

/-- For positive `k` and `p < n / (k + 1)`, the mixed $k$-diameter component connectivity of
`SimpleGraph.pathGraph n` equals `(n - p * (k + 1) - 1) / k`. -/
theorem cmConnectivity_pathGraph_of_lt {n k p : ℕ} (hk : 0 < k) (hp : p < n / (k + 1)) :
    cmConnectivity (pathGraph n) k p = (n - p * (k + 1) - 1) / k := by
  have hp_le : p ≤ cvConnectivity (pathGraph n) k := by
    rw [cvConnectivity_pathGraph]; exact hp.le
  rw [cmConnectivity_pathGraph hk hp_le]
  simp only [hp.ne, ↓reduceIte]

/-- For positive `k`, the $k$-diameter component edge connectivity of `SimpleGraph.pathGraph n`
equals `(n - 1) / k`. -/
@[simp]
theorem ceConnectivity_pathGraph {n k : ℕ} (hk : 0 < k) :
    ceConnectivity (pathGraph n) k = (n - 1) / k := by
  rw [← cmConnectivity_zero (pathGraph n) k,
    cmConnectivity_pathGraph hk (Nat.zero_le _)]
  simp only [Nat.zero_mul, Nat.sub_zero]
  split_ifs with h0
  · symm
    apply Nat.div_eq_of_lt
    have hn : n < k + 1 := (Nat.div_eq_zero_iff.mp h0.symm).resolve_left (Nat.succ_ne_zero k)
    omega
  · rfl

/-- Deleting the edge `s(v, v + 1)` from `SimpleGraph.cycleGraph n` (`3 ≤ n`) yields a spanning
subgraph isomorphic to `SimpleGraph.pathGraph n`. -/
private def cycleGraphDeleteEdgeIso {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v : Fin n) :
    pathGraph n ≃g (cycleGraph n).deleteEdges ({s(v, v + 1)} : Set (Sym2 (Fin n))) where
  toEquiv := Equiv.addLeft (v + 1)
  map_rel_iff' {i j} := by
    have hn2 : 1 < n := by omega
    simp only [Equiv.coe_addLeft, deleteEdges_adj, Set.mem_singleton_iff, pathGraph_adj]
    have fwd_aux : ∀ {a b : Fin n}, v + 1 + b = (v + 1 + a) + 1 →
        s(v + 1 + a, v + 1 + b) ≠ s(v, v + 1) → a.val + 1 = b.val := by
      intro a b hb hne
      have hb_eq : b = a + 1 := add_left_cancel (a := v + 1) (by rw [← add_assoc]; exact hb)
      have hval := congrArg Fin.val hb_eq
      rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt hn2] at hval
      by_cases hlt : a.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · exfalso
        have hlast : a.val + 1 = n := by have := a.isLt; omega
        rw [hlast, Nat.mod_self] at hval
        have hb0 : b = 0 := Fin.ext hval
        have ha1 : (1 : Fin n) + a = 0 := by
          ext
          rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt hn2, Nat.add_comm, hlast,
            Nat.mod_self, Fin.val_zero]
        have ha_v : v + 1 + a = v := by rw [add_assoc, ha1, add_zero]
        have hb_v : v + 1 + b = v + 1 := by rw [hb0, add_zero]
        exact hne (by rw [ha_v, hb_v])
    constructor
    · rintro ⟨hadj, hne⟩
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with hj | hi
      · exact Or.inl (fwd_aux hj hne)
      · exact Or.inr (fwd_aux hi (fun heq ↦ hne (Sym2.eq_swap.trans heq)))
    · intro hstep
      have step_aux : ∀ {a b : Fin n}, a.val + 1 = b.val →
          (cycleGraph n).Adj (v + 1 + a) (v + 1 + b) ∧
            s(v + 1 + a, v + 1 + b) ≠ s(v, v + 1) := by
        intro a b hab
        have hb_eq : b = a + 1 := by
          ext
          rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt hn2, hab, Nat.mod_eq_of_lt b.isLt]
        have hsum : v + 1 + b = (v + 1 + a) + 1 := by rw [hb_eq]; abel
        refine ⟨hsum ▸ TauCeti.cycleGraph_adj_add_one hn (v + 1 + a), fun hsym ↦ ?_⟩
        rw [hsum] at hsym
        rcases Sym2.eq_iff.mp hsym with ⟨hl, _⟩ | ⟨hl, hr⟩
        · have h1a : (1 : Fin n) + a = 0 := by
            have hv0 : v + ((1 : Fin n) + a) = v + 0 := by
              rw [← add_assoc, hl, add_zero]
            exact add_left_cancel hv0
          have hv := congrArg Fin.val h1a
          rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt hn2, Nat.add_comm, hab,
            Nat.mod_eq_of_lt b.isLt, Fin.val_zero] at hv
          omega
        · have ha0 : a = 0 := by
            have hv0 : (v + 1) + a = (v + 1) + 0 := by simpa using hl
            exact add_left_cancel hv0
          rw [ha0, add_zero] at hr
          have h2 : (1 : Fin n) + 1 = 0 := by
            have hv0 : v + ((1 : Fin n) + 1) = v + 0 := by
              rw [← add_assoc, hr, add_zero]
            exact add_left_cancel hv0
          have hv := congrArg Fin.val h2
          rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt hn2,
            Nat.mod_eq_of_lt (by omega : 2 < n), Fin.val_zero] at hv
          omega
      rcases hstep with hij | hji
      · exact step_aux hij
      · obtain ⟨hadj, hne⟩ := step_aux hji
        exact ⟨hadj.symm, fun heq ↦ hne (Sym2.eq_swap.trans heq)⟩

/-- For `2 ≤ k`, the $k$-diameter component edge connectivity of `SimpleGraph.cycleGraph n` equals
`0` if `n / 2 < k` and `(n - 1) / k + 1` if `k ≤ n / 2`. -/
theorem ceConnectivity_cycleGraph {n k : ℕ} (hk : 2 ≤ k) :
    ceConnectivity (cycleGraph n) k = if n / 2 < k then 0 else (n - 1) / k + 1 := by
  classical
  have hk_pos : 0 < k := by omega
  split_ifs with hlt
  · exact ceConnectivity_eq_zero_of_isKDiameterFailureState
      (isKDiameterFailureState_cycleGraph_iff.mpr (Or.inr hlt))
  · have hn4 : 4 ≤ n := by omega
    have hn3 : 3 ≤ n := by omega
    have : NeZero n := ⟨by omega⟩
    refine le_antisymm ?_ ?_
    · let v₀ : Fin n := ⟨0, by omega⟩
      let e₀ : Sym2 (Fin n) := s(v₀, v₀ + 1)
      let H := (cycleGraph n).deleteEdges ({e₀} : Set (Sym2 (Fin n)))
      have hH_ce : ceConnectivity H k = (n - 1) / k := by
        rw [← Iso.ceConnectivity_eq (cycleGraphDeleteEdgeIso hn3 v₀) k,
          ceConnectivity_pathGraph hk_pos]
      obtain ⟨E₁, hE₁card, hE₁⟩ :=
        exists_isKDiameterEdgeDisconnecting_card_eq_ceConnectivity H hk_pos
      rw [isKDiameterEdgeDisconnecting_iff_failureState] at hE₁
      have hdel_eq : H.deleteEdges (E₁ : Set (Sym2 (Fin n))) =
          (cycleGraph n).deleteEdges (↑(insert e₀ E₁) : Set (Sym2 (Fin n))) := by
        rw [deleteEdges_deleteEdges, Finset.coe_insert, Set.insert_eq, Set.union_comm]
      have hfail : IsKDiameterFailureState ((cycleGraph n).deleteEdges
          (↑(insert e₀ E₁) : Set (Sym2 (Fin n)))) k :=
        hdel_eq ▸ hE₁.2
      calc
        ceConnectivity (cycleGraph n) k
          ≤ (insert e₀ E₁).card :=
            ceConnectivity_le_card_of_deleteEdges_failureState (G := cycleGraph n) _ hfail
        _ ≤ E₁.card + 1 := Finset.card_insert_le e₀ E₁
        _ = (n - 1) / k + 1 := by rw [hE₁card, hH_ce]
    · obtain ⟨E', hE'card, hE'⟩ :=
        exists_isKDiameterEdgeDisconnecting_card_eq_ceConnectivity (cycleGraph n) hk_pos
      rw [isKDiameterEdgeDisconnecting_iff_failureState] at hE'
      have hne : E'.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        rintro rfl
        rw [Finset.coe_empty, deleteEdges_empty] at hE'
        have hf := isKDiameterFailureState_cycleGraph_iff.mp hE'.2
        omega
      obtain ⟨e, he⟩ := hne
      have he_mem : e ∈ (cycleGraph n).edgeSet := hE'.1 he
      have hex_v : ∃ v : Fin n, e = s(v, v + 1) := by
        revert he_mem
        refine Sym2.ind (fun a b hab ↦ ?_) e
        rw [mem_edgeSet] at hab
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hab with hb | ha
        · exact ⟨a, by rw [hb]⟩
        · exact ⟨b, by rw [ha, Sym2.eq_swap]⟩
      obtain ⟨v, rfl⟩ := hex_v
      let H := (cycleGraph n).deleteEdges ({s(v, v + 1)} : Set (Sym2 (Fin n)))
      have hdel_eq : H.deleteEdges (↑(E'.erase s(v, v + 1)) : Set (Sym2 (Fin n))) =
          (cycleGraph n).deleteEdges (E' : Set (Sym2 (Fin n))) := by
        rw [deleteEdges_deleteEdges, ← Set.insert_eq, ← Finset.coe_insert,
          Finset.insert_erase he]
      have hfail_H :
          IsKDiameterFailureState (H.deleteEdges
            (↑(E'.erase s(v, v + 1)) : Set (Sym2 (Fin n)))) k :=
        hdel_eq.symm ▸ hE'.2
      have hle_H : (n - 1) / k ≤ (E'.erase s(v, v + 1)).card := by
        rw [← ceConnectivity_pathGraph hk_pos,
          Iso.ceConnectivity_eq (cycleGraphDeleteEdgeIso hn3 v) k]
        exact ceConnectivity_le_card_of_deleteEdges_failureState (G := H) _ hfail_H
      have herase : (E'.erase s(v, v + 1)).card + 1 = E'.card := Finset.card_erase_add_one he
      omega

/-- When `n / 2 < k`, the $k$-diameter component edge connectivity of `SimpleGraph.cycleGraph n` is
`0`. -/
theorem ceConnectivity_cycleGraph_of_lt {n k : ℕ} (h : n / 2 < k) :
    ceConnectivity (cycleGraph n) k = 0 :=
  ceConnectivity_eq_zero_of_isKDiameterFailureState
    (isKDiameterFailureState_cycleGraph_iff.mpr (Or.inr h))

/-- When `2 ≤ k` and `k ≤ n / 2`, the $k$-diameter component edge connectivity of
`SimpleGraph.cycleGraph n` equals `(n - 1) / k + 1`. -/
theorem ceConnectivity_cycleGraph_of_le {n k : ℕ} (hk : 2 ≤ k) (h : k ≤ n / 2) :
    ceConnectivity (cycleGraph n) k = (n - 1) / k + 1 := by
  rw [ceConnectivity_cycleGraph hk]
  simp only [not_lt.mpr h, ↓reduceIte]

end EdgeAndMixedBounds

/-! ### 4. Mixed $k$-diameter component connectivity of cycle graphs -/

section CycleMixed

/-- For `0 < k`, `0 < p`, and `p < (n + k) / (k + 1)`, the mixed $k$-diameter component connectivity
of `SimpleGraph.cycleGraph n` equals `(n - p * (k + 1) - 1) / k + 1`. -/
theorem cmConnectivity_cycleGraph_of_pos_of_lt {n k p : ℕ} (hk : 0 < k) (hpos : 0 < p)
    (hlt : p < (n + k) / (k + 1)) :
    cmConnectivity (cycleGraph n) k p = (n - p * (k + 1) - 1) / k + 1 := by
  have hn_pos : 0 < n := by
    have h2 : 2 ≤ (n + k) / (k + 1) := by omega
    have hmul : 2 * (k + 1) ≤ n + k :=
      (Nat.mul_le_mul_right (k + 1) h2).trans (Nat.div_mul_le_self (n + k) (k + 1))
    omega
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel hpos).symm
  have hiso : ∀ v : Fin n,
      Nonempty ((cycleGraph n).induce ({v}ᶜ : Set (Fin n)) ≃g pathGraph (n - 1)) :=
    fun v ↦ ⟨cycleGraphInduceComplSingletonIso v⟩
  have hdiv_eq : (n + k) / (k + 1) = (n - 1) / (k + 1) + 1 := by
    have hsum : (n - 1) + (k + 1) = n + k := by omega
    rw [← hsum, Nat.add_div_right _ (Nat.succ_pos k)]
  have hp_lt' : p - 1 < (n - 1) / (k + 1) := by omega
  rw [hp_eq, cmConnectivity_succ_of_forall_induce_iso hiso,
    cmConnectivity_pathGraph_of_lt hk hp_lt', ← hp_eq]
  have hp_mul_le : p * (k + 1) ≤ n - 1 := by
    have h1 : p * (k + 1) ≤ ((n - 1) / (k + 1)) * (k + 1) :=
      Nat.mul_le_mul_right (k + 1) (by omega : p ≤ (n - 1) / (k + 1))
    exact h1.trans (Nat.div_mul_le_self (n - 1) (k + 1))
  have hnum : (n - 1) - (p - 1) * (k + 1) - 1 = (n - p * (k + 1) - 1) + k := by
    have hmul : p * (k + 1) = (p - 1) * (k + 1) + (k + 1) := by
      conv_lhs => rw [hp_eq, Nat.succ_mul]
    omega
  rw [hnum, Nat.add_div_right _ hk]

/-- For `2 ≤ k` and `p ≤ (cycleGraph n).cvConnectivity k`, the mixed $k$-diameter component
connectivity of `SimpleGraph.cycleGraph n` equals `0` if `n / 2 < k` or `p = (n + k) / (k + 1)`,
and `(n - p * (k + 1) - 1) / k + 1` otherwise. -/
theorem cmConnectivity_cycleGraph {n k p : ℕ} (hk : 2 ≤ k)
    (hp : p ≤ cvConnectivity (cycleGraph n) k) :
    cmConnectivity (cycleGraph n) k p =
      if n / 2 < k then 0
      else if p = (n + k) / (k + 1) then 0
      else (n - p * (k + 1) - 1) / k + 1 := by
  split_ifs with hlt heq
  · have hp0 : p = 0 := by
      rw [cvConnectivity_cycleGraph_of_lt hlt] at hp
      omega
    rw [hp0, cmConnectivity_zero, ceConnectivity_cycleGraph_of_lt hlt]
  · rw [heq, ← cvConnectivity_cycleGraph_of_le (not_lt.mp hlt)]
    exact cmConnectivity_cvConnectivity (cycleGraph n) k
  · have hle : k ≤ n / 2 := not_lt.mp hlt
    have hp_le : p ≤ (n + k) / (k + 1) := by rwa [cvConnectivity_cycleGraph_of_le hle] at hp
    have hp_lt : p < (n + k) / (k + 1) := lt_of_le_of_ne hp_le heq
    rcases Nat.eq_zero_or_pos p with rfl | hpos
    · rw [cmConnectivity_zero, ceConnectivity_cycleGraph_of_le hk hle]
      simp
    · exact cmConnectivity_cycleGraph_of_pos_of_lt (by omega) hpos hp_lt

/-- When `n / 2 < k` and `p ≤ cvConnectivity (cycleGraph n) k`, the mixed $k$-diameter component
connectivity of `SimpleGraph.cycleGraph n` equals `0`. -/
theorem cmConnectivity_cycleGraph_of_lt {n k p : ℕ} (h : n / 2 < k)
    (hp : p ≤ cvConnectivity (cycleGraph n) k) :
    cmConnectivity (cycleGraph n) k p = 0 := by
  have hp0 : p = 0 := by
    rw [cvConnectivity_cycleGraph_of_lt h] at hp
    omega
  rw [hp0, cmConnectivity_zero, ceConnectivity_cycleGraph_of_lt h]

/-- When `k ≤ n / 2` and `p = (n + k) / (k + 1)`, the mixed $k$-diameter component connectivity of
`SimpleGraph.cycleGraph n` equals `0`. -/
theorem cmConnectivity_cycleGraph_of_eq {n k p : ℕ} (hle : k ≤ n / 2)
    (hp : p = (n + k) / (k + 1)) :
    cmConnectivity (cycleGraph n) k p = 0 := by
  rw [hp, ← cvConnectivity_cycleGraph_of_le hle]
  exact cmConnectivity_cvConnectivity (cycleGraph n) k

/-- When `2 ≤ k`, `k ≤ n / 2`, and `p < (n + k) / (k + 1)`, the mixed $k$-diameter component
connectivity of `SimpleGraph.cycleGraph n` equals `(n - p * (k + 1) - 1) / k + 1`. -/
theorem cmConnectivity_cycleGraph_of_le_of_lt {n k p : ℕ} (hk : 2 ≤ k) (hle : k ≤ n / 2)
    (hp : p < (n + k) / (k + 1)) :
    cmConnectivity (cycleGraph n) k p = (n - p * (k + 1) - 1) / k + 1 := by
  have hp_cv : p ≤ cvConnectivity (cycleGraph n) k := by
    rw [cvConnectivity_cycleGraph_of_le hle]; exact hp.le
  rw [cmConnectivity_cycleGraph hk hp_cv]
  simp only [not_lt.mpr hle, hp.ne, ↓reduceIte]

end CycleMixed

/-! ### 5. Non-degenerate intended-domain evaluations on $P_{10}$ and $C_{10}$ -/

section ConcreteWitnesses

/-- Concrete intended-domain evaluation for `SimpleGraph.pathGraph 10` at `k = 2, p = 1`:
`diam(P_{10}) = 9`, `CV_2(P_{10}) = 3`, `CE_2(P_{10}) = 4`, `CM_2(P_{10}, 1) = 3`, and `(1, 3)` is a
$2$-diameter component connectivity pair of `P_{10}`. -/
theorem pathGraph_ten_connectivity_two_one :
    (pathGraph 10).diam = 9 ∧
      cvConnectivity (pathGraph 10) 2 = 3 ∧
      ceConnectivity (pathGraph 10) 2 = 4 ∧
      cmConnectivity (pathGraph 10) 2 1 = 3 ∧
      IsKDiameterConnectivityPair (pathGraph 10) 2 (1, 3) := by
  refine ⟨by simp, by simp, ?_, ?_, ?_⟩
  · rw [ceConnectivity_pathGraph (by decide)]
  · rw [cmConnectivity_pathGraph_of_lt (by decide) (by decide)]
  · rw [isKDiameterConnectivityPair_iff, cvConnectivity_pathGraph,
      cmConnectivity_pathGraph_of_lt (by decide) (by decide)]
    decide

/-- Concrete intended-domain evaluation for `SimpleGraph.cycleGraph 10` at `k = 2, p = 1`:
`diam(C_{10}) = 5`, `CV_2(C_{10}) = 4`, `CE_2(C_{10}) = 5`, `CM_2(C_{10}, 1) = 4`, and `(1, 4)` is a
$2$-diameter component connectivity pair of `C_{10}`. -/
theorem cycleGraph_ten_connectivity_two_one :
    (cycleGraph 10).diam = 5 ∧
      cvConnectivity (cycleGraph 10) 2 = 4 ∧
      ceConnectivity (cycleGraph 10) 2 = 5 ∧
      cmConnectivity (cycleGraph 10) 2 1 = 4 ∧
      IsKDiameterConnectivityPair (cycleGraph 10) 2 (1, 4) := by
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · rw [cvConnectivity_cycleGraph_of_le (n := 10) (k := 2) (by decide)]
  · rw [ceConnectivity_cycleGraph_of_le (n := 10) (k := 2) (by decide) (by decide)]
  · rw [cmConnectivity_cycleGraph_of_pos_of_lt (n := 10) (k := 2) (p := 1)
      (by decide) (by decide) (by decide)]
  · rw [isKDiameterConnectivityPair_iff,
      cvConnectivity_cycleGraph_of_le (n := 10) (k := 2) (by decide),
      cmConnectivity_cycleGraph_of_pos_of_lt (n := 10) (k := 2) (p := 1)
        (by decide) (by decide) (by decide)]
    decide

end ConcreteWitnesses

end Papers.arxiv_2111_04262
