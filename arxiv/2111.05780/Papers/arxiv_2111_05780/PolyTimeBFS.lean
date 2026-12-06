module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Michiel
   Smid, "Approximating bottleneck spanning trees on partitioned tuples of points",
   arXiv:2111.05780, https://arxiv.org/abs/2111.05780. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PCP.Approximation.KCenter
public import Papers.arxiv_2111_05780.Hardness2GBST

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time BFS Reachability and Spanning Tree Tables

This module provides uniform multi-tape Turing-machine polynomial-time (`ComputableInPolyTime`)
BFS reachability and rooted spanning-tree primitives on encoded finite metric distance matrices
(`KCenter.encDistMatrix`) used by the polynomial-time approximation algorithms for $k$-DBST
(Theorem 3), $2$-GBST (Theorem 5), and $k$-PBST (Theorem 8):

* `matGet`: binary-indexed lookup into `D : List (List ℕ)`.
* `length_encNat_le_of_mem_encList`: encoding-length bound for list elements used across TM bounds.
* `bfsReach`: BFS reachability in `edgeListGraph D S edges` (`mem_bfsReach_iff_reachable`).
* `bfsTable`, `bfsParent`, `bfsDepth`, `bfsVerts`, `bfsEdges`: BFS rooted spanning tree table
  recording `((vertex, parent), depth)` for every vertex reachable from `root`, giving a spanning
  tree of `root`'s component and agreeing with `hT.parent` and `rootedDepth` on trees.
-/

public section

namespace Papers.arxiv_2111_05780

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Matrix lookup and encoding helpers -/

/-- Entry `(u, v)` of a distance matrix `D : List (List ℕ)` (defaulting to `0` out of range). -/
@[expose] def matGet (D : List (List ℕ)) (u v : ℕ) : ℕ :=
  (D.getD u []).getD v 0

/-- Encoding of a BFS table entry `((v, parent), depth)`. -/
abbrev encBfsEntry : ((ℕ × ℕ) × ℕ) ↪ List Bool :=
  encPair (encPair encNat encNat) encNat

/-- Encoding of a weighted graph subproblem `(D, S)`. -/
abbrev encMatrixVerts : (List (List ℕ) × List ℕ) ↪ List Bool :=
  encPair KCenter.encDistMatrix (encList encNat)

/-- Encoding of an undirected graph specification `(S, edges)`. -/
abbrev encVertsEdges : (List ℕ × List (ℕ × ℕ)) ↪ List Bool :=
  encPair (encList encNat) (encList (encPair encNat encNat))

theorem matGet_eq_finDist (D : List (List ℕ)) (u v : Fin D.length) :
    matGet D u.1 v.1 = TSP.finDist D u v := rfl

theorem computableInPolyTime_matGet :
    ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × ℕ => matGet p.1.1 p.1.2 p.2)
      (encPair (encPair KCenter.encDistMatrix encNat) encNat) encNat := by
  have hrow : ComputableInPolyTime
      (fun p : (List (List ℕ) × ℕ) × ℕ => p.1.1.getD p.1.2 [])
      (encPair (encPair KCenter.encDistMatrix encNat) encNat) (encList encNat) :=
    listGetD_binary [] ((fst _ _).comp (fst _ _)) ((snd _ _).comp (fst _ _))
  exact listGetD_binary 0 hrow (snd _ _)

/-- Polynomial-time binary `≤` comparison on `ℕ`. -/
theorem computableInPolyTime_binary_le' {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => decide (f x ≤ g x)) encIn encBool := by
  have hlt : ComputableInPolyTime (fun x => !decide (g x < f x)) encIn encBool :=
    bool_not.comp (binary_lt' hg hf)
  have hEq : (fun x => !decide (g x < f x)) = (fun x => decide (f x ≤ g x)) := by
    funext x
    by_cases h : f x ≤ g x
    · simp [h]
    · have hgt : g x < f x := by omega
      simp [h, hgt]
  exact hEq ▸ hlt

theorem length_encList_append {α : Type} (enc : α ↪ List Bool) (a b : List α) :
    (encList enc (a ++ b)).length = (encList enc a).length + (encList enc b).length := by
  induction a with
  | nil => simp [encList_nil]
  | cons x xs ih =>
    simp only [List.cons_append, encList_cons, List.length_append, ih, Nat.add_assoc]

theorem length_encList_sublist {α : Type} (enc : α ↪ List Bool) {a b : List α}
    (h : a.Sublist b) : (encList enc a).length ≤ (encList enc b).length := by
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih =>
    simp only [encList_cons, List.length_append]
    omega
  | cons_cons _ _ ih =>
    simp only [encList_cons, List.length_append]
    omega

theorem length_encList_le_of_forall {α : Type} (enc : α ↪ List Bool) (l : List α) (B : ℕ)
    (hB : ∀ x ∈ l, (enc x).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp [encList_nil]
  | cons x xs ih =>
    have hx := hB x List.mem_cons_self
    have hxs := ih (fun y hy => hB y (List.mem_cons_of_mem x hy))
    simp only [encList_cons, List.length_append, length_frame, List.length_cons, Nat.add_mul,
      Nat.one_mul]
    omega

theorem length_encNat_le_of_mem_encList (l : List ℕ) {x : ℕ} (hx : x ∈ l) :
    (encNat x).length ≤ (encList encNat l).length :=
  SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) l x hx

theorem length_encNat_le_of_mem_edges (edges : List (ℕ × ℕ)) {e : ℕ × ℕ} (he : e ∈ edges) :
    (encNat e.1).length ≤ (encList (encPair encNat encNat) edges).length ∧
    (encNat e.2).length ≤ (encList (encPair encNat encNat) edges).length := by
  have h1 := SizedListEncoding.length_elem_le
    (encA := encPair encNat encNat) (encL := encList (encPair encNat encNat)) edges e he
  rw [length_encPair] at h1
  omega

/-! ### BFS Reachability -/

/-- One frontier-expansion step of BFS reachability on `(S, edges)`. -/
@[expose] def bfsReachStep (S : List ℕ) (edges : List (ℕ × ℕ)) (vis : List ℕ) : List ℕ :=
  vis ++ S.filter fun v =>
    !decide (v ∈ vis) && edges.any fun e =>
      (decide (e.1 = v) && decide (e.2 ∈ vis)) || (decide (e.2 = v) && decide (e.1 ∈ vis))

/-- Vertices of `S` reachable from `start` via undirected edges in `edges`. -/
@[expose] def bfsReach (S : List ℕ) (edges : List (ℕ × ℕ)) (start : ℕ) : List ℕ :=
  (bfsReachStep S edges)^[S.length] [start]

private theorem computableInPolyTime_bfsReachStep :
    ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × List ℕ =>
        bfsReachStep p.1.1 p.1.2 p.2)
      (encPair encVertsEdges (encList encNat)) (encList encNat) := by
  let encP := encPair encVertsEdges (encList encNat)
  let encQ := encPair encP encNat
  let encR := encPair encQ (encPair encNat encNat)
  have hS : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × List ℕ => p.1.1)
      encP (encList encNat) := by fun_prop
  have hE : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × List ℕ => p.1.2)
      encP (encList (encPair encNat encNat)) := by fun_prop
  have hV : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × List ℕ => p.2)
      encP (encList encNat) := by fun_prop
  have hnotMem : ComputableInPolyTime
      (fun q : ((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ => !decide (q.2 ∈ q.1.2))
      encQ encBool :=
    bool_not.comp (decide_mem (hV.comp (fst encP encNat)) (snd encP encNat))
  have hedgeAdj : ComputableInPolyTime
      (fun r : (((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ) × (ℕ × ℕ) =>
        (decide (r.2.1 = r.1.2) && decide (r.2.2 ∈ r.1.1.2)) ||
        (decide (r.2.2 = r.1.2) && decide (r.2.1 ∈ r.1.1.2)))
      encR encBool := by
    have he1 : ComputableInPolyTime
        (fun r : (((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ) × (ℕ × ℕ) => r.2.1) encR encNat := by
      fun_prop
    have he2 : ComputableInPolyTime
        (fun r : (((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ) × (ℕ × ℕ) => r.2.2) encR encNat := by
      fun_prop
    have hv : ComputableInPolyTime
        (fun r : (((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ) × (ℕ × ℕ) => r.1.2) encR encNat := by
      fun_prop
    have hvis : ComputableInPolyTime
        (fun r : (((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ) × (ℕ × ℕ) => r.1.1.2)
        encR (encList encNat) := by fun_prop
    exact bool_or' (bool_and' (decide_eq' he1 hv) (decide_mem hvis he2))
      (bool_and' (decide_eq' he2 hv) (decide_mem hvis he1))
  have hany : ComputableInPolyTime
      (fun q : ((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ =>
        q.1.1.2.any fun e =>
          (decide (e.1 = q.2) && decide (e.2 ∈ q.1.2)) ||
          (decide (e.2 = q.2) && decide (e.1 ∈ q.1.2)))
      encQ encBool :=
    anyWithInput (hE.comp (fst encP encNat)) hedgeAdj
  exact listAppend' hV (filterWithInput hS (bool_and' hnotMem hany))

/-- `bfsReach` is computable in polynomial time. -/
theorem computableInPolyTime_bfsReach :
    ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => bfsReach p.1.1 p.1.2 p.2)
      (encPair encVertsEdges encNat) (encList encNat) := by
  let encIn := encPair encVertsEdges encNat
  have hpar : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => p.1)
      encIn encVertsEdges := by fun_prop
  have hS : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => p.1.1)
      encIn (encList encNat) := by fun_prop
  have hcnt : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => p.1.1.length)
      encIn encUnary := (length encNat).comp hS
  have hinit : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => [p.2])
      encIn (encList encNat) := cons' (snd encVertsEdges encNat) (const [])
  refine iterateWith_of_bounded_growth
    (step := fun (g : List ℕ × List (ℕ × ℕ)) vis => bfsReachStep g.1 g.2 vis)
    hpar hcnt hinit computableInPolyTime_bfsReachStep
    (growth := fun p => (encList encNat p.1.1).length) hS.polyBounded_length (fun p st => ?_)
  dsimp only [bfsReachStep]
  rw [length_encList_append]
  exact Nat.add_le_add_left (length_encList_sublist encNat List.filter_sublist) _

private theorem bfsReach_iter_mono (S : List ℕ) (edges : List (ℕ × ℕ)) (init : List ℕ)
    {a b : ℕ} (hab : a ≤ b) {x : ℕ} (hx : x ∈ (bfsReachStep S edges)^[a] init) :
    x ∈ (bfsReachStep S edges)^[b] init := by
  induction hab with
  | refl => exact hx
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact List.mem_append_left _ ih

private theorem bfsReach_iter_subset (S : List ℕ) (edges : List (ℕ × ℕ)) (start : ℕ)
    (hs : start ∈ S) (k : ℕ) : ∀ x ∈ (bfsReachStep S edges)^[k] [start], x ∈ S := by
  induction k with
  | zero =>
    intro x hx
    simp only [Function.iterate_zero, id_eq, List.mem_singleton] at hx
    exact hx ▸ hs
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply', bfsReachStep, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ih x hx
    · exact (List.mem_filter.mp hx).1

theorem bfsReach_subset {S : List ℕ} {edges : List (ℕ × ℕ)} {start : ℕ}
    (hs : start ∈ S) : ∀ x ∈ bfsReach S edges start, x ∈ S :=
  bfsReach_iter_subset S edges start hs S.length

/-- Exact characterization of `bfsReach`: for `start, x ∈ selectedVerts D S`,
`x.1 ∈ bfsReach S edges start.1` iff `start` and `x` are reachable in `edgeListGraph D S edges`. -/
theorem mem_bfsReach_iff_reachable {D : List (List ℕ)} {S : List ℕ} {edges : List (ℕ × ℕ)}
    (hSb : ∀ v ∈ S, v < D.length) (start x : selectedVerts D S) :
    (x.1 : ℕ) ∈ bfsReach S edges start.1 ↔ (edgeListGraph D S edges).Reachable start x := by
  have hsound : ∀ k, ∀ v ∈ (bfsReachStep S edges)^[k] [start.1.1],
      ∃ hv : v < D.length, ∃ hvs : (⟨v, hv⟩ : Fin D.length) ∈ selectedVerts D S,
        (edgeListGraph D S edges).Reachable start ⟨⟨v, hv⟩, hvs⟩ := by
    intro k
    induction k with
    | zero =>
      intro v hv
      simp only [Function.iterate_zero, id_eq, List.mem_singleton] at hv
      subst hv
      exact ⟨start.1.2, start.2, SimpleGraph.Reachable.refl _⟩
    | succ k ih =>
      intro v hv
      rw [Function.iterate_succ_apply', bfsReachStep, List.mem_append] at hv
      rcases hv with hv | hv
      · exact ih v hv
      · obtain ⟨hvS, hcond⟩ := List.mem_filter.mp hv
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨hnotv, e, heE, ⟨rfl, he2⟩ | ⟨rfl, he1⟩⟩ := hcond
        · obtain ⟨hu_lt, hu_sel, hreach⟩ := ih e.2 he2
          have hv_lt : e.1 < D.length := hSb e.1 hvS
          have hv_sel : (⟨e.1, hv_lt⟩ : Fin D.length) ∈ selectedVerts D S :=
            mem_selectedVerts.mpr hvS
          have hne : (⟨⟨e.2, hu_lt⟩, hu_sel⟩ : selectedVerts D S) ≠ ⟨⟨e.1, hv_lt⟩, hv_sel⟩ := by
            intro hEq
            have : e.2 = e.1 := congrArg (fun z : selectedVerts D S => z.1.1) hEq
            exact hnotv (this ▸ he2)
          exact ⟨hv_lt, hv_sel, hreach.trans (edgeListGraph_adj.mpr ⟨hne, Or.inr heE⟩).reachable⟩
        · obtain ⟨hu_lt, hu_sel, hreach⟩ := ih e.1 he1
          have hv_lt : e.2 < D.length := hSb e.2 hvS
          have hv_sel : (⟨e.2, hv_lt⟩ : Fin D.length) ∈ selectedVerts D S :=
            mem_selectedVerts.mpr hvS
          have hne : (⟨⟨e.1, hu_lt⟩, hu_sel⟩ : selectedVerts D S) ≠ ⟨⟨e.2, hv_lt⟩, hv_sel⟩ := by
            intro hEq
            have : e.1 = e.2 := congrArg (fun z : selectedVerts D S => z.1.1) hEq
            exact hnotv (this ▸ he1)
          exact ⟨hv_lt, hv_sel, hreach.trans (edgeListGraph_adj.mpr ⟨hne, Or.inl heE⟩).reachable⟩
  have hwalk : ∀ {a b : selectedVerts D S} (p : (edgeListGraph D S edges).Walk a b),
      (a.1 : ℕ) ∈ (bfsReachStep S edges)^[p.length] [b.1.1] := by
    intro a b p
    induction p with
    | nil => simp
    | @cons u v w huv q ih =>
      rw [SimpleGraph.Walk.length_cons, Function.iterate_succ_apply', bfsReachStep, List.mem_append]
      by_cases hmem : (u.1 : ℕ) ∈ (bfsReachStep S edges)^[q.length] [w.1.1]
      · exact Or.inl hmem
      · right
        refine List.mem_filter.mpr ⟨mem_selectedVerts.mp u.2, ?_⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        refine ⟨hmem, ?_⟩
        rcases (edgeListGraph_adj.mp huv).2 with h1 | h2
        · exact ⟨(u.1.1, v.1.1), h1, Or.inl ⟨rfl, ih⟩⟩
        · exact ⟨(v.1.1, u.1.1), h2, Or.inr ⟨rfl, ih⟩⟩
  constructor
  · intro hmem
    obtain ⟨_, _, hreach⟩ := hsound S.length x.1.1 hmem
    exact hreach
  · intro hreach
    obtain ⟨p, hp⟩ := hreach.symm.exists_isPath
    have hcard_le : (selectedVerts D S).card ≤ S.length := by
      have hsub : (selectedVerts D S).image Fin.val ⊆ S.toFinset := by
        intro n hn
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
        exact List.mem_toFinset.mpr (mem_selectedVerts.mp ha)
      calc (selectedVerts D S).card
          = ((selectedVerts D S).image Fin.val).card :=
            (Finset.card_image_of_injOn (fun _ _ _ _ h => Fin.ext h)).symm
        _ ≤ S.toFinset.card := Finset.card_le_card hsub
        _ ≤ S.length := List.toFinset_card_le S
    have hplen : p.length ≤ S.length := by
      have hle : p.support.length ≤ Fintype.card (selectedVerts D S) := by
        rw [← List.toFinset_card_of_nodup hp.support_nodup]
        exact Finset.card_le_univ _
      rw [SimpleGraph.Walk.length_support, Fintype.card_coe] at hle
      omega
    exact bfsReach_iter_mono S edges [start.1.1] hplen (hwalk p)

/-! ### BFS Spanning Tree Table (`bfsTable`) -/

/-- Pick the parent of a newly discovered vertex `v` from the first incident edge into `vis`. -/
@[expose] def bfsPickParent (edges : List (ℕ × ℕ)) (vis : List ℕ) (v : ℕ) : ℕ :=
  let e := (edges.find? fun e =>
    (decide (e.1 = v) && decide (e.2 ∈ vis)) || (decide (e.2 = v) && decide (e.1 ∈ vis))).getD
    (v, v)
  if e.1 = v then e.2 else e.1

/-- Test whether `v` has an incident edge in `edges` whose other endpoint lies in `vis`. -/
@[expose] def bfsHasNeighborIn (edges : List (ℕ × ℕ)) (vis : List ℕ) (v : ℕ) : Bool :=
  edges.any fun e =>
    (decide (e.1 = v) && decide (e.2 ∈ vis)) || (decide (e.2 = v) && decide (e.1 ∈ vis))

/-- Newly discovered BFS frontier vertices of `S` not yet in `vis`. -/
@[expose] def bfsFrontier (S : List ℕ) (edges : List (ℕ × ℕ)) (vis : List ℕ) : List ℕ :=
  S.filter fun v => !decide (v ∈ vis) && bfsHasNeighborIn edges vis v

/-- One layer expansion of `bfsTable` at depth `d` (discovering layer `d + 1`). -/
@[expose] def bfsTableStep (S : List ℕ) (edges : List (ℕ × ℕ))
    (acc : List ((ℕ × ℕ) × ℕ)) (d : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  let vis := acc.map fun entry => entry.1.1
  acc ++ (bfsFrontier S edges vis).map fun v => ((v, bfsPickParent edges vis v), d + 1)

/-- BFS spanning tree table on `(S, edges)` rooted at `root`: list of `((v, parent), depth)`. -/
@[expose] def bfsTable (S : List ℕ) (edges : List (ℕ × ℕ)) (root : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  (List.range S.length).foldl (bfsTableStep S edges) [((root, root), 0)]

/-- Parent of `v` in a BFS table `tbl` (defaulting to `v`). -/
@[expose] def bfsParent (tbl : List ((ℕ × ℕ) × ℕ)) (v : ℕ) : ℕ :=
  ((tbl.find? fun e => decide (e.1.1 = v)).getD ((v, v), 0)).1.2

/-- Depth of `v` in a BFS table `tbl` (defaulting to `0`). -/
@[expose] def bfsDepth (tbl : List ((ℕ × ℕ) × ℕ)) (v : ℕ) : ℕ :=
  ((tbl.find? fun e => decide (e.1.1 = v)).getD ((v, v), 0)).2

/-- Vertex list recorded by a BFS table `tbl`. -/
@[expose] def bfsVerts (tbl : List ((ℕ × ℕ) × ℕ)) : List ℕ :=
  tbl.map fun e => e.1.1

theorem bfsVerts_length (tbl : List ((ℕ × ℕ) × ℕ)) : (bfsVerts tbl).length = tbl.length :=
  List.length_map _

/-- Outside `bfsVerts tbl`, `bfsParent tbl v` defaults to `v`. -/
theorem bfsParent_of_not_mem {tbl : List ((ℕ × ℕ) × ℕ)} {v : ℕ} (hv : v ∉ bfsVerts tbl) :
    bfsParent tbl v = v := by
  dsimp only [bfsParent]
  have hnone : (tbl.find? fun e => decide (e.1.1 = v)) = none := by
    rw [List.find?_eq_none]
    intro e he hdec
    exact hv (List.mem_map.mpr ⟨e, he, of_decide_eq_true hdec⟩)
  rw [hnone, Option.getD_none]

/-- Encoding length of `bfsParent tbl v` is bounded by the BFS table encoding length when
`v ∈ bfsVerts tbl`. -/
theorem length_encNat_bfsParent_le_of_mem {tbl : List ((ℕ × ℕ) × ℕ)} {v : ℕ}
    (hv : v ∈ bfsVerts tbl) :
    (encNat (bfsParent tbl v)).length ≤ (encList encBfsEntry tbl).length := by
  dsimp only [bfsParent]
  cases hf : tbl.find? fun e => decide (e.1.1 = v) with
  | none =>
    exfalso
    obtain ⟨e, he, hev⟩ := List.mem_map.mp hv
    have hnone := List.find?_eq_none.mp hf e he
    simp [hev] at hnone
  | some e =>
    simp only [Option.getD_some]
    have h1 := SizedListEncoding.length_elem_le (encA := encBfsEntry)
      (encL := encList encBfsEntry) tbl e (List.mem_of_find?_eq_some hf)
    have hlen_e : (encBfsEntry e).length =
        2 * (2 * (encNat e.1.1).length + 1 + (encNat e.1.2).length) + 1 +
        (encNat e.2).length := by
      simp only [encBfsEntry, length_encPair]
    omega

/-- Encoding length of `bfsParent tbl v` is bounded by `max (encNat v).length` and table size. -/
theorem length_encNat_bfsParent_le (tbl : List ((ℕ × ℕ) × ℕ)) (v : ℕ) :
    (encNat (bfsParent tbl v)).length ≤ max (encNat v).length (encList encBfsEntry tbl).length := by
  by_cases hv : v ∈ bfsVerts tbl
  · exact (length_encNat_bfsParent_le_of_mem hv).trans (le_max_right _ _)
  · rw [bfsParent_of_not_mem hv]
    exact le_max_left _ _

/-- Tree edge list of a BFS table `tbl` rooted at `root`. -/
@[expose] def bfsEdges (tbl : List ((ℕ × ℕ) × ℕ)) (root : ℕ) : List (ℕ × ℕ) :=
  (tbl.filter fun e => !decide (e.1.1 = root)).map fun e => (e.1.1, e.1.2)

private theorem computableInPolyTime_bfsPickParent :
    ComputableInPolyTime (fun p : (List (ℕ × ℕ) × List ℕ) × ℕ => bfsPickParent p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encPair encNat encNat)) (encList encNat)) encNat) encNat := by
  let encP := encPair (encPair (encList (encPair encNat encNat)) (encList encNat)) encNat
  let encQ := encPair encP (encPair encNat encNat)
  have hE : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × List ℕ) × ℕ => p.1.1)
      encP (encList (encPair encNat encNat)) := by fun_prop
  have hv : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × List ℕ) × ℕ => p.2) encP encNat := by
    fun_prop
  have htest : ComputableInPolyTime
      (fun q : ((List (ℕ × ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) =>
        (decide (q.2.1 = q.1.2) && decide (q.2.2 ∈ q.1.1.2)) ||
        (decide (q.2.2 = q.1.2) && decide (q.2.1 ∈ q.1.1.2)))
      (encPair encP (encPair encNat encNat)) encBool := by
    have he1 : ComputableInPolyTime
        (fun q : ((List (ℕ × ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) => q.2.1) encQ encNat := by fun_prop
    have he2 : ComputableInPolyTime
        (fun q : ((List (ℕ × ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) => q.2.2) encQ encNat := by fun_prop
    have hqv : ComputableInPolyTime
        (fun q : ((List (ℕ × ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) => q.1.2) encQ encNat := by fun_prop
    have hqV : ComputableInPolyTime
        (fun q : ((List (ℕ × ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) => q.1.1.2) encQ (encList encNat) := by
      fun_prop
    exact bool_or' (bool_and' (decide_eq' he1 hqv) (decide_mem hqV he2))
      (bool_and' (decide_eq' he2 hqv) (decide_mem hqV he1))
  have hpair := optionGetDWithInput
    (findWithInput (test := fun p e =>
      (decide (e.1 = p.2) && decide (e.2 ∈ p.1.2)) ||
      (decide (e.2 = p.2) && decide (e.1 ∈ p.1.2))) hE htest) (hv.prod hv)
  have hcond := decide_eq' ((fst encNat encNat).comp hpair) hv
  exact ite_decide hcond ((snd encNat encNat).comp hpair) ((fst encNat encNat).comp hpair)

private theorem computableInPolyTime_bfsHasNeighborIn :
    ComputableInPolyTime (fun p : (List (ℕ × ℕ) × List ℕ) × ℕ => bfsHasNeighborIn p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encPair encNat encNat)) (encList encNat)) encNat) encBool := by
  let encEdge := encPair encNat encNat
  let encEV := encPair (encList encEdge) (encList encNat)
  let encP := encPair encEV encNat
  let encQ := encPair encP encEdge
  have hE : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × List ℕ) × ℕ => p.1.1)
      encP (encList encEdge) := (fst (encList encEdge) (encList encNat)).comp (fst encEV encNat)
  have he1 : ComputableInPolyTime (fun q : ((List (ℕ × ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) => q.2.1)
      encQ encNat := (fst encNat encNat).comp (snd encP encEdge)
  have he2 : ComputableInPolyTime (fun q : ((List (ℕ × ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) => q.2.2)
      encQ encNat := (snd encNat encNat).comp (snd encP encEdge)
  have hv : ComputableInPolyTime (fun q : ((List (ℕ × ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) => q.1.2)
      encQ encNat := (snd encEV encNat).comp (fst encP encEdge)
  have hV : ComputableInPolyTime (fun q : ((List (ℕ × ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) => q.1.1.2)
      encQ (encList encNat) :=
    (snd (encList encEdge) (encList encNat)).comp ((fst encEV encNat).comp (fst encP encEdge))
  have htest : ComputableInPolyTime
      (fun q : ((List (ℕ × ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) =>
        (decide (q.2.1 = q.1.2) && decide (q.2.2 ∈ q.1.1.2)) ||
        (decide (q.2.2 = q.1.2) && decide (q.2.1 ∈ q.1.1.2)))
      (encPair encP encEdge) encBool :=
    bool_or' (bool_and' (decide_eq' he1 hv) (decide_mem hV he2))
      (bool_and' (decide_eq' he2 hv) (decide_mem hV he1))
  exact anyWithInput
    (test := fun p e =>
      (decide (e.1 = p.2) && decide (e.2 ∈ p.1.2)) ||
      (decide (e.2 = p.2) && decide (e.1 ∈ p.1.2))) hE htest

private theorem computableInPolyTime_bfsFrontier :
    ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × List ℕ => bfsFrontier p.1.1 p.1.2 p.2)
      (encPair encVertsEdges (encList encNat)) (encList encNat) := by
  let encEdge := encPair encNat encNat
  let encP := encPair encVertsEdges (encList encNat)
  have hS : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × List ℕ => p.1.1)
      encP (encList encNat) := (fst (encList encNat) (encList encEdge)).comp (fst encVertsEdges _)
  have hE : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × List ℕ => p.1.2)
      encP (encList encEdge) := (snd (encList encNat) (encList encEdge)).comp (fst encVertsEdges _)
  have hV : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × List ℕ => p.2)
      encP (encList encNat) := snd encVertsEdges (encList encNat)
  have hnotMem : ComputableInPolyTime
      (fun q : ((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ => !decide (q.2 ∈ q.1.2))
      (encPair encP encNat) encBool :=
    bool_not.comp (decide_mem (hV.comp (fst encP encNat)) (snd encP encNat))
  have hnbr : ComputableInPolyTime
      (fun q : ((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ => bfsHasNeighborIn q.1.1.2 q.1.2 q.2)
      (encPair encP encNat) encBool :=
    computableInPolyTime_bfsHasNeighborIn.comp
      (((hE.comp (fst encP encNat)).prod (hV.comp (fst encP encNat))).prod (snd encP encNat))
  exact filterWithInput
    (test := fun p v => !decide (v ∈ p.2) && bfsHasNeighborIn p.1.2 p.2 v)
    hS (bool_and' hnotMem hnbr)

private theorem computableInPolyTime_bfsTableStep :
    ComputableInPolyTime (fun p : ((List ℕ × List (ℕ × ℕ)) × List ((ℕ × ℕ) × ℕ)) × ℕ =>
        bfsTableStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair encVertsEdges (encList encBfsEntry)) encUnary) (encList encBfsEntry) := by
  let encEdge := encPair encNat encNat
  let encL := encPair encVertsEdges (encList encBfsEntry)
  let encP := encPair encL encUnary
  have hG : ComputableInPolyTime
      (fun p : ((List ℕ × List (ℕ × ℕ)) × List ((ℕ × ℕ) × ℕ)) × ℕ => p.1.1)
      encP encVertsEdges := (fst encVertsEdges (encList encBfsEntry)).comp (fst encL encUnary)
  have hE : ComputableInPolyTime
      (fun p : ((List ℕ × List (ℕ × ℕ)) × List ((ℕ × ℕ) × ℕ)) × ℕ => p.1.1.2)
      encP (encList encEdge) := (snd (encList encNat) (encList encEdge)).comp hG
  have hAcc : ComputableInPolyTime
      (fun p : ((List ℕ × List (ℕ × ℕ)) × List ((ℕ × ℕ) × ℕ)) × ℕ => p.1.2)
      encP (encList encBfsEntry) :=
    (snd encVertsEdges (encList encBfsEntry)).comp (fst encL encUnary)
  have hd : ComputableInPolyTime
      (fun p : ((List ℕ × List (ℕ × ℕ)) × List ((ℕ × ℕ) × ℕ)) × ℕ => p.2) encP encUnary :=
    snd encL encUnary
  have hvis : ComputableInPolyTime
      (fun p : ((List ℕ × List (ℕ × ℕ)) × List ((ℕ × ℕ) × ℕ)) × ℕ =>
        p.1.2.map fun entry => entry.1.1) encP (encList encNat) :=
    mapWithInput hAcc
      ((fst encNat encNat).comp ((fst encEdge encNat).comp (snd encP encBfsEntry)))
  have hnewly := computableInPolyTime_bfsFrontier.comp (hG.prod hvis)
  have hparCall := computableInPolyTime_bfsPickParent.comp
    (((hE.comp (fst encP encNat)).prod (hvis.comp (fst encP encNat))).prod (snd encP encNat))
  have hd1 := unary_to_binary.comp (unary_add' (hd.comp (fst encP encNat)) (const 1))
  exact listAppend' hAcc (mapWithInput hnewly (((snd encP encNat).prod hparCall).prod hd1))

/-- `bfsTable` is computable in polynomial time. -/
theorem computableInPolyTime_bfsTable :
    ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => bfsTable p.1.1 p.1.2 p.2)
      (encPair encVertsEdges encNat) (encList encBfsEntry) := by
  let encIn := encPair encVertsEdges encNat
  have hpar : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => p.1)
      encIn encVertsEdges := by fun_prop
  have hS : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => p.1.1)
      encIn (encList encNat) := by fun_prop
  have hE : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => p.1.2)
      encIn (encList (encPair encNat encNat)) := by fun_prop
  have hlist : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => List.range p.1.1.length)
      encIn (encList encUnary) := range.comp ((length encNat).comp hS)
  have hinit : ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => [((p.2, p.2), 0)])
      encIn (encList encBfsEntry) :=
    cons' (((snd encVertsEdges encNat).prod (snd encVertsEdges encNat)).prod (const 0)) (const [])
  let growth : (List ℕ × List (ℕ × ℕ)) × ℕ → ℕ := fun p =>
    let L := (encList encNat p.1.1).length + (encList (encPair encNat encNat) p.1.2).length + 1
    L * (2 * (7 * L + 6) + 1)
  have hpoly : PolyBounded (fun p => (encIn p).length) growth := by
    have hL : PolyBounded (fun p => (encIn p).length)
        (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ =>
          (encList encNat p.1.1).length + (encList (encPair encNat encNat) p.1.2).length + 1) :=
      (hS.polyBounded_length.add hE.polyBounded_length).add (.const 1)
    exact hL.mul (((PolyBounded.const 2).mul
      (((PolyBounded.const 7).mul hL).add (.const 6))).add (.const 1))
  refine foldlWith_of_bounded_growth
    (step := fun (g : List ℕ × List (ℕ × ℕ)) acc d => bfsTableStep g.1 g.2 acc d)
    hpar hlist hinit computableInPolyTime_bfsTableStep hpoly (fun p acc d hd => ?_)
  dsimp only [bfsTableStep, bfsFrontier, bfsHasNeighborIn]
  rw [length_encList_append]
  refine Nat.add_le_add_left ?_ _
  set L := (encList encNat p.1.1).length + (encList (encPair encNat encNat) p.1.2).length + 1
  have hSlen_le : p.1.1.length ≤ L := by
    have := SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) p.1.1
    omega
  have hd_lt : d < p.1.1.length := List.mem_range.mp hd
  have hnewly_len :
      ((p.1.1.filter fun v =>
          !decide (v ∈ acc.map fun e => e.1.1) && p.1.2.any fun e =>
            (decide (e.1 = v) && decide (e.2 ∈ acc.map fun e => e.1.1)) ||
            (decide (e.2 = v) && decide (e.1 ∈ acc.map fun e => e.1.1))).map
        fun v => ((v, bfsPickParent p.1.2 (acc.map fun e => e.1.1) v), d + 1)).length ≤ L := by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans hSlen_le
  refine (length_encList_le_of_forall encBfsEntry _ (7 * L + 6) ?_).trans
    (Nat.mul_le_mul_right _ hnewly_len)
  intro entry hentry
  obtain ⟨v, hv_filt, rfl⟩ := List.mem_map.mp hentry
  have hvS : v ∈ p.1.1 := (List.mem_filter.mp hv_filt).1
  have hv_len : (encNat v).length ≤ L := by
    have := length_encNat_le_of_mem_encList p.1.1 hvS; omega
  have hp_len : (encNat (bfsPickParent p.1.2 (acc.map fun e => e.1.1) v)).length ≤ L := by
    dsimp only [bfsPickParent]
    cases hf : p.1.2.find? fun e =>
        (decide (e.1 = v) && decide (e.2 ∈ acc.map fun e => e.1.1)) ||
        (decide (e.2 = v) && decide (e.1 ∈ acc.map fun e => e.1.1)) with
    | none =>
      simp only [Option.getD_none, ↓reduceIte]
      exact hv_len
    | some e =>
      simp only [Option.getD_some]
      have he := length_encNat_le_of_mem_edges p.1.2 (List.mem_of_find?_eq_some hf)
      split_ifs <;> omega
  have hd_len : (encNat (d + 1)).length ≤ L := by
    have h1 := length_encNat_le_self (d + 1)
    omega
  rw [encBfsEntry, length_encPair, length_encPair]
  dsimp only
  omega

private theorem computableInPolyTime_bfsEntryKeyEq :
    ComputableInPolyTime
      (fun q : (List ((ℕ × ℕ) × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) => decide (q.2.1.1 = q.1.2))
      (encPair (encPair (encList encBfsEntry) encNat) encBfsEntry) encBool := by
  let encP := encPair (encList encBfsEntry) encNat
  have hlhs : ComputableInPolyTime
      (fun q : (List ((ℕ × ℕ) × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) => q.2.1.1)
      (encPair encP encBfsEntry) encNat := by fun_prop
  have hrhs : ComputableInPolyTime
      (fun q : (List ((ℕ × ℕ) × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) => q.1.2)
      (encPair encP encBfsEntry) encNat := by fun_prop
  exact decide_eq' hlhs hrhs

private theorem computableInPolyTime_bfsLookup :
    ComputableInPolyTime
      (fun p : List ((ℕ × ℕ) × ℕ) × ℕ =>
        (p.1.find? fun e => decide (e.1.1 = p.2)).getD ((p.2, p.2), 0))
      (encPair (encList encBfsEntry) encNat) encBfsEntry := by
  let encP := encPair (encList encBfsEntry) encNat
  have htbl : ComputableInPolyTime (fun p : List ((ℕ × ℕ) × ℕ) × ℕ => p.1)
      encP (encList encBfsEntry) := by fun_prop
  have hv : ComputableInPolyTime (fun p : List ((ℕ × ℕ) × ℕ) × ℕ => p.2) encP encNat := by fun_prop
  have hfind := findWithInput (test := fun p e => decide (e.1.1 = p.2))
    htbl computableInPolyTime_bfsEntryKeyEq
  have hdef : ComputableInPolyTime (fun p : List ((ℕ × ℕ) × ℕ) × ℕ => ((p.2, p.2), 0))
      encP encBfsEntry := (hv.prod hv).prod (const 0)
  exact optionGetDWithInput hfind hdef

/-- `bfsParent` is computable in polynomial time. -/
theorem computableInPolyTime_bfsParent :
    ComputableInPolyTime (fun p : List ((ℕ × ℕ) × ℕ) × ℕ => bfsParent p.1 p.2)
      (encPair (encList encBfsEntry) encNat) encNat :=
  (snd encNat encNat).comp
    ((fst (encPair encNat encNat) encNat).comp computableInPolyTime_bfsLookup)

/-- `bfsDepth` is computable in polynomial time. -/
theorem computableInPolyTime_bfsDepth :
    ComputableInPolyTime (fun p : List ((ℕ × ℕ) × ℕ) × ℕ => bfsDepth p.1 p.2)
      (encPair (encList encBfsEntry) encNat) encNat :=
  (snd (encPair encNat encNat) encNat).comp computableInPolyTime_bfsLookup

/-- `bfsVerts` is computable in polynomial time. -/
theorem computableInPolyTime_bfsVerts :
    ComputableInPolyTime bfsVerts (encList encBfsEntry) (encList encNat) :=
  mapWithInput id'
    ((fst encNat encNat).comp
      ((fst (encPair encNat encNat) encNat).comp (snd (encList encBfsEntry) encBfsEntry)))

/-- `bfsEdges` is computable in polynomial time. -/
theorem computableInPolyTime_bfsEdges :
    ComputableInPolyTime (fun p : List ((ℕ × ℕ) × ℕ) × ℕ => bfsEdges p.1 p.2)
      (encPair (encList encBfsEntry) encNat) (encList (encPair encNat encNat)) := by
  let encP := encPair (encList encBfsEntry) encNat
  have htbl : ComputableInPolyTime (fun p : List ((ℕ × ℕ) × ℕ) × ℕ => p.1)
      encP (encList encBfsEntry) := by fun_prop
  have hfilt := filterWithInput (test := fun p e => !decide (e.1.1 = p.2)) htbl
    (bool_not.comp computableInPolyTime_bfsEntryKeyEq)
  exact mapWithInput hfilt ((fst (encPair encNat encNat) encNat).comp (snd encP encBfsEntry))

private theorem bfsTable_verts_eq_iter (S : List ℕ) (edges : List (ℕ × ℕ)) (root : ℕ) :
    ∀ k, ((List.range k).foldl (bfsTableStep S edges) [((root, root), 0)]).map (·.1.1) =
      (bfsReachStep S edges)^[k] [root] := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Function.iterate_succ_apply']
    simp only [bfsTableStep, bfsFrontier, bfsHasNeighborIn, List.map_append, List.map_map,
      Function.comp_def, ih, bfsReachStep]
    congr 1
    exact List.map_id _

private theorem bfsTable_fold_inv {D : List (List ℕ)} {S : List ℕ} {edges : List (ℕ × ℕ)}
    (hSnd : S.Nodup) (hSb : ∀ v ∈ S, v < D.length) (root : selectedVerts D S) :
    ∀ k,
      let tbl := (List.range k).foldl (bfsTableStep S edges) [((root.1.1, root.1.1), 0)]
      (tbl.map (·.1.1)).Nodup ∧
      ((root.1.1, root.1.1), 0) ∈ tbl ∧
      (∀ entry ∈ tbl, entry.1.1 ∈ S ∧ entry.2 ≤ k ∧
        (entry.2 = 0 ↔ entry.1.1 = root.1.1) ∧
        (entry.1.1 ≠ root.1.1 →
          ∃ pentry ∈ tbl, pentry.1.1 = entry.1.2 ∧ pentry.2 + 1 = entry.2 ∧
            ((entry.1.1, entry.1.2) ∈ edges ∨ (entry.1.2, entry.1.1) ∈ edges))) ∧
      (∀ v : selectedVerts D S, ∀ u : selectedVerts D S,
        (edgeListGraph D S edges).Adj u v →
        ∀ eu ∈ tbl, eu.1.1 = u.1.1 → eu.2 < k →
        ∃ ev ∈ tbl, ev.1.1 = v.1.1 ∧ ev.2 ≤ eu.2 + 1) := by
  intro k
  induction k with
  | zero =>
    refine ⟨by simp, by simp, ?_, ?_⟩
    · intro entry he
      simp only [List.range_zero, List.foldl_nil, List.mem_singleton] at he
      subst he
      exact ⟨mem_selectedVerts.mp root.2, le_rfl, by simp, fun h => absurd rfl h⟩
    · intro _ _ _ eu he _ hlt
      simp only [List.range_zero, List.foldl_nil, List.mem_singleton] at he
      subst he
      omega
  | succ k ih =>
    set prev := (List.range k).foldl (bfsTableStep S edges) [((root.1.1, root.1.1), 0)]
    obtain ⟨hnd_p, hroot_p, hent_p, hadj_p⟩ := ih
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [bfsTableStep, bfsFrontier, bfsHasNeighborIn]
    set vis := prev.map (·.1.1)
    set newly := S.filter fun v =>
      !decide (v ∈ vis) && edges.any fun e =>
        (decide (e.1 = v) && decide (e.2 ∈ vis)) || (decide (e.2 = v) && decide (e.1 ∈ vis))
    have hnewly_nd : newly.Nodup := hSnd.filter _
    have hnewly_disj : ∀ v ∈ newly, v ∉ vis := by
      intro v hv
      have h1 := (List.mem_filter.mp hv).2
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h1
      exact h1.1
    have hnd_next : ((prev ++ newly.map fun v => ((v, bfsPickParent edges vis v), k + 1)).map
        (·.1.1)).Nodup := by
      simp only [List.map_append, List.map_map, Function.comp_def]
      have hmap_id : (newly.map fun x => x) = newly := List.map_id _
      rw [hmap_id, List.nodup_append]
      exact ⟨hnd_p, hnewly_nd, fun a ha b hb hEq => hnewly_disj b hb (hEq ▸ ha)⟩
    have hroot_next : ((root.1.1, root.1.1), 0) ∈
        prev ++ newly.map fun v => ((v, bfsPickParent edges vis v), k + 1) :=
      List.mem_append_left _ hroot_p
    have hent_next : ∀ entry ∈ prev ++ newly.map fun v => ((v, bfsPickParent edges vis v), k + 1),
        entry.1.1 ∈ S ∧ entry.2 ≤ k + 1 ∧
        (entry.2 = 0 ↔ entry.1.1 = root.1.1) ∧
        (entry.1.1 ≠ root.1.1 →
          ∃ pentry ∈ prev ++ newly.map fun v => ((v, bfsPickParent edges vis v), k + 1),
            pentry.1.1 = entry.1.2 ∧ pentry.2 + 1 = entry.2 ∧
            ((entry.1.1, entry.1.2) ∈ edges ∨ (entry.1.2, entry.1.1) ∈ edges)) := by
      intro entry he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨hS, hle, hz, hp⟩ := hent_p entry he
        refine ⟨hS, by omega, hz, fun hne => ?_⟩
        obtain ⟨pe, hpe, h1, h2, h3⟩ := hp hne
        exact ⟨pe, List.mem_append_left _ hpe, h1, h2, h3⟩
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
        have hvS : v ∈ S := (List.mem_filter.mp hv).1
        have hv_nvis : v ∉ vis := hnewly_disj v hv
        have hv_ne_root : v ≠ root.1.1 := fun h => hv_nvis (h ▸ List.mem_map_of_mem hroot_p)
        have hcond := (List.mem_filter.mp hv).2
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          List.any_eq_true] at hcond
        obtain ⟨_, e0, he0E, he0P⟩ := hcond
        have hfind_some : ∃ e, (edges.find? fun e =>
            (decide (e.1 = v) && decide (e.2 ∈ vis)) ||
            (decide (e.2 = v) && decide (e.1 ∈ vis))) = some e := by
          cases hf : edges.find? fun e =>
              (decide (e.1 = v) && decide (e.2 ∈ vis)) ||
              (decide (e.2 = v) && decide (e.1 ∈ vis)) with
          | none =>
            exfalso
            have hfalse := List.find?_eq_none.mp hf e0 he0E
            rw [he0P] at hfalse
            simp at hfalse
          | some e => exact ⟨e, rfl⟩
        obtain ⟨e, he_find⟩ := hfind_some
        have heE : e ∈ edges := List.mem_of_find?_eq_some he_find
        have heP := List.find?_some (p := fun x : ℕ × ℕ =>
          (decide (x.1 = v) && decide (x.2 ∈ vis)) ||
          (decide (x.2 = v) && decide (x.1 ∈ vis))) he_find
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at heP
        have hpick : bfsPickParent edges vis v ∈ vis ∧
            ((v, bfsPickParent edges vis v) ∈ edges ∨ (bfsPickParent edges vis v, v) ∈ edges) := by
          dsimp only [bfsPickParent]
          rw [he_find, Option.getD_some]
          rcases heP with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [ite_eq_left h1]; exact ⟨h2, Or.inl (h1 ▸ heE)⟩
          · by_cases h1' : e.1 = v
            · rw [ite_eq_left h1']; exact ⟨by rw [h1, ← h1']; exact h2, Or.inl (h1' ▸ heE)⟩
            · rw [ite_eq_right h1']; exact ⟨h2, Or.inr (h1 ▸ heE)⟩
        obtain ⟨pe, hpe, hpe_v⟩ := List.mem_map.mp hpick.1
        have hpe_le : pe.2 ≤ k := (hent_p pe hpe).2.1
        have hpe_eq_k : pe.2 = k := by
          by_contra hne_k
          have hpe_lt : pe.2 < k := by omega
          have hpe_S : pe.1.1 ∈ S := (hent_p pe hpe).1
          have hpe_sel : (⟨pe.1.1, hSb _ hpe_S⟩ : Fin D.length) ∈ selectedVerts D S :=
            mem_selectedVerts.mpr hpe_S
          have hv_sel : (⟨v, hSb _ hvS⟩ : Fin D.length) ∈ selectedVerts D S :=
            mem_selectedVerts.mpr hvS
          have hne_u : (⟨⟨pe.1.1, hSb _ hpe_S⟩, hpe_sel⟩ : selectedVerts D S) ≠
              ⟨⟨v, hSb _ hvS⟩, hv_sel⟩ := by
            intro hEq
            have : pe.1.1 = v := congrArg (fun z : selectedVerts D S => z.1.1) hEq
            exact hv_nvis (this ▸ hpe_v ▸ hpick.1)
          have hadj_uv : (edgeListGraph D S edges).Adj
              ⟨⟨pe.1.1, hSb _ hpe_S⟩, hpe_sel⟩ ⟨⟨v, hSb _ hvS⟩, hv_sel⟩ :=
            edgeListGraph_adj.mpr ⟨hne_u, by simpa [hpe_v] using hpick.2.symm⟩
          obtain ⟨ev, hev, hev_v, _⟩ := hadj_p ⟨⟨v, hSb _ hvS⟩, hv_sel⟩
            ⟨⟨pe.1.1, hSb _ hpe_S⟩, hpe_sel⟩ hadj_uv pe hpe rfl hpe_lt
          have hev_v' : ev.1.1 = v := hev_v
          exact hv_nvis (hev_v' ▸ List.mem_map_of_mem hev)
        refine ⟨hvS, le_rfl, by simp [hv_ne_root], fun _ =>
          ⟨pe, List.mem_append_left _ hpe, hpe_v, by omega, hpick.2⟩⟩
    refine ⟨hnd_next, hroot_next, hent_next, ?_⟩
    intro v u huv eu heu heu_v heu_lt
    rcases List.mem_append.mp heu with heu | heu
    · by_cases hlt_k : eu.2 < k
      · obtain ⟨ev, hev, h1, h2⟩ := hadj_p v u huv eu heu heu_v hlt_k
        exact ⟨ev, List.mem_append_left _ hev, h1, h2⟩
      · have heu_k : eu.2 = k := by have := (hent_p eu heu).2.1; omega
        by_cases hv_vis : v.1.1 ∈ vis
        · obtain ⟨ev, hev, hev_v⟩ := List.mem_map.mp hv_vis
          have hle := (hent_p ev hev).2.1
          exact ⟨ev, List.mem_append_left _ hev, hev_v, by omega⟩
        · have hv_new : v.1.1 ∈ newly := by
            refine List.mem_filter.mpr ⟨mem_selectedVerts.mp v.2, ?_⟩
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
              List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq]
            refine ⟨hv_vis, ?_⟩
            have hu_vis : u.1.1 ∈ vis := heu_v ▸ List.mem_map_of_mem heu
            rcases (edgeListGraph_adj.mp huv).2 with h1 | h2
            · exact ⟨(u.1.1, v.1.1), h1, Or.inr ⟨rfl, hu_vis⟩⟩
            · exact ⟨(v.1.1, u.1.1), h2, Or.inl ⟨rfl, hu_vis⟩⟩
          exact ⟨((v.1.1, bfsPickParent edges vis v.1.1), k + 1),
            List.mem_append_right _ (List.mem_map_of_mem hv_new), rfl, by omega⟩
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp heu
      dsimp only at heu_lt
      omega

private theorem find?_eq_some_of_nodup_map {α β : Type*} [DecidableEq β]
    {l : List α} {f : α → β} (hnd : (l.map f).Nodup) {x : α} (hx : x ∈ l) :
    l.find? (fun a => decide (f a = f x)) = some x := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.find?_cons]
    rcases List.mem_cons.mp hx with rfl | hxt
    · simp
    · have hne : f a ≠ f x := fun h => hnd.1 (h ▸ List.mem_map_of_mem hxt)
      simp [hne, ih hnd.2 hxt]

/-- Full specification of `bfsTable` on `(S, edges)` rooted at `root`: `bfsVerts` equals the
reachable component of `root`, `bfsEdges` is a spanning tree of that component whose edges belong
to `edges`, and `bfsDepth (bfsParent v) + 1 = bfsDepth v` for all `v ≠ root`. -/
theorem bfsTable_spec {D : List (List ℕ)} {S : List ℕ} {edges : List (ℕ × ℕ)}
    (hSnd : S.Nodup) (hSb : ∀ v ∈ S, v < D.length) (root : selectedVerts D S) :
    let tbl := bfsTable S edges root.1.1
    (bfsVerts tbl).Nodup ∧
    (∀ v ∈ bfsVerts tbl, v ∈ S) ∧
    (∀ v : selectedVerts D S,
      (v.1 : ℕ) ∈ bfsVerts tbl ↔ (edgeListGraph D S edges).Reachable root v) ∧
    bfsDepth tbl root.1.1 = 0 ∧
    bfsParent tbl root.1.1 = root.1.1 ∧
    (∀ v ∈ bfsVerts tbl, v ≠ root.1.1 →
      bfsParent tbl v ∈ bfsVerts tbl ∧
      bfsDepth tbl (bfsParent tbl v) + 1 = bfsDepth tbl v ∧
      ((v, bfsParent tbl v) ∈ edges ∨ (bfsParent tbl v, v) ∈ edges)) := by
  dsimp only
  let tbl := bfsTable S edges root.1.1
  obtain ⟨hnd, hroot, hent, _⟩ := bfsTable_fold_inv hSnd hSb root S.length
  have hnd' : (tbl.map (·.1.1)).Nodup := hnd
  have hverts_eq : bfsVerts tbl = bfsReach S edges root.1.1 :=
    bfsTable_verts_eq_iter S edges root.1.1 S.length
  have hlookup : ∀ entry ∈ tbl,
      bfsParent tbl entry.1.1 = entry.1.2 ∧ bfsDepth tbl entry.1.1 = entry.2 := by
    intro entry he
    have hf := find?_eq_some_of_nodup_map (f := fun e : (ℕ × ℕ) × ℕ => e.1.1) hnd' he
    exact ⟨by dsimp only [bfsParent]; rw [hf, Option.getD_some],
      by dsimp only [bfsDepth]; rw [hf, Option.getD_some]⟩
  refine ⟨hnd', fun v hv => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
      exact (hent e he).1,
    fun v => by rw [hverts_eq]; exact mem_bfsReach_iff_reachable hSb root v,
    (hlookup _ hroot).2, (hlookup _ hroot).1, ?_⟩
  intro v hv hne
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
  obtain ⟨pe, hpe_mem, hpe_v, hpe_d, hpe_e⟩ := (hent e he).2.2.2 hne
  have h1 := hlookup e he
  have h2 := hlookup pe hpe_mem
  refine ⟨h1.1 ▸ hpe_v ▸ List.mem_map_of_mem hpe_mem, ?_, ?_⟩
  · rw [h1.1, ← hpe_v, h2.2, h1.2, hpe_d]
  · rw [h1.1]; exact hpe_e

/-- The BFS edges form a tree on `bfsVerts (bfsTable S edges root)`. -/
theorem isTree_bfsEdges {D : List (List ℕ)} {S : List ℕ} {edges : List (ℕ × ℕ)}
    (hSnd : S.Nodup) (hSb : ∀ v ∈ S, v < D.length) (root : selectedVerts D S) :
    (edgeListGraph D (bfsVerts (bfsTable S edges root.1.1))
      (bfsEdges (bfsTable S edges root.1.1) root.1.1)).IsTree := by
  let tbl := bfsTable S edges root.1.1
  obtain ⟨hnd, hsub, hreach, _, _, hstep⟩ := bfsTable_spec hSnd hSb root
  have hroot_mem : root.1 ∈ selectedVerts D (bfsVerts tbl) :=
    mem_selectedVerts.mpr ((hreach root).mpr (SimpleGraph.Reachable.refl _))
  let r0 : selectedVerts D (bfsVerts tbl) := ⟨root.1, hroot_mem⟩
  let par : selectedVerts D (bfsVerts tbl) → selectedVerts D (bfsVerts tbl) := fun x =>
    if h : x.1.1 = root.1.1 then r0
    else
      have hp_mem : bfsParent tbl x.1.1 ∈ bfsVerts tbl :=
        (hstep x.1.1 (mem_selectedVerts.mp x.2) h).1
      ⟨⟨bfsParent tbl x.1.1, hSb _ (hsub _ hp_mem)⟩, mem_selectedVerts.mpr hp_mem⟩
  have hpar_tree : (SimpleGraph.parentGraph par).IsTree := by
    refine isTree_parentGraph_of_rank_lt r0 par (fun x => bfsDepth tbl x.1.1)
      (by simp [par, r0]) (fun x hx => ?_)
    have hne : x.1.1 ≠ root.1.1 := fun h => hx (Subtype.ext (Fin.ext h))
    simp only [par, dite_eq_right hne]
    have hd : bfsDepth tbl (bfsParent tbl x.1.1) + 1 = bfsDepth tbl x.1.1 :=
      (hstep x.1.1 (mem_selectedVerts.mp x.2) hne).2.1
    omega
  have hEq : edgeListGraph D (bfsVerts tbl) (bfsEdges tbl root.1.1) =
      SimpleGraph.parentGraph par := by
    have hnd_t : (tbl.map (·.1.1)).Nodup := hnd
    have hmem_e : ∀ u v : selectedVerts D (bfsVerts tbl),
        (u.1.1, v.1.1) ∈ bfsEdges tbl root.1.1 ↔ u ≠ r0 ∧ par u = v := by
      intro u v
      simp only [bfsEdges, List.mem_map, List.mem_filter, Bool.not_eq_true',
        decide_eq_false_iff_not]
      constructor
      · rintro ⟨e, ⟨he_tbl, he_ne⟩, hpair⟩
        injection hpair with h1 h2
        have hf := find?_eq_some_of_nodup_map (f := fun z : (ℕ × ℕ) × ℕ => z.1.1) hnd_t he_tbl
        have hp_eq : bfsParent tbl u.1.1 = v.1.1 := by
          dsimp only [bfsParent]; rw [← h1, hf, Option.getD_some, h2]
        have hu_ne : u ≠ r0 := fun h => he_ne (h1.trans (congrArg (fun z => z.1.1) h))
        have hu_ne_n : u.1.1 ≠ root.1.1 := fun h => hu_ne (Subtype.ext (Fin.ext h))
        refine ⟨hu_ne, Subtype.ext (Fin.ext ?_)⟩
        simp [par, hu_ne_n, hp_eq]
      · rintro ⟨hu_ne, hpar_eq⟩
        have hu_ne_n : u.1.1 ≠ root.1.1 := fun h => hu_ne (Subtype.ext (Fin.ext h))
        obtain ⟨e, he_tbl, he1⟩ := List.mem_map.mp (mem_selectedVerts.mp u.2)
        have hf := find?_eq_some_of_nodup_map (f := fun z : (ℕ × ℕ) × ℕ => z.1.1) hnd_t he_tbl
        have hp_eq : bfsParent tbl u.1.1 = e.1.2 := by
          dsimp only [bfsParent]; rw [← he1, hf, Option.getD_some]
        have hv_eq : e.1.2 = v.1.1 := by
          have := congrArg (fun z : selectedVerts D (bfsVerts tbl) => z.1.1) hpar_eq
          simp only [par, dite_eq_right hu_ne_n] at this
          omega
        exact ⟨e, ⟨he_tbl, by omega⟩, Prod.ext he1 hv_eq⟩
    ext x y
    simp only [edgeListGraph_adj, SimpleGraph.parentGraph_adj, hmem_e]
    constructor
    · rintro ⟨hne, ⟨_, h1⟩ | ⟨_, h2⟩⟩
      · exact ⟨hne, Or.inl h1⟩
      · exact ⟨hne, Or.inr h2⟩
    · rintro ⟨hne, h1 | h2⟩
      · refine ⟨hne, Or.inl ⟨fun hx => hne ?_, h1⟩⟩
        rw [hx, ← h1, hx]; simp [par, r0]
      · refine ⟨hne, Or.inr ⟨fun hy => hne ?_, h2⟩⟩
        rw [hy, ← h2, hy]; simp [par, r0]
  rw [hEq]
  exact hpar_tree

/-- On an existing tree `T = edgeListGraph D S edges`, `bfsTable` recovers the exact `hT.parent`
and `rootedDepth`. -/
theorem bfsTable_eq_tree_parent_depth {D : List (List ℕ)} {S : List ℕ} {edges : List (ℕ × ℕ)}
    (hSnd : S.Nodup) (hSb : ∀ v ∈ S, v < D.length) (root : selectedVerts D S)
    (hT : (edgeListGraph D S edges).IsTree) :
    let tbl := bfsTable S edges root.1.1
    (∀ x : selectedVerts D S, (x.1 : ℕ) ∈ bfsVerts tbl) ∧
    (∀ x : selectedVerts D S, bfsDepth tbl x.1.1 = rootedDepth hT root x) ∧
    (∀ x : selectedVerts D S, bfsParent tbl x.1.1 = (hT.parent root x).1.1) := by
  dsimp only
  let tbl := bfsTable S edges root.1.1
  obtain ⟨_, hsub, hreach, hd0, hp0, hstep⟩ := bfsTable_spec hSnd hSb root
  have hmem_all : ∀ x : selectedVerts D S, (x.1 : ℕ) ∈ bfsVerts tbl := fun x =>
    (hreach x).mpr (hT.connected root x)
  have hpar_adj : ∀ x : selectedVerts D S, x ≠ root →
      ∃ y : selectedVerts D S, y.1.1 = bfsParent tbl x.1.1 ∧
        (edgeListGraph D S edges).Adj x y ∧ bfsDepth tbl y.1.1 + 1 = bfsDepth tbl x.1.1 := by
    intro x hx
    have hne : x.1.1 ≠ root.1.1 := fun h => hx (Subtype.ext (Fin.ext h))
    obtain ⟨hp_mem, hp_d, hp_e⟩ := hstep x.1.1 (hmem_all x) hne
    let y : selectedVerts D S :=
      ⟨⟨bfsParent tbl x.1.1, hSb _ (hsub _ hp_mem)⟩, mem_selectedVerts.mpr (hsub _ hp_mem)⟩
    have hxy_ne : x ≠ y := fun h => by
      have : x.1.1 = y.1.1 := congrArg (fun z : selectedVerts D S => z.1.1) h
      dsimp only [y] at this; rw [← this] at hp_d; omega
    exact ⟨y, rfl, edgeListGraph_adj.mpr ⟨hxy_ne, hp_e⟩, hp_d⟩
  have hboth : ∀ d, ∀ x : selectedVerts D S, bfsDepth tbl x.1.1 = d →
      bfsDepth tbl x.1.1 = rootedDepth hT root x ∧
      bfsParent tbl x.1.1 = (hT.parent root x).1.1 := by
    intro d
    induction d with
    | zero =>
      intro x hx
      by_cases hxr : x = root
      · subst hxr
        exact ⟨by rw [hd0, rootedDepth_self], by rw [hp0, SimpleGraph.IsTree.parent_self]⟩
      · exfalso
        obtain ⟨_, _, _, hyd⟩ := hpar_adj x hxr
        omega
    | succ d ih =>
      intro x hx
      have hxr : x ≠ root := fun h => by
        subst h
        change bfsDepth (bfsTable S edges x.1.1) x.1.1 = d + 1 at hx
        omega
      obtain ⟨y, hy_eq, hxy, hyd⟩ := hpar_adj x hxr
      obtain ⟨hy_depth, hy_par_eq⟩ := ih y (by omega)
      have hne_par_y : hT.parent root y ≠ x := by
        intro hEq
        by_cases hyr : y = root
        · subst hyr; rw [SimpleGraph.IsTree.parent_self] at hEq; exact hxr hEq.symm
        · have hne_yn : y.1.1 ≠ root.1.1 := fun h => hyr (Subtype.ext (Fin.ext h))
          have hdy : bfsDepth tbl (bfsParent tbl y.1.1) + 1 = bfsDepth tbl y.1.1 :=
            (hstep y.1.1 (hmem_all y) hne_yn).2.1
          have hx_eq_py : bfsParent tbl y.1.1 = x.1.1 := hy_par_eq.trans (congrArg (·.1.1) hEq)
          rw [hx_eq_py] at hdy
          omega
      have hy_par : hT.parent root x = y := by
        rcases (hT.adj_iff_parent root).mp hxy with ⟨_, h1⟩ | ⟨_, h2⟩
        · exact h1
        · exact absurd h2 hne_par_y
      have hx_depth : rootedDepth hT root x = d + 1 := by
        have h1 := rootedDepth_parent hT root hxr
        rw [hy_par, ← hy_depth] at h1
        omega
      exact ⟨by omega, by rw [hy_par, hy_eq]⟩
  exact ⟨hmem_all, fun x => (hboth _ x rfl).1, fun x => (hboth _ x rfl).2⟩


end Papers.arxiv_2111_05780
