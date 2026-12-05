module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Breen-McKay, Brian Lavallee, Blair
   D. Sullivan, "Hardness of the Generalized Coloring Numbers", arXiv:2112.10562,
   https://arxiv.org/abs/2112.10562, DOI: https://doi.org/10.1016/j.ejc.2023.103709. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import PaperLib.Combinatorics.SimpleGraph.GeneralizedColoring.DvorakBounds
public import PaperLib.Computability.Complexity.ExactKSAT
public import PaperLib.Computability.Complexity.ParaNP
public import PaperLib.Computability.Complexity.TwoClauseSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen

/-!
# Section 2: Preliminaries

This module formalizes Section 2 (and Figure 1) of Breen-McKay, Lavallee, and Sullivan,
*Hardness of the Generalized Coloring Numbers* (`arXiv:2112.10562`):

- **Definition 2.1 (`def:prefix_order`)**: prefix orders (`IsPrefixOrder`, plus the literal
  four-axiom downward-total strict partial order `IsLiteralPrefixOrder`), ordered vertices
  (`IsOrdered`), and unordered vertices (`IsUnordered`).
- **Definition 2.2 (`def:reachable`)**: $r$-qualifying and weak $r$-qualifying paths
  (`IsQualifyingPath`, `IsWeakQualifyingPath`), $r$-reachability and weak $r$-reachability sets
  (`reachSet`, `weakReachSet`), inclusion `IsQualifyingPath.isWeakQualifyingPath` under
  `IsPrefixOrder`, plus the 3-vertex path counterexample
  `exists_counterexample_qualifying_not_weak_literal` showing that the literal four-axiom
  predicate in Definition 2.1 permits disjoint chains violating the inclusion note at line 40.
- **Figure 1 (`fig:linorderex`)**: the 11-vertex example graph `fig1Graph` and exact verification
  of all six reachability sets `R_r(v_4, G_σ)` and `W_r(v_4, G_σ)` for `r ∈ {1, 2, 3}`
  (`fig1_reach_and_weakReach`).
- **Definition 2.3 (`def:colnum`)**: ordered and graph-level $r$-coloring and weak $r$-coloring
  numbers (`orderedCol`, `orderedWcol`, `col`, `wcol`), exact agreement with left-to-right
  minimization over total orders (`col_eq_sInf_orderedCol`, `wcol_eq_sInf_orderedWcol`), and
  degeneracy identity at `r = 1` (`col_one_eq_degeneracy`, `wcol_one_eq_degeneracy`).
- **Decision and optimization problems**: `OrderableInstance`, `encOrderable`, `ROrderable`,
  `WeakROrderable` (with NP and `ParaNP` membership for every `r : ℕ`), `minROrderability`,
  `minWeakROrderability`, `ExactRSAT` (NP-complete for `r ≥ 3`), and `TwoClause3SAT` /
  `AtMostThreeTwoClause3SAT` (NP-complete, together with the explicit 7-clause padding gadget).
-/

public section

namespace Papers.arxiv_2112_10562

open _root_.SimpleGraph PaperLib.SimpleGraph PaperLib.Computability Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Finset

/-! ### Definition 2.1: Prefix orders (literal and repaired) -/

/-- The literal four-axiom predicate listed in Definition 2.1 (`sections/preliminaries.tex:7-28`):
an irreflexive, asymmetric, transitive, downward-total relation on `V`. Any linear-initial-segment
prefix order satisfies these axioms (`isLiteralPrefixOrder_of_isPrefixOrder`), whereas disjoint
chains satisfy `IsLiteralPrefixOrder` without being prefix of a single total order. -/
structure IsLiteralPrefixOrder {V : Type*} (lt : V → V → Prop) : Prop where
  /-- Irreflexivity: `¬ lt a a`. -/
  irrefl : ∀ a, ¬ lt a a
  /-- Asymmetry: `lt a b → ¬ lt b a`. -/
  asym : ∀ {a b}, lt a b → ¬ lt b a
  /-- Transitivity: `lt a b → lt b c → lt a c`. -/
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  /-- Downward totality: distinct strict predecessors of `c` are comparable. -/
  downward_total : ∀ {a b c}, lt a c → lt b c → a ≠ b → lt a b ∨ lt b a

/-- Prefix order on a vertex type `V` (Definition 2.1 repaired to match the incomplete-total-order
specification in `sections/preliminaries.tex:30`): a strict partial order whose ordered elements
form a linearly ordered initial segment strictly preceding all unordered elements. -/
abbrev IsPrefixOrder {V : Type*} (lt : V → V → Prop) : Prop :=
  PaperLib.SimpleGraph.IsPrefixOrder lt

/-- An element `a : V` is ordered under `lt` if `∃ b, lt a b` (Definition 2.1). -/
abbrev IsOrdered {V : Type*} (lt : V → V → Prop) (a : V) : Prop :=
  PaperLib.SimpleGraph.IsOrderedRel lt a

/-- An element `a : V` is unordered under `lt` if no `b` satisfies `lt a b` (Definition 2.1). -/
abbrev IsUnordered {V : Type*} (lt : V → V → Prop) (a : V) : Prop :=
  PaperLib.SimpleGraph.IsUnorderedRel lt a

/-- Every `IsPrefixOrder` satisfies all four axioms of `IsLiteralPrefixOrder`. -/
theorem isLiteralPrefixOrder_of_isPrefixOrder {V : Type*} (lt : V → V → Prop)
    [IsPrefixOrder lt] : IsLiteralPrefixOrder lt where
  irrefl := PaperLib.SimpleGraph.IsPrefixOrder.irrefl
  asym := PaperLib.SimpleGraph.IsPrefixOrder.asym
  trans := PaperLib.SimpleGraph.IsPrefixOrder.trans
  downward_total := PaperLib.SimpleGraph.IsPrefixOrder.downward_total

/-! ### Definition 2.2: Qualifying paths, reachability sets, and disjoint-chain counterexample -/

/-- Left-to-right $r$-qualifying path in `G` under `lt` (Definition 2.2). -/
abbrev IsQualifyingPath {V : Type*} (G : SimpleGraph V) (lt : V → V → Prop) (r : ℕ) {u v : V}
    (p : G.Walk u v) : Prop :=
  PaperLib.SimpleGraph.IsQualifyingPath G lt r p

/-- Left-to-right weak $r$-qualifying path in `G` under `lt` (Definition 2.2). -/
abbrev IsWeakQualifyingPath {V : Type*} (G : SimpleGraph V) (lt : V → V → Prop) (r : ℕ) {u v : V}
    (p : G.Walk u v) : Prop :=
  PaperLib.SimpleGraph.IsWeakQualifyingPath G lt r p

/-- The set `R_r(u, G_σ)` of vertices $r$-reachable from `u` in `G` under `lt` (Definition 2.2). -/
abbrev reachSet {V : Type*} (G : SimpleGraph V) (lt : V → V → Prop) (r : ℕ) (u : V) : Set V :=
  PaperLib.SimpleGraph.prefixReachSet G lt r u

/-- The set `W_r(u, G_σ)` of vertices weakly $r$-reachable from `u` in `G` under `lt`
(Definition 2.2). -/
abbrev weakReachSet {V : Type*} (G : SimpleGraph V) (lt : V → V → Prop) (r : ℕ) (u : V) : Set V :=
  PaperLib.SimpleGraph.prefixWeakReachSet G lt r u

/-- Under any `IsPrefixOrder`, every $r$-qualifying path is also a weak $r$-qualifying path
(Definition 2.2, `sections/preliminaries.tex:40`). -/
theorem isWeakQualifyingPath_of_isQualifyingPath {V : Type*} {G : SimpleGraph V}
    {lt : V → V → Prop} [IsPrefixOrder lt] {r : ℕ} {u v : V} {p : G.Walk u v}
    (hp : IsQualifyingPath G lt r p) : IsWeakQualifyingPath G lt r p :=
  hp.isWeakQualifyingPath

/-- Counterexample showing that under the literal four-axiom predicate `IsLiteralPrefixOrder`
(`sections/preliminaries.tex:7-28`), an $r$-qualifying path need not be a weak $r$-qualifying path
(`sections/preliminaries.tex:40`): on the 3-vertex path `0 — 1 — 2` with the single comparison
`1 <_σ 0` (leaving `2` incomparable with `1`), the path `(0, 1, 2)` is `2`-qualifying from `0` to
`2` (`2 ≮_σ 0` and `1 <_σ 0`) but not weak `2`-qualifying (`1 ≮_σ 2`), so `2 ∈ R_2(0) \ W_2(0)`. -/
theorem exists_counterexample_qualifying_not_weak_literal :
    ∃ (G : SimpleGraph (Fin 3)) (lt : Fin 3 → Fin 3 → Prop) (p : G.Walk 0 2),
      IsLiteralPrefixOrder lt ∧ IsQualifyingPath G lt 2 p ∧ ¬ IsWeakQualifyingPath G lt 2 p ∧
      (2 : Fin 3) ∈ reachSet G lt 2 0 ∧ (2 : Fin 3) ∉ weakReachSet G lt 2 0 := by
  let G : SimpleGraph (Fin 3) :=
    SimpleGraph.fromRel fun a b : Fin 3 ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
  let lt : Fin 3 → Fin 3 → Prop := fun a b ↦ a = 1 ∧ b = 0
  have h01 : G.Adj 0 1 := by simp [G, SimpleGraph.fromRel_adj]
  have h12 : G.Adj 1 2 := by simp [G, SimpleGraph.fromRel_adj]
  let p : G.Walk 0 2 := Walk.cons h01 (Walk.cons h12 Walk.nil)
  have hlit : IsLiteralPrefixOrder lt :=
    ⟨by intro a ⟨h1, h0⟩; exact absurd (h1.symm.trans h0) (by decide),
     by intro a b ⟨ha, hb⟩ ⟨hb', _⟩; exact absurd (hb.symm.trans hb') (by decide),
     by intro a b c ⟨_, hb⟩ ⟨hb', _⟩; exact absurd (hb.symm.trans hb') (by decide),
     by intro a b c ⟨ha, _⟩ ⟨hb, _⟩ hne; exact (hne (ha.trans hb.symm)).elim⟩
  have hp_path : p.IsPath := by
    refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp)) ?_
    simp
  have hqual : IsQualifyingPath G lt 2 p := by
    refine ⟨by decide, hp_path, by simp [p], by simp [lt], fun x hx hx0 hx2 ↦ ?_⟩
    simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact (hx0 rfl).elim
    · exact ⟨rfl, rfl⟩
    · exact (hx2 rfl).elim
  have hnweak : ¬ IsWeakQualifyingPath G lt 2 p := fun hw ↦
    (hw.2.2.2.2 1 (by simp [p]) (by decide) (by decide)).2 |> fun h ↦ absurd h (by decide)
  have hnotW : (2 : Fin 3) ∉ weakReachSet G lt 2 0 := by
    rintro ⟨q, _, hqp, hql, _, hqi⟩
    have hnot02 : ¬ G.Adj 0 2 := by simp [G, SimpleGraph.fromRel_adj]
    match q with
    | Walk.cons hadj₁ Walk.nil => exact hnot02 hadj₁
    | Walk.cons (v := m) hadj₁ (Walk.cons hadj₂ q') =>
      have hm1 : m = 1 := by
        fin_cases m
        · exact (G.ne_of_adj hadj₁ rfl).elim
        · rfl
        · exact (hnot02 hadj₁).elim
      subst hm1
      have h1lt2 := hqi 1 (by simp) (by decide) (by decide)
      exact absurd h1lt2.2 (by decide)
  exact ⟨G, lt, p, hlit, hqual, hnweak, ⟨p, hqual⟩, hnotW⟩

/-! ### Figure 1: Explicit 11-vertex reachability comparison -/

private def fig1Edge (a b : Fin 11) : Prop :=
  a.1 + 1 = b.1 ∨ (a = 0 ∧ (b = 4 ∨ b = 7 ∨ b = 9)) ∨ (a = 1 ∧ b = 6) ∨ (a = 4 ∧ b = 8)

/-- The 11-vertex graph `G` on `v_0, …, v_{10}` (`Fin 11`) from Figure 1
(`figures/linorderex.tex`). -/
def fig1Graph : SimpleGraph (Fin 11) :=
  SimpleGraph.fromRel fig1Edge

private lemma fig1_adj_iff (a b : Fin 11) :
    fig1Graph.Adj a b ↔ fig1Edge a b ∨ fig1Edge b a := by
  simp only [fig1Graph, SimpleGraph.fromRel_adj]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  simp [fig1Edge] at h
  omega

/-- Complete verification of all six reachability entries in Figure 1
(`figures/linorderex.tex:55-57`) at vertex `v_4` (`4 : Fin 11`) under `v_0 < v_1 < ⋯ < v_{10}`:
- `R_1(v_4) = {v_5, v_8}` and `W_1(v_4) = {v_5, v_8}`,
- `R_2(v_4) = {v_5, v_7, v_8, v_9}` and `W_2(v_4) = {v_5, v_6, v_7, v_8, v_9}`,
- `R_3(v_4) = {v_5, v_6, v_7, v_8, v_9}` and `W_3(v_4) = {v_5, v_6, v_7, v_8, v_9, v_{10}}`. -/
theorem fig1_reach_and_weakReach :
    reachSet fig1Graph (· < ·) 1 4 = {5, 8} ∧
    weakReachSet fig1Graph (· < ·) 1 4 = {5, 8} ∧
    reachSet fig1Graph (· < ·) 2 4 = {5, 7, 8, 9} ∧
    weakReachSet fig1Graph (· < ·) 2 4 = {5, 6, 7, 8, 9} ∧
    reachSet fig1Graph (· < ·) 3 4 = {5, 6, 7, 8, 9} ∧
    weakReachSet fig1Graph (· < ·) 3 4 = {5, 6, 7, 8, 9, 10} := by
  have hadj : ∀ a b : Fin 11, fig1Edge a b → fig1Graph.Adj a b :=
    fun a b h ↦ (fig1_adj_iff a b).mpr (Or.inl h)
  have h45 : fig1Graph.Adj 4 5 := hadj 4 5 (by simp [fig1Edge])
  have h56 : fig1Graph.Adj 5 6 := hadj 5 6 (by simp [fig1Edge])
  have h48 : fig1Graph.Adj 4 8 := hadj 4 8 (by simp [fig1Edge])
  have h04 : fig1Graph.Adj 4 0 := (hadj 0 4 (by simp [fig1Edge])).symm
  have h01 : fig1Graph.Adj 0 1 := hadj 0 1 (by simp [fig1Edge])
  have h07 : fig1Graph.Adj 0 7 := hadj 0 7 (by simp [fig1Edge])
  have h09 : fig1Graph.Adj 0 9 := hadj 0 9 (by simp [fig1Edge])
  have h16 : fig1Graph.Adj 1 6 := hadj 1 6 (by simp [fig1Edge])
  have h9_10 : fig1Graph.Adj 9 10 := hadj 9 10 (by simp [fig1Edge])
  have hR1 : reachSet fig1Graph (· < ·) 1 4 = {5, 8} := by
    rw [reachSet, prefixReachSet_one_eq]
    ext v
    fin_cases v <;> simp [fig1_adj_iff, fig1Edge]
  have hW1 : weakReachSet fig1Graph (· < ·) 1 4 = {5, 8} := by
    rw [weakReachSet, prefixWeakReachSet_one_eq]
    exact hR1
  have h5R1 : (5 : Fin 11) ∈ reachSet fig1Graph (· < ·) 1 4 := by simp [hR1]
  have h8R1 : (8 : Fin 11) ∈ reachSet fig1Graph (· < ·) 1 4 := by simp [hR1]
  have h7R2 : (7 : Fin 11) ∈ reachSet fig1Graph (· < ·) 2 4 :=
    mem_prefixReachSet_of_walk (by decide) (by decide)
      (Walk.cons h04 (Walk.cons h07 Walk.nil)) (by simp) fun x hx h1 h2 ↦ by
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        rcases hx with rfl | rfl | rfl <;> first | contradiction | decide
  have h9R2 : (9 : Fin 11) ∈ reachSet fig1Graph (· < ·) 2 4 :=
    mem_prefixReachSet_of_walk (by decide) (by decide)
      (Walk.cons h04 (Walk.cons h09 Walk.nil)) (by simp) fun x hx h1 h2 ↦ by
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        rcases hx with rfl | rfl | rfl <;> first | contradiction | decide
  have h6W2 : (6 : Fin 11) ∈ weakReachSet fig1Graph (· < ·) 2 4 :=
    mem_prefixWeakReachSet_of_walk (by decide) (by decide)
      (Walk.cons h45 (Walk.cons h56 Walk.nil)) (by simp) fun x hx h1 h2 ↦ by
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        rcases hx with rfl | rfl | rfl <;> first | contradiction | decide
  have h6R3 : (6 : Fin 11) ∈ reachSet fig1Graph (· < ·) 3 4 :=
    mem_prefixReachSet_of_walk (by decide) (by decide)
      (Walk.cons h04 (Walk.cons h01 (Walk.cons h16 Walk.nil))) (by simp) fun x hx h1 h2 ↦ by
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> first | contradiction | decide
  have h10W3 : (10 : Fin 11) ∈ weakReachSet fig1Graph (· < ·) 3 4 :=
    mem_prefixWeakReachSet_of_walk (by decide) (by decide)
      (Walk.cons h04 (Walk.cons h09 (Walk.cons h9_10 Walk.nil))) (by simp) fun x hx h1 h2 ↦ by
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> first | contradiction | decide
  have h10_pred : ∀ u : Fin 11, fig1Graph.Adj u 10 → u = 9 := by
    intro u hu; fin_cases u <;> simp [fig1_adj_iff, fig1Edge] at hu ⊢
  have h6_pred_lt4 : ∀ u : Fin 11, u < 4 → fig1Graph.Adj u 6 → u = 1 := by
    intro u hlt hu; fin_cases u <;> simp [fig1_adj_iff, fig1Edge] at hlt hu ⊢
  have hnot10R3 : (10 : Fin 11) ∉ reachSet fig1Graph (· < ·) 3 4 := by
    rintro ⟨p, hne, _, _, _, hint⟩
    have hpos : 0 < p.length := Nat.pos_of_ne_zero fun h0 ↦ hne (Walk.eq_of_length_eq_zero h0)
    let u := p.getVert (p.length - 1)
    have hadju : fig1Graph.Adj u 10 := by
      have h := p.adj_getVert_succ (by omega : p.length - 1 < p.length)
      rwa [show p.length - 1 + 1 = p.length by omega, Walk.getVert_length] at h
    have hu9 : u = 9 := h10_pred u hadju
    have hlt := hint u (p.getVert_mem_support _) (by rw [hu9]; decide) (by rw [hu9]; decide)
    rw [hu9] at hlt
    exact absurd hlt (by decide)
  have hnot10W2 : (10 : Fin 11) ∉ weakReachSet fig1Graph (· < ·) 2 4 := by
    rintro ⟨p, _, _, hlen, _, _⟩
    match p with
    | Walk.cons h1 Walk.nil => exact absurd (h10_pred 4 h1) (by decide)
    | Walk.cons (v := m) h1 (Walk.cons h2 Walk.nil) =>
      obtain rfl := h10_pred m h2
      simp [fig1_adj_iff, fig1Edge] at h1
    | Walk.cons _ (Walk.cons _ (Walk.cons _ _)) => simp at hlen
  have hnot6R2 : (6 : Fin 11) ∉ reachSet fig1Graph (· < ·) 2 4 := by
    rintro ⟨p, _, _, hlen, _, hint⟩
    match p with
    | Walk.cons h1 Walk.nil => simp [fig1_adj_iff, fig1Edge] at h1
    | Walk.cons (v := m) h1 (Walk.cons h2 Walk.nil) =>
      have hm : m < 4 := hint m (by simp) (fun h ↦ fig1Graph.ne_of_adj h1 h.symm)
        (fun h ↦ fig1Graph.ne_of_adj h2 h)
      obtain rfl := h6_pred_lt4 m hm h2
      simp [fig1_adj_iff, fig1Edge] at h1
    | Walk.cons _ (Walk.cons _ (Walk.cons _ _)) => simp at hlen
  have hgt4 : ∀ {r : ℕ} {v : Fin 11}, v ∈ weakReachSet fig1Graph (· < ·) r 4 → 4 < v := by
    rintro r v ⟨_, hne, _, _, hnv, _⟩
    omega
  have hR2 : reachSet fig1Graph (· < ·) 2 4 = {5, 7, 8, 9} := by
    ext v
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · have h4v : 4 < v.1 := hgt4 (prefixReachSet_subset_prefixWeakReachSet fig1Graph (· < ·) 2 4 hv)
      have hv11 := v.2
      have hn10 : v.1 ≠ 10 := fun h ↦ hnot10R3
        (prefixReachSet_mono_radius _ _ (show 2 ≤ 3 by omega) 4 ((Fin.ext h : v = 10) ▸ hv))
      have hn6 : v.1 ≠ 6 := fun h ↦ hnot6R2 ((Fin.ext h : v = 6) ▸ hv)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
      change v.1 = 5 ∨ v.1 = 7 ∨ v.1 = 8 ∨ v.1 = 9
      omega
    · rcases hv with rfl | rfl | rfl | rfl
      · exact prefixReachSet_mono_radius _ _ (by omega) 4 h5R1
      · exact h7R2
      · exact prefixReachSet_mono_radius _ _ (by omega) 4 h8R1
      · exact h9R2
  have hW2 : weakReachSet fig1Graph (· < ·) 2 4 = {5, 6, 7, 8, 9} := by
    ext v
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · have h4v : 4 < v.1 := hgt4 hv
      have hv11 := v.2
      have hn10 : v.1 ≠ 10 := fun h ↦ hnot10W2 ((Fin.ext h : v = 10) ▸ hv)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
      change v.1 = 5 ∨ v.1 = 6 ∨ v.1 = 7 ∨ v.1 = 8 ∨ v.1 = 9
      omega
    · have hRsub := prefixReachSet_subset_prefixWeakReachSet fig1Graph (· < ·) 2 4
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact hRsub (by simp [hR2])
      · exact h6W2
      · exact hRsub (by simp [hR2])
      · exact hRsub (by simp [hR2])
      · exact hRsub (by simp [hR2])
  have hR3 : reachSet fig1Graph (· < ·) 3 4 = {5, 6, 7, 8, 9} := by
    ext v
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · have h4v : 4 < v.1 := hgt4 (prefixReachSet_subset_prefixWeakReachSet fig1Graph (· < ·) 3 4 hv)
      have hv11 := v.2
      have hn10 : v.1 ≠ 10 := fun h ↦ hnot10R3 ((Fin.ext h : v = 10) ▸ hv)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
      change v.1 = 5 ∨ v.1 = 6 ∨ v.1 = 7 ∨ v.1 = 8 ∨ v.1 = 9
      omega
    · have hsub := prefixReachSet_mono_radius fig1Graph (· < ·) (r₁ := 2) (r₂ := 3) (by omega) 4
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact hsub (by simp [hR2])
      · exact h6R3
      · exact hsub (by simp [hR2])
      · exact hsub (by simp [hR2])
      · exact hsub (by simp [hR2])
  have hW3 : weakReachSet fig1Graph (· < ·) 3 4 = {5, 6, 7, 8, 9, 10} := by
    ext v
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · have h4v : 4 < v.1 := hgt4 hv
      have hv11 := v.2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
      change v.1 = 5 ∨ v.1 = 6 ∨ v.1 = 7 ∨ v.1 = 8 ∨ v.1 = 9 ∨ v.1 = 10
      omega
    · have hRsub := prefixReachSet_subset_prefixWeakReachSet fig1Graph (· < ·) 3 4
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hRsub (by simp [hR3])
      · exact hRsub (by simp [hR3])
      · exact hRsub (by simp [hR3])
      · exact hRsub (by simp [hR3])
      · exact hRsub (by simp [hR3])
      · exact h10W3
  exact ⟨hR1, hW1, hR2, hW2, hR3, hW3⟩

/-! ### Definition 2.3: Generalized coloring numbers -/

/-- Ordered $r$-coloring number `col_r(G_σ) = max_{u ∈ V} |R_r(u, G_σ)|` (Definition 2.3). -/
noncomputable abbrev orderedCol {V : Type*} [Fintype V] (G : SimpleGraph V) (lt : V → V → Prop)
    (r : ℕ) : ℕ :=
  PaperLib.SimpleGraph.prefixCol G lt r

/-- Ordered weak $r$-coloring number `wcol_r(G_σ) = max_{u ∈ V} |W_r(u, G_σ)|` (Definition 2.3). -/
noncomputable abbrev orderedWcol {V : Type*} [Fintype V] (G : SimpleGraph V) (lt : V → V → Prop)
    (r : ℕ) : ℕ :=
  PaperLib.SimpleGraph.prefixWcol G lt r

/-- The $r$-coloring number `col_r(G)` of a finite simple graph `G` (Definition 2.3). -/
noncomputable abbrev col {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) : ℕ :=
  G.strongColoringNumber r

/-- The weak $r$-coloring number `wcol_r(G)` of a finite simple graph `G` (Definition 2.3). -/
noncomputable abbrev wcol {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) : ℕ :=
  G.weakColoringNumber r

/-- Exact agreement of `col G r` with Definition 2.3 (`min_{σ ∈ Π} max_{u ∈ V} |R_r(u, G_σ)|`). -/
theorem col_eq_sInf_orderedCol {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    col G r = sInf {k : ℕ | ∃ σ : LinearOrder V, orderedCol G σ.lt r ≤ k} :=
  strongColoringNumber_eq_sInf_prefixCol G r

/-- Exact agreement of `wcol G r` with Definition 2.3
(`min_{σ ∈ Π} max_{u ∈ V} |W_r(u, G_σ)|`). -/
theorem wcol_eq_sInf_orderedWcol {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    wcol G r = sInf {k : ℕ | ∃ σ : LinearOrder V, orderedWcol G σ.lt r ≤ k} :=
  weakColoringNumber_eq_sInf_prefixWcol G r

/-- At radius `r = 1`, `col_1(G)` equals the degeneracy of `G`
(`sections/preliminaries.tex:67`). -/
theorem col_one_eq_degeneracy {V : Type*} [Fintype V] (G : SimpleGraph V) :
    col G 1 = G.degeneracy :=
  G.strongColoringNumber_one_eq_degeneracy

/-- At radius `r = 1`, `wcol_1(G)` equals the degeneracy of `G`
(`sections/preliminaries.tex:67`). -/
theorem wcol_one_eq_degeneracy {V : Type*} [Fintype V] (G : SimpleGraph V) :
    wcol G 1 = G.degeneracy :=
  G.weakColoringNumber_one_eq_degeneracy

/-! ### Decision and optimization problems: `r-Orderable` and `Weak r-Orderable` -/

/-- Input instance `(G, k)` of `r-Orderable` and `Weak r-Orderable`
(`sections/preliminaries.tex:70-78`). -/
@[ext]
structure OrderableInstance where
  /-- The input graph `G = (V, E)`. -/
  graph : Graph
  /-- The target upper bound `k ∈ ℕ`. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Canonical binary encoding of `OrderableInstance`. -/
enc_structure encOrderable : OrderableInstance where
  graph : encGraph,
  bound : encNat

attribute [local fun_prop]
  encOrderable_graph_polyTime encOrderable_bound_polyTime encOrderable_mk_polyTime

/-- Polynomial-time computability of `OrderableInstance.graph`. -/
@[fun_prop]
theorem computableInPolyTime_orderable_graph :
    ComputableInPolyTime OrderableInstance.graph encOrderable encGraph :=
  encOrderable_graph_polyTime .id'

/-- Polynomial-time computability of `OrderableInstance.bound`. -/
@[fun_prop]
theorem computableInPolyTime_orderable_bound :
    ComputableInPolyTime OrderableInstance.bound encOrderable encNat :=
  encOrderable_bound_polyTime .id'

/-- Polynomial-time computability of `OrderableInstance.mk`. -/
@[fun_prop]
theorem computableInPolyTime_orderable_mk {γ : Type} {enc : γ ↪ List Bool}
    {g : γ → Graph} {b : γ → ℕ}
    (hg : ComputableInPolyTime g enc encGraph) (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun c ↦ OrderableInstance.mk (g c) (b c)) enc encOrderable :=
  encOrderable_mk_polyTime hg hb

/-- The decision problem `$r$-Orderable` (`sections/preliminaries.tex:70-73`): given `(G, k)`, is
`col_r(G) ≤ k`? -/
@[expose] def ROrderable (r : ℕ) : Set OrderableInstance :=
  {x | col x.graph.induced r ≤ x.bound}

/-- The decision problem `Weak $r$-Orderable` (`sections/preliminaries.tex:75-78`): given `(G, k)`,
is `wcol_r(G) ≤ k`? -/
@[expose] def WeakROrderable (r : ℕ) : Set OrderableInstance :=
  {x | wcol x.graph.induced r ≤ x.bound}

/-- The natural parameter `k` of an `OrderableInstance`. -/
@[expose] def orderableParam (x : OrderableInstance) : ℕ := x.bound

/-- The optimization objective `Minimum $r$-Orderability` (`sections/preliminaries.tex:80`): maps an
encoded graph `G` to `col_r(G)`. -/
@[expose] noncomputable def minROrderability (r : ℕ) (G : Graph) : ℕ :=
  col G.induced r

/-- The optimization objective `Minimum Weak $r$-Orderability` (`sections/preliminaries.tex:80`):
maps an encoded graph `G` to `wcol_r(G)`. -/
@[expose] noncomputable def minWeakROrderability (r : ℕ) (G : Graph) : ℕ :=
  wcol G.induced r

/-! ### NP and para-NP membership of `ROrderable r` and `WeakROrderable r` -/

private def walkWithinBool : ℕ → Graph → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | 1, G, _, u, v => G.adjBool u v
  | s + 2, G, allowed, u, v =>
    G.adjBool u v ||
      allowed.any fun z ↦ G.adjBool u z && walkWithinBool (s + 1) G allowed z v

private lemma computableInPolyTime_walkWithinBool (r : ℕ) :
    ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × ℕ) × ℕ ↦ walkWithinBool r q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encBool := by
  induction r with
  | zero =>
    change ComputableInPolyTime (fun _ ↦ false) _ _
    fun_prop
  | succ m ih =>
    cases m with
    | zero =>
      change ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ ↦ q.1.1.1.adjBool q.1.2 q.2)
        _ _
      fun_prop
    | succ s =>
      simp only [walkWithinBool]
      refine bool_or' (by fun_prop) ?_
      let enc5 := encPair (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat)
        encNat
      have hp1 : ComputableInPolyTime
          (fun q : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ ↦ q.1) enc5 _ := fst _ _
      have hp2 := (fst _ _).comp hp1
      have hp3 := (fst _ _).comp hp2
      have hshuf : ComputableInPolyTime
          (fun q : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ ↦ (((q.1.1.1.1, q.1.1.1.2), q.2), q.1.2))
          enc5 (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) :=
        prod (prod hp3 (snd _ _)) ((snd _ _).comp hp1)
      have hadj_pt : ComputableInPolyTime
          (fun q : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.1.1.adjBool q.1.1.2 q.2)
          enc5 encBool := by fun_prop
      have hlist : ComputableInPolyTime
          (fun q : ((Graph × List ℕ) × ℕ) × ℕ ↦ q.1.1.2)
          (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat)
          (encList encNat) := (snd _ _).comp ((fst _ _).comp (fst _ _))
      exact anyWithInput hlist (bool_and' hadj_pt (ih.comp hshuf))

private lemma walkWithinBool_eq_true_iff (r : ℕ) (G : Graph) (allowed : List ℕ)
    (hall : ∀ z ∈ allowed, z ∈ G.vertices) {u v : {x // x ∈ G.vertices}} (huv : u ≠ v) :
    walkWithinBool r G allowed u.1 v.1 = true ↔
      ∃ p : G.induced.Walk u v, p.IsPath ∧ p.length ≤ r ∧
        ∀ x ∈ p.support, x ≠ u → x ≠ v → x.1 ∈ allowed := by
  have hfwd : ∀ (t : ℕ) (a b : {x // x ∈ G.vertices}),
      walkWithinBool t G allowed a.1 b.1 = true →
      ∃ w : G.induced.Walk a b, w.length ≤ t ∧
        ∀ x ∈ w.support, x ≠ a → x ≠ b → x.1 ∈ allowed := by
    intro t
    induction t with
    | zero => intro _ _ h; simp [walkWithinBool] at h
    | succ m ih =>
      cases m with
      | zero =>
        intro a b h
        have hadj : G.induced.Adj a b := (Graph.adjBool_eq_true_iff (G := G) (u := a.1)
          (v := b.1)).mp h
        exact ⟨Walk.cons hadj Walk.nil, by simp, fun x hx hxa hxb ↦ by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hx
          exact hx.elim (fun h ↦ (hxa h).elim) (fun h ↦ (hxb h).elim)⟩
      | succ s =>
        intro a b h
        simp only [walkWithinBool, Bool.or_eq_true, Graph.adjBool_eq_true_iff, List.any_eq_true,
          Bool.and_eq_true] at h
        rcases h with hadj | ⟨z, hz, hadj, hrec⟩
        · have hadj' : G.induced.Adj a b := hadj
          exact ⟨Walk.cons hadj' Walk.nil, by simp only [Walk.length_cons, Walk.length_nil]; omega,
            fun x hx hxa hxb ↦ by
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false] at hx
              exact hx.elim (fun h ↦ (hxa h).elim) (fun h ↦ (hxb h).elim)⟩
        · let zs : {x // x ∈ G.vertices} := ⟨z, hall z hz⟩
          obtain ⟨w', hw'l, hw'i⟩ := ih zs b hrec
          have hadj' : G.induced.Adj a zs := hadj
          refine ⟨Walk.cons hadj' w', by simpa using Nat.succ_le_succ hw'l,
            fun x hx hxa hxb ↦ ?_⟩
          rw [Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact (hxa rfl).elim
          · exact if hxz : x = zs then hxz ▸ hz else hw'i x hx' hxz hxb
  have hbwd : ∀ (t : ℕ) (a b : {x // x ∈ G.vertices}), a ≠ b →
      ∀ p : G.induced.Walk a b, p.IsPath → p.length ≤ t →
        (∀ x ∈ p.support, x ≠ a → x ≠ b → x.1 ∈ allowed) →
        walkWithinBool t G allowed a.1 b.1 = true := by
    intro t
    induction t with
    | zero =>
      intro a b hab p _ hlen _
      exact (hab (Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen))).elim
    | succ m ih =>
      cases m with
      | zero =>
        intro a b hab p _ hlen _
        match p with
        | Walk.nil => exact (hab rfl).elim
        | Walk.cons hadj Walk.nil =>
          simpa [walkWithinBool, Graph.adjBool_eq_true_iff] using hadj
        | Walk.cons _ (Walk.cons _ _) => simp at hlen
      | succ s =>
        intro a b hab p hp hlen hint
        match p with
        | Walk.nil => exact (hab rfl).elim
        | Walk.cons (v := z) hadj q =>
          simp only [walkWithinBool, Bool.or_eq_true, Graph.adjBool_eq_true_iff, List.any_eq_true,
            Bool.and_eq_true]
          by_cases hzb : z = b
          · subst hzb; exact Or.inl hadj
          · refine Or.inr ⟨z.1, hint z (List.mem_cons_of_mem a q.start_mem_support) hadj.ne.symm
              hzb, hadj, ih z b hzb q hp.of_cons (by simpa using hlen) fun x hx hxz hxb ↦ ?_⟩
            have hxa : x ≠ a := fun h ↦ (Walk.cons_isPath_iff hadj q).mp hp |>.2 (h ▸ hx)
            exact hint x (List.mem_cons_of_mem a hx) hxa hxb
  refine ⟨fun h ↦ ?_, fun ⟨p, hp, hlen, hint⟩ ↦ hbwd r u v huv p hp hlen hint⟩
  obtain ⟨w, hwl, hwi⟩ := hfwd r u v h
  exact ⟨w.bypass, w.bypass_isPath, w.length_bypass_le_length.trans hwl,
    fun x hx ↦ hwi x (w.support_bypass_subset_support hx)⟩

private def checkStrongOrderBool (r : ℕ) (x : OrderableInstance) (p : List ℕ) : Bool :=
  p.all fun u ↦
    let allowed := p.filter fun z ↦ decide (p.idxOf z < p.idxOf u)
    decide ((p.countP fun v ↦
      decide (p.idxOf u < p.idxOf v) && walkWithinBool r x.graph allowed u v) ≤ x.bound)

private def checkWeakOrderBool (r : ℕ) (x : OrderableInstance) (p : List ℕ) : Bool :=
  p.all fun u ↦
    decide ((p.countP fun v ↦
      let allowed := p.filter fun z ↦ decide (p.idxOf z < p.idxOf v)
      decide (p.idxOf u < p.idxOf v) && walkWithinBool r x.graph allowed u v) ≤ x.bound)

private noncomputable abbrev listLinearOrder (G : Graph) (p : List ℕ)
    (hpV : ∀ v, v ∈ p ↔ v ∈ G.vertices) : LinearOrder {v // v ∈ G.vertices} :=
  LinearOrder.lift' (fun v : {v // v ∈ G.vertices} ↦ p.idxOf v.1) fun a _ h ↦
    Subtype.ext <| (List.idxOf_inj (l := p) ((hpV a.1).mpr a.2)).mp h

private lemma checkStrongOrderBool_iff (r : ℕ) (x : OrderableInstance) (p : List ℕ)
    (hnd : p.Nodup) (hpV : ∀ v, v ∈ p ↔ v ∈ x.graph.vertices) :
    checkStrongOrderBool r x p = true ↔
      orderedCol x.graph.induced (listLinearOrder x.graph p hpV).lt r ≤ x.bound := by
  let l := listLinearOrder x.graph p hpV
  have hlt_iff (a b : {v // v ∈ x.graph.vertices}) : l.lt a b ↔ p.idxOf a.1 < p.idxOf b.1 :=
    Iff.rfl
  have hpred (u v : {w // w ∈ x.graph.vertices}) :
      (decide (p.idxOf u.1 < p.idxOf v.1) &&
        walkWithinBool r x.graph (p.filter fun z ↦ decide (p.idxOf z < p.idxOf u.1)) u.1 v.1) =
          true ↔ v ∈ reachSet x.graph.induced l.lt r u := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    by_cases hlt : p.idxOf u.1 < p.idxOf v.1
    · have huv : u ≠ v := fun h ↦ by subst h; omega
      have hall : ∀ z ∈ p.filter (fun z ↦ decide (p.idxOf z < p.idxOf u.1)),
          z ∈ x.graph.vertices := fun z hz ↦ (hpV z).mp (List.mem_of_mem_filter hz)
      rw [iff_of_true hlt trivial, true_and, walkWithinBool_eq_true_iff r x.graph _ hall huv]
      refine ⟨fun ⟨q, hqp, hql, hqi⟩ ↦ ⟨q, huv, hqp, hql, by simp [hlt_iff]; omega,
        fun z hz hzu hzv ↦ by
          simpa [hlt_iff, List.mem_filter] using (List.mem_filter.mp (hqi z hz hzu hzv)).2⟩,
        fun ⟨q, _, hqp, hql, _, hqi⟩ ↦ ⟨q, hqp, hql, fun z hz hzu hzv ↦
          List.mem_filter.mpr ⟨(hpV z.1).mpr z.2, decide_eq_true (hqi z hz hzu hzv)⟩⟩⟩
    · refine ⟨fun h ↦ (hlt h.1).elim, fun ⟨_, hne, _, _, hnv, _⟩ ↦ (hlt ?_).elim⟩
      have hne_idx : p.idxOf u.1 ≠ p.idxOf v.1 := fun h ↦
        hne (Subtype.ext ((List.idxOf_inj (l := p) ((hpV u.1).mpr u.2)).mp h))
      rw [hlt_iff] at hnv
      omega
  have hcount (u : {w // w ∈ x.graph.vertices}) :
      (p.countP fun v ↦ decide (p.idxOf u.1 < p.idxOf v) &&
        walkWithinBool r x.graph (p.filter fun z ↦ decide (p.idxOf z < p.idxOf u.1)) u.1 v) =
        (reachSet x.graph.induced l.lt r u).ncard := by
    classical
    let b (v : ℕ) : Bool := decide (p.idxOf u.1 < p.idxOf v) &&
      walkWithinBool r x.graph (p.filter fun z ↦ decide (p.idxOf z < p.idxOf u.1)) u.1 v
    rw [List.countP_eq_length_filter]
    have hndf : (p.filter b).Nodup := hnd.filter b
    rw [← List.toFinset_card_of_nodup hndf]
    let Rfin := (Set.toFinite (reachSet x.graph.induced l.lt r u)).toFinset
    have hnc : (reachSet x.graph.induced l.lt r u).ncard = #Rfin := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    rw [hnc]
    have hmap : Rfin.map ⟨Subtype.val, Subtype.val_injective⟩ = (p.filter b).toFinset := by
      ext v
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists, Rfin,
        Set.Finite.mem_toFinset, List.mem_toFinset, List.mem_filter]
      refine ⟨fun ⟨_, hv, hmem, heq⟩ ↦ heq ▸ ⟨(hpV _).mpr hv, (hpred u ⟨_, hv⟩).mpr hmem⟩,
        fun ⟨hvp, hbv⟩ ↦ ⟨v, (hpV v).mp hvp, (hpred u ⟨v, (hpV v).mp hvp⟩).mp hbv, rfl⟩⟩
    rw [← hmap, Finset.card_map]
  simp only [checkStrongOrderBool, List.all_eq_true, decide_eq_true_eq, prefixCol_le_iff]
  exact ⟨fun h u ↦ hcount u ▸ h u.1 ((hpV u.1).mpr u.2),
    fun h u hup ↦ hcount ⟨u, (hpV u).mp hup⟩ ▸ h ⟨u, (hpV u).mp hup⟩⟩

private lemma checkWeakOrderBool_iff (r : ℕ) (x : OrderableInstance) (p : List ℕ)
    (hnd : p.Nodup) (hpV : ∀ v, v ∈ p ↔ v ∈ x.graph.vertices) :
    checkWeakOrderBool r x p = true ↔
      orderedWcol x.graph.induced (listLinearOrder x.graph p hpV).lt r ≤ x.bound := by
  let l := listLinearOrder x.graph p hpV
  have hlt_iff (a b : {v // v ∈ x.graph.vertices}) : l.lt a b ↔ p.idxOf a.1 < p.idxOf b.1 :=
    Iff.rfl
  have hpred (u v : {w // w ∈ x.graph.vertices}) :
      (decide (p.idxOf u.1 < p.idxOf v.1) &&
        walkWithinBool r x.graph (p.filter fun z ↦ decide (p.idxOf z < p.idxOf v.1)) u.1 v.1) =
          true ↔ v ∈ weakReachSet x.graph.induced l.lt r u := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    by_cases hlt : p.idxOf u.1 < p.idxOf v.1
    · have huv : u ≠ v := fun h ↦ by subst h; omega
      have hall : ∀ z ∈ p.filter (fun z ↦ decide (p.idxOf z < p.idxOf v.1)),
          z ∈ x.graph.vertices := fun z hz ↦ (hpV z).mp (List.mem_of_mem_filter hz)
      rw [iff_of_true hlt trivial, true_and, walkWithinBool_eq_true_iff r x.graph _ hall huv]
      refine ⟨fun ⟨q, hqp, hql, hqi⟩ ↦ ⟨q, huv, hqp, hql, by simp [hlt_iff]; omega,
        fun z hz hzu hzv ↦ by
          simpa [hlt_iff, List.mem_filter] using (List.mem_filter.mp (hqi z hz hzu hzv)).2⟩,
        fun ⟨q, _, hqp, hql, _, hqi⟩ ↦ ⟨q, hqp, hql, fun z hz hzu hzv ↦
          List.mem_filter.mpr ⟨(hpV z.1).mpr z.2, decide_eq_true (hqi z hz hzu hzv)⟩⟩⟩
    · refine ⟨fun h ↦ (hlt h.1).elim, fun ⟨_, hne, _, _, hnv, _⟩ ↦ (hlt ?_).elim⟩
      have hne_idx : p.idxOf u.1 ≠ p.idxOf v.1 := fun h ↦
        hne (Subtype.ext ((List.idxOf_inj (l := p) ((hpV u.1).mpr u.2)).mp h))
      rw [hlt_iff] at hnv
      omega
  have hcount (u : {w // w ∈ x.graph.vertices}) :
      (p.countP fun v ↦ decide (p.idxOf u.1 < p.idxOf v) &&
        walkWithinBool r x.graph (p.filter fun z ↦ decide (p.idxOf z < p.idxOf v)) u.1 v) =
        (weakReachSet x.graph.induced l.lt r u).ncard := by
    classical
    let b (v : ℕ) : Bool := decide (p.idxOf u.1 < p.idxOf v) &&
      walkWithinBool r x.graph (p.filter fun z ↦ decide (p.idxOf z < p.idxOf v)) u.1 v
    rw [List.countP_eq_length_filter]
    rw [← List.toFinset_card_of_nodup (hnd.filter b)]
    let Wfin := (Set.toFinite (weakReachSet x.graph.induced l.lt r u)).toFinset
    have hnc : (weakReachSet x.graph.induced l.lt r u).ncard = #Wfin := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    rw [hnc]
    have hmap : Wfin.map ⟨Subtype.val, Subtype.val_injective⟩ = (p.filter b).toFinset := by
      ext v
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists, Wfin,
        Set.Finite.mem_toFinset, List.mem_toFinset, List.mem_filter]
      refine ⟨fun ⟨_, hv, hmem, heq⟩ ↦ heq ▸ ⟨(hpV _).mpr hv, (hpred u ⟨_, hv⟩).mpr hmem⟩,
        fun ⟨hvp, hbv⟩ ↦ ⟨v, (hpV v).mp hvp, (hpred u ⟨v, (hpV v).mp hvp⟩).mp hbv, rfl⟩⟩
    rw [← hmap, Finset.card_map]
  simp only [checkWeakOrderBool, List.all_eq_true, decide_eq_true_eq, prefixWcol_le_iff]
  exact ⟨fun h u ↦ hcount u ▸ h u.1 ((hpV u.1).mpr u.2),
    fun h u hup ↦ hcount ⟨u, (hpV u).mp hup⟩ ▸ h ⟨u, (hpV u).mp hup⟩⟩

private lemma exists_list_of_linearOrder (G : Graph) (l : LinearOrder {v // v ∈ G.vertices}) :
    ∃ p : List ℕ, p.Nodup ∧
      ∃ hpV : ∀ v, v ∈ p ↔ v ∈ G.vertices,
        (listLinearOrder G p hpV).lt = l.lt := by
  let n := Fintype.card {v // v ∈ G.vertices}
  let sub := @Finset.orderIsoOfFin {v // v ∈ G.vertices} l Finset.univ n Finset.card_univ
  let f : Fin n ≃ {v // v ∈ G.vertices} :=
    sub.toEquiv.trans
      { toFun := Subtype.val
        invFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
        left_inv := fun x ↦ Subtype.ext rfl
        right_inv := fun _ ↦ rfl }
  have hf_lt : ∀ i j : Fin n, i < j ↔ l.lt (f i) (f j) := fun i j ↦
    (@OrderIso.lt_iff_lt (Fin n) _ _ (@Subtype.preorder _ l.toPreorder _) sub i j).symm
  let p : List ℕ := List.ofFn fun i ↦ (f i).1
  have hnd : p.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.1 < n := by simpa [p] using i.2
    have hj : j.1 < n := by simpa [p] using j.2
    have he : f ⟨i.1, hi⟩ = f ⟨j.1, hj⟩ := Subtype.ext (by simpa [p] using hij)
    exact Fin.ext (Fin.mk.inj (f.injective he))
  have hpV : ∀ v, v ∈ p ↔ v ∈ G.vertices := by
    intro v
    simp only [p, List.mem_ofFn]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (f i).2, fun hv ↦ ⟨f.symm ⟨v, hv⟩, by simp⟩⟩
  refine ⟨p, hnd, hpV, funext fun a ↦ funext fun b ↦ propext ?_⟩
  have idx_eq (x : {v // v ∈ G.vertices}) : p.idxOf x.1 = (f.symm x).1 := by
    have hlt : (f.symm x).1 < p.length := by simp [p]
    have hget : p[(f.symm x).1] = x.1 := by simp [p]
    conv_lhs => rw [← hget]
    exact hnd.idxOf_getElem (f.symm x).1 hlt
  change p.idxOf a.1 < p.idxOf b.1 ↔ l.lt a b
  rw [idx_eq a, idx_eq b, ← Fin.lt_def, hf_lt, f.apply_symm_apply, f.apply_symm_apply]

/-- For every fixed `r : ℕ`, `$r$-Orderable` lies in `NP`. -/
theorem rOrderable_mem_NP (r : ℕ) : ROrderable r ∈ NP encOrderable := by
  have hw := computableInPolyTime_walkWithinBool r
  have hset : ROrderable r = {x : OrderableInstance | ∃ p : List ℕ, p.Nodup ∧
      (∀ v, v ∈ p ↔ v ∈ x.graph.vertices) ∧ checkStrongOrderBool r x p = true} := by
    ext x
    simp only [ROrderable, Set.mem_ofPred_eq, col, strongColoringNumber_le_iff_exists_linearOrder]
    refine ⟨fun ⟨l, hl⟩ ↦ ?_, fun ⟨p, hnd, hpV, hc⟩ ↦
      ⟨listLinearOrder x.graph p hpV, (checkStrongOrderBool_iff r x p hnd hpV).mp hc⟩⟩
    obtain ⟨p, hnd, hpV, hlt⟩ := exists_list_of_linearOrder x.graph l
    exact ⟨p, hnd, hpV, (checkStrongOrderBool_iff r x p hnd hpV).mpr (by rwa [hlt])⟩
  rw [hset]
  refine ⟨_, _, Graph.computableInPolyTime_verifyOrdering (by fun_prop) ?_,
    Graph.isVerifier_verifyOrdering
      (fun x ↦ x.graph.length_vertices_le_encGraph.trans (by enc_len [encOrderable_apply]))
      (fun _ _ ↦ Iff.rfl)⟩
  unfold checkStrongOrderBool
  have hfiltS : ComputableInPolyTime
      (fun q : ((OrderableInstance × List ℕ) × ℕ) × ℕ ↦
        q.1.1.2.filter fun z ↦ decide (q.1.1.2.idxOf z < q.1.1.2.idxOf q.1.2))
      (encPair (encPair (encPair encOrderable (encList encNat)) encNat) encNat) (encList encNat) :=
    filterWithInput (by fun_prop) (by fun_prop)
  have hargS : ComputableInPolyTime
      (fun q : ((OrderableInstance × List ℕ) × ℕ) × ℕ ↦
        (((q.1.1.1.graph,
          q.1.1.2.filter fun z ↦ decide (q.1.1.2.idxOf z < q.1.1.2.idxOf q.1.2)),
          q.1.2), q.2))
      (encPair (encPair (encPair encOrderable (encList encNat)) encNat) encNat)
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) :=
    prod (prod (prod (by fun_prop) hfiltS) (by fun_prop)) (by fun_prop)
  have hstep : ComputableInPolyTime
      (fun q : ((OrderableInstance × List ℕ) × ℕ) × ℕ ↦
        decide (q.1.1.2.idxOf q.1.2 < q.1.1.2.idxOf q.2) &&
          walkWithinBool r q.1.1.1.graph
            (q.1.1.2.filter fun z ↦ decide (q.1.1.2.idxOf z < q.1.1.2.idxOf q.1.2))
            q.1.2 q.2)
      (encPair (encPair (encPair encOrderable (encList encNat)) encNat) encNat) encBool :=
    bool_and' (by fun_prop) (hw.comp hargS)
  have hcnt : ComputableInPolyTime
      (fun q : (OrderableInstance × List ℕ) × ℕ ↦
        (q.1.2.countP fun v ↦
          decide (q.1.2.idxOf q.2 < q.1.2.idxOf v) &&
            walkWithinBool r q.1.1.graph
              (q.1.2.filter fun z ↦ decide (q.1.2.idxOf z < q.1.2.idxOf q.2)) q.2 v))
      (encPair (encPair encOrderable (encList encNat)) encNat) encNat :=
    unary_to_binary.comp (countPWithInput (by fun_prop) hstep)
  have hbd : ComputableInPolyTime (fun q : (OrderableInstance × List ℕ) × ℕ ↦ q.1.1.bound)
      (encPair (encPair encOrderable (encList encNat)) encNat) encNat := by fun_prop
  have hle0 := bool_not.comp (binary_lt' hbd hcnt)
  simp only [Function.comp_def, ← _root_.decide_not, Nat.not_lt] at hle0
  exact allWithInput (by fun_prop) hle0

/-- For every fixed `r : ℕ`, `Weak $r$-Orderable` lies in `NP`. -/
theorem weakROrderable_mem_NP (r : ℕ) : WeakROrderable r ∈ NP encOrderable := by
  have hw := computableInPolyTime_walkWithinBool r
  have hset : WeakROrderable r = {x : OrderableInstance | ∃ p : List ℕ, p.Nodup ∧
      (∀ v, v ∈ p ↔ v ∈ x.graph.vertices) ∧ checkWeakOrderBool r x p = true} := by
    ext x
    simp only [WeakROrderable, Set.mem_ofPred_eq, wcol,
      weakColoringNumber_le_iff_exists_linearOrder]
    refine ⟨fun ⟨l, hl⟩ ↦ ?_, fun ⟨p, hnd, hpV, hc⟩ ↦
      ⟨listLinearOrder x.graph p hpV, (checkWeakOrderBool_iff r x p hnd hpV).mp hc⟩⟩
    obtain ⟨p, hnd, hpV, hlt⟩ := exists_list_of_linearOrder x.graph l
    exact ⟨p, hnd, hpV, (checkWeakOrderBool_iff r x p hnd hpV).mpr (by rwa [hlt])⟩
  rw [hset]
  refine ⟨_, _, Graph.computableInPolyTime_verifyOrdering (by fun_prop) ?_,
    Graph.isVerifier_verifyOrdering
      (fun x ↦ x.graph.length_vertices_le_encGraph.trans (by enc_len [encOrderable_apply]))
      (fun _ _ ↦ Iff.rfl)⟩
  unfold checkWeakOrderBool
  have hfiltW : ComputableInPolyTime
      (fun q : ((OrderableInstance × List ℕ) × ℕ) × ℕ ↦
        q.1.1.2.filter fun z ↦ decide (q.1.1.2.idxOf z < q.1.1.2.idxOf q.2))
      (encPair (encPair (encPair encOrderable (encList encNat)) encNat) encNat) (encList encNat) :=
    filterWithInput (by fun_prop) (by fun_prop)
  have hargW : ComputableInPolyTime
      (fun q : ((OrderableInstance × List ℕ) × ℕ) × ℕ ↦
        (((q.1.1.1.graph,
          q.1.1.2.filter fun z ↦ decide (q.1.1.2.idxOf z < q.1.1.2.idxOf q.2)),
          q.1.2), q.2))
      (encPair (encPair (encPair encOrderable (encList encNat)) encNat) encNat)
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) :=
    prod (prod (prod (by fun_prop) hfiltW) (by fun_prop)) (by fun_prop)
  have hstep : ComputableInPolyTime
      (fun q : ((OrderableInstance × List ℕ) × ℕ) × ℕ ↦
        decide (q.1.1.2.idxOf q.1.2 < q.1.1.2.idxOf q.2) &&
          walkWithinBool r q.1.1.1.graph
            (q.1.1.2.filter fun z ↦ decide (q.1.1.2.idxOf z < q.1.1.2.idxOf q.2))
            q.1.2 q.2)
      (encPair (encPair (encPair encOrderable (encList encNat)) encNat) encNat) encBool :=
    bool_and' (by fun_prop) (hw.comp hargW)
  have hcnt : ComputableInPolyTime
      (fun q : (OrderableInstance × List ℕ) × ℕ ↦
        (q.1.2.countP fun v ↦
          decide (q.1.2.idxOf q.2 < q.1.2.idxOf v) &&
            walkWithinBool r q.1.1.graph
              (q.1.2.filter fun z ↦ decide (q.1.2.idxOf z < q.1.2.idxOf v)) q.2 v))
      (encPair (encPair encOrderable (encList encNat)) encNat) encNat :=
    unary_to_binary.comp (countPWithInput (by fun_prop) hstep)
  have hbd : ComputableInPolyTime (fun q : (OrderableInstance × List ℕ) × ℕ ↦ q.1.1.bound)
      (encPair (encPair encOrderable (encList encNat)) encNat) encNat := by fun_prop
  have hle0 := bool_not.comp (binary_lt' hbd hcnt)
  simp only [Function.comp_def, ← _root_.decide_not, Nat.not_lt] at hle0
  exact allWithInput (by fun_prop) hle0

/-- For every fixed `r : ℕ`, `$r$-Orderable` parameterized by `k` lies in `ParaNP`. -/
theorem rOrderable_mem_ParaNP (r : ℕ) :
    ROrderable r ∈ ParaNP encOrderable orderableParam :=
  NP_subset_ParaNP (rOrderable_mem_NP r)

/-- For every fixed `r : ℕ`, `Weak $r$-Orderable` parameterized by `k` lies in `ParaNP`. -/
theorem weakROrderable_mem_ParaNP (r : ℕ) :
    WeakROrderable r ∈ ParaNP encOrderable orderableParam :=
  NP_subset_ParaNP (weakROrderable_mem_NP r)

/-! ### Encoded complete-graph fallback for malformed reduction inputs -/

/-- Encoded complete graph `K_n` on vertices `0, 1, …, n - 1`. -/
def completeGraphEncoded (n : ℕ) : Graph where
  vertices := List.range n
  edges := (List.range n).flatMap fun i ↦ (List.range n).map fun j ↦ (i, j)

/-- Graph isomorphism between `(completeGraphEncoded n).induced` and `⊤ : SimpleGraph (Fin n)`. -/
def completeGraphEncodedIso (n : ℕ) :
    (completeGraphEncoded n).induced ≃g (⊤ : SimpleGraph (Fin n)) where
  toFun v := ⟨v.1, List.mem_range.mp v.2⟩
  invFun i := ⟨i.1, List.mem_range.mpr i.2⟩
  left_inv v := Subtype.ext rfl
  right_inv i := Fin.ext rfl
  map_rel_iff' := by
    intro a b
    change (⟨a.1, List.mem_range.mp a.2⟩ : Fin n) ≠ ⟨b.1, List.mem_range.mp b.2⟩ ↔
      (completeGraphEncoded n).toSimpleGraph.Adj a.1 b.1
    simp only [Graph.toSimpleGraph, SimpleGraph.fromRel_adj, completeGraphEncoded,
      List.mem_flatMap, List.mem_map, Prod.mk.injEq, Ne, Fin.ext_iff]
    exact ⟨fun hne ↦ ⟨hne, Or.inl ⟨a.1, a.2, b.1, b.2, rfl, rfl⟩⟩, fun h ↦ h.1⟩

/-- For any `1 ≤ r`, `col_r(K_n) = n - 1`. -/
theorem col_completeGraphEncoded (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    col (completeGraphEncoded n).induced r = n - 1 := by
  rw [col, strongColoringNumber_congr (completeGraphEncodedIso n) r, strongColoringNumber_top hr,
    Fintype.card_fin]

/-- For any `1 ≤ r`, `wcol_r(K_n) = n - 1`. -/
theorem wcol_completeGraphEncoded (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    wcol (completeGraphEncoded n).induced r = n - 1 := by
  rw [wcol, weakColoringNumber_congr (completeGraphEncodedIso n) r, weakColoringNumber_top hr,
    Fintype.card_fin]

/-! ### Auxiliary SAT problems: `r-SAT` and `2C-3SAT` -/

/-- The decision problem `$r$-SAT` (`sections/preliminaries.tex:84-87, 112`): satisfiable CNF
formulas whose clauses each contain exactly `r` distinct variables. -/
abbrev ExactRSAT (r : ℕ) : Set (Cslib.Logic.PL.CNF ℕ) :=
  PaperLib.Computability.ExactKSAT r

/-- For every `r ≥ 3`, `$r$-SAT` is NP-complete (`sections/preliminaries.tex:94`). -/
theorem exactRSAT_npComplete {r : ℕ} (hr : 3 ≤ r) : NPComplete encCNF (ExactRSAT r) :=
  PaperLib.Computability.exactKSAT_npComplete hr

/-- Syntactic predicate for `2C-3SAT` instances (`sections/preliminaries.tex:89-92, 112-116`): each
clause contains `2` or `3` distinct variables and every literal over an occurring variable appears
in exactly `2` clauses. -/
abbrev IsTwoClause3SAT {α : Type*} [DecidableEq α] (φ : Cslib.Logic.PL.CNF α) : Prop :=
  PaperLib.Computability.IsTwoClauseThree φ

/-- The decision problem `2C-3SAT` (`sections/preliminaries.tex:89-92, 112-116`). -/
abbrev TwoClause3SAT : Set (Cslib.Logic.PL.CNF ℕ) :=
  PaperLib.Computability.TwoClauseThreeSAT

/-- The broader variant allowing `1`-, `2`-, or `3`-variable clauses with exact literal
count `2`. -/
abbrev AtMostThreeTwoClause3SAT : Set (Cslib.Logic.PL.CNF ℕ) :=
  PaperLib.Computability.AtMostThreeTwoClauseSAT

/-- The explicit 7-clause padding gadget from `sections/preliminaries.tex:100-106`. -/
abbrev twoClausePaddingGadget {W : Type*} (x : W) (b : Bool) : Cslib.Logic.PL.CNF (W × ℕ) :=
  PaperLib.Computability.twoOccPaddingGadget x b

/-- `2C-3SAT` is NP-complete (`sections/preliminaries.tex:95-110`). -/
theorem twoClause3SAT_npComplete : NPComplete encCNF TwoClause3SAT :=
  PaperLib.Computability.twoClauseThreeSAT_npComplete

/-- The `≤ 3`-variable clause variant of `2C-3SAT` is also NP-complete. -/
theorem atMostThreeTwoClause3SAT_npComplete : NPComplete encCNF AtMostThreeTwoClause3SAT :=
  PaperLib.Computability.atMostThreeTwoClauseSAT_npComplete

end Papers.arxiv_2112_10562
