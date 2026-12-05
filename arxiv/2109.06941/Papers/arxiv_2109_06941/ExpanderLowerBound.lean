module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadev Chattopadhyay, Rajit Datta, Utsab
   Ghosal, Partha Mukhopadhyay, "Monotone Complexity of Spanning Tree Polynomial Re-visited",
   arXiv:2109.06941, https://arxiv.org/abs/2109.06941. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2109_06941.Defs
public import Papers.arxiv_2109_06941.MonotoneStructure
public import Papers.arxiv_2109_06941.SpectralMatrixTree

import CslibFrontier.Foundations.Combinatorics.Digraph.Arborescence
import CslibFrontier.Foundations.Combinatorics.Digraph.MatrixTree
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MatrixTree
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spanning Tree Polynomial Lower Bound for Expander Graphs

This module formalizes Remark 3.1 and Theorem 1.1 (`thm:spanning-tree`) of `arXiv:2109.06941`:

- **Remark 3.1**: Canonical bijection between undirected spanning trees of `G` and directed
  spanning tree maps rooted at `0` (`spanningTreeEquivSpanningTreeMap`), yielding
  `(spanningTreePoly hn G).support.card = Nat.card {T // T ≤ G ∧ T.IsTree}`
  (`card_support_spanningTreePoly_eq_natCard_isTree`).
- **Theorem 1.1 (`thm:spanning-tree`)**: Exponential monotone arithmetic circuit lower bound
  `2 ^ (c * n) ≤ C.size` for the directed spanning tree polynomial `ST_n(\widetilde{G})` of any
  `d`-regular expander graph `G` with `λ₂ ≤ d ^ (1 - ε)`
  (`spanning_tree_expander_monotone_lower_bound`), plus a non-complete non-degenerate family of
  cocktail party graphs witnessing all hypotheses (`cocktailPartyGraph`,
  `cocktailPartyGraph_witness`).

## Main definitions

- `Papers.arxiv_2109_06941.spanningTreeEquivSpanningTreeMap`
- `Papers.arxiv_2109_06941.cocktailPartyGraph`

## Main results

- `Papers.arxiv_2109_06941.card_support_spanningTreePoly_eq_natCard_isTree`
- `Papers.arxiv_2109_06941.spanning_tree_expander_monotone_lower_bound`
- `Papers.arxiv_2109_06941.cocktailPartyGraph_witness`
-/

public section

namespace Papers.arxiv_2109_06941

open Finset Matrix SimpleGraph

section Remark31

/-! #### Remark 3.1: Bijection Between Spanning Trees and Rooted Spanning Tree Maps -/

/-- The undirected simple graph obtained by forgetting arc directions in a parent map `ν`. -/
private def undirectedGraphOfMap {n : ℕ} (hn : 0 < n) (ν : Fin (n - 1) → Fin n) :
    SimpleGraph (Fin n) where
  Adj u v :=
    (u ≠ ⟨0, hn⟩ ∧ parentOfMap hn ν u = v ∧ u ≠ v) ∨
      (v ≠ ⟨0, hn⟩ ∧ parentOfMap hn ν v = u ∧ v ≠ u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, _, hne⟩ | ⟨_, _, hne⟩ <;> exact hne rfl⟩

/-- Every spanning tree map `ν` of `G` yields an undirected spanning tree `T ≤ G`. -/
private theorem isTree_undirectedGraphOfMap {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    {ν : Fin (n - 1) → Fin n} (hν : IsSpanningTreeMap hn G ν) :
    undirectedGraphOfMap hn ν ≤ G ∧ (undirectedGraphOfMap hn ν).IsTree := by
  classical
  have hreach := (isSpanningTreeMap_iff.mp hν).1
  have hadj := (isSpanningTreeMap_iff.mp hν).2
  have hpar_adj : ∀ v : Fin n, v ≠ ⟨0, hn⟩ → G.Adj v (parentOfMap hn ν v) := fun v hv ↦ by
    have hv0 : v.val ≠ 0 := fun h ↦ hv (Fin.ext h)
    have hidx : ⟨v.val - 1, by omega⟩ = (⟨v.val - 1, by omega⟩ : Fin (n - 1)) := rfl
    have hveq : v = ⟨(⟨v.val - 1, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hveq, parentOfMap_succ]
    exact hadj ⟨v.val - 1, by omega⟩
  have hle : undirectedGraphOfMap hn ν ≤ G := by
    intro u v huv
    rcases huv with ⟨hu, rfl, _⟩ | ⟨hv, rfl, _⟩
    · exact hpar_adj u hu
    · exact (hpar_adj v hv).symm
  have hconn : (undirectedGraphOfMap hn ν).Connected := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have hto0 : ∀ w : Fin n, (undirectedGraphOfMap hn ν).Reachable w ⟨0, hn⟩ := fun w ↦ by
      obtain ⟨k, hk⟩ := hreach w
      induction k generalizing w with
      | zero => simp only [Function.iterate_zero_apply] at hk; subst hk; exact .refl _
      | succ k ih =>
        by_cases hw : w = ⟨0, hn⟩
        · subst hw; exact .refl _
        · have hne : w ≠ parentOfMap hn ν w := G.ne_of_adj (hpar_adj w hw)
          have hstep : (undirectedGraphOfMap hn ν).Adj w (parentOfMap hn ν w) :=
            Or.inl ⟨hw, rfl, hne⟩
          exact hstep.reachable.trans (ih (parentOfMap hn ν w) (by
            rwa [Function.iterate_succ_apply] at hk))
    exact (hto0 u).trans (hto0 v).symm
  -- No 2-cycles exist under `parentOfMap`, so the `n - 1` arcs give `n - 1` distinct edges.
  have hno2 : ∀ u v : Fin n, u ≠ ⟨0, hn⟩ → v ≠ ⟨0, hn⟩ →
      parentOfMap hn ν u = v → parentOfMap hn ν v ≠ u := by
    intro u v hu hv huv hvu
    obtain ⟨k, hk⟩ := hreach u
    have hper : ∀ t : ℕ, (parentOfMap hn ν)^[t] u = u ∨ (parentOfMap hn ν)^[t] u = v := by
      intro t
      induction t with
      | zero => left; rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with h | h
        · right; rw [h, huv]
        · left; rw [h, hvu]
    rcases hper k with h | h
    · exact hu (h.symm.trans hk)
    · exact hv (h.symm.trans hk)
  let edgeOf : Fin (n - 1) → Sym2 (Fin n) := fun i ↦ s(⟨i.val + 1, by omega⟩, ν i)
  have hedge_inj : Function.Injective edgeOf := by
    intro i j hij
    rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (by have := congrArg Fin.val h1; dsimp at this; omega)
    · exfalso
      have hi0 : (⟨i.val + 1, by omega⟩ : Fin n) ≠ ⟨0, hn⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have hj0 : (⟨j.val + 1, by omega⟩ : Fin n) ≠ ⟨0, hn⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have hpi : parentOfMap hn ν ⟨i.val + 1, by omega⟩ = ⟨j.val + 1, by omega⟩ := by
        rw [parentOfMap_succ, h2]
      have hpj : parentOfMap hn ν ⟨j.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
        rw [parentOfMap_succ, ← h1]
      exact hno2 _ _ hi0 hj0 hpi hpj
  have hedge_set : (undirectedGraphOfMap hn ν).edgeSet = Set.range edgeOf := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_range, edgeOf]
      constructor
      · rintro (⟨hu, hp, _⟩ | ⟨hv, hp, _⟩)
        · have hu0 : u.val ≠ 0 := fun h ↦ hu (Fin.ext h)
          refine ⟨⟨u.val - 1, by omega⟩, ?_⟩
          have hueq : (⟨(⟨u.val - 1, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩ : Fin n) = u :=
            Fin.ext (by dsimp; omega)
          have hveq : ν ⟨u.val - 1, by omega⟩ = v := by
            rw [← parentOfMap_succ hn ν ⟨u.val - 1, by omega⟩, hueq, hp]
          rw [hueq, hveq]
        · have hv0 : v.val ≠ 0 := fun h ↦ hv (Fin.ext h)
          refine ⟨⟨v.val - 1, by omega⟩, ?_⟩
          have hveq : (⟨(⟨v.val - 1, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩ : Fin n) = v :=
            Fin.ext (by dsimp; omega)
          have hueq : ν ⟨v.val - 1, by omega⟩ = u := by
            rw [← parentOfMap_succ hn ν ⟨v.val - 1, by omega⟩, hveq, hp]
          rw [hveq, hueq, Sym2.eq_swap]
      · rintro ⟨i, hi⟩
        have hi0 : (⟨i.val + 1, by omega⟩ : Fin n) ≠ ⟨0, hn⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        have hne : (⟨i.val + 1, by omega⟩ : Fin n) ≠ ν i := G.ne_of_adj (hadj i)
        rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨hi0, parentOfMap_succ hn ν i, hne⟩
        · exact Or.inr ⟨hi0, parentOfMap_succ hn ν i, hne⟩
  have hcard : Nat.card (undirectedGraphOfMap hn ν).edgeSet + 1 = Nat.card (Fin n) := by
    rw [hedge_set, Nat.card_coe_set_eq, Set.ncard_range_of_injective hedge_inj,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]
    omega
  exact ⟨hle, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩⟩

/-- Forgetting directions on spanning tree maps is injective: the unique tree path from any
non-root vertex to `0` starts with its parent arc. -/
private theorem undirectedGraphOfMap_injective {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    Function.Injective (fun ν : {ν : Fin (n - 1) → Fin n // IsSpanningTreeMap hn G ν} ↦
      (⟨undirectedGraphOfMap hn ν.1, isTree_undirectedGraphOfMap hn G ν.2⟩ :
        {T : SimpleGraph (Fin n) // T ≤ G ∧ T.IsTree})) := by
  classical
  -- Helper: from a spanning tree map `ν`, build the simple path from any vertex `v` to `0`
  -- following `parentOfMap hn ν`.
  have hex_path : ∀ (ν : Fin (n - 1) → Fin n) (hν : IsSpanningTreeMap hn G ν) (v : Fin n)
      (hv : v ≠ ⟨0, hn⟩),
      ∃ p : (undirectedGraphOfMap hn ν).Walk v ⟨0, hn⟩,
        p.IsPath ∧ ∃ (hadj : (undirectedGraphOfMap hn ν).Adj v (parentOfMap hn ν v))
          (q : (undirectedGraphOfMap hn ν).Walk (parentOfMap hn ν v) ⟨0, hn⟩),
          p = .cons hadj q := by
    intro ν hν v hv
    have hreach := (isSpanningTreeMap_iff.mp hν).1
    have hadj_G := (isSpanningTreeMap_iff.mp hν).2
    have hpar_adj : ∀ u : Fin n, u ≠ ⟨0, hn⟩ →
        (undirectedGraphOfMap hn ν).Adj u (parentOfMap hn ν u) := fun u hu ↦ by
      have hu0 : u.val ≠ 0 := fun h ↦ hu (Fin.ext h)
      have hueq : u = ⟨(⟨u.val - 1, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hne : u ≠ parentOfMap hn ν u := by
        rw [hueq, parentOfMap_succ]; exact G.ne_of_adj (hadj_G ⟨u.val - 1, by omega⟩)
      exact Or.inl ⟨hu, rfl, hne⟩
    -- Build the walk of length `d(u) = Nat.find (hreach u)` from any `u` to `0`, proving `IsPath`.
    let dist : Fin n → ℕ := fun u ↦ Nat.find (hreach u)
    have hdist_spec : ∀ u, (parentOfMap hn ν)^[dist u] u = ⟨0, hn⟩ := fun u ↦
      Nat.find_spec (hreach u)
    have hdist_step : ∀ u, u ≠ ⟨0, hn⟩ → dist (parentOfMap hn ν u) + 1 = dist u := fun u hu ↦ by
      have hd_pos : 0 < dist u := by
        by_contra h0
        have hd0 : dist u = 0 := by omega
        have := hdist_spec u
        rw [hd0, Function.iterate_zero_apply] at this
        exact hu this
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd_pos)
      have h1 : (parentOfMap hn ν)^[k] (parentOfMap hn ν u) = ⟨0, hn⟩ := by
        have := hdist_spec u
        rwa [hk, Function.iterate_succ_apply] at this
      have hle : dist (parentOfMap hn ν u) ≤ k := Nat.find_min' (hreach (parentOfMap hn ν u)) h1
      have hge : k ≤ dist (parentOfMap hn ν u) := by
        have h2 : (parentOfMap hn ν)^[dist (parentOfMap hn ν u) + 1] u = ⟨0, hn⟩ := by
          rw [Function.iterate_succ_apply]
          exact hdist_spec (parentOfMap hn ν u)
        have hle_u : dist u ≤ dist (parentOfMap hn ν u) + 1 := Nat.find_min' (hreach u) h2
        omega
      omega
    have hbuild : ∀ (k : ℕ) (u : Fin n), dist u = k →
        ∃ w : (undirectedGraphOfMap hn ν).Walk u ⟨0, hn⟩,
          w.IsPath ∧ (∀ z ∈ w.support, dist z ≤ k) ∧
          (∀ (hu : u ≠ ⟨0, hn⟩), ∃ (h1 : (undirectedGraphOfMap hn ν).Adj u (parentOfMap hn ν u))
            (q : (undirectedGraphOfMap hn ν).Walk (parentOfMap hn ν u) ⟨0, hn⟩),
            w = .cons h1 q) := by
      intro k
      induction k with
      | zero =>
        intro u hu0
        have heq : u = ⟨0, hn⟩ := by simpa [hu0] using hdist_spec u
        subst heq
        refine ⟨.nil, SimpleGraph.Walk.IsPath.nil, ?_, fun h ↦ absurd rfl h⟩
        intro z hz; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        subst hz; exact le_of_eq hu0
      | succ k ih =>
        intro u huk
        have hu : u ≠ ⟨0, hn⟩ := by
          intro h0; subst h0
          have hle : dist ⟨0, hn⟩ ≤ 0 := Nat.find_min' (hreach ⟨0, hn⟩) rfl
          omega
        have hpk : dist (parentOfMap hn ν u) = k := by
          have := hdist_step u hu; omega
        obtain ⟨q, hq_path, hq_supp, _⟩ := ih (parentOfMap hn ν u) hpk
        have hadj := hpar_adj u hu
        have hu_notMem : u ∉ q.support := fun hmem ↦ by
          have := hq_supp u hmem
          omega
        refine ⟨.cons hadj q, SimpleGraph.Walk.IsPath.cons hq_path hu_notMem, ?_,
          fun _ ↦ ⟨hadj, q, rfl⟩⟩
        intro z hz
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact le_of_eq huk
        · exact (hq_supp z hz).trans (Nat.le_succ k)
    obtain ⟨p, hp_path, _, hp_cons⟩ := hbuild (dist v) v rfl
    exact ⟨p, hp_path, hp_cons hv⟩
  intro ⟨ν₁, hν₁⟩ ⟨ν₂, hν₂⟩ heq
  have hG_eq : undirectedGraphOfMap hn ν₁ = undirectedGraphOfMap hn ν₂ := congrArg Subtype.val heq
  have htree := (isTree_undirectedGraphOfMap hn G hν₁).2
  apply Subtype.ext
  funext i
  let v : Fin n := ⟨i.val + 1, by omega⟩
  have hv : v ≠ ⟨0, hn⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp [v] at this; omega
  obtain ⟨p₁, hp₁_path, hadj₁, q₁, hp₁_eq⟩ := hex_path ν₁ hν₁ v hv
  obtain ⟨p₂, hp₂_path, hadj₂, q₂, hp₂_eq⟩ := hex_path ν₂ hν₂ v hv
  let p₂' : (undirectedGraphOfMap hn ν₁).Walk v ⟨0, hn⟩ :=
    p₂.map (SimpleGraph.Hom.ofLE (le_of_eq hG_eq.symm))
  -- Transport `p₂` along `hG_eq` to compare directly with `p₁` via uniqueness of tree paths.
  have hp₂'_path : p₂'.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simpa [p₂'] using hp₂_path.support_nodup
  have huniq : p₁.support = p₂.support := by
    have hp_eq : p₁ = p₂' := (htree.existsUnique_path v ⟨0, hn⟩).unique hp₁_path hp₂'_path
    have hs : p₁.support = p₂'.support := congrArg SimpleGraph.Walk.support hp_eq
    simpa [p₂'] using hs
  rw [hp₁_eq, hp₂_eq, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons] at huniq
  have htail := List.cons.inj huniq |>.2
  have hhead : q₁.support.head? = q₂.support.head? := congrArg List.head? htail
  have hwalk_head : ∀ {H : SimpleGraph (Fin n)} {a b : Fin n} (w : H.Walk a b),
      w.support.head? = some a := fun w ↦ by cases w <;> rfl
  have hq₁ : q₁.support.head? = some (parentOfMap hn ν₁ v) := hwalk_head q₁
  have hq₂ : q₂.support.head? = some (parentOfMap hn ν₂ v) := hwalk_head q₂
  rw [hq₁, hq₂, Option.some.injEq] at hhead
  simpa [v] using hhead

/-- Cardinality equality of Remark 3.1: directed spanning tree maps of `\widetilde{G}` rooted at
`0` have the same cardinality as undirected spanning trees of `G`. -/
theorem natCard_isSpanningTreeMap_eq_natCard_isTree {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    Nat.card {ν : Fin (n - 1) → Fin n // IsSpanningTreeMap hn G ν} =
      Nat.card {T : SimpleGraph (Fin n) // T ≤ G ∧ T.IsTree} := by
  classical
  -- Relate both counts to the determinant of the reduced Laplacian via Kirchhoff & Tutte!
  let D : Digraph (Fin n) := ⟨G.Adj⟩
  have hD_lap : (D.adjMatrix ℤ).laplacian = G.lapMatrix ℤ := by
    ext u v
    rw [Matrix.laplacian_apply, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix]
    have hrow : ∑ w : Fin n, D.adjMatrix ℤ u w = (G.degree u : ℤ) := by
      simp only [Digraph.adjMatrix_apply, D, Finset.sum_boole]
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, Matrix.diagonal_apply_eq, hrow]
      simp [D, SimpleGraph.adjMatrix_apply]
    · simp [huv, D, SimpleGraph.adjMatrix_apply]
  have hkir := SimpleGraph.det_lapMatrix_submatrix_eq_natCard_isTree' (G := G) ℤ ⟨0, hn⟩
  have htut := Digraph.det_laplacian_adjMatrix_submatrix_eq_natCard_isInArborescence ℤ D ⟨0, hn⟩
  rw [hD_lap] at htut
  have hcard_arb : Nat.card {T : Digraph (Fin n) // T ≤ D ∧ T.IsInArborescence ⟨0, hn⟩} =
      Nat.card {T : SimpleGraph (Fin n) // T ≤ G ∧ T.IsTree} := by
    exact_mod_cast htut.symm.trans hkir
  rw [← hcard_arb]
  -- Bijection between `IsSpanningTreeMap hn G` and `{T : Digraph // T ≤ D ∧ T.IsInArborescence 0}`.
  refine Nat.card_congr (Equiv.ofBijective
    (fun ν ↦ ⟨Digraph.parentDigraph ⟨0, hn⟩ (parentOfMap hn ν.1), ?_, ?_⟩)
    ⟨?_, ?_⟩)
  · intro u v huv
    rw [Digraph.parentDigraph_adj] at huv
    rcases huv with ⟨hu, rfl⟩
    have hu0 : u.val ≠ 0 := fun h ↦ hu (Fin.ext h)
    have hueq : u = ⟨(⟨u.val - 1, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hueq, parentOfMap_succ]
    exact (isSpanningTreeMap_iff.mp ν.2).2 ⟨u.val - 1, by omega⟩
  · exact Digraph.isInArborescence_parentDigraph_iff.mpr (isSpanningTreeMap_iff.mp ν.2).1
  · intro ⟨ν₁, _⟩ ⟨ν₂, _⟩ h
    apply Subtype.ext; funext i
    have hdg : Digraph.parentDigraph ⟨0, hn⟩ (parentOfMap hn ν₁) =
        Digraph.parentDigraph ⟨0, hn⟩ (parentOfMap hn ν₂) := congrArg Subtype.val h
    have hi0 : (⟨i.val + 1, by omega⟩ : Fin n) ≠ ⟨0, hn⟩ := fun h0 ↦ by
      have := congrArg Fin.val h0; dsimp at this; omega
    have hadj1 : (Digraph.parentDigraph ⟨0, hn⟩ (parentOfMap hn ν₁)).Adj
        ⟨i.val + 1, by omega⟩ (ν₁ i) := ⟨hi0, parentOfMap_succ hn ν₁ i⟩
    rw [hdg, Digraph.parentDigraph_adj, parentOfMap_succ] at hadj1
    exact hadj1.2.symm
  · rintro ⟨T, hTD, hTarb⟩
    obtain ⟨p, hp0, hpT⟩ := hTarb.exists_parentDigraph_eq
    let ν : Fin (n - 1) → Fin n := fun i ↦ p ⟨i.val + 1, by omega⟩
    have hp_eq : parentOfMap hn ν = p := by
      funext v
      by_cases hv : v.val = 0
      · have hv0 : v = ⟨0, hn⟩ := Fin.ext hv
        rw [hv0, parentOfMap_zero, hp0]
      · have hveq : v = ⟨(⟨v.val - 1, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hveq, parentOfMap_succ]
    have hν : IsSpanningTreeMap hn G ν := isSpanningTreeMap_iff.mpr ⟨by
      rw [hp_eq]
      exact Digraph.isInArborescence_parentDigraph_iff.mp (hpT.symm ▸ hTarb),
      fun i ↦ by
        have hi0 : (⟨i.val + 1, by omega⟩ : Fin n) ≠ ⟨0, hn⟩ := fun h0 ↦ by
          have := congrArg Fin.val h0; dsimp at this; omega
        have hadj : T.Adj ⟨i.val + 1, by omega⟩ (ν i) := by
          rw [← hpT, Digraph.parentDigraph_adj]; exact ⟨hi0, rfl⟩
        exact hTD hadj⟩
    exact ⟨⟨ν, hν⟩, Subtype.ext (by dsimp only; rw [hp_eq, hpT])⟩

/-- **Remark 3.1**: Canonical bijection between undirected spanning trees of `G` and directed
spanning tree maps of `\widetilde{G}` rooted at `0`. -/
noncomputable def spanningTreeEquivSpanningTreeMap {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    {T : SimpleGraph (Fin n) // T ≤ G ∧ T.IsTree} ≃
      {ν : Fin (n - 1) → Fin n // IsSpanningTreeMap hn G ν} := by
  classical
  have hinj := undirectedGraphOfMap_injective hn G
  have hcard : Fintype.card {ν : Fin (n - 1) → Fin n // IsSpanningTreeMap hn G ν} =
      Fintype.card {T : SimpleGraph (Fin n) // T ≤ G ∧ T.IsTree} := by
    simpa only [Nat.card_eq_fintype_card] using natCard_isSpanningTreeMap_eq_natCard_isTree hn G
  exact (Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩)).symm

/-- **Remark 3.1 (Support count)**: The number of monomials in `spanningTreePoly hn G` equals the
number of undirected spanning trees of `G`. -/
theorem card_support_spanningTreePoly_eq_natCard_isTree {n : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin n)) :
    (spanningTreePoly hn G).support.card =
      Nat.card {T : SimpleGraph (Fin n) // T ≤ G ∧ T.IsTree} :=
  (card_support_spanningTreePoly hn G).trans (natCard_isSpanningTreeMap_eq_natCard_isTree hn G)

end Remark31

/-! ### 3. Theorem 1.1: Monotone Lower Bound for Spanning Tree Polynomial of Expanders -/

section Theorem11

/-- Helper: elementary exponential bound `n ≤ 2 ^ (n / 50)` for `n ≥ 500`. -/
private theorem nat_le_two_pow_div_fifty {n : ℕ} (hn : 500 ≤ n) :
    (n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 50) := by
  let k := (n - 500) / 50
  have hn_le : (n : ℝ) ≤ 500 + 50 * ((k + 1 : ℕ) : ℝ) := by
    have : n < 500 + 50 * (k + 1) := by omega
    exact_mod_cast this.le
  -- Use `500 ≤ 2^9 = 512` so there is +1 headroom.
  have hstep9 : ∀ m : ℕ, (500 + 50 * (m + 1) : ℝ) ≤ (2 : ℝ) ^ (10 + m) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [show 10 + (m + 1) = (10 + m) + 1 by omega, pow_succ]
      push_cast at ih ⊢
      linarith
  have hexp_le : ((10 + k : ℕ) : ℝ) ≤ (n : ℝ) / 50 := by
    have : 500 + 50 * k ≤ n := by omega
    have h' : (500 + 50 * k : ℝ) ≤ n := by exact_mod_cast this
    push_cast
    linarith
  calc (n : ℝ) ≤ 500 + 50 * ((k + 1 : ℕ) : ℝ) := hn_le
    _ = 500 + 50 * ((k : ℝ) + 1) := by push_cast; ring
    _ ≤ (2 : ℝ) ^ (10 + k) := by simpa using hstep9 k
    _ = (2 : ℝ) ^ ((10 + k : ℕ) : ℝ) := (Real.rpow_natCast (2 : ℝ) (10 + k)).symm
    _ ≤ (2 : ℝ) ^ ((n : ℝ) / 50) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le

/-- Helper: `(35 / 34) ^ (n - 1) ≥ n * 2 ^ (n / 100)` for `n ≥ 500`. -/
private theorem ratio_pow_ge_mul_two_pow {n : ℕ} (hn : 500 ≤ n) :
    (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 100) ≤ ((35 : ℝ) / 34) ^ (n - 1) := by
  have h24 : (2 : ℝ) ≤ ((35 : ℝ) / 34) ^ (24 : ℝ) := by
    rw [show (24 : ℝ) = ((24 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hbase : (2 : ℝ) ^ ((n : ℝ) / 50 + (n : ℝ) / 100) ≤ ((35 : ℝ) / 34) ^ (n - 1) := by
    have hexp : 24 * ((n : ℝ) / 50 + (n : ℝ) / 100) ≤ ((n - 1 : ℕ) : ℝ) := by
      have hn1 : 1 ≤ n := by omega
      rw [Nat.cast_sub hn1, Nat.cast_one]
      have hn' : (500 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    calc (2 : ℝ) ^ ((n : ℝ) / 50 + (n : ℝ) / 100)
        ≤ (((35 : ℝ) / 34) ^ (24 : ℝ)) ^ ((n : ℝ) / 50 + (n : ℝ) / 100) :=
          Real.rpow_le_rpow (by norm_num) h24 (by positivity)
      _ = ((35 : ℝ) / 34) ^ (24 * ((n : ℝ) / 50 + (n : ℝ) / 100)) := by
          rw [← Real.rpow_mul (by norm_num)]
      _ ≤ ((35 : ℝ) / 34) ^ ((n - 1 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = ((35 : ℝ) / 34) ^ (n - 1) := Real.rpow_natCast _ _
  calc (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 100)
      ≤ (2 : ℝ) ^ ((n : ℝ) / 50) * (2 : ℝ) ^ ((n : ℝ) / 100) :=
        mul_le_mul_of_nonneg_right (nat_le_two_pow_div_fifty hn) (by positivity)
    _ = (2 : ℝ) ^ ((n : ℝ) / 50 + (n : ℝ) / 100) := (Real.rpow_add (by norm_num) _ _).symm
    _ ≤ ((35 : ℝ) / 34) ^ (n - 1) := hbase

/-- **Theorem 1.1 (`thm:spanning-tree`)**:
For every `ε > 0`, there exist `d₀, N₀ : ℕ` and `c > 0` such that for every `d ≥ d₀`, `n ≥ N₀`,
and `d`-regular graph `G` on `Fin n` with second-largest adjacency eigenvalue `λ₂ ≤ d ^ (1 - ε)`,
every monotone arithmetic circuit `C` computing the directed spanning tree polynomial
`ST_n(\widetilde{G})` has size at least `2 ^ (c * n)`. -/
theorem spanning_tree_expander_monotone_lower_bound :
    ∀ ε : ℝ, 0 < ε → ∃ (d₀ N₀ : ℕ) (c : ℝ), 0 < c ∧
      ∀ (d n : ℕ) (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        d₀ ≤ d → N₀ ≤ n → G.IsRegularOfDegree d →
        secondAdjEigenvalue G ≤ (d : ℝ) ^ (1 - ε) →
        ∀ C : MonotoneCircuit (n - 1) n,
          monotoneCircuitPoly C = spanningTreePoly hn G →
          (2 : ℝ) ^ (c * (n : ℝ)) ≤ (C.size : ℝ) := by
  classical
  intro ε hε
  let d₀ : ℕ := max 36 (Nat.ceil ((36 : ℝ) ^ (1 / ε)) + 1)
  refine ⟨d₀, 500, 1 / 100, by norm_num, ?_⟩
  intro d n hn G _ hd hn500 hreg hlam C hC
  have hd36 : (36 : ℝ) ≤ d := by
    have : 36 ≤ d := le_trans (le_max_left _ _) hd
    exact_mod_cast this
  have hd_pos : (0 : ℝ) < d := by linarith
  have hlam_le : secondAdjEigenvalue G ≤ (d : ℝ) / 36 := by
    have hd_ceil : (36 : ℝ) ^ (1 / ε) ≤ d := by
      have h1 : Nat.ceil ((36 : ℝ) ^ (1 / ε)) ≤ d :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hd)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hd_eps : (36 : ℝ) ≤ (d : ℝ) ^ ε := by
      calc (36 : ℝ) = ((36 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (d : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hd_ceil hε.le
    have hpow_eq : (d : ℝ) ^ (1 - ε) = (d : ℝ) / (d : ℝ) ^ ε := by
      rw [Real.rpow_sub hd_pos, Real.rpow_one]
    have hdiv : (d : ℝ) / (d : ℝ) ^ ε ≤ (d : ℝ) / 36 :=
      div_le_div_of_nonneg_left hd_pos.le (by norm_num) hd_eps
    linarith
  -- Step 1: Lower bound `|mon(ST_n(\widetilde{G}))|` via Theorem 3.2 and Remark 3.1.
  set f := spanningTreePoly hn G
  have hf_supp_ge : ((35 : ℝ) / 36 * (d : ℝ)) ^ (n - 1) / (n : ℝ) ≤ (f.support.card : ℝ) := by
    rw [card_support_spanningTreePoly_eq_natCard_isTree hn G]
    have htree := card_spanningTrees_ge_of_isRegular (by omega : 1 < n) G hreg (by linarith)
    have hgap : (35 : ℝ) / 36 * (d : ℝ) ≤ (d : ℝ) - secondAdjEigenvalue G := by linarith
    have hpow : ((35 : ℝ) / 36 * (d : ℝ)) ^ (n - 1) ≤ ((d : ℝ) - secondAdjEigenvalue G) ^ (n - 1) :=
      pow_le_pow_left₀ (by positivity) hgap (n - 1)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ hn_pos]
    linarith
  -- Step 2: Apply Theorem 2.1 (`monotone_circuit_structure`) to `C`.
  obtain ⟨S, a, b, ha_mono, hb_mono, hbal, ha_sm, hb_sm, hle_f, hsum_f⟩ :=
    monotone_circuit_structure (by omega : 2 < n - 1) C hC (isSetMultilinear_spanningTreePoly hn G)
  -- Step 3: Upper bound `|(a t * b t).support|` for each `t : Fin C.size`.
  have hterm_card : ∀ t : Fin C.size,
      ((a t * b t).support.card : ℝ) ≤ ((17 : ℝ) / 18 * (d : ℝ)) ^ (n - 1) := by
    intro t
    let X : Fin (n - 1) → Finset (Fin n) := fun i ↦
      Finset.univ.filter fun j : Fin n ↦ ∃ e ∈ (a t * b t).support, e (i, j) = 1
    -- Every `e ∈ (a t * b t).support` is `setMultilinearExp ν` with `ν i ∈ X i`.
    have hcard_le_prod : (a t * b t).support.card ≤ ∏ i : Fin (n - 1), (X i).card := by
      have hsub : (a t * b t).support ⊆
          (Fintype.piFinset X).image setMultilinearExp := by
        intro e he
        have hef : e ∈ f.support :=
          support_subset_of_polyLe ((ha_mono t).mul (hb_mono t)) (hle_f t) he
        obtain ⟨bc, hbc⟩ := isSetMultilinear_spanningTreePoly hn G e hef
        let ν : Fin (n - 1) → Fin n := fun i ↦ (bc ⟨i, Finset.mem_univ i⟩).1.2
        have hνe : setMultilinearExp ν = e := by
          rw [← hbc]
          ext ⟨i, j⟩
          rw [setMultilinearExp_apply,
            MvPolynomial.blockMonomial_apply_of_eq bc (i := ⟨i, Finset.mem_univ i⟩)
              (v := (i, j)) rfl]
          have hfst : (bc ⟨i, Finset.mem_univ i⟩).1.1 = i := (bc ⟨i, Finset.mem_univ i⟩).2
          have hpair : (bc ⟨i, Finset.mem_univ i⟩).1 = (i, j) ↔ ν i = j :=
            ⟨fun hp ↦ congrArg Prod.snd hp, fun hj ↦ Prod.ext hfst hj⟩
          simp [hpair]
        refine Finset.mem_image.mpr ⟨ν, Fintype.mem_piFinset.mpr fun i ↦ ?_, hνe⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, ?_⟩
        rw [← hνe, setMultilinearExp_apply, ite_eq_left rfl]
      calc (a t * b t).support.card
          ≤ ((Fintype.piFinset X).image setMultilinearExp).card := Finset.card_le_card hsub
        _ ≤ (Fintype.piFinset X).card := Finset.card_image_le
        _ = ∏ i : Fin (n - 1), (X i).card := Fintype.card_piFinset X
    -- Every `j ∈ X i` is a neighbor of `u_i = ⟨i + 1, _⟩` in `G`.
    let vert : Fin (n - 1) → Fin n := fun i ↦ ⟨i.val + 1, by omega⟩
    have hvert_inj : Function.Injective vert := fun i j h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp [vert] at this; omega)
    have hX_sub : ∀ i : Fin (n - 1), X i ⊆ G.neighborFinset (vert i) := by
      intro i j hj
      obtain ⟨e, he, he1⟩ := (Finset.mem_filter.mp hj).2
      have hef : e ∈ f.support :=
        support_subset_of_polyLe ((ha_mono t).mul (hb_mono t)) (hle_f t) he
      obtain ⟨bc, hbc⟩ := isSetMultilinear_spanningTreePoly hn G e hef
      let ν : Fin (n - 1) → Fin n := fun k ↦ (bc ⟨k, Finset.mem_univ k⟩).1.2
      have hνe : setMultilinearExp ν = e := by
        rw [← hbc]
        ext ⟨k, l⟩
        rw [setMultilinearExp_apply,
          MvPolynomial.blockMonomial_apply_of_eq bc (i := ⟨k, Finset.mem_univ k⟩)
            (v := (k, l)) rfl]
        have hfst : (bc ⟨k, Finset.mem_univ k⟩).1.1 = k := (bc ⟨k, Finset.mem_univ k⟩).2
        have hpair : (bc ⟨k, Finset.mem_univ k⟩).1 = (k, l) ↔ ν k = l :=
          ⟨fun hp ↦ congrArg Prod.snd hp, fun hl ↦ Prod.ext hfst hl⟩
        simp [hpair]
      have hν_tree : IsSpanningTreeMap hn G ν := by
        by_contra hnot
        have hcoeff0 := coeff_spanningTreePoly_of_not_isSpanningTreeMap hn G hnot
        rw [hνe] at hcoeff0
        exact MvPolynomial.mem_support_iff.mp hef hcoeff0
      have hνi : ν i = j := by
        rw [← hνe, setMultilinearExp_apply] at he1
        by_contra hne
        rw [ite_eq_right hne] at he1
        exact Nat.zero_ne_one he1
      rw [SimpleGraph.mem_neighborFinset, ← hνi]
      exact (isSpanningTreeMap_iff.mp hν_tree).2 i
    -- 2-cycle exclusion across `(S t, (S t)ᶜ)`.
    have hno_2cycle : ∀ (i j : Fin (n - 1)), i ∈ S t → j ∈ (S t)ᶜ →
        ¬ (vert j ∈ X i ∧ vert i ∈ X j) := by
      intro i j hi hj ⟨hji, hij⟩
      obtain ⟨e₁, he₁, he₁_val⟩ := (Finset.mem_filter.mp hji).2
      obtain ⟨e₂, he₂, he₂_val⟩ := (Finset.mem_filter.mp hij).2
      obtain ⟨ea₁, hea₁, eb₁, heb₁, rfl⟩ :=
        Finset.mem_add.mp (MvPolynomial.support_mul (a t) (b t) he₁)
      obtain ⟨ea₂, hea₂, eb₂, heb₂, rfl⟩ :=
        Finset.mem_add.mp (MvPolynomial.support_mul (a t) (b t) he₂)
      have hea₁_val : ea₁ (i, vert j) = 1 := by
        obtain ⟨bc, rfl⟩ := hb_sm t eb₁ heb₁
        have hi_not : i ∉ (S t)ᶜ := Finset.notMem_compl.mpr hi
        have hb0 : MvPolynomial.blockMonomial (Prod.fst : Fin (n - 1) × Fin n → Fin (n - 1))
            (S t)ᶜ bc (i, vert j) = 0 :=
          MvPolynomial.blockMonomial_apply_of_notMem Prod.fst bc (v := (i, vert j)) hi_not
        rw [Finsupp.add_apply, hb0, add_zero] at he₁_val
        exact he₁_val
      have heb₂_val : eb₂ (j, vert i) = 1 := by
        obtain ⟨bc, rfl⟩ := ha_sm t ea₂ hea₂
        have hj_not : j ∉ S t := Finset.mem_compl.mp hj
        have ha0 : MvPolynomial.blockMonomial (Prod.fst : Fin (n - 1) × Fin n → Fin (n - 1))
            (S t) bc (j, vert i) = 0 :=
          MvPolynomial.blockMonomial_apply_of_notMem Prod.fst bc (v := (j, vert i)) hj_not
        rw [Finsupp.add_apply, ha0, zero_add] at he₂_val
        exact he₂_val
      have he₃ : ea₁ + eb₂ ∈ f.support :=
        support_subset_of_polyLe ((ha_mono t).mul (hb_mono t)) (hle_f t)
          (add_mem_support_mul_of_monotone (ha_mono t) (hb_mono t) hea₁ heb₂)
      obtain ⟨bc, hbc⟩ := isSetMultilinear_spanningTreePoly hn G (ea₁ + eb₂) he₃
      let ν : Fin (n - 1) → Fin n := fun k ↦ (bc ⟨k, Finset.mem_univ k⟩).1.2
      have hνe : setMultilinearExp ν = ea₁ + eb₂ := by
        rw [← hbc]
        ext ⟨k, l⟩
        rw [setMultilinearExp_apply,
          MvPolynomial.blockMonomial_apply_of_eq bc (i := ⟨k, Finset.mem_univ k⟩)
            (v := (k, l)) rfl]
        have hfst : (bc ⟨k, Finset.mem_univ k⟩).1.1 = k := (bc ⟨k, Finset.mem_univ k⟩).2
        have hpair : (bc ⟨k, Finset.mem_univ k⟩).1 = (k, l) ↔ ν k = l :=
          ⟨fun hp ↦ congrArg Prod.snd hp, fun hl ↦ Prod.ext hfst hl⟩
        simp [hpair]
      have hν_tree : IsSpanningTreeMap hn G ν := by
        by_contra hnot
        have hcoeff0 := coeff_spanningTreePoly_of_not_isSpanningTreeMap hn G hnot
        rw [hνe] at hcoeff0
        exact MvPolynomial.mem_support_iff.mp he₃ hcoeff0
      have hνi : ν i = vert j := by
        have hval : setMultilinearExp ν (i, vert j) ≥ 1 := by
          rw [hνe, Finsupp.add_apply, hea₁_val]; omega
        rw [setMultilinearExp_apply] at hval
        by_contra hne
        rw [ite_eq_right hne] at hval
        omega
      have hνj : ν j = vert i := by
        have hval : setMultilinearExp ν (j, vert i) ≥ 1 := by
          rw [hνe, Finsupp.add_apply, heb₂_val]; omega
        rw [setMultilinearExp_apply] at hval
        by_contra hne
        rw [ite_eq_right hne] at hval
        omega
      have hper : ∀ k : ℕ, (parentOfMap hn ν)^[k] (vert i) = vert i ∨
          (parentOfMap hn ν)^[k] (vert i) = vert j := by
        intro k
        induction k with
        | zero => left; rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          rcases ih with h | h
          · right; rw [h]; dsimp only [vert]; rw [parentOfMap_succ, hνi]
          · left; rw [h]; dsimp only [vert]; rw [parentOfMap_succ, hνj]
      obtain ⟨k, hk⟩ := (isSpanningTreeMap_iff.mp hν_tree).1 (vert i)
      rcases hper k with h | h
      · have : (vert i).val = 0 := congrArg Fin.val (h.symm.trans hk)
        dsimp [vert] at this; omega
      · have : (vert j).val = 0 := congrArg Fin.val (h.symm.trans hk)
        dsimp [vert] at this; omega
    -- Inject `G.interedges A B` into the missing edges `Σ i, (G.neighborFinset (vert i) \ X i)`.
    let A : Finset (Fin n) := (S t).image vert
    let B : Finset (Fin n) := (S t)ᶜ.image vert
    have hAB_le_missing : #(G.interedges A B) ≤
        ∑ i : Fin (n - 1), (G.neighborFinset (vert i) \ X i).card := by
      let Tset : Finset (Fin (n - 1) × Fin n) :=
        Finset.univ.sigma (fun i : Fin (n - 1) ↦ G.neighborFinset (vert i) \ X i) |>.map
          ⟨fun p ↦ (p.1, p.2), fun p q h ↦ by
            cases p; cases q; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl⟩
      have hTcard : Tset.card = ∑ i : Fin (n - 1), (G.neighborFinset (vert i) \ X i).card := by
        rw [Finset.card_map, Finset.card_sigma]
      rw [← hTcard]
      have hidx_of : ∀ v : Fin n, v ≠ ⟨0, hn⟩ → ∃! i : Fin (n - 1), vert i = v := fun v hv ↦ by
        have hv0 : v.val ≠ 0 := fun h ↦ hv (Fin.ext h)
        refine ⟨⟨v.val - 1, by omega⟩, Fin.ext (by dsimp [vert]; omega), fun j hj ↦ ?_⟩
        exact Fin.ext (by have := congrArg Fin.val hj; dsimp [vert] at this; simp only; omega)
      let idxOf : Fin n → Fin (n - 1) := fun v ↦
        if h : 0 < v.val then ⟨v.val - 1, by omega⟩ else ⟨0, by omega⟩
      have hvert_idx : ∀ i : Fin (n - 1), idxOf (vert i) = i := fun i ↦ by
        simp [idxOf, vert]
      let φ : Fin n × Fin n → Fin (n - 1) × Fin n := fun p ↦
        if p.2 ∉ X (idxOf p.1) then (idxOf p.1, p.2) else (idxOf p.2, p.1)
      refine Finset.card_le_card_of_injOn φ ?_ ?_
      · intro p hp
        obtain ⟨hpA, hpB, hadj⟩ := G.mem_interedges_iff.mp hp
        obtain ⟨i, hiS, hi_eq⟩ := Finset.mem_image.mp hpA
        obtain ⟨j, hjS, hj_eq⟩ := Finset.mem_image.mp hpB
        have hpi : idxOf p.1 = i := by rw [← hi_eq, hvert_idx]
        have hpj : idxOf p.2 = j := by rw [← hj_eq, hvert_idx]
        rw [Finset.mem_coe, Finset.mem_map]
        dsimp only [φ]
        by_cases hnot : p.2 ∉ X (idxOf p.1)
        · rw [ite_eq_left hnot]
          refine ⟨⟨i, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ i,
            Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G (vert i) p.2).mpr
              (hi_eq ▸ hadj), hpi ▸ hnot⟩⟩, ?_⟩
          rw [hpi]; rfl
        · rw [ite_eq_right hnot]
          push Not at hnot
          have hp1_not : p.1 ∉ X j := by
            intro hin
            exact hno_2cycle i j hiS hjS ⟨hj_eq ▸ (hpi ▸ hnot), hi_eq ▸ hin⟩
          refine ⟨⟨j, p.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ j,
            Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G (vert j) p.1).mpr
              (hj_eq ▸ hadj.symm), hp1_not⟩⟩, ?_⟩
          rw [hpj]; rfl
      · intro p hp q hq hφ
        obtain ⟨hpA, hpB, _⟩ := G.mem_interedges_iff.mp hp
        obtain ⟨hqA, hqB, _⟩ := G.mem_interedges_iff.mp hq
        obtain ⟨ip, hipS, hip_eq⟩ := Finset.mem_image.mp hpA
        obtain ⟨jp, hjpS, hjp_eq⟩ := Finset.mem_image.mp hpB
        obtain ⟨iq, hiqS, hiq_eq⟩ := Finset.mem_image.mp hqA
        obtain ⟨jq, hjqS, hjq_eq⟩ := Finset.mem_image.mp hqB
        have h1p : idxOf p.1 = ip := by rw [← hip_eq, hvert_idx]
        have h2p : idxOf p.2 = jp := by rw [← hjp_eq, hvert_idx]
        have h1q : idxOf q.1 = iq := by rw [← hiq_eq, hvert_idx]
        have h2q : idxOf q.2 = jq := by rw [← hjq_eq, hvert_idx]
        dsimp only [φ] at hφ
        by_cases h1 : p.2 ∉ X (idxOf p.1) <;> by_cases h2 : q.2 ∉ X (idxOf q.1)
        · rw [ite_eq_left h1, ite_eq_left h2, Prod.mk.injEq, h1p, h1q] at hφ
          exact Prod.ext (by rw [← hip_eq, ← hiq_eq, hφ.1]) hφ.2
        · rw [ite_eq_left h1, ite_eq_right h2, Prod.mk.injEq, h1p, h2q] at hφ
          exact absurd (hφ.1 ▸ hipS) (Finset.mem_compl.mp hjqS)
        · rw [ite_eq_right h1, ite_eq_left h2, Prod.mk.injEq, h2p, h1q] at hφ
          exact absurd (hφ.1.symm ▸ hiqS) (Finset.mem_compl.mp hjpS)
        · rw [ite_eq_right h1, ite_eq_right h2, Prod.mk.injEq, h2p, h2q] at hφ
          exact Prod.ext hφ.2 (by rw [← hjp_eq, ← hjq_eq, hφ.1])
    -- Convert missing edges to upper bound on `∑ i, (X i).card`.
    have hsum_X : ∑ i : Fin (n - 1), (X i).card + #(G.interedges A B) ≤ d * (n - 1) := by
      have hpart : ∀ i : Fin (n - 1),
          (X i).card + (G.neighborFinset (vert i) \ X i).card = d := fun i ↦ by
        rw [add_comm, Finset.card_sdiff_add_card_eq_card (hX_sub i),
          SimpleGraph.card_neighborFinset_eq_degree, hreg (vert i)]
      have htot : (∑ i : Fin (n - 1), (X i).card) +
          (∑ i : Fin (n - 1), (G.neighborFinset (vert i) \ X i).card) = d * (n - 1) := by
        rw [← Finset.sum_add_distrib]
        simp [hpart, mul_comm]
      omega
    -- Lower bound `#(G.interedges A B)` using one-sided edge expansion!
    have hA_card : A.card = (S t).card := Finset.card_image_of_injective _ hvert_inj
    have hAB_ge : (d : ℝ) * ((n - 1 : ℕ) : ℝ) / 18 ≤ (#(G.interedges A B) : ℝ) := by
      have hAc_sub : Aᶜ ⊆ insert ⟨0, hn⟩ B := by
        intro v hv
        by_cases hv0 : v = ⟨0, hn⟩
        · rw [hv0]; exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
          have hv_pos : v.val ≠ 0 := fun h ↦ hv0 (Fin.ext h)
          let i : Fin (n - 1) := ⟨v.val - 1, by omega⟩
          have hvi : vert i = v := Fin.ext (by dsimp [vert, i]; omega)
          refine ⟨i, Finset.mem_compl.mpr fun hiS ↦ ?_, hvi⟩
          exact (Finset.mem_compl.mp hv) (Finset.mem_image.mpr ⟨i, hiS, hvi⟩)
      have hcut_diff : #(G.interedges A Aᶜ) ≤ #(G.interedges A B) + d := by
        have hsub_e : G.interedges A Aᶜ ⊆
            G.interedges A B ∪ G.interedges A {⟨0, hn⟩} := by
          intro p hp
          obtain ⟨hpA, hpAc, hadj⟩ := G.mem_interedges_iff.mp hp
          rcases Finset.mem_insert.mp (hAc_sub hpAc) with hp0 | hpB
          · exact Finset.mem_union_right _ (G.mem_interedges_iff.mpr
              ⟨hpA, Finset.mem_singleton.mpr hp0, hadj⟩)
          · exact Finset.mem_union_left _ (G.mem_interedges_iff.mpr ⟨hpA, hpB, hadj⟩)
        have hdeg0 : #(G.interedges A {⟨0, hn⟩}) ≤ d := by
          have hsub0 : (G.interedges A {⟨0, hn⟩}).image Prod.fst ⊆
              G.neighborFinset ⟨0, hn⟩ := by
            intro u hu
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨_, hp0, hadj⟩ := G.mem_interedges_iff.mp hp
            rw [Finset.mem_singleton.mp hp0] at hadj
            exact (SimpleGraph.mem_neighborFinset G ⟨0, hn⟩ p.1).mpr hadj.symm
          have hinj0 : Set.InjOn Prod.fst (G.interedges A {⟨0, hn⟩} : Set (Fin n × Fin n)) := by
            intro p hp q hq h1
            have hp0 := Finset.mem_singleton.mp (G.mem_interedges_iff.mp hp).2.1
            have hq0 := Finset.mem_singleton.mp (G.mem_interedges_iff.mp hq).2.1
            exact Prod.ext h1 (hp0.trans hq0.symm)
          calc #(G.interedges A {⟨0, hn⟩})
              = ((G.interedges A {⟨0, hn⟩}).image Prod.fst).card :=
                (Finset.card_image_of_injOn hinj0).symm
            _ ≤ (G.neighborFinset ⟨0, hn⟩).card := Finset.card_le_card hsub0
            _ = d := by rw [SimpleGraph.card_neighborFinset_eq_degree, hreg ⟨0, hn⟩]
        exact (Finset.card_le_card hsub_e).trans ((Finset.card_union_le _ _).trans (by omega))
      have hexp := card_interedges_compl_ge hreg (by simp; omega) A
      simp only [Fintype.card_fin] at hexp
      have hbal_t := isNearlyBalanced_iff.mp (hbal t)
      have hA_lo : ((n - 1 : ℕ) : ℝ) / 3 ≤ (#A : ℝ) := by
        rw [hA_card]
        have : ((n - 1 : ℕ) : ℝ) ≤ 3 * ((S t).card : ℝ) := by exact_mod_cast hbal_t.1
        linarith
      have hAc_lo : ((n - 1 : ℕ) : ℝ) / 3 ≤ (#Aᶜ : ℝ) := by
        have hsumA : A.card + Aᶜ.card = n := by
          have h := Finset.card_add_card_compl A
          simp only [Fintype.card_fin] at h
          exact h
        have : n - 1 ≤ 3 * Aᶜ.card := by rw [hA_card] at hsumA; omega
        have h' : ((n - 1 : ℕ) : ℝ) ≤ 3 * (#Aᶜ : ℝ) := by exact_mod_cast this
        linarith
      have hgap : (35 : ℝ) / 36 * (d : ℝ) ≤ (d : ℝ) - secondAdjEigenvalue G := by linarith
      have hprod_lo : ((35 : ℝ) / 36 * (d : ℝ)) * (((n - 1 : ℕ) : ℝ) / 3) *
            (((n - 1 : ℕ) : ℝ) / 3) / (n : ℝ) ≤
          (#(G.interedges A Aᶜ) : ℝ) := by
        refine le_trans ?_ hexp
        gcongr
        · exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
        · linarith
      have hcut_diff_r : (#(G.interedges A Aᶜ) : ℝ) ≤ (#(G.interedges A B) : ℝ) + (d : ℝ) := by
        exact_mod_cast hcut_diff
      have hn1_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hn_ge : (500 : ℝ) ≤ n := by exact_mod_cast hn500
      have halg : (d : ℝ) * (((n : ℝ) - 1) / 18 + 1) ≤
          (35 : ℝ) / 36 * (d : ℝ) * (((n : ℝ) - 1) / 3) * (((n : ℝ) - 1) / 3) / (n : ℝ) := by
        have h1 : (((n : ℝ) - 1) / 18 + 1) * (n : ℝ) ≤
            (35 : ℝ) / 36 * (((n : ℝ) - 1) / 3) * (((n : ℝ) - 1) / 3) := by
          nlinarith
        rw [le_div_iff₀ (by linarith : (0 : ℝ) < n)]
        have h2 := mul_le_mul_of_nonneg_left h1 hd_pos.le
        linarith
      rw [hn1_eq] at hprod_lo ⊢
      linarith
    -- Apply AM-GM to `∏ i, (X i).card`.
    have hsum_X_r : (∑ i : Fin (n - 1), ((X i).card : ℝ)) ≤
        (17 : ℝ) / 18 * (d : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      have h1 : (∑ i : Fin (n - 1), ((X i).card : ℝ)) + (#(G.interedges A B) : ℝ) ≤
          (d : ℝ) * ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast hsum_X
      linarith
    have hm_pos : (0 : ℝ) < (n - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin (n - 1) ↦ ((n - 1 : ℕ) : ℝ)⁻¹)
      (fun i : Fin (n - 1) ↦ ((X i).card : ℝ))
      (fun _ _ ↦ by positivity)
      (by simp [hm_pos.ne'])
      (fun _ _ ↦ Nat.cast_nonneg _)
    have hprod_rpow : (∏ i : Fin (n - 1), ((X i).card : ℝ)) ^ (((n - 1 : ℕ) : ℝ)⁻¹) ≤
        (17 : ℝ) / 18 * (d : ℝ) := by
      calc (∏ i : Fin (n - 1), ((X i).card : ℝ)) ^ (((n - 1 : ℕ) : ℝ)⁻¹)
          = ∏ i : Fin (n - 1), ((X i).card : ℝ) ^ (((n - 1 : ℕ) : ℝ)⁻¹) :=
            (Real.finsetProd_rpow Finset.univ _ (fun _ _ ↦ Nat.cast_nonneg _) _).symm
        _ ≤ ∑ i : Fin (n - 1), ((n - 1 : ℕ) : ℝ)⁻¹ * ((X i).card : ℝ) := hamgm
        _ = ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - 1), ((X i).card : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ ((n - 1 : ℕ) : ℝ)⁻¹ * ((17 : ℝ) / 18 * (d : ℝ) * ((n - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_X_r (by positivity)
        _ = (17 : ℝ) / 18 * (d : ℝ) := by field_simp
    have hprod_pow : (∏ i : Fin (n - 1), ((X i).card : ℝ)) ≤
        ((17 : ℝ) / 18 * (d : ℝ)) ^ (n - 1) := by
      have hprod_nn : 0 ≤ ∏ i : Fin (n - 1), ((X i).card : ℝ) :=
        Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have hpow_le := Real.rpow_le_rpow (Real.rpow_nonneg hprod_nn _) hprod_rpow
        (Nat.cast_nonneg (n - 1))
      rw [← Real.rpow_mul hprod_nn, inv_mul_cancel₀ hm_pos.ne', Real.rpow_one, Real.rpow_natCast]
        at hpow_le
      exact hpow_le
    calc ((a t * b t).support.card : ℝ)
        ≤ ((∏ i : Fin (n - 1), (X i).card : ℕ) : ℝ) := by exact_mod_cast hcard_le_prod
      _ = ∏ i : Fin (n - 1), ((X i).card : ℝ) := by push_cast; rfl
      _ ≤ ((17 : ℝ) / 18 * (d : ℝ)) ^ (n - 1) := hprod_pow
  -- Step 4: Union bound over the `C.size` terms.
  have hsupp_union : f.support ⊆ Finset.univ.biUnion fun t : Fin C.size ↦ (a t * b t).support := by
    intro e he
    rw [Finset.mem_biUnion]
    by_contra! hnot
    have hcoeff0 : f.coeff e = 0 := by
      rw [hsum_f, MvPolynomial.coeff_sum]
      exact Finset.sum_eq_zero fun t _ ↦
        MvPolynomial.notMem_support_iff.mp (hnot t (Finset.mem_univ t))
    exact MvPolynomial.mem_support_iff.mp he hcoeff0
  have hf_supp_le : (f.support.card : ℝ) ≤
      (C.size : ℝ) * ((17 : ℝ) / 18 * (d : ℝ)) ^ (n - 1) := by
    have h1 : f.support.card ≤ ∑ t : Fin C.size, (a t * b t).support.card :=
      (Finset.card_le_card hsupp_union).trans Finset.card_biUnion_le
    calc (f.support.card : ℝ)
        ≤ ∑ t : Fin C.size, ((a t * b t).support.card : ℝ) := by exact_mod_cast h1
      _ ≤ ∑ _t : Fin C.size, ((17 : ℝ) / 18 * (d : ℝ)) ^ (n - 1) :=
          Finset.sum_le_sum fun t _ ↦ hterm_card t
      _ = (C.size : ℝ) * ((17 : ℝ) / 18 * (d : ℝ)) ^ (n - 1) := by simp
  -- Step 5: Cancel `d ^ (n - 1)` and apply `ratio_pow_ge_mul_two_pow`.
  have hden_pos : (0 : ℝ) < ((17 : ℝ) / 18 * (d : ℝ)) ^ (n - 1) := by positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hratio : ((35 : ℝ) / 34) ^ (n - 1) / (n : ℝ) ≤ (C.size : ℝ) := by
    have hcomb := hf_supp_ge.trans hf_supp_le
    have hdiv : ((35 : ℝ) / 36 * (d : ℝ)) ^ (n - 1) /
          (((17 : ℝ) / 18 * (d : ℝ)) ^ (n - 1) * (n : ℝ)) ≤ (C.size : ℝ) := by
      rw [div_le_iff₀ (mul_pos hden_pos hn_pos)]
      rw [div_le_iff₀ hn_pos] at hcomb
      linarith
    have heq : ((35 : ℝ) / 36 * (d : ℝ)) ^ (n - 1) /
          (((17 : ℝ) / 18 * (d : ℝ)) ^ (n - 1) * (n : ℝ)) =
        ((35 : ℝ) / 34) ^ (n - 1) / (n : ℝ) := by
      rw [← div_div, ← div_pow]
      have hfrac : (35 : ℝ) / 36 * (d : ℝ) / ((17 : ℝ) / 18 * (d : ℝ)) = 35 / 34 := by
        field_simp
        ring
      rw [hfrac]
    rwa [heq] at hdiv
  have hbound := ratio_pow_ge_mul_two_pow hn500
  have hfinal : (2 : ℝ) ^ (1 / 100 * (n : ℝ)) ≤ ((35 : ℝ) / 34) ^ (n - 1) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos, one_div_mul_eq_div, mul_comm]
    exact hbound
  exact hfinal.trans hratio

/-! ### 4. Non-Degenerate Intended-Domain Witness for Theorem 1.1 -/

/-- The cocktail party graph `K_{2m} \ M` on `2m` vertices: vertices `u` and `v` are adjacent iff
they lie in different pairs (`u.val / 2 ≠ v.val / 2`). It is `(2m - 2)`-regular, non-complete
for `m ≥ 1`, and has `λ₂ ≤ 0`. -/
def cocktailPartyGraph (m : ℕ) : SimpleGraph (Fin (2 * m)) where
  Adj u v := u.val / 2 ≠ v.val / 2
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- Decidability of adjacency in `cocktailPartyGraph m`. -/
instance (m : ℕ) : DecidableRel (cocktailPartyGraph m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.val / 2 ≠ v.val / 2))

/-- The cocktail party graph on `2m` vertices is `(2m - 2)`-regular. -/
theorem cocktailPartyGraph_isRegular (m : ℕ) :
    (cocktailPartyGraph m).IsRegularOfDegree (2 * m - 2) := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let partner : Fin (2 * m) :=
    if h : v.val % 2 = 0 then ⟨v.val + 1, by omega⟩ else ⟨v.val - 1, by omega⟩
  have hne : partner ≠ v := by
    dsimp [partner]; split_ifs with h <;> intro heq <;>
      (have hv := congrArg Fin.val heq; simp only at hv; omega)
  have hfilt : (cocktailPartyGraph m).neighborFinset v =
      Finset.univ \ ({v, partner} : Finset (Fin (2 * m))) := by
    ext u
    rw [SimpleGraph.mem_neighborFinset]
    simp only [cocktailPartyGraph, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    constructor
    · intro hadj
      refine ⟨fun h ↦ hadj (by subst h; rfl), fun h ↦ hadj ?_⟩
      subst h
      dsimp [partner]
      split_ifs with h0 <;> (simp only; omega)
    · rintro ⟨h1, h2⟩ heq
      have h1' : u.val ≠ v.val := fun h ↦ h1 (Fin.ext h)
      have h2' : u.val ≠ partner.val := fun h ↦ h2 (Fin.ext h)
      dsimp [partner] at h2'
      split_ifs at h2' with h0 <;> (simp only at h2'; omega)
  rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_pair hne.symm]

/-- The cocktail party graph on `2m` vertices (`m ≥ 2`) has `secondAdjEigenvalue ≤ 0`. -/
theorem cocktailPartyGraph_secondAdjEigenvalue_le_zero {m : ℕ} (hm : 2 ≤ m) :
    secondAdjEigenvalue (cocktailPartyGraph m) ≤ 0 := by
  let G := cocktailPartyGraph m
  let hA := G.isHermitian_adjMatrix ℝ
  have hV : 1 < Fintype.card (Fin (2 * m)) := by simp; omega
  have hlam2 : secondAdjEigenvalue G = hA.eigenvalues₀ ⟨1, hV⟩ :=
    secondAdjEigenvalue_eq_eigenvalues₀ G hV
  rw [hlam2]
  -- For any zero-sum vector `x`, `x ⬝ᵥ (A *ᵥ x) = - ∑ k : Fin m, (x (2k) + x (2k+1)) ^ 2 ≤ 0`.
  have hneg : ∀ x : Fin (2 * m) → ℝ, ∑ v : Fin (2 * m), x v = 0 →
      x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ 0 := by
    intro x hx
    have hrow : ∀ v : Fin (2 * m),
        (G.adjMatrix ℝ *ᵥ x) v =
          -(x ⟨2 * (v.val / 2), by omega⟩ + x ⟨2 * (v.val / 2) + 1, by omega⟩) := by
      intro v
      rw [SimpleGraph.adjMatrix_mulVec_apply]
      let p0 : Fin (2 * m) := ⟨2 * (v.val / 2), by omega⟩
      let p1 : Fin (2 * m) := ⟨2 * (v.val / 2) + 1, by omega⟩
      have hp01 : p0 ≠ p1 := fun h ↦ by have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
      have hcompl : (G.neighborFinset v)ᶜ = {p0, p1} := by
        ext u
        rw [Finset.mem_compl, SimpleGraph.mem_neighborFinset]
        simp only [G, cocktailPartyGraph, not_ne_iff, Finset.mem_insert, Finset.mem_singleton,
          Fin.ext_iff, p0, p1]
        omega
      have htot : (∑ u ∈ G.neighborFinset v, x u) + (∑ u ∈ (G.neighborFinset v)ᶜ, x u) = 0 := by
        rw [Finset.sum_add_sum_compl, hx]
      rw [hcompl, Finset.sum_pair hp01] at htot
      linarith
    have hsum : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
        -(∑ k : Fin m, (x ⟨2 * k.val, by omega⟩ + x ⟨2 * k.val + 1, by omega⟩) ^ 2) := by
      simp only [dotProduct, hrow, mul_neg, Finset.sum_neg_distrib]
      congr 1
      let e : Fin m × Fin 2 ≃ Fin (2 * m) :=
        { toFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by omega⟩
          invFun := fun v ↦ (⟨v.val / 2, by omega⟩, ⟨v.val % 2, Nat.mod_lt _ two_pos⟩)
          left_inv := fun ⟨k, b⟩ ↦ by
            ext <;> (dsimp; omega)
          right_inv := fun v ↦ Fin.ext (by dsimp; omega) }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fin.sum_univ_two]
      have h0 : (e (k, 0)).val / 2 = k.val := by simp [e]
      have h1 : (e (k, 1)).val / 2 = k.val := by simp [e]; omega
      have he0 : e (k, 0) = ⟨2 * k.val, by omega⟩ := Fin.ext (by simp [e])
      have he1 : e (k, 1) = ⟨2 * k.val + 1, by omega⟩ := Fin.ext (by simp [e])
      have h00 : (⟨2 * ((e (k, 0)).val / 2), by omega⟩ : Fin (2 * m)) = ⟨2 * k.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have h01 : (⟨2 * ((e (k, 0)).val / 2) + 1, by omega⟩ : Fin (2 * m)) =
          ⟨2 * k.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have h10 : (⟨2 * ((e (k, 1)).val / 2), by omega⟩ : Fin (2 * m)) = ⟨2 * k.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have h11 : (⟨2 * ((e (k, 1)).val / 2) + 1, by omega⟩ : Fin (2 * m)) =
          ⟨2 * k.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h00, h01, h10, h11, he0, he1]
      ring
    rw [hsum]
    have hnn : 0 ≤ ∑ k : Fin m, (x ⟨2 * k.val, by omega⟩ + x ⟨2 * k.val + 1, by omega⟩) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    linarith
  -- Construct a nonzero zero-sum vector in `span{b₀, b₁}` where `b₀, b₁` are the top two
  -- eigenvectors, giving `x ⬝ᵥ (A *ᵥ x) ≥ λ₂ * ‖x‖²`.
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (2 * m))))
  let j₀ : Fin (2 * m) := e ⟨0, by omega⟩
  let j₁ : Fin (2 * m) := e ⟨1, hV⟩
  have hjne : j₀ ≠ j₁ := fun h ↦ by
    have := congrArg Fin.val (e.injective h); norm_num at this
  let v₀ : Fin (2 * m) → ℝ := ⇑(hA.eigenvectorBasis j₀)
  let v₁ : Fin (2 * m) → ℝ := ⇑(hA.eigenvectorBasis j₁)
  let c₀ : ℝ := ∑ u, v₀ u
  let c₁ : ℝ := ∑ u, v₁ u
  have hv00 : v₀ ⬝ᵥ v₀ = 1 := by
    have h := hA.eigenvectorBasis.orthonormal.1 j₀
    have hsq : ‖hA.eigenvectorBasis j₀‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    simpa only [dotProduct, sq] using hsq
  have hv11 : v₁ ⬝ᵥ v₁ = 1 := by
    have h := hA.eigenvectorBasis.orthonormal.1 j₁
    have hsq : ‖hA.eigenvectorBasis j₁‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    simpa only [dotProduct, sq] using hsq
  have hv01 : v₀ ⬝ᵥ v₁ = 0 := by
    have h := hA.eigenvectorBasis.orthonormal.2 hjne
    dsimp only at h
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
  have hge_lam : hA.eigenvalues j₁ ≤ hA.eigenvalues j₀ := by
    simp only [Matrix.IsHermitian.eigenvalues, j₀, j₁, e, Equiv.symm_apply_apply]
    exact hA.eigenvalues₀_antitone (by change (0 : ℕ) ≤ 1; omega)
  have hlam1_eq : hA.eigenvalues j₁ = hA.eigenvalues₀ ⟨1, hV⟩ := by
    simp [Matrix.IsHermitian.eigenvalues, j₁, e]
  by_cases hc0 : c₀ = 0
  · have hle := hneg v₀ hc0
    rw [hA.mulVec_eigenvectorBasis j₀, dotProduct_smul, smul_eq_mul, hv00, mul_one] at hle
    linarith
  · let x : Fin (2 * m) → ℝ := c₁ • v₀ - c₀ • v₁
    have hx_sum : ∑ u, x u = 0 := by
      simp only [x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, c₀, c₁]
      ring
    have hx_quad : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
        c₁ ^ 2 * hA.eigenvalues j₀ + c₀ ^ 2 * hA.eigenvalues j₁ := by
      simp only [x, Matrix.mulVec_sub, Matrix.mulVec_smul, v₀, v₁,
        hA.mulVec_eigenvectorBasis j₀, hA.mulVec_eigenvectorBasis j₁, sub_dotProduct,
        dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hv00, hv11, hv01,
        dotProduct_comm v₁ v₀]
      ring
    have hle := hneg x hx_sum
    rw [hx_quad] at hle
    have hpos : 0 < c₁ ^ 2 + c₀ ^ 2 := by nlinarith [sq_pos_of_ne_zero hc0]
    nlinarith [sq_nonneg c₁]

/-- Joint intended-domain non-vacuity witness for Theorem 1.1: for every `ε > 0`, `d₀`, and `N₀`,
there exists a non-complete `d`-regular graph `G` on `n ≥ max N₀ 1` vertices with `d ≥ d₀` and
`secondAdjEigenvalue G ≤ d ^ (1 - ε)`. -/
theorem cocktailPartyGraph_witness (ε : ℝ) (d₀ N₀ : ℕ) :
    ∃ (d n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      0 < n ∧ d₀ ≤ d ∧ N₀ ≤ n ∧ G ≠ ⊤ ∧ G.IsRegularOfDegree d ∧
      secondAdjEigenvalue G ≤ (d : ℝ) ^ (1 - ε) := by
  let m := max 2 (max d₀ N₀ + 1)
  refine ⟨2 * m - 2, 2 * m, cocktailPartyGraph m, inferInstance, by omega, by omega, by omega,
    ?_, cocktailPartyGraph_isRegular m, ?_⟩
  · intro htop
    have hadj : (cocktailPartyGraph m).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      rw [htop, SimpleGraph.top_adj]
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [cocktailPartyGraph] at hadj
  · exact (cocktailPartyGraph_secondAdjEigenvalue_le_zero (by omega)).trans (by positivity)

end Theorem11

end Papers.arxiv_2109_06941
