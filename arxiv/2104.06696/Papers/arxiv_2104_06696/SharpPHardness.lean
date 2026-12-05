module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuya Sasaki, "Cost-constrained Minimal
   Steiner Tree Enumeration by Binary Decision Diagram", arXiv:2104.06696,
   https://arxiv.org/abs/2104.06696. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06696.Defs
public import Papers.arxiv_2104_06696.ValiantInflation
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Metric
public import CslibFrontier.Computability.Complexity.Reduction.CountingTuring

import Papers.arxiv_2104_06696.SteinerTrees
import CslibFrontier.Computability.Complexity.Classes.SharpP.MetricOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Foundations.Data.List.FlatMapRange
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.GetD
import Mathlib.SetTheory.Cardinal.Finite

/-!
# `#P`-Hardness of Minimal and Cost-Constrained Minimal Steiner Tree Counting (Theorem 1)

This module completes the unconditional proof of **Theorem 1** in Yuya Sasaki, *Cost-constrained
Minimal Steiner Tree Enumeration by Binary Decision Diagram* (`arXiv:2104.06696`, Section 2,
`main.tex:462-471`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Valiant's metric reduction `#UndirHamPath ≤_metric #SimpleSTPath`**: establishes forward
   validity (`isSimpleSTPath_expandIdxPath`), injectivity, and surjectivity of the diamond-chain
   path expansion map `expandIdxPath`, yielding `recoverHamPathCount_inflatePathInstance`,
   `metricReducible_UndirHamPath_SimpleSTPath`, and `simpleSTPath_sharpPMetricHard`.
2. **Parsimonious reductions to minimal and cost-constrained minimal Steiner tree counting**
   (`main.tex:466-471`): setting `T = {s, t}` (with unit edge weights and threshold `|V|` for the
   cost-constrained problem) yields exact bijections with simple `s`-`t` paths, proving both
   metric `#P`-hardness (`SharpPMetricHard`) and counting Turing `#P`-hardness
   (`CountingTuringHard`) for `#MinimalSteinerTree` and `#CostConstrainedMinimalSteinerTree`.

## Main definitions

* `Papers.arxiv_2104_06696.SteinerCountInstance`,
  `Papers.arxiv_2104_06696.SharpMinimalSteinerTree`
* `Papers.arxiv_2104_06696.CostConstrainedSteinerCountInstance`,
  `Papers.arxiv_2104_06696.SharpCostConstrainedMinimalSteinerTree`
* `Papers.arxiv_2104_06696.toSteinerCountInstance`,
  `Papers.arxiv_2104_06696.toCostConstrainedSteinerCountInstance`

## Main results

* `Papers.arxiv_2104_06696.metricReducible_UndirHamPath_SimpleSTPath`
* `Papers.arxiv_2104_06696.simpleSTPath_sharpPMetricHard`
* `Papers.arxiv_2104_06696.minimalSteinerTree_sharpPMetricHard`
* `Papers.arxiv_2104_06696.costConstrainedMinimalSteinerTree_sharpPMetricHard`
* `Papers.arxiv_2104_06696.minimalSteinerTree_countingTuringHard`
* `Papers.arxiv_2104_06696.costConstrainedMinimalSteinerTree_countingTuringHard`
-/

public section

namespace Papers.arxiv_2104_06696

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime SimpleGraph

/-! ### Part A: Bijection for Valiant's diamond-chain inflation and `#SimpleSTPath` hardness -/

private theorem flatMap_finRange_eq_range {α : Type*} (n : ℕ) (f : Fin n → List α) :
    (List.finRange n).flatMap f =
      (List.range n).flatMap fun k => if hk : k < n then f ⟨k, hk⟩ else [] := by
  refine congrArg List.flatten (List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_)
  simp only [List.length_map, List.length_finRange] at hi₁
  simp [hi₁]

private theorem isChain_cons_edgeChain {G : Graph} {r u v : ℕ} {bits : Fin r → Bool}
    (hr : 0 < r) (hadj : idxAdj G u v) :
    (origNode u :: edgeChain r u v bits).IsChain (inflateGraph G r).toSimpleGraph.Adj := by
  have hpair := idxAdj_iff_adjIndexPairs.1 hadj
  have hsteps : ∀ k : Fin r,
      (if u < v then [branchNode u v k.1 (bits k), jointNode u v (k.1 + 1) r]
       else [branchNode v u (r - 1 - k.1) (bits k), jointNode v u (r - 1 - k.1) r]).IsChain
      (inflateGraph G r).toSimpleGraph.Adj := by
    intro k
    split_ifs with hlt
    · have huv : (u, v) ∈ adjIndexPairs G :=
        hpair.resolve_right fun h => by have := (mem_adjIndexPairs_iff.1 h).1; omega
      exact List.isChain_pair.2 ((adj_branchNode_iff huv k.2).2 (Or.inr rfl))
    · have hvu : (v, u) ∈ adjIndexPairs G :=
        hpair.resolve_left fun h => by have := (mem_adjIndexPairs_iff.1 h).1; omega
      exact List.isChain_pair.2 ((adj_branchNode_iff hvu (by omega)).2 (Or.inl rfl))
  have hflat : (edgeChain r u v bits).IsChain (inflateGraph G r).toSimpleGraph.Adj := by
    rw [edgeChain_eq_flatMap, flatMap_finRange_eq_range]
    refine List.isChain_flatMap_range
      (fun k hk => by simp only [hk, ↓reduceDIte]; split_ifs <;> simp)
      (fun k hk => by simp only [hk, ↓reduceDIte]; exact hsteps ⟨k, hk⟩)
      fun k hk x hx y hy => ?_
    have hk' : k < r := by omega
    simp only [hk', hk, ↓reduceDIte] at hx hy
    split_ifs at hx hy with hlt
    · have huv : (u, v) ∈ adjIndexPairs G :=
        hpair.resolve_right fun h => by have := (mem_adjIndexPairs_iff.1 h).1; omega
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
        Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hx; subst hy
      exact ((adj_branchNode_iff huv hk).2 (Or.inl rfl)).symm
    · have hvu : (v, u) ∈ adjIndexPairs G :=
        hpair.resolve_left fun h => by have := (mem_adjIndexPairs_iff.1 h).1; omega
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
        Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hx; subst hy
      have heq : r - 1 - (k + 1) + 1 = r - 1 - k := by omega
      exact ((adj_branchNode_iff hvu (by omega)).2 (Or.inr (by rw [heq]))).symm
  refine List.isChain_cons.2 ⟨fun y hy => ?_, hflat⟩
  have hfr0 : List.finRange r = ⟨0, hr⟩ :: (List.finRange r).tail := by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [List.finRange_succ]; rfl
  rw [edgeChain_eq_flatMap, hfr0, List.flatMap_cons] at hy
  split_ifs at hy with hlt
  · have huv : (u, v) ∈ adjIndexPairs G :=
      hpair.resolve_right fun h => by have := (mem_adjIndexPairs_iff.1 h).1; omega
    simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    exact (adj_origNode_iff hr).2 (Or.inl ⟨v, bits ⟨0, hr⟩, huv, rfl⟩)
  · have hvu : (v, u) ∈ adjIndexPairs G :=
      hpair.resolve_left fun h => by have := (mem_adjIndexPairs_iff.1 h).1; omega
    simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    exact (adj_origNode_iff hr).2 (Or.inr ⟨v, bits ⟨0, hr⟩, hvu, by simp⟩)

/-- Expanding any simple index path in `G` yields a simple path in `inflateGraph G r`. -/
theorem isSimpleSTPath_expandIdxPath {G : Graph} {r sIdx tIdx : ℕ} (hr : 0 < r)
    {p : List ℕ} (hp : IsIdxSimplePath G sIdx tIdx p) (bits : Fin (p.length - 1) → Fin r → Bool) :
    IsSimpleSTPath (inflateGraph G r) (origNode sIdx) (origNode tIdx) (expandIdxPath r p bits) := by
  rcases hp with ⟨hnd, hlt, hhead, hlast, hch⟩
  rcases p with _ | ⟨u, rest⟩
  · simp at hhead
  have hus : u = sIdx := Option.some.inj hhead
  subst hus
  rw [isSimpleSTPath_iff, expandIdxPath_cons]
  have hpair_at : ∀ m : Fin rest.length,
      idxAdj G ((u :: rest)[m.1]'(Nat.lt_succ_of_lt m.2))
        ((u :: rest)[m.1 + 1]'(Nat.succ_lt_succ m.2)) :=
    fun m => List.isChain_iff_getElem.1 hch m.1 (Nat.succ_lt_succ m.2)
  have hne_at : ∀ m : Fin rest.length,
      (u :: rest)[m.1]'(Nat.lt_succ_of_lt m.2) ≠ (u :: rest)[m.1 + 1]'(Nat.succ_lt_succ m.2) :=
    fun m h => (hpair_at m).2.2.ne (by rw [h])
  have hdisj_edges : ∀ m₁ m₂ : Fin rest.length, m₁ ≠ m₂ →
      min ((u :: rest)[m₁.1]'(Nat.lt_succ_of_lt m₁.2))
          ((u :: rest)[m₁.1 + 1]'(Nat.succ_lt_succ m₁.2)) =
        min ((u :: rest)[m₂.1]'(Nat.lt_succ_of_lt m₂.2))
          ((u :: rest)[m₂.1 + 1]'(Nat.succ_lt_succ m₂.2)) →
      max ((u :: rest)[m₁.1]'(Nat.lt_succ_of_lt m₁.2))
          ((u :: rest)[m₁.1 + 1]'(Nat.succ_lt_succ m₁.2)) =
        max ((u :: rest)[m₂.1]'(Nat.lt_succ_of_lt m₂.2))
          ((u :: rest)[m₂.1 + 1]'(Nat.succ_lt_succ m₂.2)) →
      False := by
    intro m₁ m₂ hne hmin hmax
    have hset : ({(u :: rest)[m₁.1]'(Nat.lt_succ_of_lt m₁.2),
        (u :: rest)[m₁.1 + 1]'(Nat.succ_lt_succ m₁.2)} : Finset ℕ) =
      {(u :: rest)[m₂.1]'(Nat.lt_succ_of_lt m₂.2),
        (u :: rest)[m₂.1 + 1]'(Nat.succ_lt_succ m₂.2)} := by
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
      have h1 : ∀ a b, z = a ∨ z = b ↔ z = min a b ∨ z = max a b := by
        intro a b; rcases le_total a b with h | h
        · rw [Nat.min_eq_left h, Nat.max_eq_right h]
        · rw [Nat.min_eq_right h, Nat.max_eq_left h, or_comm]
      rw [h1, hmin, hmax, ← h1]
    have hmem1 : (u :: rest)[m₁.1]'(Nat.lt_succ_of_lt m₁.2) ∈
        ({(u :: rest)[m₂.1]'(Nat.lt_succ_of_lt m₂.2),
          (u :: rest)[m₂.1 + 1]'(Nat.succ_lt_succ m₂.2)} : Finset ℕ) :=
      hset ▸ Finset.mem_insert_self _ _
    have hmem2 : (u :: rest)[m₁.1 + 1]'(Nat.succ_lt_succ m₁.2) ∈
        ({(u :: rest)[m₂.1]'(Nat.lt_succ_of_lt m₂.2),
          (u :: rest)[m₂.1 + 1]'(Nat.succ_lt_succ m₂.2)} : Finset ℕ) :=
      hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    rcases hmem1 with he1 | he1 <;> rcases hmem2 with he2 | he2
    · exact hne (Fin.ext (hnd.getElem_inj_iff.1 he1))
    · exact hne (Fin.ext (by have := hnd.getElem_inj_iff.1 he1; omega))
    · have i1 := hnd.getElem_inj_iff.1 he1
      have i2 := hnd.getElem_inj_iff.1 he2
      omega
    · exact hne (Fin.ext (by have := hnd.getElem_inj_iff.1 he2; omega))
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · refine List.nodup_cons.2 ⟨?_, ?_⟩
    · intro hu
      obtain ⟨m, -, hm⟩ := List.mem_flatMap.1 hu
      rw [mem_edgeChain hr (hne_at m)] at hm
      rcases hm with h | ⟨_, hk0, hkr, h⟩ | ⟨_, h⟩
      · have heq : (u :: rest)[0]'(by simp) = (u :: rest)[m.1 + 1]'(Nat.succ_lt_succ m.2) :=
          origNode_inj.1 h
        have hi : (0 : ℕ) = m.1 + 1 := hnd.getElem_inj_iff.1 heq
        omega
      · exact ((jointNode_eq_origNode_iff hr).1 h.symm).elim (fun ⟨h0, _⟩ => by omega)
          (fun ⟨h1, _⟩ => by omega)
      · exact origNode_ne_branchNode _ _ _ _ _ h
    · rw [List.nodup_flatMap]
      refine ⟨fun m _ => nodup_edgeChain hr,
        (List.nodup_finRange rest.length).pairwise_of_forall_ne fun m₁ _ m₂ _ hne x hx₁ hx₂ => ?_⟩
      rw [mem_edgeChain hr (hne_at m₁)] at hx₁
      rw [mem_edgeChain hr (hne_at m₂)] at hx₂
      rcases hx₁ with rfl | ⟨k₁, hk10, hk1r, rfl⟩ | ⟨k₁, rfl⟩ <;>
        rcases hx₂ with h | ⟨k₂, hk20, hk2r, h⟩ | ⟨k₂, h⟩
      · have hi := hnd.getElem_inj_iff.1 (origNode_inj.1 h)
        exact hne (Fin.ext (by omega))
      · exact ((jointNode_eq_origNode_iff hr).1 h.symm).elim (fun ⟨h0, _⟩ => by omega)
          (fun ⟨h1, _⟩ => by omega)
      · exact origNode_ne_branchNode _ _ _ _ _ h
      · exact ((jointNode_eq_origNode_iff hr).1 h).elim (fun ⟨h0, _⟩ => by omega)
          (fun ⟨h1, _⟩ => by omega)
      · obtain ⟨hmin, hmax, -⟩ := (jointNode_inner_inj hk10 hk1r hk20 hk2r).1 h
        exact hdisj_edges m₁ m₂ hne hmin hmax
      · exact jointNode_ne_branchNode _ _ _ _ _ _ _ _ h
      · exact origNode_ne_branchNode _ _ _ _ _ h.symm
      · exact jointNode_ne_branchNode _ _ _ _ _ _ _ _ h.symm
      · obtain ⟨hmin, hmax, -⟩ := branchNode_inj.1 h
        exact hdisj_edges m₁ m₂ hne hmin hmax
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact mem_inflateGraph_vertices.2 (Or.inl ⟨u, hlt u (List.mem_cons_self ..), rfl⟩)
    · obtain ⟨m, -, hm⟩ := List.mem_flatMap.1 hx
      rw [mem_edgeChain hr (hne_at m)] at hm
      have hp_pair : (min ((u :: rest)[m.1]'(Nat.lt_succ_of_lt m.2))
            ((u :: rest)[m.1 + 1]'(Nat.succ_lt_succ m.2)),
          max ((u :: rest)[m.1]'(Nat.lt_succ_of_lt m.2))
            ((u :: rest)[m.1 + 1]'(Nat.succ_lt_succ m.2))) ∈
          adjIndexPairs G := by
        rcases idxAdj_iff_adjIndexPairs.1 (hpair_at m) with h1 | h2
        · have hlt' := (mem_adjIndexPairs_iff.1 h1).1
          rwa [Nat.min_eq_left hlt'.le, Nat.max_eq_right hlt'.le]
        · have hlt' := (mem_adjIndexPairs_iff.1 h2).1
          rwa [Nat.min_eq_right hlt'.le, Nat.max_eq_left hlt'.le]
      rcases hm with rfl | ⟨k, hk0, hkr, rfl⟩ | ⟨k, rfl⟩
      · exact mem_inflateGraph_vertices.2
          (Or.inl ⟨_, hlt _ (List.getElem_mem (Nat.succ_lt_succ m.2)), rfl⟩)
      · exact mem_inflateGraph_vertices.2 (Or.inr (Or.inl ⟨_, _, k, hp_pair, hk0, hkr, rfl⟩))
      · exact mem_inflateGraph_vertices.2 (Or.inr (Or.inr ⟨_, _, k.1, _, hp_pair, k.2, rfl⟩))
  · rcases rest with _ | ⟨v, rest'⟩
    · simp only [List.length_nil, List.finRange_zero, List.flatMap_nil, List.getLast?_singleton]
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      rw [hlast]
    · set m_last : Fin (v :: rest').length := ⟨rest'.length, by simp⟩
      have hsplit : List.finRange (v :: rest').length =
          (List.finRange (v :: rest').length).dropLast ++ [m_last] := by
        have hne' : List.finRange (v :: rest').length ≠ [] := by simp
        conv_lhs => rw [← List.dropLast_append_getLast hne']
        congr 1; congr 1
        rw [List.getLast_eq_getElem]
        simp [m_last]
      rw [← List.singleton_append, List.getLast?_append_of_ne_nil]
      · rw [hsplit, List.flatMap_append, List.flatMap_singleton, List.getLast?_append_of_ne_nil]
        · rw [getLast?_edgeChain hr]
          have hlast' : (u :: v :: rest')[rest'.length + 1]'(by simp) = tIdx := by
            have h1 := hlast
            rw [List.getLast?_eq_getElem?] at h1
            have hidx_len : (u :: v :: rest').length - 1 = rest'.length + 1 := by simp
            rw [hidx_len, List.getElem?_eq_getElem (by simp), Option.some.injEq] at h1
            exact h1
          simpa [m_last] using congrArg (fun z => some (origNode z)) hlast'
        · intro hemp
          have hlen_e := congrArg List.length hemp
          rw [length_edgeChain, List.length_nil] at hlen_e; omega
      · intro hemp
        have hmem : m_last ∈ List.finRange (v :: rest').length := List.mem_finRange _
        have hnil := (List.flatMap_eq_nil_iff.1 hemp) m_last hmem
        have hlen_e := congrArg List.length hnil
        rw [length_edgeChain, List.length_nil] at hlen_e; omega
  · rcases Nat.eq_zero_or_pos rest.length with h0 | hpos
    · have : rest = [] := List.eq_nil_of_length_eq_zero h0
      subst this; simp
    · let seg : ℕ → List ℕ := fun m =>
        if hm : m < rest.length then
          edgeChain r ((u :: rest)[m]'(Nat.lt_succ_of_lt hm))
            ((u :: rest)[m + 1]'(Nat.succ_lt_succ hm)) (bits ⟨m, by simp [hm]⟩)
        else []
      have hflat_eq :
          (List.finRange rest.length).flatMap (fun m =>
            edgeChain r ((u :: rest)[m.1]'(Nat.lt_succ_of_lt m.2))
              ((u :: rest)[m.1 + 1]'(Nat.succ_lt_succ m.2)) (bits ⟨m.1, by simp⟩)) =
            (List.range rest.length).flatMap seg :=
        flatMap_finRange_eq_range rest.length _
      rw [hflat_eq]
      have hseg_ne : ∀ m < rest.length, seg m ≠ [] := fun m hm he => by
        have hlen_e := congrArg List.length he
        simp only [seg, hm, ↓reduceDIte, length_edgeChain, List.length_nil] at hlen_e; omega
      have hseg_ch : ∀ m (hm : m < rest.length),
          (origNode ((u :: rest)[m]'(Nat.lt_succ_of_lt hm)) :: seg m).IsChain
            (inflateGraph G r).toSimpleGraph.Adj := fun m hm => by
        simp only [seg, hm, ↓reduceDIte]
        exact isChain_cons_edgeChain hr (hpair_at ⟨m, hm⟩)
      refine List.isChain_cons.2 ⟨fun y hy => ?_, ?_⟩
      · rw [List.head?_flatMap_range hpos (hseg_ne 0 hpos)] at hy
        exact (List.isChain_cons.1 (hseg_ch 0 hpos)).1 y hy
      · refine List.isChain_flatMap_range hseg_ne (fun m hm => (hseg_ch m hm).tail)
          fun m hm x hx y hy => ?_
        have hm' : m < rest.length := by omega
        simp only [seg, hm', ↓reduceDIte, getLast?_edgeChain hr, Option.mem_def,
          Option.some.injEq] at hx
        subst hx
        exact (List.isChain_cons.1 (hseg_ch (m + 1) hm)).1 y hy

private theorem filter_origNode_edgeChain {r u v : ℕ} {bits : Fin r → Bool}
    (hr : 0 < r) (huv : u ≠ v) :
    (edgeChain r u v bits).filter (fun x => decide ((Nat.unpair x).1 = 0)) = [origNode v] := by
  have hnd := nodup_edgeChain (r := r) (u := u) (v := v) (bits := bits) hr
  have hndf := hnd.filter (fun x => decide ((Nat.unpair x).1 = 0))
  have hmem : ∀ x, x ∈ (edgeChain r u v bits).filter (fun x => decide ((Nat.unpair x).1 = 0)) ↔
      x ∈ [origNode v] := by
    intro x
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton, mem_edgeChain hr huv]
    constructor
    · rintro ⟨rfl | ⟨k, hk0, hkr, rfl⟩ | ⟨k, rfl⟩, h0⟩
      · rfl
      · simp [jointNode_unpair_fst _ _ _ _ hk0 hkr] at h0
      · simp [branchNode_unpair_fst] at h0
    · rintro rfl
      exact ⟨Or.inl rfl, origNode_unpair_fst v⟩
  exact List.perm_singleton.1 ((List.perm_ext_iff_of_nodup hndf (List.nodup_singleton _)).2 hmem)

private theorem filter_origNode_expandIdxPath {G : Graph} {r sIdx tIdx : ℕ} (hr : 0 < r)
    {p : List ℕ} (hp : IsIdxSimplePath G sIdx tIdx p)
    (bits : Fin (p.length - 1) → Fin r → Bool) :
    (expandIdxPath r p bits).filter (fun x => decide ((Nat.unpair x).1 = 0)) = p.map origNode := by
  rcases p with _ | ⟨u, rest⟩
  · exact absurd hp.2.2.1 (by simp)
  simp only [expandIdxPath_cons, List.filter_cons, origNode_unpair_fst, decide_true, ↓reduceIte,
    List.filter_flatMap, List.map_cons]
  congr 1
  have hne_at : ∀ m : Fin rest.length,
      (u :: rest)[m.1]'(Nat.lt_succ_of_lt m.2) ≠ (u :: rest)[m.1 + 1]'(Nat.succ_lt_succ m.2) := by
    intro m h
    exact (List.isChain_iff_getElem.1 hp.2.2.2.2 m.1 (Nat.succ_lt_succ m.2)).2.2.ne (by rw [h])
  have hflat : ((List.finRange rest.length).flatMap fun m =>
      (edgeChain r ((u :: rest)[m.1]'(Nat.lt_succ_of_lt m.2))
        ((u :: rest)[m.1 + 1]'(Nat.succ_lt_succ m.2))
        (bits ⟨m.1, by simp⟩)).filter (fun x => decide ((Nat.unpair x).1 = 0))) =
      (List.finRange rest.length).flatMap fun m => [origNode rest[m.1]] := by
    refine congrArg List.flatten (List.map_congr_left fun m _ => ?_)
    simpa only [List.getElem_cons_succ] using filter_origNode_edgeChain hr (hne_at m)
  rw [hflat]
  have hfm : ∀ (l : List (Fin rest.length)),
      (l.flatMap fun m => [origNode rest[m.1]]) = l.map fun m => origNode rest[m.1] := by
    intro l; induction l <;> simp [*]
  rw [hfm]
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  simp

private theorem expandIdxPath_injective {G : Graph} {r sIdx tIdx : ℕ} (hr : 0 < r)
    {p₁ p₂ : List ℕ} (hp₁ : IsIdxSimplePath G sIdx tIdx p₁)
    (hp₂ : IsIdxSimplePath G sIdx tIdx p₂)
    {b₁ : Fin (p₁.length - 1) → Fin r → Bool} {b₂ : Fin (p₂.length - 1) → Fin r → Bool}
    (heq : expandIdxPath r p₁ b₁ = expandIdxPath r p₂ b₂) :
    (⟨⟨p₁, hp₁⟩, b₁⟩ : Σ p : {p : List ℕ // IsIdxSimplePath G sIdx tIdx p},
        Fin (p.1.length - 1) → Fin r → Bool) =
      ⟨⟨p₂, hp₂⟩, b₂⟩ := by
  have hp_eq : p₁ = p₂ := by
    have hf := congrArg (List.filter (fun x => decide ((Nat.unpair x).1 = 0))) heq
    rw [filter_origNode_expandIdxPath hr hp₁, filter_origNode_expandIdxPath hr hp₂] at hf
    exact List.map_injective_iff.2 (fun _ _ h => origNode_inj.1 h) hf
  subst hp_eq
  congr 1
  rcases p₁ with _ | ⟨u, rest⟩
  · exact absurd hp₁.2.2.1 (by simp)
  simp only [expandIdxPath_cons, List.cons.injEq, true_and] at heq
  funext m k
  have hget_flat : ∀ (b : Fin rest.length → Fin r → Bool) (m' : Fin rest.length) (k' : Fin r),
      let a := (u :: rest)[m'.1]'(Nat.lt_succ_of_lt m'.2)
      let c := (u :: rest)[m'.1 + 1]'(Nat.succ_lt_succ m'.2)
      (((List.finRange rest.length).flatMap fun j =>
          edgeChain r ((u :: rest)[j.1]'(Nat.lt_succ_of_lt j.2))
            ((u :: rest)[j.1 + 1]'(Nat.succ_lt_succ j.2))
            (b j))[2 * r * m'.1 + 2 * k'.1]?) =
        some (if a < c then branchNode a c k'.1 (b m' k')
          else branchNode c a (r - 1 - k'.1) (b m' k')) := by
    intro b m' k' a c
    have hsplit : List.finRange rest.length =
        (List.finRange rest.length).take m'.1 ++
          m' :: (List.finRange rest.length).drop (m'.1 + 1) := by
      have hm : m'.1 < (List.finRange rest.length).length := by simp
      conv_lhs => rw [← List.take_append_drop m'.1 (List.finRange rest.length),
        List.drop_eq_getElem_cons hm]
      simp
    rw [hsplit, List.flatMap_append, List.flatMap_cons]
    have hpref_len : ((List.finRange rest.length).take m'.1 |>.flatMap fun j =>
        edgeChain r ((u :: rest)[j.1]'(Nat.lt_succ_of_lt j.2))
          ((u :: rest)[j.1 + 1]'(Nat.succ_lt_succ j.2))
          (b j)).length = 2 * r * m'.1 := by
      rw [List.length_flatMap]
      have hmap : (((List.finRange rest.length).take m'.1).map fun j =>
          (edgeChain r ((u :: rest)[j.1]'(Nat.lt_succ_of_lt j.2))
            ((u :: rest)[j.1 + 1]'(Nat.succ_lt_succ j.2))
            (b j)).length) = List.replicate m'.1 (2 * r) := by
        refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
        simp only [List.getElem_map, List.getElem_replicate, length_edgeChain]
      rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]
    rw [List.getElem?_append_right (by omega), hpref_len, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [length_edgeChain]; omega), edgeChain_eq_flatMap]
    have hsplit2 : List.finRange r =
        (List.finRange r).take k'.1 ++ k' :: (List.finRange r).drop (k'.1 + 1) := by
      have hk : k'.1 < (List.finRange r).length := by simp
      conv_lhs => rw [← List.take_append_drop k'.1 (List.finRange r), List.drop_eq_getElem_cons hk]
      simp
    rw [hsplit2, List.flatMap_append, List.flatMap_cons]
    have hpref2 : ((List.finRange r).take k'.1 |>.flatMap fun j =>
        if a < c then [branchNode a c j.1 (b m' j), jointNode a c (j.1 + 1) r]
        else [branchNode c a (r - 1 - j.1) (b m' j), jointNode c a (r - 1 - j.1) r]).length =
        2 * k'.1 := by
      rw [List.length_flatMap]
      have hmap2 : (((List.finRange r).take k'.1).map fun j =>
          (if a < c then [branchNode a c j.1 (b m' j), jointNode a c (j.1 + 1) r]
           else [branchNode c a (r - 1 - j.1) (b m' j), jointNode c a (r - 1 - j.1) r]).length) =
          List.replicate k'.1 2 := by
        refine List.ext_getElem (by simp) fun i _ _ => ?_
        simp only [List.getElem_map, List.getElem_replicate]; split_ifs <;> rfl
      rw [hmap2, List.sum_replicate, smul_eq_mul, mul_comm]
    change (((List.finRange r).take k'.1 |>.flatMap fun j =>
        if a < c then [branchNode a c j.1 (b m' j), jointNode a c (j.1 + 1) r]
        else [branchNode c a (r - 1 - j.1) (b m' j),
          jointNode c a (r - 1 - j.1) r]) ++ _)[2 * k'.1]? = _
    rw [List.getElem?_append_right (by omega), hpref2, Nat.sub_self]
    split_ifs <;> rfl
  have hm_lt : m.1 < rest.length := by simp
  have h1 := hget_flat (fun j => b₁ ⟨j.1, by simp⟩) ⟨m.1, hm_lt⟩ k
  have h2 := hget_flat (fun j => b₂ ⟨j.1, by simp⟩) ⟨m.1, hm_lt⟩ k
  have h12 := (h1.symm.trans (congrArg (fun l => l[2 * r * m.1 + 2 * k.1]?) heq)).trans h2
  rw [Option.some.injEq] at h12
  split_ifs at h12
  · exact (branchNode_inj.1 h12).2.2.2
  · exact (branchNode_inj.1 h12).2.2.2

/-- Forward traversal of the remaining diamonds `k, k+1, ..., r-1` of edge `(i, j)`. -/
private theorem traverse_chain_forward {G : Graph} {r i j tIdx : ℕ}
    (hr : 0 < r) (hij : (i, j) ∈ adjIndexPairs G) :
    ∀ (d : ℕ) (k : ℕ), k + d = r → ∀ (c : Bool) (rest : List ℕ),
      (jointNode i j k r :: branchNode i j k c :: rest).Nodup →
      (jointNode i j k r :: branchNode i j k c :: rest).IsChain
        (inflateGraph G r).toSimpleGraph.Adj →
      (jointNode i j k r :: branchNode i j k c :: rest).getLast? = some (origNode tIdx) →
      0 < d →
      ∃ (bs : Fin d → Bool) (tail : List ℕ),
        branchNode i j k c :: rest =
          ((List.finRange d).flatMap fun a =>
            [branchNode i j (k + a.1) (bs a), jointNode i j (k + a.1 + 1) r]) ++ tail ∧
        (origNode j :: tail).getLast? = some (origNode tIdx) := by
  intro d
  induction d with
  | zero => intro _ _ _ _ _ _ _ hd; omega
  | succ d ih =>
    intro k hk c rest hnd hch hlast _
    have hkr : k < r := by omega
    have hnd0 : jointNode i j k r ∉ branchNode i j k c :: rest := (List.nodup_cons.1 hnd).1
    have hnd1 : (branchNode i j k c :: rest).Nodup := (List.nodup_cons.1 hnd).2
    have hch1 := hch.tail
    rcases rest with _ | ⟨y, rest'⟩
    · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
      exact (origNode_ne_branchNode _ _ _ _ _ hlast.symm).elim
    have hy : y = jointNode i j (k + 1) r :=
      ((adj_branchNode_iff hij hkr).1 (List.isChain_cons_cons.1 hch1).1).resolve_left fun he =>
        hnd0 (List.mem_cons_of_mem _ (he ▸ List.mem_cons_self ..))
    subst hy
    rcases d with _ | d'
    · have hk1 : k + 1 = r := by omega
      have hj_eq : jointNode i j (k + 1) r = origNode j := by simp [jointNode, hk1, hr.ne']
      refine ⟨fun _ => c, rest', ?_, by simpa only [List.getLast?_cons_cons, hj_eq] using hlast⟩
      rw [List.finRange_succ, List.finRange_zero]; simp
    · have hk1r : k + 1 < r := by omega
      rcases rest' with _ | ⟨z, rest''⟩
      · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
        exact ((jointNode_eq_origNode_iff hr).1 hlast).elim (fun ⟨h0, _⟩ => by omega)
          (fun ⟨h1, _⟩ => by omega)
      have hz_adj := (List.isChain_cons_cons.1 hch1.tail).1
      rcases (adj_innerJoint_iff hij (by omega) hk1r).1 hz_adj with ⟨c', rfl⟩ | ⟨c', rfl⟩
      · rw [Nat.add_sub_cancel] at hnd hch hlast
        rcases rest'' with _ | ⟨w, rest'''⟩
        · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
          exact (origNode_ne_branchNode _ _ _ _ _ hlast.symm).elim
        have hw_adj := (List.isChain_cons_cons.1 hch1.tail.tail).1
        rcases (adj_branchNode_iff hij hkr).1 hw_adj with rfl | rfl
        · exact (hnd0 (by simp)).elim
        · exact ((List.nodup_cons.1 (List.nodup_cons.1 hnd1).2).1 (by simp)).elim
      · obtain ⟨bs', tail, hrec, hlast'⟩ :=
          ih (k + 1) (by omega) c' rest'' hnd1.of_cons hch1.tail
            (by simpa only [List.getLast?_cons_cons] using hlast) (by omega)
        refine ⟨Fin.cons c bs', tail, ?_, hlast'⟩
        rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
        simp only [Fin.cons_zero, Fin.val_zero, Nat.add_zero, List.cons_append, List.nil_append,
          List.cons.injEq, true_and]
        rw [hrec]
        congr 1
        refine congrArg List.flatten (List.map_congr_left fun a _ => ?_)
        simp only [Fin.val_succ, Fin.cons_succ]
        rw [show k + (a.1 + 1) = k + 1 + a.1 by omega]

/-- Backward traversal of the remaining diamonds `d - 1, ..., 0` of edge `(i, j)`. -/
private theorem traverse_chain_backward {G : Graph} {r i j tIdx : ℕ}
    (hr : 0 < r) (hij : (i, j) ∈ adjIndexPairs G) :
    ∀ (d : ℕ), d ≤ r → ∀ (c : Bool) (rest : List ℕ),
      (jointNode i j d r :: branchNode i j (d - 1) c :: rest).Nodup →
      (jointNode i j d r :: branchNode i j (d - 1) c :: rest).IsChain
        (inflateGraph G r).toSimpleGraph.Adj →
      (jointNode i j d r :: branchNode i j (d - 1) c :: rest).getLast? = some (origNode tIdx) →
      0 < d →
      ∃ (bs : Fin d → Bool) (tail : List ℕ),
        branchNode i j (d - 1) c :: rest =
          ((List.finRange d).flatMap fun a =>
            [branchNode i j (d - 1 - a.1) (bs a), jointNode i j (d - 1 - a.1) r]) ++ tail ∧
        (origNode i :: tail).getLast? = some (origNode tIdx) := by
  intro d
  induction d with
  | zero => intro _ _ _ _ _ _ h0; omega
  | succ d ih =>
    intro hd c rest hnd hch hlast _
    simp only [Nat.add_sub_cancel] at hnd hch hlast ⊢
    have hdr : d < r := by omega
    have hnd0 : jointNode i j (d + 1) r ∉ branchNode i j d c :: rest := (List.nodup_cons.1 hnd).1
    have hnd1 : (branchNode i j d c :: rest).Nodup := (List.nodup_cons.1 hnd).2
    have hch1 := hch.tail
    rcases rest with _ | ⟨y, rest'⟩
    · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
      exact (origNode_ne_branchNode _ _ _ _ _ hlast.symm).elim
    have hy : y = jointNode i j d r :=
      ((adj_branchNode_iff hij hdr).1 (List.isChain_cons_cons.1 hch1).1).resolve_right fun he =>
        hnd0 (List.mem_cons_of_mem _ (he ▸ List.mem_cons_self ..))
    subst hy
    rcases d with _ | d'
    · have hi_eq : jointNode i j 0 r = origNode i := by simp [jointNode]
      refine ⟨fun _ => c, rest', ?_, by simpa only [List.getLast?_cons_cons, hi_eq] using hlast⟩
      rw [List.finRange_succ, List.finRange_zero]; simp
    · rcases rest' with _ | ⟨z, rest''⟩
      · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
        exact ((jointNode_eq_origNode_iff hr).1 hlast).elim (fun ⟨h0, _⟩ => by omega)
          (fun ⟨h1, _⟩ => by omega)
      have hz_adj := (List.isChain_cons_cons.1 hch1.tail).1
      rcases (adj_innerJoint_iff hij (by omega) hdr).1 hz_adj with ⟨c', rfl⟩ | ⟨c', rfl⟩
      · obtain ⟨bs', tail, hrec, hlast'⟩ :=
          ih (by omega) c' rest'' hnd1.of_cons hch1.tail
            (by simpa only [List.getLast?_cons_cons] using hlast) (by omega)
        simp only [Nat.add_sub_cancel] at hrec
        refine ⟨Fin.cons c bs', tail, ?_, hlast'⟩
        rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
        simp only [Fin.cons_zero, Fin.val_zero, Nat.sub_zero, List.cons_append, List.nil_append,
          List.cons.injEq, true_and, Nat.add_sub_cancel]
        rw [hrec]
        congr 1
        refine congrArg List.flatten (List.map_congr_left fun a _ => ?_)
        simp only [Fin.val_succ, Fin.cons_succ]
        rw [show d' + 1 - (a.1 + 1) = d' - a.1 by omega]
      · rcases rest'' with _ | ⟨w, rest'''⟩
        · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
          exact (origNode_ne_branchNode _ _ _ _ _ hlast.symm).elim
        have hw_adj := (List.isChain_cons_cons.1 hch1.tail.tail).1
        rcases (adj_branchNode_iff hij hdr).1 hw_adj with rfl | rfl
        · exact ((List.nodup_cons.1 (List.nodup_cons.1 hnd1).2).1 (by simp)).elim
        · exact (hnd0 (by simp)).elim

/-- Every simple path in `inflateGraph G r` between two original vertices is the expansion of a
simple index path in `G`. -/
private theorem exists_expandIdxPath {G : Graph} {r tIdx : ℕ} (hr : 0 < r) :
    ∀ (L : ℕ) (q : List ℕ) (u : ℕ), q.length ≤ L →
      IsSimpleSTPath (inflateGraph G r) (origNode u) (origNode tIdx) q →
      u < G.distinctVertices.length →
      ∃ (p : List ℕ), IsIdxSimplePath G u tIdx p ∧
        ∃ (bits : Fin (p.length - 1) → Fin r → Bool), q = expandIdxPath r p bits := by
  intro L
  induction L with
  | zero =>
    intro q u hlen hq _
    rcases isSimpleSTPath_iff.1 hq with ⟨_, _, hhead, _, _⟩
    cases q <;> simp at hlen hhead
  | succ L ih =>
    intro q u hlen hq hu
    rcases isSimpleSTPath_iff.1 hq with ⟨hnd, hV, hhead, hlast, hch⟩
    obtain ⟨rest, rfl⟩ := List.head?_eq_some_iff.1 hhead
    rcases rest with _ | ⟨x, rest'⟩
    · simp only [List.getLast?_singleton, Option.some.injEq, origNode_inj] at hlast
      subst hlast
      exact ⟨[u], ⟨List.nodup_singleton _, by simpa using hu, rfl, rfl, List.IsChain.singleton _⟩,
        fun i => Fin.elim0 i, rfl⟩
    have hx_adj := (List.isChain_cons_cons.1 hch).1
    have hstep : ∃ (v : ℕ) (bs : Fin r → Bool) (tail : List ℕ),
        idxAdj G u v ∧ v < G.distinctVertices.length ∧
        x :: rest' = edgeChain r u v bs ++ tail ∧
        (origNode v :: tail).getLast? = some (origNode tIdx) := by
      rcases (adj_origNode_iff hr).1 hx_adj with ⟨v, c, huv, rfl⟩ | ⟨v, c, hvu, rfl⟩
      · have hlt_uv : u < v := (mem_adjIndexPairs_iff.1 huv).1
        have hv_lt : v < G.distinctVertices.length := (mem_adjIndexPairs_iff.1 huv).2.1
        have hstart : origNode u = jointNode u v 0 r := (jointNode_zero u v r).symm
        obtain ⟨bs, tail, hrec, hlast_t⟩ :=
          traverse_chain_forward hr huv r 0 (Nat.zero_add r) c rest'
            (hstart ▸ hnd) (hstart ▸ hch) (hstart ▸ hlast) hr
        have hchain_eq :
            ((List.finRange r).flatMap fun a =>
              [branchNode u v (0 + a.1) (bs a), jointNode u v (0 + a.1 + 1) r]) =
            edgeChain r u v bs := by
          rw [edgeChain_eq_flatMap]
          refine congrArg List.flatten (List.map_congr_left fun a _ => ?_)
          simp [hlt_uv]
        exact ⟨v, bs, tail, idxAdj_iff_adjIndexPairs.2 (Or.inl huv), hv_lt,
          hchain_eq ▸ hrec, hlast_t⟩
      · have hlt_vu : v < u := (mem_adjIndexPairs_iff.1 hvu).1
        have hv_lt : v < G.distinctVertices.length :=
          lt_trans hlt_vu (mem_adjIndexPairs_iff.1 hvu).2.1
        have hstart : origNode u = jointNode v u r r := (jointNode_self v u r hr).symm
        obtain ⟨bs, tail, hrec, hlast_t⟩ :=
          traverse_chain_backward hr hvu r le_rfl c rest'
            (hstart ▸ hnd) (hstart ▸ hch) (hstart ▸ hlast) hr
        have hchain_eq :
            ((List.finRange r).flatMap fun a =>
              [branchNode v u (r - 1 - a.1) (bs a), jointNode v u (r - 1 - a.1) r]) =
            edgeChain r u v bs := by
          rw [edgeChain_eq_flatMap]
          refine congrArg List.flatten (List.map_congr_left fun a _ => ?_)
          have hnot : ¬u < v := by omega
          simp [hnot]
        exact ⟨v, bs, tail, idxAdj_iff_adjIndexPairs.2 (Or.inr hvu), hv_lt,
          hchain_eq ▸ hrec, hlast_t⟩
    obtain ⟨v, bs, tail, hadj_uv, hv_lt, hrec, hlast_t⟩ := hstep
    have htail_len : (origNode v :: tail).length ≤ L := by
      have hlen_rec := congrArg List.length hrec
      rw [List.length_append, length_edgeChain] at hlen_rec
      simp only [List.length_cons] at hlen hlen_rec ⊢
      omega
    have hnd_orig : (origNode u :: (edgeChain r u v bs ++ tail)).Nodup := hrec ▸ hnd
    have hch_orig : (origNode u :: (edgeChain r u v bs ++ tail)).IsChain
        (inflateGraph G r).toSimpleGraph.Adj := hrec ▸ hch
    have htail_eq : (edgeChain r u v bs).drop (2 * r - 1) ++ tail = origNode v :: tail := by
      have hl : (edgeChain r u v bs).length = 2 * r := length_edgeChain r u v bs
      have hlast_e := getLast?_edgeChain (u := u) (v := v) (bits := bs) hr
      rw [List.getLast?_eq_getElem?, hl] at hlast_e
      have hge : (edgeChain r u v bs)[2 * r - 1]'(by omega) = origNode v := by
        rw [List.getElem?_eq_getElem (by omega)] at hlast_e
        exact Option.some.inj hlast_e
      rw [List.drop_eq_getElem_cons (by omega), hge, List.drop_of_length_le (by omega)]
      rfl
    have hsuff : (origNode v :: tail) <:+ (origNode u :: (edgeChain r u v bs ++ tail)) := by
      rw [← htail_eq]
      refine List.IsSuffix.trans ?_ (List.suffix_cons _ _)
      conv_rhs =>
        rw [← List.take_append_drop (2 * r - 1) (edgeChain r u v bs), List.append_assoc]
      exact List.suffix_append _ _
    have hnd_t : (origNode v :: tail).Nodup := hnd_orig.sublist hsuff.sublist
    have hch_t : (origNode v :: tail).IsChain (inflateGraph G r).toSimpleGraph.Adj :=
      hch_orig.suffix hsuff
    have hV_t : ∀ y ∈ origNode v :: tail, y ∈ (inflateGraph G r).vertices := fun y hy =>
      hV y (hrec ▸ hsuff.subset hy)
    obtain ⟨p', hp', bs', hq'⟩ :=
      ih (origNode v :: tail) v htail_len
        (isSimpleSTPath_iff.2 ⟨hnd_t, hV_t, rfl, hlast_t, hch_t⟩) hv_lt
    have hu_not_p' : u ∉ p' := by
      intro hum
      have hmem_orig : origNode u ∈ (expandIdxPath r p' bs').filter
          (fun y => decide ((Nat.unpair y).1 = 0)) := by
        rw [filter_origNode_expandIdxPath hr hp']
        exact List.mem_map.2 ⟨u, hum, rfl⟩
      have hmem_t : origNode u ∈ origNode v :: tail := hq' ▸ (List.mem_filter.1 hmem_orig).1
      have hmem_mid : origNode u ∈ edgeChain r u v bs ++ tail := by
        rw [← List.take_append_drop (2 * r - 1) (edgeChain r u v bs), List.append_assoc,
          htail_eq]
        exact List.mem_append_right _ hmem_t
      exact (List.nodup_cons.1 hnd_orig).1 hmem_mid
    have hp_new : IsIdxSimplePath G u tIdx (u :: p') := by
      rcases hp' with ⟨hnd', hlt', hhead', hlast', hch'⟩
      refine ⟨List.nodup_cons.2 ⟨hu_not_p', hnd'⟩,
        List.forall_mem_cons.2 ⟨hu, hlt'⟩, rfl, ?_, ?_⟩
      · cases p' with
        | nil => simp at hhead'
        | cons _ _ => simpa using hlast'
      · refine List.isChain_cons.2 ⟨fun y hy => ?_, hch'⟩
        rw [hhead', Option.mem_def, Option.some.injEq] at hy
        subst hy
        exact hadj_uv
    rcases p' with _ | ⟨v', p''⟩
    · exact absurd hp'.2.2.1 (by simp)
    have hvv' : v' = v := Option.some.inj hp'.2.2.1
    subst v'
    refine ⟨u :: v :: p'', hp_new, Fin.cons bs bs', ?_⟩
    rw [hrec]
    simp only [expandIdxPath_cons, List.length_cons, List.finRange_succ, List.flatMap_cons,
      List.flatMap_map, Fin.val_zero, List.getElem_cons_zero,
      List.getElem_cons_succ, List.cons.injEq, true_and]
    have hrest_eq : tail = (List.finRange p''.length).flatMap fun m =>
        edgeChain r ((v :: p'')[m.1]'(Nat.lt_succ_of_lt m.2))
          ((v :: p'')[m.1 + 1]'(Nat.succ_lt_succ m.2))
          (bs' ⟨m.1, by simp⟩) := by
      simpa [expandIdxPath_cons] using hq'
    rw [hrest_eq]
    refine congrArg₂ (· ++ ·) rfl ?_
    refine congrArg List.flatten (List.map_congr_left fun a _ => ?_)
    rfl

private noncomputable def inflatedSimplePathEquiv {G : Graph} {s t : ℕ} {r : ℕ} (hr : 0 < r)
    (hs : s ∈ G.vertices) (ht : t ∈ G.vertices) :
    (Σ p : {p : List ℕ // IsSimpleSTPath G s t p}, Fin (p.1.length - 1) → Fin r → Bool) ≃
      {q : List ℕ // IsSimpleSTPath (inflateGraph G r)
        (origNode (G.distinctVertices.idxOf s)) (origNode (G.distinctVertices.idxOf t)) q} := by
  let e1 := simpleSTPathEquivIdxPath hs ht
  let e2 : (Σ p : {p : List ℕ // IsSimpleSTPath G s t p}, Fin (p.1.length - 1) → Fin r → Bool) ≃
      (Σ p : {p : List ℕ // IsIdxSimplePath G (G.distinctVertices.idxOf s)
        (G.distinctVertices.idxOf t) p}, Fin (p.1.length - 1) → Fin r → Bool) :=
    Equiv.sigmaCongr e1 fun p => by
      have hlen : (e1 p).1.length = p.1.length := length_simpleSTPathEquivIdxPath hs ht p
      exact Equiv.arrowCongr (finCongr (by rw [hlen])) (Equiv.refl _)
  have hsIdx : G.distinctVertices.idxOf s < G.distinctVertices.length :=
    List.idxOf_lt_length_iff.2 (Graph.mem_distinctVertices.2 hs)
  let e3 : (Σ p : {p : List ℕ // IsIdxSimplePath G (G.distinctVertices.idxOf s)
      (G.distinctVertices.idxOf t) p}, Fin (p.1.length - 1) → Fin r → Bool) ≃
      {q : List ℕ // IsSimpleSTPath (inflateGraph G r)
        (origNode (G.distinctVertices.idxOf s)) (origNode (G.distinctVertices.idxOf t)) q} :=
    Equiv.ofBijective
      (fun ⟨⟨p, hp⟩, bs⟩ => ⟨expandIdxPath r p bs, isSimpleSTPath_expandIdxPath hr hp bs⟩)
      ⟨fun ⟨⟨p₁, hp₁⟩, b₁⟩ ⟨⟨p₂, hp₂⟩, b₂⟩ h =>
          expandIdxPath_injective hr hp₁ hp₂ (congrArg Subtype.val h),
       fun ⟨q, hq⟩ => by
          obtain ⟨p, hp, bs, rfl⟩ := exists_expandIdxPath hr q.length q _ le_rfl hq hsIdx
          exact ⟨⟨⟨p, hp⟩, bs⟩, rfl⟩⟩
  exact e2.trans e3

private theorem sharpSimpleSTPath_noSimplePathInstance :
    SharpSimpleSTPath noSimplePathInstance = 0 := by
  have hempty : IsEmpty {p : List ℕ // IsSimpleSTPath noSimplePathInstance.graph
      noSimplePathInstance.source noSimplePathInstance.target p} := by
    refine ⟨fun ⟨p, hp⟩ => ?_⟩
    rcases isSimpleSTPath_iff.1 hp with ⟨_, _, hs, ht, hch⟩
    rcases p with _ | ⟨a, _ | ⟨b, _⟩⟩
    · simp [noSimplePathInstance_eq] at hs
    · simp only [noSimplePathInstance_eq, List.head?_cons, List.getLast?_singleton,
        Option.some.injEq] at hs ht; omega
    · have hab := (List.isChain_cons_cons.1 hch).1
      simp [noSimplePathInstance_eq, Graph.toSimpleGraph_adj] at hab
  let _ : Fintype {p : List ℕ // IsSimpleSTPath noSimplePathInstance.graph
      noSimplePathInstance.source noSimplePathInstance.target p} := Fintype.ofIsEmpty
  rw [sharpSimpleSTPath_eq_natCard, Nat.card_eq_fintype_card, Fintype.card_eq_zero]

private theorem sharpSimpleSTPath_singleVertexPathInstance :
    SharpSimpleSTPath singleVertexPathInstance = 1 := by
  have huniq : Unique {p : List ℕ // IsSimpleSTPath singleVertexPathInstance.graph
      singleVertexPathInstance.source singleVertexPathInstance.target p} :=
    { default := ⟨[0], isSimpleSTPath_iff.2 ⟨List.nodup_singleton 0,
        by simp [singleVertexPathInstance_eq], rfl, rfl, List.IsChain.singleton _⟩⟩
      uniq := fun ⟨p, hp⟩ => by
        rcases isSimpleSTPath_iff.1 hp with ⟨hnd, hV, hs, _, _⟩
        apply Subtype.ext
        dsimp only
        rcases p with _ | ⟨a, _ | ⟨b, _⟩⟩
        · simp [singleVertexPathInstance_eq] at hs
        · simp only [singleVertexPathInstance_eq, List.head?_cons, Option.some.injEq] at hs
          rw [hs]
        · have ha : a = 0 := by simpa [singleVertexPathInstance_eq] using hV a (by simp)
          have hb : b = 0 := by simpa [singleVertexPathInstance_eq] using hV b (by simp)
          simp [ha, hb] at hnd }
  rw [sharpSimpleSTPath_eq_natCard, Nat.card_unique]

/-- Valiant's recovery identity: shifting `SharpSimpleSTPath (inflatePathInstance x)` right by
`(n^2 + 2) * (n - 1)` recovers `SharpUndirHamPath x` for every `x : PathInstance`. -/
theorem recoverHamPathCount_inflatePathInstance (x : PathInstance) :
    SharpUndirHamPath x = recoverHamPathCount (x, SharpSimpleSTPath (inflatePathInstance x)) := by
  classical
  rw [inflatePathInstance_eq, recoverHamPathCount_eq_shiftRight]
  dsimp only
  set V := x.graph.distinctVertices
  set n := V.length
  set r := n * n + 2
  by_cases hmem : x.source ∈ x.graph.vertices ∧ x.target ∈ x.graph.vertices
  · obtain ⟨hs, ht⟩ := hmem
    have hsV : (V.any fun v => decide (v = x.source)) = true :=
      List.any_eq_true.2 ⟨x.source, Graph.mem_distinctVertices.2 hs, by simp⟩
    have htV : (V.any fun v => decide (v = x.target)) = true :=
      List.any_eq_true.2 ⟨x.target, Graph.mem_distinctVertices.2 ht, by simp⟩
    simp only [hsV, htV, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    by_cases hn1 : n = 1
    · simp only [hn1, decide_true, ↓reduceIte, sharpSimpleSTPath_singleVertexPathInstance,
        Nat.sub_self, mul_zero, Nat.shiftRight_zero]
      have hVeq : V = [x.source] := by
        obtain ⟨v, hv⟩ := List.length_eq_one_iff.1 hn1
        have : x.source ∈ [v] := hv ▸ Graph.mem_distinctVertices.2 hs
        rw [List.mem_singleton] at this
        exact this ▸ hv
      have hst : x.target = x.source := by
        have : x.target ∈ [x.source] := hVeq ▸ Graph.mem_distinctVertices.2 ht
        exact List.mem_singleton.1 this
      have huniq : Unique {p : List ℕ // IsUndirHamPath x.graph x.source x.target p} :=
        { default := ⟨[x.source], isUndirHamPath_iff.2 ⟨List.nodup_singleton _, fun v => by
              rw [← Graph.mem_distinctVertices]; change v ∈ [x.source] ↔ v ∈ V; rw [hVeq],
              rfl, by simp [hst], List.IsChain.singleton _⟩⟩
          uniq := fun ⟨p, hp⟩ => by
            rcases isUndirHamPath_iff.1 hp with ⟨hnd, hcov, hhead, _, _⟩
            apply Subtype.ext
            dsimp only
            have hlen : p.length = 1 := by
              have := ((List.perm_ext_iff_of_nodup hnd x.graph.nodup_distinctVertices).2
                fun v => (hcov v).trans Graph.mem_distinctVertices.symm).length_eq
              exact this.trans hn1
            obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hlen
            simp only [List.head?_cons, Option.some.injEq] at hhead
            rw [hhead] }
      rw [sharpUndirHamPath_eq_natCard, Nat.card_unique]
    · simp only [hn1, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hn2 : 2 ≤ n := by
        have hpos : 0 < n := List.length_pos_of_mem (Graph.mem_distinctVertices.2 hs)
        omega
      by_cases hst : x.source = x.target
      · simp only [hst, decide_true, ↓reduceIte, sharpSimpleSTPath_noSimplePathInstance,
          Nat.zero_shiftRight]
        have hempty : IsEmpty {p : List ℕ // IsUndirHamPath x.graph x.source x.target p} := by
          refine ⟨fun ⟨p, hp⟩ => ?_⟩
          rcases isUndirHamPath_iff.1 hp with ⟨hnd, hcov, hhead, hlast, _⟩
          have hlen : p.length = n :=
            ((List.perm_ext_iff_of_nodup hnd x.graph.nodup_distinctVertices).2
              fun v => (hcov v).trans Graph.mem_distinctVertices.symm).length_eq
          have h0 : p[0]? = some x.source := by rw [← List.head?_eq_getElem?, hhead]
          have hlast' : p[p.length - 1]? = some x.source := by
            rw [← List.getLast?_eq_getElem?, hlast, hst]
          have := (hnd.getElem?_inj (by omega)).1 (h0.trans hlast'.symm)
          omega
        let _ : Fintype {p : List ℕ // IsUndirHamPath x.graph x.source x.target p} :=
          Fintype.ofIsEmpty
        rw [sharpUndirHamPath_eq_natCard, Nat.card_eq_fintype_card, Fintype.card_eq_zero]
      · simp only [hst, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hr : 0 < r := by omega
        have _ := finite_isSimpleSTPath x.graph x.source x.target
        have _ : Fintype {p : List ℕ // IsSimpleSTPath x.graph x.source x.target p} :=
          Fintype.ofFinite _
        have hcard_inf :
            SharpSimpleSTPath ⟨inflateGraph x.graph r, origNode (V.idxOf x.source),
              origNode (V.idxOf x.target)⟩ =
            ∑ p : {p : List ℕ // IsSimpleSTPath x.graph x.source x.target p},
              2 ^ (r * (p.1.length - 1)) := by
          rw [sharpSimpleSTPath_eq_natCard, ← Nat.card_congr (inflatedSimplePathEquiv hr hs ht),
            Nat.card_eq_fintype_card, Fintype.card_sigma]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp [Nat.pow_mul]
        rw [hcard_inf]
        let isHam : {p : List ℕ // IsSimpleSTPath x.graph x.source x.target p} → Prop :=
          fun p => p.1.length = n
        have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
          (p := isHam) (f := fun p => 2 ^ (r * (p.1.length - 1)))).symm
        rw [hsplit]
        have hham_sum :
            (Finset.univ.filter isHam).sum (fun p => 2 ^ (r * (p.1.length - 1))) =
              SharpUndirHamPath x * 2 ^ (r * (n - 1)) := by
          have hconst : (Finset.univ.filter isHam).sum (fun p => 2 ^ (r * (p.1.length - 1))) =
              (Finset.univ.filter isHam).card * 2 ^ (r * (n - 1)) := by
            rw [← smul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [(Finset.mem_filter.1 hp).2]
          rw [hconst]
          congr 1
          have heq_ham : {p : {p : List ℕ // IsSimpleSTPath x.graph x.source x.target p} //
              isHam p} ≃ {p : List ℕ // IsUndirHamPath x.graph x.source x.target p} :=
            { toFun := fun ⟨⟨p, hp⟩, hlen⟩ => by
                rcases isSimpleSTPath_iff.1 hp with ⟨hnd, hV, hhead, hlast, hch⟩
                exact ⟨p, isUndirHamPath_iff.2 ⟨hnd, fun v => ⟨hV v, fun hv => by
                  have hsub : p.toFinset ⊆ x.graph.vertices.toFinset := fun z hz =>
                    List.mem_toFinset.2 (hV z (List.mem_toFinset.1 hz))
                  have hcard_eq : p.toFinset.card = x.graph.vertices.toFinset.card := by
                    rw [List.toFinset_card_of_nodup hnd, ← Graph.length_distinctVertices]
                    exact hlen
                  have heq_fs := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
                  exact List.mem_toFinset.1 (heq_fs ▸ List.mem_toFinset.2 hv)⟩,
                  hhead, hlast, hch⟩⟩
              invFun := fun ⟨p, hp⟩ => by
                rcases isUndirHamPath_iff.1 hp with ⟨hnd, hcov, hhead, hlast, hch⟩
                exact ⟨⟨p, isSimpleSTPath_iff.2 ⟨hnd, fun v hv => (hcov v).1 hv,
                    hhead, hlast, hch⟩⟩,
                  ((List.perm_ext_iff_of_nodup hnd x.graph.nodup_distinctVertices).2
                    fun v => (hcov v).trans Graph.mem_distinctVertices.symm).length_eq⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          rw [sharpUndirHamPath_eq_natCard, ← Nat.card_congr heq_ham, Nat.card_eq_fintype_card,
            Fintype.card_subtype]
        have hrem_lt :
            (Finset.univ.filter (fun p => ¬isHam p)).sum (fun p => 2 ^ (r * (p.1.length - 1))) <
              2 ^ (r * (n - 1)) := by
          have hle_term : ∀ p ∈ Finset.univ.filter (fun p => ¬isHam p),
              2 ^ (r * (p.1.length - 1)) ≤ 2 ^ (r * (n - 2)) := by
            intro p hp
            have hp' := isSimpleSTPath_iff.1 p.2
            have hle : p.1.length ≤ n := length_le_distinctVertices_of_nodup hp'.1 hp'.2.1
            have hne : p.1.length ≠ n := (Finset.mem_filter.1 hp).2
            exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left r (by omega))
          have hsum_le := Finset.sum_le_sum hle_term
          rw [Finset.sum_const, smul_eq_mul] at hsum_le
          have hcard_lt : (Finset.univ.filter (fun p => ¬isHam p)).card < 2 ^ r := by
            have h1 : (Finset.univ.filter (fun p => ¬isHam p)).card ≤
                Nat.card {p : List ℕ // IsSimpleSTPath x.graph x.source x.target p} := by
              rw [Nat.card_eq_fintype_card]
              exact Finset.card_le_univ _
            exact lt_of_le_of_lt h1 (card_isSimpleSTPath_lt_two_pow x.graph x.source x.target)
          have hmul_lt : (Finset.univ.filter (fun p => ¬isHam p)).card * 2 ^ (r * (n - 2)) <
              2 ^ r * 2 ^ (r * (n - 2)) :=
            Nat.mul_lt_mul_of_pos_right hcard_lt (Nat.two_pow_pos _)
          have hexp : 2 ^ r * 2 ^ (r * (n - 2)) = 2 ^ (r * (n - 1)) := by
            rw [← Nat.pow_add, show r + r * (n - 2) = r * (n - 1) by
              have : n - 1 = 1 + (n - 2) := by omega
              rw [this, Nat.mul_add, Nat.mul_one]]
          omega
        rw [hham_sum, Nat.shiftRight_eq_div_pow, Nat.mul_comm (SharpUndirHamPath x),
          Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
  · have hguard : (!(V.any fun v => decide (v = x.source)) ||
        !(V.any fun v => decide (v = x.target))) = true := by
      rw [Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true']
      by_cases hs : x.source ∈ x.graph.vertices
      · right
        rw [List.any_eq_false]
        intro v hv
        simp only [decide_eq_true_eq]
        rintro rfl
        exact hmem ⟨hs, Graph.mem_distinctVertices.1 hv⟩
      · left
        rw [List.any_eq_false]
        intro v hv
        simp only [decide_eq_true_eq]
        rintro rfl
        exact hs (Graph.mem_distinctVertices.1 hv)
    simp only [hguard, ↓reduceIte, sharpSimpleSTPath_noSimplePathInstance, Nat.zero_shiftRight]
    have hempty : IsEmpty {p : List ℕ // IsUndirHamPath x.graph x.source x.target p} :=
      ⟨fun ⟨p, hp⟩ => by
        rcases isUndirHamPath_iff.1 hp with ⟨_, hcov, hs, ht, _⟩
        exact hmem ⟨(hcov x.source).1 (List.mem_of_head? hs),
          (hcov x.target).1 (List.mem_of_getLast? ht)⟩⟩
    let _ : Fintype {p : List ℕ // IsUndirHamPath x.graph x.source x.target p} := Fintype.ofIsEmpty
    rw [sharpUndirHamPath_eq_natCard, Nat.card_eq_fintype_card, Fintype.card_eq_zero]

/-- Valiant (1979): `#UndirHamPath` reduces by a polynomial-time metric reduction to
`#SimpleSTPath`. -/
theorem metricReducible_UndirHamPath_SimpleSTPath :
    MetricReducible encPathInstance encPathInstance encNat encNat
      SharpUndirHamPath SharpSimpleSTPath :=
  ⟨inflatePathInstance, recoverHamPathCount,
    computableInPolyTime_inflatePathInstance, computableInPolyTime_recoverHamPathCount,
    recoverHamPathCount_inflatePathInstance⟩

/-- `#SimpleSTPath` is `#P`-hard under metric reductions (`main.tex:465-466`). -/
theorem simpleSTPath_sharpPMetricHard :
    SharpPMetricHard encPathInstance encNat SharpSimpleSTPath :=
  sharpUndirHamPath_sharpPHard.sharpPMetricHard.trans metricReducible_UndirHamPath_SimpleSTPath

/-! ### Part B: `#P`-hardness of Minimal & Cost-Constrained Minimal Steiner Tree Counting -/

/-- Instance for counting minimal Steiner trees: a graph `graph` and terminal list `terminals`. -/
@[ext]
structure SteinerCountInstance where
  /-- The underlying graph. -/
  graph : Graph
  /-- The list of terminal vertex identifiers. -/
  terminals : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `SteinerCountInstance` as `(graph, terminals)`. -/
def encSteinerCountInstance : SteinerCountInstance ↪ List Bool :=
  (Equiv.mk (fun x : SteinerCountInstance => (x.graph, x.terminals))
    (fun p => ⟨p.1, p.2⟩) (fun _ => rfl) (fun _ => rfl)).toEmbedding.trans
    (encPair encGraph (encList encNat))

/-- Terminal vertex finset in `G.induced` specified by `terminals : List ℕ`. -/
noncomputable def terminalFinset (G : Graph) (terminals : List ℕ) :
    Finset {v // v ∈ G.vertices} :=
  let _ := Classical.propDecidable
  let _ : Fintype {v // v ∈ G.vertices} := Fintype.ofEquiv _ G.vertexEquiv
  Finset.univ.filter fun v => v.1 ∈ terminals

/-- Number of minimal Steiner trees of `x.graph.induced` for `x.terminals` (returning `0` if any
terminal is not a declared vertex). -/
noncomputable def SharpMinimalSteinerTree (x : SteinerCountInstance) : ℕ :=
  if x.terminals.all (fun v => x.graph.vertices.any fun u => decide (u = v)) then
    Nat.card {E : Finset (Sym2 {v // v ∈ x.graph.vertices}) //
      IsMinimalSteinerTree x.graph.induced (terminalFinset x.graph x.terminals) E}
  else 0

/-- Instance for counting cost-constrained minimal Steiner trees: graph, terminals, nonnegative
integer edge costs aligned with `graph.edges`, and cost threshold `θ`. -/
@[ext]
structure CostConstrainedSteinerCountInstance where
  /-- The underlying graph. -/
  graph : Graph
  /-- The list of terminal vertex identifiers. -/
  terminals : List ℕ
  /-- Edge costs aligned with `graph.edges`. -/
  edgeCosts : List ℕ
  /-- Cost threshold `θ`. -/
  threshold : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `CostConstrainedSteinerCountInstance`. -/
def encCostConstrainedSteinerCountInstance : CostConstrainedSteinerCountInstance ↪ List Bool :=
  (Equiv.mk (fun x : CostConstrainedSteinerCountInstance =>
      ((x.graph, x.terminals), (x.edgeCosts, x.threshold)))
    (fun p => ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩) (fun _ => rfl) (fun _ => rfl)).toEmbedding.trans
    (encPair (encPair encGraph (encList encNat)) (encPair (encList encNat) encNat))

/-- Edge cost function on `Sym2 {v // v ∈ G.vertices}` induced by `edgeCosts` aligned with
`G.edges` (lookup by first matching undirected edge; defaults to `0`). -/
def instanceEdgeCost (G : Graph) (edgeCosts : List ℕ)
    (e : Sym2 {v // v ∈ G.vertices}) : ℕ :=
  match G.edges.zipIdx.find? fun p => decide (s(p.1.1, p.1.2) = e.map Subtype.val) with
  | some (_, idx) => edgeCosts.getD idx 0
  | none => 0

/-- Number of cost-constrained minimal Steiner trees of `x.graph.induced` for `x.terminals` with
total cost at most `x.threshold` (Definition 2 / Section 2, `main.tex:380-390, 462-471`). -/
noncomputable def SharpCostConstrainedMinimalSteinerTree
    (x : CostConstrainedSteinerCountInstance) : ℕ :=
  if x.terminals.all (fun v => x.graph.vertices.any fun u => decide (u = v)) then
    Nat.card {E : Finset (Sym2 {v // v ∈ x.graph.vertices}) //
      IsCostConstrainedMinimalSteinerTree x.graph.induced (terminalFinset x.graph x.terminals)
        (instanceEdgeCost x.graph x.edgeCosts) x.threshold E}
  else 0

/-- Parsimonious reduction from `#SimpleSTPath` to `#MinimalSteinerTree`: set `T = {s, t}`. -/
def toSteinerCountInstance (x : PathInstance) : SteinerCountInstance :=
  ⟨x.graph, [x.source, x.target]⟩

/-- Parsimonious reduction from `#SimpleSTPath` to `#CostConstrainedMinimalSteinerTree`: set
`T = {s, t}`, unit edge costs `1`, and cost threshold `x.graph.vertices.length`. -/
def toCostConstrainedSteinerCountInstance (x : PathInstance) :
    CostConstrainedSteinerCountInstance :=
  ⟨x.graph, [x.source, x.target], List.replicate x.graph.edges.length 1, x.graph.vertices.length⟩

private theorem isMinimalSteinerTree_singleton_iff {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {s : V} {E : Finset (Sym2 V)} :
    IsMinimalSteinerTree G {s} E ↔ E = ∅ := by
  classical
  constructor
  · intro hE
    by_contra hne
    obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.2 hne
    induction e₀ using Sym2.ind with
    | _ u w =>
      let H := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
      let K := H.induce (treeVerts {s} E)
      have hu : u ∈ treeVerts {s} E := mem_treeVerts_of_mem_edge he₀ (by simp)
      have hw : w ∈ treeVerts {s} E := mem_treeVerts_of_mem_edge he₀ (by simp)
      have huw : K.Adj ⟨u, hu⟩ ⟨w, hw⟩ :=
        (fromEdgeSet_adj_iff_of_subset hE.isSteinerTree.subset_edgeSet).mpr he₀
      let _ : Fintype (treeVerts {s} E) := (finite_treeVerts {s} E).fintype
      obtain ⟨x, hxreach, hxdeg⟩ := exists_leaf_in_bridge_side hE.isSteinerTree.isTree huw
      obtain ⟨y, hyreach, hydeg⟩ := exists_leaf_in_bridge_side hE.isSteinerTree.isTree huw.symm
      have hxy : x ≠ y := by
        intro hEq
        have hbr : K.IsBridge s(⟨u, hu⟩, ⟨w, hw⟩) :=
          (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hE.isSteinerTree.isTree.isAcyclic) huw
        have hyreach' : (K.deleteEdges {s(⟨u, hu⟩, ⟨w, hw⟩)}).Reachable ⟨w, hw⟩ y := by
          simpa only [Sym2.eq_swap] using hyreach
        exact SimpleGraph.isBridge_iff.mp hbr (hxreach.trans (hEq ▸ hyreach'.symm))
      have hleaf : ∃ v : treeVerts {s} E, v.1 ≠ s ∧ K.degree v = 1 := by
        by_cases hxs : x.1 = s
        · exact ⟨y, fun hys => hxy (Subtype.ext (hxs.trans hys.symm)), by convert hydeg⟩
        · exact ⟨x, hxs, by convert hxdeg⟩
      obtain ⟨v, hvs, hvdeg⟩ := hleaf
      have hdeg : incidentCount E v.1 = 1 := by
        rw [← degree_induce_treeVerts_eq_incidentCount hE.isSteinerTree.subset_edgeSet v]
        convert hvdeg
      obtain ⟨e, heE, hve⟩ := incidentCount_pos_iff.mp (by omega : 0 < incidentCount E v.1)
      have heuniq : ∀ e' ∈ E, v.1 ∈ e' → e' = e := by
        intro e' he' hve'
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hdeg
        have h1 : e ∈ ({z} : Finset (Sym2 V)) := hz ▸ Finset.mem_filter.mpr ⟨heE, hve⟩
        have h2 : e' ∈ ({z} : Finset (Sym2 V)) := hz ▸ Finset.mem_filter.mpr ⟨he', hve'⟩
        rw [Finset.mem_singleton] at h1 h2
        exact h2.trans h1.symm
      refine hE.not_erase e heE
        ⟨(Finset.coe_subset.mpr (Finset.erase_subset e E)).trans hE.isSteinerTree.subset_edgeSet,
          ?_⟩
      let H' := SimpleGraph.fromEdgeSet ((E.erase e : Finset (Sym2 V)) : Set (Sym2 V))
      have hVsub : treeVerts {s} (E.erase e) = treeVerts {s} E \ {v.1} := by
        ext z
        constructor
        · rintro (hzs | ⟨e', he', hze'⟩)
          · exact ⟨Or.inl hzs, fun hzv => hvs (hzv ▸ Finset.mem_singleton.1 hzs)⟩
          · obtain ⟨hne', he'E⟩ := Finset.mem_erase.mp he'
            refine ⟨Or.inr ⟨e', he'E, hze'⟩, fun hzv => hne' (heuniq e' he'E (hzv ▸ hze'))⟩
        · rintro ⟨hzs | ⟨e', he'E, hze'⟩, hzv⟩
          · exact Or.inl hzs
          · by_cases hee : e' = e
            · subst hee
              by_cases hzs' : z = s
              · exact Or.inl (Finset.mem_singleton.2 hzs')
              · have hz_in : z ∈ treeVerts {s} E := mem_treeVerts_of_mem_edge he'E hze'
                obtain ⟨walk⟩ := hE.isSteinerTree.isTree.connected ⟨z, hz_in⟩
                  ⟨s, mem_treeVerts_of_mem_terminals (Finset.mem_singleton_self s)⟩
                obtain ⟨p, hp⟩ := walk.toPath
                cases p with
                | nil => exact absurd rfl hzs'
                | @cons _ b _ hab q =>
                  have hne_bv : b.1 ≠ v.1 := by
                    intro hbv
                    cases q with
                    | nil => exact hvs (by simpa using hbv.symm)
                    | @cons _ d' _ hbd q' =>
                      have he1 : s(z, v.1) ∈ E :=
                        hbv ▸ (fromEdgeSet_adj_iff_of_subset hE.isSteinerTree.subset_edgeSet).mp hab
                      have he2 : s(v.1, d'.1) ∈ E :=
                        hbv ▸ (fromEdgeSet_adj_iff_of_subset hE.isSteinerTree.subset_edgeSet).mp hbd
                      have h12 : s(z, v.1) = s(v.1, d'.1) :=
                        (heuniq _ he1 (by simp)).trans (heuniq _ he2 (by simp)).symm
                      have hdz : d'.1 = z := by
                        rcases Sym2.eq_iff.mp h12 with ⟨h1, _⟩ | ⟨h1, _⟩
                        · exact absurd h1 hzv
                        · exact h1.symm
                      have hnd := hp.support_nodup
                      rw [Walk.support_cons, Walk.support_cons, List.nodup_cons,
                        List.mem_cons] at hnd
                      have hd' : d' = ⟨z, hz_in⟩ := Subtype.ext hdz
                      exact hnd.1 (Or.inr (hd' ▸ Walk.start_mem_support q'))
                  have he1 : s(z, b.1) ∈ E :=
                    (fromEdgeSet_adj_iff_of_subset hE.isSteinerTree.subset_edgeSet).mp hab
                  have hne_e : s(z, b.1) ≠ e' := by
                    intro hEq
                    have hv_in_ab : v.1 ∈ s(z, b.1) := hEq ▸ hve
                    rcases Sym2.mem_iff.mp hv_in_ab with hvz | hvb
                    · exact hzv hvz.symm
                    · exact hne_bv hvb.symm
                  exact Or.inr ⟨s(z, b.1), Finset.mem_erase.mpr ⟨hne_e, he1⟩, by simp⟩
            · exact Or.inr ⟨e', Finset.mem_erase.mpr ⟨hee, he'E⟩, hze'⟩
      have hconn_compl : (K.induce {v}ᶜ).Connected :=
        hE.isSteinerTree.isTree.connected.induce_compl_singleton_of_degree_eq_one hvdeg
      have htree_compl : (K.induce {v}ᶜ).IsTree :=
        ⟨hconn_compl, hE.isSteinerTree.isTree.isAcyclic.induce _⟩
      let iso : (K.induce {v}ᶜ) ≃g H'.induce (treeVerts {s} (E.erase e)) :=
        { toFun := fun z => ⟨z.1.1, by
            rw [hVsub]
            exact ⟨z.1.2, fun hzv => z.2 (Subtype.ext hzv)⟩⟩
          invFun := fun z =>
            have hz : z.1 ∈ treeVerts {s} E \ {v.1} := by rw [← hVsub]; exact z.2
            ⟨⟨z.1, hz.1⟩, fun hzv => hz.2 (congrArg Subtype.val hzv)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := by
            intro a b
            change H'.Adj a.1.1 b.1.1 ↔ H.Adj a.1.1 b.1.1
            have hEe : ((E.erase e : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ G.edgeSet :=
              (Finset.coe_subset.mpr (Finset.erase_subset e E)).trans
                hE.isSteinerTree.subset_edgeSet
            rw [fromEdgeSet_adj_iff_of_subset hEe,
              fromEdgeSet_adj_iff_of_subset hE.isSteinerTree.subset_edgeSet, Finset.mem_erase]
            refine ⟨fun h => h.2, fun h => ⟨fun hEq => ?_, h⟩⟩
            have hv_mem : v.1 ∈ s(a.1.1, b.1.1) := hEq ▸ hve
            rcases Sym2.mem_iff.mp hv_mem with hva | hvb
            · exact a.2 (Subtype.ext hva.symm)
            · exact b.2 (Subtype.ext hvb.symm) }
      exact iso.isTree_iff.mp htree_compl
  · rintro rfl
    refine ⟨⟨by simp, ?_⟩, fun e he => (Finset.notMem_empty e he).elim⟩
    have htv : treeVerts ({s} : Finset V) ∅ = {s} := by ext v; simp [mem_treeVerts_iff]
    have hsub : Subsingleton (treeVerts ({s} : Finset V) ∅) := by
      refine ⟨fun a b => Subtype.ext ?_⟩
      have ha : a.1 ∈ ({s} : Set V) := htv ▸ a.2
      have hb : b.1 ∈ ({s} : Set V) := htv ▸ b.2
      rw [Set.mem_singleton_iff] at ha hb
      exact ha.trans hb.symm
    have hne : Nonempty (treeVerts ({s} : Finset V) ∅) := ⟨⟨s, by rw [htv]; rfl⟩⟩
    refine ⟨⟨fun a b => by rw [Subsingleton.elim a b]⟩, fun a w hw => ?_⟩
    cases w with
    | nil => exact hw.not_nil .nil
    | cons hadj _ => exact hadj.ne (Subsingleton.elim _ _)

private theorem sharpMinimalSteinerTree_toSteinerCountInstance (x : PathInstance) :
    SharpMinimalSteinerTree (toSteinerCountInstance x) = SharpSimpleSTPath x := by
  classical
  unfold SharpMinimalSteinerTree toSteinerCountInstance
  dsimp only
  by_cases hmem : x.source ∈ x.graph.vertices ∧ x.target ∈ x.graph.vertices
  · obtain ⟨hs, ht⟩ := hmem
    have hall : ([x.source, x.target].all fun v =>
        x.graph.vertices.any fun u => decide (u = v)) = true := by
      simp [hs, ht]
    simp only [hall, ↓reduceIte]
    have hT : terminalFinset x.graph [x.source, x.target] = {⟨x.source, hs⟩, ⟨x.target, ht⟩} := by
      ext ⟨v, hv⟩
      simp [terminalFinset]
    rw [hT]
    by_cases hst : x.source = x.target
    · have hpair : ({⟨x.source, hs⟩, ⟨x.target, ht⟩} : Finset {v // v ∈ x.graph.vertices}) =
          {⟨x.source, hs⟩} := by
        ext ⟨v, hv⟩; simp [hst]
      rw [hpair]
      have hU1 : Unique {E : Finset (Sym2 {v // v ∈ x.graph.vertices}) //
          IsMinimalSteinerTree x.graph.induced {⟨x.source, hs⟩} E} :=
        { default := ⟨∅, isMinimalSteinerTree_singleton_iff.2 rfl⟩
          uniq := fun ⟨E, hE⟩ => Subtype.ext (isMinimalSteinerTree_singleton_iff.1 hE) }
      have hU2 : Unique {p : List ℕ // IsSimpleSTPath x.graph x.source x.target p} :=
        { default := ⟨[x.source], isSimpleSTPath_iff.2 ⟨List.nodup_singleton _, by simpa using hs,
            rfl, by simp [hst], List.IsChain.singleton _⟩⟩
          uniq := fun ⟨p, hp⟩ => by
            rcases isSimpleSTPath_iff.1 hp with ⟨hnd, _, hhead, hlast, _⟩
            apply Subtype.ext
            dsimp only
            rcases p with _ | ⟨a, _ | ⟨b, rest⟩⟩
            · simp at hhead
            · simp only [List.head?_cons, Option.some.injEq] at hhead; rw [hhead]
            · have h0 : (a :: b :: rest)[0]? = some x.source := by
                rw [← List.head?_eq_getElem?, hhead]
              have hl : (a :: b :: rest)[(a :: b :: rest).length - 1]? = some x.source := by
                rw [← List.getLast?_eq_getElem?, hlast, hst]
              have := (hnd.getElem?_inj (by simp)).1 (h0.trans hl.symm)
              simp at this }
      rw [sharpSimpleSTPath_eq_natCard, Nat.card_unique, Nat.card_unique]
    · have hne : (⟨x.source, hs⟩ : {v // v ∈ x.graph.vertices}) ≠ ⟨x.target, ht⟩ :=
        fun h => hst (congrArg Subtype.val h)
      rw [sharpSimpleSTPath_eq_natCard,
        Nat.card_congr (minimalSteinerTreePairEquivIsPath (G := x.graph.induced) hne),
        ← Nat.card_congr (simpleSTPathEquivIsPath hs ht)]
  · have hall : ([x.source, x.target].all fun v =>
        x.graph.vertices.any fun u => decide (u = v)) = false := by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_false_iff,
        List.any_eq_false, decide_eq_true_eq]
      by_cases hs : x.source ∈ x.graph.vertices
      · right; intro u hu heq; exact hmem ⟨hs, heq ▸ hu⟩
      · left; intro u hu heq; exact hs (heq ▸ hu)
    simp only [hall, Bool.false_eq_true, ↓reduceIte]
    have hempty : IsEmpty {p : List ℕ // IsSimpleSTPath x.graph x.source x.target p} :=
      ⟨fun ⟨p, hp⟩ => by
        rcases isSimpleSTPath_iff.1 hp with ⟨_, hV, hs, ht, _⟩
        exact hmem ⟨hV x.source (List.mem_of_head? hs), hV x.target (List.mem_of_getLast? ht)⟩⟩
    let _ : Fintype {p : List ℕ // IsSimpleSTPath x.graph x.source x.target p} := Fintype.ofIsEmpty
    rw [sharpSimpleSTPath_eq_natCard, Nat.card_eq_fintype_card, Fintype.card_eq_zero]

private theorem sharpCostConstrained_toCostConstrained (x : PathInstance) :
    SharpCostConstrainedMinimalSteinerTree (toCostConstrainedSteinerCountInstance x) =
      SharpSimpleSTPath x := by
  classical
  rw [← sharpMinimalSteinerTree_toSteinerCountInstance x]
  unfold SharpCostConstrainedMinimalSteinerTree SharpMinimalSteinerTree
    toCostConstrainedSteinerCountInstance toSteinerCountInstance
  dsimp only
  split_ifs with hall
  · refine Nat.card_congr (Equiv.subtypeEquivRight fun E => ?_)
    refine ⟨fun h => h.isMinimalSteinerTree, fun h => ⟨h, ?_⟩⟩
    have hcost_le : steinerCost (instanceEdgeCost x.graph (List.replicate x.graph.edges.length 1)) E
        ≤ E.card := by
      rw [steinerCost_eq_sum]
      calc ∑ e ∈ E, instanceEdgeCost x.graph (List.replicate x.graph.edges.length 1) e
          ≤ ∑ _e ∈ E, 1 := Finset.sum_le_sum fun e _ => by
            unfold instanceEdgeCost
            cases hf : x.graph.edges.zipIdx.find?
                (fun p => decide (s(p.1.1, p.1.2) = e.map Subtype.val)) with
            | none => exact Nat.zero_le 1
            | some pair =>
              dsimp only
              have hmem := List.mem_of_find?_eq_some hf
              have hlt := (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hmem)).1
              rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate]
        _ = E.card := by simp
    have hcard_le : E.card ≤ x.graph.vertices.length := by
      let T := terminalFinset x.graph [x.source, x.target]
      let _ : Fintype {v // v ∈ x.graph.vertices} := Fintype.ofEquiv _ x.graph.vertexEquiv
      let _ : Fintype (treeVerts T E) := Fintype.ofFinite _
      have hncard := ncard_edgeSet_induce_treeVerts (G := x.graph.induced) (T := T)
        h.isSteinerTree.subset_edgeSet
      have htree_card := h.isSteinerTree.isTree.card_edgeFinset
      have hEcard : E.card + 1 = Fintype.card (treeVerts T E) := by
        rw [← htree_card, ← hncard, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
      have hsub : Fintype.card (treeVerts T E) ≤ Fintype.card {v // v ∈ x.graph.vertices} :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      have hcardV : Fintype.card {v // v ∈ x.graph.vertices} = x.graph.distinctVertices.length := by
        rw [Fintype.card_congr x.graph.vertexEquiv.symm, Fintype.card_fin]
      rw [hcardV, Graph.length_distinctVertices] at hsub
      have htoF := x.graph.vertices.toFinset_card_le
      omega
    exact hcost_le.trans hcard_le
  · rfl

/-- `toSteinerCountInstance` is computable in polynomial time. -/
theorem computableInPolyTime_toSteinerCountInstance :
    ComputableInPolyTime toSteinerCountInstance encPathInstance encSteinerCountInstance := by
  have hp : ComputableInPolyTime
      (fun x : PathInstance => (x.graph, [x.source, x.target]))
      encPathInstance (encPair encGraph (encList encNat)) :=
    (encPathInstance_graph_polyTime id').prod
      (cons' (encPathInstance_source_polyTime id')
        (cons' (encPathInstance_target_polyTime id') (const [])))
  exact hp.of_enc_eq fun _ => rfl

/-- `toCostConstrainedSteinerCountInstance` is computable in polynomial time. -/
theorem computableInPolyTime_toCostConstrainedSteinerCountInstance :
    ComputableInPolyTime toCostConstrainedSteinerCountInstance
      encPathInstance encCostConstrainedSteinerCountInstance := by
  have hlenE : ComputableInPolyTime (fun x : PathInstance => x.graph.edges.length)
      encPathInstance encUnary := by fun_prop
  have hlenV : ComputableInPolyTime (fun x : PathInstance => x.graph.vertices.length)
      encPathInstance encNat :=
    unary_to_binary.comp (by fun_prop)
  have hrep : ComputableInPolyTime (fun x : PathInstance => List.replicate x.graph.edges.length 1)
      encPathInstance (encList encNat) :=
    ComputableInPolyTime.replicate hlenE (const 1)
  have hp : ComputableInPolyTime
      (fun x : PathInstance =>
        ((x.graph, [x.source, x.target]),
          (List.replicate x.graph.edges.length 1, x.graph.vertices.length)))
      encPathInstance
      (encPair (encPair encGraph (encList encNat)) (encPair (encList encNat) encNat)) :=
    ((encPathInstance_graph_polyTime id').prod
      (cons' (encPathInstance_source_polyTime id')
        (cons' (encPathInstance_target_polyTime id') (const [])))).prod
      (hrep.prod hlenV)
  exact hp.of_enc_eq fun _ => rfl

/-- `#SimpleSTPath` reduces parsimoniously to `#MinimalSteinerTree` (`main.tex:466-467`). -/
theorem parsimoniousReducible_SimpleSTPath_MinimalSteinerTree :
    ParsimoniousReducible encPathInstance encSteinerCountInstance
      SharpSimpleSTPath SharpMinimalSteinerTree :=
  ⟨toSteinerCountInstance, computableInPolyTime_toSteinerCountInstance,
    fun x => (sharpMinimalSteinerTree_toSteinerCountInstance x).symm⟩

/-- `#SimpleSTPath` reduces parsimoniously to `#CostConstrainedMinimalSteinerTree`
(`main.tex:462-471`). -/
theorem parsimoniousReducible_SimpleSTPath_CostConstrainedMinimalSteinerTree :
    ParsimoniousReducible encPathInstance encCostConstrainedSteinerCountInstance
      SharpSimpleSTPath SharpCostConstrainedMinimalSteinerTree :=
  ⟨toCostConstrainedSteinerCountInstance,
    computableInPolyTime_toCostConstrainedSteinerCountInstance,
    fun x => (sharpCostConstrained_toCostConstrained x).symm⟩

/-- **Theorem 1 (`main.tex:462-471`)**: Counting minimal Steiner trees is `#P`-hard under metric
reductions. -/
theorem minimalSteinerTree_sharpPMetricHard :
    SharpPMetricHard encSteinerCountInstance encNat SharpMinimalSteinerTree :=
  simpleSTPath_sharpPMetricHard.trans
    parsimoniousReducible_SimpleSTPath_MinimalSteinerTree.metricReducible

/-- **Theorem 1 (`main.tex:462-471`)**: Counting cost-constrained minimal Steiner trees is
`#P`-hard under metric reductions. -/
theorem costConstrainedMinimalSteinerTree_sharpPMetricHard :
    SharpPMetricHard encCostConstrainedSteinerCountInstance encNat
      SharpCostConstrainedMinimalSteinerTree :=
  simpleSTPath_sharpPMetricHard.trans
    parsimoniousReducible_SimpleSTPath_CostConstrainedMinimalSteinerTree.metricReducible

/-! #### Bit-length bounds and `#P`-hardness under Counting Turing reductions -/

private theorem card_edgeFinset_induced_le (G : Graph) [Fintype G.induced.edgeSet] :
    G.induced.edgeFinset.card ≤ G.edges.length := by
  classical
  have hex : ∀ e : Sym2 {v // v ∈ G.vertices}, e ∈ G.induced.edgeSet →
      ∃ i : Fin G.edges.length, s(G.edges[i.1].1, G.edges[i.1].2) = e.map Subtype.val := by
    intro e hadj
    induction e using Sym2.ind with
    | _ u v =>
      have h := Graph.toSimpleGraph_adj.1 (G.induced.mem_edgeSet.1 hadj)
      rcases h.2 with h1 | h2
      · obtain ⟨i, hi, heq⟩ := List.getElem_of_mem h1
        exact ⟨⟨i, hi⟩, by rw [heq]; simp⟩
      · obtain ⟨i, hi, heq⟩ := List.getElem_of_mem h2
        exact ⟨⟨i, hi⟩, by rw [heq]; simp [Sym2.eq_swap]⟩
  let f : G.induced.edgeFinset → Fin G.edges.length := fun ⟨e, he⟩ =>
    Classical.choose (hex e (SimpleGraph.mem_edgeFinset.1 he))
  have hf : Function.Injective f := by
    intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
    have h1 := Classical.choose_spec (hex e₁ (SimpleGraph.mem_edgeFinset.1 he₁))
    have h2 := Classical.choose_spec (hex e₂ (SimpleGraph.mem_edgeFinset.1 he₂))
    have hmap : e₁.map Subtype.val = e₂.map Subtype.val := by
      have hstep : s(G.edges[(f ⟨e₁, he₁⟩).1].1, G.edges[(f ⟨e₁, he₁⟩).1].2) =
          s(G.edges[(f ⟨e₂, he₂⟩).1].1, G.edges[(f ⟨e₂, he₂⟩).1].2) :=
        congrArg (fun i : Fin G.edges.length => s(G.edges[i.1].1, G.edges[i.1].2)) h
      exact h1.symm.trans (hstep.trans h2)
    exact Subtype.ext (Sym2.map.injective Subtype.val_injective hmap)
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_fin] at hcard
  convert hcard

private theorem sharpMinimalSteinerTree_lt_two_pow (x : SteinerCountInstance) :
    SharpMinimalSteinerTree x <
      2 ^ (Polynomial.X + 1).eval (encSteinerCountInstance x).length := by
  classical
  let _ : Fintype {v // v ∈ x.graph.vertices} := Fintype.ofEquiv _ x.graph.vertexEquiv
  have hlen : x.graph.edges.length ≤ (encSteinerCountInstance x).length := by
    have h1 := x.graph.length_vertices_add_length_edges_le_encGraph
    have h2 : (encGraph x.graph).length ≤ (encSteinerCountInstance x).length := by
      change (encGraph x.graph).length ≤
        (encPair encGraph (encList encNat) (x.graph, x.terminals)).length
      rw [length_encPair]; dsimp only; omega
    omega
  unfold SharpMinimalSteinerTree
  split_ifs with hall
  · have hle : Nat.card {E : Finset (Sym2 {v // v ∈ x.graph.vertices}) //
        IsMinimalSteinerTree x.graph.induced (terminalFinset x.graph x.terminals) E} ≤
        2 ^ x.graph.induced.edgeFinset.card := by
      let g : {E : Finset (Sym2 {v // v ∈ x.graph.vertices}) //
            IsMinimalSteinerTree x.graph.induced (terminalFinset x.graph x.terminals) E} →
          x.graph.induced.edgeFinset.powerset := fun E =>
        ⟨E.1, Finset.mem_powerset.2 fun e he => SimpleGraph.mem_edgeFinset.2
          (E.2.isSteinerTree.subset_edgeSet he)⟩
      have hinj : Function.Injective g := fun a b h =>
        Subtype.ext (congrArg (Subtype.val : x.graph.induced.edgeFinset.powerset → _) h)
      have hcard := Nat.card_le_card_of_injective g hinj
      rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe,
        Finset.card_powerset, ← Nat.card_eq_fintype_card] at hcard
    have hed : x.graph.induced.edgeFinset.card ≤ x.graph.edges.length := by
      convert card_edgeFinset_induced_le x.graph
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (hed.trans hlen)
    have hlt : 2 ^ (encSteinerCountInstance x).length <
        2 ^ ((encSteinerCountInstance x).length + 1) :=
      Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact lt_of_le_of_lt (hle.trans hpow) hlt
  · exact Nat.two_pow_pos _

private theorem sharpCostConstrained_lt_two_pow (x : CostConstrainedSteinerCountInstance) :
    SharpCostConstrainedMinimalSteinerTree x <
      2 ^ (Polynomial.X + 1).eval (encCostConstrainedSteinerCountInstance x).length := by
  classical
  let _ : Fintype {v // v ∈ x.graph.vertices} := Fintype.ofEquiv _ x.graph.vertexEquiv
  have hlen : x.graph.edges.length ≤ (encCostConstrainedSteinerCountInstance x).length := by
    have h1 := x.graph.length_vertices_add_length_edges_le_encGraph
    have h2 : (encGraph x.graph).length ≤ (encCostConstrainedSteinerCountInstance x).length := by
      change (encGraph x.graph).length ≤
        (encPair (encPair encGraph (encList encNat)) (encPair (encList encNat) encNat)
          ((x.graph, x.terminals), (x.edgeCosts, x.threshold))).length
      rw [length_encPair, length_encPair]; dsimp only; omega
    omega
  unfold SharpCostConstrainedMinimalSteinerTree
  split_ifs with hall
  · have hle : Nat.card {E : Finset (Sym2 {v // v ∈ x.graph.vertices}) //
        IsCostConstrainedMinimalSteinerTree x.graph.induced (terminalFinset x.graph x.terminals)
          (instanceEdgeCost x.graph x.edgeCosts) x.threshold E} ≤
        2 ^ x.graph.induced.edgeFinset.card := by
      let g : {E : Finset (Sym2 {v // v ∈ x.graph.vertices}) //
            IsCostConstrainedMinimalSteinerTree x.graph.induced
              (terminalFinset x.graph x.terminals)
              (instanceEdgeCost x.graph x.edgeCosts) x.threshold E} →
          x.graph.induced.edgeFinset.powerset := fun E =>
        ⟨E.1, Finset.mem_powerset.2 fun e he => SimpleGraph.mem_edgeFinset.2
          (E.2.isMinimalSteinerTree.isSteinerTree.subset_edgeSet he)⟩
      have hinj : Function.Injective g := fun a b h =>
        Subtype.ext (congrArg (Subtype.val : x.graph.induced.edgeFinset.powerset → _) h)
      have hcard := Nat.card_le_card_of_injective g hinj
      rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe,
        Finset.card_powerset, ← Nat.card_eq_fintype_card] at hcard
    have hed : x.graph.induced.edgeFinset.card ≤ x.graph.edges.length := by
      convert card_edgeFinset_induced_le x.graph
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (hed.trans hlen)
    have hlt : 2 ^ (encCostConstrainedSteinerCountInstance x).length <
        2 ^ ((encCostConstrainedSteinerCountInstance x).length + 1) :=
      Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact lt_of_le_of_lt (hle.trans hpow) hlt
  · exact Nat.two_pow_pos _

/-- **Theorem 1 (`main.tex:462-471`)**: Counting minimal Steiner trees is `#P`-hard under
polynomial-time counting Turing reductions (`CountingTuringHard`). -/
theorem minimalSteinerTree_countingTuringHard :
    CountingTuringHard encSteinerCountInstance SharpMinimalSteinerTree :=
  fun _ encA f hf =>
    (minimalSteinerTree_sharpPMetricHard encA f hf).polyTimeOracleProgram
      sharpMinimalSteinerTree_lt_two_pow

/-- **Theorem 1 (`main.tex:462-471`)**: Counting cost-constrained minimal Steiner trees is
`#P`-hard under polynomial-time counting Turing reductions (`CountingTuringHard`). -/
theorem costConstrainedMinimalSteinerTree_countingTuringHard :
    CountingTuringHard encCostConstrainedSteinerCountInstance
      SharpCostConstrainedMinimalSteinerTree :=
  fun _ encA f hf =>
    (costConstrainedMinimalSteinerTree_sharpPMetricHard encA f hf).polyTimeOracleProgram
      sharpCostConstrained_lt_two_pow

end Papers.arxiv_2104_06696

end
