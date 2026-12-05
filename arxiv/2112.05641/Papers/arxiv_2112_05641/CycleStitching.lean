module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Bridged Hamiltonian
   Cycles in Sub-critical Random Geometric Graphs", arXiv:2112.05641,
   https://arxiv.org/abs/2112.05641. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_05641.BoxCrossingDuality

/-!
# Deterministic Cycle Stitching for Bridged Hamiltonian Cycles

This module formalizes the deterministic cycle-merging and sparse-cell splicing construction from
Section 4 ("Constructing the Hamiltonian cycle") of Ganesan (`arXiv:2112.05641`).

Given an $N \times N$ square-cell partition of $[-1/2, 1/2]^2$ with cell side $1/N$ satisfying
$\sqrt{2}/N < r$, and a nonempty $8$-connected backbone of dense cells (each containing at least
$L \ge 9$ nodes) such that every nonempty cell outside the backbone is $8$-adjacent to some cell
in the backbone, `exists_bridgedHamiltonianCycle_of_backbone` constructs a Hamiltonian cycle on
`Fin n` with every edge shorter than $2r$ and bridge fraction (edges of length $\ge r$) at most
$16 / (L - 8)$.
-/

public section

namespace Papers.arxiv_2112_05641

open Combinatorics.Grid SimpleGraph ProbabilityTheory

section CyclicLists

private def chainEdges {α : Type*} : List α → List (α × α)
  | x :: y :: xs => (x, y) :: chainEdges (y :: xs)
  | _ => []

private theorem chainEdges_length {α : Type*} (x : α) (xs : List α) :
    (chainEdges (x :: xs)).length = xs.length := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp [chainEdges, ih y]

private theorem chainEdges_append {α : Type*} (l₁ l₂ : List α) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    chainEdges (l₁ ++ l₂) = chainEdges l₁ ++ [(l₁.getLast h₁, l₂.head h₂)] ++ chainEdges l₂ := by
  match l₁, l₂ with
  | [x], y :: ys => simp [chainEdges]
  | x :: y :: xs, l₂ =>
    have hne : y :: xs ≠ [] := List.cons_ne_nil y xs
    have ih := chainEdges_append (y :: xs) l₂ hne h₂
    simp only [List.cons_append, chainEdges, List.getLast_cons hne]
    rw [← List.cons_append, ih]

private theorem mem_chainEdges_mem {α : Type*} {l : List α} {a b : α}
    (h : (a, b) ∈ chainEdges l) : a ∈ l ∧ b ∈ l := by
  match l with
  | [] => simp [chainEdges] at h
  | [_] => simp [chainEdges] at h
  | x :: y :: xs =>
    simp only [chainEdges, List.mem_cons] at h
    rcases h with h | h
    · cases h; exact ⟨by simp, by simp⟩
    · have ih := mem_chainEdges_mem h
      exact ⟨List.mem_cons_of_mem x ih.1, List.mem_cons_of_mem x ih.2⟩

private theorem edges_ofSupport {V : Type*} {G : SimpleGraph V} :
    ∀ (l : List V) (hne : l ≠ []) (hchain : l.IsChain G.Adj),
      (Walk.ofSupport l hne hchain).edges = (chainEdges l).map (fun e ↦ s(e.1, e.2))
  | [_], _, _ => by simp [Walk.ofSupport, chainEdges]
  | u :: v :: xs, _, hchain => by
    have h1 := congrArg Walk.edges (Walk.ofSupport_cons_cons hchain)
    have h2 := Walk.edges_cons hchain.rel
      (Walk.ofSupport (v :: xs) (List.cons_ne_nil v xs) hchain.of_cons)
    have ih := edges_ofSupport (v :: xs) (List.cons_ne_nil v xs) hchain.of_cons
    exact (h1.trans h2).trans (by
      dsimp only [chainEdges, List.map_cons]
      exact congrArg (s(u, v) :: ·) ih)

private def cycEdges {α : Type*} : List α → List (α × α)
  | [] => []
  | x :: xs => chainEdges (x :: xs ++ [x])

private theorem cycEdges_length {α : Type*} (l : List α) :
    (cycEdges l).length = l.length := by
  cases l with
  | nil => rfl
  | cons x xs =>
    simp only [cycEdges]
    change (chainEdges (x :: (xs ++ [x]))).length = xs.length + 1
    rw [chainEdges_length]
    simp

private theorem cycEdges_rotate_one {α : Type*} (l : List α) :
    cycEdges (l.rotate 1) = (cycEdges l).rotate 1 := by
  match l with
  | [] => rfl
  | [x] => simp [cycEdges, chainEdges]
  | x :: y :: ys =>
    have hrot : (x :: y :: ys).rotate 1 = (y :: ys) ++ [x] := by simp [List.rotate_cons_succ]
    rw [hrot]
    have h1 : cycEdges (x :: y :: ys) = (x, y) :: chainEdges (y :: ys ++ [x]) := rfl
    have h2 : cycEdges ((y :: ys) ++ [x]) = chainEdges ((y :: ys ++ [x]) ++ [y]) := by
      simp [cycEdges]
    rw [h1, h2, chainEdges_append (y :: ys ++ [x]) [y] (by simp) (by simp)]
    simp [chainEdges, List.rotate_cons_succ]

private theorem cycEdges_rotate {α : Type*} (l : List α) (k : ℕ) :
    cycEdges (l.rotate k) = (cycEdges l).rotate k := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    rw [← List.rotate_rotate, cycEdges_rotate_one, ih, List.rotate_rotate]

private theorem exists_rotate_of_mem_cycEdges {α : Type*} {l : List α} (hl : 2 ≤ l.length)
    {e : α × α} (he : e ∈ cycEdges l) :
    ∃ (l' rest : List α),
      l'.Perm l ∧ (cycEdges l').Perm (cycEdges l) ∧
        l' = e.1 :: e.2 :: rest ∧
        cycEdges l' = e :: chainEdges (e.2 :: rest ++ [e.1]) := by
  obtain ⟨k, hk, hek⟩ := List.mem_iff_getElem.mp he
  let l' := l.rotate k
  have hperm : l'.Perm l := List.rotate_perm l k
  have hlen : 2 ≤ l'.length := by simpa [l'] using hl
  match hl' : l' with
  | [] => simp at hlen
  | [_] => simp at hlen
  | a :: b :: rest =>
    have hrot : cycEdges l' = (cycEdges l).rotate k := cycEdges_rotate l k
    have hcperm : (cycEdges l').Perm (cycEdges l) := by
      rw [hrot]; exact List.rotate_perm (cycEdges l) k
    have h0 : (cycEdges l')[0]'(by rw [cycEdges_length, hl']; omega) = (a, b) := by
      simp [hl', cycEdges, chainEdges]
    have hlen_pos : 0 < ((cycEdges l).rotate k).length := by
      rw [List.length_rotate]; exact Nat.zero_lt_of_lt hk
    have h0' : ((cycEdges l).rotate k)[0]'hlen_pos = e := by
      rw [List.getElem_rotate]
      have hk_len : k < (cycEdges l).length := hk
      simpa [Nat.zero_add, Nat.mod_eq_of_lt hk_len] using hek
    have hab : (a, b) = e := by
      calc (a, b) = (cycEdges l')[0]'(by rw [cycEdges_length, hl']; omega) := h0.symm
        _ = ((cycEdges l).rotate k)[0]'hlen_pos := by congr 1
        _ = e := h0'
    cases hab
    exact ⟨a :: b :: rest, rest, hl' ▸ hperm, hl' ▸ hcperm, rfl, rfl⟩

private theorem ne_of_mem_cycEdges {α : Type*} {l : List α} (hl : 2 ≤ l.length)
    (hnodup : l.Nodup) {e : α × α} (he : e ∈ cycEdges l) : e.1 ≠ e.2 := by
  obtain ⟨l', rest, hperm, _, rfl, _⟩ := exists_rotate_of_mem_cycEdges hl he
  have hn : (e.1 :: e.2 :: rest).Nodup := hperm.nodup_iff.mpr hnodup
  exact fun h ↦ (List.nodup_cons.mp hn).1 (h ▸ List.mem_cons_self)

private theorem cycEdges_splice {α : Type*} (u v : α) (rest ins : List α) (hins : ins ≠ []) :
    cycEdges (u :: (ins ++ v :: rest)) =
      [(u, ins.head hins)] ++ chainEdges ins ++ [(ins.getLast hins, v)] ++
        chainEdges (v :: rest ++ [u]) := by
  have hne₁ : u :: ins ≠ [] := List.cons_ne_nil u ins
  have hne₂ : v :: rest ++ [u] ≠ [] := by simp
  have hsplit : (u :: (ins ++ v :: rest)) ++ [u] = (u :: ins) ++ (v :: rest ++ [u]) := by
    simp [List.append_assoc]
  change chainEdges ((u :: (ins ++ v :: rest)) ++ [u]) = _
  rw [hsplit, chainEdges_append (u :: ins) (v :: rest ++ [u]) hne₁ hne₂]
  have hlast : (u :: ins).getLast hne₁ = ins.getLast hins := by simp [List.getLast_cons hins]
  have h1 : chainEdges (u :: ins) = [(u, ins.head hins)] ++ chainEdges ins := by
    cases ins with
    | nil => exact absurd rfl hins
    | cons z zs => simp [chainEdges]
  rw [hlast, h1]
  simp [List.append_assoc]

end CyclicLists

section SpliceSchedule

private def PrefixReady {N : ℕ} (S : Finset (Fin N × Fin N)) :
    List ((Fin N × Fin N) × (Fin N × Fin N)) → Prop
  | [] => True
  | (w, u) :: rest => w ∈ S ∧ u ∉ S ∧ PrefixReady (insert u S) rest

private theorem prefixReady_append {N : ℕ} (S : Finset (Fin N × Fin N))
    (l₁ l₂ : List ((Fin N × Fin N) × (Fin N × Fin N)))
    (h₁ : PrefixReady S l₁)
    (h₂ : PrefixReady (S ∪ (l₁.map Prod.snd).toFinset) l₂) :
    PrefixReady S (l₁ ++ l₂) := by
  induction l₁ generalizing S with
  | nil => simpa using h₂
  | cons p ps ih =>
    rcases p with ⟨w, u⟩
    rcases h₁ with ⟨hw, hu, hps⟩
    refine ⟨hw, hu, ih (insert u S) hps ?_⟩
    have hset : insert u S ∪ (ps.map Prod.snd).toFinset =
        S ∪ (((w, u) :: ps).map Prod.snd).toFinset := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.map_cons,
        List.mem_cons]
      tauto
    rw [hset]
    exact h₂

private theorem exists_adj_sdiff_of_preconnected {N : ℕ}
    {backbone S : Finset (Fin N × Fin N)}
    (hconn : ((cellMooreGraph N).induce (backbone : Set (Fin N × Fin N))).Preconnected)
    {w₀ v : Fin N × Fin N} (hw₀ : w₀ ∈ S) (hS : S ⊆ backbone) (hv : v ∈ backbone \ S) :
    ∃ w ∈ S, ∃ u ∈ backbone \ S, (cellMooreGraph N).Adj w u := by
  rw [Finset.mem_sdiff] at hv
  obtain ⟨p⟩ := hconn ⟨w₀, hS hw₀⟩ ⟨v, hv.1⟩
  have hwalk : ∀ {a b : ↥(backbone : Set (Fin N × Fin N))}
      (q : ((cellMooreGraph N).induce (backbone : Set (Fin N × Fin N))).Walk a b),
      a.1 ∈ S → b.1 ∉ S →
      ∃ w ∈ S, ∃ u ∈ backbone \ S, (cellMooreGraph N).Adj w u := by
    intro a b q
    induction q with
    | nil => intro ha hb; exact absurd ha hb
    | @cons a y b hadj q' ih =>
      intro ha hb
      by_cases hy : y.1 ∈ S
      · exact ih hy hb
      · exact ⟨a.1, ha, y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩, hadj⟩
  exact hwalk p hw₀ hv.2

private theorem exists_denseSplices {N : ℕ} {backbone : Finset (Fin N × Fin N)}
    (hconn : ((cellMooreGraph N).induce (backbone : Set (Fin N × Fin N))).Preconnected)
    {w₀ : Fin N × Fin N} :
    ∀ k : ℕ, ∀ S : Finset (Fin N × Fin N), ∀ l : List ((Fin N × Fin N) × (Fin N × Fin N)),
      (backbone \ S).card = k →
      w₀ ∈ S → S ⊆ backbone →
      (l.map Prod.snd).Nodup →
      w₀ ∉ l.map Prod.snd →
      S = insert w₀ (l.map Prod.snd).toFinset →
      PrefixReady {w₀} l →
      (∀ p ∈ l, p.1 ∈ backbone ∧ p.2 ∈ backbone ∧ (cellMooreGraph N).Adj p.1 p.2) →
      ∃ ds : List ((Fin N × Fin N) × (Fin N × Fin N)),
        (ds.map Prod.snd).Nodup ∧
        w₀ ∉ ds.map Prod.snd ∧
        backbone = insert w₀ (ds.map Prod.snd).toFinset ∧
        PrefixReady {w₀} ds ∧
        (∀ p ∈ ds, p.1 ∈ backbone ∧ p.2 ∈ backbone ∧ (cellMooreGraph N).Adj p.1 p.2) := by
  intro k
  induction k with
  | zero =>
    intro S l hcard _ hS hnodup hw₀_l hSeq hready hspec
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hcard
    exact ⟨l, hnodup, hw₀_l, Finset.Subset.antisymm hcard hS ▸ hSeq, hready, hspec⟩
  | succ k ih =>
    intro S l hcard hw₀S hS hnodup hw₀_l hSeq hready hspec
    have hne : (backbone \ S).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hv⟩ := hne
    obtain ⟨w, hwS, u, hu_sdiff, hadj⟩ :=
      exists_adj_sdiff_of_preconnected hconn hw₀S hS hv
    have hu_mem : u ∈ backbone := (Finset.mem_sdiff.mp hu_sdiff).1
    have hu_nS : u ∉ S := (Finset.mem_sdiff.mp hu_sdiff).2
    have hcard' : (backbone \ insert u S).card = k := by
      have heq : backbone \ insert u S = (backbone \ S).erase u := by
        ext x; simp [Finset.mem_sdiff, Finset.mem_erase, and_left_comm]
      rw [heq, Finset.card_erase_of_mem hu_sdiff, hcard]
      omega
    have hnodup' : ((l ++ [(w, u)]).map Prod.snd).Nodup := by
      rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨hnodup, List.nodup_singleton u, fun x hx y hy ↦ ?_⟩
      simp only [List.mem_singleton] at hy
      rintro rfl
      rw [hy] at hx
      exact hu_nS (hSeq ▸ Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx))
    have hw₀_l' : w₀ ∉ (l ++ [(w, u)]).map Prod.snd := by
      simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton]
      rintro (h | h)
      · exact hw₀_l h
      · exact hu_nS (h ▸ hw₀S)
    have hSeq' : insert u S = insert w₀ ((l ++ [(w, u)]).map Prod.snd).toFinset := by
      rw [hSeq, List.map_append, List.map_singleton, List.toFinset_append, List.toFinset_cons,
        List.toFinset_nil, insert_empty_eq]
      ext x
      simp [Finset.mem_insert, or_left_comm]
    have hready' : PrefixReady {w₀} (l ++ [(w, u)]) := by
      refine prefixReady_append {w₀} l [(w, u)] hready ?_
      have hsub : ({w₀} ∪ (l.map Prod.snd).toFinset) = S := by
        rw [hSeq, Finset.insert_eq]
      rw [hsub]
      exact ⟨hwS, hu_nS, trivial⟩
    have hspec' : ∀ p ∈ l ++ [(w, u)],
        p.1 ∈ backbone ∧ p.2 ∈ backbone ∧ (cellMooreGraph N).Adj p.1 p.2 := by
      intro p hp
      rw [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact hspec p hp
      · exact ⟨hS hwS, hu_mem, hadj⟩
    exact ih (insert u S) (l ++ [(w, u)]) hcard' (Finset.mem_insert_of_mem hw₀S)
      (Finset.insert_subset hu_mem hS) hnodup' hw₀_l' hSeq' hready' hspec'

private theorem card_filter_fst_le_eight {N : ℕ}
    (L : List ((Fin N × Fin N) × (Fin N × Fin N)))
    (hnodup : (L.map Prod.snd).Nodup)
    (hadj : ∀ p ∈ L, (cellMooreGraph N).Adj p.1 p.2)
    (W : Fin N × Fin N) :
    (L.filter (fun p ↦ p.1 = W)).length ≤ 8 := by
  let children := (L.filter (fun p ↦ p.1 = W)).map Prod.snd
  have hsub : children.Sublist (L.map Prod.snd) := (List.filter_sublist).map Prod.snd
  have hcnodup : children.Nodup := hnodup.sublist hsub
  have hm_nodup : (children.map (gridCoord N)).Nodup := hcnodup.map (gridCoord_injective N)
  have hm_sub :
      (children.map (gridCoord N)).toFinset ⊆ mooreLatticeNeighbors (gridCoord N W) := by
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨U, hU, rfl⟩ := hx
    simp only [children, List.mem_map, List.mem_filter, decide_eq_true_eq] at hU
    obtain ⟨p, ⟨hpL, rfl⟩, rfl⟩ := hU
    rw [mem_mooreLatticeNeighbors, ← cellMooreGraph_adj_iff_mooreLatticeGraph]
    exact hadj p hpL
  calc (L.filter (fun p ↦ p.1 = W)).length
      = children.length := by simp [children]
    _ = (children.map (gridCoord N)).length := by simp
    _ = (children.map (gridCoord N)).toFinset.card :=
        (List.toFinset_card_of_nodup hm_nodup).symm
    _ ≤ (mooreLatticeNeighbors (gridCoord N W)).card := Finset.card_le_card hm_sub
    _ = 8 := by rw [card_mooreLatticeNeighbors]; norm_num

private theorem length_eq_sum_filter_mem {α β : Type*} [DecidableEq β]
    (l : List α) (f : α → β) (S : Finset β) (hl : ∀ x ∈ l, f x ∈ S) :
    l.length = ∑ y ∈ S, (l.filter (fun x ↦ f x = y)).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hxS : f x ∈ S := hl x List.mem_cons_self
    have hxs : ∀ z ∈ xs, f z ∈ S := fun z hz ↦ hl z (List.mem_cons_of_mem x hz)
    rw [List.length_cons, ih hxs]
    have hstep : ∀ y ∈ S,
        ((x :: xs).filter (fun z ↦ f z = y)).length =
          (xs.filter (fun z ↦ f z = y)).length + (if f x = y then 1 else 0) := by
      intro y _
      by_cases hxy : f x = y <;> simp [hxy]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    simp [hxS]

private theorem exists_allSplices {n N L : ℕ} (hL : 0 < L)
    {ω : Fin n → EuclideanSpace ℝ (Fin 2)}
    (backbone : Finset (Fin N × Fin N)) (hback_ne : backbone.Nonempty)
    (hback_conn : ((cellMooreGraph N).induce (backbone : Set (Fin N × Fin N))).Preconnected)
    (hback_dense : ∀ W ∈ backbone, L ≤ cellNodeCount ω W)
    (hsparse_adj : ∀ Z : Fin N × Fin N, Z ∉ backbone → 0 < cellNodeCount ω Z →
      ∃ W ∈ backbone, (cellMooreGraph N).Adj W Z) :
    ∃ (w₀ : Fin N × Fin N) (allSplices : List ((Fin N × Fin N) × (Fin N × Fin N))),
      w₀ ∈ backbone ∧
      PrefixReady {w₀} allSplices ∧
      (allSplices.map Prod.snd).Nodup ∧
      w₀ ∉ allSplices.map Prod.snd ∧
      (∀ p ∈ allSplices, p.1 ∈ backbone ∧ (cellMooreGraph N).Adj p.1 p.2 ∧
        (p.2 ∈ backbone → L ≤ cellNodeCount ω p.2) ∧ 0 < cellNodeCount ω p.2) ∧
      (∀ W ∈ backbone, (allSplices.filter (fun p ↦ p.1 = W)).length ≤ 8) ∧
      (∀ Z : Fin N × Fin N, Z ∈ backbone ∨ 0 < cellNodeCount ω Z →
        Z = w₀ ∨ Z ∈ allSplices.map Prod.snd) := by
  obtain ⟨w₀, hw₀⟩ := hback_ne
  obtain ⟨ds, hds_nodup, hw₀_ds, hds_eq, hds_ready, hds_spec⟩ :=
    exists_denseSplices hback_conn (backbone \ {w₀}).card {w₀} [] rfl
      (Finset.mem_singleton_self w₀) (Finset.singleton_subset_iff.mpr hw₀)
      List.nodup_nil (by simp) (by simp) trivial (by simp)
  classical
  let sparseCells :=
    Finset.univ.filter (fun Z : Fin N × Fin N ↦ Z ∉ backbone ∧ 0 < cellNodeCount ω Z)
  let sparseOrder := sparseCells.toList
  have hsp_nodup : sparseOrder.Nodup := Finset.nodup_toList sparseCells
  have hsp_mem : ∀ Z ∈ sparseOrder, Z ∉ backbone ∧ 0 < cellNodeCount ω Z := by
    intro Z hZ; rw [Finset.mem_toList, Finset.mem_filter] at hZ; exact hZ.2
  let parentFn : Fin N × Fin N → Fin N × Fin N := fun Z ↦
    if h : Z ∉ backbone ∧ 0 < cellNodeCount ω Z then (hsparse_adj Z h.1 h.2).choose else w₀
  let ss := sparseOrder.map (fun Z ↦ (parentFn Z, Z))
  have hss_snd : ss.map Prod.snd = sparseOrder := by simp [ss, Function.comp_def]
  have hss_ready : ∀ (S : Finset (Fin N × Fin N)) (l : List (Fin N × Fin N)),
      backbone ⊆ S → l.Nodup → (∀ Z ∈ l, Z ∉ S) →
      PrefixReady S (l.map (fun Z ↦ (parentFn Z, Z))) := by
    intro S l hBS hl_nodup hl_nS
    induction l generalizing S with
    | nil => trivial
    | cons Z zs ih =>
      simp only [List.map_cons]
      have hp_mem : parentFn Z ∈ backbone := by
        dsimp only [parentFn]
        split_ifs with hc
        · exact (hsparse_adj Z hc.1 hc.2).choose_spec.1
        · exact hw₀
      refine ⟨hBS hp_mem, hl_nS Z List.mem_cons_self, ih (insert Z S)
        (Finset.Subset.trans hBS (Finset.subset_insert _ _))
        (List.nodup_cons.mp hl_nodup).2 fun x hx hx' ↦ ?_⟩
      rcases Finset.mem_insert.mp hx' with rfl | hx'
      · exact (List.nodup_cons.mp hl_nodup).1 hx
      · exact hl_nS x (List.mem_cons_of_mem Z hx) hx'
  let allSplices := ds ++ ss
  have hall_snd : allSplices.map Prod.snd = ds.map Prod.snd ++ sparseOrder := by
    simp [allSplices, hss_snd]
  have hall_nodup : (allSplices.map Prod.snd).Nodup := by
    rw [hall_snd, List.nodup_append]
    refine ⟨hds_nodup, hsp_nodup, fun a ha b hb hab ↦ ?_⟩
    subst hab
    exact (hsp_mem a hb).1 (hds_eq ▸ Finset.mem_insert_of_mem (List.mem_toFinset.mpr ha))
  have hw₀_all : w₀ ∉ allSplices.map Prod.snd := by
    rw [hall_snd, List.mem_append]
    rintro (h | h); exacts [hw₀_ds h, (hsp_mem w₀ h).1 hw₀]
  have hall_ready : PrefixReady {w₀} allSplices := by
    refine prefixReady_append {w₀} ds ss hds_ready ?_
    rw [show ({w₀} ∪ (ds.map Prod.snd).toFinset) = backbone by rw [hds_eq, Finset.insert_eq]]
    exact hss_ready backbone sparseOrder Finset.Subset.rfl hsp_nodup fun Z hZ ↦ (hsp_mem Z hZ).1
  have hall_spec : ∀ p ∈ allSplices, p.1 ∈ backbone ∧ (cellMooreGraph N).Adj p.1 p.2 ∧
      (p.2 ∈ backbone → L ≤ cellNodeCount ω p.2) ∧ 0 < cellNodeCount ω p.2 := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨h1, h2, h3⟩ := hds_spec p hp
      have hdense := hback_dense p.2 h2
      exact ⟨h1, h3, fun _ ↦ hdense, lt_of_lt_of_le hL hdense⟩
    · simp only [ss, List.mem_map] at hp
      obtain ⟨Z, hZ, rfl⟩ := hp
      have hc := hsp_mem Z hZ
      have hch := (hsparse_adj Z hc.1 hc.2).choose_spec
      have hpar : parentFn Z = (hsparse_adj Z hc.1 hc.2).choose := by
        dsimp only [parentFn]; split_ifs; rfl
      rw [hpar]
      exact ⟨hch.1, hch.2, fun hZB ↦ absurd hZB hc.1, hc.2⟩
  have hback_cov : ∀ Z ∈ backbone, Z = w₀ ∨ Z ∈ allSplices.map Prod.snd := by
    intro Z hZ
    rw [hds_eq, Finset.mem_insert] at hZ
    rcases hZ with rfl | hZ
    · exact Or.inl rfl
    · exact Or.inr (hall_snd ▸ List.mem_append_left _ (List.mem_toFinset.mp hZ))
  refine ⟨w₀, allSplices, hw₀, hall_ready, hall_nodup, hw₀_all, hall_spec, ?_, ?_⟩
  · exact fun W _ ↦
      card_filter_fst_le_eight allSplices hall_nodup (fun p hp ↦ (hall_spec p hp).2.1) W
  · intro Z hZ
    rcases hZ with hZ | hZ
    · exact hback_cov Z hZ
    · by_cases hZB : Z ∈ backbone
      · exact hback_cov Z hZB
      · refine Or.inr (hall_snd ▸ List.mem_append_right _ ?_)
        rw [Finset.mem_toList, Finset.mem_filter]
        exact ⟨Finset.mem_univ Z, hZB, hZ⟩

end SpliceSchedule

section CellPartitionAndStitching

private noncomputable def cellOf {n N : ℕ} (hN : 0 < N)
    {ω : Fin n → EuclideanSpace ℝ (Fin 2)} (hmem : ∀ i, ω i ∈ centeredUnitSquare)
    (i : Fin n) : Fin N × Fin N :=
  (Set.mem_iUnion.mp ((iUnion_squareCell hN).symm ▸ hmem i)).choose

private theorem mem_squareCell_cellOf {n N : ℕ} (hN : 0 < N)
    {ω : Fin n → EuclideanSpace ℝ (Fin 2)} (hmem : ∀ i, ω i ∈ centeredUnitSquare)
    (i : Fin n) : ω i ∈ squareCell N (cellOf hN hmem i) :=
  (Set.mem_iUnion.mp ((iUnion_squareCell hN).symm ▸ hmem i)).choose_spec

private theorem cellOf_eq_iff {n N : ℕ} (hN : 0 < N)
    {ω : Fin n → EuclideanSpace ℝ (Fin 2)} (hmem : ∀ i, ω i ∈ centeredUnitSquare)
    (i : Fin n) (W : Fin N × Fin N) :
    cellOf hN hmem i = W ↔ ω i ∈ squareCell N W := by
  constructor
  · rintro rfl; exact mem_squareCell_cellOf hN hmem i
  · intro hW
    by_contra hne
    exact Set.disjoint_left.mp (pairwiseDisjoint_squareCell N hne)
      (mem_squareCell_cellOf hN hmem i) hW

private noncomputable def cellNodes {n N : ℕ} (ω : Fin n → EuclideanSpace ℝ (Fin 2))
    (W : Fin N × Fin N) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i : Fin n ↦ ω i ∈ squareCell N W)

private theorem mem_cellNodes_iff {n N : ℕ} (ω : Fin n → EuclideanSpace ℝ (Fin 2))
    (W : Fin N × Fin N) (i : Fin n) :
    i ∈ cellNodes ω W ↔ ω i ∈ squareCell N W := by
  classical
  simp [cellNodes]

private theorem card_cellNodes {n N : ℕ} (ω : Fin n → EuclideanSpace ℝ (Fin 2))
    (W : Fin N × Fin N) :
    (cellNodes ω W).card = cellNodeCount ω W := by
  classical
  rw [cellNodeCount_eq_card_filter]
  rfl

private theorem disjoint_cellNodes {n N : ℕ} (ω : Fin n → EuclideanSpace ℝ (Fin 2))
    {W₁ W₂ : Fin N × Fin N} (h : W₁ ≠ W₂) :
    Disjoint (cellNodes ω W₁) (cellNodes ω W₂) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  rw [mem_cellNodes_iff] at h1 h2
  exact Set.disjoint_left.mp (pairwiseDisjoint_squareCell N h) h1 h2

private theorem dist_lt_of_mem_cellNodes {n N : ℕ} {r : ℝ}
    (hr_grid : Real.sqrt 2 * (1 / (N : ℝ)) < r)
    {ω : Fin n → EuclideanSpace ℝ (Fin 2)} {W : Fin N × Fin N} {x y : Fin n}
    (hx : x ∈ cellNodes ω W) (hy : y ∈ cellNodes ω W) :
    dist (ω x) (ω y) < r := by
  rw [mem_cellNodes_iff] at hx hy
  exact lt_of_le_of_lt (dist_le_of_mem_squareCell hx hy) hr_grid

private theorem dist_lt_two_mul_of_adj_cellNodes {n N : ℕ} {r : ℝ}
    (hr_grid : Real.sqrt 2 * (1 / (N : ℝ)) < r)
    {ω : Fin n → EuclideanSpace ℝ (Fin 2)} {W U : Fin N × Fin N}
    (hadj : (cellMooreGraph N).Adj W U) {x y : Fin n}
    (hx : x ∈ cellNodes ω W) (hy : y ∈ cellNodes ω U) :
    dist (ω x) (ω y) < 2 * r := by
  rw [mem_cellNodes_iff] at hx hy
  rw [cellMooreGraph_adj_iff_abs] at hadj
  have h1 := dist_le_of_adj_squareCell hadj.2 hx hy
  linarith

private structure StitchInv {n N : ℕ} (hN : 0 < N)
    {ω : Fin n → EuclideanSpace ℝ (Fin 2)} (hmem : ∀ i, ω i ∈ centeredUnitSquare)
    (r : ℝ) (totalSplices : ℕ)
    (merged : Finset (Fin N × Fin N))
    (rem : List ((Fin N × Fin N) × (Fin N × Fin N)))
    (cyc : List (Fin n)) : Prop where
  nodup : cyc.Nodup
  two_le_length : 2 ≤ cyc.length
  toFinset_eq : cyc.toFinset = merged.biUnion (cellNodes ω)
  dist_bound : ∀ e ∈ cycEdges cyc,
    dist (ω e.1) (ω e.2) < 2 * r ∧
      (cellOf hN hmem e.1 = cellOf hN hmem e.2 → dist (ω e.1) (ω e.2) < r)
  edge_budget : ∀ W ∈ merged,
    (rem.filter (fun p ↦ p.1 = W)).length ≤
      (cycEdges cyc).countP (fun e ↦ decide (e.1 ∈ cellNodes ω W ∧ e.2 ∈ cellNodes ω W))
  cross_bound :
    (cycEdges cyc).countP (fun e ↦ decide (cellOf hN hmem e.1 ≠ cellOf hN hmem e.2)) +
      2 * rem.length ≤ 2 * totalSplices

private theorem countP_chainEdges_cellNodes {n N : ℕ}
    {ω : Fin n → EuclideanSpace ℝ (Fin 2)} {U W : Fin N × Fin N}
    (l : List (Fin n)) (hl : ∀ x ∈ l, x ∈ cellNodes ω U) :
    (chainEdges l).countP (fun e ↦ decide (e.1 ∈ cellNodes ω W ∧ e.2 ∈ cellNodes ω W)) =
      if U = W then (chainEdges l).length else 0 := by
  split_ifs with hUW
  · subst hUW
    rw [List.countP_eq_length]
    intro e he
    have hm := mem_chainEdges_mem he
    simp [hl e.1 hm.1, hl e.2 hm.2]
  · rw [List.countP_eq_zero]
    intro e he hdec
    simp only [decide_eq_true_eq] at hdec
    have hm := mem_chainEdges_mem he
    exact Finset.disjoint_left.mp (disjoint_cellNodes ω hUW) (hl e.1 hm.1) hdec.1

private theorem countP_chainEdges_cross {n N : ℕ} (hN : 0 < N)
    {ω : Fin n → EuclideanSpace ℝ (Fin 2)} (hmem : ∀ i, ω i ∈ centeredUnitSquare)
    {U : Fin N × Fin N} (l : List (Fin n)) (hl : ∀ x ∈ l, x ∈ cellNodes ω U) :
    (chainEdges l).countP (fun e ↦ decide (cellOf hN hmem e.1 ≠ cellOf hN hmem e.2)) = 0 := by
  rw [List.countP_eq_zero]
  intro e he hdec
  simp only [decide_eq_true_eq] at hdec
  have hm := mem_chainEdges_mem he
  have h1 := (cellOf_eq_iff hN hmem e.1 U).mpr ((mem_cellNodes_iff ω U e.1).mp (hl e.1 hm.1))
  have h2 := (cellOf_eq_iff hN hmem e.2 U).mpr ((mem_cellNodes_iff ω U e.2).mp (hl e.2 hm.2))
  exact hdec (h1.trans h2.symm)

private theorem stitchInv_step {n N L : ℕ} (hN : 0 < N) (hL : 9 ≤ L)
    {r : ℝ} (hr_grid : Real.sqrt 2 * (1 / (N : ℝ)) < r)
    {ω : Fin n → EuclideanSpace ℝ (Fin 2)} (hmem : ∀ i, ω i ∈ centeredUnitSquare)
    (backbone : Finset (Fin N × Fin N)) (totalSplices : ℕ)
    {merged : Finset (Fin N × Fin N)} {w u : Fin N × Fin N}
    {rem : List ((Fin N × Fin N) × (Fin N × Fin N))} {cyc : List (Fin n)}
    (hw_merged : w ∈ merged) (hu_nmerged : u ∉ merged)
    (hadj : (cellMooreGraph N).Adj w u)
    (hu_dense : u ∈ backbone → L ≤ cellNodeCount ω u)
    (hu_pos : 0 < cellNodeCount ω u)
    (hrem_fst : ∀ p ∈ rem, p.1 ∈ backbone)
    (hdeg : ∀ W ∈ backbone, (rem.filter (fun q ↦ q.1 = W)).length ≤ 8)
    (hinv : StitchInv hN hmem r totalSplices merged ((w, u) :: rem) cyc) :
    ∃ new_cyc : List (Fin n),
      StitchInv hN hmem r totalSplices (insert u merged) rem new_cyc := by
  have hwu : w ≠ u := hadj.ne
  have hr_pos : 0 < r := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have h0 : 0 < Real.sqrt 2 * (1 / (N : ℝ)) := by positivity
    exact lt_trans h0 hr_grid
  have hcell : ∀ {x C}, x ∈ cellNodes ω C → cellOf hN hmem x = C := fun hx ↦
    (cellOf_eq_iff hN hmem _ _).mpr ((mem_cellNodes_iff ω _ _).mp hx)
  have hdisj : ∀ {V₁ V₂ : Fin N × Fin N} {x : Fin n},
      V₁ ≠ V₂ → x ∈ cellNodes ω V₁ → x ∉ cellNodes ω V₂ :=
    fun h hx ↦ Finset.disjoint_left.mp (disjoint_cellNodes ω h) hx
  let Pw : Fin n × Fin n → Bool := fun e ↦ decide (e.1 ∈ cellNodes ω w ∧ e.2 ∈ cellNodes ω w)
  have hbud := hinv.edge_budget w hw_merged
  have hfilt_cons :
      (((w, u) :: rem).filter (fun p ↦ p.1 = w)).length =
        1 + (rem.filter (fun p ↦ p.1 = w)).length := by
    simp only [List.filter_cons, decide_true, ↓reduceIte, List.length_cons]
    omega
  have hcnt_pos : 0 < (cycEdges cyc).countP Pw := by dsimp only [Pw]; omega
  obtain ⟨e, he_mem, he_Pw⟩ := List.countP_pos_iff.mp hcnt_pos
  have he_nodes : e.1 ∈ cellNodes ω w ∧ e.2 ∈ cellNodes ω w := by simpa [Pw] using he_Pw
  obtain ⟨cyc', rest, hcyc_perm, hce_perm, hcyc_eq, hce_eq⟩ :=
    exists_rotate_of_mem_cycEdges hinv.two_le_length he_mem
  let ins := (cellNodes ω u).toList
  have hins_nodup : ins.Nodup := Finset.nodup_toList (cellNodes ω u)
  have hins_mem : ∀ x, x ∈ ins ↔ x ∈ cellNodes ω u := fun _ ↦ Finset.mem_toList
  have hins_len : ins.length = cellNodeCount ω u := by
    rw [← card_cellNodes ω u, ← Finset.length_toList (cellNodes ω u)]
  have hins_ne : ins ≠ [] := by intro h0; rw [h0, List.length_nil] at hins_len; omega
  let a := ins.head hins_ne
  let b := ins.getLast hins_ne
  have ha_u : a ∈ cellNodes ω u := (hins_mem a).mp (List.head_mem hins_ne)
  have hb_u : b ∈ cellNodes ω u := (hins_mem b).mp (List.getLast_mem hins_ne)
  let new_cyc := e.1 :: (ins ++ e.2 :: rest)
  let cycTail := chainEdges (e.2 :: rest ++ [e.1])
  have hnew_ce : cycEdges new_cyc = [(e.1, a)] ++ chainEdges ins ++ [(b, e.2)] ++ cycTail :=
    cycEdges_splice e.1 e.2 rest ins hins_ne
  have hperm_ce_old : (cycEdges cyc).Perm (e :: cycTail) := hce_eq ▸ hce_perm.symm
  have hperm_ce_new :
      (cycEdges new_cyc).Perm ((e.1, a) :: (b, e.2) :: (chainEdges ins ++ cycTail)) := by
    rw [hnew_ce]
    simp only [List.append_assoc, List.singleton_append]
    exact List.Perm.cons (e.1, a) List.perm_middle
  have hperm_v : new_cyc.Perm (ins ++ cyc) :=
    (by simpa [new_cyc] using List.perm_middle.symm :
        new_cyc.Perm (ins ++ (e.1 :: e.2 :: rest))).trans
      (List.Perm.append_left ins (hcyc_eq ▸ hcyc_perm))
  refine ⟨new_cyc, ?_⟩
  refine
    { nodup := ?_
      two_le_length := ?_
      toFinset_eq := ?_
      dist_bound := ?_
      edge_budget := ?_
      cross_bound := ?_ }
  · rw [hperm_v.nodup_iff, List.nodup_append]
    refine ⟨hins_nodup, hinv.nodup, fun x hx_ins y hx_cyc hxy ↦ ?_⟩
    subst hxy
    have hx2 : x ∈ merged.biUnion (cellNodes ω) := hinv.toFinset_eq ▸ List.mem_toFinset.mpr hx_cyc
    obtain ⟨W, hW, hxW⟩ := Finset.mem_biUnion.mp hx2
    exact absurd hxW (hdisj (by rintro rfl; exact hu_nmerged hW) ((hins_mem x).mp hx_ins))
  · have hlen : new_cyc.length = ins.length + cyc.length := by
      simpa [List.length_append] using hperm_v.length_eq
    have := hinv.two_le_length
    omega
  · ext x
    simp only [List.mem_toFinset, hperm_v.mem_iff, List.mem_append, hins_mem, Finset.mem_biUnion,
      Finset.mem_insert]
    have hmem_cyc : x ∈ cyc ↔ ∃ W ∈ merged, x ∈ cellNodes ω W := by
      simpa [Finset.mem_biUnion] using congrArg (x ∈ ·) hinv.toFinset_eq
    rw [hmem_cyc]
    constructor
    · rintro (hu | ⟨W, hW, hxW⟩); exacts [⟨u, Or.inl rfl, hu⟩, ⟨W, Or.inr hW, hxW⟩]
    · rintro ⟨W, rfl | hW, hxW⟩; exacts [Or.inl hxW, Or.inr ⟨W, hW, hxW⟩]
  · intro f hf
    rw [hperm_ce_new.mem_iff] at hf
    simp only [List.mem_cons, List.mem_append] at hf
    rcases hf with rfl | rfl | hf | hf
    · refine ⟨dist_lt_two_mul_of_adj_cellNodes hr_grid hadj he_nodes.1 ha_u, fun hc ↦ ?_⟩
      exact absurd ((hcell he_nodes.1).symm.trans (hc.trans (hcell ha_u))) hwu
    · refine ⟨dist_lt_two_mul_of_adj_cellNodes hr_grid hadj.symm hb_u he_nodes.2, fun hc ↦ ?_⟩
      exact absurd ((hcell hb_u).symm.trans (hc.trans (hcell he_nodes.2))) hwu.symm
    · have hm := mem_chainEdges_mem hf
      have hd := dist_lt_of_mem_cellNodes hr_grid ((hins_mem f.1).mp hm.1) ((hins_mem f.2).mp hm.2)
      exact ⟨by linarith, fun _ ↦ hd⟩
    · exact hinv.dist_bound f (hperm_ce_old.mem_iff.mpr (List.mem_cons_of_mem e hf))
  · intro W hW
    let P : Fin N × Fin N → Fin n × Fin n → Bool :=
      fun V x ↦ decide (x.1 ∈ cellNodes ω V ∧ x.2 ∈ cellNodes ω V)
    have hnew_cnt : (cycEdges new_cyc).countP (P W) =
        (if P W (e.1, a) then 1 else 0) + (if P W (b, e.2) then 1 else 0) +
          (chainEdges ins).countP (P W) + cycTail.countP (P W) := by
      rw [hperm_ce_new.countP_eq, List.countP_cons, List.countP_cons, List.countP_append]; omega
    have hold_cnt : (cycEdges cyc).countP (P W) =
        (if P W e then 1 else 0) + cycTail.countP (P W) := by
      rw [hperm_ce_old.countP_eq, List.countP_cons]; omega
    have hins_cnt := countP_chainEdges_cellNodes (W := W) ins (fun x hx ↦ (hins_mem x).mp hx)
    rcases Finset.mem_insert.mp hW with hWu | hW
    · rw [hWu] at hnew_cnt hins_cnt
      have he1_false : P u (e.1, a) = false := by simp [P, hdisj hwu he_nodes.1]
      have he2_false : P u (b, e.2) = false := by simp [P, hdisj hwu he_nodes.2]
      simp only [↓reduceIte] at hins_cnt
      have hlen_ins : (chainEdges ins).length = cellNodeCount ω u - 1 := by
        cases hins' : ins with
        | nil => exact absurd hins' hins_ne
        | cons x xs =>
          rw [chainEdges_length]
          have : xs.length + 1 = cellNodeCount ω u := by simpa [hins'] using hins_len
          omega
      have hge : cellNodeCount ω u - 1 ≤ (cycEdges new_cyc).countP (P u) := by
        rw [hnew_cnt, he1_false, he2_false]
        dsimp only [P] at hins_cnt ⊢
        rw [hins_cnt, hlen_ins]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      rw [hWu]
      by_cases huB : u ∈ backbone
      · have hL9 : 8 ≤ cellNodeCount ω u - 1 := by have := hu_dense huB; omega
        exact le_trans (hdeg u huB) (le_trans hL9 hge)
      · have hfilt_zero : (rem.filter (fun p ↦ p.1 = u)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro p hp hp1
          simp only [decide_eq_true_eq] at hp1
          exact huB (hp1 ▸ hrem_fst p hp)
        rw [hfilt_zero]; exact Nat.zero_le _
    · have huW : u ≠ W := fun h ↦ hu_nmerged (h ▸ hW)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huW)] at hins_cnt
      by_cases hWw : W = w
      · rw [hWw] at hnew_cnt hold_cnt hins_cnt
        have hPe : P w e = true := by simp [P, he_nodes.1, he_nodes.2]
        have hP1 : P w (e.1, a) = false := by simp [P, hdisj hwu.symm ha_u]
        have hP2 : P w (b, e.2) = false := by simp [P, hdisj hwu.symm hb_u]
        rw [hP1, hP2, hins_cnt] at hnew_cnt
        rw [hPe] at hold_cnt
        dsimp only [P] at hnew_cnt hold_cnt
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero] at hnew_cnt hold_cnt
        have hbudW := hinv.edge_budget W hW
        rw [hWw] at hbudW ⊢
        rw [hfilt_cons] at hbudW
        omega
      · have hPe : P W e = false := by simp [P, hdisj (Ne.symm hWw) he_nodes.1]
        have hP1 : P W (e.1, a) = false := by simp [P, hdisj (Ne.symm hWw) he_nodes.1]
        have hP2 : P W (b, e.2) = false := by simp [P, hdisj (Ne.symm hWw) he_nodes.2]
        rw [hP1, hP2, hins_cnt] at hnew_cnt
        rw [hPe] at hold_cnt
        dsimp only [P] at hnew_cnt hold_cnt
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero] at hnew_cnt hold_cnt
        have hbudW := hinv.edge_budget W hW
        have hfilt_le : (rem.filter (fun p ↦ p.1 = W)).length ≤
            (((w, u) :: rem).filter (fun p ↦ p.1 = W)).length := by
          simp only [List.filter_cons]; split_ifs <;> simp
        omega
  · let Q : Fin n × Fin n → Bool := fun x ↦ decide (cellOf hN hmem x.1 ≠ cellOf hN hmem x.2)
    have hnew_Q : (cycEdges new_cyc).countP Q =
        (if Q (e.1, a) then 1 else 0) + (if Q (b, e.2) then 1 else 0) +
          (chainEdges ins).countP Q + cycTail.countP Q := by
      rw [hperm_ce_new.countP_eq, List.countP_cons, List.countP_cons, List.countP_append]; omega
    have hold_Q : (cycEdges cyc).countP Q = (if Q e then 1 else 0) + cycTail.countP Q := by
      rw [hperm_ce_old.countP_eq, List.countP_cons]; omega
    have hQe : Q e = false := by simp [Q, hcell he_nodes.1, hcell he_nodes.2]
    have hQ1 : Q (e.1, a) = true := by simp [Q, hcell he_nodes.1, hcell ha_u, hwu]
    have hQ2 : Q (b, e.2) = true := by simp [Q, hcell hb_u, hcell he_nodes.2, hwu.symm]
    have hins_Q : (chainEdges ins).countP Q = 0 :=
      countP_chainEdges_cross hN hmem ins (fun x hx ↦ (hins_mem x).mp hx)
    rw [hQ1, hQ2, hins_Q] at hnew_Q
    rw [hQe] at hold_Q
    simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero, Nat.zero_add] at hnew_Q hold_Q
    have hcb := hinv.cross_bound
    rw [List.length_cons] at hcb
    dsimp only [Q] at hnew_Q hold_Q
    omega

private theorem stitchInv_fold {n N L : ℕ} (hN : 0 < N) (hL : 9 ≤ L)
    {r : ℝ} (hr_grid : Real.sqrt 2 * (1 / (N : ℝ)) < r)
    {ω : Fin n → EuclideanSpace ℝ (Fin 2)} (hmem : ∀ i, ω i ∈ centeredUnitSquare)
    (backbone : Finset (Fin N × Fin N)) (totalSplices : ℕ) :
    ∀ (rem : List ((Fin N × Fin N) × (Fin N × Fin N)))
      (merged : Finset (Fin N × Fin N)) (cyc : List (Fin n)),
      PrefixReady merged rem →
      (∀ p ∈ rem, p.1 ∈ backbone ∧ (cellMooreGraph N).Adj p.1 p.2 ∧
        (p.2 ∈ backbone → L ≤ cellNodeCount ω p.2) ∧ 0 < cellNodeCount ω p.2) →
      (∀ W ∈ backbone, (rem.filter (fun q ↦ q.1 = W)).length ≤ 8) →
      StitchInv hN hmem r totalSplices merged rem cyc →
      ∃ final_cyc : List (Fin n),
        StitchInv hN hmem r totalSplices (merged ∪ (rem.map Prod.snd).toFinset) [] final_cyc := by
  intro rem
  induction rem with
  | nil => intro merged cyc _ _ _ hinv; simpa using ⟨cyc, hinv⟩
  | cons p rem' ih =>
    intro merged cyc hready hspec hdeg hinv
    rcases p with ⟨w, u⟩
    rcases hready with ⟨hw, hu, hready'⟩
    have hp_spec := hspec (w, u) List.mem_cons_self
    have hspec' : ∀ q ∈ rem', q.1 ∈ backbone ∧ (cellMooreGraph N).Adj q.1 q.2 ∧
        (q.2 ∈ backbone → L ≤ cellNodeCount ω q.2) ∧ 0 < cellNodeCount ω q.2 :=
      fun q hq ↦ hspec q (List.mem_cons_of_mem (w, u) hq)
    have hdeg' : ∀ W ∈ backbone, (rem'.filter (fun q ↦ q.1 = W)).length ≤ 8 := by
      intro W hW
      have h2 : (rem'.filter (fun q ↦ q.1 = W)).length ≤
          (((w, u) :: rem').filter (fun q ↦ q.1 = W)).length := by
        simp only [List.filter_cons]; split_ifs <;> simp
      exact le_trans h2 (hdeg W hW)
    obtain ⟨new_cyc, hinv'⟩ := stitchInv_step hN hL hr_grid hmem backbone totalSplices hw hu
      hp_spec.2.1 hp_spec.2.2.1 hp_spec.2.2.2 (fun q hq ↦ (hspec' q hq).1) hdeg' hinv
    obtain ⟨final_cyc, hfinal⟩ := ih (insert u merged) new_cyc hready' hspec' hdeg' hinv'
    have hEq : insert u merged ∪ (rem'.map Prod.snd).toFinset =
        merged ∪ (((w, u) :: rem').map Prod.snd).toFinset := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.map_cons,
        List.mem_cons]
      tauto
    rw [hEq] at hfinal
    exact ⟨final_cyc, hfinal⟩

private theorem isChain_top_of_chainEdges_ne {V : Type*} :
    ∀ l : List V, (∀ e ∈ chainEdges l, e.1 ≠ e.2) → l.IsChain (⊤ : SimpleGraph V).Adj
  | [], _ => .nil
  | [x], _ => .singleton x
  | x :: y :: xs, hne => by
    have hxy : (⊤ : SimpleGraph V).Adj x y := by
      rw [top_adj]; exact hne (x, y) (by simp [chainEdges])
    exact .cons_cons hxy (isChain_top_of_chainEdges_ne (y :: xs) fun e he ↦
      hne e (by simp [chainEdges, he]))

private theorem walk_of_cycList {n : ℕ} (cyc : List (Fin n)) (hnodup : cyc.Nodup)
    (hlen : 3 ≤ cyc.length) (huniv : cyc.toFinset = Finset.univ) :
    ∃ (v₀ : Fin n) (c : (⊤ : SimpleGraph (Fin n)).Walk v₀ v₀),
      c.IsHamiltonianCycle ∧ c.edges = (cycEdges cyc).map (fun e ↦ s(e.1, e.2)) := by
  cases cyc with
  | nil => simp at hlen
  | cons v₀ rest =>
    let supp := v₀ :: rest ++ [v₀]
    have hne_supp : supp ≠ [] := by simp [supp]
    have hce_eq : chainEdges supp = cycEdges (v₀ :: rest) := by simp [supp, cycEdges]
    have hchain : supp.IsChain (⊤ : SimpleGraph (Fin n)).Adj := by
      refine isChain_top_of_chainEdges_ne supp fun e he ↦ ?_
      rw [hce_eq] at he
      exact ne_of_mem_cycEdges (by omega) hnodup he
    have hlast : supp.getLast hne_supp = v₀ := by simp [supp]
    let w := Walk.ofSupport supp hne_supp hchain
    let c : (⊤ : SimpleGraph (Fin n)).Walk v₀ v₀ := w.copy rfl hlast
    have hcard : (v₀ :: rest).length = n := by
      have hc := List.toFinset_card_of_nodup hnodup
      rw [huniv, Finset.card_univ, Fintype.card_fin] at hc
      exact hc.symm
    have hlen_c : c.length = w.length := Walk.length_copy w rfl hlast
    have hclen : c.length = n := by
      rw [hlen_c]
      simp only [w, Walk.length_ofSupport, supp, List.cons_append, List.length_cons,
        List.length_append]
      simpa using hcard
    have h3 : 3 ≤ c.length := by omega
    have hnot_nil : ¬ c.Nil := fun hn ↦ by have := hn.length_eq_zero; omega
    have hcs : c.support = w.support := Walk.support_copy w rfl hlast
    have hws : w.support = supp := Walk.support_ofSupport hne_supp hchain
    have htail_supp : c.tail.support = rest ++ [v₀] := by
      rw [Walk.support_tail_of_not_nil c hnot_nil, hcs, hws]
      simp [supp]
    have htail_nodup : c.tail.support.Nodup := by
      rw [htail_supp]
      exact (List.perm_append_singleton v₀ rest).nodup_iff.mpr hnodup
    have hcycle : c.IsCycle :=
      Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' htail_nodup, h3⟩
    have hham : c.IsHamiltonianCycle :=
      Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hcycle, by simpa using hclen⟩
    have hed : c.edges = w.edges := Walk.edges_copy w rfl hlast
    have hedges : c.edges = (cycEdges (v₀ :: rest)).map (fun e ↦ s(e.1, e.2)) := by
      rw [hed]
      exact (edges_ofSupport supp hne_supp hchain).trans (by rw [hce_eq])
    exact ⟨v₀, c, hham, hedges⟩

/-- **Deterministic Cycle Stitching (§4)**: given an $N \times N$ square-cell partition
with $\sqrt{2}/N < r$ and a nonempty $8$-connected backbone of dense cells (each with at least
$L \ge 9$ nodes) such that every nonempty cell outside the backbone is $8$-adjacent to some
backbone cell, there exists a $(2r, 16/(L-8))$-bridged Hamiltonian cycle with respect to
`strictRGG ω r`. -/
theorem exists_bridgedHamiltonianCycle_of_backbone {n N L : ℕ} (hN : 0 < N) (hL : 9 ≤ L)
    {r : ℝ} (hr_grid : Real.sqrt 2 * (1 / (N : ℝ)) < r)
    {ω : Fin n → EuclideanSpace ℝ (Fin 2)} (hmem : ∀ i, ω i ∈ centeredUnitSquare)
    (backbone : Finset (Fin N × Fin N)) (hback_ne : backbone.Nonempty)
    (hback_conn : ((cellMooreGraph N).induce (backbone : Set (Fin N × Fin N))).Preconnected)
    (hback_dense : ∀ W ∈ backbone, L ≤ cellNodeCount ω W)
    (hsparse_adj : ∀ Z : Fin N × Fin N, Z ∉ backbone → 0 < cellNodeCount ω Z →
      ∃ W ∈ backbone, (cellMooreGraph N).Adj W Z) :
    ω ∈ bridgedHCEvent n r (2 * r) (16 / ((L : ℝ) - 8)) := by
  obtain ⟨w₀, allSplices, hw₀, hall_ready, hall_nodup, _, hall_spec, hall_deg, hall_cov⟩ :=
    exists_allSplices (by omega : 0 < L) backbone hback_ne hback_conn hback_dense hsparse_adj
  have hr_pos : 0 < r := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have h0 : 0 < Real.sqrt 2 * (1 / (N : ℝ)) := by positivity
    exact lt_trans h0 hr_grid
  let cyc₀ := (cellNodes ω w₀).toList
  have hcyc₀_nodup : cyc₀.Nodup := Finset.nodup_toList (cellNodes ω w₀)
  have hcyc₀_mem : ∀ x, x ∈ cyc₀ ↔ x ∈ cellNodes ω w₀ := fun _ ↦ Finset.mem_toList
  have hcyc₀_len : cyc₀.length = cellNodeCount ω w₀ := by
    rw [← card_cellNodes ω w₀, ← Finset.length_toList (cellNodes ω w₀)]
  have hL_w₀ : L ≤ cellNodeCount ω w₀ := hback_dense w₀ hw₀
  have hce₀_mem : ∀ e ∈ cycEdges cyc₀, e.1 ∈ cellNodes ω w₀ ∧ e.2 ∈ cellNodes ω w₀ := by
    intro e he
    obtain ⟨_, _, hperm, _, rfl, _⟩ := exists_rotate_of_mem_cycEdges (by omega : 2 ≤ cyc₀.length) he
    exact ⟨(hcyc₀_mem e.1).mp (hperm.subset List.mem_cons_self),
      (hcyc₀_mem e.2).mp (hperm.subset (List.mem_cons_of_mem e.1 List.mem_cons_self))⟩
  have hinv₀ : StitchInv hN hmem r allSplices.length {w₀} allSplices cyc₀ := by
    refine
      { nodup := hcyc₀_nodup
        two_le_length := by omega
        toFinset_eq := by ext x; simp [cyc₀]
        dist_bound := fun e he ↦ ?_
        edge_budget := fun W hW ↦ ?_
        cross_bound := ?_ }
    · have hd := dist_lt_of_mem_cellNodes hr_grid (hce₀_mem e he).1 (hce₀_mem e he).2
      exact ⟨by linarith, fun _ ↦ hd⟩
    · rw [Finset.mem_singleton] at hW; rw [hW]
      have hfilt_le := hall_deg w₀ hw₀
      have hcnt : (cycEdges cyc₀).countP
          (fun e ↦ decide (e.1 ∈ cellNodes ω w₀ ∧ e.2 ∈ cellNodes ω w₀)) = cyc₀.length := by
        rw [← cycEdges_length cyc₀, List.countP_eq_length]
        intro e he; simp [(hce₀_mem e he).1, (hce₀_mem e he).2]
      rw [hcnt]; omega
    · have hzero : (cycEdges cyc₀).countP
          (fun e ↦ decide (cellOf hN hmem e.1 ≠ cellOf hN hmem e.2)) = 0 := by
        rw [List.countP_eq_zero]
        intro e he hdec
        simp only [decide_eq_true_eq] at hdec
        have c1 := (cellOf_eq_iff hN hmem e.1 w₀).mpr
          ((mem_cellNodes_iff ω w₀ e.1).mp (hce₀_mem e he).1)
        have c2 := (cellOf_eq_iff hN hmem e.2 w₀).mpr
          ((mem_cellNodes_iff ω w₀ e.2).mp (hce₀_mem e he).2)
        exact hdec (c1.trans c2.symm)
      rw [hzero, zero_add]
  obtain ⟨final_cyc, hfinal⟩ :=
    stitchInv_fold hN hL hr_grid hmem backbone allSplices.length allSplices {w₀} cyc₀
      hall_ready hall_spec hall_deg hinv₀
  have huniv : final_cyc.toFinset = Finset.univ := by
    rw [hfinal.toFinset_eq]
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset,
      Finset.mem_univ, iff_true]
    let Z := cellOf hN hmem i
    have hiZ : i ∈ cellNodes ω Z := (mem_cellNodes_iff ω Z i).mpr (mem_squareCell_cellOf hN hmem i)
    have hpos : 0 < cellNodeCount ω Z := by
      rw [← card_cellNodes ω Z]; exact Finset.card_pos.mpr ⟨i, hiZ⟩
    exact ⟨Z, hall_cov Z (Or.inr hpos), hiZ⟩
  have hlen_n : final_cyc.length = n := by
    have hc := List.toFinset_card_of_nodup hfinal.nodup
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hc
    exact hc.symm
  have hn_ge_nine : 9 ≤ n := by
    have hcard_le : (cellNodes ω w₀).card ≤ n := by simpa using Finset.card_le_univ (cellNodes ω w₀)
    rw [card_cellNodes] at hcard_le; omega
  obtain ⟨v₀, c, hham, hedges⟩ := walk_of_cycList final_cyc hfinal.nodup (by omega) huniv
  rw [mem_bridgedHCEvent]
  refine ⟨v₀, c, (isBridgedHamiltonianCycle_iff _ _ _ _ _).mpr ⟨hham, ?_, ?_⟩⟩
  · intro e he
    rw [Walk.mem_edgeSet, hedges, List.mem_map] at he
    obtain ⟨p, hp, rfl⟩ := he
    rw [edgeDist_mk]
    exact (hfinal.dist_bound p hp).1
  · let crossPairs :=
      (cycEdges final_cyc).filter (fun p ↦ decide (cellOf hN hmem p.1 ≠ cellOf hN hmem p.2))
    have hsub : {e ∈ c.edgeSet | r ≤ edgeDist ω e} ⊆
        ((crossPairs.map (fun p ↦ s(p.1, p.2))).toFinset : Set (Sym2 (Fin n))) := by
      intro e ⟨he, hr_le⟩
      rw [Walk.mem_edgeSet, hedges, List.mem_map] at he
      obtain ⟨p, hp, rfl⟩ := he
      rw [edgeDist_mk] at hr_le
      have hne_cell : cellOf hN hmem p.1 ≠ cellOf hN hmem p.2 :=
        fun hceq ↦ absurd hr_le (not_le_of_gt ((hfinal.dist_bound p hp).2 hceq))
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
      exact ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true hne_cell⟩, rfl⟩
    have hnc_le : {e ∈ c.edgeSet | r ≤ edgeDist ω e}.ncard ≤ crossPairs.length := by
      have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset] at h1
      exact le_trans h1 ((List.toFinset_card_le _).trans_eq (List.length_map _))
    have hcross_le : crossPairs.length ≤ 2 * allSplices.length := by
      have hcb := hfinal.cross_bound
      simp only [List.length_nil, mul_zero, add_zero] at hcb
      simpa [crossPairs, List.countP_eq_length_filter] using hcb
    have hall_len_le : allSplices.length ≤ 8 * backbone.card := by
      rw [length_eq_sum_filter_mem allSplices Prod.fst backbone (fun p hp ↦ (hall_spec p hp).1)]
      calc ∑ W ∈ backbone, (allSplices.filter (fun p ↦ p.1 = W)).length
          ≤ ∑ _W ∈ backbone, 8 := Finset.sum_le_sum fun W hW ↦ hall_deg W hW
        _ = 8 * backbone.card := by simp [mul_comm]
    have hcard_bound : {e ∈ c.edgeSet | r ≤ edgeDist ω e}.ncard ≤ 16 * backbone.card := by omega
    have hLt_le_n : L * backbone.card ≤ n := by
      have hsum : L * backbone.card ≤ ∑ W ∈ backbone, (cellNodes ω W).card := by
        calc L * backbone.card = ∑ _W ∈ backbone, L := by simp [mul_comm]
          _ ≤ ∑ W ∈ backbone, (cellNodes ω W).card :=
              Finset.sum_le_sum fun W hW ↦ by rw [card_cellNodes]; exact hback_dense W hW
      have hdisj : (backbone : Set (Fin N × Fin N)).PairwiseDisjoint (cellNodes ω) :=
        fun W₁ _ W₂ _ h ↦ disjoint_cellNodes ω h
      rw [← Finset.card_biUnion hdisj] at hsum
      exact le_trans hsum (by simpa using Finset.card_le_univ (backbone.biUnion (cellNodes ω)))
    have hL8_pos : (0 : ℝ) < (L : ℝ) - 8 := by
      have : (9 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_nine
      linarith
    have hnc_real : ({e ∈ c.edgeSet | r ≤ edgeDist ω e}.ncard : ℝ) ≤
        16 * (backbone.card : ℝ) := by exact_mod_cast hcard_bound
    have hLt_real : (L : ℝ) * (backbone.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hLt_le_n
    rw [div_le_div_iff₀ hn_pos hL8_pos]
    have hbt_nn : (0 : ℝ) ≤ (backbone.card : ℝ) := Nat.cast_nonneg _
    nlinarith

end CellPartitionAndStitching

end Papers.arxiv_2112_05641
