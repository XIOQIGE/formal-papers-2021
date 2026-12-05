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

public import Papers.arxiv_2107_10454.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shortest-Path Concatenation Approximation (`main.tex:372-381`)

This module formalizes the Archer–Williamson [AW03] generalization proved in Section 1 of
Farhadi–Toriello–Tetali (`arXiv:2107.10454`, `main.tex:372-381`):

* `IsShortestInitialPath`, `IsShortestBlockPath`, `IsShortestPathConcatenation`: concatenating
  `m` shortest TSP paths over consecutive disjoint blocks of vertices.
* `symmetricNorm_approx_by_shortest_paths`: for any finite pseudometric space with `2 ≤ |V|`,
  any `0 < ε ≤ 1`, and any symmetric gauge `N.IsSymmetricGauge`, there exists a `(1 + ε)`-
  approximate route that is a concatenation of at most `⌈(16 / ε) * Real.log |V|⌉₊ + 2` shortest
  TSP paths.
* `lemma_AW03_lpTSP_path_concat`: specialization to $L_p$-TSP for all `1 ≤ p ≤ ∞`.
-/

public section

namespace Papers.arxiv_2107_10454

open scoped ENNReal BigOperators

section PathConcat

variable {V : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace V]

/-- `Q` is a shortest Hamiltonian path on vertex set `B` starting at `a` and ending at `b`. -/
def IsShortestInitialPath (a b : V) (B : Finset V) (Q : List V) : Prop :=
  Q.Nodup ∧ Q.head? = some a ∧ Q.getLast? = some b ∧ Q.toFinset = B ∧
    ∀ Q' : List V, Q'.Nodup → Q'.head? = some a → Q'.getLast? = some b →
      Q'.toFinset = B → walkLen Q ≤ walkLen Q'

/-- `a :: Q` is a shortest Hamiltonian path starting from previous block endpoint `a`, visiting
the disjoint vertex block `B`, and ending at `b`. -/
def IsShortestBlockPath (a b : V) (B : Finset V) (Q : List V) : Prop :=
  Q.Nodup ∧ Q.getLast? = some b ∧ Q.toFinset = B ∧
    ∀ Q' : List V, Q'.Nodup → Q'.getLast? = some b → Q'.toFinset = B →
      walkLen (a :: Q) ≤ walkLen (a :: Q')

/-- Route `σ` is a concatenation of `m` shortest TSP paths over `m` nonempty consecutive blocks
covering `V` (`main.tex:372-381`). -/
def IsShortestPathConcatenation (m : ℕ) {s : V} (σ : Route V s) : Prop :=
  ∃ (hm : 0 < m) (Q : Fin m → List V) (ends : Fin m → V),
    (List.ofFn Q).flatten = List.ofFn σ.order ∧
    IsShortestInitialPath s (ends ⟨0, hm⟩) (Q ⟨0, hm⟩).toFinset (Q ⟨0, hm⟩) ∧
    ∀ (j : ℕ) (hj : j + 1 < m),
      IsShortestBlockPath (ends ⟨j, by omega⟩) (ends ⟨j + 1, hj⟩)
        (Q ⟨j + 1, hj⟩).toFinset (Q ⟨j + 1, hj⟩)

private theorem exists_shortest_initial_path {W : Type*} [Finite W] [DecidableEq W]
    [PseudoMetricSpace W] {a b : W} {B : Finset W} {Q₀ : List W}
    (hnd : Q₀.Nodup) (hh : Q₀.head? = some a) (hl : Q₀.getLast? = some b)
    (hset : Q₀.toFinset = B) :
    ∃ Q : List W, IsShortestInitialPath a b B Q ∧ walkLen Q ≤ walkLen Q₀ := by
  let Cand := { Q : List W // Q.Nodup ∧ Q.head? = some a ∧ Q.getLast? = some b ∧ Q.toFinset = B }
  have hlen : ∀ Q : Cand, Q.1.length = B.card := fun Q ↦
    (List.toFinset_card_of_nodup Q.2.1).symm.trans (congrArg Finset.card Q.2.2.2.2)
  have hfin : Finite Cand := by
    let f : Cand → Fin B.card → W := fun Q i ↦ Q.1[i.val]'(by rw [hlen Q]; exact i.isLt)
    refine Finite.of_injective f ?_
    intro x y hxy
    apply Subtype.ext
    refine List.ext_getElem (by rw [hlen x, hlen y]) fun i hi1 hi2 ↦ ?_
    have hi : i < B.card := by rw [← hlen x]; exact hi1
    exact congrFun hxy ⟨i, hi⟩
  have hne : Nonempty Cand := ⟨⟨Q₀, hnd, hh, hl, hset⟩⟩
  obtain ⟨Q, hQ⟩ := Finite.exists_min (fun c : Cand ↦ walkLen c.1)
  refine ⟨Q.1, ⟨Q.2.1, Q.2.2.1, Q.2.2.2.1, Q.2.2.2.2, fun Q' h1 h2 h3 h4 ↦
    hQ ⟨Q', h1, h2, h3, h4⟩⟩, hQ ⟨Q₀, hnd, hh, hl, hset⟩⟩

private theorem exists_shortest_block_path {W : Type*} [Finite W] [DecidableEq W]
    [PseudoMetricSpace W] {a b : W} {B : Finset W} {Q₀ : List W}
    (hnd : Q₀.Nodup) (hl : Q₀.getLast? = some b) (hset : Q₀.toFinset = B) :
    ∃ Q : List W, IsShortestBlockPath a b B Q ∧ walkLen (a :: Q) ≤ walkLen (a :: Q₀) := by
  let Cand := { Q : List W // Q.Nodup ∧ Q.getLast? = some b ∧ Q.toFinset = B }
  have hlen : ∀ Q : Cand, Q.1.length = B.card := fun Q ↦
    (List.toFinset_card_of_nodup Q.2.1).symm.trans (congrArg Finset.card Q.2.2.2)
  have hfin : Finite Cand := by
    let f : Cand → Fin B.card → W := fun Q i ↦ Q.1[i.val]'(by rw [hlen Q]; exact i.isLt)
    refine Finite.of_injective f ?_
    intro x y hxy
    apply Subtype.ext
    refine List.ext_getElem (by rw [hlen x, hlen y]) fun i hi1 hi2 ↦ ?_
    have hi : i < B.card := by rw [← hlen x]; exact hi1
    exact congrFun hxy ⟨i, hi⟩
  have hne : Nonempty Cand := ⟨⟨Q₀, hnd, hl, hset⟩⟩
  obtain ⟨Q, hQ⟩ := Finite.exists_min (fun c : Cand ↦ walkLen (a :: c.1))
  refine ⟨Q.1, ⟨Q.2.1, Q.2.2.1, Q.2.2.2, fun Q' h1 h2 h3 ↦
    hQ ⟨Q', h1, h2, h3⟩⟩, hQ ⟨Q₀, hnd, hl, hset⟩⟩

/-- Every route is trivially a concatenation of `|V|` singleton shortest paths. -/
theorem isShortestPathConcatenation_card {s : V} (σ : Route V s) :
    IsShortestPathConcatenation (Fintype.card V) σ := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
  refine ⟨hpos, fun i ↦ [σ.order i], fun i ↦ σ.order i, ?_, ?_, ?_⟩
  · have hflat : ∀ l : List V, (l.map fun x ↦ [x]).flatten = l := fun l ↦ by
      induction l with
      | nil => rfl
      | cons a tl ih => simp [ih]
    have hmap : (List.finRange (Fintype.card V)).map (fun i ↦ [σ.order i]) =
        ((List.finRange (Fintype.card V)).map σ.order).map (fun x ↦ [x]) := by
      rw [List.map_map]; rfl
    rw [List.ofFn_eq_map, List.ofFn_eq_map, hmap]
    exact hflat _
  · refine ⟨List.nodup_singleton _, by simp [σ.start_eq], by simp, rfl, ?_⟩
    intro Q' hnd hh hl hset
    have hlen : Q'.length = 1 := by
      rw [← List.toFinset_card_of_nodup hnd, hset]
      simp
    rcases Q' with _ | ⟨x, _ | ⟨y, tl⟩⟩
    · simp at hlen
    · simp [walkLen_singleton]
    · simp at hlen
  · intro j hj
    refine ⟨List.nodup_singleton _, by simp, rfl, ?_⟩
    intro Q' hnd hl hset
    have hlen : Q'.length = 1 := by
      rw [← List.toFinset_card_of_nodup hnd, hset]
      simp
    rcases Q' with _ | ⟨x, _ | ⟨y, tl⟩⟩
    · simp at hlen
    · simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hl
      exact le_rfl
    · simp at hlen

omit [Fintype V] [DecidableEq V] in
private theorem walkLen_flatten_blocks {m : ℕ} (hm : 0 < m)
    (Q : Fin m → List V) (ends : Fin m → V)
    (hl : ∀ i : Fin m, (Q i).getLast? = some (ends i)) :
    ∀ (k : ℕ) (hk : k < m),
      walkLen ((List.ofFn fun i : Fin (k + 1) ↦ Q ⟨i.val, by omega⟩).flatten) =
        walkLen (Q ⟨0, hm⟩) +
          ∑ j : Fin k, walkLen (ends ⟨j.val, by omega⟩ :: Q ⟨j.val + 1, by omega⟩) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have hofFn : (List.ofFn fun i : Fin (k + 2) ↦ Q ⟨i.val, by omega⟩) =
        (List.ofFn fun i : Fin (k + 1) ↦ Q ⟨i.val, by omega⟩) ++
          [Q ⟨k + 1, hk⟩] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      simp only [Fin.val_castSucc, Fin.val_last]
    rw [hofFn, List.flatten_append, List.flatten_singleton]
    set pref := (List.ofFn fun i : Fin (k + 1) ↦ Q ⟨i.val, by omega⟩).flatten
    have hlast_pref : pref.getLast? = some (ends ⟨k, by omega⟩) := by
      have hne : Q ⟨k, by omega⟩ ≠ [] := by
        intro hnil; have := hl ⟨k, by omega⟩; rw [hnil] at this; simp at this
      have hofFn2 : pref = (List.ofFn fun i : Fin k ↦ Q ⟨i.val, by omega⟩).flatten ++
          Q ⟨k, by omega⟩ := by
        dsimp only [pref]
        rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
        simp only [Fin.val_castSucc, Fin.val_last]
      rw [hofFn2, List.getLast?_append_of_ne_nil _ hne]
      exact hl ⟨k, by omega⟩
    obtain ⟨p, hp⟩ : ∃ p : List V, pref = p ++ [ends ⟨k, by omega⟩] := by
      cases hne : pref with
      | nil => rw [hne] at hlast_pref; simp at hlast_pref
      | cons a tl =>
        rw [hne] at hlast_pref
        have hdrop := List.dropLast_append_getLast (List.cons_ne_nil a tl)
        have hgl : (a :: tl).getLast (List.cons_ne_nil a tl) = ends ⟨k, by omega⟩ := by
          rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a tl)] at hlast_pref
          exact Option.some.inj hlast_pref
        exact ⟨(a :: tl).dropLast, by rw [← hgl, hdrop]⟩
    have hjoin : walkLen (pref ++ Q ⟨k + 1, hk⟩) =
        walkLen pref + walkLen (ends ⟨k, by omega⟩ :: Q ⟨k + 1, hk⟩) := by
      rw [hp, List.append_assoc]
      change walkLen (p ++ ends ⟨k, by omega⟩ :: Q ⟨k + 1, hk⟩) =
        walkLen (p ++ [ends ⟨k, by omega⟩]) + walkLen (ends ⟨k, by omega⟩ :: Q ⟨k + 1, hk⟩)
      exact walkLen_append_cons p (ends ⟨k, by omega⟩) (Q ⟨k + 1, hk⟩)
    rw [hjoin, ih (by omega), Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

/-- Replacing each consecutive block of a route `σ₀` by a shortest Hamiltonian path on that block
(preserving block endpoints) produces a route `σ` that is a concatenation of `m` shortest paths,
such that every vertex in block `k` is visited in `σ` no later than the finish time of block `k`
in `σ₀`. -/
private theorem exists_block_replacement {s : V} (σ₀ : Route V s)
    {m : ℕ} (hm : 0 < m) (B : Fin m → List V) (ends : Fin m → V)
    (hflat : (List.ofFn B).flatten = List.ofFn σ₀.order)
    (hlast : ∀ i : Fin m, (B i).getLast? = some (ends i)) :
    ∃ σ : Route V s, IsShortestPathConcatenation m σ ∧
      ∀ (k : Fin m) (v : V), v ∈ B k →
        visitTime σ v ≤
          walkLen ((List.ofFn fun i : Fin (k.val + 1) ↦ B ⟨i.val, by omega⟩).flatten) := by
  have hnodup_all : (List.ofFn B).flatten.Nodup := by
    rw [hflat]
    exact List.nodup_ofFn.mpr σ₀.order.injective
  have hnodup_B : ∀ i : Fin m, (B i).Nodup := fun i ↦
    (List.nodup_flatten.mp hnodup_all).1 (B i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have hhead0 : (B ⟨0, hm⟩).head? = some s := by
    have hne : B ⟨0, hm⟩ ≠ [] := by
      intro hnil; have := hlast ⟨0, hm⟩; rw [hnil] at this; simp at this
    have h0 : (List.ofFn B).flatten.head? = (B ⟨0, hm⟩).head? := by
      have hm' : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rcases hm' with ⟨m', rfl⟩
      have hne' : B 0 ≠ [] := hne
      rw [List.ofFn_succ, List.flatten_cons, List.head?_append_of_ne_nil _ hne']
      rfl
    have h1 : (List.ofFn σ₀.order).head? = some s := by
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
      have hcard : ∃ c, Fintype.card V = c + 1 := ⟨Fintype.card V - 1, by omega⟩
      rcases hcard with ⟨c, hc⟩
      rw [List.head?_eq_getElem?]
      simp [hpos, σ₀.start_eq]
    rw [← h0, hflat, h1]
  -- Pick shortest path for block 0 and each block j + 1.
  obtain ⟨Q₀, hQ₀_short, hQ₀_le⟩ :=
    exists_shortest_initial_path (hnodup_B ⟨0, hm⟩) hhead0 (hlast ⟨0, hm⟩) rfl
  have hstep : ∀ (j : ℕ) (hj : j + 1 < m),
      ∃ Q : List V, IsShortestBlockPath (ends ⟨j, by omega⟩) (ends ⟨j + 1, hj⟩)
        (B ⟨j + 1, hj⟩).toFinset Q ∧
        walkLen (ends ⟨j, by omega⟩ :: Q) ≤ walkLen (ends ⟨j, by omega⟩ :: B ⟨j + 1, hj⟩) :=
    fun j hj ↦ exists_shortest_block_path (hnodup_B ⟨j + 1, hj⟩) (hlast ⟨j + 1, hj⟩) rfl
  choose Qstep hQstep_short hQstep_le using hstep
  let Q : Fin m → List V := fun i ↦
    if h0 : i.val = 0 then Q₀ else Qstep (i.val - 1) (by omega)
  have hQ_zero : Q ⟨0, hm⟩ = Q₀ := by simp [Q]
  have hQ_succ : ∀ (j : ℕ) (hj : j + 1 < m), Q ⟨j + 1, hj⟩ = Qstep j hj := by
    intro j hj; simp [Q]
  have hQ_set : ∀ i : Fin m, (Q i).toFinset = (B i).toFinset := by
    intro i
    by_cases h0 : i.val = 0
    · have hi : i = ⟨0, hm⟩ := Fin.ext h0
      subst hi; rw [hQ_zero]; exact hQ₀_short.2.2.2.1
    · have hi : i = ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi, hQ_succ]; exact (hQstep_short (i.val - 1) (by omega)).2.2.1
  have hQ_nodup : ∀ i : Fin m, (Q i).Nodup := by
    intro i
    by_cases h0 : i.val = 0
    · have hi : i = ⟨0, hm⟩ := Fin.ext h0; subst hi; rw [hQ_zero]; exact hQ₀_short.1
    · have hi : i = ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi, hQ_succ]; exact (hQstep_short (i.val - 1) (by omega)).1
  have hQ_last : ∀ i : Fin m, (Q i).getLast? = some (ends i) := by
    intro i
    by_cases h0 : i.val = 0
    · have hi : i = ⟨0, hm⟩ := Fin.ext h0; subst hi; rw [hQ_zero]; exact hQ₀_short.2.2.1
    · have hi : i = ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi, hQ_succ]; exact (hQstep_short (i.val - 1) (by omega)).2.1
  have hQ_perm : ∀ i : Fin m, (Q i).Perm (B i) := fun i ↦
    (List.perm_ext_iff_of_nodup (hQ_nodup i) (hnodup_B i)).mpr fun x ↦ by
      rw [← List.mem_toFinset, hQ_set i, List.mem_toFinset]
  let L : List V := (List.ofFn Q).flatten
  have hL_perm : L.Perm (List.ofFn B).flatten := by
    change (List.ofFn Q).flatten.Perm (List.ofFn B).flatten
    have hgen : ∀ (r : ℕ) (hr : r ≤ m),
        (List.ofFn fun i : Fin r ↦ Q ⟨i.val, by omega⟩).flatten.Perm
          (List.ofFn fun i : Fin r ↦ B ⟨i.val, by omega⟩).flatten := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        rw [List.ofFn_succ', List.ofFn_succ', List.concat_eq_append, List.concat_eq_append,
          List.flatten_append, List.flatten_append, List.flatten_singleton, List.flatten_singleton]
        exact (ih (by omega)).append (hQ_perm ⟨r, by omega⟩)
    simpa using hgen m le_rfl
  have hL_nd : L.Nodup := hL_perm.nodup_iff.mpr hnodup_all
  have hL_cov : ∀ v : V, v ∈ L := fun v ↦ by
    rw [hL_perm.mem_iff, hflat, List.mem_ofFn]
    exact ⟨σ₀.order.symm v, by simp⟩
  have hL_head : L.head? = some s := by
    have hne : Q ⟨0, hm⟩ ≠ [] := by
      intro hnil; have := hQ_last ⟨0, hm⟩; rw [hnil] at this; simp at this
    have hm' : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rcases hm' with ⟨m', rfl⟩
    have hne' : Q 0 ≠ [] := hne
    change ((List.ofFn Q).flatten).head? = some s
    rw [List.ofFn_succ, List.flatten_cons, List.head?_append_of_ne_nil _ hne']
    have hQ0' : Q 0 = Q₀ := hQ_zero
    rw [hQ0']
    exact hQ₀_short.2.1
  let σ : Route V s := routeOfList L hL_nd hL_cov hL_head
  have hL_eq : L = List.ofFn σ.order := by
    have hlen : L.length = Fintype.card V := by
      rw [hL_perm.length_eq, hflat, List.length_ofFn]
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ ?_
    rw [List.getElem_ofFn, routeOfList_order_apply L hL_nd hL_cov hL_head ⟨i, by omega⟩ hi1]
  refine ⟨σ, ⟨hm, Q, ends, hL_eq, ?_, ?_⟩, ?_⟩
  · rw [hQ_zero, hQ₀_short.2.2.2.1]
    exact hQ₀_short
  · intro j hj
    rw [hQ_succ j hj, (hQstep_short j hj).2.2.1]
    exact hQstep_short j hj
  · intro k v hvB
    have hvQ : v ∈ Q k := by
      rw [← List.mem_toFinset, hQ_set k, List.mem_toFinset]
      exact hvB
    set prefQ := (List.ofFn fun i : Fin (k.val + 1) ↦ Q ⟨i.val, by omega⟩).flatten
    set suffQ := (List.ofFn fun i : Fin (m - (k.val + 1)) ↦ Q ⟨k.val + 1 + i.val, by omega⟩).flatten
    have hsplit : L = prefQ ++ suffQ := by
      have hof : List.ofFn Q =
          (List.ofFn fun i : Fin (k.val + 1) ↦ Q ⟨i.val, by omega⟩) ++
          (List.ofFn fun i : Fin (m - (k.val + 1)) ↦ Q ⟨k.val + 1 + i.val, by omega⟩) := by
        refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
        simp only [List.getElem_ofFn]
        by_cases hik : i < k.val + 1
        · rw [List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_ofFn]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_ofFn, List.getElem_ofFn]
          congr 1; exact Fin.ext (by dsimp; omega)
      change (List.ofFn Q).flatten = prefQ ++ suffQ
      rw [hof, List.flatten_append]
    have hv_pref : v ∈ prefQ := by
      refine List.mem_flatten.mpr ⟨Q k, ?_, hvQ⟩
      exact List.mem_ofFn.mpr ⟨⟨k.val, Nat.lt_succ_self _⟩, rfl⟩
    obtain ⟨idx, hidx, hvidx⟩ := List.getElem_of_mem hv_pref
    have hidx_L : idx < Fintype.card V := by
      have hlen : L.length = Fintype.card V := by
        rw [hL_perm.length_eq, hflat, List.length_ofFn]
      rw [← hlen, hsplit, List.length_append]
      omega
    have horder : σ.order ⟨idx, hidx_L⟩ = v := by
      have hget : L[idx]'(by rw [hsplit, List.length_append]; omega) = v := by
        simpa [hsplit, List.getElem_append_left hidx] using hvidx
      rw [routeOfList_order_apply L hL_nd hL_cov hL_head ⟨idx, hidx_L⟩
        (by dsimp only; rw [hsplit, List.length_append]; omega)]
      exact hget
    have hvt : visitTime σ v = walkLen (L.take (idx + 1)) := by
      rw [← horder, visitTime_order, stepTime_routeOfList]
    have htake : (L.take (idx + 1)).Sublist prefQ := by
      rw [hsplit, List.take_append_of_le_length (by omega)]
      exact List.take_sublist _ _
    calc visitTime σ v = walkLen (L.take (idx + 1)) := hvt
      _ ≤ walkLen prefQ := walkLen_sublist_le htake
      _ = walkLen (Q ⟨0, hm⟩) +
            ∑ j : Fin k.val, walkLen (ends ⟨j.val, by omega⟩ :: Q ⟨j.val + 1, by omega⟩) :=
          walkLen_flatten_blocks hm Q ends hQ_last k.val k.isLt
      _ ≤ walkLen (B ⟨0, hm⟩) +
            ∑ j : Fin k.val, walkLen (ends ⟨j.val, by omega⟩ :: B ⟨j.val + 1, by omega⟩) := by
          refine add_le_add (by rw [hQ_zero]; exact hQ₀_le) (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [hQ_succ j.val (by omega)]
          exact hQstep_le j.val (by omega)
      _ = walkLen ((List.ofFn fun i : Fin (k.val + 1) ↦ B ⟨i.val, by omega⟩).flatten) :=
          (walkLen_flatten_blocks hm B ends hlast k.val k.isLt).symm

/-- Elementary logarithm bound: for `0 ≤ x ≤ 1`, `x / 2 ≤ Real.log (1 + x)`. -/
private theorem half_le_log_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.log (1 + x) := by
  have h1 : 0 < 1 + x := by linarith
  have h2 := Real.one_sub_inv_le_log_of_pos h1
  have h3 : x / 2 ≤ 1 - (1 + x)⁻¹ := by
    have hsub : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
    have hdiv : x / 2 ≤ x / (1 + x) := by
      rw [div_le_div_iff₀ (by norm_num) h1]
      nlinarith
    linarith
  linarith

omit [PseudoMetricSpace V] in
/-- Symmetric gauge bound on the constant-1 vector: `N (fun _ ↦ 1) ≤ |V| * N (Pi.single v 1)`. -/
private theorem seminorm_const_one_le {N : Seminorm ℝ (V → ℝ)} (hN : N.IsSymmetricGauge)
    (v : V) : N (fun _ ↦ 1) ≤ (Fintype.card V : ℝ) * N (Pi.single v 1) := by
  have hone : (fun _ : V ↦ (1 : ℝ)) = ∑ u : V, Pi.single u (1 : ℝ) := by
    ext x
    simp [Finset.sum_apply, Pi.single_apply]
  have hsingle : ∀ u : V, N (Pi.single u (1 : ℝ)) = N (Pi.single v (1 : ℝ)) := by
    intro u
    have hcomp : Pi.single u (1 : ℝ) = (Pi.single v (1 : ℝ)) ∘ Equiv.swap u v := by
      ext x
      simp only [Function.comp_apply, Pi.single_apply]
      by_cases hxu : x = u
      · subst hxu; simp
      · by_cases hxv : x = v
        · subst hxv; simp [Equiv.swap_apply_right, Ne.symm hxu, hxu]
        · simp [hxu, Equiv.swap_apply_of_ne_of_ne hxu hxv, hxv]
    rw [hcomp, hN.map_comp_perm]
  have hsum_le : ∀ s : Finset V,
      N (∑ u ∈ s, Pi.single u (1 : ℝ)) ≤ ∑ u ∈ s, N (Pi.single u (1 : ℝ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (map_add_le_add N _ _).trans (add_le_add le_rfl ih)
  calc N (fun _ ↦ 1)
      = N (∑ u : V, Pi.single u (1 : ℝ)) := by rw [hone]
    _ ≤ ∑ u : V, N (Pi.single u (1 : ℝ)) := hsum_le Finset.univ
    _ = ∑ _u : V, N (Pi.single v (1 : ℝ)) := Finset.sum_congr rfl fun u _ ↦ hsingle u
    _ = (Fintype.card V : ℝ) * N (Pi.single v (1 : ℝ)) := by simp

/-- **Generalized Archer–Williamson Lemma (`main.tex:372-381`)**: For any finite pseudometric space
with `2 ≤ |V|`, any `0 < ε ≤ 1`, and any symmetric norm `N.IsSymmetricGauge`, there exists a
`(1 + ε)`-approximate route that is a concatenation of at most `⌈(16 / ε) * Real.log |V|⌉₊ + 2`
shortest TSP paths. -/
theorem symmetricNorm_approx_by_shortest_paths {s : V} (hn : 2 ≤ Fintype.card V)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {N : Seminorm ℝ (V → ℝ)} (hN : N.IsSymmetricGauge) :
    ∃ (m : ℕ) (σ : Route V s),
      m ≤ ⌈(16 / ε) * Real.log (Fintype.card V)⌉₊ + 2 ∧
      IsShortestPathConcatenation m σ ∧
      ∀ σ' : Route V s, N (visitTime σ) ≤ (1 + ε) * N (visitTime σ') := by
  have : Nonempty (Route V s) := nonempty_route s
  obtain ⟨σ₀, hσ₀_min⟩ := Finite.exists_min (fun σ : Route V s ↦ N (visitTime σ))
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := half_le_log_one_add (x := 1) (by norm_num) (by norm_num)
    norm_num at this
    exact this
  have hlogn : (1 / 2 : ℝ) ≤ Real.log n :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  -- Case 1: small `n < 2 / ε`, where `n` singleton blocks already satisfy `n ≤ (16/ε) log n + 2`.
  by_cases hsmall : (n : ℝ) < 2 / ε
  · refine ⟨n, σ₀, ?_, isShortestPathConcatenation_card σ₀, fun σ' ↦ ?_⟩
    · have hle : (n : ℝ) ≤ (16 / ε) * Real.log n := by
        have h1 : 2 / ε ≤ (16 / ε) * (1 / 2) := by
          have : (0 : ℝ) < 1 / ε := one_div_pos.mpr hε0
          linarith [show (16 / ε) * (1 / 2) = 8 / ε by ring,
            show (2 : ℝ) / ε ≤ 8 / ε by exact div_le_div_of_nonneg_right (by norm_num) hε0.le]
        have h2 : (16 / ε) * (1 / 2) ≤ (16 / ε) * Real.log n :=
          mul_le_mul_of_nonneg_left hlogn (by positivity)
        linarith
      have hceil_ge : (n : ℝ) ≤ (⌈(16 / ε) * Real.log n⌉₊ : ℝ) := hle.trans (Nat.le_ceil _)
      have hn_le : n ≤ ⌈(16 / ε) * Real.log n⌉₊ := by exact_mod_cast hceil_ge
      omega
    · have hnn : 0 ≤ N (visitTime σ') := apply_nonneg N _
      have := hσ₀_min σ'
      nlinarith
  -- Case 2: `2 / ε ≤ n`. Break `σ₀` at geometric time spots `t₀ (1 + δ)^r`.
  push Not at hsmall
  have : Nonempty V := ⟨s⟩
  obtain ⟨vstar, hvstar_max⟩ := Finite.exists_max (fun v : V ↦ dist s v)
  set R : ℝ := dist s vstar
  have hR_nonneg : 0 ≤ R := dist_nonneg
  -- Subcase 2a: `R = 0`, all distances are 0, so a single shortest path suffices.
  rcases hR_nonneg.eq_or_lt with hR0 | hR_pos
  · have hdist0 : ∀ u v : V, dist u v = 0 := fun u v ↦ by
      have hu : dist s u ≤ 0 := hR0 ▸ hvstar_max u
      have hv : dist s v ≤ 0 := hR0 ▸ hvstar_max v
      have htri := dist_triangle u s v
      rw [dist_comm u s] at htri
      linarith [dist_nonneg (x := u) (y := v)]
    obtain ⟨σ, hcat, _⟩ := exists_block_replacement σ₀ (m := 1) Nat.zero_lt_one
      (fun _ ↦ List.ofFn σ₀.order) (fun _ ↦ σ₀.order ⟨n - 1, by omega⟩)
      (by simp) (fun _ ↦ by
        rw [List.getLast?_eq_getElem?]
        simp only [List.length_ofFn, List.getElem?_ofFn, tsub_lt_self_iff, Order.lt_one_iff,
          and_true, Option.dite_none_right_eq_some, Option.some.injEq,
          EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq, exists_prop]
        exact ⟨by omega, rfl⟩)
    refine ⟨1, σ, by omega, hcat, fun σ' ↦ ?_⟩
    have hvt_σ : visitTime σ = 0 := by
      ext v
      rw [visitTime_eq_stepTime_symm, stepTime_eq_sum]
      simp [hdist0]
    rw [hvt_σ, map_zero]
    exact mul_nonneg (by linarith) (apply_nonneg N _)
  -- Subcase 2b: `R > 0`.
  set δ : ℝ := ε / 2
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by dsimp [δ]; linarith
  set t₀ : ℝ := (δ / n) * R
  have ht₀_pos : 0 < t₀ := by positivity
  set γ : ℕ := ⌈Real.log (2 * (n : ℝ) ^ 2 / δ) / Real.log (1 + δ)⌉₊
  let thresh : ℕ → ℝ := fun r ↦ t₀ * (1 + δ) ^ r
  have hthresh_mono : Monotone thresh := fun a b hab ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hab) ht₀_pos.le
  have hthresh_γ : 2 * (n : ℝ) * R ≤ thresh γ := by
    have hlog_pos : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
    have harg_pos : 0 < 2 * (n : ℝ) ^ 2 / δ := by positivity
    have hceil : Real.log (2 * (n : ℝ) ^ 2 / δ) / Real.log (1 + δ) ≤ γ := Nat.le_ceil _
    have hmul : Real.log (2 * (n : ℝ) ^ 2 / δ) ≤ (γ : ℝ) * Real.log (1 + δ) :=
      (div_le_iff₀ hlog_pos).mp hceil
    have hexp : 2 * (n : ℝ) ^ 2 / δ ≤ (1 + δ) ^ γ := by
      have := Real.exp_le_exp.mpr hmul
      rw [Real.exp_log harg_pos, mul_comm (γ : ℝ),
        ← Real.rpow_def_of_pos (by linarith : (0 : ℝ) < 1 + δ), Real.rpow_natCast] at this
      exact this
    calc 2 * (n : ℝ) * R = t₀ * (2 * (n : ℝ) ^ 2 / δ) := by
          dsimp [t₀]; field_simp
      _ ≤ t₀ * (1 + δ) ^ γ := mul_le_mul_of_nonneg_left hexp ht₀_pos.le
  -- Every vertex visit time in `σ₀` is at most `2 * n * R ≤ thresh γ`.
  have hstep_le_γ : ∀ i : Fin n, stepTime σ₀ i ≤ thresh γ := fun i ↦ by
    have h1 : stepTime σ₀ i ≤ 2 * (n : ℝ) * R := by
      rw [stepTime_eq_sum]
      have hterm : ∀ j : Fin i.val,
          dist (σ₀.order ⟨j.val, by omega⟩) (σ₀.order ⟨j.val + 1, by omega⟩) ≤ 2 * R := fun j ↦ by
        have htri :=
          dist_triangle (σ₀.order ⟨j.val, by omega⟩) s (σ₀.order ⟨j.val + 1, by omega⟩)
        rw [dist_comm _ s] at htri
        linarith [hvstar_max (σ₀.order ⟨j.val, by omega⟩),
          hvstar_max (σ₀.order ⟨j.val + 1, by omega⟩)]
      calc ∑ j : Fin i.val, dist (σ₀.order ⟨j.val, by omega⟩) (σ₀.order ⟨j.val + 1, by omega⟩)
          ≤ ∑ _j : Fin i.val, (2 * R) := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (i.val : ℝ) * (2 * R) := by simp
        _ ≤ (n : ℝ) * (2 * R) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le) (by positivity)
        _ = 2 * (n : ℝ) * R := by ring
    exact h1.trans hthresh_γ
  -- Bucket each step index `i : Fin n` to the least `r ≤ γ` with `stepTime σ₀ i ≤ thresh r`.
  let bucket : Fin n → ℕ := fun i ↦
    Nat.find (⟨γ, hstep_le_γ i⟩ : ∃ r, stepTime σ₀ i ≤ thresh r)
  have hbucket_le : ∀ i, bucket i ≤ γ := fun i ↦ Nat.find_min' _ (hstep_le_γ i)
  have hbucket_spec : ∀ i, stepTime σ₀ i ≤ thresh (bucket i) := fun i ↦
    Nat.find_spec (⟨γ, hstep_le_γ i⟩ : ∃ r, stepTime σ₀ i ≤ thresh r)
  have hbucket_gt : ∀ i, 0 < bucket i → thresh (bucket i - 1) < stepTime σ₀ i := fun i hpos ↦ by
    have := Nat.find_min (⟨γ, hstep_le_γ i⟩ : ∃ r, stepTime σ₀ i ≤ thresh r)
      (Nat.sub_lt hpos Nat.zero_lt_one)
    exact lt_of_not_ge this
  have hbucket_mono : Monotone bucket := fun a b hab ↦
    Nat.find_min' _ ((stepTime_mono σ₀ hab).trans (hbucket_spec b))
  have hbucket_zero : bucket ⟨0, by omega⟩ = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact Nat.find_min' _ (by rw [stepTime_zero]; simp [thresh, ht₀_pos.le])
  -- Collect nonempty bucket lists in increasing order of `r ∈ Fin (γ + 1)`.
  let rawBlock : ℕ → List V := fun r ↦
    ((List.finRange n).filter (fun i ↦ decide (bucket i = r))).map σ₀.order
  let activeRs : List ℕ := (List.range (γ + 1)).filter (fun r ↦ !(rawBlock r).isEmpty)
  have hactive_ne : activeRs ≠ [] := by
    intro hnil
    have h0mem : 0 ∈ activeRs := by
      refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.zero_lt_succ γ), ?_⟩
      have hi0 : (⟨0, by omega⟩ : Fin n) ∈
          (List.finRange n).filter (fun i ↦ decide (bucket i = 0)) :=
        List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hbucket_zero⟩
      have hne0 : rawBlock 0 ≠ [] := by
        intro hemp
        have hmem : σ₀.order ⟨0, by omega⟩ ∈ rawBlock 0 :=
          List.mem_map.mpr ⟨⟨0, by omega⟩, hi0, rfl⟩
        rw [hemp] at hmem
        cases hmem
      simp [hne0]
    rw [hnil] at h0mem
    cases h0mem
  set m : ℕ := activeRs.length
  have hm_pos : 0 < m := List.length_pos_of_ne_nil hactive_ne
  let B : Fin m → List V := fun q ↦ rawBlock (activeRs[q.val]'q.isLt)
  have hB_ne : ∀ q : Fin m, B q ≠ [] := fun q ↦ by
    have hmem : activeRs[q.val]'q.isLt ∈ activeRs := List.getElem_mem _
    have hfilt := (List.mem_filter.mp hmem).2
    simpa [B] using hfilt
  let ends : Fin m → V := fun q ↦ (B q).getLast (hB_ne q)
  have hlast : ∀ q : Fin m, (B q).getLast? = some (ends q) := fun q ↦
    List.getLast?_eq_some_getLast (hB_ne q)
  -- Flattening the nonempty blocks reproduces `List.ofFn σ₀.order` exactly.
  have hflat : (List.ofFn B).flatten = List.ofFn σ₀.order := by
    have hstep_all : ∀ (Rlim : ℕ),
        ((List.range Rlim).filter (fun r ↦ !(rawBlock r).isEmpty)).flatMap rawBlock =
          ((List.finRange n).filter (fun i ↦ decide (bucket i < Rlim))).map σ₀.order := by
      intro Rlim
      induction Rlim with
      | zero => simp [rawBlock]
      | succ Rlim ih =>
        rw [List.range_succ, List.filter_append, List.flatMap_append, ih]
        have hpart : (List.finRange n).filter (fun i ↦ decide (bucket i < Rlim + 1)) =
            (List.finRange n).filter (fun i ↦ decide (bucket i < Rlim)) ++
            (List.finRange n).filter (fun i ↦ decide (bucket i = Rlim)) := by
          -- Prove directly by monotonicity of `bucket`.
          have hgen : ∀ (l : List (Fin n)), l.Pairwise (· ≤ ·) →
              l.filter (fun i ↦ decide (bucket i < Rlim + 1)) =
              l.filter (fun i ↦ decide (bucket i < Rlim)) ++
              l.filter (fun i ↦ decide (bucket i = Rlim)) := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons a tl ihl =>
              intro hpw
              obtain ⟨ha, htl⟩ := List.pairwise_cons.mp hpw
              rw [List.filter_cons, List.filter_cons, List.filter_cons]
              by_cases hlt : bucket a < Rlim
              · have hlt1 : bucket a < Rlim + 1 := by omega
                have hne : bucket a ≠ Rlim := by omega
                rw [decide_eq_true hlt1, decide_eq_true hlt, decide_eq_false hne]
                simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, ihl htl]
              · by_cases heq : bucket a = Rlim
                · have hlt1 : bucket a < Rlim + 1 := by omega
                  have hnil : tl.filter (fun i ↦ decide (bucket i < Rlim)) = [] := by
                    rw [List.filter_eq_nil_iff]
                    intro x hx
                    have hle : bucket a ≤ bucket x := hbucket_mono (ha x hx)
                    simp [show ¬ bucket x < Rlim by omega]
                  rw [decide_eq_true hlt1, decide_eq_false hlt, decide_eq_true heq]
                  simp only [Bool.false_eq_true, ↓reduceIte, hnil, List.nil_append, ihl htl]
                · have hge : ¬ bucket a < Rlim + 1 := by omega
                  rw [decide_eq_false hge, decide_eq_false hlt, decide_eq_false heq]
                  simp only [Bool.false_eq_true, ↓reduceIte, ihl htl]
          have hpw_fr : (List.finRange n).Pairwise (· ≤ ·) :=
            List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
              simp only [List.getElem_finRange]
              exact Fin.mk_le_mk.mpr hij.le
          exact hgen (List.finRange n) hpw_fr
        rw [hpart, List.map_append]
        by_cases hemp : (rawBlock Rlim).isEmpty
        · have hnil : rawBlock Rlim = [] := List.isEmpty_iff.mp hemp
          rw [List.filter_singleton, hemp, Bool.not_true, Bool.cond_false, List.flatMap_nil,
            List.append_nil]
          change _ = _ ++ rawBlock Rlim
          rw [hnil, List.append_nil]
        · have hfalse : (rawBlock Rlim).isEmpty = false := Bool.eq_false_iff.mpr hemp
          rw [List.filter_singleton, hfalse, Bool.not_false, Bool.cond_true, List.flatMap_singleton]
    have hfull : (List.finRange n).filter (fun i ↦ decide (bucket i < γ + 1)) =
        List.finRange n := by
      rw [List.filter_eq_self]
      intro i _
      exact decide_eq_true (Nat.lt_succ_of_le (hbucket_le i))
    have hof : (List.ofFn B).flatten = activeRs.flatMap rawBlock := by
      rw [List.flatten_eq_flatMap, List.ofFn_eq_map, List.flatMap_map]
      have hmap : (List.finRange m).map (fun a : Fin m ↦ activeRs[a.val]'a.isLt) = activeRs :=
        List.ext_getElem (by simp [m]) fun i hi1 hi2 ↦ by simp
      conv_rhs => rw [← hmap, List.flatMap_map]
      rfl
    rw [hof]
    change ((List.range (γ + 1)).filter (fun r ↦ !(rawBlock r).isEmpty)).flatMap rawBlock = _
    rw [hstep_all (γ + 1), hfull, List.ofFn_eq_map]
  -- Apply `exists_block_replacement`.
  obtain ⟨σ, hcat, hvt_bound⟩ := exists_block_replacement σ₀ hm_pos B ends hflat hlast
  -- Bound the walk length of each prefix of `B` by `thresh r`.
  have hprefix_walkLen : ∀ q : Fin m,
      walkLen ((List.ofFn fun i : Fin (q.val + 1) ↦ B ⟨i.val, by omega⟩).flatten) ≤
        thresh (activeRs[q.val]'q.isLt) := by
    intro q
    set prefB := (List.ofFn fun i : Fin (q.val + 1) ↦ B ⟨i.val, by omega⟩).flatten
    have hpref_sub : prefB = (List.ofFn σ₀.order).take prefB.length := by
      have hof : List.ofFn B =
          (List.ofFn fun i : Fin (q.val + 1) ↦ B ⟨i.val, by omega⟩) ++
          (List.ofFn fun i : Fin (m - (q.val + 1)) ↦ B ⟨q.val + 1 + i.val, by omega⟩) := by
        refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
        simp only [List.getElem_ofFn]
        by_cases hiq : i < q.val + 1
        · rw [List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_ofFn]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_ofFn, List.getElem_ofFn]
          congr 1; exact Fin.ext (by dsimp; omega)
      have hsplitB : List.ofFn σ₀.order = prefB ++
          (List.ofFn fun i : Fin (m - (q.val + 1)) ↦ B ⟨q.val + 1 + i.val, by omega⟩).flatten := by
        rw [← hflat, hof, List.flatten_append]
      rw [hsplitB, List.take_left]
    have hpref_pos : 0 < prefB.length := by
      have hne : B q ≠ [] := hB_ne q
      have hmem : B q ∈ List.ofFn (fun i : Fin (q.val + 1) ↦ B ⟨i.val, by omega⟩) :=
        List.mem_ofFn.mpr ⟨⟨q.val, Nat.lt_succ_self _⟩, rfl⟩
      have hv : (B q).head hne ∈ prefB := List.mem_flatten.mpr ⟨B q, hmem, List.head_mem hne⟩
      exact List.length_pos_of_mem hv
    have hpref_le : prefB.length ≤ n := by
      have hlen : (List.ofFn σ₀.order).length = n := List.length_ofFn
      rw [← hlen, hpref_sub, List.length_take]
      exact min_le_right _ _
    -- The last element of `prefB` is in `B q`, so its bucket is `activeRs[q.val]`.
    have hlast_idx : σ₀.order ⟨prefB.length - 1, by omega⟩ ∈ B q := by
      have hget : prefB[prefB.length - 1]'(by omega) = σ₀.order ⟨prefB.length - 1, by omega⟩ := by
        have h1 := List.getElem_of_eq hpref_sub (i := prefB.length - 1) (by omega)
        rw [List.getElem_take, List.getElem_ofFn] at h1
        exact h1
      have hgl : prefB.getLast? = some (ends q) := by
        have hof2 : prefB = (List.ofFn fun i : Fin q.val ↦ B ⟨i.val, by omega⟩).flatten ++ B q := by
          dsimp only [prefB]
          rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
          simp only [Fin.val_castSucc, Fin.val_last]
        rw [hof2, List.getLast?_append_of_ne_nil _ (hB_ne q)]
        exact hlast q
      have hgl2 : prefB[prefB.length - 1]'(by omega) = ends q := by
        rw [List.getLast?_eq_getElem?] at hgl
        rw [List.getElem?_eq_getElem (by omega)] at hgl
        exact Option.some.inj hgl
      rw [← hget, hgl2]
      exact List.getLast_mem (hB_ne q)
    have hstep_eq : walkLen prefB = stepTime σ₀ ⟨prefB.length - 1, by omega⟩ := by
      have hnd : (List.ofFn σ₀.order).Nodup := List.nodup_ofFn.mpr σ₀.order.injective
      have hcov : ∀ v : V, v ∈ List.ofFn σ₀.order := fun v ↦
        List.mem_ofFn.mpr ⟨σ₀.order.symm v, by simp⟩
      have hhd : (List.ofFn σ₀.order).head? = some s := by
        rw [List.head?_eq_getElem?]
        simp only [List.getElem?_ofFn, Fin.mk_zero', dite_eq_ite, Option.ite_none_right_eq_some,
          Option.some.injEq]
        exact ⟨by omega, σ₀.start_eq⟩
      have hreq : routeOfList (List.ofFn σ₀.order) hnd hcov hhd = σ₀ := by
        ext i
        rw [routeOfList_order_apply _ _ _ _ i (by simp), List.getElem_ofFn]
      have hs := stepTime_routeOfList (List.ofFn σ₀.order) hnd hcov hhd ⟨prefB.length - 1, by omega⟩
      rw [hreq] at hs
      rw [hs]
      dsimp only
      rw [Nat.sub_add_cancel hpref_pos, ← hpref_sub]
    rw [hstep_eq]
    have hbuck : bucket ⟨prefB.length - 1, by omega⟩ = activeRs[q.val]'q.isLt := by
      dsimp only [B, rawBlock] at hlast_idx
      obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp hlast_idx
      have hj_eq : j = ⟨prefB.length - 1, by omega⟩ := σ₀.order.injective hjeq
      rw [← hj_eq]
      exact of_decide_eq_true (List.mem_filter.mp hj).2
    rw [← hbuck]
    exact hbucket_spec _
  -- Pointwise bound: `visitTime σ v ≤ (1 + δ) * visitTime σ₀ v + t₀` for all `v : V`.
  have hpointwise : ∀ v : V, visitTime σ v ≤ (1 + δ) * visitTime σ₀ v + t₀ := by
    intro v
    have hv_mem : v ∈ (List.ofFn B).flatten := by
      rw [hflat, List.mem_ofFn]
      exact ⟨σ₀.order.symm v, by simp⟩
    obtain ⟨blk, hblk, hvblk⟩ := List.mem_flatten.mp hv_mem
    obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hblk
    have hle1 := (hvt_bound q v hvblk).trans (hprefix_walkLen q)
    have hbuck_v : bucket (σ₀.order.symm v) = activeRs[q.val]'q.isLt := by
      dsimp only [B, rawBlock] at hvblk
      obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp hvblk
      have hj_eq : j = σ₀.order.symm v := σ₀.order.injective (by simpa using hjeq)
      rw [← hj_eq]
      exact of_decide_eq_true (List.mem_filter.mp hj).2
    rw [← hbuck_v] at hle1
    rcases Nat.eq_zero_or_pos (bucket (σ₀.order.symm v)) with hb0 | hbpos
    · rw [hb0] at hle1
      have hth0 : thresh 0 = t₀ := by simp [thresh]
      rw [hth0] at hle1
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + δ) (visitTime_nonneg σ₀ v)]
    · have hgt := hbucket_gt (σ₀.order.symm v) hbpos
      rw [← visitTime_eq_stepTime_symm] at hgt
      have hth_succ : thresh (bucket (σ₀.order.symm v)) =
          (1 + δ) * thresh (bucket (σ₀.order.symm v) - 1) := by
        dsimp [thresh]
        have heq : bucket (σ₀.order.symm v) = (bucket (σ₀.order.symm v) - 1) + 1 := by omega
        conv_lhs => rw [heq, pow_succ]
        ring
      rw [hth_succ] at hle1
      have hmul : (1 + δ) * thresh (bucket (σ₀.order.symm v) - 1) ≤
          (1 + δ) * visitTime σ₀ v :=
        mul_le_mul_of_nonneg_left hgt.le (by linarith)
      linarith
  -- Bound the number of blocks `m ≤ γ + 1 ≤ ⌈(16 / ε) * Real.log n⌉₊ + 2`.
  have hm_bound : m ≤ ⌈(16 / ε) * Real.log n⌉₊ + 2 := by
    have hm_le_γ : m ≤ γ + 1 := by
      calc m = activeRs.length := rfl
        _ ≤ (List.range (γ + 1)).length := List.length_filter_le _ _
        _ = γ + 1 := List.length_range
    have hγ_le : γ ≤ ⌈(16 / ε) * Real.log n⌉₊ := by
      refine Nat.ceil_mono ?_
      have hlog_lb : δ / 2 ≤ Real.log (1 + δ) := half_le_log_one_add hδ0.le (by linarith)
      have harg_le : 2 * (n : ℝ) ^ 2 / δ ≤ (n : ℝ) ^ 4 := by
        have h1 : 2 / δ = 4 / ε := by dsimp [δ]; ring
        have h2 : 4 / ε ≤ 2 * (n : ℝ) := by
          have : 4 / ε = 2 * (2 / ε) := by ring
          linarith
        have h3 : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
          have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith
        have h4 : 2 * (n : ℝ) ^ 2 / δ = (2 / δ) * (n : ℝ) ^ 2 := by ring
        rw [h4, h1]
        nlinarith [sq_nonneg (n : ℝ)]
      have hlog_ub : Real.log (2 * (n : ℝ) ^ 2 / δ) ≤ 4 * Real.log n := by
        calc Real.log (2 * (n : ℝ) ^ 2 / δ)
            ≤ Real.log ((n : ℝ) ^ 4) := Real.log_le_log (by positivity) harg_le
          _ = 4 * Real.log n := by rw [Real.log_pow]; norm_num
      have hdiv_le : Real.log (2 * (n : ℝ) ^ 2 / δ) / Real.log (1 + δ) ≤
          (4 * Real.log n) / (δ / 2) := by
        have hlogn_nn : 0 ≤ Real.log n := by linarith
        have h1 := div_le_div_of_nonneg_right hlog_ub (by linarith : (0 : ℝ) < Real.log (1 + δ)).le
        have h2 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 4 * Real.log n)
          (by positivity : (0 : ℝ) < δ / 2) hlog_lb
        exact h1.trans h2
      have hsimp : (4 * Real.log n) / (δ / 2) = (16 / ε) * Real.log n := by
        dsimp [δ]; field_simp; ring
      linarith
    omega
  -- Apply symmetric gauge triangle inequality to bound `N (visitTime σ)`.
  refine ⟨m, σ, hm_bound, hcat, fun σ' ↦ ?_⟩
  have hsingle_le : R * N (Pi.single vstar (1 : ℝ)) ≤ N (visitTime σ₀) := by
    have habs : |R • Pi.single vstar (1 : ℝ)| ≤ |visitTime σ₀| := by
      intro u
      simp only [Pi.abs_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases huv : u = vstar
      · subst huv
        simp only [↓reduceIte, mul_one, abs_of_nonneg hR_nonneg,
          abs_of_nonneg (visitTime_nonneg σ₀ _)]
        exact dist_start_le_visitTime σ₀ _
      · simp [huv]
    calc R * N (Pi.single vstar (1 : ℝ))
        = ‖R‖ * N (Pi.single vstar (1 : ℝ)) := by rw [Real.norm_eq_abs, abs_of_nonneg hR_nonneg]
      _ = N (R • Pi.single vstar (1 : ℝ)) := (map_smul_eq_mul N R _).symm
      _ ≤ N (visitTime σ₀) := hN.apply_le_of_abs_le habs
  have hdom : |visitTime σ| ≤ |(1 + δ) • visitTime σ₀ + t₀ • (fun _ : V ↦ (1 : ℝ))| := by
    intro v
    simp only [Pi.abs_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    have hnn_rhs : 0 ≤ (1 + δ) * visitTime σ₀ v + t₀ :=
      add_nonneg (mul_nonneg (by linarith) (visitTime_nonneg σ₀ v)) ht₀_pos.le
    rw [abs_of_nonneg (visitTime_nonneg σ v), abs_of_nonneg hnn_rhs]
    exact hpointwise v
  have hN_le : N (visitTime σ) ≤ (1 + ε) * N (visitTime σ₀) := by
    calc N (visitTime σ)
        ≤ N ((1 + δ) • visitTime σ₀ + t₀ • (fun _ : V ↦ (1 : ℝ))) :=
          hN.apply_le_of_abs_le hdom
      _ ≤ N ((1 + δ) • visitTime σ₀) + N (t₀ • (fun _ : V ↦ (1 : ℝ))) :=
          map_add_le_add N _ _
      _ = (1 + δ) * N (visitTime σ₀) + t₀ * N (fun _ : V ↦ (1 : ℝ)) := by
          rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith), abs_of_nonneg ht₀_pos.le]
      _ ≤ (1 + δ) * N (visitTime σ₀) + t₀ * ((n : ℝ) * N (Pi.single vstar (1 : ℝ))) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (seminorm_const_one_le hN vstar) ht₀_pos.le)
      _ = (1 + δ) * N (visitTime σ₀) + δ * (R * N (Pi.single vstar (1 : ℝ))) := by
          dsimp [t₀]; field_simp
      _ ≤ (1 + δ) * N (visitTime σ₀) + δ * N (visitTime σ₀) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hsingle_le hδ0.le)
      _ = (1 + ε) * N (visitTime σ₀) := by dsimp [δ]; ring
  exact hN_le.trans (mul_le_mul_of_nonneg_left (hσ₀_min σ') (by linarith))

/-- **Lemma ([AW03], `main.tex:372-381`)**: For any finite pseudometric space with `2 ≤ |V|`,
any `1 ≤ p ≤ ∞`, and any `0 < ε ≤ 1`, $L_p$-TSP can be `(1 + ε)`-approximated by a concatenation
of at most `⌈(16 / ε) * Real.log |V|⌉₊ + 2` (i.e., $O(\log n \cdot \varepsilon^{-1})$) shortest
TSP paths. -/
theorem lemma_AW03_lpTSP_path_concat {s : V} (hn : 2 ≤ Fintype.card V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (m : ℕ) (σ : Route V s),
      m ≤ ⌈(16 / ε) * Real.log (Fintype.card V)⌉₊ + 2 ∧
      IsShortestPathConcatenation m σ ∧
      lpCost p σ ≤ (1 + ε) * optLp p s := by
  obtain ⟨m, σ, hm, hcat, happrox⟩ :=
    symmetricNorm_approx_by_shortest_paths hn hε0 hε1 (isSymmetricGauge_lpSeminorm p)
  obtain ⟨σopt, hopt, _⟩ := exists_optLp p s
  refine ⟨m, σ, hm, hcat, ?_⟩
  rw [← hopt, lpCost_eq_lpSeminorm, lpCost_eq_lpSeminorm]
  exact happrox σopt

end PathConcat

end Papers.arxiv_2107_10454
