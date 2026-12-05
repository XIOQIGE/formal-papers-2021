module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Bekos, Martin Gronemann,
   Chrysanthi N. Raftopoulou, "On the Queue Number of Planar Graphs", arXiv:2106.08003,
   https://arxiv.org/abs/2106.08003. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import Papers.arxiv_2106_08003.PlanarTriangulation

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases

/-!
# BFS Vertical Paths and Non-Crossing Property `(P.8)`

This module builds BFS vertical paths and Property `(P.8)` for the planar tripod decomposition in
Section 4.3 (`sec:planar-refine`) of Bekos, Gronemann, and Raftopoulou, *On the Queue Number of
Planar Graphs* (`arXiv:2106.08003`):

## Main definitions

* `Papers.arxiv_2106_08003.bfsParent`, `Papers.arxiv_2106_08003.bfsChain`,
  `Papers.arxiv_2106_08003.bfsExit`, `Papers.arxiv_2106_08003.bfsDownPath`: canonical parent
  map, upward BFS root-chain, first boundary exit vertex, and strictly interior downward vertical
  path inside a BFS spanning tree `G.IsBFSTree T_bfs root`.

## Main results

* `Papers.arxiv_2106_08003.bfsParent_unique`: uniqueness of the BFS-tree parent of any vertex.
* `Papers.arxiv_2106_08003.bfsDownPath_disjoint_of_exit_ne`: interior vertical paths with
  distinct boundary exits are pairwise vertex-disjoint.
* `Papers.arxiv_2106_08003.no_crossing_edges_of_tripod`: Property `(P.8)` (`prp:t_xing_edges`,
  `main.tex:446`): no two crossing inter-layer edges `(u_p, v_q)` and `(u_q, v_p)` can occur
  between two vertical paths of a tripod in a Wagner-planar graph (via an explicit `K_{3,3}`
  minor contradiction).
-/

public section

namespace Papers.arxiv_2106_08003

open Equiv Equiv.Perm SimpleGraph

/-! ### 1. BFS Parents, Upward Root Chains, and Boundary Exit Vertical Paths -/

section BFSVertical

variable {V : Type*} {G T_bfs : SimpleGraph V} {root : V}

/-- Every vertex at positive distance in a BFS tree has a **unique** tree parent at distance one
smaller. -/
theorem bfsParent_unique (hBFS : G.IsBFSTree T_bfs root) {v p₁ p₂ : V}
    (h₁ : T_bfs.Adj p₁ v) (h₂ : T_bfs.Adj p₂ v)
    (hd₁ : G.dist root p₁ + 1 = G.dist root v)
    (hd₂ : G.dist root p₂ + 1 = G.dist root v) : p₁ = p₂ := by
  classical
  have hTconn : T_bfs.Connected := hBFS.isTree.connected
  obtain ⟨w₁, hw₁_p, hw₁_len⟩ := hTconn.exists_path_of_dist root p₁
  obtain ⟨w₂, hw₂_p, hw₂_len⟩ := hTconn.exists_path_of_dist root p₂
  have hnot_mem : ∀ {p : V} (w : T_bfs.Walk root p),
      w.length = T_bfs.dist root p → G.dist root p + 1 = G.dist root v →
      v ∉ w.support := by
    intro p w hlen hdp hv
    have h1 : T_bfs.dist root v ≤ (w.takeUntil v hv).length := T_bfs.dist_le _
    have h2 : (w.takeUntil v hv).length ≤ w.length := Walk.length_takeUntil_le_length w hv
    have hv_eq := hBFS.dist_eq v
    have hp_eq := hBFS.dist_eq p
    omega
  have hv₁ : v ∉ w₁.support := hnot_mem w₁ hw₁_len hd₁
  have hv₂ : v ∉ w₂.support := hnot_mem w₂ hw₂_len hd₂
  have hp₁ : (w₁.concat h₁).IsPath := hw₁_p.concat hv₁ h₁
  have hp₂ : (w₂.concat h₂).IsPath := hw₂_p.concat hv₂ h₂
  obtain ⟨_, _, huniq⟩ := hBFS.isTree.existsUnique_path root v
  have hweq : w₁.concat h₁ = w₂.concat h₂ := (huniq _ hp₁).trans (huniq _ hp₂).symm
  have hsup := congrArg Walk.support hweq
  rw [Walk.support_concat, Walk.support_concat] at hsup
  have hpen : w₁.support = w₂.support := by
    simpa [List.concat_eq_append] using hsup
  have he₁ := Walk.getLast_support w₁
  have he₂ := Walk.getLast_support w₂
  rw [← he₁, ← he₂]
  simp [hpen]

/-- Canonical BFS-tree parent of `v` (returning `root` at `v = root`). -/
noncomputable def bfsParent (hBFS : G.IsBFSTree T_bfs root) (v : V) : V :=
  if h : G.dist root v = 0 then root
  else Classical.choose
    (hBFS.exists_parent_of_dist_eq_succ (v := v) (n := G.dist root v - 1) (by omega))

theorem bfsParent_root (hBFS : G.IsBFSTree T_bfs root) : bfsParent hBFS root = root := by
  simp [bfsParent]

theorem bfsParent_adj (hBFS : G.IsBFSTree T_bfs root) {v : V} (hv : v ≠ root) :
    T_bfs.Adj (bfsParent hBFS v) v := by
  have hpos : G.dist root v ≠ 0 := fun h ↦
    hv (((hBFS.connected root v).dist_eq_zero_iff.mp h).symm)
  dsimp only [bfsParent]
  rw [dite_eq_right hpos]
  exact (Classical.choose_spec
    (hBFS.exists_parent_of_dist_eq_succ (v := v) (n := G.dist root v - 1) (by omega))).1

theorem bfsParent_dist (hBFS : G.IsBFSTree T_bfs root) {v : V} (hv : v ≠ root) :
    G.dist root (bfsParent hBFS v) + 1 = G.dist root v := by
  have hpos : G.dist root v ≠ 0 := fun h ↦
    hv (((hBFS.connected root v).dist_eq_zero_iff.mp h).symm)
  dsimp only [bfsParent]
  rw [dite_eq_right hpos]
  have hd := (Classical.choose_spec
    (hBFS.exists_parent_of_dist_eq_succ (v := v) (n := G.dist root v - 1) (by omega))).2
  omega

theorem bfsParent_eq_of_adj (hBFS : G.IsBFSTree T_bfs root) {v p : V}
    (hadj : T_bfs.Adj p v) (hd : G.dist root p + 1 = G.dist root v) :
    bfsParent hBFS v = p := by
  have hv : v ≠ root := fun h ↦ by subst h; simp at hd
  exact bfsParent_unique hBFS (bfsParent_adj hBFS hv) hadj (bfsParent_dist hBFS hv) hd

/-- Auxiliary recursion building the upward BFS chain of length `k + 1` starting at `v`. -/
noncomputable def bfsChainAux (hBFS : G.IsBFSTree T_bfs root) : ℕ → V → List V
  | 0, v => [v]
  | k + 1, v => v :: bfsChainAux hBFS k (bfsParent hBFS v)

/-- The upward BFS-tree path `[v, parent(v), …, root]` from `v` to `root`. -/
noncomputable def bfsChain (hBFS : G.IsBFSTree T_bfs root) (v : V) : List V :=
  bfsChainAux hBFS (G.dist root v) v

theorem bfsChainAux_length (hBFS : G.IsBFSTree T_bfs root) (k : ℕ) (v : V) :
    (bfsChainAux hBFS k v).length = k + 1 := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simp [bfsChainAux, ih]

theorem bfsChain_length (hBFS : G.IsBFSTree T_bfs root) (v : V) :
    (bfsChain hBFS v).length = G.dist root v + 1 :=
  bfsChainAux_length hBFS (G.dist root v) v

theorem bfsChain_ne_nil (hBFS : G.IsBFSTree T_bfs root) (v : V) : bfsChain hBFS v ≠ [] := by
  intro h; have := bfsChain_length hBFS v; rw [h] at this; simp at this

theorem bfsChainAux_getElem_zero (hBFS : G.IsBFSTree T_bfs root) (k : ℕ) (v : V) :
    (bfsChainAux hBFS k v)[0]'(by rw [bfsChainAux_length]; omega) = v := by
  cases k <;> rfl

theorem self_mem_bfsChain (hBFS : G.IsBFSTree T_bfs root) (v : V) : v ∈ bfsChain hBFS v := by
  have h0 : 0 < (bfsChain hBFS v).length := by rw [bfsChain_length]; omega
  exact List.mem_iff_getElem.mpr ⟨0, h0, bfsChainAux_getElem_zero hBFS (G.dist root v) v⟩

theorem bfsChainAux_getElem_dist (hBFS : G.IsBFSTree T_bfs root) :
    ∀ (k : ℕ) (v : V), G.dist root v = k →
      ∀ (i : ℕ) (hi : i < (bfsChainAux hBFS k v).length),
        G.dist root ((bfsChainAux hBFS k v)[i]'hi) = k - i := by
  intro k
  induction k with
  | zero =>
    intro v hv i hi
    have hi0 : i = 0 := by simp [bfsChainAux] at hi; omega
    subst hi0; simpa [bfsChainAux] using hv
  | succ k ih =>
    intro v hv i hi
    have hvne : v ≠ root := fun h ↦ by subst h; simp at hv
    cases i with
    | zero => simpa [bfsChainAux] using hv
    | succ i =>
      have hdp : G.dist root (bfsParent hBFS v) = k := by
        have := bfsParent_dist hBFS hvne; omega
      have hi' : i < (bfsChainAux hBFS k (bfsParent hBFS v)).length := by
        simpa [bfsChainAux] using hi
      have hrec := ih (bfsParent hBFS v) hdp i hi'
      simpa [bfsChainAux] using hrec

theorem bfsChain_getElem_dist (hBFS : G.IsBFSTree T_bfs root) (v : V)
    (i : ℕ) (hi : i < (bfsChain hBFS v).length) :
    G.dist root ((bfsChain hBFS v)[i]'hi) = G.dist root v - i :=
  bfsChainAux_getElem_dist hBFS (G.dist root v) v rfl i hi

theorem bfsChainAux_getElem_adj (hBFS : G.IsBFSTree T_bfs root) :
    ∀ (k : ℕ) (v : V), G.dist root v = k →
      ∀ (i : ℕ) (hi : i + 1 < (bfsChainAux hBFS k v).length),
        T_bfs.Adj ((bfsChainAux hBFS k v)[i]'(by omega)) ((bfsChainAux hBFS k v)[i + 1]'hi) := by
  intro k
  induction k with
  | zero => intro v _ i hi; simp [bfsChainAux] at hi
  | succ k ih =>
    intro v hv i hi
    have hvne : v ≠ root := fun h ↦ by subst h; simp at hv
    cases i with
    | zero =>
      simp only [bfsChainAux, List.getElem_cons_zero, List.getElem_cons_succ,
        bfsChainAux_getElem_zero]
      exact (bfsParent_adj hBFS hvne).symm
    | succ i =>
      have hdp : G.dist root (bfsParent hBFS v) = k := by
        have := bfsParent_dist hBFS hvne; omega
      have hi' : i + 1 < (bfsChainAux hBFS k (bfsParent hBFS v)).length := by
        simpa [bfsChainAux] using hi
      simpa [bfsChainAux] using ih (bfsParent hBFS v) hdp i hi'

theorem bfsChain_getElem_adj (hBFS : G.IsBFSTree T_bfs root) (v : V)
    (i : ℕ) (hi : i + 1 < (bfsChain hBFS v).length) :
    T_bfs.Adj ((bfsChain hBFS v)[i]'(by omega)) ((bfsChain hBFS v)[i + 1]'hi) :=
  bfsChainAux_getElem_adj hBFS (G.dist root v) v rfl i hi

theorem bfsChain_getLast_eq_root (hBFS : G.IsBFSTree T_bfs root) (v : V) :
    (bfsChain hBFS v)[G.dist root v]'(by rw [bfsChain_length]; omega) = root := by
  have hd := bfsChain_getElem_dist hBFS v (G.dist root v) (by rw [bfsChain_length]; omega)
  simp only [Nat.sub_self] at hd
  exact ((hBFS.connected root _).dist_eq_zero_iff.mp hd).symm

theorem root_mem_bfsChain (hBFS : G.IsBFSTree T_bfs root) (v : V) : root ∈ bfsChain hBFS v :=
  List.mem_iff_getElem.mpr
    ⟨G.dist root v, by rw [bfsChain_length]; omega, bfsChain_getLast_eq_root hBFS v⟩

theorem bfsChain_dist_le (hBFS : G.IsBFSTree T_bfs root) {v z : V} (hz : z ∈ bfsChain hBFS v) :
    G.dist root z ≤ G.dist root v := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  rw [bfsChain_getElem_dist hBFS v i hi]
  omega

theorem bfsChain_nodup (hBFS : G.IsBFSTree T_bfs root) (v : V) : (bfsChain hBFS v).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  change (bfsChain hBFS v)[i]'hi = (bfsChain hBFS v)[j]'hj at heq
  have hdi := bfsChain_getElem_dist hBFS v i hi
  have hdj := bfsChain_getElem_dist hBFS v j hj
  have hlen := bfsChain_length hBFS v
  have hi' : i ≤ G.dist root v := by omega
  have hj' : j ≤ G.dist root v := by omega
  rw [heq, hdj] at hdi
  exact Fin.ext (show i = j by omega)

theorem bfsChain_dist_inj (hBFS : G.IsBFSTree T_bfs root) {v x y : V}
    (hx : x ∈ bfsChain hBFS v) (hy : y ∈ bfsChain hBFS v)
    (hd : G.dist root x = G.dist root y) : x = y := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have hdi := bfsChain_getElem_dist hBFS v i hi
  have hdj := bfsChain_getElem_dist hBFS v j hj
  have hlen := bfsChain_length hBFS v
  have hij : i = j := by omega
  subst hij; rfl

theorem bfsChain_exists_of_dist_le (hBFS : G.IsBFSTree T_bfs root) (v : V) {d : ℕ}
    (hd : d ≤ G.dist root v) : ∃ z ∈ bfsChain hBFS v, G.dist root z = d := by
  have hi : G.dist root v - d < (bfsChain hBFS v).length := by rw [bfsChain_length]; omega
  refine ⟨(bfsChain hBFS v)[G.dist root v - d]'hi, List.getElem_mem hi, ?_⟩
  rw [bfsChain_getElem_dist hBFS v _ hi]
  omega

theorem bfsChainAux_drop_eq (hBFS : G.IsBFSTree T_bfs root) :
    ∀ (k : ℕ) (v : V), G.dist root v = k →
      ∀ (i : ℕ) (hi : i < (bfsChainAux hBFS k v).length),
        (bfsChainAux hBFS k v).drop i = bfsChain hBFS ((bfsChainAux hBFS k v)[i]'hi) := by
  intro k
  induction k with
  | zero =>
    intro v hv i hi
    have hi0 : i = 0 := by simp [bfsChainAux] at hi; omega
    subst hi0
    simp [bfsChain, hv, bfsChainAux]
  | succ k ih =>
    intro v hv i hi
    have hvne : v ≠ root := fun h ↦ by subst h; simp at hv
    cases i with
    | zero => simp [bfsChain, hv, bfsChainAux]
    | succ i =>
      have hdp : G.dist root (bfsParent hBFS v) = k := by
        have := bfsParent_dist hBFS hvne; omega
      have hi' : i < (bfsChainAux hBFS k (bfsParent hBFS v)).length := by
        simpa [bfsChainAux] using hi
      simpa [bfsChainAux] using ih (bfsParent hBFS v) hdp i hi'

theorem bfsChain_drop_eq (hBFS : G.IsBFSTree T_bfs root) (v : V)
    (i : ℕ) (hi : i < (bfsChain hBFS v).length) :
    (bfsChain hBFS v).drop i = bfsChain hBFS ((bfsChain hBFS v)[i]'hi) :=
  bfsChainAux_drop_eq hBFS (G.dist root v) v rfl i hi

theorem bfsChain_subset_of_mem (hBFS : G.IsBFSTree T_bfs root) {v u : V}
    (hu : u ∈ bfsChain hBFS v) : ∀ ⦃z : V⦄, z ∈ bfsChain hBFS u → z ∈ bfsChain hBFS v := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  intro z hz
  rw [← bfsChain_drop_eq hBFS v i hi] at hz
  exact List.mem_of_mem_drop hz

theorem bfsParent_mem_bfsChain (hBFS : G.IsBFSTree T_bfs root) {v u : V}
    (hu : u ∈ bfsChain hBFS v) (hne : u ≠ root) : bfsParent hBFS u ∈ bfsChain hBFS v := by
  apply bfsChain_subset_of_mem hBFS hu
  have hpos : 0 < G.dist root u := by
    by_contra h0
    have hzd : G.dist root u = 0 := by omega
    exact hne (((hBFS.connected root u).dist_eq_zero_iff.mp hzd).symm)
  have h1 : 1 < (bfsChain hBFS u).length := by rw [bfsChain_length]; omega
  have haux : ∀ (d : ℕ) (hd : 0 < d),
      (bfsChainAux hBFS d u)[1]'(by rw [bfsChainAux_length]; omega) = bfsParent hBFS u := by
    intro d hd
    cases d with
    | zero => omega
    | succ d' => simp [bfsChainAux, bfsChainAux_getElem_zero]
  have heq : (bfsChain hBFS u)[1]'h1 = bfsParent hBFS u := haux (G.dist root u) hpos
  exact heq ▸ List.getElem_mem h1

theorem bfsChain_ge_connected (hBFS : G.IsBFSTree T_bfs root) (v : V) {d : ℕ}
    (hd : d ≤ G.dist root v) :
    (G.induce {z : V | z ∈ bfsChain hBFS v ∧ d ≤ G.dist root z}).Connected := by
  let S : Set V := {z : V | z ∈ bfsChain hBFS v ∧ d ≤ G.dist root z}
  have hvS : v ∈ S := ⟨self_mem_bfsChain hBFS v, hd⟩
  have hreach_idx : ∀ (i : ℕ) (hi : i < (bfsChain hBFS v).length)
      (hdi : d ≤ G.dist root ((bfsChain hBFS v)[i]'hi)),
      (G.induce S).Reachable ⟨v, hvS⟩
        ⟨(bfsChain hBFS v)[i]'hi, ⟨List.getElem_mem hi, hdi⟩⟩ := by
    intro i
    induction i with
    | zero =>
      intro hi hdi
      have h0 : (bfsChain hBFS v)[0]'hi = v := bfsChainAux_getElem_zero hBFS (G.dist root v) v
      have hsub : (⟨v, hvS⟩ : S) = ⟨(bfsChain hBFS v)[0]'hi, ⟨List.getElem_mem hi, hdi⟩⟩ :=
        Subtype.ext h0.symm
      rw [hsub]
    | succ i ih =>
      intro hi hdi
      have hi0 : i < (bfsChain hBFS v).length := by omega
      have hdi0 : d ≤ G.dist root ((bfsChain hBFS v)[i]'hi0) := by
        rw [bfsChain_getElem_dist hBFS v i hi0]
        rw [bfsChain_getElem_dist hBFS v (i + 1) hi] at hdi
        omega
      have hadj : (G.induce S).Adj
          ⟨(bfsChain hBFS v)[i]'hi0, ⟨List.getElem_mem hi0, hdi0⟩⟩
          ⟨(bfsChain hBFS v)[i + 1]'hi, ⟨List.getElem_mem hi, hdi⟩⟩ :=
        hBFS.le (bfsChain_getElem_adj hBFS v i hi)
      exact (ih hi0 hdi0).trans hadj.reachable
  rw [connected_iff]
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨v, hvS⟩⟩⟩
  obtain ⟨ix, hix, hx_eq⟩ := List.getElem_of_mem hx.1
  obtain ⟨iy, hiy, hy_eq⟩ := List.getElem_of_mem hy.1
  have hrx : (G.induce S).Reachable ⟨v, hvS⟩ ⟨x, hx⟩ := by
    have h1 := hreach_idx ix hix (hx_eq ▸ hx.2)
    have hsub : (⟨(bfsChain hBFS v)[ix]'hix, ⟨List.getElem_mem hix, hx_eq ▸ hx.2⟩⟩ : S) =
        ⟨x, hx⟩ := Subtype.ext hx_eq
    exact hsub ▸ h1
  have hry : (G.induce S).Reachable ⟨v, hvS⟩ ⟨y, hy⟩ := by
    have h1 := hreach_idx iy hiy (hy_eq ▸ hy.2)
    have hsub : (⟨(bfsChain hBFS v)[iy]'hiy, ⟨List.getElem_mem hiy, hy_eq ▸ hy.2⟩⟩ : S) =
        ⟨y, hy⟩ := Subtype.ext hy_eq
    exact hsub ▸ h1
  exact hrx.symm.trans hry

theorem bfsBall_connected (hBFS : G.IsBFSTree T_bfs root) {i : ℕ} (hi : 0 < i) :
    (G.induce {z : V | G.dist root z < i}).Connected := by
  let S : Set V := {z : V | G.dist root z < i}
  have hrootS : root ∈ S := by simpa [S] using hi
  have hreach_root : ∀ (k : ℕ) (z : V) (hz : G.dist root z = k) (hki : k < i),
      (G.induce S).Reachable ⟨root, hrootS⟩ ⟨z, by simp [S, hz, hki]⟩ := by
    intro k
    induction k with
    | zero =>
      intro z hz _
      have hzr : z = root := ((hBFS.connected root z).dist_eq_zero_iff.mp hz).symm
      subst hzr; exact Reachable.refl _
    | succ k ih =>
      intro z hz hki
      have hzne : z ≠ root := fun h ↦ by subst h; simp at hz
      have hdp : G.dist root (bfsParent hBFS z) = k := by
        have := bfsParent_dist hBFS hzne; omega
      have hparS : bfsParent hBFS z ∈ S := by simp [S, hdp]; omega
      have hadj : (G.induce S).Adj ⟨bfsParent hBFS z, hparS⟩ ⟨z, by simp [S, hz, hki]⟩ :=
        hBFS.le (bfsParent_adj hBFS hzne)
      exact (ih (bfsParent hBFS z) hdp (by omega)).trans hadj.reachable
  rw [connected_iff]
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨root, hrootS⟩⟩⟩
  exact (hreach_root _ x rfl hx).symm.trans (hreach_root _ y rfl hy)

/-! #### First boundary exit and downward interior vertical paths -/

private theorem bfsExit_exists (hBFS : G.IsBFSTree T_bfs root) (B : Set V) (hroot : root ∈ B)
    (v : V) : ∃ m : ℕ, ∃ h : m < (bfsChain hBFS v).length, (bfsChain hBFS v)[m]'h ∈ B :=
  ⟨G.dist root v, by rw [bfsChain_length]; omega,
    by rw [bfsChain_getLast_eq_root hBFS v]; exact hroot⟩

/-- Least index along `bfsChain hBFS v` landing in `B` (exists since `root ∈ B`). -/
noncomputable def bfsExitIdx (hBFS : G.IsBFSTree T_bfs root) (B : Set V) (hroot : root ∈ B)
    (v : V) : ℕ :=
  @Nat.find (fun m : ℕ ↦ ∃ h : m < (bfsChain hBFS v).length, (bfsChain hBFS v)[m]'h ∈ B)
    (Classical.decPred _) (bfsExit_exists hBFS B hroot v)

theorem bfsExitIdx_lt (hBFS : G.IsBFSTree T_bfs root) (B : Set V) (hroot : root ∈ B) (v : V) :
    bfsExitIdx hBFS B hroot v < (bfsChain hBFS v).length :=
  (@Nat.find_spec (fun m : ℕ ↦ ∃ h : m < (bfsChain hBFS v).length, (bfsChain hBFS v)[m]'h ∈ B)
    (Classical.decPred _) (bfsExit_exists hBFS B hroot v)).1

/-- The first vertex of `B` reached while ascending `bfsChain hBFS v` from `v` toward `root`. -/
noncomputable def bfsExit (hBFS : G.IsBFSTree T_bfs root) (B : Set V) (hroot : root ∈ B) (v : V) :
    V :=
  (bfsChain hBFS v)[bfsExitIdx hBFS B hroot v]'(bfsExitIdx_lt hBFS B hroot v)

theorem bfsExit_eq_getElem (hBFS : G.IsBFSTree T_bfs root) (B : Set V) (hroot : root ∈ B) (v : V) :
    bfsExit hBFS B hroot v =
      (bfsChain hBFS v)[bfsExitIdx hBFS B hroot v]'(bfsExitIdx_lt hBFS B hroot v) := by
  rfl

/-- The strictly interior downward vertical path from (just below) `bfsExit` down to `v`
(empty iff `v ∈ B`). -/
noncomputable def bfsDownPath (hBFS : G.IsBFSTree T_bfs root) (B : Set V) (hroot : root ∈ B)
    (v : V) : List V :=
  ((bfsChain hBFS v).take (bfsExitIdx hBFS B hroot v)).reverse

theorem bfsExit_mem_B (hBFS : G.IsBFSTree T_bfs root) (B : Set V) (hroot : root ∈ B) (v : V) :
    bfsExit hBFS B hroot v ∈ B :=
  (@Nat.find_spec (fun m : ℕ ↦ ∃ h : m < (bfsChain hBFS v).length, (bfsChain hBFS v)[m]'h ∈ B)
    (Classical.decPred _) (bfsExit_exists hBFS B hroot v)).2

theorem bfsExit_mem_bfsChain (hBFS : G.IsBFSTree T_bfs root) (B : Set V) (hroot : root ∈ B)
    (v : V) : bfsExit hBFS B hroot v ∈ bfsChain hBFS v :=
  List.getElem_mem (bfsExitIdx_lt hBFS B hroot v)

theorem bfsChain_not_mem_B_of_lt_exitIdx (hBFS : G.IsBFSTree T_bfs root) (B : Set V)
    (hroot : root ∈ B) (v : V) {i : ℕ} (hi : i < bfsExitIdx hBFS B hroot v) :
    (bfsChain hBFS v)[i]'(lt_trans hi (bfsExitIdx_lt hBFS B hroot v)) ∉ B := by
  intro hmem
  exact @Nat.find_min (fun m : ℕ ↦ ∃ h : m < (bfsChain hBFS v).length, (bfsChain hBFS v)[m]'h ∈ B)
    (Classical.decPred _) (bfsExit_exists hBFS B hroot v) i hi
    ⟨lt_trans hi (bfsExitIdx_lt hBFS B hroot v), hmem⟩

theorem bfsExitIdx_eq_zero_iff (hBFS : G.IsBFSTree T_bfs root) (B : Set V) (hroot : root ∈ B)
    (v : V) : bfsExitIdx hBFS B hroot v = 0 ↔ v ∈ B := by
  constructor
  · intro h0
    have hm := bfsExit_mem_B hBFS B hroot v
    dsimp only [bfsExit] at hm
    have hget : (bfsChain hBFS v)[0]'(by rw [bfsChain_length]; omega) = v :=
      bfsChainAux_getElem_zero hBFS (G.dist root v) v
    simpa [h0, hget] using hm
  · intro hvB
    by_contra hne
    have hpos : 0 < bfsExitIdx hBFS B hroot v := Nat.pos_of_ne_zero hne
    have hnot := bfsChain_not_mem_B_of_lt_exitIdx hBFS B hroot v hpos
    have hget : (bfsChain hBFS v)[0]'(by rw [bfsChain_length]; omega) = v :=
      bfsChainAux_getElem_zero hBFS (G.dist root v) v
    exact hnot (by rwa [hget])

theorem bfsExit_eq_self_of_mem (hBFS : G.IsBFSTree T_bfs root) (B : Set V) (hroot : root ∈ B)
    {v : V} (hv : v ∈ B) : bfsExit hBFS B hroot v = v := by
  have h0 := (bfsExitIdx_eq_zero_iff hBFS B hroot v).mpr hv
  dsimp only [bfsExit]
  simp only [h0]
  exact bfsChainAux_getElem_zero hBFS (G.dist root v) v

theorem bfsDownPath_length (hBFS : G.IsBFSTree T_bfs root) (B : Set V) (hroot : root ∈ B)
    (v : V) : (bfsDownPath hBFS B hroot v).length = bfsExitIdx hBFS B hroot v := by
  have hlt := bfsExitIdx_lt hBFS B hroot v
  simp [bfsDownPath, Nat.min_eq_left (le_of_lt hlt)]

theorem bfsDownPath_eq_nil_iff (hBFS : G.IsBFSTree T_bfs root) (B : Set V) (hroot : root ∈ B)
    (v : V) : bfsDownPath hBFS B hroot v = [] ↔ v ∈ B := by
  rw [← List.length_eq_zero_iff, bfsDownPath_length, bfsExitIdx_eq_zero_iff]

theorem mem_bfsDownPath_iff (hBFS : G.IsBFSTree T_bfs root) (B : Set V) (hroot : root ∈ B)
    (v z : V) :
    z ∈ bfsDownPath hBFS B hroot v ↔
      ∃ (i : ℕ) (hi : i < bfsExitIdx hBFS B hroot v),
        (bfsChain hBFS v)[i]'(lt_trans hi (bfsExitIdx_lt hBFS B hroot v)) = z := by
  have hlt := bfsExitIdx_lt hBFS B hroot v
  rw [bfsDownPath, List.mem_reverse, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < bfsExitIdx hBFS B hroot v := by
      simp only [List.length_take, Nat.min_eq_left (le_of_lt hlt)] at hi; exact hi
    exact ⟨i, hi', by simp⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, by simp [Nat.min_eq_left (le_of_lt hlt), hi], by simp⟩

theorem bfsDownPath_subset_bfsChain (hBFS : G.IsBFSTree T_bfs root) (B : Set V) (hroot : root ∈ B)
    {v z : V} (hz : z ∈ bfsDownPath hBFS B hroot v) : z ∈ bfsChain hBFS v := by
  obtain ⟨i, hi, rfl⟩ := (mem_bfsDownPath_iff hBFS B hroot v z).mp hz
  exact List.getElem_mem _

theorem bfsDownPath_not_mem_B (hBFS : G.IsBFSTree T_bfs root) (B : Set V) (hroot : root ∈ B)
    {v z : V} (hz : z ∈ bfsDownPath hBFS B hroot v) : z ∉ B := by
  obtain ⟨i, hi, rfl⟩ := (mem_bfsDownPath_iff hBFS B hroot v z).mp hz
  exact bfsChain_not_mem_B_of_lt_exitIdx hBFS B hroot v hi

theorem bfsDownPath_nodup (hBFS : G.IsBFSTree T_bfs root) (B : Set V) (hroot : root ∈ B)
    (v : V) : (bfsDownPath hBFS B hroot v).Nodup :=
  List.nodup_reverse.mpr ((bfsChain_nodup hBFS v).take)

theorem bfsDownPath_getElem (hBFS : G.IsBFSTree T_bfs root) (B : Set V) (hroot : root ∈ B)
    (v : V) (i : ℕ) (hi : i < (bfsDownPath hBFS B hroot v).length) :
    (bfsDownPath hBFS B hroot v)[i]'hi =
      (bfsChain hBFS v)[bfsExitIdx hBFS B hroot v - 1 - i]'(by
        have hlt := bfsExitIdx_lt hBFS B hroot v
        have hlen := bfsDownPath_length hBFS B hroot v
        omega) := by
  have hlt := bfsExitIdx_lt hBFS B hroot v
  have hlen := bfsDownPath_length hBFS B hroot v
  simp only [bfsDownPath, List.getElem_reverse, List.getElem_take, List.length_take,
    Nat.min_eq_left (le_of_lt hlt)]

theorem bfsDownPath_isChain_adj (hBFS : G.IsBFSTree T_bfs root) (B : Set V) (hroot : root ∈ B)
    (v : V) : List.IsChain T_bfs.Adj (bfsExit hBFS B hroot v :: bfsDownPath hBFS B hroot v) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hlt := bfsExitIdx_lt hBFS B hroot v
  have hlen := bfsDownPath_length hBFS B hroot v
  cases i with
  | zero =>
    have h0 : 0 < (bfsDownPath hBFS B hroot v).length := by
      simp only [List.length_cons] at hi; omega
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, bfsDownPath_getElem]
    have hm1 : bfsExitIdx hBFS B hroot v - 1 + 1 = bfsExitIdx hBFS B hroot v := by omega
    have hadj := bfsChain_getElem_adj hBFS v (bfsExitIdx hBFS B hroot v - 1) (by omega)
    have hstep : (bfsChain hBFS v)[bfsExitIdx hBFS B hroot v - 1 + 1]'(by omega) =
        bfsExit hBFS B hroot v := by
      dsimp only [bfsExit]; congr 1
    rw [hstep] at hadj
    exact hadj.symm
  | succ i =>
    have hi1 : i + 1 < (bfsDownPath hBFS B hroot v).length := by
      simp only [List.length_cons] at hi; omega
    simp only [List.getElem_cons_succ, bfsDownPath_getElem]
    have hidx : (bfsExitIdx hBFS B hroot v - 1 - (i + 1)) + 1 =
        bfsExitIdx hBFS B hroot v - 1 - i := by omega
    have hadj := bfsChain_getElem_adj hBFS v (bfsExitIdx hBFS B hroot v - 1 - (i + 1)) (by omega)
    have hstep : (bfsChain hBFS v)[bfsExitIdx hBFS B hroot v - 1 - (i + 1) + 1]'(by omega) =
        (bfsChain hBFS v)[bfsExitIdx hBFS B hroot v - 1 - i]'(by omega) := by
      congr 1
    rw [hstep] at hadj
    exact hadj.symm

theorem bfsDownPath_getLast (hBFS : G.IsBFSTree T_bfs root) (B : Set V) (hroot : root ∈ B)
    {v : V} (hv : v ∉ B) :
    (bfsDownPath hBFS B hroot v).getLast (by
      intro h; exact hv ((bfsDownPath_eq_nil_iff hBFS B hroot v).mp h)) = v := by
  have hlen := bfsDownPath_length hBFS B hroot v
  have hne : bfsDownPath hBFS B hroot v ≠ [] := fun h ↦
    hv ((bfsDownPath_eq_nil_iff hBFS B hroot v).mp h)
  have hpos : 0 < bfsExitIdx hBFS B hroot v := by
    have := List.length_pos_of_ne_nil hne; omega
  rw [List.getLast_eq_getElem, bfsDownPath_getElem]
  have h0 : bfsExitIdx hBFS B hroot v - 1 - ((bfsDownPath hBFS B hroot v).length - 1) = 0 := by
    omega
  simp only [h0]
  exact bfsChainAux_getElem_zero hBFS (G.dist root v) v

theorem bfsDownPath_getLastD (hBFS : G.IsBFSTree T_bfs root) (B : Set V) (hroot : root ∈ B)
    (v : V) : (bfsDownPath hBFS B hroot v).getLastD (bfsExit hBFS B hroot v) = v := by
  by_cases hv : v ∈ B
  · have hnil := (bfsDownPath_eq_nil_iff hBFS B hroot v).mpr hv
    rw [hnil, List.getLastD_nil, bfsExit_eq_self_of_mem hBFS B hroot hv]
  · have hne : bfsDownPath hBFS B hroot v ≠ [] := fun h ↦
      hv ((bfsDownPath_eq_nil_iff hBFS B hroot v).mp h)
    have hgl := bfsDownPath_getLast hBFS B hroot hv
    cases h : bfsDownPath hBFS B hroot v with
    | nil => exact (hne h).elim
    | cons a tl =>
      have h1 : (a :: tl).getLastD (bfsExit hBFS B hroot v) = (a :: tl).getLast (by simp) := by
        rw [List.getLastD_cons, List.getLastD_eq_getLast?]
        cases tl with
        | nil => rfl
        | cons b tl' => rw [List.getLast?_eq_some_getLast (by simp), Option.getD_some]; rfl
      simpa [h] using h1.trans (by simpa [h] using hgl)

theorem bfsExit_eq_of_mem_bfsDownPath (hBFS : G.IsBFSTree T_bfs root) (B : Set V) (hroot : root ∈ B)
    {v u : V} (hu : u ∈ bfsDownPath hBFS B hroot v) :
    bfsExit hBFS B hroot u = bfsExit hBFS B hroot v := by
  obtain ⟨i, hi, rfl⟩ := (mem_bfsDownPath_iff hBFS B hroot v u).mp hu
  have hlt := bfsExitIdx_lt hBFS B hroot v
  have hdrop := bfsChain_drop_eq hBFS v i (lt_trans hi hlt)
  set u' := (bfsChain hBFS v)[i]'(lt_trans hi hlt)
  have hidx_eq : bfsExitIdx hBFS B hroot u' = bfsExitIdx hBFS B hroot v - i := by
    have hmem_k : (bfsChain hBFS u')[bfsExitIdx hBFS B hroot v - i]'(by
        rw [← hdrop, List.length_drop]; omega) ∈ B := by
      have hget : (bfsChain hBFS u')[bfsExitIdx hBFS B hroot v - i]'(by
          rw [← hdrop, List.length_drop]; omega) = bfsExit hBFS B hroot v := by
        simp only [← hdrop, List.getElem_drop, bfsExit]
        congr 1; omega
      rw [hget]
      exact bfsExit_mem_B hBFS B hroot v
    have hle : bfsExitIdx hBFS B hroot u' ≤ bfsExitIdx hBFS B hroot v - i :=
      @Nat.find_min' (fun m : ℕ ↦ ∃ h : m < (bfsChain hBFS u').length, (bfsChain hBFS u')[m]'h ∈ B)
        (Classical.decPred _) (bfsExit_exists hBFS B hroot u') (bfsExitIdx hBFS B hroot v - i)
        ⟨by rw [← hdrop, List.length_drop]; omega, hmem_k⟩
    have hge : bfsExitIdx hBFS B hroot v - i ≤ bfsExitIdx hBFS B hroot u' := by
      by_contra hlt'
      have h1 : i + bfsExitIdx hBFS B hroot u' < bfsExitIdx hBFS B hroot v := by omega
      have hnot := bfsChain_not_mem_B_of_lt_exitIdx hBFS B hroot v h1
      have hmem := bfsExit_mem_B hBFS B hroot u'
      have hget : (bfsChain hBFS v)[i + bfsExitIdx hBFS B hroot u']'(lt_trans h1 hlt) =
          bfsExit hBFS B hroot u' := by
        dsimp only [bfsExit]
        simp only [← hdrop, List.getElem_drop]
      exact hnot (hget ▸ hmem)
    omega
  dsimp only [bfsExit]
  simp only [← hdrop, List.getElem_drop, hidx_eq]
  congr 1; omega

theorem bfsDownPath_disjoint_of_exit_ne (hBFS : G.IsBFSTree T_bfs root) (B : Set V)
    (hroot : root ∈ B) {v₁ v₂ : V}
    (hne : bfsExit hBFS B hroot v₁ ≠ bfsExit hBFS B hroot v₂) :
    ∀ z : V, z ∈ bfsDownPath hBFS B hroot v₁ → z ∉ bfsDownPath hBFS B hroot v₂ := by
  intro z hz1 hz2
  have h1 := bfsExit_eq_of_mem_bfsDownPath hBFS B hroot hz1
  have h2 := bfsExit_eq_of_mem_bfsDownPath hBFS B hroot hz2
  exact hne (h1.symm.trans h2)

theorem bfsChain_mem_downPath_of_dist_ge (hBFS : G.IsBFSTree T_bfs root) (B : Set V)
    (hroot : root ∈ B) {v u z : V}
    (hu : u ∈ bfsDownPath hBFS B hroot v) (hz : z ∈ bfsChain hBFS v)
    (hge : G.dist root u ≤ G.dist root z) : z ∈ bfsDownPath hBFS B hroot v := by
  obtain ⟨iu, hiu, rfl⟩ := (mem_bfsDownPath_iff hBFS B hroot v u).mp hu
  obtain ⟨iz, hiz, rfl⟩ := List.getElem_of_mem hz
  have hdu := bfsChain_getElem_dist hBFS v iu (lt_trans hiu (bfsExitIdx_lt hBFS B hroot v))
  have hdz := bfsChain_getElem_dist hBFS v iz hiz
  have hlen := bfsChain_length hBFS v
  have hiz_lt : iz < bfsExitIdx hBFS B hroot v := by omega
  exact (mem_bfsDownPath_iff hBFS B hroot v _).mpr ⟨iz, hiz_lt, rfl⟩

theorem bfsAncestorClosed_union_downPath (hBFS : G.IsBFSTree T_bfs root) (B : Set V)
    (hroot : root ∈ B) (hclosed : ∀ z ∈ B, ∀ w ∈ bfsChain hBFS z, w ∈ B) (v : V) :
    ∀ z ∈ B ∪ {x | x ∈ bfsDownPath hBFS B hroot v},
      ∀ w ∈ bfsChain hBFS z, w ∈ B ∪ {x | x ∈ bfsDownPath hBFS B hroot v} := by
  intro z hz w hw
  rcases hz with hzB | hzP
  · exact Or.inl (hclosed z hzB w hw)
  · obtain ⟨iz, hiz, rfl⟩ := (mem_bfsDownPath_iff hBFS B hroot v z).mp hzP
    have hlt := bfsExitIdx_lt hBFS B hroot v
    have hw_chain : w ∈ bfsChain hBFS v := bfsChain_subset_of_mem hBFS (List.getElem_mem _) hw
    obtain ⟨iw, hiw, rfl⟩ := List.getElem_of_mem hw_chain
    by_cases hcmp : iw < bfsExitIdx hBFS B hroot v
    · exact Or.inr ((mem_bfsDownPath_iff hBFS B hroot v _).mpr ⟨iw, hcmp, rfl⟩)
    · left
      have hdrop := bfsChain_drop_eq hBFS v (bfsExitIdx hBFS B hroot v) hlt
      have hmem_ex : (bfsChain hBFS v)[iw]'hiw ∈ bfsChain hBFS (bfsExit hBFS B hroot v) := by
        dsimp only [bfsExit]
        rw [← hdrop, List.mem_iff_getElem]
        refine ⟨iw - bfsExitIdx hBFS B hroot v, by rw [List.length_drop]; omega, ?_⟩
        simp only [List.getElem_drop]; congr 1; omega
      exact hclosed _ (bfsExit_mem_B hBFS B hroot v) _ hmem_ex

end BFSVertical

/-! ### 2. Property `(P.8)`: No Crossing Intra-Bag Inter-Layer Edges (`K_{3,3}` Minor) -/

section PropertyP8

/-- **Property `(P.8)` (`prp:t_xing_edges`, `main.tex:446`)**: in a Wagner-planar graph `H` with
BFS spanning tree `T_bfs` rooted at `root`, two vertical branches ending at `y_p` and `y_q` (both
adjacent to a third base vertex `y_r` whose BFS chain is disjoint from them at layers `≥ i`) cannot
have crossing edges `(u_p, v_q)` and `(u_q, v_p)` between layers `i` and `i + 1`. -/
theorem no_crossing_edges_of_tripod {V : Type*} {H T_bfs : SimpleGraph V} {root : V}
    (hW : H.IsWagnerPlanar) (hBFS : H.IsBFSTree T_bfs root)
    {y_p y_q y_r u_p v_p u_q v_q : V} {i : ℕ}
    (hpr : H.Adj y_p y_r) (hqr : H.Adj y_q y_r)
    (hup_mem : u_p ∈ bfsChain hBFS y_p) (hvp_mem : v_p ∈ bfsChain hBFS y_p)
    (huq_mem : u_q ∈ bfsChain hBFS y_q) (hvq_mem : v_q ∈ bfsChain hBFS y_q)
    (hup_d : H.dist root u_p = i) (hvp_d : H.dist root v_p = i + 1)
    (huq_d : H.dist root u_q = i) (hvq_d : H.dist root v_q = i + 1)
    (hdisj_pq : ∀ z, i ≤ H.dist root z → z ∈ bfsChain hBFS y_p → z ∉ bfsChain hBFS y_q)
    (hdisj_pr : ∀ z, i ≤ H.dist root z → z ∈ bfsChain hBFS y_p → z ∉ bfsChain hBFS y_r)
    (hdisj_qr : ∀ z, i ≤ H.dist root z → z ∈ bfsChain hBFS y_q → z ∉ bfsChain hBFS y_r)
    (hcross1 : H.Adj u_p v_q) (hcross2 : H.Adj u_q v_p) : False := by
  have hup_ne_uq : u_p ≠ u_q := fun h ↦ hdisj_pq u_p (by omega) hup_mem (h ▸ huq_mem)
  have hi_pos : 0 < i := by
    by_contra h0
    have hi0 : i = 0 := by omega
    have hp0 : u_p = root := ((hBFS.connected root u_p).dist_eq_zero_iff.mp (hup_d.trans hi0)).symm
    have hq0 : u_q = root := ((hBFS.connected root u_q).dist_eq_zero_iff.mp (huq_d.trans hi0)).symm
    exact hup_ne_uq (hp0.trans hq0.symm)
  have hdp_ge : i + 1 ≤ H.dist root y_p := by
    have := bfsChain_dist_le hBFS hvp_mem; omega
  have hdq_ge : i + 1 ≤ H.dist root y_q := by
    have := bfsChain_dist_le hBFS hvq_mem; omega
  have hdr_ge : i ≤ H.dist root y_r := by
    have htri : H.dist root y_p ≤ H.dist root y_r + H.dist y_r y_p :=
      hBFS.connected.dist_triangle
    have h1 : H.dist y_r y_p ≤ 1 := H.dist_le hpr.symm.toWalk
    omega
  have hup_ne_root : u_p ≠ root := fun h ↦ by subst h; simp at hup_d; omega
  have huq_ne_root : u_q ≠ root := fun h ↦ by subst h; simp at huq_d; omega
  have hvp_ne_root : v_p ≠ root := fun h ↦ by subst h; simp at hvp_d
  have hvq_ne_root : v_q ≠ root := fun h ↦ by subst h; simp at hvq_d
  have hpar_vp : bfsParent hBFS v_p = u_p := by
    apply bfsChain_dist_inj hBFS (bfsParent_mem_bfsChain hBFS hvp_mem hvp_ne_root) hup_mem
    have := bfsParent_dist hBFS hvp_ne_root; omega
  have hpar_vq : bfsParent hBFS v_q = u_q := by
    apply bfsChain_dist_inj hBFS (bfsParent_mem_bfsChain hBFS hvq_mem hvq_ne_root) huq_mem
    have := bfsParent_dist hBFS hvq_ne_root; omega
  -- Construct the 6 branch sets of a `K_{3,3}` minor in `H`.
  let B : Fin 3 ⊕ Fin 3 → Set V
    | Sum.inl 0 => {z : V | H.dist root z < i}
    | Sum.inl 1 => {z : V | z ∈ bfsChain hBFS y_p ∧ i + 1 ≤ H.dist root z}
    | Sum.inl 2 => {z : V | z ∈ bfsChain hBFS y_q ∧ i + 1 ≤ H.dist root z}
    | Sum.inr 0 => {u_p}
    | Sum.inr 1 => {u_q}
    | Sum.inr 2 => {z : V | z ∈ bfsChain hBFS y_r ∧ i ≤ H.dist root z}
  apply hW.not_isMinor_completeBipartiteGraph_fin3
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · -- Nonemptiness of all 6 branch sets.
    rintro (a | b)
    · fin_cases a
      · exact ⟨root, by simpa [B] using hi_pos⟩
      · exact ⟨v_p, hvp_mem, by omega⟩
      · exact ⟨v_q, hvq_mem, by omega⟩
    · fin_cases b
      · exact Set.singleton_nonempty u_p
      · exact Set.singleton_nonempty u_q
      · exact ⟨y_r, self_mem_bfsChain hBFS y_r, hdr_ge⟩
  · -- Connectedness of all 6 branch sets.
    rintro (a | b)
    · fin_cases a
      · exact bfsBall_connected hBFS hi_pos
      · exact bfsChain_ge_connected hBFS y_p hdp_ge
      · exact bfsChain_ge_connected hBFS y_q hdq_ge
    · fin_cases b
      · rw [connected_iff]
        exact ⟨Preconnected.of_subsingleton, ⟨⟨u_p, Set.mem_singleton _⟩⟩⟩
      · rw [connected_iff]
        exact ⟨Preconnected.of_subsingleton, ⟨⟨u_q, Set.mem_singleton _⟩⟩⟩
      · exact bfsChain_ge_connected hBFS y_r hdr_ge
  · -- Pairwise disjointness of all 6 branch sets.
    have hdisj_ll : ∀ (a b : Fin 3), a ≠ b → Disjoint (B (Sum.inl a)) (B (Sum.inl b)) := by
      intro a b hab
      rw [Set.disjoint_left]; intro z hzx hzy
      fin_cases a <;> fin_cases b
      · exact hab rfl
      · dsimp only [B, Set.mem_ofPred_eq] at hzx hzy; omega
      · dsimp only [B, Set.mem_ofPred_eq] at hzx hzy; omega
      · dsimp only [B, Set.mem_ofPred_eq] at hzx hzy; omega
      · exact hab rfl
      · exact hdisj_pq z (by have := hzx.2; omega) hzx.1 hzy.1
      · dsimp only [B, Set.mem_ofPred_eq] at hzx hzy; omega
      · exact hdisj_pq z (by have := hzy.2; omega) hzy.1 hzx.1
      · exact hab rfl
    have hdisj_rr : ∀ (a b : Fin 3), a ≠ b → Disjoint (B (Sum.inr a)) (B (Sum.inr b)) := by
      intro a b hab
      rw [Set.disjoint_left]; intro z hzx hzy
      fin_cases a <;> fin_cases b
      · exact hab rfl
      · dsimp only [B, Set.mem_singleton_iff] at hzx hzy; subst hzx; exact hup_ne_uq hzy
      · dsimp only [B, Set.mem_singleton_iff] at hzx; rw [hzx] at hzy
        exact hdisj_pr u_p (by omega) hup_mem hzy.1
      · dsimp only [B, Set.mem_singleton_iff] at hzx hzy; rw [hzx] at hzy; exact hup_ne_uq hzy.symm
      · exact hab rfl
      · dsimp only [B, Set.mem_singleton_iff] at hzx; rw [hzx] at hzy
        exact hdisj_qr u_q (by omega) huq_mem hzy.1
      · dsimp only [B, Set.mem_singleton_iff] at hzy; rw [hzy] at hzx
        exact hdisj_pr u_p (by omega) hup_mem hzx.1
      · dsimp only [B, Set.mem_singleton_iff] at hzy; rw [hzy] at hzx
        exact hdisj_qr u_q (by omega) huq_mem hzx.1
      · exact hab rfl
    have hdisj_lr : ∀ (a b : Fin 3), Disjoint (B (Sum.inl a)) (B (Sum.inr b)) := by
      intro a b
      rw [Set.disjoint_left]; intro z hzx hzy
      fin_cases a <;> fin_cases b
      · dsimp only [B, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hzx hzy; subst hzy; omega
      · dsimp only [B, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hzx hzy; subst hzy; omega
      · dsimp only [B, Set.mem_ofPred_eq] at hzx hzy; omega
      · dsimp only [B, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hzx hzy; subst hzy; omega
      · dsimp only [B, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hzx hzy; subst hzy; omega
      · exact hdisj_pr z (by have := hzx.2; omega) hzx.1 hzy.1
      · dsimp only [B, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hzx hzy; subst hzy; omega
      · dsimp only [B, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hzx hzy; subst hzy; omega
      · exact hdisj_qr z (by have := hzx.2; omega) hzx.1 hzy.1
    intro x y hne
    rcases x with a | a <;> rcases y with b | b
    · exact hdisj_ll a b (fun h ↦ hne (congrArg Sum.inl h))
    · exact hdisj_lr a b
    · exact (hdisj_lr b a).symm
    · exact hdisj_rr a b (fun h ↦ hne (congrArg Sum.inr h))
  · -- Adjacency between every pair `(Sum.inl a, Sum.inr b)` (and symmetrically).
    have hlr : ∀ (a b : Fin 3), ∃ x ∈ B (Sum.inl a), ∃ y ∈ B (Sum.inr b), H.Adj x y := by
      intro a b
      fin_cases a <;> fin_cases b
      · refine ⟨bfsParent hBFS u_p, ?_, u_p, Set.mem_singleton _,
          hBFS.le (bfsParent_adj hBFS hup_ne_root)⟩
        have := bfsParent_dist hBFS hup_ne_root; simp only [B, Set.mem_ofPred_eq]; omega
      · refine ⟨bfsParent hBFS u_q, ?_, u_q, Set.mem_singleton _,
          hBFS.le (bfsParent_adj hBFS huq_ne_root)⟩
        have := bfsParent_dist hBFS huq_ne_root; simp only [B, Set.mem_ofPred_eq]; omega
      · obtain ⟨zr, hzr_mem, hzr_d⟩ := bfsChain_exists_of_dist_le hBFS y_r hdr_ge
        have hzr_ne : zr ≠ root := fun h ↦ by subst h; simp at hzr_d; omega
        refine ⟨bfsParent hBFS zr, ?_, zr, ⟨hzr_mem, by omega⟩,
          hBFS.le (bfsParent_adj hBFS hzr_ne)⟩
        have := bfsParent_dist hBFS hzr_ne; simp only [B, Set.mem_ofPred_eq]; omega
      · refine ⟨v_p, ⟨hvp_mem, by omega⟩, u_p, Set.mem_singleton _, ?_⟩
        rw [← hpar_vp]; exact (hBFS.le (bfsParent_adj hBFS hvp_ne_root)).symm
      · exact ⟨v_p, ⟨hvp_mem, by omega⟩, u_q, Set.mem_singleton _, hcross2.symm⟩
      · exact ⟨y_p, ⟨self_mem_bfsChain hBFS y_p, hdp_ge⟩,
          y_r, ⟨self_mem_bfsChain hBFS y_r, hdr_ge⟩, hpr⟩
      · exact ⟨v_q, ⟨hvq_mem, by omega⟩, u_p, Set.mem_singleton _, hcross1.symm⟩
      · refine ⟨v_q, ⟨hvq_mem, by omega⟩, u_q, Set.mem_singleton _, ?_⟩
        rw [← hpar_vq]; exact (hBFS.le (bfsParent_adj hBFS hvq_ne_root)).symm
      · exact ⟨y_q, ⟨self_mem_bfsChain hBFS y_q, hdq_ge⟩,
          y_r, ⟨self_mem_bfsChain hBFS y_r, hdr_ge⟩, hqr⟩
    intro u v huv
    rcases u with a | a <;> rcases v with b | b
    · simp [completeBipartiteGraph] at huv
    · exact hlr a b
    · obtain ⟨x, hx, y, hy, hadj⟩ := hlr b a
      exact ⟨y, hy, x, hx, hadj.symm⟩
    · simp [completeBipartiteGraph] at huv

end PropertyP8

end Papers.arxiv_2106_08003
