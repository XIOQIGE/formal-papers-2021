module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Golovnev, Tom Gur, Igor Shinkar,
   "Derandomization of Cell Sampling", arXiv:2108.05970, https://arxiv.org/abs/2108.05970.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2108_05970.Defs

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# BFS Tadpole Lemma (Claim 4, ``)

This module proves Claim 4 (``) of Alexander Golovnev, Tom Gur, and
Igor Shinkar, *Derandomization of Cell Sampling* (`arXiv:2108.05970`): in any finite multigraph
`G = (V, E)` with `s = |V| ≥ 2` vertices and root `v ∈ V` satisfying `deg(v) ≥ 1` and
`deg(u) ≥ 3` for all `u ≠ v`, there exists a tadpole graph starting at `v` — a simple path
`(p₁, ..., pₖ)` and a multigraph cycle `(c₁, ..., c_ℓ)` meeting only at `pₖ = c₁` — with
`k + ℓ ≤ 4 * log₂(s)` (and the tighter bound `k + ℓ ≤ 2 * log₂(s) + 4` for `s ≥ 4`).

## Main results

* `Papers.arxiv_2108_05970.claim_bfs_tadpole_sharp`: sharp bound giving a tadpole with
  `k + ℓ ≤ max 4 (2 * Real.logb 2 s + 4)` and `k + ℓ ≤ 4 * Real.logb 2 s`.
* `Papers.arxiv_2108_05970.claim_bfs_tadpole`: Claim 4 (``),
  giving a tadpole with `k + ℓ ≤ 4 * Real.logb 2 s` for all `s ≥ 2`.
-/

public section

namespace Papers.arxiv_2108_05970

open Finset
open scoped BigOperators

section PathHelper

variable {V E : Type*}

private lemma isMultigraphPath_take {G : Combinatorics.Multigraph V E}
    {verts : List V} {edges : List E} (hp : IsMultigraphPath G verts edges)
    {c : ℕ} (hc : c ≤ edges.length) :
    IsMultigraphPath G (verts.take (c + 1)) (edges.take c) where
  length_eq := by simp [hp.length_eq, hc, show c + 1 ≤ edges.length + 1 by omega]
  verts_nodup := hp.verts_nodup.sublist (List.take_sublist _ _)
  edges_nodup := hp.edges_nodup.sublist (List.take_sublist _ _)
  isLink i hi := by
    have hic : i < c := by rw [List.length_take] at hi; omega
    have hi_e : i < edges.length := lt_of_lt_of_le hic hc
    simpa [List.getElem_take] using hp.isLink i hi_e

end PathHelper

section BfsMetric

variable {V E : Type*} [Fintype V]

/-- Vertices at graph distance exactly `r` from `v` in `G.toSimpleGraph`. -/
private noncomputable def bfsLayer (G : Combinatorics.Multigraph V E) (v : V) (r : ℕ) :
    Finset V := by
  classical
  exact Finset.univ.filter fun u ↦ G.toSimpleGraph.edist v u = (r : ℕ∞)

/-- Vertices at graph distance at most `r` from `v` in `G.toSimpleGraph`. -/
private noncomputable def bfsBall (G : Combinatorics.Multigraph V E) (v : V) (r : ℕ) :
    Finset V := by
  classical
  exact Finset.univ.filter fun u ↦ G.toSimpleGraph.edist v u ≤ (r : ℕ∞)

private lemma mem_bfsLayer {G : Combinatorics.Multigraph V E} {v u : V} {r : ℕ} :
    u ∈ bfsLayer G v r ↔ G.toSimpleGraph.edist v u = (r : ℕ∞) := by
  classical
  simp only [bfsLayer, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma mem_bfsBall {G : Combinatorics.Multigraph V E} {v u : V} {r : ℕ} :
    u ∈ bfsBall G v r ↔ G.toSimpleGraph.edist v u ≤ (r : ℕ∞) := by
  classical
  simp only [bfsBall, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma bfsLayer_subset_bfsBall {G : Combinatorics.Multigraph V E} {v : V} {i r : ℕ}
    (hir : i ≤ r) : bfsLayer G v i ⊆ bfsBall G v r := by
  intro u hu
  rw [mem_bfsBall, mem_bfsLayer.mp hu]
  exact_mod_cast hir

private lemma bfsBall_mono {G : Combinatorics.Multigraph V E} {v : V} {r₁ r₂ : ℕ}
    (h : r₁ ≤ r₂) : bfsBall G v r₁ ⊆ bfsBall G v r₂ := by
  intro u hu
  rw [mem_bfsBall] at hu ⊢
  exact hu.trans (by exact_mod_cast h)

private lemma bfsLayer_zero (G : Combinatorics.Multigraph V E) (v : V) :
    bfsLayer G v 0 = {v} := by
  ext u
  rw [mem_bfsLayer, Finset.mem_singleton, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff, eq_comm]

private lemma bfsBall_zero (G : Combinatorics.Multigraph V E) (v : V) :
    bfsBall G v 0 = {v} := by
  ext u
  rw [mem_bfsBall, Finset.mem_singleton, Nat.cast_zero, nonpos_iff_eq_zero,
    SimpleGraph.edist_eq_zero_iff, eq_comm]

private lemma mem_bfsBall_succ_iff (G : Combinatorics.Multigraph V E) (v : V) (r : ℕ) (u : V) :
    u ∈ bfsBall G v (r + 1) ↔ u ∈ bfsBall G v r ∨ u ∈ bfsLayer G v (r + 1) := by
  simp only [mem_bfsBall, mem_bfsLayer]
  constructor
  · intro h
    cases hd : G.toSimpleGraph.edist v u with
    | top => rw [hd] at h; exact absurd h (by simp)
    | coe d =>
      rw [hd] at h
      have hle : d ≤ r + 1 := by exact_mod_cast h
      rcases Nat.le_succ_iff.mp hle with h1 | rfl
      · exact Or.inl (by exact_mod_cast h1)
      · exact Or.inr rfl
  · rintro (h | h)
    · exact h.trans (by exact_mod_cast Nat.le_succ r)
    · exact h.le

private lemma disjoint_bfsBall_bfsLayer (G : Combinatorics.Multigraph V E) (v : V) (r : ℕ) :
    Disjoint (bfsBall G v r) (bfsLayer G v (r + 1)) := by
  rw [Finset.disjoint_left]
  intro u h1 h2
  rw [mem_bfsBall] at h1
  rw [mem_bfsLayer] at h2
  rw [h2] at h1
  have : r + 1 ≤ r := by exact_mod_cast h1
  omega

private lemma card_bfsBall_succ (G : Combinatorics.Multigraph V E) (v : V) (r : ℕ) :
    (bfsBall G v (r + 1)).card = (bfsBall G v r).card + (bfsLayer G v (r + 1)).card := by
  classical
  have hunion : bfsBall G v (r + 1) = bfsBall G v r ∪ bfsLayer G v (r + 1) := by
    ext u; rw [Finset.mem_union, mem_bfsBall_succ_iff]
  rw [hunion, Finset.card_union_of_disjoint (disjoint_bfsBall_bfsLayer G v r)]

private lemma adj_layer_cases {G : Combinatorics.Multigraph V E} {v u w : V} {i : ℕ}
    (hu : u ∈ bfsLayer G v i) (hadj : G.Adj u w) :
    (0 < i ∧ w ∈ bfsLayer G v (i - 1)) ∨ w ∈ bfsLayer G v i ∨ w ∈ bfsLayer G v (i + 1) := by
  have hu' : G.toSimpleGraph.edist v u = (i : ℕ∞) := mem_bfsLayer.mp hu
  have hadjS : G.toSimpleGraph.Adj u w := (G.toSimpleGraph_adj).mpr hadj
  have h1 : G.toSimpleGraph.edist u w = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadjS
  have h2 : G.toSimpleGraph.edist w u = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadjS.symm
  have hle : G.toSimpleGraph.edist v w ≤ ((i + 1 : ℕ) : ℕ∞) := by
    calc G.toSimpleGraph.edist v w
        ≤ G.toSimpleGraph.edist v u + G.toSimpleGraph.edist u w := SimpleGraph.edist_triangle
      _ = (i : ℕ∞) + 1 := by rw [hu', h1]
      _ = ((i + 1 : ℕ) : ℕ∞) := by norm_cast
  have hge : (i : ℕ∞) ≤ G.toSimpleGraph.edist v w + 1 := by
    calc (i : ℕ∞) = G.toSimpleGraph.edist v u := hu'.symm
      _ ≤ G.toSimpleGraph.edist v w + G.toSimpleGraph.edist w u := SimpleGraph.edist_triangle
      _ = G.toSimpleGraph.edist v w + 1 := by rw [h2]
  cases hd : G.toSimpleGraph.edist v w with
  | top => rw [hd] at hle; exact absurd hle (by simp)
  | coe d =>
    rw [hd] at hle hge
    have hd1 : d ≤ i + 1 := by exact_mod_cast hle
    have hd2 : i ≤ d + 1 := by exact_mod_cast hge
    have hcases : (0 < i ∧ d = i - 1) ∨ d = i ∨ d = i + 1 := by omega
    rcases hcases with ⟨hi, rfl⟩ | rfl | rfl
    · exact Or.inl ⟨hi, mem_bfsLayer.mpr hd⟩
    · exact Or.inr (Or.inl (mem_bfsLayer.mpr hd))
    · exact Or.inr (Or.inr (mem_bfsLayer.mpr hd))

private lemma exists_parent_of_mem_bfsLayer_succ {G : Combinatorics.Multigraph V E} {v u : V}
    {i : ℕ} (hu : u ∈ bfsLayer G v (i + 1)) :
    ∃ p ∈ bfsLayer G v i, G.Adj p u := by
  have hd : G.toSimpleGraph.edist v u = ((i + 1 : ℕ) : ℕ∞) := mem_bfsLayer.mp hu
  obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hd
  have hrev_len : w.reverse.length = i + 1 := by simpa using hw
  cases hrev : w.reverse with
  | nil => rw [hrev] at hrev_len; simp at hrev_len
  | @cons _ p _ hadj w' =>
    rw [hrev, SimpleGraph.Walk.length_cons] at hrev_len
    have hw'_len : w'.length = i := by omega
    have hle : G.toSimpleGraph.edist v p ≤ (i : ℕ∞) := by
      simpa [hw'_len] using SimpleGraph.edist_le w'.reverse
    have hge : ((i + 1 : ℕ) : ℕ∞) ≤ G.toSimpleGraph.edist v p + 1 := by
      calc ((i + 1 : ℕ) : ℕ∞) = G.toSimpleGraph.edist v u := hd.symm
        _ ≤ G.toSimpleGraph.edist v p + G.toSimpleGraph.edist p u := SimpleGraph.edist_triangle
        _ = G.toSimpleGraph.edist v p + 1 := by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj.symm]
    have hp_eq : G.toSimpleGraph.edist v p = (i : ℕ∞) := by
      cases hdp : G.toSimpleGraph.edist v p with
      | top => rw [hdp] at hle; exact absurd hle (by simp)
      | coe d =>
        rw [hdp] at hle hge
        have h1 : d ≤ i := by exact_mod_cast hle
        have h2 : i + 1 ≤ d + 1 := by exact_mod_cast hge
        have : d = i := by omega
        subst this; rfl
    exact ⟨p, mem_bfsLayer.mpr hp_eq, (G.toSimpleGraph_adj).mp hadj.symm⟩

/-- A layered shortest path from `v` to a vertex in `bfsLayer G v d`. -/
private structure LayeredPath (G : Combinatorics.Multigraph V E) (v : V) (d : ℕ) where
  verts : List V
  edges : List E
  isPath : IsMultigraphPath G verts edges
  len : verts.length = d + 1
  layer_mem : ∀ (j : ℕ) (hj : j < verts.length), verts[j] ∈ bfsLayer G v j

private lemma layeredPath_verts_ne_nil {G : Combinatorics.Multigraph V E} {v : V} {d : ℕ}
    (P : LayeredPath G v d) : P.verts ≠ [] := by
  intro h
  have := P.len
  rw [h] at this
  simp at this

private lemma layeredPath_last_eq {G : Combinatorics.Multigraph V E} {v u : V} {d : ℕ}
    (P : LayeredPath G v d) (hlast : P.verts.getLast? = some u) :
    P.verts[d]'(by rw [P.len]; omega) = u := by
  have hne := layeredPath_verts_ne_nil P
  have h1 := List.getLast?_eq_some_getLast hne
  rw [hlast] at h1
  have h2 := Option.some.inj h1
  rw [List.getLast_eq_getElem] at h2
  simpa [P.len] using h2.symm

private lemma layeredPath_head {G : Combinatorics.Multigraph V E} {v : V} {d : ℕ}
    (P : LayeredPath G v d) : P.verts.head? = some v := by
  have hpos : 0 < P.verts.length := by rw [P.len]; omega
  have h0 := P.layer_mem 0 hpos
  rw [bfsLayer_zero, Finset.mem_singleton] at h0
  cases h : P.verts with
  | nil => rw [h] at hpos; simp at hpos
  | cons a tl =>
    simp only [h, List.getElem_cons_zero] at h0
    simp [h0]

private lemma exists_layeredPath {G : Combinatorics.Multigraph V E} {v : V} :
    ∀ (d : ℕ) (u : V), u ∈ bfsLayer G v d →
      ∃ P : LayeredPath G v d, P.verts.getLast? = some u := by
  intro d
  induction d with
  | zero =>
    intro u hu
    rw [bfsLayer_zero, Finset.mem_singleton] at hu
    subst hu
    refine ⟨⟨[u], [], isMultigraphPath_singleton G u, rfl, fun j hj ↦ ?_⟩, rfl⟩
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    simp [bfsLayer_zero]
  | succ d ih =>
    intro u hu
    obtain ⟨p, hp, hadj⟩ := exists_parent_of_mem_bfsLayer_succ hu
    obtain ⟨_, e, he⟩ := (G.adj_iff).mp hadj
    obtain ⟨P, hPlast⟩ := ih p hp
    have hP_last_val : P.verts[d]'(by rw [P.len]; omega) = p := layeredPath_last_eq P hPlast
    have hu_notMem : u ∉ P.verts := by
      intro hmem
      rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hj_eq⟩
      have h1 := P.layer_mem j hj
      rw [hj_eq, mem_bfsLayer] at h1
      have h2 := mem_bfsLayer.mp hu
      rw [h1] at h2
      have : j = d + 1 := by exact_mod_cast h2
      rw [P.len] at hj; omega
    have he_notMem : e ∉ P.edges := by
      intro hmem
      rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hj_eq⟩
      have hlink := P.isPath.isLink j hj
      rw [hj_eq] at hlink
      have hu_end : u ∈ G.ends e := by rw [he]; exact Sym2.mem_mk_right p u
      rw [hlink.ends_eq, Sym2.mem_iff] at hu_end
      rcases hu_end with h1 | h2
      · exact hu_notMem (h1 ▸ List.getElem_mem _)
      · exact hu_notMem (h2 ▸ List.getElem_mem _)
    have hPe_len : P.edges.length = d := by
      have := P.isPath.length_eq; have := P.len; omega
    refine ⟨⟨P.verts ++ [u], P.edges ++ [e], ?_, by simp [P.len], ?_⟩, by simp⟩
    · refine ⟨by simp [P.isPath.length_eq], ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        exact ⟨P.isPath.verts_nodup, List.nodup_singleton u,
          fun x hx y hy hxy ↦ hu_notMem (by rw [List.mem_singleton.mp hy] at hxy; exact hxy ▸ hx)⟩
      · rw [List.nodup_append]
        exact ⟨P.isPath.edges_nodup, List.nodup_singleton e,
          fun x hx y hy hxy ↦ he_notMem (by rw [List.mem_singleton.mp hy] at hxy; exact hxy ▸ hx)⟩
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hid : i < P.edges.length
        · have hi1 : i < P.verts.length := by rw [P.isPath.length_eq]; omega
          have hi2 : i + 1 < P.verts.length := by rw [P.isPath.length_eq]; omega
          simp only [List.getElem_append_left hid, List.getElem_append_left hi1,
            List.getElem_append_left hi2]
          exact P.isPath.isLink i hid
        · have hid_eq : i = d := by omega
          have h1 : (P.edges ++ [e])[i]'(by simp [hPe_len, hid_eq]) = e := by
            rw [List.getElem_append_right (by omega)]; simp [hPe_len, hid_eq]
          have h2 : (P.verts ++ [u])[i]'(by simp [P.len, hid_eq]) = p := by
            rw [List.getElem_append_left (by rw [P.len]; omega)]
            simpa [hid_eq] using hP_last_val
          have h3 : (P.verts ++ [u])[i + 1]'(by simp [P.len, hid_eq]) = u := by
            rw [List.getElem_append_right (by rw [P.len]; omega)]; simp [P.len, hid_eq]
          rw [h1, h2, h3]
          exact (G.isLink_iff).mpr he
    · intro j hj
      simp only [List.length_append, List.length_singleton] at hj
      by_cases hjP : j < P.verts.length
      · rw [List.getElem_append_left hjP]; exact P.layer_mem j hjP
      · have hj_eq : j = d + 1 := by rw [P.len] at hj hjP; omega
        subst hj_eq
        rw [List.getElem_append_right (by rw [P.len])]
        simpa [P.len] using hu

/-- Unified LCA cycle builder: given `u₁, u₂ ∈ bfsLayer G v d` and a bridge `(midV, midE)`
lying strictly in `bfsLayer G v (d + 1)` with `midV.length ∈ {1, 2}` (`u₁ ≠ u₂` when
`midV.length = 1`), glue the two layered shortest paths from `v` to `u₁, u₂` at their LCA `c`
to form a tadpole with `pV.length + cV.length ≤ 2 * d + 2 + midV.length`. -/
private lemma exists_tadpole_of_lca_bridge {G : Combinatorics.Multigraph V E} {v : V} {d : ℕ}
    {u₁ u₂ : V} (hu₁ : u₁ ∈ bfsLayer G v d) (hu₂ : u₂ ∈ bfsLayer G v d)
    (midV : List V) (midE : List E)
    (hmid_len : midE.length = midV.length + 1) (hmid_pos : 1 ≤ midV.length)
    (hmidV_nd : midV.Nodup) (hmidE_nd : midE.Nodup)
    (hmidV_lay : ∀ z ∈ midV, z ∈ bfsLayer G v (d + 1))
    (hmidE_lay : ∀ f ∈ midE, ∃ z ∈ bfsLayer G v (d + 1), z ∈ G.ends f)
    (hmid_first : G.IsLink (midE[0]'(by omega)) u₁ (midV[0]'(by omega)))
    (hmid_step : ∀ (j : ℕ) (hj : j + 1 < midV.length),
      G.IsLink (midE[j + 1]'(by omega)) (midV[j]'(by omega)) (midV[j + 1]'hj))
    (hmid_last : G.IsLink (midE[midV.length]'(by omega))
      (midV[midV.length - 1]'(by omega)) u₂)
    (hne_if_one : midV.length = 1 → u₁ ≠ u₂) :
    ∃ pV pE cV cE, IsMultigraphTadpole G v pV pE cV cE ∧
      pV.length + cV.length ≤ 2 * d + 2 + midV.length := by
  classical
  obtain ⟨P₁, hP₁_last⟩ := exists_layeredPath d u₁ hu₁
  obtain ⟨P₂, hP₂_last⟩ := exists_layeredPath d u₂ hu₂
  have hP₁e : P₁.edges.length = d := by have := P₁.isPath.length_eq; have := P₁.len; omega
  have hP₂e : P₂.edges.length = d := by have := P₂.isPath.length_eq; have := P₂.len; omega
  have hP₁d : P₁.verts[d]'(by rw [P₁.len]; omega) = u₁ := layeredPath_last_eq P₁ hP₁_last
  have hP₂d : P₂.verts[d]'(by rw [P₂.len]; omega) = u₂ := layeredPath_last_eq P₂ hP₂_last
  let S : Finset ℕ := (Finset.range (d + 1)).filter fun j ↦
    ∃ hj₁ : j < P₁.verts.length, ∃ hj₂ : j < P₂.verts.length, P₁.verts[j] = P₂.verts[j]
  have h0S : 0 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos d),
      by rw [P₁.len]; omega, by rw [P₂.len]; omega, ?_⟩
    have h1 := mem_bfsLayer.mp (P₁.layer_mem 0 (by rw [P₁.len]; omega))
    have h2 := mem_bfsLayer.mp (P₂.layer_mem 0 (by rw [P₂.len]; omega))
    rw [Nat.cast_zero, SimpleGraph.edist_eq_zero_iff] at h1 h2
    exact h1.symm.trans h2
  let c := S.max' ⟨0, h0S⟩
  have hcS : c ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hc_le_d : c ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hcS).1)
  obtain ⟨hc1, hc2, hceq⟩ := (Finset.mem_filter.mp hcS).2
  have hdisj_gt : ∀ j₁ j₂ (hj₁ : j₁ < P₁.verts.length) (hj₂ : j₂ < P₂.verts.length),
      c < j₁ → c < j₂ → P₁.verts[j₁] ≠ P₂.verts[j₂] := by
    intro j₁ j₂ hj₁ hj₂ h1 h2 heq
    have hlay1 := mem_bfsLayer.mp (P₁.layer_mem j₁ hj₁)
    have hlay2 := mem_bfsLayer.mp (P₂.layer_mem j₂ hj₂)
    rw [heq, hlay2] at hlay1
    have hj_eq : j₂ = j₁ := by exact_mod_cast hlay1
    subst hj_eq
    have hjS : j₂ ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by rw [P₁.len] at hj₁; exact hj₁), hj₁, hj₂, heq⟩
    have := Finset.le_max' S j₂ hjS
    omega
  have hnot_ball : ∀ z, z ∈ bfsLayer G v (d + 1) →
      (∀ j (hj : j < P₁.verts.length), P₁.verts[j] ≠ z) ∧
      (∀ j (hj : j < P₂.verts.length), P₂.verts[j] ≠ z) := by
    intro z hz
    constructor
    · intro j hj heq
      have h1 := mem_bfsLayer.mp (P₁.layer_mem j hj)
      have h2 := mem_bfsLayer.mp hz
      rw [heq, h2] at h1; have : d + 1 = j := by exact_mod_cast h1
      rw [P₁.len] at hj; omega
    · intro j hj heq
      have h1 := mem_bfsLayer.mp (P₂.layer_mem j hj)
      have h2 := mem_bfsLayer.mp hz
      rw [heq, h2] at h1; have : d + 1 = j := by exact_mod_cast h1
      rw [P₂.len] at hj; omega
  let pV := P₁.verts.take (c + 1)
  let pE := P₁.edges.take c
  let b1V := P₁.verts.drop c
  let b2V := (P₂.verts.drop (c + 1)).reverse
  let cV := b1V ++ midV ++ b2V
  let b1E := P₁.edges.drop c
  let b2E := (P₂.edges.drop c).reverse
  let cE := b1E ++ midE ++ b2E
  have hb1V_len : b1V.length = d + 1 - c := by simp [b1V, P₁.len]
  have hb2V_len : b2V.length = d - c := by simp [b2V, P₂.len]
  have hb1E_len : b1E.length = d - c := by simp [b1E, hP₁e]
  have hb2E_len : b2E.length = d - c := by simp [b2E, hP₂e]
  have hcV_len : cV.length = 2 * (d - c) + 1 + midV.length := by
    simp [cV, hb1V_len, hb2V_len]; omega
  have hcE_len : cE.length = 2 * (d - c) + 1 + midV.length := by
    simp [cE, hb1E_len, hb2E_len, hmid_len]; omega
  have hcV_nodup : cV.Nodup := by
    have h1 : b1V.Nodup := P₁.isPath.verts_nodup.sublist (List.drop_sublist _ _)
    have h2 : b2V.Nodup :=
      List.nodup_reverse.mpr (P₂.isPath.verts_nodup.sublist (List.drop_sublist _ _))
    have hmid_not_b1 : ∀ z ∈ midV, z ∉ b1V := by
      intro z hz hmem
      rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, hi_eq⟩
      simp only [b1V, List.getElem_drop] at hi_eq
      exact (hnot_ball z (hmidV_lay z hz)).1 (c + i)
        (by rw [List.length_drop] at hi; omega) hi_eq
    have hmid_not_b2 : ∀ z ∈ midV, z ∉ b2V := by
      intro z hz hmem
      rcases List.mem_iff_getElem.mp (List.mem_reverse.mp hmem) with ⟨i, hi, hi_eq⟩
      simp only [List.getElem_drop] at hi_eq
      exact (hnot_ball z (hmidV_lay z hz)).2 (c + 1 + i)
        (by rw [List.length_drop] at hi; omega) hi_eq
    have h12 : ∀ a ∈ b1V, a ∉ b2V := by
      intro a ha1 ha2
      rcases List.mem_iff_getElem.mp ha1 with ⟨i1, hi1, hEq1⟩
      rcases List.mem_iff_getElem.mp (List.mem_reverse.mp ha2) with ⟨i2, hi2, hEq2⟩
      simp only [b1V, List.getElem_drop] at hEq1
      simp only [List.getElem_drop] at hEq2
      have h1i : c + i1 < P₁.verts.length := by rw [List.length_drop] at hi1; omega
      have h2i : c + 1 + i2 < P₂.verts.length := by rw [List.length_drop] at hi2; omega
      rcases Nat.eq_zero_or_pos i1 with rfl | hi1pos
      · have hl1 := mem_bfsLayer.mp (P₁.layer_mem (c + 0) h1i)
        have hl2 := mem_bfsLayer.mp (P₂.layer_mem (c + 1 + i2) h2i)
        rw [hEq1, ← hEq2, hl2] at hl1
        have : c + 1 + i2 = c + 0 := by exact_mod_cast hl1
        omega
      · exact hdisj_gt (c + i1) (c + 1 + i2) h1i h2i (by omega) (by omega)
          (hEq1.trans hEq2.symm)
    rw [List.nodup_append]
    refine ⟨?_, h2, fun a ha b hb hab ↦ ?_⟩
    · rw [List.nodup_append]
      exact ⟨h1, hmidV_nd, fun a ha b hb hab ↦ hmid_not_b1 b hb (hab ▸ ha)⟩
    · subst hab
      rcases List.mem_append.mp ha with ha1 | ham
      · exact h12 a ha1 hb
      · exact hmid_not_b2 a ham hb
  have hmid_not_b1E : ∀ f ∈ midE, f ∉ b1E := by
    intro f hf hmem
    rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, hi_eq⟩
    simp only [b1E, List.getElem_drop] at hi_eq
    have hi' : c + i < P₁.edges.length := by rw [List.length_drop] at hi; omega
    have hlink := P₁.isPath.isLink (c + i) hi'
    rw [hi_eq] at hlink
    obtain ⟨z, hz, hzf⟩ := hmidE_lay f hf
    rw [hlink.ends_eq, Sym2.mem_iff] at hzf
    rcases hzf with h1 | h2
    · exact (hnot_ball z hz).1 (c + i) (by rw [P₁.isPath.length_eq]; omega) h1.symm
    · exact (hnot_ball z hz).1 (c + i + 1) (by rw [P₁.isPath.length_eq]; omega) h2.symm
  have hmid_not_b2E : ∀ f ∈ midE, f ∉ b2E := by
    intro f hf hmem
    rcases List.mem_iff_getElem.mp (List.mem_reverse.mp hmem) with ⟨i, hi, hi_eq⟩
    simp only [List.getElem_drop] at hi_eq
    have hi' : c + i < P₂.edges.length := by rw [List.length_drop] at hi; omega
    have hlink := P₂.isPath.isLink (c + i) hi'
    rw [hi_eq] at hlink
    obtain ⟨z, hz, hzf⟩ := hmidE_lay f hf
    rw [hlink.ends_eq, Sym2.mem_iff] at hzf
    rcases hzf with h1 | h2
    · exact (hnot_ball z hz).2 (c + i) (by rw [P₂.isPath.length_eq]; omega) h1.symm
    · exact (hnot_ball z hz).2 (c + i + 1) (by rw [P₂.isPath.length_eq]; omega) h2.symm
  have hb1E_disj_b2E : ∀ e' ∈ b1E, e' ∉ b2E := by
    intro e' he1 he2
    rcases List.mem_iff_getElem.mp he1 with ⟨i1, hi1, hEq1⟩
    rcases List.mem_iff_getElem.mp (List.mem_reverse.mp he2) with ⟨i2, hi2, hEq2⟩
    simp only [b1E, List.getElem_drop] at hEq1
    simp only [List.getElem_drop] at hEq2
    have hi1' : c + i1 < P₁.edges.length := by rw [List.length_drop] at hi1; omega
    have hi2' : c + i2 < P₂.edges.length := by rw [List.length_drop] at hi2; omega
    have hlink1 := P₁.isPath.isLink (c + i1) hi1'
    have hlink2 := P₂.isPath.isLink (c + i2) hi2'
    rw [hEq1, ← hEq2] at hlink1
    have hmem : P₁.verts[c + i1 + 1]'(by rw [P₁.isPath.length_eq]; omega) ∈
        G.ends (P₂.edges[c + i2]'hi2') := hlink1.right_mem
    rw [hlink2.ends_eq, Sym2.mem_iff] at hmem
    rcases hmem with h1 | h2
    · have hl1 := mem_bfsLayer.mp (P₁.layer_mem (c + i1 + 1) (by rw [P₁.isPath.length_eq]; omega))
      have hl2 := mem_bfsLayer.mp (P₂.layer_mem (c + i2) (by rw [P₂.isPath.length_eq]; omega))
      rw [h1, hl2] at hl1
      have : c + i2 = c + i1 + 1 := by exact_mod_cast hl1
      exact hdisj_gt (c + i1 + 1) (c + i2) (by rw [P₁.isPath.length_eq]; omega)
        (by rw [P₂.isPath.length_eq]; omega) (by omega) (by omega) h1
    · exact hdisj_gt (c + i1 + 1) (c + i2 + 1) (by rw [P₁.isPath.length_eq]; omega)
        (by rw [P₂.isPath.length_eq]; omega) (by omega) (by omega) h2
  have hcE_nodup : cE.Nodup := by
    have h1 : b1E.Nodup := P₁.isPath.edges_nodup.sublist (List.drop_sublist _ _)
    have h2 : b2E.Nodup :=
      List.nodup_reverse.mpr (P₂.isPath.edges_nodup.sublist (List.drop_sublist _ _))
    rw [List.nodup_append]
    refine ⟨?_, h2, fun a ha b hb hab ↦ ?_⟩
    · rw [List.nodup_append]
      exact ⟨h1, hmidE_nd, fun a ha b hb hab ↦ hmid_not_b1E b hb (hab ▸ ha)⟩
    · subst hab
      rcases List.mem_append.mp ha with ha1 | haf
      · exact hb1E_disj_b2E a ha1 hb
      · exact hmid_not_b2E a haf hb
  have hcV_b1 : ∀ (j : ℕ) (hj : j < d + 1 - c),
      cV[j]'(by omega) = P₁.verts[c + j]'(by rw [P₁.len]; omega) := by
    intro j hj
    simp only [cV, List.append_assoc]
    rw [List.getElem_append_left (by rw [hb1V_len]; exact hj)]
    simp [b1V]
  have hcV_mid : ∀ (j : ℕ) (hj1 : d + 1 - c ≤ j) (hj2 : j < d + 1 - c + midV.length),
      cV[j]'(by omega) = midV[j - (d + 1 - c)]'(by omega) := by
    intro j hj1 hj2
    have hle : j < (b1V ++ midV).length := by simp [hb1V_len]; omega
    simp only [cV]
    rw [List.getElem_append_left hle, List.getElem_append_right (by rw [hb1V_len]; exact hj1)]
    congr 1; rw [hb1V_len]
  have hcV_b2 : ∀ (j : ℕ) (hj1 : d + 1 - c + midV.length ≤ j) (hj2 : j < cV.length),
      cV[j]'(by omega) = P₂.verts[2 * d + 1 + midV.length - c - j]'(by rw [P₂.len]; omega) := by
    intro j hj1 hj2
    have hge : (b1V ++ midV).length ≤ j := by simp [hb1V_len]; omega
    simp only [cV]
    rw [List.getElem_append_right hge]
    simp only [b2V, List.getElem_reverse, List.getElem_drop, List.length_drop, P₂.len,
      List.length_append, hb1V_len]
    congr 1; omega
  have hcE_b1 : ∀ (j : ℕ) (hj : j < d - c),
      cE[j]'(by omega) = P₁.edges[c + j]'(by rw [hP₁e]; omega) := by
    intro j hj
    simp only [cE, List.append_assoc]
    rw [List.getElem_append_left (by rw [hb1E_len]; exact hj)]
    simp [b1E]
  have hcE_mid : ∀ (j : ℕ) (hj1 : d - c ≤ j) (hj2 : j < d - c + midE.length),
      cE[j]'(by omega) = midE[j - (d - c)]'(by omega) := by
    intro j hj1 hj2
    have hle : j < (b1E ++ midE).length := by simp [hb1E_len]; omega
    simp only [cE]
    rw [List.getElem_append_left hle, List.getElem_append_right (by rw [hb1E_len]; exact hj1)]
    congr 1; rw [hb1E_len]
  have hcE_b2 : ∀ (j : ℕ) (hj1 : d - c + midE.length ≤ j) (hj2 : j < cE.length),
      cE[j]'(by omega) = P₂.edges[2 * d + midV.length - c - j]'(by rw [hP₂e]; omega) := by
    intro j hj1 hj2
    have hge : (b1E ++ midE).length ≤ j := by simp [hb1E_len]; omega
    simp only [cE]
    rw [List.getElem_append_right hge]
    simp only [b2E, List.getElem_reverse, List.getElem_drop, List.length_drop, hP₂e,
      List.length_append, hb1E_len, hmid_len]
    congr 1; omega
  have hcyc : IsMultigraphCycle G cV cE := by
    refine ⟨by omega, by omega, hcV_nodup, hcE_nodup, fun i hi ↦ ?_⟩
    by_cases h1 : i < d - c
    · have hmod : (i + 1) % cV.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      rw [hcE_b1 i h1, hcV_b1 i (by omega), hcV_b1 (i + 1) (by omega)]
      have := P₁.isPath.isLink (c + i) (by rw [hP₁e]; omega)
      simpa [Nat.add_assoc] using this
    · by_cases h2 : i = d - c
      · subst h2
        have hmod : (d - c + 1) % cV.length = d + 1 - c := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp only [hmod]
        rw [hcE_mid (d - c) le_rfl (by omega), hcV_b1 (d - c) (by omega),
          hcV_mid (d + 1 - c) le_rfl (by omega)]
        have hidx1 : c + (d - c) = d := by omega
        have hidx2 : d - c - (d - c) = 0 := by omega
        have hidx3 : d + 1 - c - (d + 1 - c) = 0 := by omega
        simpa [hidx1, hidx2, hidx3, hP₁d] using hmid_first
      · by_cases h3 : i < d - c + midV.length
        · have hmod : (i + 1) % cV.length = i + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod]
          rw [hcE_mid i (by omega) (by omega), hcV_mid i (by omega) (by omega),
            hcV_mid (i + 1) (by omega) (by omega)]
          set k := i - (d + 1 - c)
          have hk : k + 1 < midV.length := by omega
          have heq1 : i - (d - c) = k + 1 := by omega
          have heq2 : i + 1 - (d + 1 - c) = k + 1 := by omega
          simpa [heq1, heq2] using hmid_step k hk
        · by_cases h4 : i = d - c + midV.length
          · subst h4
            by_cases hcd : c = d
            · have hne1 : midV.length ≠ 1 := fun hm1 ↦
                hne_if_one hm1 (by
                  have := hceq; simp only [hcd] at this; rw [← hP₁d, ← hP₂d]; exact this)
              have hmod : (d - c + midV.length + 1) % cV.length = 0 := by
                have : d - c + midV.length + 1 = cV.length := by omega
                rw [this, Nat.mod_self]
              simp only [hmod]
              rw [hcE_mid (d - c + midV.length) (by omega) (by omega),
                hcV_mid (d - c + midV.length) (by omega) (by omega),
                hcV_b1 0 (by omega)]
              have hu12 : u₁ = u₂ := by
                have := hceq; simp only [hcd] at this; rw [← hP₁d, ← hP₂d]; exact this
              have heq1 : d - c + midV.length - (d - c) = midV.length := by omega
              have heq2 : d - c + midV.length - (d + 1 - c) = midV.length - 1 := by omega
              have heq3 : c + 0 = d := by omega
              simpa [heq1, heq2, heq3, hP₁d, hu12] using hmid_last
            · have hmod : (d - c + midV.length + 1) % cV.length = d - c + midV.length + 1 :=
                Nat.mod_eq_of_lt (by omega)
              simp only [hmod]
              rw [hcE_mid (d - c + midV.length) (by omega) (by omega),
                hcV_mid (d - c + midV.length) (by omega) (by omega),
                hcV_b2 (d - c + midV.length + 1) (by omega) (by omega)]
              have heq1 : d - c + midV.length - (d - c) = midV.length := by omega
              have heq2 : d - c + midV.length - (d + 1 - c) = midV.length - 1 := by omega
              have heq3 : 2 * d + 1 + midV.length - c - (d - c + midV.length + 1) = d := by omega
              simpa [heq1, heq2, heq3, hP₂d] using hmid_last
          · by_cases hlast : i + 1 = cV.length
            · have hmod : (i + 1) % cV.length = 0 := by rw [hlast, Nat.mod_self]
              simp only [hmod]
              rw [hcE_b2 i (by omega) hi, hcV_b2 i (by omega) (by omega), hcV_b1 0 (by omega)]
              have hidx1 : 2 * d + midV.length - c - i = c := by omega
              have hidx2 : 2 * d + 1 + midV.length - c - i = c + 1 := by omega
              have hidx3 : c + 0 = c := by omega
              have hlink := (P₂.isPath.isLink c (by rw [hP₂e]; omega)).symm
              simpa [hidx1, hidx2, hidx3, hceq] using hlink
            · have hmod : (i + 1) % cV.length = i + 1 := Nat.mod_eq_of_lt (by omega)
              simp only [hmod]
              rw [hcE_b2 i (by omega) hi, hcV_b2 i (by omega) (by omega),
                hcV_b2 (i + 1) (by omega) (by omega)]
              set m := 2 * d + midV.length - c - i
              have hm : m < P₂.edges.length := by rw [hP₂e]; omega
              have hidx1 : 2 * d + 1 + midV.length - c - i = m + 1 := by omega
              have hidx2 : 2 * d + 1 + midV.length - c - (i + 1) = m := by omega
              have hlink := (P₂.isPath.isLink m hm).symm
              simpa [hidx1, hidx2] using hlink
  have hp_path : IsMultigraphPath G pV pE :=
    isMultigraphPath_take P₁.isPath (by rw [hP₁e]; exact hc_le_d)
  have hp_len : pV.length = c + 1 := by simp [pV, P₁.len, show c + 1 ≤ d + 1 by omega]
  have hp_start : pV.head? = some v := by
    have hhd := layeredPath_head P₁
    cases h : P₁.verts with
    | nil => rw [h] at hhd; simp at hhd
    | cons a tl =>
      simp only [h, List.head?_cons, Option.some.injEq] at hhd
      simp [pV, h, hhd]
  have hp_attach : pV.getLast? = cV.head? := by
    have hp_ne : pV ≠ [] := by intro h; rw [h] at hp_len; simp at hp_len
    have hc_ne : cV ≠ [] := by intro h; rw [h] at hcV_len; simp at hcV_len; omega
    rw [List.getLast?_eq_some_getLast hp_ne, List.head?_eq_some_head hc_ne,
      List.getLast_eq_getElem, List.head_eq_getElem]
    congr 1
    rw [hcV_b1 0 (by omega)]
    simp [pV, hp_len]
  have hp_disj : List.Disjoint pV.dropLast cV := by
    intro a ha hc_mem
    rcases List.mem_iff_getElem.mp ha with ⟨i, hi, hi_eq⟩
    rcases List.mem_iff_getElem.mp hc_mem with ⟨j, hj, hj_eq⟩
    rw [List.length_dropLast, hp_len] at hi
    have hi_c : i < c := by omega
    have ha_eq : a = P₁.verts[i]'(by rw [P₁.len]; omega) := by
      simpa [pV, List.getElem_dropLast] using hi_eq.symm
    have hlay_a := mem_bfsLayer.mp (P₁.layer_mem i (by rw [P₁.len]; omega))
    rw [← ha_eq] at hlay_a
    by_cases h1 : j < d + 1 - c
    · rw [hcV_b1 j h1] at hj_eq
      have hlay_c := mem_bfsLayer.mp (P₁.layer_mem (c + j) (by rw [P₁.len]; omega))
      rw [hj_eq, hlay_a] at hlay_c
      have : i = c + j := by exact_mod_cast hlay_c
      omega
    · by_cases h2 : j < d + 1 - c + midV.length
      · rw [hcV_mid j (by omega) h2] at hj_eq
        have hlay_c := mem_bfsLayer.mp (hmidV_lay (midV[j - (d + 1 - c)]'(by omega))
          (List.getElem_mem _))
        rw [hj_eq, hlay_a] at hlay_c
        have : i = d + 1 := by exact_mod_cast hlay_c
        omega
      · rw [hcV_b2 j (by omega) hj] at hj_eq
        have hlay_c := mem_bfsLayer.mp
          (P₂.layer_mem (2 * d + 1 + midV.length - c - j) (by rw [P₂.len]; omega))
        rw [hj_eq, hlay_a] at hlay_c
        have : i = 2 * d + 1 + midV.length - c - j := by exact_mod_cast hlay_c
        omega
  refine ⟨pV, pE, cV, cE, ⟨hp_path, hcyc, hp_start, hp_attach, hp_disj⟩, ?_⟩
  omega

end BfsMetric

section BfsTree

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Predicate expressing that the BFS ball of radius `r` around `v` induces a simple tree
rooted at `v`: no loops, no parallel edges, no intra-layer edges, and unique parents. -/
private def IsTreeBall (G : Combinatorics.Multigraph V E) (v : V) (r : ℕ) : Prop :=
  (∀ u ∈ bfsBall G v r, ∀ e : E, G.ends e ≠ s(u, u)) ∧
  (∀ u ∈ bfsBall G v r, ∀ w ∈ bfsBall G v r, u ≠ w → G.edgeMultiplicity u w ≤ 1) ∧
  (∀ i ≤ r, ∀ u ∈ bfsLayer G v i, ∀ w ∈ bfsLayer G v i, ¬ G.Adj u w) ∧
  (∀ i < r, ∀ u ∈ bfsLayer G v (i + 1), ∀ p₁ ∈ bfsLayer G v i, ∀ p₂ ∈ bfsLayer G v i,
    G.Adj p₁ u → G.Adj p₂ u → p₁ = p₂)

private lemma card_bfsLayer_one_pos {G : Combinatorics.Multigraph V E} {v : V}
    (hdegv : 1 ≤ G.vertexDegree v) (hloop : ∀ e : E, G.ends e ≠ s(v, v)) :
    1 ≤ (bfsLayer G v 1).card := by
  have hpos : 0 < G.vertexDegree v := by omega
  rw [G.vertexDegree_pos_iff, G.not_isIsolated_iff] at hpos
  obtain ⟨e, he⟩ := hpos
  obtain ⟨w, hw⟩ := (G.inc_iff_exists_isLink).mp ((G.inc_iff).mpr he)
  have hne : v ≠ w := by
    rintro rfl
    exact hloop e hw.ends_eq
  have hadj : G.Adj v w := (G.adj_iff).mpr ⟨hne, e, hw.ends_eq⟩
  have hw_mem : w ∈ bfsLayer G v 1 := by
    rw [mem_bfsLayer]
    exact SimpleGraph.edist_eq_one_iff_adj.mpr ((G.toSimpleGraph_adj).mpr hadj)
  exact Finset.card_pos.mpr ⟨w, hw_mem⟩

private lemma card_bfsLayer_double {G : Combinatorics.Multigraph V E} {v : V} {r i : ℕ}
    (hdegu : ∀ u, u ≠ v → 3 ≤ G.vertexDegree u)
    (htb : IsTreeBall G v r) (hi1 : 1 ≤ i) (hir : i < r) :
    2 * (bfsLayer G v i).card ≤ (bfsLayer G v (i + 1)).card := by
  classical
  let N : V → Finset V := fun u ↦ (bfsLayer G v (i + 1)).filter fun w ↦ G.Adj u w
  have hchild : ∀ u ∈ bfsLayer G v i, 2 ≤ (N u).card := by
    intro u hu
    have hu_ne_v : u ≠ v := by
      rintro rfl
      have := mem_bfsLayer.mp hu
      rw [SimpleGraph.edist_self] at this
      have : (0 : ℕ) = i := by exact_mod_cast this
      omega
    have hdeg3 : 3 ≤ G.vertexDegree u := hdegu u hu_ne_v
    have hu_ball : u ∈ bfsBall G v r := bfsLayer_subset_bfsBall hir.le hu
    have hloop0 : G.edgeMultiplicity u u = 0 :=
      (G.edgeMultiplicity_eq_zero_iff).mpr (htb.1 u hu_ball)
    rw [G.vertexDegree_eq_sum_edgeMultiplicity, hloop0, add_zero] at hdeg3
    have hprev_card : ((bfsLayer G v (i - 1)).filter fun w ↦ G.Adj w u).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p₁ hp₁ p₂ hp₂
      simp only [Finset.mem_filter] at hp₁ hp₂
      have hi_eq : i - 1 + 1 = i := by omega
      exact htb.2.2.2 (i - 1) (by omega) u (hi_eq ▸ hu) p₁ hp₁.1 p₂ hp₂.1 hp₁.2 hp₂.2
    have hsum_le : ∑ w : V, G.edgeMultiplicity u w ≤
        ((bfsLayer G v (i - 1)).filter fun w ↦ G.Adj w u).card + (N u).card := by
      have hdisj : Disjoint ((bfsLayer G v (i - 1)).filter fun w ↦ G.Adj w u) (N u) := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        simp only [Finset.mem_filter, mem_bfsLayer, N] at h1 h2
        rw [h1.1] at h2
        have : i - 1 = i + 1 := by exact_mod_cast h2.1
        omega
      rw [← Finset.card_union_of_disjoint hdisj, Finset.card_eq_sum_ones]
      calc ∑ w : V, G.edgeMultiplicity u w
          = ∑ w ∈ ((bfsLayer G v (i - 1)).filter fun w ↦ G.Adj w u) ∪ N u,
              G.edgeMultiplicity u w := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
            by_contra hne0
            have hpos : 0 < G.edgeMultiplicity u w := Nat.pos_of_ne_zero hne0
            obtain ⟨e, he⟩ := (G.edgeMultiplicity_pos_iff).mp hpos
            have huw : u ≠ w := by
              rintro rfl
              exact htb.1 u hu_ball e he
            have hadj : G.Adj u w := (G.adj_iff).mpr ⟨huw, e, he⟩
            rcases adj_layer_cases hu hadj with ⟨_, hprev⟩ | hsame | hnext
            · exact hw (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hprev, hadj.symm⟩))
            · exact htb.2.2.1 i hir.le u hu w hsame hadj
            · exact hw (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnext, hadj⟩))
        _ ≤ ∑ _w ∈ ((bfsLayer G v (i - 1)).filter fun w ↦ G.Adj w u) ∪ N u, 1 := by
            refine Finset.sum_le_sum fun w hw ↦ ?_
            have hw_ball : w ∈ bfsBall G v r := by
              rcases Finset.mem_union.mp hw with h1 | h2
              · exact bfsLayer_subset_bfsBall (by omega) (Finset.mem_filter.mp h1).1
              · exact bfsLayer_subset_bfsBall (by omega) (Finset.mem_filter.mp h2).1
            by_cases huw : u = w
            · subst huw; omega
            · exact htb.2.1 u hu_ball w hw_ball huw
    omega
  have hpw : (bfsLayer G v i : Set V).PairwiseDisjoint N := by
    intro u₁ hu₁ u₂ hu₂ hne
    exact Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
      simp only [Finset.mem_filter, N] at hw₁ hw₂
      exact hne (htb.2.2.2 i hir w hw₁.1 u₁ hu₁ u₂ hu₂ hw₁.2 hw₂.2)
  have hsub : (bfsLayer G v i).biUnion N ⊆ bfsLayer G v (i + 1) := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨u, _, hwu⟩
    exact (Finset.mem_filter.mp hwu).1
  calc 2 * (bfsLayer G v i).card
      = ∑ _u ∈ bfsLayer G v i, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ u ∈ bfsLayer G v i, (N u).card := Finset.sum_le_sum hchild
    _ = ((bfsLayer G v i).biUnion N).card := (Finset.card_biUnion hpw).symm
    _ ≤ (bfsLayer G v (i + 1)).card := Finset.card_le_card hsub

private lemma IsTreeBall.card_bfsBall_ge {G : Combinatorics.Multigraph V E} {v : V} {r : ℕ}
    (hdegv : 1 ≤ G.vertexDegree v) (hdegu : ∀ u, u ≠ v → 3 ≤ G.vertexDegree u)
    (htb : IsTreeBall G v r) (hr : 1 ≤ r) :
    2 ^ r ≤ (bfsBall G v r).card := by
  have hlayer : ∀ i, 1 ≤ i → i ≤ r → 2 ^ (i - 1) ≤ (bfsLayer G v i).card := by
    intro i hi1 hir
    induction i with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simpa using card_bfsLayer_one_pos hdegv
          (htb.1 v (bfsLayer_subset_bfsBall (Nat.zero_le r) (by simp [bfsLayer_zero])))
      · have ih' := ih hj (by omega)
        have hdbl := card_bfsLayer_double hdegu htb hj (by omega)
        have hpow : 2 ^ j = 2 * 2 ^ (j - 1) := by
          cases j with
          | zero => omega
          | succ m => simp [pow_succ, mul_comm]
        simp only [Nat.add_sub_cancel]
        omega
  have hball : ∀ k, 1 ≤ k → k ≤ r → 2 ^ k ≤ (bfsBall G v k).card := by
    intro k hk1 hkr
    induction k with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [card_bfsBall_succ, bfsBall_zero, Finset.card_singleton]
        have h1 := hlayer 1 le_rfl hkr
        simp only [Nat.sub_self, pow_zero] at h1
        simp only [Nat.zero_add, pow_one]; omega
      · rw [card_bfsBall_succ]
        have h1 := ih hj (by omega)
        have h2 := hlayer (j + 1) (by omega) hkr
        simp only [Nat.add_sub_cancel] at h2
        rw [pow_succ, mul_two]
        omega
  exact hball r hr le_rfl

private lemma exists_min_not_isTreeBall {G : Combinatorics.Multigraph V E} {v : V}
    (hdegv : 1 ≤ G.vertexDegree v) (hdegu : ∀ u, u ≠ v → 3 ≤ G.vertexDegree u) :
    ∃ r₀ : ℕ, ¬ IsTreeBall G v r₀ ∧ ∀ r < r₀, IsTreeBall G v r := by
  classical
  have hex : ∃ r : ℕ, ¬ IsTreeBall G v r := by
    refine ⟨Fintype.card V + 1, fun htb ↦ ?_⟩
    have h1 := htb.card_bfsBall_ge hdegv hdegu (Nat.succ_pos _)
    have h2 : (bfsBall G v (Fintype.card V + 1)).card ≤ Fintype.card V := Finset.card_le_univ _
    have h3 : Fintype.card V < 2 ^ (Fintype.card V + 1) :=
      lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
    omega
  exact ⟨Nat.find hex, Nat.find_spec hex, fun r hr ↦ by_contra fun h ↦ Nat.find_min hex hr h⟩

/-- Construct a tadpole of size `≤ 2 * (r₀ + 1)` at the minimal radius `r₀` where `IsTreeBall`
fails. -/
private lemma exists_tadpole_at_min_radius {G : Combinatorics.Multigraph V E} {v : V} {r₀ : ℕ}
    (hnot : ¬ IsTreeBall G v r₀) (hprev : ∀ r < r₀, IsTreeBall G v r) :
    ∃ pV pE cV cE, IsMultigraphTadpole G v pV pE cV cE ∧
      pV.length + cV.length ≤ 2 * (r₀ + 1) := by
  classical
  rcases Nat.eq_zero_or_pos r₀ with rfl | hr₀
  · have hloop : ∃ e : E, G.ends e = s(v, v) := by
      by_contra hno
      push Not at hno
      apply hnot
      refine ⟨fun u hu e ↦ ?_, fun u hu w hw hne ↦ ?_, fun i hi u hu w hw hadj ↦ ?_,
        fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
      · rw [bfsBall_zero, Finset.mem_singleton] at hu; subst hu; exact hno e
      · rw [bfsBall_zero, Finset.mem_singleton] at hu hw; exact absurd (hu.trans hw.symm) hne
      · have hi0 : i = 0 := by omega
        subst hi0
        rw [bfsLayer_zero, Finset.mem_singleton] at hu hw
        exact hadj.ne (hu.trans hw.symm)
    obtain ⟨e, he⟩ := hloop
    refine ⟨[v], [], [v], [e], ?_, by norm_num⟩
    refine ⟨isMultigraphPath_singleton G v, ?_, rfl, rfl, by simp⟩
    refine ⟨rfl, le_rfl, List.nodup_singleton v, List.nodup_singleton e, fun i hi ↦ ?_⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simpa using (G.isLink_iff).mpr he
  · have htb : IsTreeBall G v (r₀ - 1) := hprev (r₀ - 1) (by omega)
    set d := r₀ - 1
    have hr₀_eq : r₀ = d + 1 := by omega
    by_cases h1 : ∃ u ∈ bfsBall G v r₀, ∃ e : E, G.ends e = s(u, u)
    · obtain ⟨u, hu, e, he⟩ := h1
      have hu_lay : u ∈ bfsLayer G v r₀ := by
        rw [hr₀_eq, mem_bfsBall_succ_iff] at hu
        exact hr₀_eq ▸ hu.resolve_left fun hprev_u ↦ htb.1 u hprev_u e he
      obtain ⟨P, hPlast⟩ := exists_layeredPath r₀ u hu_lay
      have hcyc : IsMultigraphCycle G [u] [e] :=
        ⟨rfl, le_rfl, List.nodup_singleton u, List.nodup_singleton e, fun i hi ↦ by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          simpa using (G.isLink_iff).mpr he⟩
      have hdisj : List.Disjoint P.verts.dropLast [u] := by
        intro a ha hau
        rw [List.mem_singleton] at hau; subst hau
        rcases List.mem_iff_getElem.mp ha with ⟨i, hi, hi_eq⟩
        rw [List.length_dropLast, P.len] at hi
        have hlay := mem_bfsLayer.mp (P.layer_mem i (by rw [P.len]; omega))
        simp only [List.getElem_dropLast] at hi_eq
        rw [hi_eq, mem_bfsLayer.mp hu_lay] at hlay
        have : r₀ = i := by exact_mod_cast hlay
        omega
      refine ⟨P.verts, P.edges, [u], [e],
        ⟨P.isPath, hcyc, layeredPath_head P, by simpa using hPlast, hdisj⟩, ?_⟩
      simp [P.len]
    · push Not at h1
      by_cases h2 : ∃ u ∈ bfsBall G v r₀, ∃ w ∈ bfsBall G v r₀,
          u ≠ w ∧ 2 ≤ G.edgeMultiplicity u w
      · obtain ⟨u, hu, w, hw, hne, hmult⟩ := h2
        rw [G.edgeMultiplicity_def] at hmult
        have hlt1 : 1 < (Finset.univ.filter fun e : E ↦ G.ends e = s(u, w)).card := by omega
        obtain ⟨e₁, he₁, e₂, he₂, hene⟩ := Finset.one_lt_card.mp hlt1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
        have hu_ed : ∃ du ≤ r₀, u ∈ bfsLayer G v du := by
          have h := mem_bfsBall.mp hu
          cases hd : G.toSimpleGraph.edist v u with
          | top => rw [hd] at h; exact absurd h (by simp)
          | coe du => exact ⟨du, by exact_mod_cast (hd ▸ h), mem_bfsLayer.mpr hd⟩
        have hw_ed : ∃ dw ≤ r₀, w ∈ bfsLayer G v dw := by
          have h := mem_bfsBall.mp hw
          cases hd : G.toSimpleGraph.edist v w with
          | top => rw [hd] at h; exact absurd h (by simp)
          | coe dw => exact ⟨dw, by exact_mod_cast (hd ▸ h), mem_bfsLayer.mpr hd⟩
        obtain ⟨du, hdu, hu_lay⟩ := hu_ed
        obtain ⟨dw, hdw, hw_lay⟩ := hw_ed
        have hmk : ∀ {a b : V} {da db : ℕ} (ha : a ∈ bfsLayer G v da) (hb : b ∈ bfsLayer G v db)
            (hdab : da ≤ db) (hdb : db ≤ r₀) (hab : a ≠ b)
            (he1 : G.ends e₁ = s(a, b)) (he2 : G.ends e₂ = s(a, b)),
            ∃ pV pE cV cE, IsMultigraphTadpole G v pV pE cV cE ∧
              pV.length + cV.length ≤ 2 * (r₀ + 1) := by
          intro a b da db ha hb hdab hdb hab he1 he2
          obtain ⟨P, hPlast⟩ := exists_layeredPath da a ha
          have hcyc : IsMultigraphCycle G [a, b] [e₁, e₂] := by
            refine ⟨rfl, by norm_num, by simp [hab], by simp [hene], fun i hi ↦ ?_⟩
            have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
            rcases hi2 with rfl | rfl
            · simpa using (G.isLink_iff).mpr he1
            · simpa using ((G.isLink_iff).mpr he2).symm
          have hdisj : List.Disjoint P.verts.dropLast [a, b] := by
            intro z hz hzab
            rcases List.mem_iff_getElem.mp hz with ⟨i, hi, hi_eq⟩
            rw [List.length_dropLast, P.len] at hi
            have hlay := mem_bfsLayer.mp (P.layer_mem i (by rw [P.len]; omega))
            simp only [List.getElem_dropLast] at hi_eq
            rw [hi_eq] at hlay
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hzab
            rcases hzab with rfl | rfl
            · rw [mem_bfsLayer.mp ha] at hlay
              have : da = i := by exact_mod_cast hlay
              omega
            · rw [mem_bfsLayer.mp hb] at hlay
              have : db = i := by exact_mod_cast hlay
              omega
          have hlen_le : P.verts.length + ([a, b] : List V).length ≤ 2 * (r₀ + 1) := by
            simp only [P.len, List.length_cons, List.length_nil]
            omega
          exact ⟨P.verts, P.edges, [a, b], [e₁, e₂],
            ⟨P.isPath, hcyc, layeredPath_head P, by simpa using hPlast, hdisj⟩, hlen_le⟩
        rcases le_total du dw with hle | hle
        · exact hmk hu_lay hw_lay hle hdw hne he₁ he₂
        · exact hmk hw_lay hu_lay hle hdu hne.symm
            (he₁.trans Sym2.eq_swap) (he₂.trans Sym2.eq_swap)
      · push Not at h2
        by_cases h3 : ∃ i ≤ r₀, ∃ x ∈ bfsLayer G v i, ∃ y ∈ bfsLayer G v i, G.Adj x y
        · obtain ⟨i, hi, x, hx, y, hy, hadj⟩ := h3
          have hi_eq : i = r₀ := by
            by_contra hne
            exact htb.2.2.1 i (by omega) x hx y hy hadj
          subst hi_eq
          obtain ⟨hxy, e, he⟩ := (G.adj_iff).mp hadj
          obtain ⟨u₁, hu₁, hadj₁⟩ := exists_parent_of_mem_bfsLayer_succ (hr₀_eq ▸ hx)
          obtain ⟨u₂, hu₂, hadj₂⟩ := exists_parent_of_mem_bfsLayer_succ (hr₀_eq ▸ hy)
          obtain ⟨_, f₁, hf₁⟩ := (G.adj_iff).mp hadj₁
          obtain ⟨_, f₂, hf₂⟩ := (G.adj_iff).mp hadj₂
          have hne_lay : ∀ z ∈ bfsLayer G v (d + 1), ∀ w ∈ bfsLayer G v d, z ≠ w := by
            intro z hz w hw hEq
            have h1 := mem_bfsLayer.mp hz; have h2 := mem_bfsLayer.mp hw
            rw [hEq, h2] at h1; have : d = d + 1 := by exact_mod_cast h1
            omega
          have hf1_ne_e : f₁ ≠ e := by
            rintro rfl
            have hm : u₁ ∈ G.ends f₁ := by rw [hf₁]; exact Sym2.mem_mk_left _ _
            rw [he, Sym2.mem_iff] at hm
            rcases hm with h | h
            · exact hne_lay x (hr₀_eq ▸ hx) u₁ hu₁ h.symm
            · exact hne_lay y (hr₀_eq ▸ hy) u₁ hu₁ h.symm
          have hf1_ne_f2 : f₁ ≠ f₂ := by
            rintro rfl
            have hm : x ∈ G.ends f₁ := by rw [hf₁]; exact Sym2.mem_mk_right _ _
            rw [hf₂, Sym2.mem_iff] at hm
            rcases hm with h | h
            · exact hne_lay x (hr₀_eq ▸ hx) u₂ hu₂ h
            · exact hxy h
          have he_ne_f2 : e ≠ f₂ := by
            rintro rfl
            have hm : u₂ ∈ G.ends e := by rw [hf₂]; exact Sym2.mem_mk_left _ _
            rw [he, Sym2.mem_iff] at hm
            rcases hm with h | h
            · exact hne_lay x (hr₀_eq ▸ hx) u₂ hu₂ h.symm
            · exact hne_lay y (hr₀_eq ▸ hy) u₂ hu₂ h.symm
          obtain ⟨pV, pE, cV, cE, htad, hlen⟩ := exists_tadpole_of_lca_bridge hu₁ hu₂
            [x, y] [f₁, e, f₂] rfl (by norm_num) (by simp [hxy])
            (by simp [hf1_ne_e, hf1_ne_f2, he_ne_f2])
            (fun z hz ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl <;> [exact hr₀_eq ▸ hx; exact hr₀_eq ▸ hy])
            (fun f hf ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
              rcases hf with rfl | rfl | rfl
              · exact ⟨x, hr₀_eq ▸ hx, by rw [hf₁]; exact Sym2.mem_mk_right _ _⟩
              · exact ⟨x, hr₀_eq ▸ hx, by rw [he]; exact Sym2.mem_mk_left _ _⟩
              · exact ⟨y, hr₀_eq ▸ hy, by rw [hf₂]; exact Sym2.mem_mk_right _ _⟩)
            ((G.isLink_iff).mpr hf₁)
            (fun j hj ↦ by
              have hj0 : j = 0 := by simp at hj; omega
              subst hj0; exact (G.isLink_iff).mpr he)
            (((G.isLink_iff).mpr hf₂).symm)
            (fun hm1 ↦ by simp at hm1)
          exact ⟨pV, pE, cV, cE, htad, by simp at hlen; omega⟩
        · push Not at h3
          have h4 : ∃ i < r₀, ∃ x ∈ bfsLayer G v (i + 1),
              ∃ p₁ ∈ bfsLayer G v i, ∃ p₂ ∈ bfsLayer G v i,
                G.Adj p₁ x ∧ G.Adj p₂ x ∧ p₁ ≠ p₂ := by
            by_contra hno
            push Not at hno
            apply hnot
            refine ⟨h1, fun u hu w hw hne ↦ Nat.lt_succ_iff.mp (h2 u hu w hw hne), h3,
              fun i hi x hx p₁ hp₁ p₂ hp₂ ha₁ ha₂ ↦ ?_⟩
            exact hno i hi x hx p₁ hp₁ p₂ hp₂ ha₁ ha₂
          obtain ⟨i, hi, x, hx, p₁, hp₁, p₂, hp₂, ha₁, ha₂, hneq⟩ := h4
          have hi_eq : i = d := by
            by_contra hne
            exact hneq (htb.2.2.2 i (by omega) x hx p₁ hp₁ p₂ hp₂ ha₁ ha₂)
          subst hi_eq
          obtain ⟨_, f₁, hf₁⟩ := (G.adj_iff).mp ha₁
          obtain ⟨_, f₂, hf₂⟩ := (G.adj_iff).mp ha₂
          have hf1_ne_f2 : f₁ ≠ f₂ := by
            rintro rfl
            have hm : p₁ ∈ G.ends f₁ := by rw [hf₁]; exact Sym2.mem_mk_left _ _
            rw [hf₂, Sym2.mem_iff] at hm
            rcases hm with h | h
            · exact hneq h
            · have h1 := mem_bfsLayer.mp hp₁; have h2 := mem_bfsLayer.mp hx
              rw [h, h2] at h1; have : d + 1 = d := by exact_mod_cast h1
              omega
          obtain ⟨pV, pE, cV, cE, htad, hlen⟩ := exists_tadpole_of_lca_bridge hp₁ hp₂
            [x] [f₁, f₂] rfl le_rfl (List.nodup_singleton x) (by simp [hf1_ne_f2])
            (fun z hz ↦ by rw [List.mem_singleton.mp hz]; exact hx)
            (fun f hf ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
              rcases hf with rfl | rfl
              · exact ⟨x, hx, by rw [hf₁]; exact Sym2.mem_mk_right _ _⟩
              · exact ⟨x, hx, by rw [hf₂]; exact Sym2.mem_mk_right _ _⟩)
            ((G.isLink_iff).mpr hf₁)
            (fun j hj ↦ by simp at hj)
            (((G.isLink_iff).mpr hf₂).symm)
            (fun _ ↦ hneq)
          exact ⟨pV, pE, cV, cE, htad, by simp at hlen; omega⟩

/-- Sharp BFS tadpole theorem: under the hypotheses of Claim 4 (``),
there exists a tadpole at `v` with `k + ℓ ≤ max 4 (2 * Real.logb 2 s + 4)` and
`k + ℓ ≤ 4 * Real.logb 2 s`. -/
theorem claim_bfs_tadpole_sharp (G : Combinatorics.Multigraph V E) (v : V)
    (hs : 2 ≤ Fintype.card V) (hdegv : 1 ≤ G.vertexDegree v)
    (hdegu : ∀ u : V, u ≠ v → 3 ≤ G.vertexDegree u) :
    ∃ pV pE cV cE, IsMultigraphTadpole G v pV pE cV cE ∧
      (pV.length + cV.length : ℝ) ≤ max 4 (2 * Real.logb 2 (Fintype.card V) + 4) ∧
      (pV.length + cV.length : ℝ) ≤ 4 * Real.logb 2 (Fintype.card V) := by
  obtain ⟨r₀, hnot, hprev⟩ := exists_min_not_isTreeBall hdegv hdegu
  obtain ⟨pV, pE, cV, cE, htad, hlen⟩ := exists_tadpole_at_min_radius hnot hprev
  have hs_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  have hlog_ge_one : (1 : ℝ) ≤ Real.logb 2 (Fintype.card V) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hs_pos, Real.rpow_one]
    exact_mod_cast hs
  rcases Nat.lt_or_ge r₀ 2 with hr₀_lt | hr₀_ge
  · have h4 : (pV.length + cV.length : ℝ) ≤ 4 := by
      exact_mod_cast (show pV.length + cV.length ≤ 4 by omega)
    exact ⟨pV, pE, cV, cE, htad, h4.trans (le_max_left _ _), by linarith⟩
  · have htb : IsTreeBall G v (r₀ - 1) := hprev (r₀ - 1) (by omega)
    have hball_ge : 2 ^ (r₀ - 1) ≤ (bfsBall G v (r₀ - 1)).card :=
      htb.card_bfsBall_ge hdegv hdegu (by omega)
    have hlayer_nonempty : (bfsLayer G v r₀).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsub : r₀ - 1 + 1 = r₀ := by omega
      have hbeq : bfsBall G v r₀ = bfsBall G v (r₀ - 1) := by
        ext u
        rw [← hsub, mem_bfsBall_succ_iff, hsub, hempty]
        simp
      apply hnot
      refine ⟨fun u hu ↦ htb.1 u (hbeq ▸ hu),
        fun u hu w hw ↦ htb.2.1 u (hbeq ▸ hu) w (hbeq ▸ hw),
        fun i hi u hu w hw ↦ ?_,
        fun i hi u hu ↦ ?_⟩
      · rcases Nat.eq_or_lt_of_le hi with rfl | hlt
        · rw [hempty] at hu; exact absurd hu (Finset.notMem_empty _)
        · exact htb.2.2.1 i (by omega) u hu w hw
      · rcases Nat.eq_or_lt_of_le (Nat.lt_iff_add_one_le.mp hi) with heq | hlt
        · rw [heq, hempty] at hu; exact absurd hu (Finset.notMem_empty _)
        · exact htb.2.2.2 i (by omega) u hu
    have hs_gt : 2 ^ (r₀ - 1) < Fintype.card V := by
      have hsub : r₀ - 1 + 1 = r₀ := by omega
      have hle : (bfsBall G v r₀).card ≤ Fintype.card V := Finset.card_le_univ _
      rw [← hsub, card_bfsBall_succ, hsub] at hle
      have hpos : 1 ≤ (bfsLayer G v r₀).card := Finset.card_pos.mpr hlayer_nonempty
      omega
    have hr₀_log : (r₀ - 1 : ℝ) < Real.logb 2 (Fintype.card V) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) hs_pos]
      have hpow : ((2 : ℝ) ^ (r₀ - 1 : ℕ)) < (Fintype.card V : ℝ) := by exact_mod_cast hs_gt
      have hcast : ((r₀ - 1 : ℕ) : ℝ) = (r₀ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rwa [← hcast, Real.rpow_natCast]
    have hsharp : (pV.length + cV.length : ℝ) ≤ 2 * Real.logb 2 (Fintype.card V) + 4 := by
      have h1 : (pV.length + cV.length : ℝ) ≤ 2 * ((r₀ : ℝ) + 1) := by exact_mod_cast hlen
      linarith
    have h4log : (pV.length + cV.length : ℝ) ≤ 4 * Real.logb 2 (Fintype.card V) := by
      rcases Nat.lt_or_ge (Fintype.card V) 4 with hs4 | hs4
      · have hs3 : Fintype.card V = 3 := by
          have : 2 ≤ 2 ^ (r₀ - 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (r₀ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hr2 : r₀ = 2 := by
          by_contra hne
          have : 4 ≤ 2 ^ (r₀ - 1) := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (r₀ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hlen6 : (pV.length + cV.length : ℝ) ≤ 6 := by
          exact_mod_cast (show pV.length + cV.length ≤ 6 by omega)
        have h6 : (6 : ℝ) ≤ 4 * Real.logb 2 (Fintype.card V) := by
          rw [hs3, Nat.cast_ofNat]
          have hlog3 : (6 : ℝ) / 4 ≤ Real.logb 2 (3 : ℝ) := by
            rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
            have hpow : ((2 : ℝ) ^ ((6 : ℝ) / 4)) ^ (4 : ℕ) ≤ (3 : ℝ) ^ (4 : ℕ) := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
              norm_num
            exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow
          linarith
        linarith
      · have hlog2 : (2 : ℝ) ≤ Real.logb 2 (Fintype.card V) := by
          rw [Real.le_logb_iff_rpow_le (by norm_num) hs_pos]
          have : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
          rw [this]
          exact_mod_cast hs4
        linarith
    exact ⟨pV, pE, cV, cE, htad, hsharp.trans (le_max_right _ _), h4log⟩

/-- **Claim 4 (``)**: Let `G = (V, E)` be a multigraph with
`|V| = s ≥ 2` vertices and `v ∈ V` such that `deg(v) ≥ 1` and `deg(u) ≥ 3` for all `u ≠ v`.
Then `G` contains a simple path `(p₁, ..., pₖ)` and a cycle `(c₁, ..., c_ℓ)` forming a tadpole
at `v` (`p₁ = v`, `pₖ = c₁`, `k ≥ 1`, `ℓ ≥ 1`, internal path vertices disjoint from the cycle)
with `k + ℓ ≤ 4 * log₂(s)`. -/
theorem claim_bfs_tadpole (G : Combinatorics.Multigraph V E) (v : V)
    (hs : 2 ≤ Fintype.card V) (hdegv : 1 ≤ G.vertexDegree v)
    (hdegu : ∀ u : V, u ≠ v → 3 ≤ G.vertexDegree u) :
    ∃ pV pE cV cE, IsMultigraphTadpole G v pV pE cV cE ∧
      (pV.length + cV.length : ℝ) ≤ 4 * Real.logb 2 (Fintype.card V) := by
  obtain ⟨pV, pE, cV, cE, htad, _, h4log⟩ := claim_bfs_tadpole_sharp G v hs hdegv hdegu
  exact ⟨pV, pE, cV, cE, htad, h4log⟩

end BfsTree

end Papers.arxiv_2108_05970
