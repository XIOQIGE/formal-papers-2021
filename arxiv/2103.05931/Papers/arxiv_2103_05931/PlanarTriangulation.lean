module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Inkulu, A. Singh, "Vertex Fault-Tolerant
   Spanners for Weighted Points in Polygonal Domains", arXiv:2103.05931,
   https://arxiv.org/abs/2103.05931. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
import PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation
import PaperLib.Combinatorics.StructuralDecomposition.PlanarTwoSum
import PaperLib.Combinatorics.StructuralDecomposition.WagnerPlanarMap
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski

/-!
# Combinatorial Triangulation of Finite Planar Graphs

This module provides three unconditional graph-theoretic bridges under standard Lean axioms (zero
megatheorems) needed for our combinatorial Lipton–Tarjan proof of **Theorem 2** (`thm4`) in
`PlanarSeparator.lean`:

1. `isWagnerPlanar_of_isTopologicallyPlanar`: every topologically planar graph excludes both `K₅`
   and `K₃,₃` as graph minors (directly from `PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski`
   via the 4-terminal spider dichotomy).
2. `exists_twoConnected_isWagnerPlanar_supergraph`: every finite Wagner-planar graph on `≥ 3`
   vertices embeds as a spanning subgraph of a `2`-vertex-connected Wagner-planar graph (via
   bridge, degree-`2` triangle, and `2`-clique-sum closure of `IsWagnerPlanar`).
3. `exists_planarMap_triangulation`: every finite `2`-vertex-connected Wagner-planar graph embeds
   as a spanning subgraph of a `2`-vertex-connected graph admitting a combinatorial `PlanarMap` in
   which **every** face has length `3` (`∀ d, (M.facePerm ^ 3) d = d`), obtained by applying
   `PlanarTwoSum.exists_planarMap_supergraph_of_isWagnerPlanar_twoConnected` and
   `NearTriangulation.exists_nearTriangulation` twice.
-/

public section

namespace Papers.arxiv_2103_05931

open SimpleGraph

/-! ### 1. Topological Planarity Implies Wagner Planarity (Standard Lean Axioms) -/

section TopToWagner

private lemma exists_path_hit_first {U : Type*} {H : SimpleGraph U} {S : Set U}
    {u v : U} (p : H.Walk u v) (hv : v ∈ S) :
    ∃ (y : U) (q : H.Walk u y), y ∈ S ∧ q.IsPath ∧ ∀ z ∈ q.support, z ∈ S → z = y := by
  classical
  induction p with
  | @nil u => exact ⟨u, .nil, hv, Walk.IsPath.nil, fun _ hz _ ↦ List.mem_singleton.mp hz⟩
  | @cons u w v h rest ih =>
    by_cases hu : u ∈ S
    · exact ⟨u, .nil, hu, Walk.IsPath.nil, fun _ hz _ ↦ List.mem_singleton.mp hz⟩
    · obtain ⟨y, q, hy, _, hfirst⟩ := ih hv
      let r := (Walk.cons h q).toPath
      refine ⟨y, r.1, hy, r.2, fun z hz hzS ↦ ?_⟩
      rcases List.mem_cons.mp (Walk.support_toPath_subset_support (Walk.cons h q) hz) with
        rfl | hzq
      · exact (hu hzS).elim
      · exact hfirst z hzq hzS

private lemma connected_induce_support {U : Type*} {H : SimpleGraph U} {a b : U}
    (w : H.Walk a b) : (H.induce {v : U | v ∈ w.support}).Connected := by
  classical
  have ha : a ∈ {v : U | v ∈ w.support} := w.start_mem_support
  let _ : Nonempty {v : U | v ∈ w.support} := ⟨⟨a, ha⟩⟩
  refine Connected.mk fun x y ↦ ?_
  have hreach : ∀ z : {v : U | v ∈ w.support},
      (H.induce {v : U | v ∈ w.support}).Reachable ⟨a, ha⟩ z := fun ⟨z, hz⟩ ↦
    ⟨(w.takeUntil z hz).induce _ fun _ hmem ↦ w.support_takeUntil_subset_support hz hmem⟩
  exact (hreach x).symm.trans (hreach y)

private lemma connected_induce_union_of_mem {U : Type*} {H : SimpleGraph U} {A B : Set U}
    (hA : (H.induce A).Connected) (hB : (H.induce B).Connected)
    {v₀ : U} (hvA : v₀ ∈ A) (hvB : v₀ ∈ B) : (H.induce (A ∪ B)).Connected := by
  let _ : Nonempty (A ∪ B : Set U) := ⟨⟨v₀, Or.inl hvA⟩⟩
  let fA : H.induce A →g H.induce (A ∪ B) := ⟨fun t ↦ ⟨t.1, Or.inl t.2⟩, fun h ↦ h⟩
  let fB : H.induce B →g H.induce (A ∪ B) := ⟨fun t ↦ ⟨t.1, Or.inr t.2⟩, fun h ↦ h⟩
  refine Connected.mk fun x y ↦ ?_
  have hreach : ∀ z : (A ∪ B : Set U), (H.induce (A ∪ B)).Reachable ⟨v₀, Or.inl hvA⟩ z := by
    rintro ⟨z, hzA | hzB⟩
    · obtain ⟨p⟩ := hA ⟨v₀, hvA⟩ ⟨z, hzA⟩; exact ⟨p.map fA⟩
    · obtain ⟨p⟩ := hB ⟨v₀, hvB⟩ ⟨z, hzB⟩; exact ⟨p.map fB⟩
  exact (hreach x).symm.trans (hreach y)

private lemma connected_induce_image_val {V : Type*} {G : SimpleGraph V} {B : Set V}
    {X : Set (B : Set V)} (hX : ((G.induce B).induce X).Connected) :
    (G.induce (Subtype.val '' X)).Connected := by
  let f : (G.induce B).induce X →g G.induce (Subtype.val '' X) :=
    ⟨fun t ↦ ⟨t.1.1, ⟨t.1, t.2, rfl⟩⟩, fun h ↦ h⟩
  obtain ⟨x₀⟩ := hX.nonempty
  let _ : Nonempty (Subtype.val '' X : Set V) := ⟨f x₀⟩
  refine Connected.mk fun ⟨u, a, ha, hua⟩ ⟨v, b, hb, hvb⟩ ↦ ?_
  obtain ⟨p⟩ := hX ⟨a, ha⟩ ⟨b, hb⟩
  exact ⟨(p.map f).copy (Subtype.ext hua) (Subtype.ext hvb)⟩

private lemma eq_of_mem_takeUntil_of_mem_dropUntil {U : Type*} [DecidableEq U] {H : SimpleGraph U}
    {a b x : U} {p : H.Walk a b} (hp : p.IsPath) (hx : x ∈ p.support) {z : U}
    (h1 : z ∈ (p.takeUntil x hx).support) (h2 : z ∈ (p.dropUntil x hx).support) : z = x := by
  by_contra hzx
  have hnd := hp.support_nodup
  rw [← Walk.take_spec p hx, Walk.support_append, List.nodup_append] at hnd
  have htail : z ∈ (p.dropUntil x hx).support.tail := by
    cases hq : p.dropUntil x hx with
    | nil => rw [hq, Walk.support_nil, List.mem_singleton] at h2; exact (hzx h2).elim
    | cons _ _ =>
      rw [hq, Walk.support_cons, List.mem_cons] at h2; simpa [hq] using h2.resolve_left hzx
  exact hnd.2.2 z h1 z htail rfl

private lemma split_spider_at_leg {U : Type*} {H : SimpleGraph U}
    {x y v₀ v₁ v₂ v₃ : U} {r₀ : H.Walk x v₀} {r₁ : H.Walk x v₁} {r₂ : H.Walk x v₂}
    {q : H.Walk v₃ y} (hr₀ : r₀.IsPath) (hy : y ∈ r₀.support) (hyx : y ≠ x)
    (h01 : ∀ z, z ∈ r₀.support → z ∈ r₁.support → z = x)
    (h02 : ∀ z, z ∈ r₀.support → z ∈ r₂.support → z = x)
    (hq : ∀ z ∈ q.support, (z ∈ r₀.support ∨ z ∈ r₁.support ∨ z ∈ r₂.support) → z = y) :
    ∃ X Y : Set U, (H.induce X).Connected ∧ (H.induce Y).Connected ∧ Disjoint X Y ∧
      v₀ ∈ X ∧ v₃ ∈ X ∧ v₁ ∈ Y ∧ v₂ ∈ Y ∧ ∃ a ∈ X, ∃ b ∈ Y, H.Adj a b := by
  classical
  let t := r₀.takeUntil y hy
  let d := r₀.dropUntil y hy
  have hrev_path : t.reverse.IsPath := (hr₀.takeUntil hy).reverse
  cases hrev : t.reverse with
  | nil => exact (hyx rfl).elim
  | @cons _ w _ hyw t' =>
    rw [hrev, Walk.cons_isPath_iff] at hrev_path
    have ht'_sub : ∀ z, z ∈ t'.support → z ∈ t.support ∧ z ≠ y := fun z hz ↦ by
      have hmem : z ∈ t.reverse.support := by rw [hrev]; exact List.mem_cons_of_mem _ hz
      rw [Walk.support_reverse, List.mem_reverse] at hmem
      exact ⟨hmem, fun hzy ↦ hrev_path.2 (hzy ▸ hz)⟩
    let X : Set U := {z | z ∈ d.support} ∪ {z | z ∈ q.support}
    let Y : Set U := ({z | z ∈ t'.support} ∪ {z | z ∈ r₁.support}) ∪ {z | z ∈ r₂.support}
    refine ⟨X, Y,
      connected_induce_union_of_mem (connected_induce_support d) (connected_induce_support q)
        d.start_mem_support q.end_mem_support,
      connected_induce_union_of_mem
        (connected_induce_union_of_mem (connected_induce_support t') (connected_induce_support r₁)
          t'.end_mem_support r₁.start_mem_support)
        (connected_induce_support r₂) (Or.inl t'.end_mem_support) r₂.start_mem_support,
      ?_, Or.inl d.end_mem_support, Or.inr q.start_mem_support,
      Or.inl (Or.inr r₁.end_mem_support), Or.inr r₂.end_mem_support,
      y, Or.inl d.start_mem_support, w, Or.inl (Or.inl t'.start_mem_support), hyw⟩
    refine Set.disjoint_left.mpr fun z hzX hzY ↦ ?_
    rcases hzX with hzd | hzq
    · change z ∈ (r₀.dropUntil y hy).support at hzd
      have hzr₀ : z ∈ r₀.support := r₀.support_dropUntil_subset_support hy hzd
      rcases hzY with (hzt' | hzr₁) | hzr₂
      · exact (ht'_sub z hzt').2
          (eq_of_mem_takeUntil_of_mem_dropUntil hr₀ hy (ht'_sub z hzt').1 hzd)
      · exact hyx (eq_of_mem_takeUntil_of_mem_dropUntil hr₀ hy t.start_mem_support
          (h01 z hzr₀ hzr₁ ▸ hzd)).symm
      · exact hyx (eq_of_mem_takeUntil_of_mem_dropUntil hr₀ hy t.start_mem_support
          (h02 z hzr₀ hzr₂ ▸ hzd)).symm
    · have hy_eq : z = y := by
        rcases hzY with (hzt' | hzr₁) | hzr₂
        · exact hq z hzq (Or.inl (r₀.support_takeUntil_subset_support hy (ht'_sub z hzt').1))
        · exact hq z hzq (Or.inr (Or.inl hzr₁))
        · exact hq z hzq (Or.inr (Or.inr hzr₂))
      subst hy_eq
      rcases hzY with (hzt' | hzr₁) | hzr₂
      · exact (ht'_sub z hzt').2 rfl
      · exact hyx (h01 z hy hzr₁)
      · exact hyx (h02 z hy hzr₂)

private lemma connected_four_terminals {U : Type*} {H : SimpleGraph U}
    (hH : H.Connected) (u : Fin 4 → U) :
    (∃ (c : U) (p : ∀ k : Fin 4, H.Walk c (u k)),
      (∀ k, (p k).IsPath) ∧
        ∀ k l, k ≠ l → ∀ z, z ∈ (p k).support → z ∈ (p l).support → z = c) ∨
      (∃ (e : Fin 4 ≃ Fin 4) (X Y : Set U),
        (H.induce X).Connected ∧ (H.induce Y).Connected ∧ Disjoint X Y ∧
          u (e 0) ∈ X ∧ u (e 1) ∈ X ∧ u (e 2) ∈ Y ∧ u (e 3) ∈ Y ∧
          ∃ a ∈ X, ∃ b ∈ Y, H.Adj a b) := by
  classical
  let p01 := (hH (u 0) (u 1)).some.toPath
  obtain ⟨x, q2, hx, hq2, hq2_first⟩ :=
    exists_path_hit_first (S := {z | z ∈ p01.1.support})
      (hH (u 2) (u 0)).some p01.1.start_mem_support
  let r0 : H.Walk x (u 0) := (p01.1.takeUntil x hx).reverse
  let r1 : H.Walk x (u 1) := p01.1.dropUntil x hx
  let r2 : H.Walk x (u 2) := q2.reverse
  have hr0 : r0.IsPath := (p01.2.takeUntil hx).reverse
  have hr1 : r1.IsPath := p01.2.dropUntil hx
  have hr2 : r2.IsPath := hq2.reverse
  have h01 : ∀ z, z ∈ r0.support → z ∈ r1.support → z = x := fun z h0 h1 ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at h0
    exact eq_of_mem_takeUntil_of_mem_dropUntil p01.2 hx h0 h1
  have h02 : ∀ z, z ∈ r0.support → z ∈ r2.support → z = x := fun z h0 h2 ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at h0 h2
    exact hq2_first z h2 (p01.1.support_takeUntil_subset_support hx h0)
  have h12 : ∀ z, z ∈ r1.support → z ∈ r2.support → z = x := fun z h1 h2 ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at h2
    exact hq2_first z h2 (p01.1.support_dropUntil_subset_support hx h1)
  obtain ⟨y, q3, hy, hq3, hq3_first⟩ :=
    exists_path_hit_first (S := {z | z ∈ r0.support ∨ z ∈ r1.support ∨ z ∈ r2.support})
      (hH (u 3) x).some (Or.inl r0.start_mem_support)
  by_cases hyx : y = x
  · subst hyx; left
    have hr3 : q3.reverse.IsPath := hq3.reverse
    let p : ∀ k : Fin 4, H.Walk y (u k)
      | 0 => r0 | 1 => r1 | 2 => r2 | 3 => q3.reverse
    have h3 : ∀ z, z ∈ q3.reverse.support →
        (z ∈ r0.support ∨ z ∈ r1.support ∨ z ∈ r2.support) → z = y := fun z hz hS ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hz; exact hq3_first z hz hS
    refine ⟨y, p, fun k ↦ by fin_cases k <;> assumption, fun k l hkl z hzk hzl ↦ ?_⟩
    fin_cases k <;> fin_cases l
    all_goals first
      | exact (hkl rfl).elim | exact h01 z hzk hzl | exact h01 z hzl hzk
      | exact h02 z hzk hzl | exact h02 z hzl hzk | exact h12 z hzk hzl | exact h12 z hzl hzk
      | exact h3 z hzl (Or.inl hzk) | exact h3 z hzl (Or.inr (Or.inl hzk))
      | exact h3 z hzl (Or.inr (Or.inr hzk)) | exact h3 z hzk (Or.inl hzl)
      | exact h3 z hzk (Or.inr (Or.inl hzl)) | exact h3 z hzk (Or.inr (Or.inr hzl))
  · right
    rcases hy with hy0 | hy1 | hy2
    · obtain ⟨X, Y, hX, hY, hXY, h0, h3, h1, h2, hE⟩ :=
        split_spider_at_leg hr0 hy0 hyx h01 h02 hq3_first
      refine ⟨Equiv.swap (1 : Fin 4) 3, X, Y, hX, hY, hXY, ?_, ?_, ?_, ?_, hE⟩ <;>
        simpa [Equiv.swap_apply_def]
    · obtain ⟨X, Y, hX, hY, hXY, h1, h3, h0, h2, hE⟩ :=
        split_spider_at_leg hr1 hy1 hyx (fun z ha hb ↦ h01 z hb ha) h12
          (fun z hz h ↦ hq3_first z hz (by tauto))
      refine ⟨(Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap 0 3), X, Y, hX, hY, hXY,
        ?_, ?_, ?_, ?_, hE⟩ <;> simpa [Equiv.swap_apply_def]
    · obtain ⟨X, Y, hX, hY, hXY, h2, h3, h0, h1, hE⟩ :=
        split_spider_at_leg hr2 hy2 hyx (fun z ha hb ↦ h02 z hb ha)
          (fun z ha hb ↦ h12 z hb ha) (fun z hz h ↦ hq3_first z hz (by tauto))
      refine ⟨(Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 1 3), X, Y, hX, hY, hXY,
        ?_, ?_, ?_, ?_, hE⟩ <;> simpa [Equiv.swap_apply_def]

/-- Every topologically planar simple graph is Wagner-planar (excludes `K₅` and `K₃,₃` as minors),
proved unconditionally under standard Lean axioms directly from `PlanarGraph.Kuratowski`. -/
theorem isWagnerPlanar_of_isTopologicallyPlanar {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) : G.IsWagnerPlanar := by
  classical
  have hnot33 : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G :=
    hG.not_isMinor_completeBipartiteGraph_fin3
  refine ⟨fun h5 ↦ ?_, hnot33⟩
  obtain ⟨B, hBne, hBconn, hBdisj, hBadj⟩ := (isMinor_iff _ _).mp h5
  have hedge : ∀ (i j : Fin 5), i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y := fun _ _ hij ↦ hBadj hij
  let att : ∀ (i j : Fin 5), i ≠ j → B i := fun i j hij ↦
    if _ : i < j then ⟨(hedge i j hij).choose, (hedge i j hij).choose_spec.1⟩
    else ⟨(hedge j i hij.symm).choose_spec.2.choose,
      (hedge j i hij.symm).choose_spec.2.choose_spec.1⟩
  have hatt_adj : ∀ (i j : Fin 5) (hij : i ≠ j), G.Adj (att i j hij).1 (att j i hij.symm).1 := by
    intro i j hij; dsimp [att]; split_ifs with h1 h2 h2
    · exact (lt_asymm h1 h2).elim
    · exact (hedge i j hij).choose_spec.2.choose_spec.2
    · exact (hedge j i hij.symm).choose_spec.2.choose_spec.2.symm
    · exact (hij (le_antisymm (not_lt.mp h2) (not_lt.mp h1))).elim
  have hcase : ∀ i : Fin 5,
      ∃ (c : B i) (p : ∀ (j : Fin 5) (hij : i ≠ j), (G.induce (B i)).Walk c (att i j hij)),
        (∀ j hij, (p j hij).IsPath) ∧
          ∀ j₁ j₂ (h₁ : i ≠ j₁) (h₂ : i ≠ j₂), j₁ ≠ j₂ →
            ∀ z, z ∈ (p j₁ h₁).support → z ∈ (p j₂ h₂).support → z = c := by
    intro i
    let emb : Fin 4 ↪ Fin 5 := Fin.succAboveEmb i
    have hemb_ne : ∀ k : Fin 4, i ≠ emb k := fun k ↦ (Fin.succAbove_ne i k).symm
    rcases connected_four_terminals (hBconn i) (fun k ↦ att i (emb k) (hemb_ne k)) with
      ⟨c, p, hp_path, hp_disj⟩ | ⟨e, X, Y, hX, hY, hXY, hx0, hx1, hy2, hy3, a, haX, b, hbY, hab⟩
    · have hcongr : ∀ {j₁ j₂ : Fin 5} (h₁ : i ≠ j₁) (h₂ : i ≠ j₂), j₁ = j₂ →
          att i j₁ h₁ = att i j₂ h₂ := by rintro j _ _ _ rfl; rfl
      refine ⟨c, fun j hij ↦ (p (Fin.exists_succAbove_eq hij.symm).choose).copy rfl
          (hcongr (hemb_ne _) hij (Fin.exists_succAbove_eq hij.symm).choose_spec),
        fun j hij ↦ by
          rw [Walk.isPath_def, Walk.support_copy]; exact (hp_path _).support_nodup,
        fun j₁ j₂ h₁ h₂ hne z hz₁ hz₂ ↦ ?_⟩
      set k₁ := (Fin.exists_succAbove_eq h₁.symm).choose
      set k₂ := (Fin.exists_succAbove_eq h₂.symm).choose
      have hk₁ : emb k₁ = j₁ := (Fin.exists_succAbove_eq h₁.symm).choose_spec
      have hk₂ : emb k₂ = j₂ := (Fin.exists_succAbove_eq h₂.symm).choose_spec
      rw [Walk.support_copy] at hz₁ hz₂
      exact hp_disj k₁ k₂ (fun h ↦ hne (hk₁.symm.trans (h ▸ hk₂))) z hz₁ hz₂
    · exfalso; apply hnot33
      let X' : Set V := Subtype.val '' X
      let Y' : Set V := Subtype.val '' Y
      have hX'_sub : X' ⊆ B i := fun _ ⟨t, _, ht⟩ ↦ ht ▸ t.2
      have hY'_sub : Y' ⊆ B i := fun _ ⟨t, _, ht⟩ ↦ ht ▸ t.2
      have hXY' : Disjoint X' Y' := Set.disjoint_image_of_injective Subtype.val_injective hXY
      have hne_all : ∀ k l : Fin 4, k ≠ l → emb (e k) ≠ emb (e l) :=
        fun _ _ hkl ↦ emb.injective.ne (e.injective.ne hkl)
      let M : Fin 3 ⊕ Fin 3 → Set V
        | Sum.inl 0 => X' | Sum.inl 1 => B (emb (e 2)) | Sum.inl 2 => B (emb (e 3))
        | Sum.inr 0 => Y' | Sum.inr 1 => B (emb (e 0)) | Sum.inr 2 => B (emb (e 1))
      refine (isMinor_iff _ _).mpr ⟨M, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
      · rintro (r | r) <;> fin_cases r <;> first
          | exact hBne _ | exact ⟨a.1, ⟨a, haX, rfl⟩⟩ | exact ⟨b.1, ⟨b, hbY, rfl⟩⟩
      · rintro (r | r) <;> fin_cases r <;> first
          | exact hBconn _ | exact connected_induce_image_val hX
          | exact connected_induce_image_val hY
      · intro u v huv
        have hdisj_X : ∀ k : Fin 4, Disjoint X' (B (emb (e k))) :=
          fun k ↦ (hBdisj (hemb_ne (e k))).mono_left hX'_sub
        have hdisj_Y : ∀ k : Fin 4, Disjoint Y' (B (emb (e k))) :=
          fun k ↦ (hBdisj (hemb_ne (e k))).mono_left hY'_sub
        rcases u with r | r <;> rcases v with s | s <;> fin_cases r <;> fin_cases s
        all_goals first
          | exact (huv rfl).elim | exact hXY' | exact hXY'.symm
          | exact hdisj_X _ | exact (hdisj_X _).symm | exact hdisj_Y _ | exact (hdisj_Y _).symm
          | exact hBdisj (hne_all _ _ (by decide))
      · have hpair : ∀ (r s : Fin 3), ∃ x ∈ M (Sum.inl r), ∃ y ∈ M (Sum.inr s), G.Adj x y := by
          let hk := fun k : Fin 4 ↦ hemb_ne (e k)
          intro r s; fin_cases r <;> fin_cases s
          · exact ⟨a.1, ⟨a, haX, rfl⟩, b.1, ⟨b, hbY, rfl⟩, hab⟩
          · exact ⟨_, ⟨_, hx0, rfl⟩, _, (att _ i (hk 0).symm).2, hatt_adj i _ (hk 0)⟩
          · exact ⟨_, ⟨_, hx1, rfl⟩, _, (att _ i (hk 1).symm).2, hatt_adj i _ (hk 1)⟩
          · exact ⟨_, (att _ i (hk 2).symm).2, _, ⟨_, hy2, rfl⟩, hatt_adj _ i (hk 2).symm⟩
          · exact hBadj (hne_all 2 0 (by decide))
          · exact hBadj (hne_all 2 1 (by decide))
          · exact ⟨_, (att _ i (hk 3).symm).2, _, ⟨_, hy3, rfl⟩, hatt_adj _ i (hk 3).symm⟩
          · exact hBadj (hne_all 3 0 (by decide))
          · exact hBadj (hne_all 3 1 (by decide))
        rintro (r | r) (s | s) huv
        · simp at huv
        · exact hpair r s
        · obtain ⟨x, hx, y, hy, hxy⟩ := hpair s r; exact ⟨y, hy, x, hx, hxy.symm⟩
        · simp at huv
  apply hG.not_isTopologicalMinor_completeGraph_fin5
  let c : ∀ i : Fin 5, B i := fun i ↦ (hcase i).choose
  let p : ∀ (i j : Fin 5) (hij : i ≠ j), (G.induce (B i)).Walk (c i) (att i j hij) :=
    fun i ↦ (hcase i).choose_spec.choose
  have hp_path : ∀ i j hij, (p i j hij).IsPath := fun i ↦ (hcase i).choose_spec.choose_spec.1
  have hp_disj : ∀ i j₁ j₂ h₁ h₂, j₁ ≠ j₂ →
      ∀ z, z ∈ (p i j₁ h₁).support → z ∈ (p i j₂ h₂).support → z = c i :=
    fun i ↦ (hcase i).choose_spec.choose_spec.2
  let f : Fin 5 → V := fun i ↦ (c i).1
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    change (c i).1 = (c j).1 at hij
    by_contra hne; exact Set.disjoint_left.mp (hBdisj hne) (c i).2 (hij ▸ (c j).2)
  let lift : ∀ i : Fin 5, G.induce (B i) →g G := fun _ ↦ ⟨Subtype.val, fun h ↦ h⟩
  let P : ∀ ⦃i j : Fin 5⦄, (completeGraph (Fin 5)).Adj i j → G.Walk (f i) (f j) := fun i j hij ↦
    ((p i j hij).map (lift i)).append
      (.cons (hatt_adj i j hij) ((p j i hij.symm).map (lift j)).reverse)
  have hP_mem : ∀ {i j : Fin 5} (hij : i ≠ j) {z : V}, z ∈ (P hij).support →
      (∃ hz : z ∈ B i, ⟨z, hz⟩ ∈ (p i j hij).support) ∨
        (∃ hz : z ∈ B j, ⟨z, hz⟩ ∈ (p j i hij.symm).support) := by
    intro i j hij z hz
    dsimp only [P] at hz
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.mem_append,
      Walk.support_reverse, List.mem_reverse, Walk.support_map, Walk.support_map,
      List.mem_map, List.mem_map] at hz
    rcases hz with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact Or.inl ⟨t.2, ht⟩
    · exact Or.inr ⟨t.2, ht⟩
  refine ⟨f, IsTopologicalMinorModel.of_unsymmetrized hf_inj P ?_ ?_ ?_⟩
  · intro i j hij
    have hnd1 := ((hp_path i j hij).map (f := lift i) Subtype.val_injective).support_nodup
    have hnd2 :=
      (((hp_path j i hij.symm).map (f := lift j) Subtype.val_injective).reverse).support_nodup
    dsimp only [P]
    rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append]
    refine ⟨hnd1, hnd2, fun a ha b hb hab ↦ ?_⟩
    subst hab
    rw [Walk.support_map, List.mem_map] at ha
    rw [Walk.support_reverse, List.mem_reverse, Walk.support_map, List.mem_map] at hb
    rcases ha with ⟨ta, _, rfl⟩; rcases hb with ⟨tb, _, htb⟩
    change tb.1 = ta.1 at htb
    exact Set.disjoint_left.mp (hBdisj hij) ta.2 (htb ▸ tb.2)
  · intro i j hij w hw
    rcases hP_mem hij hw with ⟨hz, _⟩ | ⟨hz, _⟩
    · left; by_contra hne; exact Set.disjoint_left.mp (hBdisj hne) (c w).2 hz
    · right; by_contra hne; exact Set.disjoint_left.mp (hBdisj hne) (c w).2 hz
  · intro i₁ j₁ i₂ j₂ h₁ h₂ hne z hz₁ hz₂
    have hdisj_aux : ∀ {a b c' d : Fin 5} (hab : a ≠ b) (hcd : c' ≠ d),
        s(a, b) ≠ s(c', d) → (∃ hza : z ∈ B a, ⟨z, hza⟩ ∈ (p a b hab).support) →
        (∃ hzc : z ∈ B c', ⟨z, hzc⟩ ∈ (p c' d hcd).support) → z = f a ∧ z = f c' := by
      intro a b c' d hab hcd hne' ⟨hza, hpa⟩ ⟨hzc, hpc⟩
      obtain rfl : a = c' := by
        by_contra hne_ac; exact Set.disjoint_left.mp (hBdisj hne_ac) hza hzc
      have heq := hp_disj a b d hab hcd (fun h ↦ hne' (by rw [h])) ⟨z, hza⟩ hpa hpc
      exact ⟨congrArg Subtype.val heq, congrArg Subtype.val heq⟩
    rcases hP_mem h₁ hz₁ with h1a | h1b <;> rcases hP_mem h₂ hz₂ with h2a | h2b
    · obtain ⟨e1, e2⟩ := hdisj_aux h₁ h₂ hne h1a h2a; exact ⟨Or.inl e1, Or.inl e2⟩
    · obtain ⟨e1, e2⟩ := hdisj_aux h₁ h₂.symm (by rwa [Sym2.eq_swap (a := j₂)]) h1a h2b
      exact ⟨Or.inl e1, Or.inr e2⟩
    · obtain ⟨e1, e2⟩ := hdisj_aux h₁.symm h₂ (by rwa [Sym2.eq_swap (a := j₁)]) h1b h2a
      exact ⟨Or.inr e1, Or.inl e2⟩
    · obtain ⟨e1, e2⟩ := hdisj_aux h₁.symm h₂.symm
        (by rwa [Sym2.eq_swap (a := j₁), Sym2.eq_swap (a := j₂)]) h1b h2b
      exact ⟨Or.inr e1, Or.inr e2⟩

end TopToWagner

/-! ### 2. `2`-Connected Wagner-Planar Supergraphs and Full Planar Triangulations -/

section MaximalWagnerTriangulation

/-- Both `K₅` and `K₃,₃` remain connected after deleting any at most two vertices, and every vertex
has at least `3` distinct neighbors. -/
private lemma completeGraph_fin5_three_conn :
    (∀ S : Set (Fin 5), S.ncard ≤ 2 →
      ((completeGraph (Fin 5)).induce Sᶜ).Connected) ∧
    (∀ u : Fin 5, ∃ v₁ v₂ v₃ : Fin 5,
      v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      (completeGraph (Fin 5)).Adj u v₁ ∧ (completeGraph (Fin 5)).Adj u v₂ ∧
      (completeGraph (Fin 5)).Adj u v₃) := by
  constructor
  · intro S hS
    have hne : Sᶜ.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
      subst hemp
      simp at hS
    let _ : Nonempty (Sᶜ : Set (Fin 5)) := ⟨⟨hne.some, hne.some_mem⟩⟩
    refine Connected.mk fun x y ↦ ?_
    by_cases hxy : x = y
    · subst hxy; exact Reachable.refl _
    · exact Adj.reachable (fun h ↦ hxy (Subtype.ext h))
  · intro u
    fin_cases u
    · exact ⟨1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩

private lemma k33_three_conn :
    (∀ S : Set (Fin 3 ⊕ Fin 3), S.ncard ≤ 2 →
      ((completeBipartiteGraph (Fin 3) (Fin 3)).induce Sᶜ).Connected) ∧
    (∀ u : Fin 3 ⊕ Fin 3, ∃ v₁ v₂ v₃ : Fin 3 ⊕ Fin 3,
      v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v₁ ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v₂ ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v₃) := by
  classical
  constructor
  · intro S hS
    have hL : ∃ a : Fin 3, Sum.inl a ∈ Sᶜ := by
      by_contra h; push Not at h
      have hsub : Set.range (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3) ⊆ S := by
        rintro _ ⟨a, rfl⟩; exact by_contra (h a)
      have hle := Set.ncard_le_ncard hsub (Set.toFinite S)
      rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin] at hle
      omega
    have hR : ∃ b : Fin 3, Sum.inr b ∈ Sᶜ := by
      by_contra h; push Not at h
      have hsub : Set.range (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3) ⊆ S := by
        rintro _ ⟨b, rfl⟩; exact by_contra (h b)
      have hle := Set.ncard_le_ncard hsub (Set.toFinite S)
      rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin] at hle
      omega
    obtain ⟨a₀, ha₀⟩ := hL
    obtain ⟨b₀, hb₀⟩ := hR
    let _ : Nonempty (Sᶜ : Set (Fin 3 ⊕ Fin 3)) := ⟨⟨Sum.inl a₀, ha₀⟩⟩
    refine Connected.mk fun x y ↦ ?_
    have hto : ∀ z : (Sᶜ : Set (Fin 3 ⊕ Fin 3)),
        ((completeBipartiteGraph (Fin 3) (Fin 3)).induce Sᶜ).Reachable ⟨Sum.inl a₀, ha₀⟩ z := by
      rintro ⟨z, hz⟩
      rcases z with a | b
      · have h1 : ((completeBipartiteGraph (Fin 3) (Fin 3)).induce Sᶜ).Adj
            ⟨Sum.inl a₀, ha₀⟩ ⟨Sum.inr b₀, hb₀⟩ := Or.inl ⟨rfl, rfl⟩
        have h2 : ((completeBipartiteGraph (Fin 3) (Fin 3)).induce Sᶜ).Adj
            ⟨Sum.inr b₀, hb₀⟩ ⟨Sum.inl a, hz⟩ := Or.inr ⟨rfl, rfl⟩
        exact h1.reachable.trans h2.reachable
      · have h1 : ((completeBipartiteGraph (Fin 3) (Fin 3)).induce Sᶜ).Adj
            ⟨Sum.inl a₀, ha₀⟩ ⟨Sum.inr b, hz⟩ := Or.inl ⟨rfl, rfl⟩
        exact h1.reachable
    exact (hto x).symm.trans (hto y)
  · rintro (a | b)
    · exact ⟨Sum.inr 0, Sum.inr 1, Sum.inr 2, by decide, by decide, by decide,
        Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨Sum.inl 0, Sum.inl 1, Sum.inl 2, by decide, by decide, by decide,
        Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- Deleting a degree-`≤ 2` vertex whose neighbors (if `2`) are adjacent preserves excluding any
minimum-degree-`3` minor `M`. -/
private lemma not_isMinor_of_add_triangle_vertex {W V : Type*} {M : SimpleGraph W}
    (hdeg3 : ∀ u : W, ∃ v₁ v₂ v₃ : W, v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      M.Adj u v₁ ∧ M.Adj u v₂ ∧ M.Adj u v₃)
    {H : SimpleGraph V} {b c a : V} (hca : H.Adj c a)
    (hb_nbrs : ∀ x : V, H.Adj b x → x = c ∨ x = a)
    (hsub : ¬ IsMinor M (H.induce ({b}ᶜ : Set V))) :
    ¬ IsMinor M H := by
  classical
  rintro ⟨B, hB⟩
  -- No branch set `B w` can equal `{b}`, since `b` has at most `2` neighbors while `deg_M(w) ≥ 3`.
  have hne_sing : ∀ w : W, (B w \ {b}).Nonempty := by
    intro w
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    obtain ⟨v₁, v₂, v₃, h12, h13, h23, ha1, ha2, ha3⟩ := hdeg3 w
    obtain ⟨x₁, hx₁, y₁, hy₁, hadj₁⟩ := hB.exists_adj ha1
    obtain ⟨x₂, hx₂, y₂, hy₂, hadj₂⟩ := hB.exists_adj ha2
    obtain ⟨x₃, hx₃, y₃, hy₃, hadj₃⟩ := hB.exists_adj ha3
    have hx₁b : x₁ = b := hemp hx₁
    have hx₂b : x₂ = b := hemp hx₂
    have hx₃b : x₃ = b := hemp hx₃
    have hy₁_ca : y₁ = c ∨ y₁ = a := hb_nbrs y₁ (hx₁b ▸ hadj₁)
    have hy₂_ca : y₂ = c ∨ y₂ = a := hb_nbrs y₂ (hx₂b ▸ hadj₂)
    have hy₃_ca : y₃ = c ∨ y₃ = a := hb_nbrs y₃ (hx₃b ▸ hadj₃)
    rcases hy₁_ca with rfl | rfl <;> rcases hy₂_ca with rfl | rfl <;>
      rcases hy₃_ca with rfl | rfl
    all_goals first
      | exact Set.disjoint_left.mp (hB.disjoint h12) hy₁ hy₂
      | exact Set.disjoint_left.mp (hB.disjoint h13) hy₁ hy₃
      | exact Set.disjoint_left.mp (hB.disjoint h23) hy₂ hy₃
  -- Shortcut any walk inside `B w` avoiding `b` via the edge `c — a`.
  have hskip : ∀ {w : W} (n : ℕ) {x y : B w} (hx : x.1 ≠ b) (hy : y.1 ≠ b),
      ∀ (p : (H.induce (B w)).Walk x y), p.length ≤ n → p.IsPath →
        ((H.induce ({b}ᶜ : Set V)).induce
          {z : ({b}ᶜ : Set V) | z.1 ∈ B w}).Reachable
            ⟨⟨x.1, hx⟩, x.2⟩ ⟨⟨y.1, hy⟩, y.2⟩ := by
    intro w n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x y hx hy p hlen hp
      cases p with
      | nil => exact Reachable.refl _
      | @cons _ z _ hxz rest =>
        by_cases hzb : z.1 = b
        · cases rest with
          | nil => exact (hy hzb).elim
          | @cons _ z' _ hzz' rest' =>
            have hnd := hp.support_nodup
            rw [Walk.support_cons, Walk.support_cons] at hnd
            have hxz'_ne : x ≠ z' := fun h ↦ by
              have := (List.nodup_cons.mp hnd).1
              rw [h] at this
              exact this (List.mem_cons_of_mem _ rest'.start_mem_support)
            have hxb_adj : H.Adj b x.1 := hzb ▸ hxz.symm
            have hz'b_adj : H.Adj b z'.1 := hzb ▸ hzz'
            have hxz'_ca : H.Adj x.1 z'.1 := by
              rcases hb_nbrs x.1 hxb_adj with h1 | h1 <;>
                rcases hb_nbrs z'.1 hz'b_adj with h2 | h2
              · exact (hxz'_ne (Subtype.ext (h1.trans h2.symm))).elim
              · rw [h1, h2]; exact hca
              · rw [h1, h2]; exact hca.symm
              · exact (hxz'_ne (Subtype.ext (h1.trans h2.symm))).elim
            have hz'b : z'.1 ≠ b := fun h ↦ (H.ne_of_adj hz'b_adj) h.symm
            have hrest'_path : rest'.IsPath :=
              ((Walk.cons_isPath_iff _ _).mp ((Walk.cons_isPath_iff _ _).mp hp).1).1
            have hstep : ((H.induce ({b}ᶜ : Set V)).induce
                {u : ({b}ᶜ : Set V) | u.1 ∈ B w}).Adj
                ⟨⟨x.1, hx⟩, x.2⟩ ⟨⟨z'.1, hz'b⟩, z'.2⟩ := hxz'_ca
            exact hstep.reachable.trans
              (ih rest'.length (by simp only [Walk.length_cons] at hlen; omega)
                hz'b hy rest' le_rfl hrest'_path)
        · have hstep : ((H.induce ({b}ᶜ : Set V)).induce
              {u : ({b}ᶜ : Set V) | u.1 ∈ B w}).Adj
              ⟨⟨x.1, hx⟩, x.2⟩ ⟨⟨z.1, hzb⟩, z.2⟩ := hxz
          exact hstep.reachable.trans
            (ih rest.length (by simp only [Walk.length_cons] at hlen; omega)
              hzb hy rest le_rfl ((Walk.cons_isPath_iff _ _).mp hp).1)
  let B' : W → Set ({b}ᶜ : Set V) := fun w ↦ {z : ({b}ᶜ : Set V) | z.1 ∈ B w}
  apply hsub
  refine ⟨B', (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro w
    obtain ⟨x, hxB, hxb⟩ := hne_sing w
    exact ⟨⟨x, hxb⟩, hxB⟩
  · intro w
    obtain ⟨x₀, hx₀B, hx₀b⟩ := hne_sing w
    let _ : Nonempty (B' w) := ⟨⟨⟨x₀, hx₀b⟩, hx₀B⟩⟩
    refine Connected.mk fun x y ↦ ?_
    obtain ⟨p⟩ := hB.connected w ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩
    exact hskip p.toPath.1.length (x := ⟨x.1.1, x.2⟩) (y := ⟨y.1.1, y.2⟩)
      (fun h ↦ x.1.2 h) (fun h ↦ y.1.2 h) p.toPath.1 le_rfl p.toPath.2
  · intro u v huv
    rw [Set.disjoint_left]
    intro z hzu hzv
    exact Set.disjoint_left.mp (hB.disjoint huv) hzu hzv
  · intro u v huv
    obtain ⟨x, hx, y, hy, hadj⟩ := hB.exists_adj huv
    by_cases hxb : x = b
    · subst x
      have hyb : y ≠ b := (H.ne_of_adj hadj).symm
      obtain ⟨z₀, hz₀, hz₀b⟩ := hne_sing u
      obtain ⟨p⟩ := hB.connected u ⟨b, hx⟩ ⟨z₀, hz₀⟩
      cases hp : p.toPath.1 with
      | nil => exact (hz₀b rfl).elim
      | @cons _ z _ hbz _ =>
        have hzb : z.1 ≠ b := (H.ne_of_adj hbz).symm
        have hzy : H.Adj z.1 y := by
          rcases hb_nbrs z.1 hbz with h1 | h1 <;> rcases hb_nbrs y hadj with h2 | h2
          · exact (Set.disjoint_left.mp (hB.disjoint (M.ne_of_adj huv)) z.2
              (h1.trans h2.symm ▸ hy)).elim
          · rw [h1, h2]; exact hca
          · rw [h1, h2]; exact hca.symm
          · exact (Set.disjoint_left.mp (hB.disjoint (M.ne_of_adj huv)) z.2
              (h1.trans h2.symm ▸ hy)).elim
        exact ⟨⟨z.1, hzb⟩, z.2, ⟨y, hyb⟩, hy, hzy⟩
    · by_cases hyb : y = b
      · subst y
        obtain ⟨z₀, hz₀, hz₀b⟩ := hne_sing v
        obtain ⟨p⟩ := hB.connected v ⟨b, hy⟩ ⟨z₀, hz₀⟩
        cases hp : p.toPath.1 with
        | nil => exact (hz₀b rfl).elim
        | @cons _ z _ hbz _ =>
          have hzb : z.1 ≠ b := (H.ne_of_adj hbz).symm
          have hxz : H.Adj x z.1 := by
            rcases hb_nbrs x hadj.symm with h1 | h1 <;> rcases hb_nbrs z.1 hbz with h2 | h2
            · exact (Set.disjoint_left.mp (hB.disjoint (M.ne_of_adj huv)) hx
                (h1.trans h2.symm ▸ z.2)).elim
            · rw [h1, h2]; exact hca
            · rw [h1, h2]; exact hca.symm
            · exact (Set.disjoint_left.mp (hB.disjoint (M.ne_of_adj huv)) hx
                (h1.trans h2.symm ▸ z.2)).elim
          exact ⟨⟨x, hxb⟩, hx, ⟨z.1, hzb⟩, z.2, hxz⟩
      · exact ⟨⟨x, hxb⟩, hx, ⟨y, hyb⟩, hy, hadj⟩

/-- A `2`-clique-sum along an edge `(p, q)` preserves excluding any `3`-connected minor `M`. -/
private lemma not_isMinor_of_twoCliqueSum {W V : Type*} {M : SimpleGraph W}
    (hM3 : ∀ S : Set W, S.ncard ≤ 2 → (M.induce Sᶜ).Connected)
    {H : SimpleGraph V} {V₁ V₂ : Set V} {p q : V}
    (hcov : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {p, q})
    (hpq : H.Adj p q)
    (hedges : ∀ ⦃x y : V⦄, H.Adj x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂))
    (h1 : ¬ IsMinor M (H.induce V₁)) (h2 : ¬ IsMinor M (H.induce V₂)) :
    ¬ IsMinor M H := by
  classical
  rintro ⟨B, hB⟩
  have hp1 : p ∈ V₁ := (hinter ▸ Set.mem_insert p {q} : p ∈ V₁ ∩ V₂).1
  have hq1 : q ∈ V₁ := (hinter ▸ Set.mem_insert_of_mem p rfl : q ∈ V₁ ∩ V₂).1
  have hp2 : p ∈ V₂ := (hinter ▸ Set.mem_insert p {q} : p ∈ V₁ ∩ V₂).2
  have hq2 : q ∈ V₂ := (hinter ▸ Set.mem_insert_of_mem p rfl : q ∈ V₁ ∩ V₂).2
  -- Helper: a walk in `H` from `V₁ \ {p, q}` to `V₂ \ {p, q}` must hit `{p, q}`.
  have hwalk_hit : ∀ {x y : V} (γ : H.Walk x y), x ∈ V₁ \ {p, q} → y ∈ V₂ \ {p, q} →
      ∃ z ∈ γ.support, z = p ∨ z = q := by
    intro x y γ
    induction γ with
    | @nil x =>
      intro hx hy
      have : x ∈ V₁ ∩ V₂ := ⟨hx.1, hy.1⟩
      rw [hinter] at this
      exact (hx.2 this).elim
    | @cons x z y hxz rest ih =>
      intro hx hy
      by_cases hzpq : z = p ∨ z = q
      · exact ⟨z, List.mem_cons_of_mem _ rest.start_mem_support, hzpq⟩
      · have hz1 : z ∈ V₁ \ {p, q} := by
          refine ⟨?_, fun hz ↦ hzpq hz⟩
          rcases hedges hxz with ⟨_, hzV1⟩ | ⟨hxV2, _⟩
          · exact hzV1
          · exact (hx.2 (hinter ▸ ⟨hx.1, hxV2⟩)).elim
        obtain ⟨u, hu, hupq⟩ := ih hz1 hy
        exact ⟨u, List.mem_cons_of_mem _ hu, hupq⟩
  -- Cannot have branch sets strictly on BOTH sides `V₁ \ {p, q}` and `V₂ \ {p, q}`.
  have hnot_both : ¬ ((∃ u : W, B u ⊆ V₁ \ {p, q}) ∧ (∃ v : W, B v ⊆ V₂ \ {p, q})) := by
    rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    let S : Set W := {w : W | p ∈ B w ∨ q ∈ B w}
    have hS_le : S.ncard ≤ 2 := by
      have hsub : S ⊆ {w : W | p ∈ B w} ∪ {w : W | q ∈ B w} := fun w hw ↦ hw
      have hsub_p : Set.Subsingleton ({w : W | p ∈ B w} : Set W) := fun a ha b hb ↦ by
        by_contra hne; exact Set.disjoint_left.mp (hB.disjoint hne) ha hb
      have hsub_q : Set.Subsingleton ({w : W | q ∈ B w} : Set W) := fun a ha b hb ↦ by
        by_contra hne; exact Set.disjoint_left.mp (hB.disjoint hne) ha hb
      have hfin_p : ({w : W | p ∈ B w} : Set W).Finite := hsub_p.finite
      have hfin_q : ({w : W | q ∈ B w} : Set W).Finite := hsub_q.finite
      have hcard_le1 : ∀ {S₀ : Set W}, S₀.Subsingleton → S₀.ncard ≤ 1 := by
        intro S₀ hS₀
        by_cases hne : S₀.Nonempty
        · obtain ⟨w₀, hw₀⟩ := hne
          have hEq : S₀ = {w₀} :=
            Set.Subset.antisymm (fun x hx ↦ hS₀ hx hw₀) (Set.singleton_subset_iff.mpr hw₀)
          rw [hEq, Set.ncard_singleton]
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
          exact Nat.zero_le 1
      calc S.ncard ≤ ({w : W | p ∈ B w} ∪ {w : W | q ∈ B w}).ncard :=
            Set.ncard_le_ncard hsub (hfin_p.union hfin_q)
        _ ≤ ({w : W | p ∈ B w}).ncard + ({w : W | q ∈ B w}).ncard := Set.ncard_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add (hcard_le1 hsub_p) (hcard_le1 hsub_q)
    have huS : u ∈ Sᶜ := fun h ↦ by
      rcases h with hp_u | hq_u
      · exact (hu hp_u).2 (Set.mem_insert p {q})
      · exact (hu hq_u).2 (Set.mem_insert_of_mem p rfl)
    have hvS : v ∈ Sᶜ := fun h ↦ by
      rcases h with hp_v | hq_v
      · exact (hv hp_v).2 (Set.mem_insert p {q})
      · exact (hv hq_v).2 (Set.mem_insert_of_mem p rfl)
    obtain ⟨γ_M⟩ := hM3 S hS_le ⟨u, huS⟩ ⟨v, hvS⟩
    have hlift : ∀ {a b : (Sᶜ : Set W)} (wM : (M.induce Sᶜ).Walk a b),
        ∀ x ∈ B a.1, ∀ y ∈ B b.1,
          ∃ γ : H.Walk x y, ∀ z ∈ γ.support, z ≠ p ∧ z ≠ q := by
      intro a b wM
      induction wM with
      | @nil a =>
        intro x hx y hy
        obtain ⟨pw⟩ := hB.connected a.1 ⟨x, hx⟩ ⟨y, hy⟩
        refine ⟨pw.map ⟨Subtype.val, fun h ↦ h⟩, fun z hz ↦ ?_⟩
        rw [Walk.support_map, List.mem_map] at hz
        obtain ⟨t, _, rfl⟩ := hz
        exact ⟨fun h ↦ a.2 (Or.inl (h ▸ t.2)), fun h ↦ a.2 (Or.inr (h ▸ t.2))⟩
      | @cons a c b hac rest ih =>
        intro x hx y hy
        obtain ⟨x', hx', z', hz', hadj⟩ := hB.exists_adj hac
        obtain ⟨pw⟩ := hB.connected a.1 ⟨x, hx⟩ ⟨x', hx'⟩
        obtain ⟨γ_rest, hγ_rest⟩ := ih z' hz' y hy
        refine ⟨(pw.map ⟨Subtype.val, fun h ↦ h⟩).append (.cons hadj γ_rest), fun z hz ↦ ?_⟩
        rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.mem_append] at hz
        rcases hz with h1 | h2
        · rw [Walk.support_map, List.mem_map] at h1
          obtain ⟨t, _, rfl⟩ := h1
          exact ⟨fun h ↦ a.2 (Or.inl (h ▸ t.2)), fun h ↦ a.2 (Or.inr (h ▸ t.2))⟩
        · exact hγ_rest z h2
    obtain ⟨x₀, hx₀⟩ := hB.nonempty u
    obtain ⟨y₀, hy₀⟩ := hB.nonempty v
    obtain ⟨γ, hγ⟩ := hlift γ_M x₀ hx₀ y₀ hy₀
    obtain ⟨z, hz, hzpq⟩ := hwalk_hit γ (hu hx₀) (hv hy₀)
    rcases hzpq with hzp | hzq
    · exact (hγ z hz).1 hzp
    · exact (hγ z hz).2 hzq
  -- Helper: retract a minor model onto side `U₁` when no branch set is contained in `U₂ \ {p, q}`.
  have hretract : ∀ (U₁ U₂ : Set V), U₁ ∪ U₂ = Set.univ → U₁ ∩ U₂ = {p, q} →
      (∀ ⦃x y : V⦄, H.Adj x y → (x ∈ U₁ ∧ y ∈ U₁) ∨ (x ∈ U₂ ∧ y ∈ U₂)) →
      (∀ w : W, ¬ B w ⊆ U₂ \ {p, q}) → IsMinor M (H.induce U₁) := by
    intro U₁ U₂ hUcov hUinter hUedges hnoU₂
    have hmem_pq : ∀ {z : V}, z ∈ U₁ → z ∈ U₂ → z = p ∨ z = q := fun {z} h1 h2 ↦ by
      have hz : z ∈ ({p, q} : Set V) := hUinter ▸ ⟨h1, h2⟩
      simpa using hz
    have hmeet : ∀ w : W, (B w ∩ U₁).Nonempty := by
      intro w
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      apply hnoU₂ w
      intro x hx
      have hxnot1 : x ∉ U₁ := fun hx1 ↦ by
        have : x ∈ B w ∩ U₁ := ⟨hx, hx1⟩; rw [hemp] at this; exact this
      have hx2 : x ∈ U₂ := (hUcov ▸ Set.mem_univ x : x ∈ U₁ ∪ U₂).resolve_left hxnot1
      refine ⟨hx2, fun hxpq ↦ hxnot1 ?_⟩
      have hpU1 : p ∈ U₁ := (hUinter ▸ Set.mem_insert p {q} : p ∈ U₁ ∩ U₂).1
      have hqU1 : q ∈ U₁ := (hUinter ▸ Set.mem_insert_of_mem p rfl : q ∈ U₁ ∩ U₂).1
      rcases hxpq with rfl | rfl <;> assumption
    let B' : W → Set U₁ := fun w ↦ {z : U₁ | z.1 ∈ B w}
    have hwalk_retract : ∀ {w : W} (n : ℕ) {x y : B w} (hx1 : x.1 ∈ U₁) (hy1 : y.1 ∈ U₁),
        ∀ (γ : (H.induce (B w)).Walk x y), γ.length ≤ n →
          ((H.induce U₁).induce (B' w)).Reachable
            ⟨⟨x.1, hx1⟩, x.2⟩ ⟨⟨y.1, hy1⟩, y.2⟩ := by
      intro w n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro x y hx1 hy1 γ hlen
        cases γ with
        | nil => exact Reachable.refl _
        | @cons _ z _ hxz rest =>
          by_cases hz1 : z.1 ∈ U₁
          · have hstep : ((H.induce U₁).induce (B' w)).Adj
                ⟨⟨x.1, hx1⟩, x.2⟩ ⟨⟨z.1, hz1⟩, z.2⟩ := hxz
            exact hstep.reachable.trans
              (ih rest.length (by simp only [Walk.length_cons] at hlen; omega) hz1 hy1 rest le_rfl)
          · have hx2 : x.1 ∈ U₂ := by
              rcases hUedges hxz with ⟨_, h⟩ | ⟨h, _⟩
              · exact (hz1 h).elim
              · exact h
            have hxpq : x.1 = p ∨ x.1 = q := hmem_pq hx1 hx2
            have hrest_hit : ∀ {a b : B w} (q : (H.induce (B w)).Walk a b),
                a.1 ∉ U₁ → b.1 ∈ U₁ →
                ∃ u : B w, u ∈ q.support ∧ u.1 ∈ U₁ ∧ u.1 ∈ U₂ := by
              intro a b q
              induction q with
              | nil => intro ha hb; exact (ha hb).elim
              | @cons a c b hac r ihq =>
                intro ha hb
                by_cases hc1 : c.1 ∈ U₁
                · refine ⟨c, List.mem_cons_of_mem _ r.start_mem_support, hc1, ?_⟩
                  rcases hUedges hac with ⟨h, _⟩ | ⟨_, h⟩
                  · exact (ha h).elim
                  · exact h
                · obtain ⟨u, hu, hu1, hu2⟩ := ihq hc1 hb
                  exact ⟨u, List.mem_cons_of_mem _ hu, hu1, hu2⟩
            obtain ⟨u, hu_in_rest, hu1, hu2⟩ := hrest_hit rest hz1 hy1
            have hupq : u.1 = p ∨ u.1 = q := hmem_pq hu1 hu2
            have hxu_reach : ((H.induce U₁).induce (B' w)).Reachable
                ⟨⟨x.1, hx1⟩, x.2⟩ ⟨⟨u.1, hu1⟩, u.2⟩ := by
              rcases hxpq with hxp | hxq <;> rcases hupq with hup | huq
              · have heq : (⟨⟨x.1, hx1⟩, x.2⟩ : B' w) = ⟨⟨u.1, hu1⟩, u.2⟩ :=
                  Subtype.ext (Subtype.ext (hxp.trans hup.symm))
                rw [heq]
              · exact (show ((H.induce U₁).induce (B' w)).Adj _ _ from by
                  change H.Adj x.1 u.1; rw [hxp, huq]; exact hpq).reachable
              · exact (show ((H.induce U₁).induce (B' w)).Adj _ _ from by
                  change H.Adj x.1 u.1; rw [hxq, hup]; exact hpq.symm).reachable
              · have heq : (⟨⟨x.1, hx1⟩, x.2⟩ : B' w) = ⟨⟨u.1, hu1⟩, u.2⟩ :=
                  Subtype.ext (Subtype.ext (hxq.trans huq.symm))
                rw [heq]
            have hdrop_le : (rest.dropUntil u hu_in_rest).length ≤ rest.length := by
              have h := congrArg Walk.length (Walk.take_spec rest hu_in_rest)
              rw [Walk.length_append] at h
              omega
            exact hxu_reach.trans
              (ih (rest.dropUntil u hu_in_rest).length
                (by simp only [Walk.length_cons] at hlen; omega)
                hu1 hy1 (rest.dropUntil u hu_in_rest) le_rfl)
    refine ⟨B', (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · intro w
      obtain ⟨x, hxB, hx1⟩ := hmeet w
      exact ⟨⟨x, hx1⟩, hxB⟩
    · intro w
      obtain ⟨x₀, hx₀B, hx₀1⟩ := hmeet w
      let _ : Nonempty (B' w) := ⟨⟨⟨x₀, hx₀1⟩, hx₀B⟩⟩
      refine Connected.mk fun x y ↦ ?_
      obtain ⟨γ⟩ := hB.connected w ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩
      exact hwalk_retract γ.length x.1.2 y.1.2 γ le_rfl
    · intro u v huv
      rw [Set.disjoint_left]
      intro z hzu hzv
      exact Set.disjoint_left.mp (hB.disjoint huv) hzu hzv
    · intro u v huv
      obtain ⟨x, hx, y, hy, hadj⟩ := hB.exists_adj huv
      by_cases hx1 : x ∈ U₁
      · by_cases hy1 : y ∈ U₁
        · exact ⟨⟨x, hx1⟩, hx, ⟨y, hy1⟩, hy, hadj⟩
        · have hx2 : x ∈ U₂ := by
            rcases hUedges hadj with ⟨_, h⟩ | ⟨h, _⟩
            · exact (hy1 h).elim
            · exact h
          have hxpq : x = p ∨ x = q := hmem_pq hx1 hx2
          obtain ⟨y₀, hy₀B, hy₀1⟩ := hmeet v
          obtain ⟨γ⟩ := hB.connected v ⟨y, hy⟩ ⟨y₀, hy₀B⟩
          have hhit : ∀ {a b : B v} (q' : (H.induce (B v)).Walk a b),
              a.1 ∉ U₁ → b.1 ∈ U₁ → ∃ t : B v, t.1 ∈ U₁ ∧ t.1 ∈ U₂ := by
            intro a b q'
            induction q' with
            | nil => intro ha hb; exact (ha hb).elim
            | @cons a c b hac r ihq =>
              intro ha hb
              by_cases hc1 : c.1 ∈ U₁
              · refine ⟨c, hc1, ?_⟩
                rcases hUedges hac with ⟨h, _⟩ | ⟨_, h⟩
                · exact (ha h).elim
                · exact h
              · exact ihq hc1 hb
          obtain ⟨t, ht1, ht2⟩ := hhit γ hy1 hy₀1
          have htpq : t.1 = p ∨ t.1 = q := hmem_pq ht1 ht2
          have hxt_ne : x ≠ t.1 := fun h ↦
            Set.disjoint_left.mp (hB.disjoint (M.ne_of_adj huv)) hx (h ▸ t.2)
          have hxt_adj : H.Adj x t.1 := by
            rcases hxpq with rfl | rfl <;> rcases htpq with ht | ht
            · exact (hxt_ne ht.symm).elim
            · rw [ht]; exact hpq
            · rw [ht]; exact hpq.symm
            · exact (hxt_ne ht.symm).elim
          exact ⟨⟨x, hx1⟩, hx, ⟨t.1, ht1⟩, t.2, hxt_adj⟩
      · obtain ⟨x₀, hx₀B, hx₀1⟩ := hmeet u
        obtain ⟨γu⟩ := hB.connected u ⟨x, hx⟩ ⟨x₀, hx₀B⟩
        have hhit_u : ∀ {a b : B u} (q' : (H.induce (B u)).Walk a b),
            a.1 ∉ U₁ → b.1 ∈ U₁ → ∃ s : B u, s.1 ∈ U₁ ∧ s.1 ∈ U₂ := by
          intro a b q'
          induction q' with
          | nil => intro ha hb; exact (ha hb).elim
          | @cons a c b hac r ihq =>
            intro ha hb
            by_cases hc1 : c.1 ∈ U₁
            · refine ⟨c, hc1, ?_⟩
              rcases hUedges hac with ⟨h, _⟩ | ⟨_, h⟩
              · exact (ha h).elim
              · exact h
            · exact ihq hc1 hb
        obtain ⟨s, hs1, hs2⟩ := hhit_u γu hx1 hx₀1
        have hspq : s.1 = p ∨ s.1 = q := hmem_pq hs1 hs2
        have hhit_v : ∃ t : B v, t.1 ∈ U₁ ∧ (t.1 = p ∨ t.1 = q) := by
          by_cases hy1 : y ∈ U₁
          · have hy2 : y ∈ U₂ := by
              rcases hUedges hadj with ⟨h, _⟩ | ⟨_, h⟩
              · exact (hx1 h).elim
              · exact h
            exact ⟨⟨y, hy⟩, hy1, hmem_pq hy1 hy2⟩
          · obtain ⟨y₀, hy₀B, hy₀1⟩ := hmeet v
            obtain ⟨γv⟩ := hB.connected v ⟨y, hy⟩ ⟨y₀, hy₀B⟩
            have hhv : ∀ {a b : B v} (q' : (H.induce (B v)).Walk a b),
                a.1 ∉ U₁ → b.1 ∈ U₁ → ∃ t : B v, t.1 ∈ U₁ ∧ t.1 ∈ U₂ := by
              intro a b q'
              induction q' with
              | nil => intro ha hb; exact (ha hb).elim
              | @cons a c b hac r ihq =>
                intro ha hb
                by_cases hc1 : c.1 ∈ U₁
                · refine ⟨c, hc1, ?_⟩
                  rcases hUedges hac with ⟨h, _⟩ | ⟨_, h⟩
                  · exact (ha h).elim
                  · exact h
                · exact ihq hc1 hb
            obtain ⟨t, ht1, ht2⟩ := hhv γv hy1 hy₀1
            exact ⟨t, ht1, hmem_pq ht1 ht2⟩
        obtain ⟨t, ht1, htpq⟩ := hhit_v
        have hst_ne : s.1 ≠ t.1 := fun h ↦
          Set.disjoint_left.mp (hB.disjoint (M.ne_of_adj huv)) s.2 (h ▸ t.2)
        have hst_adj : H.Adj s.1 t.1 := by
          rcases hspq with hs | hs <;> rcases htpq with ht | ht
          · exact (hst_ne (hs.trans ht.symm)).elim
          · rw [hs, ht]; exact hpq
          · rw [hs, ht]; exact hpq.symm
          · exact (hst_ne (hs.trans ht.symm)).elim
        exact ⟨⟨s.1, hs1⟩, s.2, ⟨t.1, ht1⟩, t.2, hst_adj⟩
  by_cases hA : ∃ u : W, B u ⊆ V₁ \ {p, q}
  · have hno2 : ∀ v : W, ¬ B v ⊆ V₂ \ {p, q} := fun v hv ↦ hnot_both ⟨hA, ⟨v, hv⟩⟩
    exact h1 (hretract V₁ V₂ hcov hinter hedges hno2)
  · push Not at hA
    exact h2 (hretract V₂ V₁ (Set.union_comm V₁ V₂ ▸ hcov) (Set.inter_comm V₁ V₂ ▸ hinter)
      (fun _ _ h ↦ (hedges h).symm) hA)

/-- Adding a bridge `(a, b)` between two disconnected parts `A, B` preserves excluding any
`3`-connected minor `M`. -/
private lemma not_isMinor_of_add_bridge {W V : Type*} {M : SimpleGraph W}
    (hM3 : ∀ S : Set W, S.ncard ≤ 2 → (M.induce Sᶜ).Connected)
    (hdeg3 : ∀ u : W, ∃ v₁ v₂ v₃ : W, v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      M.Adj u v₁ ∧ M.Adj u v₂ ∧ M.Adj u v₃)
    {H : SimpleGraph V} {A B : Set V} (hAB_disj : Disjoint A B) (hAB_cov : A ∪ B = Set.univ)
    (hno_edge : ∀ ⦃x y : V⦄, x ∈ A → y ∈ B → ¬ H.Adj x y)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    (hnotM : ¬ IsMinor M H) :
    ¬ IsMinor M (H ⊔ SimpleGraph.fromEdgeSet {s(a, b)}) := by
  classical
  let H' := H ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
  have hab_ne : a ≠ b := fun h ↦ Set.disjoint_left.mp hAB_disj ha (h ▸ hb)
  have hab' : H'.Adj a b := Or.inr ⟨Set.mem_singleton _, hab_ne⟩
  have hdeg1 : ∀ (U : Set V) (u₀ v₀ : V) (hv₀ : v₀ ∈ U)
      (hsub : ∀ ⦃x y : U⦄, (H'.induce (insert u₀ U)).Adj ⟨x.1, Set.mem_insert_of_mem u₀ x.2⟩
        ⟨y.1, Set.mem_insert_of_mem u₀ y.2⟩ → H.Adj x.1 y.1)
      (hnbr : ∀ x : (insert u₀ U : Set V),
        (H'.induce (insert u₀ U)).Adj ⟨u₀, Set.mem_insert u₀ U⟩ x →
        x = ⟨v₀, Set.mem_insert_of_mem u₀ hv₀⟩),
      ¬ IsMinor M (H'.induce (insert u₀ U)) := by
    intro U u₀ v₀ hv₀ hsub hnbr
    let b₀ : (insert u₀ U : Set V) := ⟨u₀, Set.mem_insert u₀ U⟩
    have hnot_sub : ¬ IsMinor M ((H'.induce (insert u₀ U)).induce ({b₀}ᶜ)) := by
      intro hm
      apply hnotM
      have hinj : Function.Injective (fun x : ({b₀}ᶜ : Set (insert u₀ U : Set V)) ↦ x.1.1) :=
        fun x y h ↦ Subtype.ext (Subtype.ext h)
      refine hm.trans (IsMinor.of_injective_of_adj hinj fun x y hxy ↦ ?_)
      have hxU : x.1.1 ∈ U := x.1.2.resolve_left (fun h ↦ x.2 (Subtype.ext h))
      have hyU : y.1.1 ∈ U := y.1.2.resolve_left (fun h ↦ y.2 (Subtype.ext h))
      exact hsub (x := ⟨x.1.1, hxU⟩) (y := ⟨y.1.1, hyU⟩) hxy
    rintro ⟨BM, hBM⟩
    have hne_sing : ∀ w : W, (BM w \ {b₀}).Nonempty := by
      intro w
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      obtain ⟨v₁, v₂, _, h12, _, _, ha1, ha2, _⟩ := hdeg3 w
      obtain ⟨x₁, hx₁, y₁, hy₁, hadj₁⟩ := hBM.exists_adj ha1
      obtain ⟨x₂, hx₂, y₂, hy₂, hadj₂⟩ := hBM.exists_adj ha2
      have hx1_eq : x₁ = ⟨u₀, Set.mem_insert u₀ U⟩ := hemp hx₁
      have hx2_eq : x₂ = ⟨u₀, Set.mem_insert u₀ U⟩ := hemp hx₂
      rw [hx1_eq] at hadj₁
      rw [hx2_eq] at hadj₂
      have h1a := hnbr y₁ hadj₁
      have h2a := hnbr y₂ hadj₂
      exact Set.disjoint_left.mp (hBM.disjoint h12) hy₁ (h2a.trans h1a.symm ▸ hy₂)
    let B' : W → Set ({b₀}ᶜ : Set (insert u₀ U : Set V)) := fun w ↦ {z | z.1 ∈ BM w}
    apply hnot_sub
    refine ⟨B', (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · intro w; obtain ⟨x, hxB, hxb⟩ := hne_sing w; exact ⟨⟨x, hxb⟩, hxB⟩
    · intro w
      obtain ⟨x₀, hx₀B, hx₀b⟩ := hne_sing w
      let _ : Nonempty (B' w) := ⟨⟨⟨x₀, hx₀b⟩, hx₀B⟩⟩
      refine Connected.mk fun x y ↦ ?_
      obtain ⟨p⟩ := hBM.connected w ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩
      have hno_b : ∀ {u v : BM w} (q : ((H'.induce (insert u₀ U)).induce (BM w)).Walk u v),
          q.IsPath → u.1 ≠ b₀ → v.1 ≠ b₀ → ∀ z ∈ q.support, z.1 ≠ b₀ := by
        intro u v q hq hu hv
        induction q with
        | nil => intro z hz; rw [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu
        | @cons u c v huc r ihq =>
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hzr
          · exact hu
          · have hc : c.1 ≠ b₀ := by
              intro hcb
              cases r with
              | nil => exact hv hcb
              | @cons _ d _ hcd r' =>
                have hnd := hq.support_nodup
                rw [Walk.support_cons, Walk.support_cons] at hnd
                have hud : u ≠ d := fun h ↦ by
                  have := (List.nodup_cons.mp hnd).1
                  rw [h] at this
                  exact this (List.mem_cons_of_mem _ r'.start_mem_support)
                have hc_eq : c.1 = ⟨u₀, Set.mem_insert u₀ U⟩ := hcb
                have hcu : (H'.induce (insert u₀ U)).Adj ⟨u₀, Set.mem_insert u₀ U⟩ u.1 := by
                  rw [← hc_eq]; exact huc.symm
                have hcd' : (H'.induce (insert u₀ U)).Adj ⟨u₀, Set.mem_insert u₀ U⟩ d.1 := by
                  rw [← hc_eq]; exact hcd
                exact hud (Subtype.ext ((hnbr u.1 hcu).trans (hnbr d.1 hcd').symm))
            exact ihq ((Walk.cons_isPath_iff _ _).mp hq).1 hc hv z hzr
      have hnb := hno_b p.toPath.1 p.toPath.2 (fun h ↦ x.1.2 h) (fun h ↦ y.1.2 h)
      have hmap : ∀ {u v : BM w} (q : ((H'.induce (insert u₀ U)).induce (BM w)).Walk u v),
          (∀ z ∈ q.support, z.1 ≠ b₀) → (hu : u.1 ≠ b₀) → (hv : v.1 ≠ b₀) →
          (((H'.induce (insert u₀ U)).induce ({b₀}ᶜ)).induce (B' w)).Reachable
            ⟨⟨u.1, hu⟩, u.2⟩ ⟨⟨v.1, hv⟩, v.2⟩ := by
        intro u v q
        induction q with
        | nil => intro _ _ _; exact Reachable.refl _
        | @cons u c v huc r ihq =>
          intro hq hu hv
          have hc : c.1 ≠ b₀ := hq c (List.mem_cons_of_mem _ r.start_mem_support)
          have hstep : (((H'.induce (insert u₀ U)).induce ({b₀}ᶜ)).induce (B' w)).Adj
              ⟨⟨u.1, hu⟩, u.2⟩ ⟨⟨c.1, hc⟩, c.2⟩ := huc
          exact hstep.reachable.trans (ihq (fun z hz ↦ hq z (List.mem_cons_of_mem _ hz)) hc hv)
      exact hmap p.toPath.1 hnb (fun h ↦ x.1.2 h) (fun h ↦ y.1.2 h)
    · intro u v huv
      rw [Set.disjoint_left]; intro z hzu hzv
      exact Set.disjoint_left.mp (hBM.disjoint huv) hzu hzv
    · intro u v huv
      obtain ⟨x, hx, y, hy, hadj⟩ := hBM.exists_adj huv
      have hxb : x ≠ b₀ := by
        intro h; subst x
        have hy_a := hnbr y hadj
        obtain ⟨z₀, hz₀B, hz₀b⟩ := hne_sing u
        obtain ⟨p⟩ := hBM.connected u ⟨b₀, hx⟩ ⟨z₀, hz₀B⟩
        cases hp : p.toPath.1 with
        | nil => exact hz₀b rfl
        | @cons _ z _ hbz _ =>
          exact Set.disjoint_left.mp (hBM.disjoint (M.ne_of_adj huv)) z.2
            ((hnbr z.1 hbz).trans hy_a.symm ▸ hy)
      have hyb : y ≠ b₀ := by
        intro h; subst y
        have hx_a := hnbr x hadj.symm
        obtain ⟨z₀, hz₀B, hz₀b⟩ := hne_sing v
        obtain ⟨p⟩ := hBM.connected v ⟨b₀, hy⟩ ⟨z₀, hz₀B⟩
        cases hp : p.toPath.1 with
        | nil => exact hz₀b rfl
        | @cons _ z _ hbz _ =>
          exact Set.disjoint_left.mp (hBM.disjoint (M.ne_of_adj huv)) hx
            (hx_a.trans (hnbr z.1 hbz).symm ▸ z.2)
      exact ⟨⟨x, hxb⟩, hx, ⟨y, hyb⟩, hy, hadj⟩
  have hV₁_not : ¬ IsMinor M (H'.induce (insert b A)) := by
    refine hdeg1 A b a ha ?_ ?_
    · intro x y hxy
      simp only [H', induce_adj, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff,
        Sym2.eq_iff] at hxy
      rcases hxy with hH | ⟨⟨_, h2⟩ | ⟨h1, _⟩, _⟩
      · exact hH
      · exact (Set.disjoint_left.mp hAB_disj y.2 (h2 ▸ hb)).elim
      · exact (Set.disjoint_left.mp hAB_disj x.2 (h1 ▸ hb)).elim
    · intro x hbx
      apply Subtype.ext
      simp only [H', induce_adj, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff,
        Sym2.eq_iff] at hbx
      rcases hbx with hH | ⟨⟨h1, _⟩ | ⟨_, h2⟩, _⟩
      · rcases x.2 with hxb | hxA
        · exact (H.ne_of_adj hH hxb.symm).elim
        · exact (hno_edge hxA hb hH.symm).elim
      · exact (hab_ne h1.symm).elim
      · exact h2
  have hV₂_not : ¬ IsMinor M (H'.induce (insert a B)) := by
    refine hdeg1 B a b hb ?_ ?_
    · intro x y hxy
      simp only [H', induce_adj, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff,
        Sym2.eq_iff] at hxy
      rcases hxy with hH | ⟨⟨h1, _⟩ | ⟨_, h2⟩, _⟩
      · exact hH
      · exact (Set.disjoint_left.mp hAB_disj (h1 ▸ ha) x.2).elim
      · exact (Set.disjoint_left.mp hAB_disj (h2 ▸ ha) y.2).elim
    · intro x hax
      apply Subtype.ext
      simp only [H', induce_adj, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff,
        Sym2.eq_iff] at hax
      rcases hax with hH | ⟨⟨_, h2⟩ | ⟨h1, _⟩, _⟩
      · rcases x.2 with hxa | hxB
        · exact (H.ne_of_adj hH hxa.symm).elim
        · exact (hno_edge ha hxB hH).elim
      · exact h2
      · exact (hab_ne h1).elim
  refine not_isMinor_of_twoCliqueSum hM3 (V₁ := insert b A) (V₂ := insert a B) (p := a) (q := b)
    ?_ ?_ hab' ?_ hV₁_not hV₂_not
  · ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_univ, iff_true]
    rcases (hAB_cov ▸ Set.mem_univ x : x ∈ A ∪ B) with hA | hB
    · exact Or.inl (Or.inr hA)
    · exact Or.inr (Or.inr hB)
  · ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1 | hxA, h2 | hxB⟩
      · exact Or.inr h1
      · exact Or.inr h1
      · exact Or.inl h2
      · exact (Set.disjoint_left.mp hAB_disj hxA hxB).elim
    · rintro (rfl | rfl)
      · exact ⟨Or.inr ha, Or.inl rfl⟩
      · exact ⟨Or.inl rfl, Or.inr hb⟩
  · intro x y hxy
    simp only [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hxy
    rcases hxy with hH | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
    · rcases (hAB_cov ▸ Set.mem_univ x : x ∈ A ∪ B) with hxA | hxB <;>
        rcases (hAB_cov ▸ Set.mem_univ y : y ∈ A ∪ B) with hyA | hyB
      · exact Or.inl ⟨Or.inr hxA, Or.inr hyA⟩
      · exact (hno_edge hxA hyB hH).elim
      · exact (hno_edge hyA hxB hH.symm).elim
      · exact Or.inr ⟨Or.inr hxB, Or.inr hyB⟩
    · exact Or.inl ⟨Or.inr ha, Or.inl rfl⟩
    · exact Or.inl ⟨Or.inl rfl, Or.inr ha⟩

/-- Every finite Wagner-planar graph on `≥ 3` vertices embeds as a spanning subgraph of a
`2`-vertex-connected Wagner-planar graph. -/
theorem exists_twoConnected_isWagnerPlanar_supergraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h3 : 3 ≤ Fintype.card V) (hW : G.IsWagnerPlanar) :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.IsWagnerPlanar ∧ H.IsVertexConnected 2 := by
  classical
  let valid : Finset (SimpleGraph V) :=
    Finset.univ.filter (fun H : SimpleGraph V ↦ G ≤ H ∧ H.IsWagnerPlanar)
  have hG_mem : G ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ G, le_rfl, hW⟩
  obtain ⟨H, hH_mem, hH_max⟩ :=
    Finset.exists_max_image valid (fun H : SimpleGraph V ↦ H.edgeFinset.card) ⟨G, hG_mem⟩
  obtain ⟨hGH, hHW⟩ := (Finset.mem_filter.mp hH_mem).2
  refine ⟨H, hGH, hHW, ?_⟩
  rw [isVertexConnected_two_iff_card]
  refine ⟨h3, fun c ↦ ?_⟩
  by_contra hdisc
  have hSne : ({c}ᶜ : Set V).Nonempty := by
    have hlt : ({c} : Finset V).card < (Finset.univ : Finset V).card := by simp; omega
    obtain ⟨v, _, hvc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨v, by simpa using hvc⟩
  obtain ⟨v₀, hv₀⟩ := hSne
  let A : Set V := {x : V | ∃ hx : x ∈ ({c}ᶜ : Set V),
    (H.induce ({c}ᶜ : Set V)).Reachable ⟨v₀, hv₀⟩ ⟨x, hx⟩}
  let B : Set V := ({c}ᶜ : Set V) \ A
  have hA_ne : A.Nonempty := ⟨v₀, hv₀, Reachable.refl _⟩
  have hB_ne : B.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    apply hdisc
    let _ : Nonempty ({c}ᶜ : Set V) := ⟨⟨v₀, hv₀⟩⟩
    refine Connected.mk fun x y ↦ ?_
    obtain ⟨_, hx⟩ := hemp x.2
    obtain ⟨_, hy⟩ := hemp y.2
    exact hx.symm.trans hy
  have hAB_disj : Disjoint A B := disjoint_sdiff_self_right
  have hAB_no_edge : ∀ ⦃x y : V⦄, x ∈ A → y ∈ B → ¬ H.Adj x y := by
    intro x y ⟨hx, hrx⟩ ⟨hy, hynotA⟩ hadj
    exact hynotA ⟨hy, hrx.trans (Adj.reachable (G := H.induce ({c}ᶜ : Set V)) hadj)⟩
  have hadd_strict : ∀ {u v : V}, u ≠ v → ¬ H.Adj u v →
      (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsWagnerPlanar → False := by
    intro u v huv hnadj hW'
    let H' := H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
    have hmem' : H' ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGH.trans le_sup_left, hW'⟩
    have hle : H'.edgeFinset.card ≤ H.edgeFinset.card := by
      have h1 := hH_max H' hmem'
      convert h1
    have hss : H.edgeFinset ⊂ H'.edgeFinset := by
      rw [Finset.ssubset_iff_of_subset (fun e he ↦ by
        rw [mem_edgeFinset] at he ⊢
        exact (edgeSet_mono (le_sup_left : H ≤ H')) he)]
      refine ⟨s(u, v), ?_, ?_⟩
      · rw [mem_edgeFinset, mem_edgeSet]; exact Or.inr ⟨Set.mem_singleton _, huv⟩
      · rw [mem_edgeFinset, mem_edgeSet]; exact hnadj
    have hlt := Finset.card_lt_card hss
    omega
  by_cases hcA : ∃ a ∈ A, H.Adj c a
  · by_cases hcB : ∃ b ∈ B, H.Adj c b
    · obtain ⟨a, haA, hca⟩ := hcA
      obtain ⟨b, hbB, hcb⟩ := hcB
      have hab_ne : a ≠ b := fun h ↦ Set.disjoint_left.mp hAB_disj haA (h ▸ hbB)
      have hab_not : ¬ H.Adj a b := hAB_no_edge haA hbB
      let H' := H ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
      let V₁ : Set V := insert b (insert c A)
      let V₂ : Set V := insert c B
      have hcb' : H'.Adj c b := Or.inl hcb
      have hcov : V₁ ∪ V₂ = Set.univ := by
        ext x; simp only [V₁, V₂, Set.mem_union, Set.mem_insert_iff, Set.mem_univ, iff_true]
        by_cases hxc : x = c
        · exact Or.inr (Or.inl hxc)
        · by_cases hxA : x ∈ A
          · exact Or.inl (Or.inr (Or.inr hxA))
          · exact Or.inr (Or.inr ⟨hxc, hxA⟩)
      have hinter : V₁ ∩ V₂ = {c, b} := by
        ext x; simp only [V₁, V₂, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1 | h1 | hxA, h2 | hxB⟩
          · exact Or.inr h1
          · exact Or.inr h1
          · exact Or.inl h2
          · exact Or.inl h1
          · exact Or.inl h2
          · exact (Set.disjoint_left.mp hAB_disj hxA hxB).elim
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
          · exact ⟨Or.inl rfl, Or.inr hbB⟩
      have hedges : ∀ ⦃x y : V⦄, H'.Adj x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂) := by
        intro x y hxy
        simp only [H', sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hxy
        rcases hxy with hH | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
        · by_cases hxc : x = c
          · subst hxc
            by_cases hyA : y ∈ A
            · exact Or.inl ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr hyA)⟩
            · exact Or.inr ⟨Or.inl rfl, Or.inr ⟨(H.ne_of_adj hH).symm, hyA⟩⟩
          · by_cases hyc : y = c
            · subst hyc
              by_cases hxA : x ∈ A
              · exact Or.inl ⟨Or.inr (Or.inr hxA), Or.inr (Or.inl rfl)⟩
              · exact Or.inr ⟨Or.inr ⟨hxc, hxA⟩, Or.inl rfl⟩
            · by_cases hxA : x ∈ A
              · by_cases hyA : y ∈ A
                · exact Or.inl ⟨Or.inr (Or.inr hxA), Or.inr (Or.inr hyA)⟩
                · exact (hAB_no_edge hxA ⟨hyc, hyA⟩ hH).elim
              · by_cases hyA : y ∈ A
                · exact (hAB_no_edge hyA ⟨hxc, hxA⟩ hH.symm).elim
                · exact Or.inr ⟨Or.inr ⟨hxc, hxA⟩, Or.inr ⟨hyc, hyA⟩⟩
        · exact Or.inl ⟨Or.inr (Or.inr haA), Or.inl rfl⟩
        · exact Or.inl ⟨Or.inl rfl, Or.inr (Or.inr haA)⟩
      have hV₂_W : (H'.induce V₂).IsWagnerPlanar := by
        have hle : IsMinor (H'.induce V₂) H :=
          IsMinor.of_injective_of_adj Subtype.val_injective fun x y hxy ↦ by
            simp only [H', induce_adj, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff,
              Sym2.eq_iff] at hxy
            rcases hxy with hH | ⟨⟨h1, _⟩ | ⟨_, h2⟩, _⟩
            · exact hH
            · exfalso
              have ha_not_V₂ : a ∉ V₂ := by
                rintro (hac | haB)
                · exact (H.ne_of_adj hca) hac.symm
                · exact Set.disjoint_left.mp hAB_disj haA haB
              exact ha_not_V₂ (h1 ▸ x.2)
            · exfalso
              have ha_not_V₂ : a ∉ V₂ := by
                rintro (hac | haB)
                · exact (H.ne_of_adj hca) hac.symm
                · exact Set.disjoint_left.mp hAB_disj haA haB
              exact ha_not_V₂ (h2 ▸ y.2)
        exact hHW.of_isMinor hle
      have hV₁_W : (H'.induce V₁).IsWagnerPlanar := by
        let bV : V₁ := ⟨b, Set.mem_insert b _⟩
        let cV : V₁ := ⟨c, Set.mem_insert_of_mem b (Set.mem_insert c A)⟩
        let aV : V₁ := ⟨a, Set.mem_insert_of_mem b (Set.mem_insert_of_mem c haA)⟩
        have hnot_sub : ∀ {W : Type} {M : SimpleGraph W}, ¬ IsMinor M H →
            ¬ IsMinor M ((H'.induce V₁).induce ({bV}ᶜ)) := by
          intro W M hnotM hm
          apply hnotM
          have hinj : Function.Injective (fun x : ({bV}ᶜ : Set V₁) ↦ x.1.1) :=
            fun x y h ↦ Subtype.ext (Subtype.ext h)
          refine hm.trans (IsMinor.of_injective_of_adj hinj fun x y hxy ↦ ?_)
          simp only [H', induce_adj, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff,
            Sym2.eq_iff] at hxy
          rcases hxy with hH | ⟨⟨_, h2⟩ | ⟨h1, _⟩, _⟩
          · exact hH
          · exact (y.2 (Subtype.ext h2)).elim
          · exact (x.2 (Subtype.ext h1)).elim
        have hca_V₁ : (H'.induce V₁).Adj cV aV := Or.inl hca
        have hb_nbrs : ∀ x : V₁, (H'.induce V₁).Adj bV x → x = cV ∨ x = aV := by
          intro x hbx
          simp only [H', induce_adj, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff,
            Sym2.eq_iff] at hbx
          rcases hbx with hH | ⟨⟨h1, _⟩ | ⟨_, h2⟩, _⟩
          · rcases x.2 with hxb | hxc | hxA
            · exact (H.ne_of_adj hH hxb.symm).elim
            · exact Or.inl (Subtype.ext hxc)
            · exact (hAB_no_edge hxA hbB hH.symm).elim
          · exact (hab_ne h1.symm).elim
          · exact Or.inr (Subtype.ext h2)
        exact ⟨not_isMinor_of_add_triangle_vertex completeGraph_fin5_three_conn.2 hca_V₁ hb_nbrs
            (hnot_sub hHW.1),
          not_isMinor_of_add_triangle_vertex k33_three_conn.2 hca_V₁ hb_nbrs (hnot_sub hHW.2)⟩
      exact hadd_strict hab_ne hab_not
        ⟨not_isMinor_of_twoCliqueSum completeGraph_fin5_three_conn.1 hcov hinter hcb' hedges
            hV₁_W.1 hV₂_W.1,
         not_isMinor_of_twoCliqueSum k33_three_conn.1 hcov hinter hcb' hedges hV₁_W.2 hV₂_W.2⟩
    · push Not at hcB
      obtain ⟨b, hbB⟩ := hB_ne
      have hcb_ne : c ≠ b := fun h ↦ hbB.1 h.symm
      have hdisj' : Disjoint (insert c A) B := by
        rw [Set.disjoint_left]; rintro x (rfl | hxA) hxB
        · exact hxB.1 rfl
        · exact Set.disjoint_left.mp hAB_disj hxA hxB
      have hcov' : insert c A ∪ B = Set.univ := by
        ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_univ, iff_true]
        by_cases hxc : x = c
        · exact Or.inl (Or.inl hxc)
        · by_cases hxA : x ∈ A
          · exact Or.inl (Or.inr hxA)
          · exact Or.inr ⟨hxc, hxA⟩
      have hno' : ∀ ⦃x y : V⦄, x ∈ insert c A → y ∈ B → ¬ H.Adj x y := by
        rintro x y (rfl | hxA) hyB
        · exact hcB y hyB
        · exact hAB_no_edge hxA hyB
      exact hadd_strict hcb_ne (hcB b hbB)
        ⟨not_isMinor_of_add_bridge completeGraph_fin5_three_conn.1 completeGraph_fin5_three_conn.2
            hdisj' hcov' hno' (Set.mem_insert c A) hbB hHW.1,
         not_isMinor_of_add_bridge k33_three_conn.1 k33_three_conn.2
            hdisj' hcov' hno' (Set.mem_insert c A) hbB hHW.2⟩
  · push Not at hcA
    obtain ⟨a, haA⟩ := hA_ne
    have hac_ne : a ≠ c := haA.1
    have hdisj' : Disjoint A (insert c B) := by
      rw [Set.disjoint_left]; rintro x hxA (rfl | hxB)
      · exact hxA.1 rfl
      · exact Set.disjoint_left.mp hAB_disj hxA hxB
    have hcov' : A ∪ insert c B = Set.univ := by
      ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_univ, iff_true]
      by_cases hxc : x = c
      · exact Or.inr (Or.inl hxc)
      · by_cases hxA : x ∈ A
        · exact Or.inl hxA
        · exact Or.inr (Or.inr ⟨hxc, hxA⟩)
    have hno' : ∀ ⦃x y : V⦄, x ∈ A → y ∈ insert c B → ¬ H.Adj x y := by
      rintro x y hxA (rfl | hyB)
      · exact fun h ↦ hcA x hxA h.symm
      · exact hAB_no_edge hxA hyB
    exact hadd_strict hac_ne (fun h ↦ hcA a haA h.symm)
      ⟨not_isMinor_of_add_bridge completeGraph_fin5_three_conn.1 completeGraph_fin5_three_conn.2
          hdisj' hcov' hno' haA (Set.mem_insert c B) hHW.1,
       not_isMinor_of_add_bridge k33_three_conn.1 k33_three_conn.2
          hdisj' hcov' hno' haA (Set.mem_insert c B) hHW.2⟩

/-- **Full Planar Triangulation Theorem**: every finite Wagner-planar graph `G` on `≥ 3` vertices
embeds as a spanning subgraph of a `2`-vertex-connected graph `H` admitting a combinatorial
`PlanarMap H` in which **every** face has length `3` (`∀ d : H.Dart, (M.facePerm ^ 3) d = d`). -/
theorem exists_planarMap_triangulation {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h3 : 3 ≤ Fintype.card V) (hW : G.IsWagnerPlanar) :
    ∃ (H : SimpleGraph V) (M : PlanarMap H),
      G ≤ H ∧ H.IsVertexConnected 2 ∧ ∀ d : H.Dart, (M.facePerm ^ 3) d = d := by
  classical
  obtain ⟨H₀, hGH₀, hW₀, h2₀⟩ := exists_twoConnected_isWagnerPlanar_supergraph h3 hW
  obtain ⟨H₁, hH₀₁, _, h2₁, ⟨M₁⟩⟩ :=
    exists_planarMap_supergraph_of_isWagnerPlanar_twoConnected h2₀ hW₀
  have hne₁ : Nonempty H₁.Dart := by
    have hconn := h2₁.connected (by decide)
    obtain ⟨v⟩ := hconn.nonempty
    have hdeg := h2₁.two_le_degree_of_two v
    obtain ⟨w, hw⟩ := (H₁.degree_pos_iff_exists_adj v).mp (by omega)
    exact ⟨⟨(v, w), hw⟩⟩
  obtain ⟨d₀⟩ := hne₁
  obtain ⟨H₂, M₂, d_out₁, hH₁₂, h2₂, _, _, _, htri₁⟩ := exists_nearTriangulation h2₁ M₁ d₀
  have hnot_same : ¬ M₂.SameFace d_out₁.symm d_out₁ := by
    intro hsame
    obtain ⟨m, hm3, _, _, hinjV, _, hiff⟩ := M₂.exists_faceCycle_enum h2₂ d_out₁
    obtain ⟨⟨i, hi⟩, hdi⟩ := (hiff d_out₁.symm).mp hsame.symm
    have hfst : ((M₂.facePerm ^ i) d_out₁).fst = ((M₂.facePerm ^ 1) d_out₁).fst := by
      rw [hdi, pow_one, M₂.facePerm_fst]; rfl
    have hi1 : i = 1 := congrArg Fin.val (hinjV (a₁ := ⟨i, hi⟩) (a₂ := ⟨1, by omega⟩) hfst)
    subst hi1
    rw [pow_one] at hdi
    have h2fst : ((M₂.facePerm ^ 2) d_out₁).fst = ((M₂.facePerm ^ 0) d_out₁).fst := by
      rw [pow_two, Equiv.Perm.mul_apply, hdi, M₂.facePerm_fst]; rfl
    have h20 : (2 : ℕ) = 0 :=
      congrArg Fin.val (hinjV (a₁ := ⟨2, by omega⟩) (a₂ := ⟨0, by omega⟩) h2fst)
    omega
  have hsymm_tri : (M₂.facePerm ^ 3) d_out₁.symm = d_out₁.symm := htri₁ d_out₁.symm hnot_same
  obtain ⟨H₃, M₃, d_out₂, hH₂₃, h2₃, _, _, honOuter, htri₂⟩ :=
    exists_nearTriangulation h2₂ M₂ d_out₁.symm
  refine ⟨H₃, M₃, hGH₀.trans (hH₀₁.trans (hH₁₂.trans hH₂₃)), h2₃, fun d ↦ ?_⟩
  by_cases hsame : M₃.SameFace d d_out₂
  · obtain ⟨m, hm3, hperm, _, hinjV, _, _⟩ := M₃.exists_faceCycle_enum h2₃ d_out₂
    have hm_le3 : m ≤ 3 := by
      let v₀ := d_out₁.symm.fst
      let v₁ := (M₂.facePerm d_out₁.symm).fst
      let v₂ := ((M₂.facePerm ^ 2) d_out₁.symm).fst
      have hsub : ∀ i : Fin m, ((M₃.facePerm ^ i.1) d_out₂).fst ∈ ({v₀, v₁, v₂} : Finset V) := by
        intro i
        have hon3 : onOuter M₃ d_out₂ ((M₃.facePerm ^ i.1) d_out₂).fst :=
          (onOuter_iff M₃ d_out₂ _).mpr ⟨(M₃.facePerm ^ i.1) d_out₂, ⟨(i.1 : ℤ), by simp⟩, rfl⟩
        obtain ⟨e, he_same, he_fst⟩ := (onOuter_iff M₂ d_out₁.symm _).mp ((honOuter _).mp hon3)
        obtain ⟨k, hk⟩ := he_same
        have hmod : (M₂.facePerm ^ k) d_out₁.symm =
            (M₂.facePerm ^ (k % 3).toNat) d_out₁.symm := by
          have h3z : (M₂.facePerm ^ (3 : ℤ)) d_out₁.symm = d_out₁.symm := by
            simpa using hsymm_tri
          have hdiv : k = 3 * (k / 3) + k % 3 := (Int.mul_ediv_add_emod k 3).symm
          have hnn : 0 ≤ k % 3 := Int.emod_nonneg k (by decide)
          have hpow3 : ∀ q : ℤ, (M₂.facePerm ^ (3 * q)) d_out₁.symm = d_out₁.symm := by
            intro q
            induction q using Int.induction_on with
            | zero => simp
            | succ n ih =>
              rw [show (3 : ℤ) * (n + 1) = 3 * n + 3 by ring, zpow_add, Equiv.Perm.mul_apply,
                h3z, ih]
            | pred n ih =>
              rw [show (3 : ℤ) * (-n - 1) = 3 * (-n) - 3 by ring, zpow_sub, Equiv.Perm.mul_apply]
              have hinv : (M₂.facePerm ^ (3 : ℤ))⁻¹ d_out₁.symm = d_out₁.symm := by
                apply (M₂.facePerm ^ (3 : ℤ)).injective
                simpa using h3z.symm
              rw [hinv, ih]
          conv_lhs => rw [hdiv, zpow_add, Equiv.Perm.mul_apply]
          rw [show (M₂.facePerm ^ (3 * (k / 3))) ((M₂.facePerm ^ (k % 3)) d_out₁.symm) =
                (M₂.facePerm ^ (k % 3)) ((M₂.facePerm ^ (3 * (k / 3))) d_out₁.symm) by
              rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add,
                add_comm],
            hpow3 (k / 3), ← zpow_natCast, Int.toNat_of_nonneg hnn]
        rw [← he_fst, ← hk, hmod]
        have hlt3 : (k % 3).toNat < 3 := by
          have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 3)
          omega
        interval_cases (k % 3).toNat
        · simp [v₀]
        · simp [v₁]
        · simp [v₂]
      have hcard_le : m ≤ ({v₀, v₁, v₂} : Finset V).card := by
        have h1 : (Finset.univ.image (fun i : Fin m ↦ ((M₃.facePerm ^ i.1) d_out₂).fst)).card ≤
            ({v₀, v₁, v₂} : Finset V).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ ↦ hsub i)
        rw [Finset.card_image_of_injective _ hinjV, Finset.card_univ, Fintype.card_fin] at h1
        exact h1
      have h3card : ({v₀, v₁, v₂} : Finset V).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (by simp)) 1)
      omega
    have hm_eq3 : m = 3 := le_antisymm hm_le3 hm3
    subst hm_eq3
    obtain ⟨k, hk⟩ := hsame.symm
    rw [← hk, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_comm, zpow_add,
      Equiv.Perm.mul_apply, zpow_natCast, hperm]
  · exact htri₂ d hsame

end MaximalWagnerTriangulation

end Papers.arxiv_2103_05931
