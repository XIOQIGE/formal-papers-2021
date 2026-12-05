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

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Combinatorics.Grid.MooreLattice
public import PaperLib.Combinatorics.Grid.PlanarStarConnectivity
public import Papers.arxiv_2112_05641.Defs

import Mathlib.Tactic.FinCases

/-!
# Planar Grid Crossing Duality and Grid Moore Graph

This module formalizes discrete planar box crossing duality (`exists_mooreLR_or_latticeTB`,
`not_disjoint_latticeLR_mooreTB`, `mooreLR_touches_mooreTB`) together with the canonical
lattice coordinate embedding `gridCoord` and `8`-neighbor graph `cellMooreGraph` on
`Fin N × Fin N`, supporting both cycle stitching and backbone isolation for Ganesan
(`arXiv:2112.05641`).
-/

public section

namespace Papers.arxiv_2112_05641

open Combinatorics.Grid SimpleGraph

section BoxCrossings

/-- The discrete grid box `[0, W) × [0, H)` in `ℤ²` (`Fin 2 → ℤ`). -/
def inBox (W H : ℕ) : Set (Fin 2 → ℤ) :=
  {v : Fin 2 → ℤ | 0 ≤ v 0 ∧ v 0 < (W : ℤ) ∧ 0 ≤ v 1 ∧ v 1 < (H : ℤ)}

theorem inBox_def (W H : ℕ) :
    inBox W H = {v : Fin 2 → ℤ | 0 ≤ v 0 ∧ v 0 < (W : ℤ) ∧ 0 ≤ v 1 ∧ v 1 < (H : ℤ)} := by rfl

@[simp]
theorem mem_inBox_iff {W H : ℕ} {v : Fin 2 → ℤ} :
    v ∈ inBox W H ↔ 0 ≤ v 0 ∧ v 0 < (W : ℤ) ∧ 0 ≤ v 1 ∧ v 1 < (H : ℤ) := by rfl

theorem finite_inBox (W H : ℕ) : (inBox W H).Finite := by
  let S : Finset (Fin 2 → ℤ) :=
    (Finset.Ico (0 : ℤ) W ×ˢ Finset.Ico (0 : ℤ) H).image fun p ↦ ![p.1, p.2]
  refine S.finite_toSet.subset fun v hv ↦ ?_
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨(v 0, v 1), Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hv.1, hv.2.1⟩,
    Finset.mem_Ico.mpr ⟨hv.2.2.1, hv.2.2.2⟩⟩, ?_⟩
  ext i; fin_cases i <;> rfl

/-- A simple `8`-connected (`mooreLatticeGraph 2`) left-to-right crossing of `[0, W) × [0, H)`
whose vertices all satisfy `P`. -/
def IsBoxMooreLRCrossing (W H : ℕ) (P : (Fin 2 → ℤ) → Prop) (p : List (Fin 2 → ℤ)) : Prop :=
  ∃ hne : p ≠ [], p.Nodup ∧ (∀ v ∈ p, v ∈ inBox W H ∧ P v) ∧
    p.IsChain (mooreLatticeGraph 2).Adj ∧ (p.head hne) 0 = 0 ∧ (p.getLast hne) 0 = (W : ℤ) - 1

theorem isBoxMooreLRCrossing_def (W H : ℕ) (P : (Fin 2 → ℤ) → Prop) (p : List (Fin 2 → ℤ)) :
    IsBoxMooreLRCrossing W H P p = (∃ hne : p ≠ [], p.Nodup ∧ (∀ v ∈ p, v ∈ inBox W H ∧ P v) ∧
      p.IsChain (mooreLatticeGraph 2).Adj ∧ (p.head hne) 0 = 0 ∧
      (p.getLast hne) 0 = (W : ℤ) - 1) := by rfl

theorem isBoxMooreLRCrossing_iff (W H : ℕ) (P : (Fin 2 → ℤ) → Prop) (p : List (Fin 2 → ℤ)) :
    IsBoxMooreLRCrossing W H P p ↔ ∃ hne : p ≠ [], p.Nodup ∧ (∀ v ∈ p, v ∈ inBox W H ∧ P v) ∧
      p.IsChain (mooreLatticeGraph 2).Adj ∧ (p.head hne) 0 = 0 ∧
      (p.getLast hne) 0 = (W : ℤ) - 1 := by rfl

/-- A simple `4`-connected (`intLatticeGraph 2`) left-to-right crossing of `[0, W) × [0, H)`
whose vertices all satisfy `P`. -/
def IsBoxLatticeLRCrossing (W H : ℕ) (P : (Fin 2 → ℤ) → Prop) (p : List (Fin 2 → ℤ)) : Prop :=
  ∃ hne : p ≠ [], p.Nodup ∧ (∀ v ∈ p, v ∈ inBox W H ∧ P v) ∧
    p.IsChain (intLatticeGraph 2).Adj ∧ (p.head hne) 0 = 0 ∧ (p.getLast hne) 0 = (W : ℤ) - 1

theorem isBoxLatticeLRCrossing_def (W H : ℕ) (P : (Fin 2 → ℤ) → Prop) (p : List (Fin 2 → ℤ)) :
    IsBoxLatticeLRCrossing W H P p = (∃ hne : p ≠ [], p.Nodup ∧ (∀ v ∈ p, v ∈ inBox W H ∧ P v) ∧
      p.IsChain (intLatticeGraph 2).Adj ∧ (p.head hne) 0 = 0 ∧
      (p.getLast hne) 0 = (W : ℤ) - 1) := by rfl

theorem isBoxLatticeLRCrossing_iff (W H : ℕ) (P : (Fin 2 → ℤ) → Prop) (p : List (Fin 2 → ℤ)) :
    IsBoxLatticeLRCrossing W H P p ↔ ∃ hne : p ≠ [], p.Nodup ∧ (∀ v ∈ p, v ∈ inBox W H ∧ P v) ∧
      p.IsChain (intLatticeGraph 2).Adj ∧ (p.head hne) 0 = 0 ∧
      (p.getLast hne) 0 = (W : ℤ) - 1 := by rfl

/-- A simple `8`-connected (`mooreLatticeGraph 2`) top-to-bottom crossing of `[0, W) × [0, H)`
whose vertices all satisfy `P`. -/
def IsBoxMooreTBCrossing (W H : ℕ) (P : (Fin 2 → ℤ) → Prop) (p : List (Fin 2 → ℤ)) : Prop :=
  ∃ hne : p ≠ [], p.Nodup ∧ (∀ v ∈ p, v ∈ inBox W H ∧ P v) ∧
    p.IsChain (mooreLatticeGraph 2).Adj ∧ (p.head hne) 1 = (H : ℤ) - 1 ∧ (p.getLast hne) 1 = 0

theorem isBoxMooreTBCrossing_def (W H : ℕ) (P : (Fin 2 → ℤ) → Prop) (p : List (Fin 2 → ℤ)) :
    IsBoxMooreTBCrossing W H P p = (∃ hne : p ≠ [], p.Nodup ∧ (∀ v ∈ p, v ∈ inBox W H ∧ P v) ∧
      p.IsChain (mooreLatticeGraph 2).Adj ∧ (p.head hne) 1 = (H : ℤ) - 1 ∧
      (p.getLast hne) 1 = 0) := by rfl

theorem isBoxMooreTBCrossing_iff (W H : ℕ) (P : (Fin 2 → ℤ) → Prop) (p : List (Fin 2 → ℤ)) :
    IsBoxMooreTBCrossing W H P p ↔ ∃ hne : p ≠ [], p.Nodup ∧ (∀ v ∈ p, v ∈ inBox W H ∧ P v) ∧
      p.IsChain (mooreLatticeGraph 2).Adj ∧ (p.head hne) 1 = (H : ℤ) - 1 ∧
      (p.getLast hne) 1 = 0 := by rfl

/-- A simple `4`-connected (`intLatticeGraph 2`) top-to-bottom crossing of `[0, W) × [0, H)`
whose vertices all satisfy `P`. -/
def IsBoxLatticeTBCrossing (W H : ℕ) (P : (Fin 2 → ℤ) → Prop) (p : List (Fin 2 → ℤ)) : Prop :=
  ∃ hne : p ≠ [], p.Nodup ∧ (∀ v ∈ p, v ∈ inBox W H ∧ P v) ∧
    p.IsChain (intLatticeGraph 2).Adj ∧ (p.head hne) 1 = (H : ℤ) - 1 ∧ (p.getLast hne) 1 = 0

theorem isBoxLatticeTBCrossing_def (W H : ℕ) (P : (Fin 2 → ℤ) → Prop) (p : List (Fin 2 → ℤ)) :
    IsBoxLatticeTBCrossing W H P p = (∃ hne : p ≠ [], p.Nodup ∧ (∀ v ∈ p, v ∈ inBox W H ∧ P v) ∧
      p.IsChain (intLatticeGraph 2).Adj ∧ (p.head hne) 1 = (H : ℤ) - 1 ∧
      (p.getLast hne) 1 = 0) := by rfl

theorem isBoxLatticeTBCrossing_iff (W H : ℕ) (P : (Fin 2 → ℤ) → Prop) (p : List (Fin 2 → ℤ)) :
    IsBoxLatticeTBCrossing W H P p ↔ ∃ hne : p ≠ [], p.Nodup ∧ (∀ v ∈ p, v ∈ inBox W H ∧ P v) ∧
      p.IsChain (intLatticeGraph 2).Adj ∧ (p.head hne) 1 = (H : ℤ) - 1 ∧
      (p.getLast hne) 1 = 0 := by rfl

theorem IsBoxLatticeLRCrossing.isBoxMooreLRCrossing {W H : ℕ} {P : (Fin 2 → ℤ) → Prop}
    {p : List (Fin 2 → ℤ)} (h : IsBoxLatticeLRCrossing W H P p) :
    IsBoxMooreLRCrossing W H P p := by
  obtain ⟨hne, hnd, hmem, hc, hh, hl⟩ := h
  exact ⟨hne, hnd, hmem, hc.imp fun _ _ h' ↦ intLatticeGraph_le_mooreLatticeGraph 2 h', hh, hl⟩

theorem IsBoxLatticeTBCrossing.isBoxMooreTBCrossing {W H : ℕ} {P : (Fin 2 → ℤ) → Prop}
    {p : List (Fin 2 → ℤ)} (h : IsBoxLatticeTBCrossing W H P p) :
    IsBoxMooreTBCrossing W H P p := by
  obtain ⟨hne, hnd, hmem, hc, hh, hl⟩ := h
  exact ⟨hne, hnd, hmem, hc.imp fun _ _ h' ↦ intLatticeGraph_le_mooreLatticeGraph 2 h', hh, hl⟩

private lemma mooreLatticeGraph_adj_iff_intStarGraph_adj (d : ℕ) (u v : Fin d → ℤ) :
    (mooreLatticeGraph d).Adj u v ↔ (intStarGraph d).Adj u v := by
  rw [mooreLatticeGraph_adj, intStarGraph_adj_iff]

end BoxCrossings

section WalkHelpers

private lemma vec2_zero (a b : ℤ) : (![a, b] : Fin 2 → ℤ) 0 = a := rfl
private lemma vec2_one (a b : ℤ) : (![a, b] : Fin 2 → ℤ) 1 = b := rfl
private lemma fin2_cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
private lemma fin4_cases : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide

private lemma vec2_eq_iff {u v : Fin 2 → ℤ} : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩,
    fun ⟨h0, h1⟩ ↦ by ext i; match i with | 0 => exact h0 | 1 => exact h1⟩

private def walkOfIsChain {V : Type*} {G : SimpleGraph V} :
    ∀ (l : List V) (hl : l ≠ []), l.IsChain G.Adj →
      {w : G.Walk (l.head hl) (l.getLast hl) // w.support = l}
  | [a], _, _ => ⟨Walk.nil, rfl⟩
  | a :: b :: t, _, hc =>
    let h1 : G.Adj a b := (List.isChain_cons_cons.mp hc).1
    let ⟨w, hw⟩ := walkOfIsChain (b :: t) (List.cons_ne_nil b t)
      (List.isChain_cons_cons.mp hc).2
    ⟨(Walk.cons h1 (w.copy List.head_cons rfl)).copy List.head_cons.symm
      (List.getLast_cons (List.cons_ne_nil b t)).symm, by
      rw [Walk.support_copy, Walk.support_cons, Walk.support_copy, hw]⟩

private lemma bypass_list_properties {V : Type*} {G : SimpleGraph V}
    {u v : V} (w : G.Walk u v) {Q : V → Prop} (hw : ∀ z ∈ w.support, Q z) :
    ∃ (l : List V) (hne : l ≠ []), l.Nodup ∧ (∀ z ∈ l, Q z) ∧
      l.IsChain G.Adj ∧ l.head hne = u ∧ l.getLast hne = v := by
  classical
  exact ⟨w.bypass.support, w.bypass.support_ne_nil, w.bypass_isPath.support_nodup,
    fun z hz ↦ hw z (w.support_bypass_subset_support hz), w.bypass.isChain_adj_support,
    w.bypass.head_support, w.bypass.getLast_support⟩

private lemma intLatticeGraph_adj_of_coord_diff {u v : Fin 2 → ℤ}
    (h : (u 0 = v 0 ∧ (u 1 - v 1).natAbs = 1) ∨ ((u 0 - v 0).natAbs = 1 ∧ u 1 = v 1)) :
    (intLatticeGraph 2).Adj u v := by
  rw [intLatticeGraph_adj, Fin.sum_univ_two]
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp only [h0, sub_self, abs_zero, zero_add]; rw [← Int.natCast_natAbs, h1]; rfl
  · simp only [h1, sub_self, abs_zero, add_zero]; rw [← Int.natCast_natAbs, h0]; rfl

private def straightWalk (x : Fin 2 → ℤ) (i : Fin 2) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∀ n : ℕ, (intLatticeGraph 2).Walk x (x + intAxisPoint 2 i (s * n))
  | 0 => Walk.nil.copy rfl (by simp)
  | n + 1 =>
    let x' := x + intAxisPoint 2 i s
    have hadj : (intLatticeGraph 2).Adj x x' := by
      rw [intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_def]
      simp only [x', sub_add_cancel_left, intL1Norm_neg, intL1Norm_intAxisPoint]
      rcases hs with rfl | rfl <;> decide
    have hEq : x' + intAxisPoint 2 i (s * n) = x + intAxisPoint 2 i (s * (n + 1 : ℕ)) := by
      ext j; simp only [x', Pi.add_apply, intAxisPoint_apply]
      split_ifs <;> [push_cast; skip] <;> ring
    (Walk.cons hadj (straightWalk x' i s hs n)).copy rfl hEq

private lemma mem_support_straightWalk {x : Fin 2 → ℤ} {i : Fin 2} {s : ℤ} (hs : s = 1 ∨ s = -1)
    (n : ℕ) {z : Fin 2 → ℤ} (hz : z ∈ (straightWalk x i s hs n).support) :
    ∃ k : ℕ, k ≤ n ∧ z = x + intAxisPoint 2 i (s * k) := by
  induction n generalizing x with
  | zero =>
    simp only [straightWalk, Walk.support_copy, Walk.support_nil, List.mem_singleton] at hz
    exact ⟨0, le_rfl, by simpa using hz⟩
  | succ n ih =>
    simp only [straightWalk, Walk.support_copy, Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨0, Nat.zero_le _, by simp⟩
    · obtain ⟨k, hk, rfl⟩ := ih hz
      refine ⟨k + 1, Nat.succ_le_succ hk, ?_⟩
      ext j; simp only [Pi.add_apply, intAxisPoint_apply]
      split_ifs <;> [push_cast; skip] <;> ring

private lemma walkEdgeXor_copy {d : ℕ} {u u' v v' : Fin d → ℤ}
    (p : (intLatticeGraph d).Walk u v) (hu : u = u') (hv : v = v') :
    walkEdgeXor (p.copy hu hv) = walkEdgeXor p := by subst hu hv; rfl

private lemma mem_walkEdgeXor_straightWalk_horiz (a : ℤ) (m : ℕ) (x : ℤ)
    (hx0 : 0 ≤ x) (hxm : x < (m : ℤ)) :
    s(![a - (x + 1), -1], ![a - x, -1]) ∈
      walkEdgeXor (straightWalk ![a, -1] 0 (-1) (Or.inr rfl) m) := by
  induction m generalizing a x with
  | zero => omega
  | succ m ih =>
    rw [straightWalk, walkEdgeXor_copy, walkEdgeXor_cons, Finset.mem_symmDiff,
      Finset.mem_singleton]
    have hstep_eq : ![a, -1] + intAxisPoint 2 0 (-1) = ![a - 1, -1] :=
      vec2_eq_iff.mpr ⟨by simp only [Pi.add_apply, vec2_zero, intAxisPoint_apply_self]; ring, rfl⟩
    by_cases hx0' : x = 0
    · subst hx0'; left
      refine ⟨?_, fun hmem ↦ ?_⟩
      · rw [hstep_eq, Sym2.eq_swap]; simp
      · obtain ⟨k, _, hEq⟩ := mem_support_straightWalk _ m
          (Walk.snd_mem_support_of_mem_edges _ (walkEdgeXor_subset_edges _ hmem))
        have h0 := congr_fun hEq 0
        rw [hstep_eq] at h0; simp only [Pi.add_apply, vec2_zero, intAxisPoint_apply_self] at h0
        omega
    · right
      have h1 : ![a - (x + 1), -1] = ![a - 1 - ((x - 1) + 1), -1] :=
        vec2_eq_iff.mpr ⟨by simp only [vec2_zero]; ring, rfl⟩
      have h2 : ![a - x, -1] = ![a - 1 - (x - 1), -1] :=
        vec2_eq_iff.mpr ⟨by simp only [vec2_zero]; ring, rfl⟩
      refine ⟨?_, fun hEq ↦ ?_⟩
      · rw [hstep_eq, h1, h2]; exact ih (a - 1) (x - 1) (by omega) (by omega)
      · rw [hstep_eq, Sym2.eq_iff] at hEq
        rcases hEq with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
          [have h0 := congr_fun ha 0; have h0 := congr_fun ha 0] <;>
          simp only [vec2_zero] at h0 <;> omega

end WalkHelpers

section CrossingDuality

private def stepDir (d : Fin 4) : Fin 2 → ℤ :=
  match d with | 0 => ![1, 0] | 1 => ![0, 1] | 2 => ![-1, 0] | 3 => ![0, -1]

private def leftCell (p : Fin 2 → ℤ) (d : Fin 4) : Fin 2 → ℤ :=
  match d with | 0 => p | 1 => p + ![-1, 0] | 2 => p + ![-1, -1] | 3 => p + ![0, -1]

private def rightCell (p : Fin 2 → ℤ) (d : Fin 4) : Fin 2 → ℤ :=
  match d with | 0 => p + ![0, -1] | 1 => p | 2 => p + ![-1, 0] | 3 => p + ![-1, -1]

private lemma leftCell_turnLeft (p : Fin 2 → ℤ) (d : Fin 4) :
    leftCell (p + stepDir d) (d + 1) = leftCell p d := by
  rcases fin4_cases d with rfl | rfl | rfl | rfl
  all_goals
    (first
      | change leftCell (p + stepDir 0) 1 = leftCell p 0
      | change leftCell (p + stepDir 1) 2 = leftCell p 1
      | change leftCell (p + stepDir 2) 3 = leftCell p 2
      | change leftCell (p + stepDir 3) 0 = leftCell p 3)
    rw [vec2_eq_iff]; simp only [stepDir, leftCell, Pi.add_apply, vec2_zero, vec2_one]
    constructor <;> (first | trivial | omega)

private lemma rightCell_turnLeft (p : Fin 2 → ℤ) (d : Fin 4) :
    rightCell (p + stepDir d) (d + 1) = leftCell (p + stepDir d) d := by
  rcases fin4_cases d with rfl | rfl | rfl | rfl
  all_goals
    (first
      | change rightCell (p + stepDir 0) 1 = leftCell (p + stepDir 0) 0
      | change rightCell (p + stepDir 1) 2 = leftCell (p + stepDir 1) 1
      | change rightCell (p + stepDir 2) 3 = leftCell (p + stepDir 2) 2
      | change rightCell (p + stepDir 3) 0 = leftCell (p + stepDir 3) 3)
    rw [vec2_eq_iff]; simp only [stepDir, leftCell, rightCell, Pi.add_apply, vec2_zero, vec2_one]
    constructor <;> trivial

private lemma rightCell_turnRight (p : Fin 2 → ℤ) (d : Fin 4) :
    rightCell (p + stepDir d) (d - 1) = rightCell p d := by
  rcases fin4_cases d with rfl | rfl | rfl | rfl
  all_goals
    (first
      | change rightCell (p + stepDir 0) 3 = rightCell p 0
      | change rightCell (p + stepDir 1) 0 = rightCell p 1
      | change rightCell (p + stepDir 2) 1 = rightCell p 2
      | change rightCell (p + stepDir 3) 2 = rightCell p 3)
    rw [vec2_eq_iff]; simp only [stepDir, rightCell, Pi.add_apply, vec2_zero, vec2_one]
    constructor <;> (first | trivial | omega)

private lemma leftCell_turnRight (p : Fin 2 → ℤ) (d : Fin 4) :
    leftCell (p + stepDir d) (d - 1) = rightCell (p + stepDir d) d := by
  rcases fin4_cases d with rfl | rfl | rfl | rfl
  all_goals
    (first
      | change leftCell (p + stepDir 0) 3 = rightCell (p + stepDir 0) 0
      | change leftCell (p + stepDir 1) 0 = rightCell (p + stepDir 1) 1
      | change leftCell (p + stepDir 2) 1 = rightCell (p + stepDir 2) 2
      | change leftCell (p + stepDir 3) 2 = rightCell (p + stepDir 3) 3)
    rw [vec2_eq_iff]; simp only [stepDir, leftCell, rightCell, Pi.add_apply, vec2_zero, vec2_one]
    constructor <;> trivial

private lemma adj_leftCell_frontLeft (p : Fin 2 → ℤ) (d : Fin 4) :
    (intLatticeGraph 2).Adj (leftCell p d) (leftCell (p + stepDir d) d) := by
  refine intLatticeGraph_adj_of_coord_diff ?_
  rcases fin4_cases d with rfl | rfl | rfl | rfl <;>
    simp only [stepDir, leftCell, Pi.add_apply, vec2_zero, vec2_one] <;>
    first
      | (left; constructor <;> omega)
      | (right; constructor <;> omega)

private lemma adj_frontLeft_frontRight (p : Fin 2 → ℤ) (d : Fin 4) :
    (intLatticeGraph 2).Adj (leftCell (p + stepDir d) d) (rightCell (p + stepDir d) d) := by
  refine intLatticeGraph_adj_of_coord_diff ?_
  rcases fin4_cases d with rfl | rfl | rfl | rfl <;>
    simp only [stepDir, leftCell, rightCell, Pi.add_apply, vec2_zero, vec2_one] <;>
    first
      | (left; constructor <;> (first | trivial | omega))
      | (right; constructor <;> (first | trivial | omega))

private lemma dist_rightCell_leftCell (p : Fin 2 → ℤ) (d : Fin 4) :
    intLInfDist (rightCell p d) (leftCell p d) ≤ 1 := by
  rw [intLInfDist_le_iff]; intro i
  rcases fin2_cases i with rfl | rfl <;> rcases fin4_cases d with rfl | rfl | rfl | rfl <;>
    simp only [leftCell, rightCell, Pi.add_apply, vec2_zero, vec2_one] <;> omega

private lemma dist_rightCell_frontLeft (p : Fin 2 → ℤ) (d : Fin 4) :
    intLInfDist (rightCell p d) (leftCell (p + stepDir d) d) ≤ 1 := by
  rw [intLInfDist_le_iff]; intro i
  rcases fin2_cases i with rfl | rfl <;> rcases fin4_cases d with rfl | rfl | rfl | rfl <;>
    simp only [stepDir, leftCell, rightCell, Pi.add_apply, vec2_zero, vec2_one] <;> omega

private lemma rightCell_bounds_iff (p : Fin 2 → ℤ) (d : Fin 4) :
    rightCell p d 0 ≤ p 0 ∧ p 0 ≤ rightCell p d 0 + 1 ∧
      rightCell p d 1 ≤ p 1 ∧ p 1 ≤ rightCell p d 1 + 1 := by
  rcases fin4_cases d with rfl | rfl | rfl | rfl <;>
    simp only [rightCell, Pi.add_apply, vec2_zero, vec2_one] <;> omega

private def nextBoundaryEdge (S' : Finset (Fin 2 → ℤ)) (e : (Fin 2 → ℤ) × Fin 4) :
    (Fin 2 → ℤ) × Fin 4 :=
  let q := e.1 + stepDir e.2
  if leftCell q e.2 ∈ S' then (q, e.2 + 1)
  else if rightCell q e.2 ∈ S' then (q, e.2)
  else (q, e.2 - 1)

private def prevBoundaryEdge (S' : Finset (Fin 2 → ℤ)) (e : (Fin 2 → ℤ) × Fin 4) :
    (Fin 2 → ℤ) × Fin 4 :=
  if leftCell e.1 (e.2 + 1) ∈ S' then (e.1 - stepDir (e.2 - 1), e.2 - 1)
  else if leftCell e.1 (e.2 + 2) ∈ S' then (e.1 - stepDir e.2, e.2)
  else (e.1 - stepDir (e.2 + 1), e.2 + 1)

private lemma nextBoundaryEdge_valid {S' : Finset (Fin 2 → ℤ)} {e : (Fin 2 → ℤ) × Fin 4}
    (he : rightCell e.1 e.2 ∈ S' ∧ leftCell e.1 e.2 ∉ S') :
    rightCell (nextBoundaryEdge S' e).1 (nextBoundaryEdge S' e).2 ∈ S' ∧
      leftCell (nextBoundaryEdge S' e).1 (nextBoundaryEdge S' e).2 ∉ S' := by
  dsimp only [nextBoundaryEdge]; split_ifs with h1 h2
  · exact ⟨by rwa [rightCell_turnLeft], by rw [leftCell_turnLeft]; exact he.2⟩
  · exact ⟨h2, h1⟩
  · exact ⟨by rw [rightCell_turnRight]; exact he.1, by rwa [leftCell_turnRight]⟩

private lemma prev_nextBoundaryEdge {S' : Finset (Fin 2 → ℤ)} {e : (Fin 2 → ℤ) × Fin 4}
    (he : rightCell e.1 e.2 ∈ S' ∧ leftCell e.1 e.2 ∉ S') :
    prevBoundaryEdge S' (nextBoundaryEdge S' e) = e := by
  rcases e with ⟨p, d⟩
  have hL : leftCell p d ∉ S' := he.2; have hR : rightCell p d ∈ S' := he.1
  dsimp only [nextBoundaryEdge]; split_ifs with h1 h2 <;> dsimp only [prevBoundaryEdge]
  · have hEq : leftCell (p + stepDir d) ((d + 1) + 1) = rightCell p d := by
      rcases fin4_cases d with rfl | rfl | rfl | rfl
      all_goals
        (first
          | change leftCell (p + stepDir 0) 2 = rightCell p 0
          | change leftCell (p + stepDir 1) 3 = rightCell p 1
          | change leftCell (p + stepDir 2) 0 = rightCell p 2
          | change leftCell (p + stepDir 3) 1 = rightCell p 3)
        rw [vec2_eq_iff]
        simp only [stepDir, leftCell, rightCell, Pi.add_apply, vec2_zero, vec2_one]
        constructor <;> (first | trivial | omega)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hEq ▸ hR) h), add_sub_cancel_right]
    exact Prod.ext (add_sub_cancel_right p _) rfl
  · have hEq1 : leftCell (p + stepDir d) (d + 1) = leftCell p d := leftCell_turnLeft p d
    have hEq2 : leftCell (p + stepDir d) (d + 2) = rightCell p d := by
      rcases fin4_cases d with rfl | rfl | rfl | rfl
      all_goals
        (first
          | change leftCell (p + stepDir 0) 2 = rightCell p 0
          | change leftCell (p + stepDir 1) 3 = rightCell p 1
          | change leftCell (p + stepDir 2) 0 = rightCell p 2
          | change leftCell (p + stepDir 3) 1 = rightCell p 3)
        rw [vec2_eq_iff]
        simp only [stepDir, leftCell, rightCell, Pi.add_apply, vec2_zero, vec2_one]
        constructor <;> (first | trivial | omega)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hEq1 ▸ h) hL),
      ite_eq_left_iff.mpr (fun h ↦ absurd (hEq2 ▸ hR) h)]
    exact Prod.ext (add_sub_cancel_right p _) rfl
  · have hEq1 : leftCell (p + stepDir d) ((d - 1) + 1) = leftCell (p + stepDir d) d := by
      rw [sub_add_cancel]
    have hEq2 : leftCell (p + stepDir d) ((d - 1) + 2) = leftCell p d := by
      rcases fin4_cases d with rfl | rfl | rfl | rfl
      all_goals
        (first
          | change leftCell (p + stepDir 0) 1 = leftCell p 0
          | change leftCell (p + stepDir 1) 2 = leftCell p 1
          | change leftCell (p + stepDir 2) 3 = leftCell p 2
          | change leftCell (p + stepDir 3) 0 = leftCell p 3)
        rw [vec2_eq_iff]; simp only [stepDir, leftCell, Pi.add_apply, vec2_zero, vec2_one]
        constructor <;> (first | trivial | omega)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hEq1 ▸ h) h1),
      ite_eq_right_iff.mpr (fun h ↦ absurd (hEq2 ▸ h) hL), sub_add_cancel]
    exact Prod.ext (add_sub_cancel_right p _) rfl

private lemma nextBoundaryEdge_inj {S' : Finset (Fin 2 → ℤ)}
    {e₁ e₂ : (Fin 2 → ℤ) × Fin 4}
    (h1 : rightCell e₁.1 e₁.2 ∈ S' ∧ leftCell e₁.1 e₁.2 ∉ S')
    (h2 : rightCell e₂.1 e₂.2 ∈ S' ∧ leftCell e₂.1 e₂.2 ∉ S')
    (heq : nextBoundaryEdge S' e₁ = nextBoundaryEdge S' e₂) : e₁ = e₂ := by
  have := congrArg (prevBoundaryEdge S') heq
  rwa [prev_nextBoundaryEdge h1, prev_nextBoundaryEdge h2] at this

private lemma reachable_induce_congr {V : Type*} {G : SimpleGraph V} {R : Set V}
    {a b b' : V} {ha : a ∈ R} {hb : b ∈ R} {hb' : b' ∈ R} (h : b = b')
    (hr : (G.induce R).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    (G.induce R).Reachable ⟨a, ha⟩ ⟨b', hb'⟩ := by subst h; exact hr

private def boundaryFinset (W H : ℕ) (S' : Finset (Fin 2 → ℤ)) : Finset ((Fin 2 → ℤ) × Fin 4) :=
  (((Finset.Ico (-1 : ℤ) W ×ˢ Finset.Ico (0 : ℤ) (H + 1)).product Finset.univ).image
    fun p ↦ (![p.1.1, p.1.2], p.2)).filter fun e ↦
      rightCell e.1 e.2 ∈ S' ∧ leftCell e.1 e.2 ∉ S'

private lemma mem_boundaryFinset_iff {W H : ℕ} {S' : Finset (Fin 2 → ℤ)}
    (hS'_bounds : ∀ v ∈ S', -1 ≤ v 0 ∧ v 0 ≤ (W : ℤ) - 2 ∧ 0 ≤ v 1 ∧ v 1 < (H : ℤ))
    (e : (Fin 2 → ℤ) × Fin 4) :
    e ∈ boundaryFinset W H S' ↔ rightCell e.1 e.2 ∈ S' ∧ leftCell e.1 e.2 ∉ S' := by
  rcases e with ⟨p, d⟩; dsimp only [boundaryFinset]; rw [Finset.mem_filter, Finset.mem_image]
  refine ⟨fun h ↦ h.2, fun ⟨hR, hL⟩ ↦ ?_⟩
  have hRb := hS'_bounds _ hR; have hrc := rightCell_bounds_iff p d
  refine ⟨⟨((p 0, p 1), d), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_Ico.mpr ?_, Finset.mem_Ico.mpr ?_⟩, Finset.mem_univ d⟩,
    Prod.ext (vec2_eq_iff.mpr ⟨rfl, rfl⟩) rfl⟩, hR, hL⟩ <;> dsimp only <;> omega

private def boundaryOrb (S' : Finset (Fin 2 → ℤ)) (H : ℕ) (k : ℕ) : (Fin 2 → ℤ) × Fin 4 :=
  (nextBoundaryEdge S')^[k] (![-1, (H : ℤ)], 0)

private lemma boundaryOrb_Kstop {W H : ℕ} (hH : 1 ≤ H) (S' : Finset (Fin 2 → ℤ))
    (hS'_bounds : ∀ v ∈ S', -1 ≤ v 0 ∧ v 0 ≤ (W : ℤ) - 2 ∧ 0 ≤ v 1 ∧ v 1 < (H : ℤ))
    (hS'_leftWall : ∀ y : ℤ, ![-1, y] ∈ S' ↔ 0 ≤ y ∧ y < (H : ℤ)) :
    ∃ K_stop : ℕ, 1 ≤ K_stop ∧ (boundaryOrb S' H 1).1 = ![0, (H : ℤ)] ∧
      boundaryOrb S' H K_stop = (![0, 0], 2) ∧
      (∀ k, rightCell (boundaryOrb S' H k).1 (boundaryOrb S' H k).2 ∈ S' ∧
        leftCell (boundaryOrb S' H k).1 (boundaryOrb S' H k).2 ∉ S') ∧
      (∀ k, 1 ≤ k → k < K_stop →
        0 ≤ (boundaryOrb S' H k).1 0 ∧
        0 ≤ ((boundaryOrb S' H k).1 + stepDir (boundaryOrb S' H k).2) 0) := by
  let B := boundaryFinset W H S'
  have hB_mem : ∀ e, e ∈ B ↔ rightCell e.1 e.2 ∈ S' ∧ leftCell e.1 e.2 ∉ S' :=
    mem_boundaryFinset_iff hS'_bounds
  let e₀ : (Fin 2 → ℤ) × Fin 4 := (![-1, (H : ℤ)], 0)
  have he₀_B : e₀ ∈ B := by
    rw [hB_mem]
    have hR : rightCell e₀.1 e₀.2 = ![-1, (H : ℤ) - 1] :=
      vec2_eq_iff.mpr ⟨rfl, by simp [e₀, rightCell]; ring⟩
    refine ⟨hR ▸ (hS'_leftWall _).mpr ⟨by omega, by omega⟩, fun hmem ↦ ?_⟩
    have := (hS'_bounds _ hmem).2.2.2; simp [e₀, leftCell] at this
  let orb := boundaryOrb S' H
  have horb_succ : ∀ k, orb (k + 1) = nextBoundaryEdge S' (orb k) := fun k ↦
    Function.iterate_succ_apply' (nextBoundaryEdge S') k e₀
  have horb_B : ∀ k, orb k ∈ B := fun k ↦ by
    induction k with
    | zero => exact he₀_B
    | succ k ih => rw [horb_succ, hB_mem]; exact nextBoundaryEdge_valid ((hB_mem _).mp ih)
  have horb_shift : ∀ i j, i ≤ j → orb i = orb j → orb (j - i) = e₀ := by
    intro i j hij hEq; induction i generalizing j with
    | zero => simpa [orb, boundaryOrb] using hEq.symm
    | succ i ih =>
      have hj : 1 ≤ j := by omega
      have hstep : orb i = orb (j - 1) := nextBoundaryEdge_inj ((hB_mem _).mp (horb_B i))
        ((hB_mem _).mp (horb_B (j - 1))) (by
          rw [← horb_succ i, ← horb_succ (j - 1), show j - 1 + 1 = j by omega, hEq])
      simpa [show j - 1 - i = j - (i + 1) by omega] using ih (j - 1) (by omega) hstep
  have hex_ret : ∃ T : ℕ, 0 < T ∧ orb T = e₀ := by
    have hnot : ¬ Function.Injective (fun k : Fin (B.card + 1) ↦ (⟨orb k.1, horb_B k.1⟩ : B)) :=
      fun hinj ↦ by have := Fintype.card_le_of_injective _ hinj; simp at this
    rw [Function.Injective] at hnot; push Not at hnot
    obtain ⟨i, j, hij, hne⟩ := hnot
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact ⟨j.1 - i.1, Nat.sub_pos_of_lt hlt,
        horb_shift i.1 j.1 hlt.le (congrArg Subtype.val hij)⟩
    · exact ⟨i.1 - j.1, Nat.sub_pos_of_lt hlt,
        horb_shift j.1 i.1 hlt.le (congrArg Subtype.val hij).symm⟩
  let T := Nat.find hex_ret
  have hT_pos : 0 < T := (Nat.find_spec hex_ret).1
  have hT_eq : orb T = e₀ := (Nat.find_spec hex_ret).2
  have horb_inj : ∀ i j, i < T → j < T → orb i = orb j → i = j := fun i j hi hj hEq ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hlt
    · exact absurd ⟨Nat.sub_pos_of_lt hlt, horb_shift i j hlt.le hEq⟩
        (Nat.find_min hex_ret (by omega : j - i < T))
    · rfl
    · exact absurd ⟨Nat.sub_pos_of_lt hlt, horb_shift j i hlt.le hEq.symm⟩
        (Nat.find_min hex_ret (by omega : i - j < T))
  have horb1_pos : (orb 1).1 = ![0, (H : ℤ)] := by
    have h1 := horb_succ 0; change orb 1 = nextBoundaryEdge S' e₀ at h1
    rw [h1]; dsimp only [nextBoundaryEdge, e₀]; split_ifs <;>
      exact vec2_eq_iff.mpr ⟨by simp [stepDir], by simp [stepDir]⟩
  have horb_north : ∀ m : ℕ, m ≤ H - 1 → m + 1 ≤ T ∧
      orb (T - (m + 1)) = (![-1, ((H - 1 - m : ℕ) : ℤ)], 1) := by
    intro m hm; induction m with
    | zero =>
      refine ⟨hT_pos, ?_⟩
      let ep : (Fin 2 → ℤ) × Fin 4 := (![-1, ((H - 1 : ℕ) : ℤ)], 1)
      have hep_B : ep ∈ B := by
        rw [hB_mem]; refine ⟨(hS'_leftWall _).mpr ⟨by omega, by omega⟩, fun hmem ↦ ?_⟩
        have := (hS'_bounds _ hmem).1; simp [ep, leftCell] at this
      have hnext : nextBoundaryEdge S' ep = e₀ := by
        dsimp only [nextBoundaryEdge, ep]
        have hfl : leftCell (![-1, ((H - 1 : ℕ) : ℤ)] + stepDir 1) 1 ∉ S' := fun hmem ↦ by
          have := (hS'_bounds _ hmem).1; simp [stepDir, leftCell] at this
        have hfr : rightCell (![-1, ((H - 1 : ℕ) : ℤ)] + stepDir 1) 1 ∉ S' := fun hmem ↦ by
          have := (hS'_bounds _ hmem).2.2.2; simp [stepDir, rightCell] at this; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfl),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hfr)]
        exact Prod.ext (vec2_eq_iff.mpr ⟨by simp [stepDir, e₀], by simp [stepDir, e₀]; omega⟩) rfl
      refine nextBoundaryEdge_inj ((hB_mem _).mp (horb_B (T - 1))) ((hB_mem _).mp hep_B) ?_
      rw [← horb_succ (T - 1), show T - 1 + 1 = T by omega, hT_eq]
      change e₀ = nextBoundaryEdge S' ep; exact hnext.symm
    | succ m ih =>
      obtain ⟨_, hEq⟩ := ih (Nat.le_of_succ_le hm)
      have hm_lt : m + 1 < T := by
        by_contra hge; rw [show T - (m + 1) = 0 by omega] at hEq
        have h01 := congrArg Prod.snd hEq; change (0 : Fin 4) = 1 at h01
        exact absurd h01 (by decide)
      refine ⟨hm_lt, ?_⟩
      let ec : (Fin 2 → ℤ) × Fin 4 := (![-1, ((H - 1 - (m + 1) : ℕ) : ℤ)], 1)
      have hec_B : ec ∈ B := by
        rw [hB_mem]; refine ⟨(hS'_leftWall _).mpr ⟨by omega, by omega⟩, fun hmem ↦ ?_⟩
        have := (hS'_bounds _ hmem).1; simp [ec, leftCell] at this
      have hnext : nextBoundaryEdge S' ec = (![-1, ((H - 1 - m : ℕ) : ℤ)], 1) := by
        dsimp only [nextBoundaryEdge, ec]
        have hfl : leftCell (![-1, ((H - 1 - (m + 1) : ℕ) : ℤ)] + stepDir 1) 1 ∉ S' :=
          fun hmem ↦ by have := (hS'_bounds _ hmem).1; simp [stepDir, leftCell] at this
        have hfr : rightCell (![-1, ((H - 1 - (m + 1) : ℕ) : ℤ)] + stepDir 1) 1 ∈ S' := by
          rw [show rightCell (![-1, ((H - 1 - (m + 1) : ℕ) : ℤ)] + stepDir 1) 1 =
            ![-1, ((H - 1 - m : ℕ) : ℤ)] from vec2_eq_iff.mpr
            ⟨by simp [stepDir, rightCell], by simp [stepDir, rightCell]; omega⟩]
          exact (hS'_leftWall _).mpr ⟨by omega, by omega⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfl),
          ite_eq_left_iff.mpr (fun h ↦ absurd hfr h)]
        exact Prod.ext (vec2_eq_iff.mpr ⟨by simp [stepDir], by simp [stepDir]; omega⟩) rfl
      refine nextBoundaryEdge_inj ((hB_mem _).mp (horb_B (T - (m + 2)))) ((hB_mem _).mp hec_B) ?_
      rw [← horb_succ (T - (m + 2)), show T - (m + 2) + 1 = T - (m + 1) by omega, hEq, hnext]
  obtain ⟨_, hbot_N⟩ := horb_north (H - 1) le_rfl
  rw [Nat.sub_self] at hbot_N
  have hKstop_pos : 1 ≤ T - (H + 1) := by
    by_contra hlt
    rcases (by omega : T - (H - 1 + 1) = 0 ∨ T - (H - 1 + 1) = 1) with h0 | h1
    · rw [h0] at hbot_N
      have h01 := congrArg Prod.snd hbot_N; change (0 : Fin 4) = 1 at h01
      exact absurd h01 (by decide)
    · rw [h1] at hbot_N; have h0 := congr_fun (congrArg Prod.fst hbot_N) 0
      rw [horb1_pos] at h0; simp only [vec2_zero] at h0; omega
  let K_stop := T - (H + 1)
  have horb_Kstop : orb K_stop = (![0, 0], 2) := by
    let ew : (Fin 2 → ℤ) × Fin 4 := (![0, 0], 2)
    have hew_B : ew ∈ B := by
      rw [hB_mem]; refine ⟨?_, fun hmem ↦ ?_⟩
      · have hrew : rightCell ew.1 ew.2 = ![-1, 0] :=
          vec2_eq_iff.mpr ⟨by simp [ew, rightCell], rfl⟩
        rw [hrew]; exact (hS'_leftWall 0).mpr ⟨le_rfl, by omega⟩
      · have := (hS'_bounds _ hmem).2.2.1; simp [ew, leftCell] at this
    have hnext : nextBoundaryEdge S' ew = (![-1, 0], 1) := by
      dsimp only [nextBoundaryEdge, ew]
      have hfl : leftCell (![0, 0] + stepDir 2) 2 ∉ S' := fun hmem ↦ by
        have := (hS'_bounds _ hmem).1; simp [stepDir, leftCell] at this
      have hfr : rightCell (![0, 0] + stepDir 2) 2 ∉ S' := fun hmem ↦ by
        have := (hS'_bounds _ hmem).1; simp [stepDir, rightCell] at this
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfl),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hfr)]
      exact Prod.ext (vec2_eq_iff.mpr ⟨by simp [stepDir], by simp [stepDir]⟩) (by decide)
    refine nextBoundaryEdge_inj ((hB_mem _).mp (horb_B K_stop)) ((hB_mem _).mp hew_B) ?_
    rw [← horb_succ K_stop, show K_stop + 1 = T - (H - 1 + 1) by omega, hbot_N, hnext]
    exact Prod.ext (vec2_eq_iff.mpr ⟨rfl, rfl⟩) rfl
  have horb_nonneg : ∀ k, 1 ≤ k → k < K_stop →
      0 ≤ (orb k).1 0 ∧ 0 ≤ ((orb k).1 + stepDir (orb k).2) 0 := by
    intro k hk1 hk2
    have hBk := (hB_mem _).mp (horb_B k)
    have hRb := hS'_bounds _ hBk.1; have hrc := rightCell_bounds_iff (orb k).1 (orb k).2
    have hp0_ne : (orb k).1 0 ≠ -1 := fun hp0 ↦ by
      have hR := hBk.1; have hL := hBk.2
      rcases fin4_cases (orb k).2 with hd | hd | hd | hd <;> rw [hd] at hR hL hRb
      · have hR' : (![-1, (orb k).1 1 - 1] : Fin 2 → ℤ) ∈ S' := by
          rwa [show rightCell (orb k).1 0 = ![-1, (orb k).1 1 - 1] from
            vec2_eq_iff.mpr ⟨by simp [rightCell, hp0], by simp [rightCell]; ring⟩] at hR
        have hy := (hS'_leftWall _).mp hR'
        have hy_top : (orb k).1 1 = (H : ℤ) := by
          by_contra hne
          exact hL (by rw [show leftCell (orb k).1 0 = ![-1, (orb k).1 1] from
            vec2_eq_iff.mpr ⟨hp0, rfl⟩]; exact (hS'_leftWall _).mpr ⟨by omega, by omega⟩)
        exact absurd (horb_inj k 0 (by omega) hT_pos
          (Prod.ext (vec2_eq_iff.mpr ⟨hp0, hy_top⟩) hd)) (by omega)
      · have hR' : (![-1, (orb k).1 1] : Fin 2 → ℤ) ∈ S' := by
          rwa [show rightCell (orb k).1 1 = ![-1, (orb k).1 1] from
            vec2_eq_iff.mpr ⟨hp0, rfl⟩] at hR
        have hy := (hS'_leftWall _).mp hR'
        let m := H - 1 - ((orb k).1 1).toNat
        obtain ⟨_, hm_eq⟩ := horb_north m (by omega)
        have horb_m : orb k = orb (T - (m + 1)) := by
          rw [hm_eq]; exact Prod.ext (vec2_eq_iff.mpr ⟨hp0, by simp [m]; omega⟩) hd
        have := horb_inj k (T - (m + 1)) (by omega) (by omega) horb_m; omega
      · simp [rightCell, hp0] at hRb
      · simp [rightCell, hp0] at hRb
    have hq0_ne : ((orb k).1 + stepDir (orb k).2) 0 ≠ -1 := fun hq0 ↦ by
      have hR := hBk.1; have hL := hBk.2
      rcases fin4_cases (orb k).2 with hd | hd | hd | hd <;> rw [hd] at hR hL hRb hq0 <;>
        simp only [stepDir, Pi.add_apply, vec2_zero] at hq0
      · simp [rightCell] at hRb; omega
      · exact hp0_ne (by omega)
      · have hpx : (orb k).1 0 = 0 := by omega
        have hR' : (![-1, (orb k).1 1] : Fin 2 → ℤ) ∈ S' := by
          rwa [show rightCell (orb k).1 2 = ![-1, (orb k).1 1] from
            vec2_eq_iff.mpr ⟨by simp [rightCell, hpx], by simp [rightCell]⟩] at hR
        have hy := (hS'_leftWall _).mp hR'
        have hy0 : (orb k).1 1 = 0 := by
          by_contra hne
          exact hL (by
            rw [show leftCell (orb k).1 2 = ![-1, (orb k).1 1 - 1] from
              vec2_eq_iff.mpr ⟨by simp [leftCell, hpx], by simp [leftCell]; ring⟩]
            exact (hS'_leftWall _).mpr ⟨by omega, by omega⟩)
        have := horb_inj k K_stop (by omega) (by omega)
          (by rw [horb_Kstop]; exact Prod.ext (vec2_eq_iff.mpr ⟨hpx, hy0⟩) hd)
        omega
      · exact hp0_ne (by omega)
    have hq0_ge : -1 ≤ ((orb k).1 + stepDir (orb k).2) 0 := by
      rcases fin4_cases (orb k).2 with hd | hd | hd | hd <;>
        rw [hd] <;> simp [stepDir] <;> omega
    omega
  exact ⟨K_stop, hKstop_pos, horb1_pos, horb_Kstop, fun k ↦ (hB_mem _).mp (horb_B k), horb_nonneg⟩

private lemma boundaryOrb_tb_window {W H : ℕ} (hH : 1 ≤ H) (S' : Finset (Fin 2 → ℤ))
    (hS'_bounds : ∀ v ∈ S', -1 ≤ v 0 ∧ v 0 ≤ (W : ℤ) - 2 ∧ 0 ≤ v 1 ∧ v 1 < (H : ℤ))
    (hS'_leftWall : ∀ y : ℤ, ![-1, y] ∈ S' ↔ 0 ≤ y ∧ y < (H : ℤ)) :
    ∃ K_stop k₁ k₂ : ℕ, 1 ≤ k₁ ∧ k₁ < k₂ ∧ k₂ ≤ K_stop ∧
      (∀ k, rightCell (boundaryOrb S' H k).1 (boundaryOrb S' H k).2 ∈ S' ∧
        leftCell (boundaryOrb S' H k).1 (boundaryOrb S' H k).2 ∉ S') ∧
      (∀ k, 1 ≤ k → k < K_stop → 0 ≤ (boundaryOrb S' H k).1 0 ∧
        0 ≤ ((boundaryOrb S' H k).1 + stepDir (boundaryOrb S' H k).2) 0) ∧
      (boundaryOrb S' H k₁).1 1 = (H : ℤ) ∧ (boundaryOrb S' H k₁).2 = 3 ∧
      (boundaryOrb S' H (k₁ + 1)).1 1 = (H : ℤ) - 1 ∧
      (boundaryOrb S' H k₂).1 1 = 0 ∧
      (∀ k, k₁ + 1 ≤ k → k < k₂ →
        1 ≤ (boundaryOrb S' H k).1 1 ∧ (boundaryOrb S' H k).1 1 ≤ (H : ℤ) - 1) ∧
      (((boundaryOrb S' H (k₂ - 1)).1 1 = 1 ∧ (boundaryOrb S' H (k₂ - 1)).2 = 3) ∨
        k₂ = k₁ + 1) := by
  classical
  obtain ⟨K_stop, hKstop_pos, horb1_pos, horb_Kstop, horb_B, horb_nonneg⟩ :=
    boundaryOrb_Kstop hH S' hS'_bounds hS'_leftWall
  have horb_succ : ∀ k, boundaryOrb S' H (k + 1) = nextBoundaryEdge S' (boundaryOrb S' H k) :=
    fun k ↦ Function.iterate_succ_apply' (nextBoundaryEdge S') k _
  have hex_k1 : ∃ k1 : ℕ, 1 ≤ k1 ∧ k1 < K_stop ∧ (boundaryOrb S' H k1).1 1 = (H : ℤ) := by
    refine ⟨1, le_rfl, ?_, by rw [horb1_pos]; rfl⟩
    by_contra hge; have hK1 : K_stop = 1 := by omega
    have h0 := congr_fun (congrArg Prod.fst horb_Kstop) 1
    rw [hK1, horb1_pos] at h0; simp only [vec2_one] at h0; omega
  let S_H := (Finset.Icc 1 (K_stop - 1)).filter fun k ↦ (boundaryOrb S' H k).1 1 = (H : ℤ)
  have hSH_ne : S_H.Nonempty := by
    obtain ⟨k1, hk1, hk2, hk3⟩ := hex_k1
    exact ⟨k1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, by omega⟩, hk3⟩⟩
  let k₁ := S_H.max' hSH_ne
  have hk₁_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp (S_H.max'_mem hSH_ne)).1
  have hk₁_1 : 1 ≤ k₁ := hk₁_mem.1; have hk₁_lt : k₁ < K_stop := by omega
  have hk₁_y : (boundaryOrb S' H k₁).1 1 = (H : ℤ) :=
    (Finset.mem_filter.mp (S_H.max'_mem hSH_ne)).2
  have hk₁_max : ∀ k, k₁ < k → k < K_stop → (boundaryOrb S' H k).1 1 < (H : ℤ) :=
    fun k hgt hlt ↦ by
    have hRb := hS'_bounds _ (horb_B k).1
    have hrc := rightCell_bounds_iff (boundaryOrb S' H k).1 (boundaryOrb S' H k).2
    have hk_ne : (boundaryOrb S' H k).1 1 ≠ (H : ℤ) := fun hEq ↦ by
      have := S_H.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hEq⟩)
      change k ≤ k₁ at this; omega
    omega
  have hk₁_dir : (boundaryOrb S' H k₁).2 = 3 := by
    have hRb := hS'_bounds _ (horb_B k₁).1
    have hnext_y : (boundaryOrb S' H (k₁ + 1)).1 1 =
        ((boundaryOrb S' H k₁).1 + stepDir (boundaryOrb S' H k₁).2) 1 := by
      rw [horb_succ]; dsimp only [nextBoundaryEdge]; split_ifs <;> rfl
    have hq_lt : (boundaryOrb S' H (k₁ + 1)).1 1 < (H : ℤ) := by
      by_cases hlt : k₁ + 1 < K_stop
      · exact hk₁_max _ (Nat.lt_succ_self _) hlt
      · rw [show k₁ + 1 = K_stop by omega, horb_Kstop]; simp only [vec2_one]; omega
    rcases fin4_cases (boundaryOrb S' H k₁).2 with hd | hd | hd | hd <;> rw [hd] at hnext_y hRb
    · simp [stepDir, hk₁_y] at hnext_y; omega
    · simp only [rightCell] at hRb; rw [hk₁_y] at hRb; omega
    · simp [stepDir, hk₁_y] at hnext_y; omega
    · exact hd
  have hk₁_q1 : (boundaryOrb S' H (k₁ + 1)).1 1 = (H : ℤ) - 1 := by
    have hnext_y : (boundaryOrb S' H (k₁ + 1)).1 1 =
        ((boundaryOrb S' H k₁).1 + stepDir (boundaryOrb S' H k₁).2) 1 := by
      rw [horb_succ]; dsimp only [nextBoundaryEdge]; split_ifs <;> rfl
    have h3 : stepDir 3 1 = -1 := rfl
    rw [hnext_y, hk₁_dir, Pi.add_apply, hk₁_y, h3]; omega
  let S_0 := (Finset.Icc (k₁ + 1) K_stop).filter fun k ↦ (boundaryOrb S' H k).1 1 = 0
  have hS0_ne : S_0.Nonempty := ⟨K_stop, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by rw [horb_Kstop]; rfl⟩⟩
  let k₂ := S_0.min' hS0_ne
  have hk₂_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp (S_0.min'_mem hS0_ne)).1
  have hk₂_ge : k₁ + 1 ≤ k₂ := hk₂_mem.1; have hk₂_le : k₂ ≤ K_stop := hk₂_mem.2
  have hk₂_y : (boundaryOrb S' H k₂).1 1 = 0 := (Finset.mem_filter.mp (S_0.min'_mem hS0_ne)).2
  have horb_y_pos : ∀ k, k₁ + 1 ≤ k → k < k₂ →
      1 ≤ (boundaryOrb S' H k).1 1 ∧ (boundaryOrb S' H k).1 1 ≤ (H : ℤ) - 1 := by
    intro k hlo hhi
    have hRb := hS'_bounds _ (horb_B k).1
    have hrc := rightCell_bounds_iff (boundaryOrb S' H k).1 (boundaryOrb S' H k).2
    have hk_ne0 : (boundaryOrb S' H k).1 1 ≠ 0 := fun h0 ↦ by
      have := S_0.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, by omega⟩, h0⟩)
      change k₂ ≤ k at this; omega
    have hk_ltH := hk₁_max k (by omega) (by omega); omega
  have he_last_y1 :
      ((boundaryOrb S' H (k₂ - 1)).1 1 = 1 ∧ (boundaryOrb S' H (k₂ - 1)).2 = 3) ∨
        k₂ = k₁ + 1 := by
    by_cases hH1 : H = 1
    · right
      have h0 : (boundaryOrb S' H (k₁ + 1)).1 1 = 0 := by rw [hk₁_q1, hH1]; norm_num
      have := S_0.min'_le (k₁ + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, h0⟩)
      change k₂ ≤ k₁ + 1 at this; omega
    · left
      have hk₂_gt : k₁ + 1 < k₂ := by
        by_contra hle; rw [show k₂ = k₁ + 1 by omega, hk₁_q1] at hk₂_y; omega
      have hpos := horb_y_pos (k₂ - 1) (by omega) (by omega)
      have hstep1 : (boundaryOrb S' H k₂).1 1 =
          ((boundaryOrb S' H (k₂ - 1)).1 + stepDir (boundaryOrb S' H (k₂ - 1)).2) 1 := by
        rw [show k₂ = (k₂ - 1) + 1 by omega, horb_succ]
        dsimp only [nextBoundaryEdge]; split_ifs <;> rfl
      rw [hk₂_y] at hstep1
      rcases fin4_cases (boundaryOrb S' H (k₂ - 1)).2 with hd | hd | hd | hd <;>
        rw [hd] at hstep1 <;> simp only [stepDir, Pi.add_apply, vec2_one] at hstep1 <;>
        omega
  exact ⟨K_stop, k₁, k₂, hk₁_1, by omega, hk₂_le, horb_B, horb_nonneg,
    hk₁_y, hk₁_dir, hk₁_q1, hk₂_y, horb_y_pos, he_last_y1⟩

private lemma boundary_tb_crossing_of_leftWall {W H : ℕ} (hH : 1 ≤ H)
    (S' : Finset (Fin 2 → ℤ))
    (hS'_bounds : ∀ v ∈ S', -1 ≤ v 0 ∧ v 0 ≤ (W : ℤ) - 2 ∧ 0 ≤ v 1 ∧ v 1 < (H : ℤ))
    (hS'_leftWall : ∀ y : ℤ, ![-1, y] ∈ S' ↔ 0 ≤ y ∧ y < (H : ℤ)) :
    ∃ q : List (Fin 2 → ℤ),
      IsBoxLatticeTBCrossing W H (fun z ↦ z ∉ S' ∧ ∃ u ∈ S', intLInfDist u z ≤ 1) q := by
  classical
  obtain ⟨K_stop, k₁, k₂, hk₁_1, hk₁₂, hk₂_le, horb_B, horb_nonneg,
    hk₁_y, hk₁_dir, hk₁_q1, hk₂_y, horb_y_pos, he_last_y1⟩ :=
    boundaryOrb_tb_window hH S' hS'_bounds hS'_leftWall
  have horb_succ : ∀ k, boundaryOrb S' H (k + 1) = nextBoundaryEdge S' (boundaryOrb S' H k) :=
    fun k ↦ Function.iterate_succ_apply' (nextBoundaryEdge S') k _
  let Q : (Fin 2 → ℤ) → Prop := fun z ↦ z ∉ S' ∧ ∃ u ∈ S', intLInfDist u z ≤ 1
  let R : Set (Fin 2 → ℤ) := {x : Fin 2 → ℤ | x ∈ inBox W H ∧ Q x}
  have hcell_R : ∀ k, k₁ ≤ k → k ≤ k₂ - 1 →
      leftCell (boundaryOrb S' H k).1 (boundaryOrb S' H k).2 ∈ R := by
    intro k hk_lo hk_hi
    have hBk := horb_B k; have hRb := hS'_bounds _ hBk.1
    have hnn := horb_nonneg k (by omega) (by omega)
    have hbox : leftCell (boundaryOrb S' H k).1 (boundaryOrb S' H k).2 ∈ inBox W H := by
      by_cases hk_first : k = k₁
      · subst hk_first; rw [hk₁_dir] at hRb ⊢
        simp only [leftCell, rightCell, Pi.add_apply, vec2_zero, vec2_one,
          mem_inBox_iff] at hRb ⊢
        omega
      · by_cases hk_last : k = k₂ - 1
        · rcases he_last_y1 with ⟨hy1, hdir⟩ | hEq
          · rw [hk_last, hdir] at hRb ⊢
            simp only [leftCell, rightCell, Pi.add_apply, vec2_zero, vec2_one,
              mem_inBox_iff] at hRb ⊢; omega
          · omega
        · have hy_mid := horb_y_pos k (by omega) (by omega)
          rcases fin4_cases (boundaryOrb S' H k).2 with hd | hd | hd | hd <;>
            rw [hd] at hRb hBk hnn ⊢ <;>
            simp only [leftCell, rightCell, stepDir, Pi.add_apply, vec2_zero, vec2_one,
              mem_inBox_iff] at hRb hnn ⊢ <;> try omega
          have hx0 : (boundaryOrb S' H k).1 0 ≠ 0 := fun h0 ↦ hBk.2 (by
            rw [show leftCell (boundaryOrb S' H k).1 1 = ![-1, (boundaryOrb S' H k).1 1] from
              vec2_eq_iff.mpr ⟨by simp [leftCell, h0], by simp [leftCell]⟩]
            exact (hS'_leftWall _).mpr ⟨by omega, by omega⟩)
          omega
    exact ⟨hbox, hBk.2, rightCell (boundaryOrb S' H k).1 (boundaryOrb S' H k).2,
      hBk.1, dist_rightCell_leftCell _ _⟩
  have hwalk_seg : ∀ k (hk_lo : k₁ ≤ k) (hk_hi : k < k₂ - 1),
      ((intLatticeGraph 2).induce R).Reachable
        ⟨leftCell (boundaryOrb S' H k).1 (boundaryOrb S' H k).2, hcell_R k hk_lo (by omega)⟩
        ⟨leftCell (boundaryOrb S' H (k + 1)).1 (boundaryOrb S' H (k + 1)).2,
          hcell_R (k + 1) (by omega) (by omega)⟩ := by
    intro k hk_lo hk_hi
    have hstep := horb_succ k; have hBk := horb_B k
    dsimp only [nextBoundaryEdge] at hstep; split_ifs at hstep with hfl hfr
    · have heq_cell : leftCell (boundaryOrb S' H (k + 1)).1 (boundaryOrb S' H (k + 1)).2 =
          leftCell (boundaryOrb S' H k).1 (boundaryOrb S' H k).2 := by
        rw [hstep]; exact leftCell_turnLeft _ _
      have hsub : (⟨leftCell (boundaryOrb S' H (k + 1)).1 (boundaryOrb S' H (k + 1)).2,
            hcell_R (k + 1) (by omega) (by omega)⟩ : R) =
          ⟨leftCell (boundaryOrb S' H k).1 (boundaryOrb S' H k).2,
            hcell_R k hk_lo (by omega)⟩ := Subtype.ext heq_cell
      rw [hsub]
    · have heq : leftCell (boundaryOrb S' H (k + 1)).1 (boundaryOrb S' H (k + 1)).2 =
          leftCell ((boundaryOrb S' H k).1 + stepDir (boundaryOrb S' H k).2)
            (boundaryOrb S' H k).2 := by rw [hstep]
      refine Adj.reachable ?_
      change (intLatticeGraph 2).Adj
        (leftCell (boundaryOrb S' H k).1 (boundaryOrb S' H k).2)
        (leftCell (boundaryOrb S' H (k + 1)).1 (boundaryOrb S' H (k + 1)).2)
      rw [heq]; exact adj_leftCell_frontLeft _ _
    · let q := (boundaryOrb S' H k).1 + stepDir (boundaryOrb S' H k).2
      let fl := leftCell q (boundaryOrb S' H k).2
      have hEq : leftCell (boundaryOrb S' H (k + 1)).1 (boundaryOrb S' H (k + 1)).2 =
          rightCell q (boundaryOrb S' H k).2 := by rw [hstep]; exact leftCell_turnRight _ _
      have hnn := horb_nonneg k (by omega) (by omega); have hRb := hS'_bounds _ hBk.1
      have hq_y := horb_y_pos (k + 1) (by omega) (by omega)
      have hq_eq : (boundaryOrb S' H (k + 1)).1 = q := by rw [hstep]
      rw [hq_eq] at hq_y
      have hfl_box : fl ∈ inBox W H := by
        dsimp only [fl, q] at hq_y ⊢
        rcases fin4_cases (boundaryOrb S' H k).2 with hd | hd | hd | hd <;>
          rw [hd] at hRb hBk hfl hnn hq_y ⊢ <;>
          simp only [leftCell, rightCell, stepDir, Pi.add_apply, vec2_zero, vec2_one,
            mem_inBox_iff] at hRb hnn hq_y ⊢ <;> try omega
        · have hx0 : (boundaryOrb S' H k).1 0 ≠ 0 := fun h0 ↦ hBk.2 (by
            rw [show leftCell (boundaryOrb S' H k).1 1 = ![-1, (boundaryOrb S' H k).1 1] from
              vec2_eq_iff.mpr ⟨by simp only [leftCell, Pi.add_apply, vec2_zero]; omega,
                by simp only [leftCell, Pi.add_apply, vec2_one, add_zero]⟩]
            exact (hS'_leftWall _).mpr ⟨by omega, by omega⟩)
          omega
        · have hq0 : (boundaryOrb S' H k).1 0 + -1 ≠ 0 := fun h0 ↦ hfl (by
            rw [show leftCell ((boundaryOrb S' H k).1 + stepDir 2) 2 =
                ![-1, (boundaryOrb S' H k).1 1 - 1] from
              vec2_eq_iff.mpr ⟨by simp only [stepDir, leftCell, Pi.add_apply, vec2_zero]; omega,
                by simp only [stepDir, leftCell, Pi.add_apply, vec2_one]; ring⟩]
            exact (hS'_leftWall _).mpr ⟨by omega, by omega⟩)
          omega
      have hfl_R : fl ∈ R := ⟨hfl_box, hfl,
        rightCell (boundaryOrb S' H k).1 (boundaryOrb S' H k).2,
        hBk.1, dist_rightCell_frontLeft _ _⟩
      have hadj1 : ((intLatticeGraph 2).induce R).Adj
          ⟨leftCell (boundaryOrb S' H k).1 (boundaryOrb S' H k).2, hcell_R k hk_lo (by omega)⟩
          ⟨fl, hfl_R⟩ := adj_leftCell_frontLeft _ _
      have hadj2 : ((intLatticeGraph 2).induce R).Adj ⟨fl, hfl_R⟩
          ⟨leftCell (boundaryOrb S' H (k + 1)).1 (boundaryOrb S' H (k + 1)).2,
            hcell_R (k + 1) (by omega) (by omega)⟩ := by
        change (intLatticeGraph 2).Adj fl
          (leftCell (boundaryOrb S' H (k + 1)).1 (boundaryOrb S' H (k + 1)).2)
        rw [hEq]; exact adj_frontLeft_frontRight _ _
      exact hadj1.reachable.trans hadj2.reachable
  have hreach_end : ((intLatticeGraph 2).induce R).Reachable
      ⟨leftCell (boundaryOrb S' H k₁).1 (boundaryOrb S' H k₁).2, hcell_R k₁ le_rfl (by omega)⟩
      ⟨leftCell (boundaryOrb S' H (k₂ - 1)).1 (boundaryOrb S' H (k₂ - 1)).2,
        hcell_R (k₂ - 1) (by omega) le_rfl⟩ := by
    have hrec : ∀ (m : ℕ) (hm : k₁ + m ≤ k₂ - 1), ((intLatticeGraph 2).induce R).Reachable
        ⟨leftCell (boundaryOrb S' H k₁).1 (boundaryOrb S' H k₁).2, hcell_R k₁ le_rfl (by omega)⟩
        ⟨leftCell (boundaryOrb S' H (k₁ + m)).1 (boundaryOrb S' H (k₁ + m)).2,
          hcell_R (k₁ + m) (by omega) (by omega)⟩ := by
      intro m; induction m with
      | zero => intro _; exact Reachable.rfl
      | succ m ih =>
        intro hm; exact (ih (by omega)).trans (hwalk_seg (k₁ + m) (by omega) (by omega))
    exact reachable_induce_congr (by rw [show k₁ + (k₂ - 1 - k₁) = k₂ - 1 by omega])
      (hrec (k₂ - 1 - k₁) (by omega))
  obtain ⟨w_ind⟩ := hreach_end
  have hw_mem : ∀ z ∈ (w_ind.map (Embedding.induce R).toHom).support, z ∈ R := by
    intro z hz; rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨⟨z', hz'⟩, _, rfl⟩ := hz; exact hz'
  obtain ⟨l, hne, hnd, hmem, hc, hh, hl⟩ :=
    bypass_list_properties (w_ind.map (Embedding.induce R).toHom) hw_mem
  refine ⟨l, hne, hnd, hmem, hc, ?_, ?_⟩
  · rw [hh]
    change leftCell (boundaryOrb S' H k₁).1 (boundaryOrb S' H k₁).2 1 = (H : ℤ) - 1
    rw [hk₁_dir]; simp only [leftCell, Pi.add_apply, vec2_one, hk₁_y]; omega
  · rw [hl]
    change leftCell (boundaryOrb S' H (k₂ - 1)).1 (boundaryOrb S' H (k₂ - 1)).2 1 = 0
    rcases he_last_y1 with ⟨hy1, hdir⟩ | hEq
    · rw [hdir]; simp only [leftCell, Pi.add_apply, vec2_one, hy1]; omega
    · have hH1 : H = 1 := by
        have : (boundaryOrb S' H (k₁ + 1)).1 1 = 0 := by rw [← hEq, hk₂_y]
        rw [hk₁_q1] at this; omega
      rw [show k₂ - 1 = k₁ by omega, hk₁_dir]
      simp only [leftCell, Pi.add_apply, vec2_one]; rw [hk₁_y, hH1]; norm_num

/-- **Planar Grid Crossing Duality**: on `[0, W) × [0, H)` (`W, H ≥ 1`), every Boolean coloring
admits either a simple `8`-connected (`mooreLatticeGraph 2`) left-to-right `true` crossing or a
simple `4`-connected (`intLatticeGraph 2`) top-to-bottom `false` crossing. -/
theorem exists_mooreLR_or_latticeTB {W H : ℕ} (hW : 1 ≤ W) (hH : 1 ≤ H)
    (P : (Fin 2 → ℤ) → Bool) :
    (∃ p, IsBoxMooreLRCrossing W H (fun v ↦ P v = true) p) ∨
      (∃ q, IsBoxLatticeTBCrossing W H (fun v ↦ P v = false) q) := by
  classical
  by_cases hLR : ∃ p, IsBoxMooreLRCrossing W H (fun v ↦ P v = true) p
  · exact Or.inl hLR
  right
  let G8 := (mooreLatticeGraph 2).induce {x : Fin 2 → ℤ | x ∈ inBox W H ∧ P x = true}
  let inS' : (Fin 2 → ℤ) → Prop := fun v ↦
    (v 0 = -1 ∧ 0 ≤ v 1 ∧ v 1 < (H : ℤ)) ∨
      ∃ (hv : v ∈ inBox W H ∧ P v = true) (u₀ : Fin 2 → ℤ) (hu₀ : u₀ ∈ inBox W H ∧ P u₀ = true),
        u₀ 0 = 0 ∧ G8.Reachable ⟨u₀, hu₀⟩ ⟨v, hv⟩
  let S' : Finset (Fin 2 → ℤ) :=
    ((Finset.Ico (-1 : ℤ) W ×ˢ Finset.Ico (0 : ℤ) H).image fun p ↦ ![p.1, p.2]).filter inS'
  have hS'_mem : ∀ v, v ∈ S' ↔ inS' v := by
    intro v; rw [Finset.mem_filter, Finset.mem_image]
    refine ⟨fun h ↦ h.2, fun hv ↦ ⟨⟨(v 0, v 1), Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ?_,
      Finset.mem_Ico.mpr ?_⟩, vec2_eq_iff.mpr ⟨rfl, rfl⟩⟩, hv⟩⟩
    · rcases hv with ⟨h0, _⟩ | ⟨⟨hbx, _⟩, _⟩
      · omega
      · rw [mem_inBox_iff] at hbx; omega
    · rcases hv with ⟨_, h1, h2⟩ | ⟨⟨hbx, _⟩, _⟩
      · exact ⟨h1, h2⟩
      · rw [mem_inBox_iff] at hbx; exact ⟨hbx.2.2.1, hbx.2.2.2⟩
  have hS'_bounds : ∀ v ∈ S', -1 ≤ v 0 ∧ v 0 ≤ (W : ℤ) - 2 ∧ 0 ≤ v 1 ∧ v 1 < (H : ℤ) := by
    intro v hv
    rcases (hS'_mem v).mp hv with ⟨h0, h1, h2⟩ | ⟨hv_box, u₀, hu₀, hu₀0, ⟨w⟩⟩
    · omega
    · have hnotW : v 0 ≠ (W : ℤ) - 1 := fun hEq ↦ by
        let w' : (mooreLatticeGraph 2).Walk u₀ v := w.map (Embedding.induce _).toHom
        have hw'_mem : ∀ z ∈ w'.support, z ∈ inBox W H ∧ P z = true := fun z hz ↦ by
          change z ∈ (w.map (Embedding.induce _).toHom).support at hz
          rw [Walk.support_map, List.mem_map] at hz; obtain ⟨⟨z', hz'⟩, _, rfl⟩ := hz; exact hz'
        obtain ⟨l, hne, hnd, hmem, hc, hh, hl⟩ := bypass_list_properties w' hw'_mem
        exact hLR ⟨l, hne, hnd, hmem, hc, by rw [hh, hu₀0], by rw [hl, hEq]⟩
      have hbx := hv_box.1; rw [mem_inBox_iff] at hbx; omega
  have hfalse_of_notMem : ∀ {u v : Fin 2 → ℤ},
      u ∈ S' → v ∈ inBox W H → intLInfDist u v ≤ 1 → v ∉ S' → P v = false := by
    intro u v hu hv_box hdist hv_not; by_contra htrue
    have hPt : P v = true := Bool.eq_true_of_not_eq_false htrue
    apply hv_not; rw [hS'_mem]; right
    rcases (hS'_mem u).mp hu with ⟨hu0, _⟩ | ⟨hu_box, u₀, hu₀, hu₀0, hreach⟩
    · have := (intLInfDist_le_iff.mp hdist) 0; have := hv_box.1
      exact ⟨⟨hv_box, hPt⟩, v, ⟨hv_box, hPt⟩, by omega, Reachable.rfl⟩
    · have huv_ne : u ≠ v := fun hEq ↦ hv_not (hEq ▸ hu)
      have hdist1 : intLInfDist u v = 1 :=
        Nat.le_antisymm hdist (Nat.pos_of_ne_zero fun h0 ↦ huv_ne (intLInfDist_eq_zero_iff.mp h0))
      have hadj : G8.Adj ⟨u, hu_box⟩ ⟨v, ⟨hv_box, hPt⟩⟩ := by
        simpa [G8, mooreLatticeGraph_adj] using hdist1
      exact ⟨⟨hv_box, hPt⟩, u₀, hu₀, hu₀0, hreach.trans hadj.reachable⟩
  have hS'_leftWall : ∀ y : ℤ, (![(-1 : ℤ), y] : Fin 2 → ℤ) ∈ S' ↔ 0 ≤ y ∧ y < (H : ℤ) := by
    intro y; rw [hS'_mem]; refine ⟨?_, fun hy ↦ Or.inl ⟨rfl, hy⟩⟩
    rintro (⟨_, hy⟩ | ⟨⟨hbx, _⟩, _⟩)
    · exact hy
    · exfalso; have := hbx.1; rw [vec2_zero] at this; omega
  obtain ⟨q, hne, hnd, hmem, hc, hh, hl⟩ :=
    boundary_tb_crossing_of_leftWall hH S' hS'_bounds hS'_leftWall
  exact ⟨q, hne, hnd, fun z hz ↦ let ⟨hbx, hz_not, u, hu, hdist⟩ := hmem z hz
    ⟨hbx, hfalse_of_notMem hu hbx hdist hz_not⟩, hc, hh, hl⟩

/-- **Crossing Duality (4-LR vs 8-TB)**: any `4`-connected left-to-right crossing and any
`8`-connected top-to-bottom crossing of `[0, W) × [0, H)` share a vertex. -/
theorem not_disjoint_latticeLR_mooreTB {W H : ℕ} {P Q : (Fin 2 → ℤ) → Prop}
    {p q : List (Fin 2 → ℤ)}
    (hp : IsBoxLatticeLRCrossing W H P p) (hq : IsBoxMooreTBCrossing W H Q q) :
    ∃ z, z ∈ p ∧ z ∈ q := by
  classical
  by_contra hdisj; push Not at hdisj
  obtain ⟨hne_p, _, hp_mem, hp_chain, hp_head, hp_last⟩ := hp
  obtain ⟨hne_q, _, hq_mem, hq_chain, hq_head, hq_last⟩ := hq
  let u₀ := p.head hne_p; let u₁ := p.getLast hne_p
  have hu₀_box := (hp_mem u₀ (List.head_mem hne_p)).1
  have hu₁_box := (hp_mem u₁ (List.getLast_mem hne_p)).1
  rw [mem_inBox_iff] at hu₀_box hu₁_box
  have hW : 1 ≤ W := by omega
  have hH : 1 ≤ H := by omega
  obtain ⟨wp, hwp_supp⟩ := walkOfIsChain p hne_p hp_chain
  let v₁ : Fin 2 → ℤ := ![W, u₁ 1]; let v₂ : Fin 2 → ℤ := ![W, -1]
  let v₃ : Fin 2 → ℤ := ![-1, -1]; let v₄ : Fin 2 → ℤ := ![-1, u₀ 1]
  have h_u1_v1 : (intLatticeGraph 2).Adj u₁ v₁ := by
    refine intLatticeGraph_adj_of_coord_diff (Or.inr ⟨?_, rfl⟩)
    simp only [v₁, u₁, vec2_zero, hp_last]; omega
  let n₁ : ℕ := (u₁ 1 + 1).toNat; let n₂ : ℕ := W + 1; let n₃ : ℕ := (u₀ 1 + 1).toNat
  have h_v1_v2 : v₁ + intAxisPoint 2 1 (-1 * n₁) = v₂ := by rw [vec2_eq_iff]; simp [v₁, v₂]; omega
  have h_v2_v3 : v₂ + intAxisPoint 2 0 (-1 * n₂) = v₃ := by rw [vec2_eq_iff]; simp [v₂, v₃]; omega
  have h_v3_v4 : v₃ + intAxisPoint 2 1 (1 * n₃) = v₄ := by rw [vec2_eq_iff]; simp [v₃, v₄]; omega
  have h_v4_u0 : (intLatticeGraph 2).Adj v₄ u₀ := by
    refine intLatticeGraph_adj_of_coord_diff (Or.inr ⟨?_, rfl⟩)
    simp only [v₄, u₀, vec2_zero, hp_head]; decide
  let w₃ := (straightWalk v₃ 1 1 (Or.inl rfl) n₃).copy rfl h_v3_v4 |>.append
    (Walk.cons h_v4_u0 Walk.nil)
  let w₂ := (straightWalk v₂ 0 (-1) (Or.inr rfl) n₂).copy rfl h_v2_v3 |>.append w₃
  let w₁ := (straightWalk v₁ 1 (-1) (Or.inr rfl) n₁).copy rfl h_v1_v2 |>.append w₂
  let w_ext : (intLatticeGraph 2).Walk u₁ u₀ := Walk.cons h_u1_v1 w₁
  let w : (intLatticeGraph 2).Walk u₀ u₀ := wp.append w_ext
  let C : Finset (Sym2 (Fin 2 → ℤ)) := walkEdgeXor w
  obtain ⟨F, hCF⟩ := exists_planarSquareBoundary_eq_of_even_edges C
    (fun _ he ↦ w.edges_subset_edgeSet (walkEdgeXor_subset_edges w he))
    (fun v ↦ (even_card_filter_walkEdgeXor_iff w v).mpr Iff.rfl)
  have hw_ext_prop : ∀ z ∈ w_ext.support,
      (z = u₁ ∨ z = u₀ ∨ z 0 = (W : ℤ) ∨ z 0 = -1 ∨ z 1 = -1) ∧
        (-1 ≤ z 1 ∧ z 1 ≤ (H : ℤ) - 1) := by
    intro z hz; dsimp only [w_ext, w₁, w₂, w₃] at hz
    rw [Walk.support_cons, List.mem_cons, Walk.mem_support_append_iff] at hz
    rcases hz with rfl | h1 | hzw2
    · exact ⟨Or.inl rfl, by omega, by omega⟩
    · rw [Walk.support_copy] at h1; obtain ⟨k, hk, rfl⟩ := mem_support_straightWalk _ n₁ h1
      simp only [v₁, Pi.add_apply, vec2_zero, vec2_one, intAxisPoint_apply]
      exact ⟨Or.inr (Or.inr (Or.inl (by simp))), by split_ifs <;> omega⟩
    · rw [Walk.mem_support_append_iff] at hzw2; rcases hzw2 with h2 | hzw3
      · rw [Walk.support_copy] at h2; obtain ⟨k, hk, rfl⟩ := mem_support_straightWalk _ n₂ h2
        simp only [v₂, Pi.add_apply, vec2_zero, vec2_one, intAxisPoint_apply]
        exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (by simp)))), by split_ifs <;> omega⟩
      · rw [Walk.mem_support_append_iff] at hzw3; rcases hzw3 with h3 | h4
        · rw [Walk.support_copy] at h3; obtain ⟨k, hk, rfl⟩ := mem_support_straightWalk _ n₃ h3
          simp only [v₃, Pi.add_apply, vec2_zero, vec2_one, intAxisPoint_apply]
          exact ⟨Or.inr (Or.inr (Or.inr (Or.inl (by simp)))), by split_ifs <;> omega⟩
        · rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at h4
          rcases h4 with rfl | rfl
          · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by simp [v₄]; omega⟩
          · exact ⟨Or.inr (Or.inl rfl), by omega⟩
  have hq_disj : ∀ z ∈ ({v | v ∈ q} : Set (Fin 2 → ℤ)), ∀ e ∈ planarSquareBoundary F, z ∉ e := by
    intro z hz e he hze; rw [← hCF] at he
    have hz_supp := Walk.mem_support_of_mem_edges (walkEdgeXor_subset_edges w he) hze
    have hz_box := (hq_mem z hz).1; rw [mem_inBox_iff] at hz_box
    rcases (wp.mem_support_append_iff w_ext).mp hz_supp with hzp | hzw
    · exact hdisj z (hwp_supp ▸ hzp) hz
    · rcases (hw_ext_prop z hzw).1 with rfl | rfl | hW' | hm1 | hy1
      · exact hdisj _ (List.getLast_mem hne_p) hz
      · exact hdisj _ (List.head_mem hne_p) hz
      · omega
      · omega
      · omega
  have hq_star : ((intStarGraph 2).induce {v | v ∈ q}).Preconnected := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨wq, hwq_supp⟩ := walkOfIsChain q hne_q
      (hq_chain.imp fun _ _ hadj ↦ (mooreLatticeGraph_adj_iff_intStarGraph_adj 2 _ _).mp hadj)
    let wq_ind := wq.induce {v | v ∈ q} fun z hz ↦ hwq_supp ▸ hz
    have ha_mem : ⟨a, ha⟩ ∈ wq_ind.support := by
      rw [Walk.support_induce, List.mem_attachWith]; change a ∈ wq.support; rw [hwq_supp]; exact ha
    have hb_mem : ⟨b, hb⟩ ∈ wq_ind.support := by
      rw [Walk.support_induce, List.mem_attachWith]; change b ∈ wq.support; rw [hwq_supp]; exact hb
    exact (wq_ind.takeUntil ⟨a, ha⟩ ha_mem).reachable.symm.trans
      (wq_ind.takeUntil ⟨b, hb⟩ hb_mem).reachable
  let v_top := q.head hne_q; let v_bot := q.getLast hne_q
  have hv_top_q : v_top ∈ q := List.head_mem hne_q
  have hv_bot_q : v_bot ∈ q := List.getLast_mem hne_q
  let sq_top : Fin 2 → ℤ := v_top; let sq_bot : Fin 2 → ℤ := ![v_bot 0, -1]
  have hconst := mem_iff_of_starPreconnected_disjoint_planarSquareBoundary (q₁ := sq_top)
    (q₂ := sq_bot) hq_star hq_disj hv_top_q hv_bot_q
    (fun i ↦ by rcases fin2_cases i with rfl | rfl <;> dsimp only [sq_top] <;> omega)
    (fun i ↦ by
      rcases fin2_cases i with rfl | rfl <;>
        simp only [sq_bot, v_bot, vec2_zero, vec2_one, hq_last] <;> omega)
  have hw_y_bounds : ∀ z ∈ w.support, -1 ≤ z 1 ∧ z 1 ≤ (H : ℤ) - 1 := fun z hz ↦ by
    rcases (wp.mem_support_append_iff w_ext).mp hz with hzp | hzw
    · rw [hwp_supp] at hzp; have hb := (hp_mem z hzp).1; rw [mem_inBox_iff] at hb; omega
    · exact (hw_ext_prop z hzw).2
  have hhoriz_not_mem : ∀ x y : ℤ, y ≤ -2 ∨ (H : ℤ) ≤ y →
      s(![x, y], ![x, y] + intAxisPoint 2 0 1) ∉ planarSquareBoundary F := fun x y hy he ↦ by
    rw [← hCF] at he
    have hbd := hw_y_bounds _ (w.fst_mem_support_of_mem_edges (walkEdgeXor_subset_edges w he))
    simp only [vec2_one] at hbd; omega
  have hnot_top : sq_top ∉ F := by
    have hstep_up : ∀ m : ℕ, sq_top ∈ F ↔ sq_top + intAxisPoint 2 1 (m : ℤ) ∈ F := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        have hEq : sq_top + intAxisPoint 2 1 ((m + 1 : ℕ) : ℤ) =
            ![sq_top 0, sq_top 1 + ((m + 1 : ℕ) : ℤ)] := vec2_eq_iff.mpr ⟨by simp, by simp⟩
        have hy_ge : (H : ℤ) ≤ sq_top 1 + ((m + 1 : ℕ) : ℤ) := by
          simp only [sq_top, v_top, hq_head]; omega
        have hnot := hhoriz_not_mem (sq_top 0) (sq_top 1 + ((m + 1 : ℕ) : ℤ)) (Or.inr hy_ge)
        rw [← hEq, mem_planarSquareBoundary_horiz_iff] at hnot
        have hsub : sq_top + intAxisPoint 2 1 ((m + 1 : ℕ) : ℤ) - intAxisPoint 2 1 1 =
            sq_top + intAxisPoint 2 1 (m : ℤ) := vec2_eq_iff.mpr ⟨by simp, by simp [add_sub_assoc]⟩
        rw [hsub] at hnot; exact ih.trans (by tauto)
    obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ q ∈ F, q 1 < (R : ℤ) :=
      ⟨(F.sup fun q ↦ (q 1).toNat) + 1, fun q hq ↦ by
        have := Finset.le_sup (f := fun q : Fin 2 → ℤ ↦ (q 1).toNat) hq; omega⟩
    intro hmem
    have := hR _ ((hstep_up (R + H)).mp hmem)
    simp only [sq_top, v_top, Pi.add_apply, intAxisPoint_apply_self, hq_head] at this; omega
  have h_bot_below_not : ![v_bot 0, (-2 : ℤ)] ∉ F := by
    have hstep_dn : ∀ m : ℕ, ![v_bot 0, (-2 : ℤ)] ∈ F ↔
        ![v_bot 0, (-2 : ℤ) - (m : ℤ)] ∈ F := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        have hnot := hhoriz_not_mem (v_bot 0) (-2 - (m : ℤ)) (Or.inl (by omega))
        rw [mem_planarSquareBoundary_horiz_iff] at hnot
        have hsub : ![v_bot 0, (-2 : ℤ) - (m : ℤ)] - intAxisPoint 2 1 1 =
            ![v_bot 0, (-2 : ℤ) - ((m + 1 : ℕ) : ℤ)] := vec2_eq_iff.mpr ⟨by simp, by simp; ring⟩
        rw [hsub] at hnot; exact ih.trans (by tauto)
    obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ q ∈ F, -(R : ℤ) < q 1 :=
      ⟨(F.sup fun q ↦ (-q 1).toNat) + 1, fun q hq ↦ by
        have := Finset.le_sup (f := fun q : Fin 2 → ℤ ↦ (-q 1).toNat) hq; omega⟩
    intro hmem
    have := hR _ ((hstep_dn R).mp hmem)
    simp only [vec2_one] at this; omega
  let x_b := v_bot 0
  let e_b : Sym2 (Fin 2 → ℤ) := s(![x_b, -1], ![x_b, -1] + intAxisPoint 2 0 1)
  have hx_b_box := (hq_mem v_bot hv_bot_q).1
  have he_b_mem : e_b ∈ planarSquareBoundary F := by
    rw [← hCF]; change e_b ∈ walkEdgeXor w
    have hnot_wp : e_b ∉ walkEdgeXor wp := fun he ↦ by
      have hz := wp.fst_mem_support_of_mem_edges (walkEdgeXor_subset_edges wp he)
      rw [hwp_supp] at hz; have := (hp_mem _ hz).1.2.2.1; simp only [vec2_one] at this; omega
    have he_b_not_w1 : e_b ∉ walkEdgeXor
        ((straightWalk v₁ 1 (-1) (Or.inr rfl) n₁).copy rfl h_v1_v2) := fun he ↦ by
      have hz := Walk.fst_mem_support_of_mem_edges _ (walkEdgeXor_subset_edges _ he)
      simp only [Walk.support_copy] at hz
      obtain ⟨_, _, hEq⟩ := mem_support_straightWalk _ n₁ hz
      have h0 := congr_fun hEq 0
      simp only [v₁, Pi.add_apply, vec2_zero, intAxisPoint_apply] at h0
      have := hx_b_box.2.1; simp only [x_b] at h0; omega
    have he_b_not_w3 : e_b ∉ walkEdgeXor
        ((straightWalk v₃ 1 1 (Or.inl rfl) n₃).copy rfl h_v3_v4) := fun he ↦ by
      have hz := Walk.fst_mem_support_of_mem_edges _ (walkEdgeXor_subset_edges _ he)
      simp only [Walk.support_copy] at hz
      obtain ⟨_, _, hEq⟩ := mem_support_straightWalk _ n₃ hz
      have h0 := congr_fun hEq 0
      simp only [v₃, Pi.add_apply, vec2_zero, intAxisPoint_apply] at h0
      have := hx_b_box.1; simp only [x_b] at h0; omega
    have he_b_not_v4 : e_b ≠ s(v₄, u₀) := fun hEq ↦ by
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
        [have := congr_fun h1 0; have := congr_fun h2 0] <;>
        simp [e_b, v₄, x_b] at * <;> omega
    have he_b_not_u1 : e_b ≠ s(u₁, v₁) := fun hEq ↦ by
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩ <;>
        [have := congr_fun h2 1; have := congr_fun h1 1] <;>
        simp [e_b, v₁] at * <;> omega
    have he_b_w2 : e_b ∈ walkEdgeXor
        ((straightWalk v₂ 0 (-1) (Or.inr rfl) n₂).copy rfl h_v2_v3) := by
      rw [walkEdgeXor_copy]
      have h1 : ![x_b, -1] = ![(W : ℤ) - ((W - 1 - x_b) + 1), -1] :=
        vec2_eq_iff.mpr ⟨by simp only [vec2_zero]; ring, rfl⟩
      have h2 : ![x_b, -1] + intAxisPoint 2 0 1 = ![(W : ℤ) - (W - 1 - x_b), -1] :=
        vec2_eq_iff.mpr ⟨by simp only [Pi.add_apply, vec2_zero, intAxisPoint_apply_self]; ring,
          by simp⟩
      change s(![x_b, -1], ![x_b, -1] + intAxisPoint 2 0 1) ∈ _
      rw [congrArg₂ Sym2.mk h1 h2]
      exact mem_walkEdgeXor_straightWalk_horiz W n₂ (W - 1 - x_b)
        (by have := hx_b_box.2.1; omega) (by have := hx_b_box.1; simp [n₂]; omega)
    have h_in_w3 : e_b ∉ walkEdgeXor w₃ := by
      dsimp only [w₃]; rw [walkEdgeXor_append, walkEdgeXor_cons, walkEdgeXor_nil,
        Finset.mem_symmDiff, Finset.mem_symmDiff, Finset.mem_singleton]
      simp [he_b_not_w3, he_b_not_v4]
    have h_in_w2 : e_b ∈ walkEdgeXor w₂ := by
      dsimp only [w₂]; rw [walkEdgeXor_append, Finset.mem_symmDiff]; exact Or.inl ⟨he_b_w2, h_in_w3⟩
    have h_in_w1 : e_b ∈ walkEdgeXor w₁ := by
      dsimp only [w₁]; rw [walkEdgeXor_append, Finset.mem_symmDiff]
      exact Or.inr ⟨h_in_w2, he_b_not_w1⟩
    have h_in_ext : e_b ∈ walkEdgeXor w_ext := by
      dsimp only [w_ext]; rw [walkEdgeXor_cons, Finset.mem_symmDiff, Finset.mem_singleton]
      exact Or.inr ⟨h_in_w1, he_b_not_u1⟩
    rw [show w = wp.append w_ext from rfl, walkEdgeXor_append, Finset.mem_symmDiff]
    exact Or.inr ⟨h_in_ext, hnot_wp⟩
  rw [mem_planarSquareBoundary_horiz_iff] at he_b_mem
  have hsub_bot : ![x_b, -1] - intAxisPoint 2 1 1 = ![v_bot 0, (-2 : ℤ)] :=
    vec2_eq_iff.mpr ⟨by simp [x_b], by simp⟩
  rw [hsub_bot] at he_b_mem
  exact hnot_top (hconst.mpr (he_b_mem.mpr h_bot_below_not))

/-- **Moore Crossing Touching Lemma**: any `8`-connected left-to-right crossing `p` and any
`8`-connected top-to-bottom crossing `q` of `[0, W) × [0, H)` satisfy `intLInfDist u v ≤ 1` for
some `u ∈ p` and `v ∈ q`. -/
theorem mooreLR_touches_mooreTB {W H : ℕ} {P Q : (Fin 2 → ℤ) → Prop}
    {p q : List (Fin 2 → ℤ)}
    (hp : IsBoxMooreLRCrossing W H P p) (hq : IsBoxMooreTBCrossing W H Q q) :
    ∃ u ∈ p, ∃ v ∈ q, intLInfDist u v ≤ 1 := by
  classical
  obtain ⟨hne_p, _, hp_mem, hp_chain, hp_head, hp_last⟩ := hp
  let R : Set (Fin 2 → ℤ) := {z : Fin 2 → ℤ | z ∈ inBox W H ∧ ∃ u ∈ p, intLInfDist u z ≤ 1}
  have hwalk : ∀ (l : List (Fin 2 → ℤ)) (hne : l ≠ [])
      (hmem : ∀ z ∈ l, z ∈ inBox W H ∧ z ∈ p), l.IsChain (mooreLatticeGraph 2).Adj →
      ((intLatticeGraph 2).induce R).Walk
        ⟨l.head hne, ⟨(hmem _ (List.head_mem hne)).1, l.head hne,
          (hmem _ (List.head_mem hne)).2, by simp⟩⟩
        ⟨l.getLast hne, ⟨(hmem _ (List.getLast_mem hne)).1, l.getLast hne,
          (hmem _ (List.getLast_mem hne)).2, by simp⟩⟩ := by
    intro l; induction l with
    | nil => intro hne; exact False.elim (hne rfl)
    | cons a t ih =>
      intro hne hmem hc; cases t with
      | nil => exact Walk.nil
      | cons b t' =>
        have h1 : (mooreLatticeGraph 2).Adj a b := (List.isChain_cons_cons.mp hc).1
        have h_rest := ih (List.cons_ne_nil b t')
          (fun z hz ↦ hmem z (List.mem_cons_of_mem a hz)) (List.isChain_cons_cons.mp hc).2
        have ha_p := hmem a List.mem_cons_self
        have hb_p := hmem b (List.mem_cons_of_mem a List.mem_cons_self)
        have hdist : intLInfDist a b = 1 := mooreLatticeGraph_adj.mp h1
        have h0_diff := (intLInfDist_le_iff.mp hdist.le) 0
        have h1_diff := (intLInfDist_le_iff.mp hdist.le) 1
        have hstep_walk : ((intLatticeGraph 2).induce R).Walk
            ⟨a, ⟨ha_p.1, a, ha_p.2, by simp⟩⟩ ⟨b, ⟨hb_p.1, b, hb_p.2, by simp⟩⟩ := by
          by_cases ha0 : a 0 = b 0
          · refine Walk.cons ?_ Walk.nil
            change (intLatticeGraph 2).Adj a b
            exact intLatticeGraph_adj_of_coord_diff (Or.inl ⟨ha0, by
              have : a 1 ≠ b 1 := fun h ↦ h1.ne (vec2_eq_iff.mpr ⟨ha0, h⟩); omega⟩)
          · by_cases ha1 : a 1 = b 1
            · refine Walk.cons ?_ Walk.nil
              change (intLatticeGraph 2).Adj a b
              exact intLatticeGraph_adj_of_coord_diff (Or.inr ⟨by omega, ha1⟩)
            · let m : Fin 2 → ℤ := ![b 0, a 1]
              have hm_R : m ∈ R := ⟨⟨hb_p.1.1, hb_p.1.2.1, ha_p.1.2.2.1, ha_p.1.2.2.2⟩,
                a, ha_p.2, intLInfDist_le_iff.mpr fun i ↦ by
                  rcases fin2_cases i with rfl | rfl <;>
                    simp only [m, vec2_zero, vec2_one] <;> omega⟩
              have hadj1 : ((intLatticeGraph 2).induce R).Adj
                  ⟨a, ⟨ha_p.1, a, ha_p.2, by simp⟩⟩ ⟨m, hm_R⟩ := by
                change (intLatticeGraph 2).Adj a m
                exact intLatticeGraph_adj_of_coord_diff (Or.inr ⟨by simp [m]; omega, rfl⟩)
              have hadj2 : ((intLatticeGraph 2).induce R).Adj
                  ⟨m, hm_R⟩ ⟨b, ⟨hb_p.1, b, hb_p.2, by simp⟩⟩ := by
                change (intLatticeGraph 2).Adj m b
                exact intLatticeGraph_adj_of_coord_diff (Or.inl ⟨rfl, by simp [m]; omega⟩)
              exact Walk.cons hadj1 (Walk.cons hadj2 Walk.nil)
        exact hstep_walk.append h_rest
  let w_ind := hwalk p hne_p (fun z hz ↦ ⟨(hp_mem z hz).1, hz⟩) hp_chain
  let w : (intLatticeGraph 2).Walk (p.head hne_p) (p.getLast hne_p) :=
    w_ind.map (Embedding.induce R).toHom
  have hw_mem : ∀ z ∈ w.support, z ∈ R := fun z hz ↦ by
    change z ∈ (w_ind.map (Embedding.induce R).toHom).support at hz
    rw [Walk.support_map, List.mem_map] at hz; obtain ⟨⟨z', hz'⟩, _, rfl⟩ := hz; exact hz'
  obtain ⟨l, hne_l, hnd_l, hmem_l, hc_l, hh_l, hl_l⟩ := bypass_list_properties w hw_mem
  have hp' : IsBoxLatticeLRCrossing W H (fun z ↦ ∃ u ∈ p, intLInfDist u z ≤ 1) l :=
    ⟨hne_l, hnd_l, hmem_l, hc_l, by rw [hh_l, hp_head], by rw [hl_l, hp_last]⟩
  obtain ⟨z, hz_l, hz_q⟩ := not_disjoint_latticeLR_mooreTB hp' hq
  obtain ⟨u, hu_p, hu_dist⟩ := (hmem_l z hz_l).2
  exact ⟨u, hu_p, z, hz_q, hu_dist⟩

end CrossingDuality

section CellMooreGraph

/-- Coordinate embedding `Fin N × Fin N → (Fin 2 → ℤ)` mapping cell `(i, j)` to `![i, j]`. -/
def gridCoord (N : ℕ) (ij : Fin N × Fin N) : Fin 2 → ℤ := ![(ij.1 : ℤ), (ij.2 : ℤ)]

theorem gridCoord_def (N : ℕ) (ij : Fin N × Fin N) :
    gridCoord N ij = ![(ij.1 : ℤ), (ij.2 : ℤ)] := by rfl

@[simp]
theorem gridCoord_apply_zero (N : ℕ) (ij : Fin N × Fin N) :
    gridCoord N ij 0 = (ij.1 : ℤ) := by rfl

@[simp]
theorem gridCoord_apply_one (N : ℕ) (ij : Fin N × Fin N) :
    gridCoord N ij 1 = (ij.2 : ℤ) := by rfl

theorem gridCoord_injective (N : ℕ) : Function.Injective (gridCoord N) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have h0 := congr_fun h 0; have h1 := congr_fun h 1
  simp only [gridCoord_apply_zero, gridCoord_apply_one, Nat.cast_inj, Fin.val_inj] at h0 h1
  exact Prod.ext h0 h1

theorem gridCoord_mem_inBox (N : ℕ) (ij : Fin N × Fin N) : gridCoord N ij ∈ inBox N N := by
  simp only [mem_inBox_iff, gridCoord_apply_zero, gridCoord_apply_one]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr ij.1.isLt,
    Int.natCast_nonneg _, Int.ofNat_lt.mpr ij.2.isLt⟩

/-- The `8`-adjacency (Moore) simple graph on the `N × N` grid `Fin N × Fin N`. -/
def cellMooreGraph (N : ℕ) : SimpleGraph (Fin N × Fin N) :=
  (mooreLatticeGraph 2).comap (gridCoord N)

theorem cellMooreGraph_def (N : ℕ) :
    cellMooreGraph N = (mooreLatticeGraph 2).comap (gridCoord N) := by rfl

@[simp]
theorem cellMooreGraph_adj {N : ℕ} {u v : Fin N × Fin N} :
    (cellMooreGraph N).Adj u v ↔ intLInfDist (gridCoord N u) (gridCoord N v) = 1 := by
  rw [cellMooreGraph_def, comap_adj, mooreLatticeGraph_adj]

theorem cellMooreGraph_adj_iff_mooreLatticeGraph {N : ℕ} (u v : Fin N × Fin N) :
    (cellMooreGraph N).Adj u v ↔ (mooreLatticeGraph 2).Adj (gridCoord N u) (gridCoord N v) := by
  rw [cellMooreGraph_def, comap_adj]

theorem cellMooreGraph_adj_iff_abs (N : ℕ) (u v : Fin N × Fin N) :
    (cellMooreGraph N).Adj u v ↔
      u ≠ v ∧ |(u.1 : ℤ) - (v.1 : ℤ)| ≤ 1 ∧ |(u.2 : ℤ) - (v.2 : ℤ)| ≤ 1 := by
  rw [cellMooreGraph_adj_iff_mooreLatticeGraph, mooreLatticeGraph_adj,
    intLInfDist_def, intLInfNorm_def]
  have hsup : (Finset.univ.sup fun i : Fin 2 ↦ ((gridCoord N u - gridCoord N v) i).natAbs) =
      max ((u.1 : ℤ) - (v.1 : ℤ)).natAbs ((u.2 : ℤ) - (v.2 : ℤ)).natAbs := by
    rw [Fin.univ_succ, Finset.sup_cons, Finset.univ_unique, Finset.map_singleton,
      Finset.sup_singleton]
    rfl
  rw [hsup]
  have h1 : (|(u.1 : ℤ) - (v.1 : ℤ)| ≤ 1) ↔ ((u.1 : ℤ) - (v.1 : ℤ)).natAbs ≤ 1 := by
    rcases Int.natAbs_eq ((u.1 : ℤ) - (v.1 : ℤ)) with h | h <;> rw [abs_le] <;> omega
  have h2 : (|(u.2 : ℤ) - (v.2 : ℤ)| ≤ 1) ↔ ((u.2 : ℤ) - (v.2 : ℤ)).natAbs ≤ 1 := by
    rcases Int.natAbs_eq ((u.2 : ℤ) - (v.2 : ℤ)) with h | h <;> rw [abs_le] <;> omega
  have hne : u ≠ v ↔
      ((u.1 : ℤ) - (v.1 : ℤ)).natAbs ≠ 0 ∨ ((u.2 : ℤ) - (v.2 : ℤ)).natAbs ≠ 0 := by
    constructor
    · intro h; by_contra h0; apply h
      push Not at h0
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro h hu; subst hu; simp at h
  rw [h1, h2, hne]
  omega

instance instDecidableRelCellMooreGraphAdj (N : ℕ) :
    DecidableRel (cellMooreGraph N).Adj :=
  fun u v ↦ decidable_of_iff
    (u ≠ v ∧ |(u.1 : ℤ) - (v.1 : ℤ)| ≤ 1 ∧ |(u.2 : ℤ) - (v.2 : ℤ)| ≤ 1)
    (cellMooreGraph_adj_iff_abs N u v).symm

theorem cellMooreGraph_induce_preconnected_iff (N : ℕ) (S : Finset (Fin N × Fin N)) :
    ((cellMooreGraph N).induce (S : Set (Fin N × Fin N))).Preconnected ↔
      ∀ u ∈ S, ∀ v ∈ S, ∃ p : (cellMooreGraph N).Walk u v, ∀ w ∈ p.support, w ∈ S := by
  constructor
  · intro h u hu v hv
    obtain ⟨p⟩ := h ⟨u, hu⟩ ⟨v, hv⟩
    have hmap :
        ∀ w ∈ (p.map (Embedding.induce (S : Set (Fin N × Fin N))).toHom).support, w ∈ S := by
      intro w hw
      rw [Walk.support_map, List.mem_map] at hw
      obtain ⟨x, _, rfl⟩ := hw
      exact x.2
    exact ⟨p.map (Embedding.induce (S : Set (Fin N × Fin N))).toHom, hmap⟩
  · intro h ⟨u, hu⟩ ⟨v, hv⟩
    obtain ⟨p, hp⟩ := h u hu v hv
    exact ⟨p.induce (S : Set (Fin N × Fin N)) hp⟩

end CellMooreGraph

end Papers.arxiv_2112_05641
