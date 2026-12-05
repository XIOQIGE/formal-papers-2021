/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoxu Cen, Jason Li, Danupon Nanongkai,
   Debmalya Panigrahi, Thatchaphol Saranurak, "Minimum Cuts in Directed Graphs via $\sqrt{n}$
   Max-Flows", arXiv:2104.07898, https://arxiv.org/abs/2104.07898. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Digraph.Branching
public import CslibFrontier.Foundations.Combinatorics.WeightedCut
public import CslibFrontier.Foundations.Combinatorics.WeightedCut.MinCutBetween
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Directed Minimum Cuts via $\sqrt{n}$ Max-Flows

This module provides the shared graph-theoretic definitions used across the formalization of
Cen, Li, Nanongkai, Panigrahi, and Saranurak, *Minimum Cuts in Directed Graphs via $\sqrt{n}$
Max-Flows* (`arXiv:2104.07898`):

* Directed cut weights (`cutWeight`), non-trivial cuts (`IsNonTrivialCut`), and global minimum
  cuts (`minCut`, `IsGlobalMinCut`), directly reusing `Cslib.WeightedCut`.
* Rooted $s$-cuts (`IsSCut`), $s$-mincut values (`sMinCutValue`, `sMinCutReal`), and $s$-mincuts
  (`IsSMinCut`, `IsSMinCutReal`) (`main.tex:135-137`), together with the reversal reduction
  `globalMinCut_eq_min_sMinCut_rev` (`main.tex:138`).
* Spanning $s$-arborescences (`IsSArborescence`, reusing `Digraph.IsOutArborescence`) and
  $k$-respecting cuts (`arborescenceCutEdges`, `KRespects`) (`main.tex:141-144`).
* Undirected $\psi$-expanders (`simpleGraphCut`, `IsExpander`) (`main.tex:158-160`).
* Directed edge counts (`edgeCount`), total weights (`totalWeight`), and polynomial weight bounds
  (`PolyBoundedWeights`).
-/

public section

namespace Papers.arxiv_2104_07898

open Cslib.WeightedCut

section Reversal

variable {V : Type*}

/-- Reversed edge weights of a directed graph: `revWeights w u v = w v u`. (`main.tex:138`) -/
@[expose] def revWeights {M : Type*} (w : V → V → M) (u v : V) : M :=
  w v u

@[simp]
theorem revWeights_apply {M : Type*} (w : V → V → M) (u v : V) :
    revWeights w u v = w v u :=
  rfl

@[simp]
theorem revWeights_revWeights {M : Type*} (w : V → V → M) :
    revWeights (revWeights w) = w :=
  rfl

end Reversal

section SCutBasic

variable {V : Type*} [Fintype V]

/-- An `s`-cut is a vertex subset `S` containing `s` and strictly smaller than `V`.
(`main.tex:135-137`) -/
def IsSCut (s : V) (S : Finset V) : Prop :=
  s ∈ S ∧ S ≠ Finset.univ

theorem isSCut_iff {s : V} {S : Finset V} :
    IsSCut s S ↔ s ∈ S ∧ S ≠ Finset.univ :=
  Iff.rfl

instance instDecidableIsSCut [DecidableEq V] (s : V) (S : Finset V) : Decidable (IsSCut s S) :=
  inferInstanceAs (Decidable (s ∈ S ∧ S ≠ Finset.univ))

theorem IsSCut.isNonTrivialCut {s : V} {S : Finset V} (hS : IsSCut s S) :
    IsNonTrivialCut S :=
  ⟨⟨s, hS.1⟩, hS.2⟩

theorem isSCut_singleton (hV : 2 ≤ Fintype.card V) (s : V) :
    IsSCut s ({s} : Finset V) :=
  ⟨Finset.mem_singleton_self s, (isNonTrivialCut_singleton hV s).2⟩

theorem IsSCut.exists_notMem {s : V} {S : Finset V} (hS : IsSCut s S) :
    ∃ t : V, t ∉ S := by
  by_contra h
  push Not at h
  exact hS.2 (Finset.eq_univ_of_forall h)

end SCutBasic

section WeightedDigraphs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A non-trivial cut `S` is a global minimum cut of the weighted digraph `w` if its cut weight
equals `Cslib.WeightedCut.minCut w`. (`main.tex:112-117`) -/
def IsGlobalMinCut (w : V → V → ℕ) (S : Finset V) : Prop :=
  IsNonTrivialCut S ∧ cutWeight w S = minCut w

theorem isGlobalMinCut_iff {w : V → V → ℕ} {S : Finset V} :
    IsGlobalMinCut w S ↔ IsNonTrivialCut S ∧ cutWeight w S = minCut w :=
  Iff.rfl

theorem IsGlobalMinCut.isNonTrivialCut {w : V → V → ℕ} {S : Finset V}
    (hS : IsGlobalMinCut w S) : IsNonTrivialCut S :=
  hS.1

theorem IsGlobalMinCut.cutWeight_eq {w : V → V → ℕ} {S : Finset V}
    (hS : IsGlobalMinCut w S) : cutWeight w S = minCut w :=
  hS.2

theorem IsGlobalMinCut.le_cutWeight {w : V → V → ℕ} {S T : Finset V}
    (hS : IsGlobalMinCut w S) (hT : IsNonTrivialCut T) :
    cutWeight w S ≤ cutWeight w T :=
  hS.2.symm ▸ minCut_le_cutWeight w hT

theorem exists_isGlobalMinCut (hV : 2 ≤ Fintype.card V) (w : V → V → ℕ) :
    ∃ S : Finset V, IsGlobalMinCut w S :=
  exists_minCut_achiever hV w

/-- Cut weight in the reversed digraph equals the cut weight of the complementary set. -/
theorem cutWeight_revWeights {M : Type*} [AddCommMonoid M] (w : V → V → M) (S : Finset V) :
    cutWeight (revWeights w) S = cutWeight w (Finset.univ \ S) := by
  simp only [cutWeight, revWeights, Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)]
  exact Finset.sum_comm

/-- Minimum weight of an `s`-cut in an `ℕ`-weighted digraph. (`main.tex:135-137`) -/
noncomputable def sMinCutValue (w : V → V → ℕ) (s : V) : ℕ :=
  sInf {k | ∃ S : Finset V, IsSCut s S ∧ cutWeight w S = k}

theorem sMinCutValue_le_cutWeight (w : V → V → ℕ) {s : V} {S : Finset V}
    (hS : IsSCut s S) : sMinCutValue w s ≤ cutWeight w S :=
  Nat.sInf_le ⟨S, hS, rfl⟩

theorem exists_sMinCutValue_achiever (hV : 2 ≤ Fintype.card V) (w : V → V → ℕ) (s : V) :
    ∃ S : Finset V, IsSCut s S ∧ cutWeight w S = sMinCutValue w s :=
  Nat.sInf_mem (s := {k | ∃ S : Finset V, IsSCut s S ∧ cutWeight w S = k})
    ⟨_, {s}, isSCut_singleton hV s, rfl⟩

theorem le_sMinCutValue_iff (hV : 2 ≤ Fintype.card V) (w : V → V → ℕ) (s : V) (m : ℕ) :
    m ≤ sMinCutValue w s ↔ ∀ S : Finset V, IsSCut s S → m ≤ cutWeight w S := by
  refine ⟨fun hm _ hS => hm.trans (sMinCutValue_le_cutWeight w hS), fun h => ?_⟩
  obtain ⟨S, hS, hEq⟩ := exists_sMinCutValue_achiever hV w s
  exact hEq ▸ h S hS

theorem minCut_le_sMinCutValue (hV : 2 ≤ Fintype.card V) (w : V → V → ℕ) (s : V) :
    minCut w ≤ sMinCutValue w s := by
  obtain ⟨S, hS, hEq⟩ := exists_sMinCutValue_achiever hV w s
  exact hEq ▸ minCut_le_cutWeight w hS.isNonTrivialCut

/-- An `s`-mincut of an `ℕ`-weighted digraph is an `s`-cut achieving minimum cut weight.
(`main.tex:135-137`) -/
def IsSMinCut (w : V → V → ℕ) (s : V) (S : Finset V) : Prop :=
  IsSCut s S ∧ ∀ T : Finset V, IsSCut s T → cutWeight w S ≤ cutWeight w T

theorem isSMinCut_iff {w : V → V → ℕ} {s : V} {S : Finset V} :
    IsSMinCut w s S ↔ IsSCut s S ∧ ∀ T : Finset V, IsSCut s T → cutWeight w S ≤ cutWeight w T :=
  Iff.rfl

theorem isSMinCut_iff_eq_sMinCutValue (hV : 2 ≤ Fintype.card V) {w : V → V → ℕ} {s : V}
    {S : Finset V} :
    IsSMinCut w s S ↔ IsSCut s S ∧ cutWeight w S = sMinCutValue w s := by
  refine ⟨fun ⟨hS, hmin⟩ => ⟨hS, le_antisymm ?_ (sMinCutValue_le_cutWeight w hS)⟩,
    fun ⟨hS, hEq⟩ => ⟨hS, fun T hT => hEq ▸ sMinCutValue_le_cutWeight w hT⟩⟩
  obtain ⟨T, hT, hEq⟩ := exists_sMinCutValue_achiever hV w s
  exact hEq ▸ hmin T hT

/-- Reversal reduction (`main.tex:138`): for any vertex `s`, the global minimum cut weight of `w`
equals the smaller of the `s`-mincut in `w` and the `s`-mincut in `revWeights w`. -/
theorem globalMinCut_eq_min_sMinCut_rev (hV : 2 ≤ Fintype.card V) (w : V → V → ℕ) (s : V) :
    minCut w = min (sMinCutValue w s) (sMinCutValue (revWeights w) s) := by
  apply le_antisymm
  · refine le_min (minCut_le_sMinCutValue hV w s) ?_
    obtain ⟨S, hS, hEq⟩ := exists_sMinCutValue_achiever hV (revWeights w) s
    rw [← hEq, cutWeight_revWeights]
    exact minCut_le_cutWeight w (isNonTrivialCut_compl hS.isNonTrivialCut)
  · obtain ⟨S, hS, hEq⟩ := exists_minCut_achiever hV w
    rw [← hEq]
    by_cases hs : s ∈ S
    · exact (min_le_left _ _).trans (sMinCutValue_le_cutWeight w ⟨hs, hS.2⟩)
    · have hSc : IsSCut s (Finset.univ \ S) :=
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩, (isNonTrivialCut_compl hS).2⟩
      have hrev : cutWeight (revWeights w) (Finset.univ \ S) = cutWeight w S := by
        rw [cutWeight_revWeights, Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)]
      exact (min_le_right _ _).trans (hrev ▸ sMinCutValue_le_cutWeight (revWeights w) hSc)

/-- Minimum weight of an `s`-cut in an `ℝ`-weighted digraph (or `0` when `|V| < 2`). -/
noncomputable def sMinCutReal (w : V → V → ℝ) (s : V) : ℝ :=
  let vals := (Finset.univ.filter (IsSCut s)).image (cutWeight w)
  if h : vals.Nonempty then vals.min' h else 0

/-- An `s`-mincut of an `ℝ`-weighted digraph is an `s`-cut minimizing `cutWeight w`. -/
def IsSMinCutReal (w : V → V → ℝ) (s : V) (S : Finset V) : Prop :=
  IsSCut s S ∧ ∀ T : Finset V, IsSCut s T → cutWeight w S ≤ cutWeight w T

theorem sMinCutReal_le_cutWeight (w : V → V → ℝ) {s : V} {S : Finset V} (hS : IsSCut s S) :
    sMinCutReal w s ≤ cutWeight w S := by
  have hmem : cutWeight w S ∈ (Finset.univ.filter (IsSCut s)).image (cutWeight w) :=
    Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩, rfl⟩
  have hne : ((Finset.univ.filter (IsSCut s)).image (cutWeight w)).Nonempty := ⟨_, hmem⟩
  simp only [sMinCutReal, dite_eq_left hne]
  exact Finset.min'_le _ _ hmem

theorem exists_sMinCutReal_achiever (hV : 2 ≤ Fintype.card V) (w : V → V → ℝ) (s : V) :
    ∃ S : Finset V, IsSCut s S ∧ cutWeight w S = sMinCutReal w s := by
  have hne : ((Finset.univ.filter (IsSCut s)).image (cutWeight w)).Nonempty :=
    ⟨cutWeight w {s}, Finset.mem_image.mpr
      ⟨{s}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isSCut_singleton hV s⟩, rfl⟩⟩
  have hmin_mem := Finset.min'_mem _ hne
  obtain ⟨S, hSfilt, hSeq⟩ := Finset.mem_image.mp hmin_mem
  have hS : IsSCut s S := (Finset.mem_filter.mp hSfilt).2
  refine ⟨S, hS, ?_⟩
  simp only [sMinCutReal, dite_eq_left hne, hSeq]

theorem le_sMinCutReal_iff (hV : 2 ≤ Fintype.card V) (w : V → V → ℝ) (s : V) (r : ℝ) :
    r ≤ sMinCutReal w s ↔ ∀ S : Finset V, IsSCut s S → r ≤ cutWeight w S := by
  refine ⟨fun hr _ hS => hr.trans (sMinCutReal_le_cutWeight w hS), fun h => ?_⟩
  obtain ⟨S, hS, hEq⟩ := exists_sMinCutReal_achiever hV w s
  exact hEq ▸ h S hS

theorem sMinCutReal_natCast (hV : 2 ≤ Fintype.card V) (w : V → V → ℕ) (s : V) :
    sMinCutReal (fun u v => (w u v : ℝ)) s = (sMinCutValue w s : ℝ) := by
  have hcast : ∀ S : Finset V,
      cutWeight (fun u v => (w u v : ℝ)) S = (cutWeight (M := ℕ) w S : ℝ) := by
    intro S
    simp [cutWeight]
  apply le_antisymm
  · obtain ⟨S, hS, hEq⟩ := exists_sMinCutValue_achiever hV w s
    rw [← hEq, ← hcast S]
    exact sMinCutReal_le_cutWeight _ hS
  · rw [le_sMinCutReal_iff hV]
    intro S hS
    rw [hcast S]
    exact_mod_cast sMinCutValue_le_cutWeight w hS

/-- Total weight of all directed pairs in `w`. -/
def totalWeight (w : V → V → ℕ) : ℕ :=
  ∑ u : V, ∑ v : V, w u v

theorem cutWeight_le_totalWeight (w : V → V → ℕ) (S : Finset V) :
    cutWeight w S ≤ totalWeight w := by
  calc
    cutWeight w S = ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, w u v := rfl
    _ ≤ ∑ u ∈ S, ∑ v : V, w u v :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ ≤ ∑ u : V, ∑ v : V, w u v :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

theorem minCut_le_totalWeight (hV : 2 ≤ Fintype.card V) (w : V → V → ℕ) :
    minCut w ≤ totalWeight w := by
  obtain ⟨S, _, hEq⟩ := exists_minCut_achiever hV w
  exact hEq ▸ cutWeight_le_totalWeight w S

/-- Number of directed edges with nonzero weight in `w`. -/
def edgeCount {M : Type*} [Zero M] [DecidableEq M] (w : V → V → M) : ℕ :=
  (Finset.univ.filter fun e : V × V => w e.1 e.2 ≠ 0).card

omit [DecidableEq V] in
theorem edgeCount_eq_card_filter {M : Type*} [Zero M] [DecidableEq M] (w : V → V → M) :
    edgeCount w = (Finset.univ.filter fun e : V × V => w e.1 e.2 ≠ 0).card := by
  rfl

/-- Polynomial weight bound: every directed edge weight is at most `n ^ B`. (`main.tex:113`) -/
def PolyBoundedWeights (w : V → V → ℕ) (B : ℕ) : Prop :=
  ∀ u v : V, w u v ≤ Fintype.card V ^ B

omit [DecidableEq V] in
theorem polyBoundedWeights_iff {w : V → V → ℕ} {B : ℕ} :
    PolyBoundedWeights w B ↔ ∀ u v : V, w u v ≤ Fintype.card V ^ B :=
  Iff.rfl

omit [DecidableEq V] in
theorem totalWeight_le_of_polyBounded {w : V → V → ℕ} {B : ℕ}
    (hB : PolyBoundedWeights w B) :
    totalWeight w ≤ Fintype.card V ^ (B + 2) := by
  calc
    totalWeight w = ∑ u : V, ∑ v : V, w u v := rfl
    _ ≤ ∑ _u : V, ∑ _v : V, Fintype.card V ^ B :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hB u v
    _ = Fintype.card V * (Fintype.card V * Fintype.card V ^ B) := by simp
    _ = Fintype.card V ^ (B + 2) := by ring

/-- When the global mincut is positive, every vertex has an outgoing edge, so `n ≤ m`. -/
theorem card_le_edgeCount_of_minCut_pos (hV : 2 ≤ Fintype.card V) {w : V → V → ℕ}
    (hpos : 0 < minCut w) : Fintype.card V ≤ edgeCount w := by
  have hex : ∀ u : V, ∃ v : V, w u v ≠ 0 := by
    intro u
    have hcut : 0 < cutWeight w ({u} : Finset V) :=
      lt_of_lt_of_le hpos (minCut_le_cutWeight w (isNonTrivialCut_singleton hV u))
    simp only [cutWeight, Finset.sum_singleton] at hcut
    obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hcut)
    exact ⟨v, hv⟩
  choose f hf using hex
  have hinj : Function.Injective (fun u : V => (u, f u)) := fun _ _ h => (Prod.mk.inj h).1
  calc
    Fintype.card V = (Finset.univ.image (fun u : V => (u, f u))).card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ edgeCount w := by
      refine Finset.card_le_card fun e he => ?_
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf u⟩

end WeightedDigraphs

section Arborescences

variable {V : Type*}

/-- An `s`-arborescence is a directed spanning tree rooted at `s` with all edges directed away
from `s`, reusing `Digraph.IsOutArborescence`. (`main.tex:141-142`) -/
public abbrev IsSArborescence (T : Digraph V) (s : V) : Prop :=
  T.IsOutArborescence s

/-- The set of directed arcs of `T` crossing from `S` to `V \ S`. (`main.tex:143`) -/
def arborescenceCutEdges [Fintype V] [DecidableEq V] (T : Digraph V) [DecidableRel T.Adj]
    (S : Finset V) : Finset (V × V) :=
  Finset.univ.filter fun e : V × V => T.Adj e.1 e.2 ∧ e.1 ∈ S ∧ e.2 ∉ S

theorem mem_arborescenceCutEdges [Fintype V] [DecidableEq V] {T : Digraph V} [DecidableRel T.Adj]
    {S : Finset V} {e : V × V} :
    e ∈ arborescenceCutEdges T S ↔ T.Adj e.1 e.2 ∧ e.1 ∈ S ∧ e.2 ∉ S := by
  simp [arborescenceCutEdges]

/-- A cut `S` `k`-respects an `s`-arborescence `T` if at most `k` arcs of `T` leave `S`.
(`main.tex:143`) -/
def KRespects [Fintype V] [DecidableEq V] (T : Digraph V) [DecidableRel T.Adj] (k : ℕ)
    (S : Finset V) : Prop :=
  (arborescenceCutEdges T S).card ≤ k

theorem kRespects_iff [Fintype V] [DecidableEq V] {T : Digraph V} [DecidableRel T.Adj] {k : ℕ}
    {S : Finset V} : KRespects T k S ↔ (arborescenceCutEdges T S).card ≤ k :=
  Iff.rfl

/-- Every `s`-cut has at least one crossing arc in any `s`-arborescence. -/
theorem exists_crossing_arc_of_isSArborescence {T : Digraph V} {s : V}
    (hT : IsSArborescence T s) {S : Finset V} (hs : s ∈ S) {t : V} (ht : t ∉ S) :
    ∃ u v : V, T.Adj u v ∧ u ∈ S ∧ v ∉ S := by
  have hreach : Relation.ReflTransGen T.Adj s t := (Digraph.isOutArborescence_iff.mp hT).2.2 t
  induction hreach with
  | refl => exact absurd hs ht
  | @tail b c _ hstep ih =>
    by_cases hb : b ∈ S
    · exact ⟨b, c, hstep, hb, ht⟩
    · exact ih hb

theorem one_le_card_arborescenceCutEdges [Fintype V] [DecidableEq V] {T : Digraph V}
    [DecidableRel T.Adj] {s : V} (hT : IsSArborescence T s) {S : Finset V} (hS : IsSCut s S) :
    1 ≤ (arborescenceCutEdges T S).card := by
  obtain ⟨t, ht⟩ := hS.exists_notMem
  obtain ⟨u, v, huv, hu, hv⟩ := exists_crossing_arc_of_isSArborescence hT hS.1 ht
  exact Finset.card_pos.mpr ⟨(u, v), mem_arborescenceCutEdges.mpr ⟨huv, hu, hv⟩⟩

/-- For an `s`-cut `S` and an `s`-arborescence `T`, `1`-respecting is equivalent to having
exactly one crossing arc in `T`. -/
theorem oneRespects_iff_card_eq_one [Fintype V] [DecidableEq V] {T : Digraph V}
    [DecidableRel T.Adj] {s : V} (hT : IsSArborescence T s) {S : Finset V} (hS : IsSCut s S) :
    KRespects T 1 S ↔ (arborescenceCutEdges T S).card = 1 := by
  have hge := one_le_card_arborescenceCutEdges hT hS
  exact ⟨fun hle => le_antisymm hle hge, fun heq => heq.le⟩

end Arborescences

section Expanders

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Cut size `δ_G(S)` of an undirected simple graph `G`: the number of edges between `S` and
`V \ S`. (`main.tex:159`) -/
def simpleGraphCut (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, if G.Adj u v then 1 else 0

theorem simpleGraphCut_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    simpleGraphCut G S = ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, if G.Adj u v then 1 else 0 := by
  rfl

/-- An undirected graph `G` is a `ψ`-expander if `δ_G(S) ≥ ψ · min(|S|, |V \ S|)` for every
`S ⊆ V`. (`main.tex:158-160`) -/
def IsExpander (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : ℝ) : Prop :=
  ∀ S : Finset V, ψ * (min S.card (Finset.univ \ S).card : ℝ) ≤ (simpleGraphCut G S : ℝ)

theorem isExpander_iff {G : SimpleGraph V} [DecidableRel G.Adj] {ψ : ℝ} :
    IsExpander G ψ ↔
      ∀ S : Finset V, ψ * (min S.card (Finset.univ \ S).card : ℝ) ≤ (simpleGraphCut G S : ℝ) :=
  Iff.rfl

theorem simpleGraphCut_compl (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    simpleGraphCut G (Finset.univ \ S) = simpleGraphCut G S := by
  have hsymm : ∀ u v : V, (if G.Adj u v then (1 : ℕ) else 0) = if G.Adj v u then 1 else 0 :=
    fun u v => by simp [G.adj_comm]
  exact cutWeight_univ_sdiff_of_symm hsymm S

theorem simpleGraphCut_le_sum_degree (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    simpleGraphCut G S ≤ ∑ u ∈ S, G.degree u := by
  refine Finset.sum_le_sum fun u _ => ?_
  calc
    ∑ v ∈ Finset.univ \ S, (if G.Adj u v then 1 else 0)
        ≤ ∑ v : V, (if G.Adj u v then 1 else 0) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = (Finset.univ.filter fun v => G.Adj u v).card := by simp
    _ = G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      congr 1
      ext v
      simp [SimpleGraph.mem_neighborFinset]

theorem simpleGraphCut_le_mul_min_card (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hd : ∀ v : V, G.degree v ≤ d) (S : Finset V) :
    simpleGraphCut G S ≤ d * min S.card (Finset.univ \ S).card := by
  have hbound : ∀ A : Finset V, simpleGraphCut G A ≤ d * A.card := fun A =>
    (simpleGraphCut_le_sum_degree G A).trans <|
      (Finset.sum_le_sum fun u _ => hd u).trans (by simp [Nat.mul_comm])
  by_cases h : S.card ≤ (Finset.univ \ S).card
  · rw [min_eq_left h]
    exact hbound S
  · rw [min_eq_right (le_of_not_ge h), ← simpleGraphCut_compl G S]
    exact hbound (Finset.univ \ S)

theorem simpleGraphCut_eq_cutWeight (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (simpleGraphCut G S : ℝ) = cutWeight (fun u v => if G.Adj u v then (1 : ℝ) else 0) S := by
  simp only [simpleGraphCut, cutWeight, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp

end Expanders

end Papers.arxiv_2104_07898
