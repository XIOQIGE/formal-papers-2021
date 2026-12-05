/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. Jahanbani, L. Shahbazi, S. M. Sheikholeslami, R. Rasi, and J. Rodríguez, "New upper bounds for
the forgotten index among bicyclic graphs", arXiv:2102.02415 (v1),
https://arxiv.org/abs/2102.02415. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import Papers.arxiv_2102_02415.Partitions

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bicyclic Degree-Excess Partitions and Repaired Corollary 1 (`arXiv:2102.02415v1`)

This module formalizes the vertex-degree multiplicity identities (Eqs. (1)–(4)), the major degree
sequence predicate (Remark 2), and repaired Corollary 1 from Section 2 of
A. Jahanbani, L. Shahbazi, S. M. Sheikholeslami, R. Rasi, and J. Rodríguez, *New upper bounds for
the forgotten index among bicyclic graphs* (`arXiv:2102.02415v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2102.02415».four_le_card_of_isBicyclic`,
  `Papers.«arxiv-2102.02415».one_le_degree_of_isBicyclic`,
  `Papers.«arxiv-2102.02415».three_le_maxDegree_of_isBicyclic`: structural bounds `4 ≤ |V|`,
  `1 ≤ G.degree v`, and `3 ≤ G.maxDegree` for connected bicyclic graphs (`G.IsBicyclic`).
- `Papers.«arxiv-2102.02415».degreeCount`,
  `Papers.«arxiv-2102.02415».sum_degreeCount_eq_card`,
  `Papers.«arxiv-2102.02415».sum_mul_degreeCount_eq_two_mul_card_add_two`,
  `Papers.«arxiv-2102.02415».sum_pred_mul_degreeCount_eq_card_add_two`,
  `Papers.«arxiv-2102.02415».sum_pred_mul_degreeCount_ne_card`,
  `Papers.«arxiv-2102.02415».forgottenIndex_eq_sum_cube_mul_degreeCount`: vertex-degree count `n_i`
  and Eqs. (1)–(3) (with repaired RHS `2n + 2` and `n + 2`) plus the cubic degree-count expansion
  of `G.forgottenIndex`.
- `Papers.«arxiv-2102.02415».degreeExcessPartition`,
  `Papers.«arxiv-2102.02415».count_degreeExcessPartition_parts`,
  `Papers.«arxiv-2102.02415».degreeExcessPartition_isBoundedPartition`,
  `Papers.«arxiv-2102.02415».forgottenIndex_eq_card_add_shiftedCubeExcess`: the `(Δ - 1)`-bounded
  degree-excess partition of `Fintype.card V + 2` (Eq. (4)) and the exact decomposition of
  `G.forgottenIndex`.
- `Papers.«arxiv-2102.02415».IsMajorDegreeSequence`,
  `Papers.«arxiv-2102.02415».isMajorDegreeSequence_iff`,
  `Papers.«arxiv-2102.02415».degreeCount_maxDegree_of_isMajorDegreeSequence`: major degree sequence
  characterization (Remark 2).
- `Papers.«arxiv-2102.02415».forgottenIndex_le_dominantPartition`,
  `Papers.«arxiv-2102.02415».forgottenIndex_eq_dominantPartition_iff`: repaired Corollary 1 upper
  bound and equality characterization against the `(Δ - 1)`-dominant partition of `n + 2`.

## Source correspondence

- `main.tex` (`arXiv:2102.02415v1`):
  - Section 2, Eq. (1) (`main.tex` lines 155–159): `degreeCount`,
    `sum_degreeCount_eq_card`.
  - Section 2, Eqs. (2)–(4) (`main.tex` lines 161–172,
    repaired from `2n` and `n` to `2n + 2` and `n + 2`):
    `sum_mul_degreeCount_eq_two_mul_card_add_two`, `sum_pred_mul_degreeCount_eq_card_add_two`,
    `sum_pred_mul_degreeCount_ne_card`, `degreeExcessPartition`,
    `count_degreeExcessPartition_parts`, `forgottenIndex_eq_card_add_shiftedCubeExcess`.
  - Section 2, Corollary 1 (`main.tex` lines 176–181):
    `forgottenIndex_le_dominantPartition`, `forgottenIndex_eq_dominantPartition_iff` (see
    `Papers.«arxiv-2102.02415».Counterexamples` for the `(n, Δ) = (6, 4)` non-graphicality
    counterexample).
  - Section 2, Remark 2 (`main.tex` lines 183–187): `IsMajorDegreeSequence`,
    `isMajorDegreeSequence_iff`, `degreeCount_maxDegree_of_isMajorDegreeSequence`.

## Formalization notes

See `README.md` (`## Formalization Notes`, item 1): Eqs. (2)–(4) omit `+ 2` in `2m = 2n + 2` and
`n + 2`, and the `(Δ - 1)`-dominant partition of `n + 2` need not correspond to a graphical degree
sequence (refuted at `(n, Δ) = (6, 4)` in `Papers.«arxiv-2102.02415».Counterexamples`).
-/

public section

open SimpleGraph
open scoped BigOperators Finset

namespace Papers.arxiv_2102_02415

/-! ### 1. Structural Degree Bounds and Degree Multiplicities for Connected Bicyclic Graphs -/

section DegreeCountDef

variable {V : Type*} [Fintype V]

/-- Number `n_i` of vertices in `G` having degree `i`. -/
def degreeCount (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) : ℕ :=
  (Finset.univ.filter fun v : V ↦ G.degree v = i).card

theorem degreeCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) :
    degreeCount G i = (Finset.univ.filter fun v : V ↦ G.degree v = i).card := by
  rfl

end DegreeCountDef

section BicyclicDegrees

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every connected bicyclic graph has at least `4` vertices. -/
theorem four_le_card_of_isBicyclic (hG : G.IsBicyclic) : 4 ≤ Fintype.card V := by
  have h1 := hG.2
  have h2 := G.card_edgeFinset_le_card_choose_two
  by_contra! hlt
  interval_cases hcard : Fintype.card V <;> simp_all [Nat.choose]

/-- Every vertex in a connected bicyclic graph has degree at least `1`. -/
theorem one_le_degree_of_isBicyclic (hG : G.IsBicyclic) (v : V) : 1 ≤ G.degree v := by
  classical
  have h4 := four_le_card_of_isBicyclic hG
  have hne_univ : (Finset.univ.erase v : Finset V).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    omega
  obtain ⟨w, hw⟩ := hne_univ
  have hne : v ≠ w := (Finset.mem_erase.mp hw).1.symm
  obtain ⟨p⟩ := hG.1 v w
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ u _ hadj _ =>
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj⟩

/-- Every connected bicyclic graph has maximum degree at least `3`. -/
theorem three_le_maxDegree_of_isBicyclic (hG : G.IsBicyclic) : 3 ≤ G.maxDegree := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [hG.2] at hsum
  by_contra! hlt
  have hle : ∑ v : V, G.degree v ≤ ∑ _v : V, 2 :=
    Finset.sum_le_sum fun v _ ↦ (G.degree_le_maxDegree v).trans (by omega)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  omega

@[simp]
theorem degreeCount_eq_zero_of_gt_maxDegree {i : ℕ} (hi : G.maxDegree < i) :
    degreeCount G i = 0 := by
  rw [degreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ hv
  have hle := G.degree_le_maxDegree v
  omega

private lemma degree_mem_Icc_of_isBicyclic (hG : G.IsBicyclic) (v : V) :
    G.degree v ∈ Finset.Icc 1 G.maxDegree :=
  Finset.mem_Icc.mpr ⟨one_le_degree_of_isBicyclic hG v, G.degree_le_maxDegree v⟩

/-- Sum of vertex-degree counts `n_1 + n_2 + ... + n_Δ` equals `Fintype.card V` for any connected
bicyclic graph `G`. -/
theorem sum_degreeCount_eq_card (hG : G.IsBicyclic) :
    ∑ i ∈ Finset.Icc 1 G.maxDegree, degreeCount G i = Fintype.card V := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (fun v _ ↦ degree_mem_Icc_of_isBicyclic hG v) (fun _ : V ↦ (1 : ℕ))
  simpa [degreeCount_def] using hfib

/-- Degree-weighted multiplicity sum `∑_{i = 1}^Δ i * n_i` equals `2 * Fintype.card V + 2` for any
connected bicyclic graph `G`. -/
theorem sum_mul_degreeCount_eq_two_mul_card_add_two (hG : G.IsBicyclic) :
    ∑ i ∈ Finset.Icc 1 G.maxDegree, i * degreeCount G i = 2 * Fintype.card V + 2 := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (fun v _ ↦ degree_mem_Icc_of_isBicyclic hG v) (fun v : V ↦ G.degree v)
  have hlhs : (∑ i ∈ Finset.Icc 1 G.maxDegree,
      ∑ v ∈ Finset.univ with G.degree v = i, G.degree v) =
      ∑ i ∈ Finset.Icc 1 G.maxDegree, i * degreeCount G i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcongr : (∑ v ∈ Finset.univ with G.degree v = i, G.degree v) =
        ∑ v ∈ Finset.univ with G.degree v = i, i :=
      Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
    rw [hcongr, Finset.sum_const, degreeCount_def, smul_eq_mul, mul_comm]
  rw [← hlhs, hfib, G.sum_degrees_eq_twice_card_edges, hG.2]
  ring

/-- Shifted degree-excess multiplicity sum `∑_{i = 2}^Δ (i - 1) * n_i` equals `Fintype.card V + 2`
for any connected bicyclic graph `G`. -/
theorem sum_pred_mul_degreeCount_eq_card_add_two (hG : G.IsBicyclic) :
    ∑ i ∈ Finset.Icc 2 G.maxDegree, (i - 1) * degreeCount G i = Fintype.card V + 2 := by
  have hΔ : 3 ≤ G.maxDegree := three_le_maxDegree_of_isBicyclic hG
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (fun v _ ↦ degree_mem_Icc_of_isBicyclic hG v) (fun v : V ↦ G.degree v - 1)
  have hlhs : (∑ i ∈ Finset.Icc 1 G.maxDegree,
      ∑ v ∈ Finset.univ with G.degree v = i, (G.degree v - 1)) =
      ∑ i ∈ Finset.Icc 1 G.maxDegree, (i - 1) * degreeCount G i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcongr : (∑ v ∈ Finset.univ with G.degree v = i, (G.degree v - 1)) =
        ∑ v ∈ Finset.univ with G.degree v = i, (i - 1) :=
      Finset.sum_congr rfl fun v hv ↦ congrArg (· - 1) (Finset.mem_filter.mp hv).2
    rw [hcongr, Finset.sum_const, degreeCount_def, smul_eq_mul, mul_comm]
  have hIcc : Finset.Icc 1 G.maxDegree = insert 1 (Finset.Icc 2 G.maxDegree) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hlhs, hIcc, Finset.sum_insert (by simp)] at hfib
  simp only [Nat.sub_self, zero_mul, zero_add] at hfib
  have hrhs : (∑ v : V, (G.degree v - 1)) = Fintype.card V + 2 := by
    have hadd : ∑ v : V, ((G.degree v - 1) + 1) = ∑ v : V, G.degree v :=
      Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (one_le_degree_of_isBicyclic hG v)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      G.sum_degrees_eq_twice_card_edges, hG.2] at hadd
    omega
  exact hfib.trans hrhs

/-- For every connected bicyclic graph `G`, `∑_{i = 2}^Δ (i - 1) * n_i` is strictly greater than,
and hence unequal to, `Fintype.card V`. -/
theorem sum_pred_mul_degreeCount_ne_card (hG : G.IsBicyclic) :
    ∑ i ∈ Finset.Icc 2 G.maxDegree, (i - 1) * degreeCount G i ≠ Fintype.card V := by
  rw [sum_pred_mul_degreeCount_eq_card_add_two hG]
  omega

/-- Cubic degree-multiplicity formula `G.forgottenIndex = ∑_{i = 1}^Δ i^3 * n_i` for any connected
bicyclic graph `G`. -/
theorem forgottenIndex_eq_sum_cube_mul_degreeCount (hG : G.IsBicyclic) :
    G.forgottenIndex =
      ∑ i ∈ Finset.Icc 1 G.maxDegree, (i : ℝ) ^ 3 * (degreeCount G i : ℝ) := by
  rw [G.forgottenIndex_eq_sum_degree_cube]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (fun v _ ↦ degree_mem_Icc_of_isBicyclic hG v) (fun v : V ↦ (G.degree v : ℝ) ^ 3)
  rw [← hfib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcongr : (∑ v ∈ Finset.univ with G.degree v = i, (G.degree v : ℝ) ^ 3) =
      ∑ v ∈ Finset.univ with G.degree v = i, (i : ℝ) ^ 3 :=
    Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]
  rw [hcongr, Finset.sum_const, degreeCount_def, nsmul_eq_mul, mul_comm]

end BicyclicDegrees

/-! ### 2. Degree-Excess Partition, Major Sequences, and Repaired Corollary 1 -/

section DegreeExcessPartition

variable {V : Type*} [Fintype V]

/-- The `(Δ - 1)`-bounded degree-excess partition of `Fintype.card V + 2` associated with a
connected bicyclic graph `G`, whose parts are `G.degree v - 1` for all vertices `v` of degree at
least `2`. -/
def degreeExcessPartition (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsBicyclic) :
    (Fintype.card V + 2).Partition :=
  Nat.Partition.ofSums (Fintype.card V + 2)
    ((Finset.univ : Finset V).val.map fun v ↦ G.degree v - 1)
    (by
      have h1 : ∀ v : V, 1 ≤ G.degree v := one_le_degree_of_isBicyclic hG
      have hsum : ∑ v : V, (G.degree v - 1 + 1) = ∑ v : V, G.degree v :=
        Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (h1 v)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
        G.sum_degrees_eq_twice_card_edges, hG.2] at hsum
      change (∑ v : V, (G.degree v - 1)) = Fintype.card V + 2
      omega)

theorem degreeExcessPartition_def (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsBicyclic) :
    degreeExcessPartition G hG =
      Nat.Partition.ofSums (Fintype.card V + 2)
        ((Finset.univ : Finset V).val.map fun v ↦ G.degree v - 1)
        (by
          have h1 : ∀ v : V, 1 ≤ G.degree v := one_le_degree_of_isBicyclic hG
          have hsum : ∑ v : V, (G.degree v - 1 + 1) = ∑ v : V, G.degree v :=
            Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (h1 v)
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
            G.sum_degrees_eq_twice_card_edges, hG.2] at hsum
          change (∑ v : V, (G.degree v - 1)) = Fintype.card V + 2
          omega) := by
  rfl

@[simp]
theorem degreeExcessPartition_parts (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsBicyclic) :
    (degreeExcessPartition G hG).parts =
      ((Finset.univ : Finset V).val.map fun v ↦ G.degree v - 1).filter (0 < ·) := by
  rw [degreeExcessPartition_def, Nat.Partition.ofSums_parts]
  refine Multiset.filter_congr fun x _ ↦ ?_
  omega

/-- For every `k ≥ 1`, the multiplicity of `k` in `(degreeExcessPartition G hG).parts` equals
`degreeCount G (k + 1)`. -/
theorem count_degreeExcessPartition_parts {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBicyclic) {k : ℕ} (hk : 1 ≤ k) :
    (degreeExcessPartition G hG).parts.count k = degreeCount G (k + 1) := by
  have hk0 : 0 < k := by omega
  rw [degreeExcessPartition_parts, Multiset.count_filter]
  simp only [hk0, ↓reduceIte, Multiset.count_map, degreeCount_def]
  change Multiset.card ((Finset.univ : Finset V).val.filter fun v ↦ k = G.degree v - 1) =
    Multiset.card ((Finset.univ : Finset V).val.filter fun v ↦ G.degree v = k + 1)
  congr 1
  refine Multiset.filter_congr fun v _ ↦ ?_
  have h1 := one_le_degree_of_isBicyclic hG v
  omega

/-- Every part of `degreeExcessPartition G hG` is at most `G.maxDegree - 1`. -/
theorem degreeExcessPartition_isBoundedPartition {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBicyclic) :
    IsBoundedPartition (G.maxDegree - 1) (degreeExcessPartition G hG) := by
  rw [isBoundedPartition_iff]
  intro x hx
  rw [degreeExcessPartition_parts, Multiset.mem_filter, Multiset.mem_map] at hx
  rcases hx with ⟨⟨v, _, rfl⟩, _⟩
  exact Nat.sub_le_sub_right (G.degree_le_maxDegree v) 1

private lemma multiset_map_eq_replicate_zero (M : Multiset ℕ)
    (hM : ∀ x ∈ M, ¬ 0 < x) :
    (M.map fun x ↦ (x + 1) ^ 3 - 1) = Multiset.replicate (Multiset.card M) 0 := by
  ext y
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [Multiset.count_replicate_self]
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have ha : a = 0 := by have := hM a (by simp); omega
      simp only [Multiset.map_cons, Multiset.card_cons, ha, zero_add, one_pow, Nat.sub_self,
        Multiset.count_cons_self]
      rw [ih fun x hx ↦ hM x (by simp [hx])]
  · rw [Multiset.count_replicate]
    split_ifs with heq
    · exact absurd heq.symm hy0
    · rw [Multiset.count_eq_zero]
      intro hmem
      rw [Multiset.mem_map] at hmem
      rcases hmem with ⟨x, hx, rfl⟩
      have hx0 : x = 0 := by have := hM x hx; omega
      subst hx0
      simp at hy0

/-- Exact decomposition of the forgotten index of a connected bicyclic graph in terms of its order
and its degree-excess partition:
`G.forgottenIndex = Fintype.card V + shiftedCubeExcess (degreeExcessPartition G hG)`. -/
theorem forgottenIndex_eq_card_add_shiftedCubeExcess {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBicyclic) :
    G.forgottenIndex =
      (Fintype.card V : ℝ) + (shiftedCubeExcess (degreeExcessPartition G hG) : ℝ) := by
  have hF := G.forgottenIndex_eq_sum_degree_cube
  have h1 : ∀ v : V, 1 ≤ G.degree v := one_le_degree_of_isBicyclic hG
  have hnat_sum :
      shiftedCubeExcess (degreeExcessPartition G hG) + Fintype.card V =
        ∑ v : V, G.degree v ^ 3 := by
    rw [shiftedCubeExcess_def, degreeExcessPartition_parts]
    set M := (Finset.univ : Finset V).val.map fun v ↦ G.degree v - 1
    have hsplit := congrArg (Multiset.map fun x ↦ (x + 1) ^ 3 - 1)
      (Multiset.filter_add_not (0 < ·) M)
    have hneg_zero : (M.filter fun x ↦ ¬ 0 < x).map (fun x ↦ (x + 1) ^ 3 - 1) =
        Multiset.replicate (Multiset.card (M.filter fun x ↦ ¬ 0 < x)) 0 :=
      multiset_map_eq_replicate_zero _ fun x hx ↦ (Multiset.mem_filter.mp hx).2
    have hsum_filt : ((M.filter (0 < ·)).map fun x ↦ (x + 1) ^ 3 - 1).sum =
        (M.map fun x ↦ (x + 1) ^ 3 - 1).sum := by
      have hs := congrArg Multiset.sum hsplit
      rw [Multiset.map_add, Multiset.sum_add, hneg_zero, Multiset.sum_replicate, smul_eq_mul,
        mul_zero, add_zero] at hs
      exact hs
    rw [hsum_filt]
    have hmap : M.map (fun x ↦ (x + 1) ^ 3 - 1) =
        (Finset.univ : Finset V).val.map fun v ↦ G.degree v ^ 3 - 1 := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun v _ ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Nat.sub_add_cancel (h1 v)]
    rw [hmap]
    change (∑ v : V, (G.degree v ^ 3 - 1)) + Fintype.card V = ∑ v : V, G.degree v ^ 3
    have hle1 : ∀ v : V, 1 ≤ G.degree v ^ 3 := fun v ↦ Nat.one_le_pow 3 _ (h1 v)
    have hadd : ∑ v : V, ((G.degree v ^ 3 - 1) + 1) = ∑ v : V, G.degree v ^ 3 :=
      Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hle1 v)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hadd
    exact hadd
  have hreal : (shiftedCubeExcess (degreeExcessPartition G hG) : ℝ) + (Fintype.card V : ℝ) =
      ∑ v : V, (G.degree v : ℝ) ^ 3 := by
    exact_mod_cast hnat_sum
  linarith

/-- A connected bicyclic graph `G` has a major degree sequence `(n_1, ..., n_Δ)` if its
degree-excess partition of `Fintype.card V + 2` is `(G.maxDegree - 1)`-dominant. -/
def IsMajorDegreeSequence (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsBicyclic) : Prop :=
  IsDominantPartition (G.maxDegree - 1) (degreeExcessPartition G hG)

theorem isMajorDegreeSequence_def (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsBicyclic) :
    IsMajorDegreeSequence G hG ↔
      IsDominantPartition (G.maxDegree - 1) (degreeExcessPartition G hG) := by
  rfl

/-- A connected bicyclic graph `G` has a major degree sequence if and only if its degree-excess
partition equals `dominantPartition (G.maxDegree - 1) (Fintype.card V + 2) _`. -/
@[simp, grind =]
theorem isMajorDegreeSequence_iff (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsBicyclic) :
    IsMajorDegreeSequence G hG ↔
      degreeExcessPartition G hG =
        dominantPartition (G.maxDegree - 1) (Fintype.card V + 2)
          (by have := three_le_maxDegree_of_isBicyclic hG; omega) :=
  isDominantPartition_iff (by have := three_le_maxDegree_of_isBicyclic hG; omega)
    (degreeExcessPartition G hG)

/-- When `G` has a major degree sequence, its number `n_Δ` of maximum-degree vertices equals the
maximum possible partition multiplicity `(Fintype.card V + 2) / (G.maxDegree - 1)`. -/
theorem degreeCount_maxDegree_of_isMajorDegreeSequence {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBicyclic) (hmaj : IsMajorDegreeSequence G hG) :
    degreeCount G G.maxDegree = (Fintype.card V + 2) / (G.maxDegree - 1) := by
  have hΔ : 3 ≤ G.maxDegree := three_le_maxDegree_of_isBicyclic hG
  have hcnt := count_degreeExcessPartition_parts hG (k := G.maxDegree - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ G.maxDegree)] at hcnt
  rw [← hcnt, (isMajorDegreeSequence_iff G hG).mp hmaj, count_dominantPartition_self]

/-- For every connected bicyclic graph `G` of order `n` and maximum degree `Δ`, `G.forgottenIndex`
is at most `n` plus the shifted cubic excess of the `(Δ - 1)`-dominant partition of `n + 2`. -/
theorem forgottenIndex_le_dominantPartition {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBicyclic) :
    G.forgottenIndex ≤ (Fintype.card V : ℝ) +
      (shiftedCubeExcess (dominantPartition (G.maxDegree - 1) (Fintype.card V + 2)
        (by have := three_le_maxDegree_of_isBicyclic hG; omega)) : ℝ) := by
  rw [forgottenIndex_eq_card_add_shiftedCubeExcess hG]
  have hle := shiftedCubeExcess_le_dominantPartition
    (by have := three_le_maxDegree_of_isBicyclic hG; omega : 1 ≤ G.maxDegree - 1)
    (degreeExcessPartition_isBoundedPartition hG)
  gcongr

/-- For every connected bicyclic graph `G` of order `n` and maximum degree `Δ`, `G.forgottenIndex`
attains the `(Δ - 1)`-dominant partition upper bound for `n + 2` if and only if
`degreeExcessPartition G hG` is `(Δ - 1)`-dominant. -/
theorem forgottenIndex_eq_dominantPartition_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBicyclic) :
    G.forgottenIndex = (Fintype.card V : ℝ) +
      (shiftedCubeExcess (dominantPartition (G.maxDegree - 1) (Fintype.card V + 2)
        (by have := three_le_maxDegree_of_isBicyclic hG; omega)) : ℝ) ↔
      IsDominantPartition (G.maxDegree - 1) (degreeExcessPartition G hG) := by
  rw [forgottenIndex_eq_card_add_shiftedCubeExcess hG, add_right_inj, Nat.cast_inj]
  exact shiftedCubeExcess_eq_dominantPartition_iff
    (by have := three_le_maxDegree_of_isBicyclic hG; omega)
    (degreeExcessPartition_isBoundedPartition hG)

end DegreeExcessPartition

end Papers.arxiv_2102_02415
