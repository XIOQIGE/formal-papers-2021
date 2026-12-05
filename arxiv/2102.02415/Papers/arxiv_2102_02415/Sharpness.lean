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

import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extremal Bicyclic Graphs Realizing Sharpness (`arXiv:2102.02415v1`)

This module constructs the canonical extremal family of connected bicyclic graphs attaining
equality in compiled Theorem 3, repaired Theorem 4 (`4 ≤ Δ`), and repaired Theorem 5 of
A. Jahanbani, L. Shahbazi, S. M. Sheikholeslami, R. Rasi, and J. Rodríguez, *New upper bounds for
the forgotten index among bicyclic graphs* (`arXiv:2102.02415v1`), under standard Lean axioms.

Starting from a chorded cycle `chordCycle (k + 1)` on `Fin (k + 1)` (`3 ≤ k`, so `4 ≤ k + 1`) with
chord `{0, 2}`, attaching `p` pendants at vertex `0`, `Δ - 3` pendants at vertex `2`, and `Δ - 2`
pendants at each of the remaining `k - 1` base vertices via `SimpleGraph.attachPendants` produces
a connected bicyclic graph `sharpBicyclicGraph Δ p k` of order `n = (Δ - 1) * k + p` and maximum
degree `Δ` (for `3 ≤ Δ` and `p ≤ Δ - 3`) whose degree multiset realizes the extremal configuration
`(p + 3, Δ^k, 1^((Δ - 2)k + p - 1))`.

## Main declarations

- `Papers.«arxiv-2102.02415».chordCycle`,
  `Papers.«arxiv-2102.02415».chordCycle_def`,
  `Papers.«arxiv-2102.02415».chordCycle_isBicyclic`,
  `Papers.«arxiv-2102.02415».chordCycle_degree`: chorded cycle on `Fin m` (`4 ≤ m`) with vertices
  `0` and `2` of degree `3` and all other vertices of degree `2`.
- `Papers.«arxiv-2102.02415».sharpCount`,
  `Papers.«arxiv-2102.02415».sharpBicyclicGraph`,
  `Papers.«arxiv-2102.02415».sharpBicyclicGraph_def`: extremal bicyclic graph obtained by attaching
  pendants to `chordCycle (k + 1)`.
- `Papers.«arxiv-2102.02415».sharpBicyclicGraph_card`,
  `Papers.«arxiv-2102.02415».sharpBicyclicGraph_isBicyclic`,
  `Papers.«arxiv-2102.02415».sharpBicyclicGraph_maxDegree`,
  `Papers.«arxiv-2102.02415».sharpBicyclicGraph_forgottenIndex_general`,
  `Papers.«arxiv-2102.02415».exists_sharp_modEq_zero`,
  `Papers.«arxiv-2102.02415».exists_sharp_modEq_one`,
  `Papers.«arxiv-2102.02415».exists_sharp_modEq`: exact vertex count `(Δ - 1) * k + p`, connected
  bicyclic proof, maximum degree `Δ`, closed-form forgotten index, and universe-polymorphic
  sharpness witnesses.

## Source correspondence

- `main.tex` (`arXiv:2102.02415v1`):
  - Section 2, Theorem 3 Case 1 sharpness (`main.tex` lines 207–217):
    `sharpBicyclicGraph_forgottenIndex_p0`, `exists_sharp_modEq_zero`.
  - Section 2, Theorem 4 Case 1 sharpness (`main.tex` lines 333–343, repaired constant `62`):
    `sharpBicyclicGraph_forgottenIndex_p1`, `exists_sharp_modEq_one`.
  - Section 2, Theorem 5 Case 1 sharpness (`main.tex` lines 485–498, repaired leading term):
    `sharpBicyclicGraph_forgottenIndex_general`, `exists_sharp_modEq`.

## Formalization notes

See `README.md` (`## Formalization Notes`, items 2 and 3) for the sharpness targets of repaired
Theorems 4 (`4 ≤ Δ`) and 5.
-/

public section

open SimpleGraph
open scoped BigOperators Finset

namespace Papers.arxiv_2102_02415

private lemma sum_fin_ite_val {α : Type*} [AddCommMonoid α] {n : ℕ} (k : Fin n) (c : α) :
    ∑ w : Fin n, (if w.1 = k.1 then c else 0) = c := by
  calc ∑ w : Fin n, (if w.1 = k.1 then c else 0)
      = ∑ w : Fin n, (if w = k then c else 0) :=
        Finset.sum_congr rfl fun w _ ↦ if_congr Fin.ext_iff.symm rfl rfl
    _ = c := by simp

/-! ### 1. Chorded Cycle Base Graph -/

section ChordCycle

/-- The chorded cycle graph on `Fin m` formed by the `m`-cycle `(0, 1, ..., m - 1)` together with
the chord `{0, 2}`. For `4 ≤ m`, this is a connected bicyclic graph with `degree 0 = degree 2 = 3`
and all other vertices of degree `2`. -/
@[expose]
def chordCycle (m : ℕ) : SimpleGraph (Fin m) where
  Adj u v := u ≠ v ∧
    ((u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) ∨
      (u.1 = 0 ∧ v.1 = m - 1) ∨ (v.1 = 0 ∧ u.1 = m - 1) ∨
      (u.1 = 0 ∧ v.1 = 2) ∨ (v.1 = 0 ∧ u.1 = 2))
  symm := ⟨by
    intro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with (h1 | h2) | (h3 | h4 | h5 | h6)
    · exact Or.inl (Or.inr h1)
    · exact Or.inl (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inl h4)
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h6)))⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem chordCycle_def (m : ℕ) :
    (chordCycle m).Adj = fun u v ↦ u ≠ v ∧
      ((u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) ∨
        (u.1 = 0 ∧ v.1 = m - 1) ∨ (v.1 = 0 ∧ u.1 = m - 1) ∨
        (u.1 = 0 ∧ v.1 = 2) ∨ (v.1 = 0 ∧ u.1 = 2)) := by
  rfl

@[simp, grind =]
theorem chordCycle_adj (m : ℕ) (u v : Fin m) :
    (chordCycle m).Adj u v ↔ u ≠ v ∧
      ((u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) ∨
        (u.1 = 0 ∧ v.1 = m - 1) ∨ (v.1 = 0 ∧ u.1 = m - 1) ∨
        (u.1 = 0 ∧ v.1 = 2) ∨ (v.1 = 0 ∧ u.1 = 2)) := by
  rfl

/-- Decidable adjacency on `chordCycle m`. -/
instance instDecidableRelChordCycle (m : ℕ) : DecidableRel (chordCycle m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ _))

/-- For `4 ≤ m`, `chordCycle m` is connected. -/
theorem chordCycle_connected {m : ℕ} (hm : 4 ≤ m) : (chordCycle m).Connected := by
  have hreach : ∀ i : ℕ, ∀ hi : i < m,
      (chordCycle m).Reachable ⟨0, by omega⟩ ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero => intro hi; exact Reachable.refl _
    | succ j ih =>
      intro hj
      have hj' : j < m := by omega
      have hadj : (chordCycle m).Adj ⟨j, hj'⟩ ⟨j + 1, hj⟩ := by
        rw [chordCycle_adj]
        exact ⟨by simp [Fin.ext_iff], Or.inl (Or.inl rfl)⟩
      exact (ih hj').trans hadj.reachable
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  exact (hreach u.1 u.2).symm.trans (hreach v.1 v.2)

/-- Exact vertex degrees of `chordCycle m` for `4 ≤ m`: vertices `0` and `2` have degree `3`, and
all other vertices have degree `2`. -/
theorem chordCycle_degree {m : ℕ} (hm : 4 ≤ m) (v : Fin m) :
    (chordCycle m).degree v = if v.1 = 0 ∨ v.1 = 2 then 3 else 2 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hv0 : v.1 = 0
  · have hif : (if v.1 = 0 ∨ v.1 = 2 then 3 else 2) = 3 := by simp [hv0]
    rw [hif]
    have hset : (chordCycle m).neighborFinset v =
        {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨m - 1, by omega⟩} := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, chordCycle_adj, Fin.ext_iff, Finset.mem_insert,
        Finset.mem_singleton]
      omega
    rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Fin.ext_iff]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  · by_cases hv2 : v.1 = 2
    · have hif : (if v.1 = 0 ∨ v.1 = 2 then 3 else 2) = 3 := by simp [hv2]
      rw [hif]
      have hset : (chordCycle m).neighborFinset v =
          {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩} := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, chordCycle_adj, Fin.ext_iff, Finset.mem_insert,
          Finset.mem_singleton]
        omega
      rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton, Fin.ext_iff]; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
    · have hif : (if v.1 = 0 ∨ v.1 = 2 then 3 else 2) = 2 := by
        simp [hv0, hv2]
      rw [hif]
      by_cases hv1 : v.1 = 1
      · have hset : (chordCycle m).neighborFinset v =
            {⟨0, by omega⟩, ⟨2, by omega⟩} := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, chordCycle_adj, Fin.ext_iff,
            Finset.mem_insert, Finset.mem_singleton]
          omega
        rw [hset, Finset.card_insert_of_notMem, Finset.card_singleton]
        simp only [Finset.mem_singleton, Fin.ext_iff]; omega
      · by_cases hvm : v.1 = m - 1
        · have hset : (chordCycle m).neighborFinset v =
              {⟨0, by omega⟩, ⟨m - 2, by omega⟩} := by
            ext w
            simp only [SimpleGraph.mem_neighborFinset, chordCycle_adj, Fin.ext_iff,
              Finset.mem_insert, Finset.mem_singleton]
            omega
          rw [hset, Finset.card_insert_of_notMem, Finset.card_singleton]
          simp only [Finset.mem_singleton, Fin.ext_iff]; omega
        · have hset : (chordCycle m).neighborFinset v =
              {⟨v.1 - 1, by omega⟩, ⟨v.1 + 1, by omega⟩} := by
            ext w
            simp only [SimpleGraph.mem_neighborFinset, chordCycle_adj, Fin.ext_iff,
              Finset.mem_insert, Finset.mem_singleton]
            omega
          rw [hset, Finset.card_insert_of_notMem, Finset.card_singleton]
          simp only [Finset.mem_singleton, Fin.ext_iff]; omega

/-- For `4 ≤ m`, `chordCycle m` is a connected bicyclic graph. -/
theorem chordCycle_isBicyclic {m : ℕ} (hm : 4 ≤ m) : (chordCycle m).IsBicyclic := by
  refine ⟨chordCycle_connected hm, ?_⟩
  have hhand := (chordCycle m).sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Fin m, (chordCycle m).degree v = 2 * m + 2 := by
    have hpt : ∀ v : Fin m, (chordCycle m).degree v =
        2 + (if v.1 = 0 then 1 else 0) + (if v.1 = 2 then 1 else 0) := fun v ↦ by
      rw [chordCycle_degree hm v]
      by_cases h0 : v.1 = 0 <;> by_cases h2 : v.1 = 2 <;> simp [h0, h2]
    calc ∑ v : Fin m, (chordCycle m).degree v
        = ∑ v : Fin m, (2 + (if v.1 = 0 then 1 else 0) + (if v.1 = 2 then 1 else 0)) :=
          Finset.sum_congr rfl fun v _ ↦ hpt v
      _ = ∑ _v : Fin m, 2 + ∑ v : Fin m, (if v.1 = 0 then 1 else 0) +
            ∑ v : Fin m, (if v.1 = 2 then 1 else 0) := by
          simp only [Finset.sum_add_distrib]
      _ = 2 * m + 1 + 1 := by
          have hs0 : ∑ v : Fin m, (if v.1 = 0 then 1 else 0) = 1 :=
            sum_fin_ite_val ⟨0, by omega⟩ 1
          have hs2 : ∑ v : Fin m, (if v.1 = 2 then 1 else 0) = 1 :=
            sum_fin_ite_val ⟨2, by omega⟩ 1
          have hsc : ∑ _v : Fin m, 2 = 2 * m := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
          rw [hsc, hs0, hs2]
      _ = 2 * m + 2 := by ring
  rw [Fintype.card_fin]
  omega

end ChordCycle

/-! ### 2. Extremal Pendant-Attached Bicyclic Family -/

section SharpnessFamily

universe u

/-- Pendant counts attached to `chordCycle (k + 1)` to realize the extremal degree sequence
`(p + 3, Δ^k, 1^((Δ - 2) * k + p - 1))`: `p` pendants at `0`, `Δ - 3` at `2`, and `Δ - 2` at
every remaining vertex. -/
@[expose]
def sharpCount (Δ p k : ℕ) (v : Fin (k + 1)) : ℕ :=
  if v.1 = 0 then p else if v.1 = 2 then Δ - 3 else Δ - 2

theorem sharpCount_def (Δ p k : ℕ) (v : Fin (k + 1)) :
    sharpCount Δ p k v = if v.1 = 0 then p else if v.1 = 2 then Δ - 3 else Δ - 2 := by
  rfl

/-- Extremal bicyclic graph on `Fin (k + 1) ⊕ Σ w : Fin (k + 1), Fin (sharpCount Δ p k w)`
with `k` vertices of degree `Δ`, one vertex of degree `p + 3`, and `(Δ - 2) * k + p - 1`
pendant vertices (for `3 ≤ k`, `3 ≤ Δ`, `p ≤ Δ - 3`). -/
@[expose]
def sharpBicyclicGraph (Δ p k : ℕ) :
    SimpleGraph (Fin (k + 1) ⊕ Σ w : Fin (k + 1), Fin (sharpCount Δ p k w)) :=
  (chordCycle (k + 1)).attachPendants (sharpCount Δ p k)

theorem sharpBicyclicGraph_def (Δ p k : ℕ) :
    sharpBicyclicGraph Δ p k = (chordCycle (k + 1)).attachPendants (sharpCount Δ p k) := by
  rfl

/-- Decidable adjacency on `sharpBicyclicGraph Δ p k`. -/
instance instDecidableRelSharpBicyclicGraph (Δ p k : ℕ) :
    DecidableRel (sharpBicyclicGraph Δ p k).Adj :=
  inferInstanceAs (DecidableRel ((chordCycle (k + 1)).attachPendants (sharpCount Δ p k)).Adj)

private lemma sum_sharpCount {Δ p k : ℕ} (hk : 3 ≤ k) (hΔ : 3 ≤ Δ) :
    ∑ w : Fin (k + 1), sharpCount Δ p k w = p + (Δ - 3) + (k - 1) * (Δ - 2) := by
  have hpt : ∀ w : Fin (k + 1), sharpCount Δ p k w +
      (if w.1 = 0 then (Δ - 2) else 0) + (if w.1 = 2 then 1 else 0) =
      (Δ - 2) + (if w.1 = 0 then p else 0) := fun w ↦ by
    rw [sharpCount_def]
    by_cases h0 : w.1 = 0 <;> by_cases h2 : w.1 = 2 <;> simp [h0, h2] <;> omega
  have hsum := Finset.sum_congr rfl fun w (_ : w ∈ (Finset.univ : Finset (Fin (k + 1)))) ↦ hpt w
  simp only [Finset.sum_add_distrib] at hsum
  have hs0 : ∀ c : ℕ, ∑ w : Fin (k + 1), (if w.1 = 0 then c else 0) = c := fun c ↦
    sum_fin_ite_val ⟨0, by omega⟩ c
  have hs2 : ∑ w : Fin (k + 1), (if w.1 = 2 then 1 else 0) = 1 :=
    sum_fin_ite_val ⟨2, by omega⟩ 1
  have hconst : ∑ _w : Fin (k + 1), (Δ - 2) = (k + 1) * (Δ - 2) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hs0, hs2, hconst, hs0] at hsum
  have hk_mul : (k + 1) * (Δ - 2) = (k - 1) * (Δ - 2) + 2 * (Δ - 2) := by
    have : k + 1 = (k - 1) + 2 := by omega
    rw [this, Nat.add_mul]
  omega

/-- Exact vertex count of `sharpBicyclicGraph Δ p k`: `(Δ - 1) * k + p` for `3 ≤ k`, `3 ≤ Δ`. -/
theorem sharpBicyclicGraph_card {Δ p k : ℕ} (hk : 3 ≤ k) (hΔ : 3 ≤ Δ) :
    Fintype.card (Fin (k + 1) ⊕ Σ w : Fin (k + 1), Fin (sharpCount Δ p k w)) =
      (Δ - 1) * k + p := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  simp_rw [Fintype.card_fin]
  rw [sum_sharpCount hk hΔ]
  have hmul1 : (Δ - 1) * k = (Δ - 2) * k + k := by
    have : Δ - 1 = (Δ - 2) + 1 := by omega
    rw [this, Nat.add_mul, one_mul]
  have hmul2 : (k - 1) * (Δ - 2) + (Δ - 2) = k * (Δ - 2) := by
    have : k = (k - 1) + 1 := by omega
    conv_rhs => rw [this, Nat.add_mul, one_mul]
  rw [mul_comm (Δ - 2) k] at hmul1
  omega

/-- For `3 ≤ k`, `sharpBicyclicGraph Δ p k` is a connected bicyclic graph. -/
theorem sharpBicyclicGraph_isBicyclic {Δ p k : ℕ} (hk : 3 ≤ k) :
    (sharpBicyclicGraph Δ p k).IsBicyclic :=
  (isBicyclic_attachPendants_iff (chordCycle (k + 1)) (sharpCount Δ p k)).mpr
    (chordCycle_isBicyclic (by omega))

/-- Degrees of base vertices `Sum.inl w` in `sharpBicyclicGraph Δ p k` for `3 ≤ k`, `3 ≤ Δ`. -/
theorem sharpBicyclicGraph_degree_inl {Δ p k : ℕ} (hk : 3 ≤ k) (hΔ : 3 ≤ Δ) (w : Fin (k + 1)) :
    (sharpBicyclicGraph Δ p k).degree (Sum.inl w) = if w.1 = 0 then p + 3 else Δ := by
  have hdeg : (sharpBicyclicGraph Δ p k).degree (Sum.inl w) =
      (chordCycle (k + 1)).degree w + sharpCount Δ p k w :=
    degree_attachPendants_inl (chordCycle (k + 1)) (sharpCount Δ p k) w
  rw [hdeg, chordCycle_degree (by omega) w, sharpCount_def]
  by_cases h0 : w.1 = 0 <;> by_cases h2 : w.1 = 2 <;> simp [h0, h2] <;> omega

/-- Degrees of pendant vertices `Sum.inr q` in `sharpBicyclicGraph Δ p k` are `1`. -/
theorem sharpBicyclicGraph_degree_inr (Δ p k : ℕ)
    (q : Σ w : Fin (k + 1), Fin (sharpCount Δ p k w)) :
    (sharpBicyclicGraph Δ p k).degree (Sum.inr q) = 1 :=
  degree_attachPendants_inr (chordCycle (k + 1)) (sharpCount Δ p k) q

/-- For `3 ≤ k`, `3 ≤ Δ`, and `p ≤ Δ - 3`, the maximum degree of `sharpBicyclicGraph Δ p k`
equals `Δ`. -/
theorem sharpBicyclicGraph_maxDegree {Δ p k : ℕ} (hk : 3 ≤ k) (hΔ : 3 ≤ Δ) (hp : p ≤ Δ - 3) :
    (sharpBicyclicGraph Δ p k).maxDegree = Δ := by
  have hle : (sharpBicyclicGraph Δ p k).maxDegree ≤ Δ := by
    refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ ?_
    rintro (w | q)
    · rw [sharpBicyclicGraph_degree_inl hk hΔ w]
      split_ifs <;> omega
    · rw [sharpBicyclicGraph_degree_inr]; omega
  have hw2 : (sharpBicyclicGraph Δ p k).degree (Sum.inl ⟨2, by omega⟩) = Δ := by
    rw [sharpBicyclicGraph_degree_inl hk hΔ ⟨2, by omega⟩]
    simp
  have hge : Δ ≤ (sharpBicyclicGraph Δ p k).maxDegree :=
    calc Δ = (sharpBicyclicGraph Δ p k).degree (Sum.inl ⟨2, by omega⟩) := hw2.symm
      _ ≤ (sharpBicyclicGraph Δ p k).maxDegree :=
        (sharpBicyclicGraph Δ p k).degree_le_maxDegree (Sum.inl ⟨2, by omega⟩)
  omega

/-- Exact forgotten index of `sharpBicyclicGraph Δ p k` for `3 ≤ k`, `3 ≤ Δ`. -/
theorem sharpBicyclicGraph_forgottenIndex_general {Δ p k : ℕ} (hk : 3 ≤ k) (hΔ : 3 ≤ Δ) :
    (sharpBicyclicGraph Δ p k).forgottenIndex =
      ((Δ : ℝ) ^ 2 + Δ + 2) * (((Δ - 1) * k + p : ℕ) : ℝ) -
        (p : ℝ) * ((Δ : ℝ) ^ 2 + Δ + 2) +
        (p : ℝ) ^ 3 + 9 * (p : ℝ) ^ 2 + 28 * (p : ℝ) + 26 := by
  rw [SimpleGraph.forgottenIndex_eq_sum_degree_cube, Fintype.sum_sum_type]
  have hinl : ∑ w : Fin (k + 1), ((sharpBicyclicGraph Δ p k).degree (Sum.inl w) : ℝ) ^ 3 =
      ((p : ℝ) + 3) ^ 3 + (k : ℝ) * (Δ : ℝ) ^ 3 := by
    have hpt : ∀ w : Fin (k + 1), ((sharpBicyclicGraph Δ p k).degree (Sum.inl w) : ℝ) ^ 3 =
        (Δ : ℝ) ^ 3 + (if w.1 = 0 then ((p : ℝ) + 3) ^ 3 - (Δ : ℝ) ^ 3 else 0) := fun w ↦ by
      rw [sharpBicyclicGraph_degree_inl hk hΔ w]
      split_ifs <;> simp
    have hsum := Finset.sum_congr rfl fun w (_ : w ∈ (Finset.univ : Finset (Fin (k + 1)))) ↦ hpt w
    rw [hsum, Finset.sum_add_distrib]
    have hconst : ∑ _w : Fin (k + 1), (Δ : ℝ) ^ 3 = ((k : ℝ) + 1) * (Δ : ℝ) ^ 3 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; rfl
    have hs0 : ∑ w : Fin (k + 1),
        (if w.1 = 0 then ((p : ℝ) + 3) ^ 3 - (Δ : ℝ) ^ 3 else 0) =
        ((p : ℝ) + 3) ^ 3 - (Δ : ℝ) ^ 3 :=
      sum_fin_ite_val ⟨0, by omega⟩ (((p : ℝ) + 3) ^ 3 - (Δ : ℝ) ^ 3)
    rw [hconst, hs0]
    ring
  have hinr : ∑ q : Σ w : Fin (k + 1), Fin (sharpCount Δ p k w),
      ((sharpBicyclicGraph Δ p k).degree (Sum.inr q) : ℝ) ^ 3 =
      ((Δ : ℝ) - 2) * (k : ℝ) + (p : ℝ) - 1 := by
    have hpt : ∀ q : Σ w : Fin (k + 1), Fin (sharpCount Δ p k w),
        ((sharpBicyclicGraph Δ p k).degree (Sum.inr q) : ℝ) ^ 3 = (1 : ℝ) := fun q ↦ by
      rw [sharpBicyclicGraph_degree_inr]; norm_num
    rw [Finset.sum_congr rfl fun q _ ↦ hpt q, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    rw [sum_sharpCount hk hΔ]
    have h1 : (k - 1) * (Δ - 2) + (Δ - 2) = k * (Δ - 2) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_rhs => rw [hk1, Nat.add_mul, one_mul]
    rw [mul_comm k (Δ - 2)] at h1
    have hle1 : 1 ≤ (Δ - 2) * k + p := by
      have : 1 ≤ Δ - 2 := by omega
      nlinarith
    have hnat : p + (Δ - 3) + (k - 1) * (Δ - 2) = (Δ - 2) * k + p - 1 := by omega
    rw [hnat, Nat.cast_sub hle1]
    push_cast [show 2 ≤ Δ by omega]
    ring
  rw [hinl, hinr]
  have h1le : 1 ≤ Δ := by omega
  push_cast [h1le]
  ring

/-- Forgotten index of `sharpBicyclicGraph Δ 0 k` for `3 ≤ k` and `3 ≤ Δ`:
`((Δ : ℝ)^2 + Δ + 2) * ((Δ - 1) * k) + 26`. -/
theorem sharpBicyclicGraph_forgottenIndex_p0 {Δ k : ℕ} (hk : 3 ≤ k) (hΔ : 3 ≤ Δ) :
    (sharpBicyclicGraph Δ 0 k).forgottenIndex =
      ((Δ : ℝ) ^ 2 + Δ + 2) * (((Δ - 1) * k : ℕ) : ℝ) + 26 := by
  have h := sharpBicyclicGraph_forgottenIndex_general (Δ := Δ) (p := 0) hk hΔ
  simpa using h

/-- Forgotten index of `sharpBicyclicGraph Δ 1 k` for `3 ≤ k` and `4 ≤ Δ`:
`((Δ : ℝ)^2 + Δ + 2) * ((Δ - 1) * k + 1) - (Δ^2 + Δ - 62)`. -/
theorem sharpBicyclicGraph_forgottenIndex_p1 {Δ k : ℕ} (hk : 3 ≤ k) (hΔ : 4 ≤ Δ) :
    (sharpBicyclicGraph Δ 1 k).forgottenIndex =
      ((Δ : ℝ) ^ 2 + Δ + 2) * (((Δ - 1) * k + 1 : ℕ) : ℝ) -
        ((Δ : ℝ) ^ 2 + Δ - 62) := by
  have h := sharpBicyclicGraph_forgottenIndex_general (Δ := Δ) (p := 1) hk (by omega)
  rw [h]
  push_cast
  ring

private def uliftSharpGraph (Δ p k : ℕ) :
    SimpleGraph (ULift.{u} (Fin (k + 1) ⊕ Σ w : Fin (k + 1), Fin (sharpCount Δ p k w))) where
  Adj x y := (sharpBicyclicGraph Δ p k).Adj x.down y.down
  symm := ⟨fun _ _ h ↦ (sharpBicyclicGraph Δ p k).adj_symm h⟩
  loopless := ⟨fun x h ↦ (sharpBicyclicGraph Δ p k).loopless.irrefl x.down h⟩

private instance instDecidableRelUliftSharpGraph (Δ p k : ℕ) :
    DecidableRel (uliftSharpGraph.{u} Δ p k).Adj :=
  fun x y ↦ inferInstanceAs (Decidable ((sharpBicyclicGraph Δ p k).Adj x.down y.down))

private def uliftSharpGraphIso (Δ p k : ℕ) :
    uliftSharpGraph.{u} Δ p k ≃g sharpBicyclicGraph Δ p k where
  toEquiv := Equiv.ulift
  map_rel_iff' := Iff.rfl

private lemma uliftSharpGraph_maxDegree {Δ p k : ℕ} (hk : 3 ≤ k) (hΔ : 3 ≤ Δ) (hp : p ≤ Δ - 3) :
    (uliftSharpGraph.{u} Δ p k).maxDegree = Δ := by
  have hbase := sharpBicyclicGraph_maxDegree hk hΔ hp
  have hdeg : ∀ x, (uliftSharpGraph.{u} Δ p k).degree x =
      (sharpBicyclicGraph Δ p k).degree x.down :=
    fun x ↦ ((uliftSharpGraphIso.{u} Δ p k).degree_eq x).symm
  have hle : (uliftSharpGraph.{u} Δ p k).maxDegree ≤ Δ :=
    SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun x ↦ by
      rw [hdeg x]
      exact ((sharpBicyclicGraph Δ p k).degree_le_maxDegree x.down).trans hbase.le
  have hw2 : (sharpBicyclicGraph Δ p k).degree (Sum.inl ⟨2, by omega⟩) = Δ := by
    rw [sharpBicyclicGraph_degree_inl hk hΔ ⟨2, by omega⟩]; simp
  have hge : Δ ≤ (uliftSharpGraph.{u} Δ p k).maxDegree := by
    calc Δ = (sharpBicyclicGraph Δ p k).degree (Sum.inl ⟨2, by omega⟩) := hw2.symm
      _ = (uliftSharpGraph.{u} Δ p k).degree (ULift.up (Sum.inl ⟨2, by omega⟩)) :=
        (hdeg _).symm
      _ ≤ (uliftSharpGraph.{u} Δ p k).maxDegree :=
        (uliftSharpGraph.{u} Δ p k).degree_le_maxDegree _
  omega

/-- For every `Δ ≥ 3` and `k ≥ 3`, there exists a connected bicyclic graph in `Type u` of order
`n = (Δ - 1) * k` and maximum degree `Δ` attaining `(Δ^2 + Δ + 2) * n + 26`. -/
theorem exists_sharp_modEq_zero {Δ k : ℕ} (hk : 3 ≤ k) (hΔ : 3 ≤ Δ) :
    ∃ (V : Type u) (_ : Fintype V) (B : SimpleGraph V) (_ : DecidableRel B.Adj),
      B.IsBicyclic ∧ Fintype.card V = (Δ - 1) * k ∧ B.maxDegree = Δ ∧
        B.forgottenIndex = ((Δ : ℝ) ^ 2 + Δ + 2) * (Fintype.card V : ℝ) + 26 := by
  have hcard : Fintype.card
      (ULift.{u} (Fin (k + 1) ⊕ Σ w : Fin (k + 1), Fin (sharpCount Δ 0 k w))) =
      (Δ - 1) * k := by
    simpa using sharpBicyclicGraph_card (p := 0) hk hΔ
  refine ⟨_, inferInstance, uliftSharpGraph.{u} Δ 0 k, inferInstance,
    (uliftSharpGraphIso.{u} Δ 0 k).isBicyclic_iff.mpr (sharpBicyclicGraph_isBicyclic hk),
    hcard, uliftSharpGraph_maxDegree hk hΔ (Nat.zero_le _), ?_⟩
  rw [hcard, (uliftSharpGraphIso.{u} Δ 0 k).forgottenIndex_eq]
  exact sharpBicyclicGraph_forgottenIndex_p0 hk hΔ

/-- For every `Δ ≥ 4` and `k ≥ 3`, there exists a connected bicyclic graph in `Type u` of order
`n = (Δ - 1) * k + 1` and maximum degree `Δ` attaining `(Δ^2 + Δ + 2) * n - (Δ^2 + Δ - 62)`. -/
theorem exists_sharp_modEq_one {Δ k : ℕ} (hk : 3 ≤ k) (hΔ : 4 ≤ Δ) :
    ∃ (V : Type u) (_ : Fintype V) (B : SimpleGraph V) (_ : DecidableRel B.Adj),
      B.IsBicyclic ∧ Fintype.card V = (Δ - 1) * k + 1 ∧ B.maxDegree = Δ ∧
        B.forgottenIndex =
          ((Δ : ℝ) ^ 2 + Δ + 2) * (Fintype.card V : ℝ) - ((Δ : ℝ) ^ 2 + Δ - 62) := by
  have hcard : Fintype.card
      (ULift.{u} (Fin (k + 1) ⊕ Σ w : Fin (k + 1), Fin (sharpCount Δ 1 k w))) =
      (Δ - 1) * k + 1 := by
    simpa using sharpBicyclicGraph_card (p := 1) hk (by omega)
  refine ⟨_, inferInstance, uliftSharpGraph.{u} Δ 1 k, inferInstance,
    (uliftSharpGraphIso.{u} Δ 1 k).isBicyclic_iff.mpr (sharpBicyclicGraph_isBicyclic hk),
    hcard, uliftSharpGraph_maxDegree hk (by omega) (by omega), ?_⟩
  rw [hcard, (uliftSharpGraphIso.{u} Δ 1 k).forgottenIndex_eq]
  exact sharpBicyclicGraph_forgottenIndex_p1 hk hΔ

/-- For every `k ≥ 3` and `p < Δ - 3` (including `2 ≤ p < Δ - 3`), there exists a connected
bicyclic graph in `Type u` of order `n = (Δ - 1) * k + p` and maximum degree `Δ` attaining
`(Δ^2 + Δ + 2) * n - p * (Δ^2 + Δ + 2) + p^3 + 9 * p^2 + 28 * p + 26`. -/
theorem exists_sharp_modEq {Δ p k : ℕ} (hk : 3 ≤ k) (hp : p < Δ - 3) :
    ∃ (V : Type u) (_ : Fintype V) (B : SimpleGraph V) (_ : DecidableRel B.Adj),
      B.IsBicyclic ∧ Fintype.card V = (Δ - 1) * k + p ∧ B.maxDegree = Δ ∧
        B.forgottenIndex =
          ((Δ : ℝ) ^ 2 + Δ + 2) * (Fintype.card V : ℝ) -
            (p : ℝ) * ((Δ : ℝ) ^ 2 + Δ + 2) +
            (p : ℝ) ^ 3 + 9 * (p : ℝ) ^ 2 + 28 * (p : ℝ) + 26 := by
  have hΔ : 3 ≤ Δ := by omega
  have hcard : Fintype.card
      (ULift.{u} (Fin (k + 1) ⊕ Σ w : Fin (k + 1), Fin (sharpCount Δ p k w))) =
      (Δ - 1) * k + p := by
    simpa using sharpBicyclicGraph_card hk hΔ
  refine ⟨_, inferInstance, uliftSharpGraph.{u} Δ p k, inferInstance,
    (uliftSharpGraphIso.{u} Δ p k).isBicyclic_iff.mpr (sharpBicyclicGraph_isBicyclic hk),
    hcard, uliftSharpGraph_maxDegree hk hΔ (by omega), ?_⟩
  rw [hcard, (uliftSharpGraphIso.{u} Δ p k).forgottenIndex_eq]
  exact sharpBicyclicGraph_forgottenIndex_general hk hΔ

end SharpnessFamily

end Papers.arxiv_2102_02415
