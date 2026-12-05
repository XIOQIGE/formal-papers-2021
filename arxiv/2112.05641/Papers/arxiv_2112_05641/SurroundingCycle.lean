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

public import PaperLib.Combinatorics.Grid.StarBoundary
public import Papers.arxiv_2112_05641.BackboneIsolation

import Mathlib.Tactic.FinCases

/-!
# Surrounding 4-Connected Boundary Cycle and Case Classification

This module formalizes the surrounding plus-connected boundary `L_cyc(A)` around any isolated
dense component `T(A)` inside the padded grid box `[-1, N]^2` (`surroundingBoundary`), its
`4`-connectivity, sparsity on `inBox N N`, and the Case I / II / III cell classification from
Section 4 ("Isolated dense components") of Ganesan (`arXiv:2112.05641`).
-/

public section

namespace Papers.arxiv_2112_05641

open Combinatorics.Grid SimpleGraph Set

section SurroundingBoundaryDefs

/-- The padded grid box `[-1, N] × [-1, N]` in `ℤ²`, representing the `N × N` grid plus its
1-cell exterior annulus `S(1 + 2t_n) \ S`. -/
def inPaddedBox (N : ℕ) : Set (Fin 2 → ℤ) :=
  {v : Fin 2 → ℤ | -1 ≤ v 0 ∧ v 0 ≤ (N : ℤ) ∧ -1 ≤ v 1 ∧ v 1 ≤ (N : ℤ)}

theorem inPaddedBox_def (N : ℕ) :
    inPaddedBox N = {v : Fin 2 → ℤ | -1 ≤ v 0 ∧ v 0 ≤ (N : ℤ) ∧ -1 ≤ v 1 ∧ v 1 ≤ (N : ℤ)} := by
  rfl

@[simp]
theorem mem_inPaddedBox_iff {N : ℕ} {v : Fin 2 → ℤ} :
    v ∈ inPaddedBox N ↔ -1 ≤ v 0 ∧ v 0 ≤ (N : ℤ) ∧ -1 ≤ v 1 ∧ v 1 ≤ (N : ℤ) := by rfl

/-- The finite `4`-connected (`intLatticeGraph 2`) surrounding boundary `L_cyc(A)` of the dense
`8`-connected component `T(A)`, defined as the outer star boundary of `gridCoord N '' T(A)` into
its infinite complement component. -/
def surroundingBoundary (N : ℕ) (dense : Fin N × Fin N → Bool) (A : Fin N × Fin N) :
    Set (Fin 2 → ℤ) :=
  outerStarBoundary (gridCoord N '' denseComp N dense A)
    (infiniteComplComponent (gridCoord N '' denseComp N dense A))

theorem surroundingBoundary_def (N : ℕ) (dense : Fin N × Fin N → Bool) (A : Fin N × Fin N) :
    surroundingBoundary N dense A =
      outerStarBoundary (gridCoord N '' denseComp N dense A)
        (infiniteComplComponent (gridCoord N '' denseComp N dense A)) := by rfl

/-- Case I location predicate for cell `A`: `A` is within distance `2` cells of a corner of
`Fin N × Fin N`. -/
def isCaseI (N : ℕ) (A : Fin N × Fin N) : Prop :=
  (A.1.1 < 2 ∨ N ≤ A.1.1 + 2) ∧ (A.2.1 < 2 ∨ N ≤ A.2.1 + 2)

theorem isCaseI_def (N : ℕ) (A : Fin N × Fin N) :
    isCaseI N A = ((A.1.1 < 2 ∨ N ≤ A.1.1 + 2) ∧ (A.2.1 < 2 ∨ N ≤ A.2.1 + 2)) := by rfl

theorem isCaseI_iff (N : ℕ) (A : Fin N × Fin N) :
    isCaseI N A ↔ (A.1.1 < 2 ∨ N ≤ A.1.1 + 2) ∧ (A.2.1 < 2 ∨ N ≤ A.2.1 + 2) := by rfl

instance instDecidablePredIsCaseI (N : ℕ) : DecidablePred (isCaseI N) :=
  fun A ↦ inferInstanceAs (Decidable ((A.1.1 < 2 ∨ N ≤ A.1.1 + 2) ∧ (A.2.1 < 2 ∨ N ≤ A.2.1 + 2)))

/-- Case II location predicate for cell `A`: not in Case I, and within distance `3` cells of at
least one side of `Fin N × Fin N`. -/
def isCaseII (N : ℕ) (A : Fin N × Fin N) : Prop :=
  ¬ isCaseI N A ∧ (A.1.1 < 3 ∨ N ≤ A.1.1 + 3 ∨ A.2.1 < 3 ∨ N ≤ A.2.1 + 3)

theorem isCaseII_def (N : ℕ) (A : Fin N × Fin N) :
    isCaseII N A =
      (¬ isCaseI N A ∧ (A.1.1 < 3 ∨ N ≤ A.1.1 + 3 ∨ A.2.1 < 3 ∨ N ≤ A.2.1 + 3)) := by rfl

theorem isCaseII_iff (N : ℕ) (A : Fin N × Fin N) :
    isCaseII N A ↔ ¬ isCaseI N A ∧ (A.1.1 < 3 ∨ N ≤ A.1.1 + 3 ∨ A.2.1 < 3 ∨ N ≤ A.2.1 + 3) := by
  rfl

instance instDecidablePredIsCaseII (N : ℕ) : DecidablePred (isCaseII N) :=
  fun A ↦ inferInstanceAs
    (Decidable (¬ isCaseI N A ∧ (A.1.1 < 3 ∨ N ≤ A.1.1 + 3 ∨ A.2.1 < 3 ∨ N ≤ A.2.1 + 3)))

/-- Case III location predicate for cell `A`: `A` lies strictly at distance at least `3` cells
from all four sides of `Fin N × Fin N`. -/
def isCaseIII (N : ℕ) (A : Fin N × Fin N) : Prop :=
  3 ≤ A.1.1 ∧ A.1.1 + 3 < N ∧ 3 ≤ A.2.1 ∧ A.2.1 + 3 < N

theorem isCaseIII_def (N : ℕ) (A : Fin N × Fin N) :
    isCaseIII N A = (3 ≤ A.1.1 ∧ A.1.1 + 3 < N ∧ 3 ≤ A.2.1 ∧ A.2.1 + 3 < N) := by rfl

theorem isCaseIII_iff (N : ℕ) (A : Fin N × Fin N) :
    isCaseIII N A ↔ 3 ≤ A.1.1 ∧ A.1.1 + 3 < N ∧ 3 ≤ A.2.1 ∧ A.2.1 + 3 < N := by rfl

instance instDecidablePredIsCaseIII (N : ℕ) : DecidablePred (isCaseIII N) :=
  fun A ↦ inferInstanceAs (Decidable (3 ≤ A.1.1 ∧ A.1.1 + 3 < N ∧ 3 ≤ A.2.1 ∧ A.2.1 + 3 < N))

theorem caseI_or_caseII_or_caseIII (N : ℕ) (A : Fin N × Fin N) :
    isCaseI N A ∨ isCaseII N A ∨ isCaseIII N A := by
  by_cases h1 : isCaseI N A
  · exact Or.inl h1
  · by_cases h3 : isCaseIII N A
    · exact Or.inr (Or.inr h3)
    · rw [isCaseIII_iff] at h3; push Not at h3
      refine Or.inr (Or.inl ⟨h1, ?_⟩); omega

theorem not_caseI_of_caseIII {N : ℕ} {A : Fin N × Fin N} (h : isCaseIII N A) :
    ¬ isCaseI N A := by
  rw [isCaseIII_iff] at h; rw [isCaseI_iff]; omega

theorem card_filter_isCaseI_le (N : ℕ) :
    (Finset.univ.filter (isCaseI N)).card ≤ 16 := by
  classical
  let X : Finset (Fin N) := Finset.univ.filter fun i ↦ i.1 < 2 ∨ N ≤ i.1 + 2
  have hX : X.card ≤ 4 := by
    let S4 : Finset ℕ := {0, 1, N - 2, N - 1}
    have hcard_S4 : X.card ≤ S4.card := by
      refine Finset.card_le_card_of_injOn Fin.val (fun i hi ↦ ?_) (fun a _ b _ h ↦ Fin.ext h)
      rw [Finset.mem_coe] at hi
      dsimp only [X] at hi
      rw [Finset.mem_filter] at hi
      replace hi := hi.2
      simp only [S4, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      have hiN : i.1 < N := i.isLt
      rcases hi with hlt | hle
      · have hcases : i.1 = 0 ∨ i.1 = 1 := by omega
        rcases hcases with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
      · have hcases : i.1 = N - 2 ∨ i.1 = N - 1 := by omega
        rcases hcases with h2 | h1
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inr h1))
    have h4 : S4.card ≤ 4 := by
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      simp
    exact hcard_S4.trans h4
  have hsub : Finset.univ.filter (isCaseI N) ⊆ X ×ˢ X := fun A hA ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isCaseI_iff] at hA
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA.2⟩⟩
  calc (Finset.univ.filter (isCaseI N)).card ≤ (X ×ˢ X).card := Finset.card_le_card hsub
    _ = X.card * X.card := Finset.card_product X X
    _ ≤ 4 * 4 := Nat.mul_le_mul hX hX
    _ = 16 := rfl

theorem card_filter_isCaseII_le (N : ℕ) :
    (Finset.univ.filter (isCaseII N)).card ≤ 12 * N := by
  classical
  let X : Finset (Fin N) := Finset.univ.filter fun i ↦ i.1 < 3 ∨ N ≤ i.1 + 3
  have hX : X.card ≤ 6 := by
    let S6 : Finset ℕ := {0, 1, 2, N - 3, N - 2, N - 1}
    have hcard_S6 : X.card ≤ S6.card := by
      refine Finset.card_le_card_of_injOn Fin.val (fun i hi ↦ ?_) (fun a _ b _ h ↦ Fin.ext h)
      rw [Finset.mem_coe] at hi
      dsimp only [X] at hi
      rw [Finset.mem_filter] at hi
      replace hi := hi.2
      simp only [S6, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      have hiN : i.1 < N := i.isLt
      rcases hi with hlt | hle
      · have hcases : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
        rcases hcases with h0 | h1 | h2
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h2))
      · have hcases : i.1 = N - 3 ∨ i.1 = N - 2 ∨ i.1 = N - 1 := by omega
        rcases hcases with h3 | h2 | h1
        · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))
    have h6 : S6.card ≤ 6 := by
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      simp
    exact hcard_S6.trans h6
  have hsub : Finset.univ.filter (isCaseII N) ⊆ (X ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ X) := by
    intro A hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isCaseII_iff] at hA
    rcases hA.2 with h | h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩, Finset.mem_univ _⟩)
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩, Finset.mem_univ _⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩⟩)
  calc (Finset.univ.filter (isCaseII N)).card
      ≤ ((X ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ X)).card := Finset.card_le_card hsub
    _ ≤ (X ×ˢ Finset.univ).card + (Finset.univ ×ˢ X).card := Finset.card_union_le _ _
    _ = X.card * N + N * X.card := by simp [Finset.card_product]
    _ ≤ 6 * N + N * 6 := by gcongr
    _ = 12 * N := by ring

theorem card_filter_isCaseIII_le (N : ℕ) :
    (Finset.univ.filter (isCaseIII N)).card ≤ N ^ 2 := by
  calc (Finset.univ.filter (isCaseIII N)).card
      ≤ (Finset.univ : Finset (Fin N × Fin N)).card := Finset.card_filter_le _ _
    _ = N ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]

end SurroundingBoundaryDefs

section BoxComplementWalks

private lemma vec2_zero (a b : ℤ) : (![a, b] : Fin 2 → ℤ) 0 = a := rfl
private lemma vec2_one (a b : ℤ) : (![a, b] : Fin 2 → ℤ) 1 = b := rfl

private lemma vec2_eq_iff {u v : Fin 2 → ℤ} : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩,
    fun ⟨h0, h1⟩ ↦ by ext i; match i with | 0 => exact h0 | 1 => exact h1⟩

private def straightWalk2 (x : Fin 2 → ℤ) (i : Fin 2) (s : ℤ) (hs : s = 1 ∨ s = -1) :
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
    (Walk.cons hadj (straightWalk2 x' i s hs n)).copy rfl hEq

private lemma mem_support_straightWalk2 {x : Fin 2 → ℤ} {i : Fin 2} {s : ℤ} (hs : s = 1 ∨ s = -1)
    (n : ℕ) {z : Fin 2 → ℤ} (hz : z ∈ (straightWalk2 x i s hs n).support) :
    ∃ k : ℕ, k ≤ n ∧ z = x + intAxisPoint 2 i (s * k) := by
  induction n generalizing x with
  | zero =>
    simp only [straightWalk2, Walk.support_copy, Walk.support_nil, List.mem_singleton] at hz
    exact ⟨0, le_rfl, by simpa using hz⟩
  | succ n ih =>
    simp only [straightWalk2, Walk.support_copy, Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨0, Nat.zero_le _, by simp⟩
    · obtain ⟨k, hk, rfl⟩ := ih hz
      refine ⟨k + 1, Nat.succ_le_succ hk, ?_⟩
      ext j; simp only [Pi.add_apply, intAxisPoint_apply]
      split_ifs <;> [push_cast; skip] <;> ring

private lemma straightWalk2_to_target (x : Fin 2 → ℤ) (i : Fin 2) (t : ℤ) :
    ∃ w : (intLatticeGraph 2).Walk x (x + intAxisPoint 2 i (t - x i)),
      ∀ z ∈ w.support, (j : Fin 2) →
        (j = i → min (x i) t ≤ z i ∧ z i ≤ max (x i) t) ∧ (j ≠ i → z j = x j) := by
  by_cases hle : x i ≤ t
  · refine ⟨(straightWalk2 x i 1 (Or.inl rfl) (t - x i).toNat).copy rfl ?_, fun z hz j ↦ ?_⟩
    · congr 2; omega
    · rw [Walk.support_copy] at hz
      obtain ⟨k, hk, rfl⟩ := mem_support_straightWalk2 (Or.inl rfl) _ hz
      refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
      · subst hj; simp only [Pi.add_apply, intAxisPoint_apply_self]; omega
      · rw [Pi.add_apply, intAxisPoint_apply_of_ne 2 _ hj, add_zero]
  · refine ⟨(straightWalk2 x i (-1) (Or.inr rfl) (x i - t).toNat).copy rfl ?_, fun z hz j ↦ ?_⟩
    · congr 2; omega
    · rw [Walk.support_copy] at hz
      obtain ⟨k, hk, rfl⟩ := mem_support_straightWalk2 (Or.inr rfl) _ hz
      refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
      · subst hj; simp only [Pi.add_apply, intAxisPoint_apply_self]; omega
      · rw [Pi.add_apply, intAxisPoint_apply_of_ne 2 _ hj, add_zero]

private lemma walk_compl_inBox_to_anchor (N : ℕ) {x : Fin 2 → ℤ} (hx : x ∈ (inBox N N)ᶜ) :
    ∃ w : (intLatticeGraph 2).Walk ![-1, -1] x, ∀ z ∈ w.support, z ∈ (inBox N N)ᶜ := by
  have hx_or : (x 0 < 0 ∨ (N : ℤ) ≤ x 0) ∨ (x 1 < 0 ∨ (N : ℤ) ≤ x 1) := by
    rw [mem_compl_iff, mem_inBox_iff] at hx; omega
  have hwalk_to : ∃ w : (intLatticeGraph 2).Walk x ![-1, -1],
      ∀ z ∈ w.support, z ∈ (inBox N N)ᶜ := by
    rcases hx_or with hx0 | hx1
    · let m : Fin 2 → ℤ := ![x 0, -1]
      obtain ⟨w1, hw1⟩ := straightWalk2_to_target x 1 (-1)
      have hm1 : x + intAxisPoint 2 1 (-1 - x 1) = m :=
        vec2_eq_iff.mpr ⟨by simp [m], by simp [m]⟩
      obtain ⟨w2, hw2⟩ := straightWalk2_to_target m 0 (-1)
      have hm2 : m + intAxisPoint 2 0 (-1 - m 0) = ![-1, -1] :=
        vec2_eq_iff.mpr ⟨by simp [m], by simp [m]⟩
      refine ⟨(w1.copy rfl hm1).append (w2.copy rfl hm2), fun z hz ↦ ?_⟩
      rw [Walk.mem_support_append_iff] at hz
      rcases hz with hz | hz
      · rw [Walk.support_copy] at hz
        have h0 := (hw1 z hz 0).2 (by decide)
        rw [mem_compl_iff, mem_inBox_iff]; omega
      · rw [Walk.support_copy] at hz
        have h1 := (hw2 z hz 1).2 (by decide)
        rw [mem_compl_iff, mem_inBox_iff]; simp [m] at h1; omega
    · let m : Fin 2 → ℤ := ![-1, x 1]
      obtain ⟨w1, hw1⟩ := straightWalk2_to_target x 0 (-1)
      have hm1 : x + intAxisPoint 2 0 (-1 - x 0) = m :=
        vec2_eq_iff.mpr ⟨by simp [m], by simp [m]⟩
      obtain ⟨w2, hw2⟩ := straightWalk2_to_target m 1 (-1)
      have hm2 : m + intAxisPoint 2 1 (-1 - m 1) = ![-1, -1] :=
        vec2_eq_iff.mpr ⟨by simp [m], by simp [m]⟩
      refine ⟨(w1.copy rfl hm1).append (w2.copy rfl hm2), fun z hz ↦ ?_⟩
      rw [Walk.mem_support_append_iff] at hz
      rcases hz with hz | hz
      · rw [Walk.support_copy] at hz
        have h1 := (hw1 z hz 1).2 (by decide)
        rw [mem_compl_iff, mem_inBox_iff]; omega
      · rw [Walk.support_copy] at hz
        have h0 := (hw2 z hz 0).2 (by decide)
        rw [mem_compl_iff, mem_inBox_iff]; simp [m] at h0; omega
  obtain ⟨w, hw⟩ := hwalk_to
  exact ⟨w.reverse, fun z hz ↦
    hw z (by rw [Walk.support_reverse, List.mem_reverse] at hz; exact hz)⟩

private lemma compl_inBox_subset_infiniteComplComponent {N M : ℕ} {dense : Fin N × Fin N → Bool}
    {A : Fin N × Fin N}
    (hiso : ∀ z ∈ denseComp N dense A, intLInfDist (gridCoord N A) (gridCoord N z) ≤ 2 * M - 1) :
    (inBox N N)ᶜ ⊆ infiniteComplComponent (gridCoord N '' denseComp N dense A) := by
  let D := gridCoord N '' denseComp N dense A
  have hD_ball : D ⊆ (intLInfBall (gridCoord N A) (2 * M - 1) : Set (Fin 2 → ℤ)) := by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_intLInfBall.mpr (hiso z hz)
  have hball_inf :=
    compl_intLInfBall_subset_infiniteComplComponent (d := 2) (by decide) hD_ball
  let y₀ : Fin 2 → ℤ := ![-(2 * (M : ℤ) + 1), -(2 * (M : ℤ) + 1)]
  have hy₀_not_box : y₀ ∈ (inBox N N)ᶜ := by
    rw [mem_compl_iff, mem_inBox_iff]; simp [y₀]; omega
  have hy₀_inf : y₀ ∈ infiniteComplComponent D := by
    refine hball_inf ?_
    rw [mem_compl_iff, Finset.mem_coe, mem_intLInfBall, not_le, intLInfDist_def, intLInfNorm_def]
    have hlt : 2 * M - 1 < ((gridCoord N A - y₀) 0).natAbs := by
      simp only [Pi.sub_apply, gridCoord_apply_zero, y₀, vec2_zero]; omega
    exact lt_of_lt_of_le hlt
      (Finset.le_sup (f := fun i : Fin 2 ↦ ((gridCoord N A - y₀) i).natAbs)
        (Finset.mem_univ (0 : Fin 2)))
  have hD_box : D ⊆ inBox N N := gridCoord_image_denseComp_subset_inBox dense A
  have hanchor : ![-1, -1] ∈ infiniteComplComponent D := by
    obtain ⟨w, hw⟩ := walk_compl_inBox_to_anchor N hy₀_not_box
    have hrec : ∀ {u v : Fin 2 → ℤ} (q : (intLatticeGraph 2).Walk u v),
        (∀ z ∈ q.support, z ∈ (inBox N N)ᶜ) →
        v ∈ infiniteComplComponent D → u ∈ infiniteComplComponent D := by
      intro u v q hq hv; induction q with
      | nil => exact hv
      | @cons u w' v hadj _ ih =>
        have hw'_inf := ih (fun z hz ↦ hq z (List.mem_cons_of_mem u hz)) hv
        have hu_compl : u ∈ Dᶜ := fun huD ↦ hq u List.mem_cons_self (hD_box huD)
        exact mem_infiniteComplComponent_of_adj hw'_inf hu_compl hadj.symm
    exact hrec w hw hy₀_inf
  intro x hx
  obtain ⟨w, hw⟩ := walk_compl_inBox_to_anchor N hx
  have hrec : ∀ {u v : Fin 2 → ℤ} (q : (intLatticeGraph 2).Walk u v),
      (∀ z ∈ q.support, z ∈ (inBox N N)ᶜ) →
      u ∈ infiniteComplComponent D → v ∈ infiniteComplComponent D := by
    intro u v q hq hu; induction q with
    | nil => exact hu
    | @cons u w' v hadj q' ih =>
      have hw'_supp : w' ∈ (Walk.cons hadj q').support := by
        rw [Walk.support_cons]; exact List.mem_cons_of_mem u (Walk.start_mem_support q')
      have hw'_compl : w' ∈ Dᶜ := fun hwD ↦ hq w' hw'_supp (hD_box hwD)
      exact ih (fun z hz ↦ hq z (List.mem_cons_of_mem u hz))
        (mem_infiniteComplComponent_of_adj hu hw'_compl hadj)
  exact hrec w hw hanchor

end BoxComplementWalks

section SurroundingBoundaryProperties

theorem surroundingBoundary_finite {N : ℕ} (dense : Fin N × Fin N → Bool) (A : Fin N × Fin N) :
    (surroundingBoundary N dense A).Finite := by
  have hD : (gridCoord N '' denseComp N dense A).Finite :=
    (finite_inBox N N).subset (gridCoord_image_denseComp_subset_inBox dense A)
  exact finite_outerStarBoundary hD _

theorem surroundingBoundary_nonempty {N : ℕ} {dense : Fin N × Fin N → Bool} {A : Fin N × Fin N}
    (hA : dense A = true) :
    (surroundingBoundary N dense A).Nonempty := by
  have hD : (gridCoord N '' denseComp N dense A).Finite :=
    (finite_inBox N N).subset (gridCoord_image_denseComp_subset_inBox dense A)
  have hDne : (gridCoord N '' denseComp N dense A).Nonempty :=
    ⟨gridCoord N A, A, self_mem_denseComp hA, rfl⟩
  exact nonempty_outerStarBoundary_infiniteComplComponent (d := 2) (by decide) hD hDne

theorem surroundingBoundary_latticePreconnected {N : ℕ} (dense : Fin N × Fin N → Bool)
    (A : Fin N × Fin N) :
    ((intLatticeGraph 2).induce (surroundingBoundary N dense A)).Preconnected := by
  have hD : (gridCoord N '' denseComp N dense A).Finite :=
    (finite_inBox N N).subset (gridCoord_image_denseComp_subset_inBox dense A)
  exact isPreconnected_intLatticeGraph_outerStarBoundary_infiniteComplComponent (d := 2)
    (by decide) hD (gridCoord_image_denseComp_starPreconnected dense A)

theorem surroundingBoundary_subset_inPaddedBox {N : ℕ} {dense : Fin N × Fin N → Bool}
    {A : Fin N × Fin N} :
    surroundingBoundary N dense A ⊆ inPaddedBox N := by
  intro v hv
  rw [surroundingBoundary_def, mem_outerStarBoundary_iff] at hv
  obtain ⟨hv_inf, u, hu_D, huv⟩ := hv
  have hu_box : u ∈ inBox N N := gridCoord_image_denseComp_subset_inBox dense A hu_D
  rw [mem_inBox_iff] at hu_box
  rw [intStarGraph_adj_iff] at huv
  have h0 := (intLInfDist_le_iff.mp huv.le) 0
  have h1 := (intLInfDist_le_iff.mp huv.le) 1
  rw [mem_inPaddedBox_iff]; omega

theorem surroundingBoundary_subset_intLInfBall {N M : ℕ} {dense : Fin N × Fin N → Bool}
    {A : Fin N × Fin N} (hM : 1 ≤ M)
    (hiso : ∀ z ∈ denseComp N dense A, intLInfDist (gridCoord N A) (gridCoord N z) ≤ 2 * M - 1) :
    surroundingBoundary N dense A ⊆ (intLInfBall (gridCoord N A) (2 * M) : Set (Fin 2 → ℤ)) := by
  intro v hv
  rw [surroundingBoundary_def, mem_outerStarBoundary_iff] at hv
  obtain ⟨_, u, hu_D, huv⟩ := hv
  obtain ⟨z, hz, rfl⟩ := hu_D
  rw [Finset.mem_coe, mem_intLInfBall]
  rw [intStarGraph_adj_iff] at huv
  have hz_bd := hiso z hz
  have htri := intLInfDist_triangle (gridCoord N A) (gridCoord N z) v
  omega

theorem surroundingBoundary_inter_inBox_sparse {N : ℕ} {dense : Fin N × Fin N → Bool}
    {A : Fin N × Fin N} {v : Fin 2 → ℤ}
    (hv : v ∈ surroundingBoundary N dense A ∩ inBox N N) :
    ∃ ij : Fin N × Fin N, gridCoord N ij = v ∧ dense ij = false := by
  rcases hv with ⟨hv_L, hv_box⟩
  rw [mem_inBox_iff] at hv_box
  let ij : Fin N × Fin N := (⟨v 0 |>.toNat, by omega⟩, ⟨v 1 |>.toNat, by omega⟩)
  have hij_eq : gridCoord N ij = v := vec2_eq_iff.mpr ⟨by simp [ij]; omega, by simp [ij]; omega⟩
  refine ⟨ij, hij_eq, ?_⟩
  by_contra hd
  have hd_true : dense ij = true := Bool.eq_true_of_not_eq_false hd
  rw [surroundingBoundary_def, mem_outerStarBoundary_iff] at hv_L
  obtain ⟨hv_inf, u, hu_D, huv⟩ := hv_L
  obtain ⟨z, hz, rfl⟩ := hu_D
  rw [intStarGraph_adj_iff, ← hij_eq] at huv
  have hcomp_eq : denseComp N dense z = denseComp N dense ij :=
    denseComp_eq_of_adj (dense_of_mem_denseComp hz) hd_true huv.le
  have hij_mem : ij ∈ denseComp N dense A := by
    rw [← denseComp_eq_of_mem hz, hcomp_eq]; exact self_mem_denseComp hd_true
  have hv_D : v ∈ gridCoord N '' denseComp N dense A := ⟨ij, hij_mem, hij_eq⟩
  exact (infiniteComplComponent_subset_compl _ hv_inf) hv_D

theorem walk_to_compl_inBox_meets_surroundingBoundary {N : ℕ} (dense : Fin N × Fin N → Bool)
    {A : Fin N × Fin N} (hA : dense A = true) {w : Fin 2 → ℤ} (hw : w ∈ (inBox N N)ᶜ)
    (p : (intLatticeGraph 2).Walk (gridCoord N A) w) :
    ∃ z ∈ p.support, z ∈ surroundingBoundary N dense A := by
  let D := gridCoord N '' denseComp N dense A
  have hD_box : D ⊆ inBox N N := gridCoord_image_denseComp_subset_inBox dense A
  have hA_D : gridCoord N A ∈ D := ⟨A, self_mem_denseComp hA, rfl⟩
  have hrec : ∀ {u v : Fin 2 → ℤ} (q : (intLatticeGraph 2).Walk u v),
      u ∈ (infiniteComplComponent D)ᶜ → v ∈ infiniteComplComponent D →
      ∃ z ∈ q.support, z ∈ surroundingBoundary N dense A := by
    intro u v q hu hv; induction q with
    | nil => exact absurd hv hu
    | @cons u w' v hadj q' ih =>
      have hw'_supp : w' ∈ (Walk.cons hadj q').support := by
        rw [Walk.support_cons]; exact List.mem_cons_of_mem u (Walk.start_mem_support q')
      by_cases hw' : w' ∈ infiniteComplComponent D
      · refine ⟨w', hw'_supp, ?_⟩
        rw [surroundingBoundary_def, ← outerStarBoundary_compl_infiniteComplComponent D,
          mem_outerStarBoundary_iff]
        have hl1 : intL1Dist u w' = 1 :=
          (intLatticeGraph_adj_iff_intL1Dist_eq_one (d := 2)).mp hadj
        have hlinf_le : intLInfDist u w' ≤ 1 := (intLInfDist_le_intL1Dist u w').trans_eq hl1
        have hlinf_pos : 0 < intLInfDist u w' :=
          Nat.pos_of_ne_zero fun h0 ↦ hadj.ne (intLInfDist_eq_zero_iff.mp h0)
        exact ⟨hw', u, hu, (intStarGraph_adj_iff (d := 2)).mpr (le_antisymm hlinf_le hlinf_pos)⟩
      · obtain ⟨z, hz, hzL⟩ := ih hw' hv
        exact ⟨z, List.mem_cons_of_mem u hz, hzL⟩
  have hA_K : gridCoord N A ∈ (infiniteComplComponent D)ᶜ :=
    subset_compl_infiniteComplComponent D hA_D
  have hw_inf : w ∈ infiniteComplComponent D := by
    by_contra hnot
    obtain ⟨qw, hqw⟩ := walk_compl_inBox_to_anchor N hw
    have hinf_compl : w ∈ Dᶜ := fun hwD ↦ hw (hD_box hwD)
    let ray : ℕ → Fin 2 → ℤ := fun k ↦ ![-(k : ℤ) - 1, -1]
    have hray_compl : ∀ k : ℕ, ray k ∈ (inBox N N)ᶜ := fun k ↦ by
      rw [mem_compl_iff, mem_inBox_iff]; simp [ray]
    have hray_reach : ∀ k : ℕ, ((intLatticeGraph 2).induce Dᶜ).Reachable ⟨w, hinf_compl⟩
        ⟨ray k, fun h ↦ hray_compl k (hD_box h)⟩ := by
      intro k
      have hwalk_neg : ∃ wk : (intLatticeGraph 2).Walk ![-1, -1] (ray k),
          ∀ z ∈ wk.support, z ∈ (inBox N N)ᶜ := by
        refine ⟨(straightWalk2 ![-1, -1] 0 (-1) (Or.inr rfl) k).copy rfl ?_, fun z hz ↦ ?_⟩
        · ext i; fin_cases i <;> simp [ray, intAxisPoint_apply]; ring
        · rw [Walk.support_copy] at hz
          obtain ⟨j, _, rfl⟩ := mem_support_straightWalk2 (Or.inr rfl) k hz
          rw [mem_compl_iff, mem_inBox_iff]; simp [intAxisPoint_apply]
      obtain ⟨wk, hwk⟩ := hwalk_neg
      exact ⟨(qw.reverse.append wk).induce Dᶜ fun z hz ↦ by
        rw [Walk.mem_support_append_iff] at hz
        rcases hz with hz | hz
        · rw [Walk.support_reverse, List.mem_reverse] at hz
          exact fun h ↦ hqw z hz (hD_box h)
        · exact fun h ↦ hwk z hz (hD_box h)⟩
    have hinf_set : {y : (Dᶜ : Set (Fin 2 → ℤ)) |
        ((intLatticeGraph 2).induce Dᶜ).Reachable ⟨w, hinf_compl⟩ y}.Infinite := by
      refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦
        (⟨ray k, fun h ↦ hray_compl k (hD_box h)⟩ : (Dᶜ : Set (Fin 2 → ℤ)))) ?_ hray_reach
      intro a b hab
      have h0 := congr_fun (congrArg Subtype.val hab) 0
      simp [ray] at h0; omega
    exact hnot (mem_infiniteComplComponent_iff.mpr ⟨hinf_compl, hinf_set⟩)
  exact hrec p hA_K hw_inf

theorem compl_infiniteComplComponent_core {N M : ℕ} {dense : Fin N × Fin N → Bool}
    {A : Fin N × Fin N} (hA : dense A = true)
    (hiso : ∀ z ∈ denseComp N dense A, intLInfDist (gridCoord N A) (gridCoord N z) ≤ 2 * M - 1) :
    let D := gridCoord N '' denseComp N dense A
    let K := (infiniteComplComponent D)ᶜ
    K.Finite ∧ K.Nonempty ∧ K ⊆ inBox N N ∧ ((intStarGraph 2).induce K).Preconnected ∧
      gridCoord N A ∈ K ∧
      K ⊆ (intLInfBall (gridCoord N A) (2 * M - 1) : Set (Fin 2 → ℤ)) := by
  intro D K
  have hD_fin : D.Finite :=
    (finite_inBox N N).subset (gridCoord_image_denseComp_subset_inBox dense A)
  have hD_ne : D.Nonempty := ⟨gridCoord N A, A, self_mem_denseComp hA, rfl⟩
  have hD_ball : D ⊆ (intLInfBall (gridCoord N A) (2 * M - 1) : Set (Fin 2 → ℤ)) := by
    rintro _ ⟨z, hz, rfl⟩; exact mem_intLInfBall.mpr (hiso z hz)
  have hK_fin : K.Finite := finite_compl_infiniteComplComponent (d := 2) (by decide) hD_fin
  have hA_K : gridCoord N A ∈ K :=
    subset_compl_infiniteComplComponent D ⟨A, self_mem_denseComp hA, rfl⟩
  have hK_box : K ⊆ inBox N N := fun x hx ↦ by
    by_contra hx_not
    exact hx (compl_inBox_subset_infiniteComplComponent hiso hx_not)
  have hK_conn : ((intStarGraph 2).induce K).Preconnected :=
    isPreconnected_intStarGraph_compl_infiniteComplComponent hD_ne
      (gridCoord_image_denseComp_starPreconnected dense A)
  have hK_ball : K ⊆ (intLInfBall (gridCoord N A) (2 * M - 1) : Set (Fin 2 → ℤ)) :=
    fun x hx ↦ by
      by_contra hx_not
      exact hx
        (compl_intLInfBall_subset_infiniteComplComponent (d := 2) (by decide) hD_ball hx_not)
  exact ⟨hK_fin, ⟨gridCoord N A, hA_K⟩, hK_box, hK_conn, hA_K, hK_ball⟩

end SurroundingBoundaryProperties

end Papers.arxiv_2112_05641
