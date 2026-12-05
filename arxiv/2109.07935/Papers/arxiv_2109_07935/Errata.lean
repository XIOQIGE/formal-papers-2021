module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vojtěch Dvořák, Harry Metrebian, "A new upper bound for the Ramsey number of fans",
arXiv:2109.07935 (v1), https://arxiv.org/abs/2109.07935 (DOI:
https://doi.org/10.1016/j.ejc.2022.103680). Original paper copyright (c) 2021-2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode and Section 5
thereof). Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2109_07935.HallAndMatching

import Mathlib.Tactic.FinCases

/-!
# Counterexample and Repair for a Proof Step in Lemma 2.3

This module documents and formalizes a statement discrepancy in the proof of Lemma 2.3 in
Dvořák and Metrebian, *A new upper bound for the Ramsey number of fans* (`septemberv1.tex`,
`arXiv:2109.07935v1`, line 166), together with an explicit 8-vertex counterexample graph and the
repaired Hall-deficiency inequality.

At line 166, after choosing `z ∈ A` with `|N(z) ∩ B| = d ≥ k / 2` and assuming there is no
matching of deficiency at most `d - k / 2` from `N(z) ∩ B` to `A \ {z}`, the proof invokes
Hall's deficiency theorem (Theorem 2.1) to assert the existence of `U ⊆ N(z) ∩ B`
satisfying the strict inequality `|N(U) ∩ A| < |U| - (d - k / 2)`. Because Hall's theorem is
applied with target set `A \ {z}` rather than `A`, the resulting violation instead satisfies
`|N(U) ∩ (A \ {z})| < |U| - (d - k / 2)`. Every vertex of `U` is adjacent to `z ∈ A` and `U`
is nonempty, so `z ∈ N(U) ∩ A` contributes `+1` to `|N(U) ∩ A| = |N(U) ∩ (A \ {z})| + 1`.
Consequently, the sharp bound on `N(U) ∩ A` is the non-strict inequality
`|N(U) ∩ A| ≤ |U| - (d - k / 2)` (with integer division `k / 2`, or when `k` is even; for odd
`k` and rational `k / 2`, Hall's theorem with integer deficiency bound `d - (k + 1) / 2` gives
`|N(U) ∩ A| ≤ |U| - (d - (k + 1) / 2)`).

## Main declarations

- `Papers.arxiv_2109_07935.erratumGraphFin8`, `Papers.arxiv_2109_07935.A₈`,
  `Papers.arxiv_2109_07935.B₈`:
  8-vertex counterexample graph (`k = 4`, `d = 2`, `z = 0`) with clique `A₈ = {0, 1, 2, 3}`,
  independent set `B₈ = {4, 5, 6, 7}`, and cross-edges `{0, 1} × {4, 5}` and `{2, 3} × {6, 7}`
  (`erratumGraphFin8_def`, `erratumGraphFin8_adj`, `instDecidableRelErratumGraphFin8Adj`,
  `A₈_def`, `mem_A₈`, `A₈_card`, `B₈_def`, `mem_B₈`, `B₈_card`).
- `Papers.arxiv_2109_07935.erratumGraphFin8_isClique_A`,
  `Papers.arxiv_2109_07935.erratumGraphFin8_isIndepSet_B`,
  `Papers.arxiv_2109_07935.erratumGraphFin8_disjoint`,
  `Papers.arxiv_2109_07935.erratumGraphFin8_union`,
  `Papers.arxiv_2109_07935.erratumGraphFin8_neighborsIn_B_zero`,
  `Papers.arxiv_2109_07935.erratumGraphFin8_card_neighborsIn_B_zero`,
  `Papers.arxiv_2109_07935.erratumGraphFin8_card_neighborsIn_B_eq_two`,
  `Papers.arxiv_2109_07935.erratumGraphFin8_compl_card_neighborsIn_A_eq_two`,
  `Papers.arxiv_2109_07935.erratumGraphFin8_compl_card_neighborsIn_A_le_two`,
  `Papers.arxiv_2109_07935.zero_mem_A₈`:
  verification of every standing and local hypothesis of Lemma 2.3 and lines 161–166 on
  `erratumGraphFin8`.
- `Papers.arxiv_2109_07935.erratumGraphFin8_no_low_deficiency_matching`,
  `Papers.arxiv_2109_07935.erratumGraphFin8_no_low_deficiency_isMatchOn`:
  proof that no matching from `erratumGraphFin8.neighborsIn B₈ {0}` to `A₈.erase 0` has
  deficiency at most `2 - 4 / 2 = 0`.
- `Papers.arxiv_2109_07935.erratumGraphFin8_card_le_card_neighborsIn_A`,
  `Papers.arxiv_2109_07935.erratum_line166_counterexample`:
  proof that every `U ⊆ erratumGraphFin8.neighborsIn B₈ {0}` satisfies
  `U.card ≤ (erratumGraphFin8.neighborsIn A₈ U).card`, refuting the strict inequality stated at
  line 166.
- `Papers.arxiv_2109_07935.repaired_line166_inequality`,
  `Papers.arxiv_2109_07935.repaired_line166_inequality_two_mul`:
  the repaired Hall-deficiency inequalities for `A.erase z` and `A` (in both natural-number
  integer-division `k / 2` form and exact scaled-by-`2` rational `k / 2` form).

## Source correspondence

Corresponds to `septemberv1.tex` (`arXiv:2109.07935v1`):
- Section 2, proof of Lemma 2.3, line 166:
  `Papers.arxiv_2109_07935.erratumGraphFin8`,
  `Papers.arxiv_2109_07935.erratumGraphFin8_no_low_deficiency_matching`,
  `Papers.arxiv_2109_07935.erratum_line166_counterexample`,
  `Papers.arxiv_2109_07935.repaired_line166_inequality`,
  `Papers.arxiv_2109_07935.repaired_line166_inequality_two_mul`.

## Formalization notes

- **Section 2, proof of Lemma 2.3 (`septemberv1.tex`, line 166, `arXiv:2109.07935v1`)**:
  Assuming no matching of deficiency at most `d - k / 2` exists from `N(z) ∩ B` to `A \ {z}`,
  the proof states via Theorem 2.1 that some `U ⊆ N(z) ∩ B` satisfies
  `|N(U) ∩ A| < |U| - (d - k / 2)`. This strict inequality omits the contribution of
  `z ∈ N(U) ∩ A`, which is adjacent to every vertex of `U` (and `U ≠ ∅` since `d - k / 2 ≥ 0`).
  The counterexample `Papers.arxiv_2109_07935.erratumGraphFin8` (`k = 4`, `d = 2`, `z = 0`)
  satisfies all standing and local hypotheses of lines 156–166
  (`Papers.arxiv_2109_07935.erratum_line166_counterexample`), while the sharp conclusion is proved
  in `Papers.arxiv_2109_07935.repaired_line166_inequality` and
  `Papers.arxiv_2109_07935.repaired_line166_inequality_two_mul`.
-/

@[expose] public section

namespace Papers.arxiv_2109_07935

open Finset SimpleGraph

/-! ### 1. Concrete Counterexample Graph on `Fin 8` -/

section CounterexampleFin8

/-- An `8`-vertex graph partitioning into a `4`-clique `A₈ = {0, 1, 2, 3}`, an independent set
`B₈ = {4, 5, 6, 7}`, and bipartite cross-edges `{0, 1} × {4, 5}` and `{2, 3} × {6, 7}`. -/
def erratumGraphFin8 : SimpleGraph (Fin 8) where
  Adj u v :=
    u ≠ v ∧
      ((u.val < 4 ∧ v.val < 4) ∨ u.val / 2 + 2 = v.val / 2 ∨ v.val / 2 + 2 = u.val / 2)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hne, ⟨hu, hv⟩ | h | h⟩
    · exact ⟨hne.symm, Or.inl ⟨hv, hu⟩⟩
    · exact ⟨hne.symm, Or.inr (Or.inr h)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl h)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional equality for `Papers.arxiv_2109_07935.erratumGraphFin8`. -/
theorem erratumGraphFin8_def :
    erratumGraphFin8 =
      { Adj := fun u v ↦ u ≠ v ∧
          ((u.val < 4 ∧ v.val < 4) ∨ u.val / 2 + 2 = v.val / 2 ∨ v.val / 2 + 2 = u.val / 2)
        symm := ⟨fun _ _ h ↦ by
          rcases h with ⟨hne, ⟨hu, hv⟩ | h | h⟩
          · exact ⟨hne.symm, Or.inl ⟨hv, hu⟩⟩
          · exact ⟨hne.symm, Or.inr (Or.inr h)⟩
          · exact ⟨hne.symm, Or.inr (Or.inl h)⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  rfl

/-- Adjacency characterization for `Papers.arxiv_2109_07935.erratumGraphFin8`. -/
@[simp, grind =]
theorem erratumGraphFin8_adj (u v : Fin 8) :
    erratumGraphFin8.Adj u v ↔
      u ≠ v ∧
        ((u.val < 4 ∧ v.val < 4) ∨ u.val / 2 + 2 = v.val / 2 ∨ v.val / 2 + 2 = u.val / 2) :=
  Iff.rfl

/-- Decidability of adjacency in `Papers.arxiv_2109_07935.erratumGraphFin8`. -/
scoped instance instDecidableRelErratumGraphFin8Adj : DecidableRel erratumGraphFin8.Adj :=
  fun u v ↦
    decidable_of_iff
      (u ≠ v ∧
        ((u.val < 4 ∧ v.val < 4) ∨ u.val / 2 + 2 = v.val / 2 ∨ v.val / 2 + 2 = u.val / 2))
      (erratumGraphFin8_adj u v).symm

/-- The `4`-element clique part `{0, 1, 2, 3}` of `Papers.arxiv_2109_07935.erratumGraphFin8`. -/
def A₈ : Finset (Fin 8) := {0, 1, 2, 3}

/-- Definitional equality for `Papers.arxiv_2109_07935.A₈`. -/
theorem A₈_def : A₈ = {0, 1, 2, 3} := rfl

/-- Membership characterization for `Papers.arxiv_2109_07935.A₈`. -/
@[simp, grind =]
theorem mem_A₈ (v : Fin 8) : v ∈ A₈ ↔ v.val < 4 := by
  fin_cases v <;> decide

/-- `Papers.arxiv_2109_07935.A₈` has cardinality `4`. -/
theorem A₈_card : A₈.card = 4 := by decide

/-- The `4`-element independent-set part `{4, 5, 6, 7}` of
`Papers.arxiv_2109_07935.erratumGraphFin8`. -/
def B₈ : Finset (Fin 8) := {4, 5, 6, 7}

/-- Definitional equality for `Papers.arxiv_2109_07935.B₈`. -/
theorem B₈_def : B₈ = {4, 5, 6, 7} := rfl

/-- Membership characterization for `Papers.arxiv_2109_07935.B₈`. -/
@[simp, grind =]
theorem mem_B₈ (v : Fin 8) : v ∈ B₈ ↔ 4 ≤ v.val := by
  fin_cases v <;> decide

/-- `Papers.arxiv_2109_07935.B₈` has cardinality `4`. -/
theorem B₈_card : B₈.card = 4 := by decide

/-- `Papers.arxiv_2109_07935.A₈` induces a clique in `Papers.arxiv_2109_07935.erratumGraphFin8`. -/
theorem erratumGraphFin8_isClique_A : erratumGraphFin8.IsClique (A₈ : Set (Fin 8)) := by
  intro u hu v hv huv
  rw [Finset.mem_coe, mem_A₈] at hu hv
  exact ⟨huv, Or.inl ⟨hu, hv⟩⟩

/-- `Papers.arxiv_2109_07935.B₈` induces an independent set in
`Papers.arxiv_2109_07935.erratumGraphFin8`. -/
theorem erratumGraphFin8_isIndepSet_B : erratumGraphFin8.IsIndepSet (B₈ : Set (Fin 8)) := by
  intro u hu v hv _ hadj
  rw [Finset.mem_coe, mem_B₈] at hu hv
  rcases hadj with ⟨_, ⟨hu4, _⟩ | h | h⟩ <;> omega

/-- `Papers.arxiv_2109_07935.A₈` and `Papers.arxiv_2109_07935.B₈` are disjoint. -/
theorem erratumGraphFin8_disjoint : Disjoint A₈ B₈ := by
  rw [Finset.disjoint_left]
  intro v hvA hvB
  rw [mem_A₈] at hvA
  rw [mem_B₈] at hvB
  omega

/-- `Papers.arxiv_2109_07935.A₈` and `Papers.arxiv_2109_07935.B₈` cover all vertices of `Fin 8`. -/
theorem erratumGraphFin8_union : A₈ ∪ B₈ = Finset.univ := by
  ext v
  simp only [mem_union, mem_A₈, mem_B₈, mem_univ, iff_true]
  omega

private lemma erratumGraphFin8_neighborsIn_B_cases {v : Fin 8} (hv : v ∈ A₈) :
    (v.val < 2 → erratumGraphFin8.neighborsIn B₈ {v} = {4, 5}) ∧
      (2 ≤ v.val → erratumGraphFin8.neighborsIn B₈ {v} = {6, 7}) := by
  rw [mem_A₈] at hv
  fin_cases v <;> simp at hv <;> constructor <;> intro h <;>
    first
    | (dsimp at h; omega)
    | (ext w; fin_cases w <;> simp)

/-- In `Papers.arxiv_2109_07935.erratumGraphFin8`, the neighborhood of `{0}` inside `B₈` is
`{4, 5}`. -/
theorem erratumGraphFin8_neighborsIn_B_zero :
    erratumGraphFin8.neighborsIn B₈ {0} = {4, 5} :=
  (erratumGraphFin8_neighborsIn_B_cases (by decide)).1 (by decide)

/-- In `Papers.arxiv_2109_07935.erratumGraphFin8`, vertex `0` has `2` neighbors in `B₈`. -/
theorem erratumGraphFin8_card_neighborsIn_B_zero :
    (erratumGraphFin8.neighborsIn B₈ {0}).card = 2 := by
  rw [erratumGraphFin8_neighborsIn_B_zero]
  decide

/-- Every vertex `v ∈ A₈` has exactly `2` neighbors in `B₈` in
`Papers.arxiv_2109_07935.erratumGraphFin8`. -/
theorem erratumGraphFin8_card_neighborsIn_B_eq_two :
    ∀ v ∈ A₈, (erratumGraphFin8.neighborsIn B₈ {v}).card = 2 := by
  intro v hv
  by_cases h2 : v.val < 2
  · rw [(erratumGraphFin8_neighborsIn_B_cases hv).1 h2]; decide
  · rw [(erratumGraphFin8_neighborsIn_B_cases hv).2 (by omega)]; decide

private lemma erratumGraphFin8_compl_neighborsIn_A_cases {w : Fin 8} (hw : w ∈ B₈) :
    (w.val < 6 → erratumGraphFin8ᶜ.neighborsIn A₈ {w} = {2, 3}) ∧
      (6 ≤ w.val → erratumGraphFin8ᶜ.neighborsIn A₈ {w} = {0, 1}) := by
  rw [mem_B₈] at hw
  fin_cases w <;> simp at hw <;> constructor <;> intro h <;>
    first
    | (dsimp at h; omega)
    | (ext v; fin_cases v <;> simp [compl_adj])

/-- Every vertex `w ∈ B₈` has exactly `2` non-neighbors in `A₈` in
`Papers.arxiv_2109_07935.erratumGraphFin8`. -/
theorem erratumGraphFin8_compl_card_neighborsIn_A_eq_two :
    ∀ w ∈ B₈, (erratumGraphFin8ᶜ.neighborsIn A₈ {w}).card = 2 := by
  intro w hw
  by_cases h6 : w.val < 6
  · rw [(erratumGraphFin8_compl_neighborsIn_A_cases hw).1 h6]; decide
  · rw [(erratumGraphFin8_compl_neighborsIn_A_cases hw).2 (by omega)]; decide

/-- Every vertex `w ∈ B₈` has at most `2` non-neighbors in `A₈` in
`Papers.arxiv_2109_07935.erratumGraphFin8`. -/
theorem erratumGraphFin8_compl_card_neighborsIn_A_le_two :
    ∀ w ∈ B₈, (erratumGraphFin8ᶜ.neighborsIn A₈ {w}).card ≤ 2 := fun w hw ↦
  (erratumGraphFin8_compl_card_neighborsIn_A_eq_two w hw).le

/-- Vertex `0` belongs to `Papers.arxiv_2109_07935.A₈`. -/
theorem zero_mem_A₈ : (0 : Fin 8) ∈ A₈ := by
  simp

/-- In `Papers.arxiv_2109_07935.erratumGraphFin8`, there is no injective matching from
`erratumGraphFin8.neighborsIn B₈ {0}` (`{4, 5}`) to `A₈.erase 0` (`{1, 2, 3}`) of deficiency at
most `2 - 4 / 2 = 0`. -/
theorem erratumGraphFin8_no_low_deficiency_matching :
    ¬ ∃ X₀ ⊆ erratumGraphFin8.neighborsIn B₈ {0}, ∃ f : Fin 8 → Fin 8,
      (erratumGraphFin8.neighborsIn B₈ {0}).card ≤ X₀.card + (2 - 4 / 2) ∧
        Set.InjOn f X₀ ∧ ∀ x ∈ X₀, f x ∈ A₈.erase 0 ∧ erratumGraphFin8.Adj x (f x) := by
  intro h
  have hHall := (hall_matching_deficiency_iff (H := erratumGraphFin8)
    (X := erratumGraphFin8.neighborsIn B₈ {0}) (Y := A₈.erase 0) (2 - 4 / 2)).mp h
  have hS := hHall (erratumGraphFin8.neighborsIn B₈ {0}) Subset.rfl
  have hN :
      erratumGraphFin8.neighborsIn (A₈.erase 0) (erratumGraphFin8.neighborsIn B₈ {0}) = {1} := by
    rw [erratumGraphFin8_neighborsIn_B_zero]
    ext a
    fin_cases a <;> simp
  rw [hN, erratumGraphFin8_card_neighborsIn_B_zero] at hS
  simp at hS

/-- Matching-predicate (`SimpleGraph.IsMatchOn`) form of
`Papers.arxiv_2109_07935.erratumGraphFin8_no_low_deficiency_matching`. -/
theorem erratumGraphFin8_no_low_deficiency_isMatchOn :
    ¬ ∃ M : Fin 8 → Option (Fin 8),
      erratumGraphFin8.IsMatchOn (erratumGraphFin8.neighborsIn B₈ {0} ∪ A₈.erase 0) M ∧
        (∀ u v, M u = some v →
          (u ∈ erratumGraphFin8.neighborsIn B₈ {0} ∧ v ∈ A₈.erase 0) ∨
            (u ∈ A₈.erase 0 ∧ v ∈ erratumGraphFin8.neighborsIn B₈ {0})) ∧
        2 * (erratumGraphFin8.neighborsIn B₈ {0}).card ≤
          matchedOn (erratumGraphFin8.neighborsIn B₈ {0} ∪ A₈.erase 0) M + 2 * (2 - 4 / 2) := by
  have hdisj : Disjoint (erratumGraphFin8.neighborsIn B₈ {0}) (A₈.erase 0) :=
    erratumGraphFin8_disjoint.symm.mono (neighborsIn_subset _ _ _) (erase_subset _ _)
  rw [hall_isMatchOn_deficiency_iff hdisj (2 - 4 / 2),
    ← hall_matching_deficiency_iff (H := erratumGraphFin8) (2 - 4 / 2)]
  exact erratumGraphFin8_no_low_deficiency_matching

/-- Every subset `U ⊆ erratumGraphFin8.neighborsIn B₈ {0}` satisfies
`U.card ≤ (erratumGraphFin8.neighborsIn A₈ U).card`. -/
theorem erratumGraphFin8_card_le_card_neighborsIn_A :
    ∀ U ⊆ erratumGraphFin8.neighborsIn B₈ {0},
      U.card ≤ (erratumGraphFin8.neighborsIn A₈ U).card := by
  intro U hU
  rw [erratumGraphFin8_neighborsIn_B_zero] at hU
  by_cases hEmpty : U = ∅
  · subst hEmpty; simp
  · obtain ⟨u, huU⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
    have hu45 : u = 4 ∨ u = 5 := by
      simpa using hU huU
    have h01 : ({0, 1} : Finset (Fin 8)) ⊆ erratumGraphFin8.neighborsIn A₈ U := by
      intro a ha
      refine mem_neighborsIn.mpr ⟨?_, u, huU, ?_⟩
      · fin_cases a <;> simp at ha ⊢
      · rcases hu45 with rfl | rfl <;> fin_cases a <;> simp at ha ⊢
    have hle2 : U.card ≤ 2 := (card_le_card hU).trans (by decide)
    have hge2 : 2 ≤ (erratumGraphFin8.neighborsIn A₈ U).card :=
      (by decide : 2 ≤ ({0, 1} : Finset (Fin 8)).card).trans (card_le_card h01)
    omega

/-- Counterexample showing that no subset `U ⊆ erratumGraphFin8.neighborsIn B₈ {0}` satisfies the
strict inequality `(erratumGraphFin8.neighborsIn A₈ U).card + (2 - 4 / 2) < U.card`. -/
theorem erratum_line166_counterexample :
    ¬ ∃ U ⊆ erratumGraphFin8.neighborsIn B₈ {0},
      (erratumGraphFin8.neighborsIn A₈ U).card + (2 - 4 / 2) < U.card := by
  rintro ⟨U, hU, hlt⟩
  have hle := erratumGraphFin8_card_le_card_neighborsIn_A U hU
  omega

end CounterexampleFin8

/-! ### 2. Repaired Hall-Deficiency Inequalities -/

section RepairedInequality

/-- Repaired Hall-deficiency inequality (integer-division `k / 2` form): if `z ∈ A` and there is
no injective matching from `H.neighborsIn B {z}` to `A.erase z` of deficiency at most `d - k / 2`,
then there exists a nonempty subset `U ⊆ H.neighborsIn B {z}` with
`(H.neighborsIn (A.erase z) U).card + (d - k / 2) < U.card`, and including the contribution of
`z ∈ H.neighborsIn A U` yields the sharp non-strict inequality
`(H.neighborsIn A U).card + (d - k / 2) ≤ U.card`. -/
theorem repaired_line166_inequality {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    {k d : ℕ} {A B : Finset W} {z : W} (hz : z ∈ A)
    (hno : ¬ ∃ X₀ ⊆ H.neighborsIn B {z}, ∃ f : W → W,
      (H.neighborsIn B {z}).card ≤ X₀.card + (d - k / 2) ∧
        Set.InjOn f X₀ ∧ ∀ x ∈ X₀, f x ∈ A.erase z ∧ H.Adj x (f x)) :
    ∃ U ⊆ H.neighborsIn B {z}, U.Nonempty ∧
      (H.neighborsIn (A.erase z) U).card + (d - k / 2) < U.card ∧
      (H.neighborsIn A U).card + (d - k / 2) ≤ U.card := by
  classical
  have hnot := (hall_matching_deficiency_iff (H := H) (X := H.neighborsIn B {z})
    (Y := A.erase z) (d - k / 2)).not.mp hno
  push Not at hnot
  obtain ⟨U, hUsub, hU⟩ := hnot
  have hUne : U.Nonempty := card_pos.mp (by omega)
  have hz_mem : z ∈ H.neighborsIn A U := by
    obtain ⟨u, huU⟩ := hUne
    obtain ⟨_, _, hzw, hzu⟩ := mem_neighborsIn.mp (hUsub huU)
    rw [mem_singleton.mp hzw] at hzu
    exact mem_neighborsIn.mpr ⟨hz, u, huU, hzu.symm⟩
  have hEq : H.neighborsIn A U = insert z (H.neighborsIn (A.erase z) U) := by
    ext a
    simp only [mem_neighborsIn, mem_insert, mem_erase]
    constructor
    · rintro ⟨haA, u, huU, hua⟩
      by_cases haz : a = z
      · exact Or.inl haz
      · exact Or.inr ⟨⟨haz, haA⟩, u, huU, hua⟩
    · rintro (rfl | ⟨⟨_, haA⟩, u, huU, hua⟩)
      · exact mem_neighborsIn.mp hz_mem
      · exact ⟨haA, u, huU, hua⟩
  have hz_not : z ∉ H.neighborsIn (A.erase z) U := fun h ↦
    (mem_erase.mp (mem_neighborsIn.mp h).1).1 rfl
  have hcard_eq : (H.neighborsIn A U).card = (H.neighborsIn (A.erase z) U).card + 1 := by
    rw [hEq, card_insert_of_notMem hz_not]
  exact ⟨U, hUsub, hUne, hU, by omega⟩

/-- Repaired Hall-deficiency inequality (scaled-by-`2` rational `k / 2` form): when `z ∈ A`,
`(H.neighborsIn B {z}).card = d`, and there is no injective matching from `H.neighborsIn B {z}`
to `A.erase z` of deficiency at most `d - k / 2` (equivalently
`2 * (H.neighborsIn B {z}).card ≤ 2 * X₀.card + (2 * d - k)`), there exists a nonempty subset
`U ⊆ H.neighborsIn B {z}` of cardinality at most `d` satisfying
`2 * (H.neighborsIn (A.erase z) U).card + (2 * d - k) < 2 * U.card`,
`(H.neighborsIn A U).card + (d - (k + 1) / 2) ≤ U.card`, and
`(H.neighborsIn A U).card ≤ (k + 1) / 2`. -/
theorem repaired_line166_inequality_two_mul {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    {k d : ℕ} {A B : Finset W} {z : W} (hz : z ∈ A)
    (hd : (H.neighborsIn B {z}).card = d)
    (hno : ¬ ∃ X₀ ⊆ H.neighborsIn B {z}, ∃ f : W → W,
      2 * (H.neighborsIn B {z}).card ≤ 2 * X₀.card + (2 * d - k) ∧
        Set.InjOn f X₀ ∧ ∀ x ∈ X₀, f x ∈ A.erase z ∧ H.Adj x (f x)) :
    ∃ U ⊆ H.neighborsIn B {z}, U.Nonempty ∧ U.card ≤ d ∧
      2 * (H.neighborsIn (A.erase z) U).card + (2 * d - k) < 2 * U.card ∧
      (H.neighborsIn A U).card + (d - (k + 1) / 2) ≤ U.card ∧
      (H.neighborsIn A U).card ≤ (k + 1) / 2 := by
  have hno_nat : ¬ ∃ X₀ ⊆ H.neighborsIn B {z}, ∃ f : W → W,
      (H.neighborsIn B {z}).card ≤ X₀.card + (d - (k + 1) / 2) ∧
        Set.InjOn f X₀ ∧ ∀ x ∈ X₀, f x ∈ A.erase z ∧ H.Adj x (f x) := by
    rintro ⟨X₀, hX₀, f, hcard, hinj, hf⟩
    exact hno ⟨X₀, hX₀, f, by omega, hinj, hf⟩
  obtain ⟨U, hUsub, hUne, hlt_nat, hle_nat⟩ := repaired_line166_inequality hz hno_nat
  have hUd : U.card ≤ d := hd ▸ card_le_card hUsub
  exact ⟨U, hUsub, hUne, hUd, by omega, hle_nat, by omega⟩

/-- Sanity check applying `Papers.arxiv_2109_07935.repaired_line166_inequality` to
`Papers.arxiv_2109_07935.erratumGraphFin8` (`k = 4`, `d = 2`, `z = 0`). -/
theorem erratumGraphFin8_repaired_line166_witness :
    ∃ U ⊆ erratumGraphFin8.neighborsIn B₈ {0}, U.Nonempty ∧
      (erratumGraphFin8.neighborsIn (A₈.erase 0) U).card + (2 - 4 / 2) < U.card ∧
      (erratumGraphFin8.neighborsIn A₈ U).card + (2 - 4 / 2) ≤ U.card :=
  repaired_line166_inequality zero_mem_A₈ erratumGraphFin8_no_low_deficiency_matching

end RepairedInequality

end Papers.arxiv_2109_07935
