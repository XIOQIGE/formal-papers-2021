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
public import Papers.arxiv_2102_02415.DegreeExcess

import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Upper Bounds on the Forgotten Index of Bicyclic Graphs (`arXiv:2102.02415v1`)

This module formalizes the deficiency-parameter decomposition (`r = k - n_Δ`, Case 0 impossibility,
and strict suboptimality for `r ≥ 1` in Cases 2–4) together with compiled Theorem 3, repaired
Theorem 4, and repaired Theorem 5 of A. Jahanbani, L. Shahbazi, S. M. Sheikholeslami, R. Rasi, and
J. Rodríguez, *New upper bounds for the forgotten index among bicyclic graphs*
(`arXiv:2102.02415v1`), under standard Lean axioms. (In `main.tex` lines 31–34, `corollary` and
`remark` share the `theorem` counter, so Section 2 compiles as Corollary 1, Remark 2, Theorem 3,
Theorem 4, and Theorem 5.)

## Main declarations

- `Papers.«arxiv-2102.02415».degreeCount_maxDegree_le_of_card_eq`,
  `Papers.«arxiv-2102.02415».sum_subMaxDegree_degreeCount_eq`,
  `Papers.«arxiv-2102.02415».forgottenIndex_lt_dominant_of_degreeCount_lt`:
  Case 0 upper bound `n_Δ ≤ k`, exact sub-maximum excess sum `(Δ - 1) * (k - n_Δ) + p + 2`, and
  strict suboptimality whenever `n_Δ < (n + 2) / (Δ - 1)` (`r ≥ 1`, Cases 2–4).
- `Papers.«arxiv-2102.02415».forgottenIndex_le_of_modEq_zero`,
  `Papers.«arxiv-2102.02415».forgottenIndex_lt_of_modEq_zero_of_degreeCount_lt`:
  Theorem 3 (`n ≡ 0 [MOD Δ - 1]`, `F(G) ≤ (Δ^2 + Δ + 2) * n + 26`) and strict inequality for
  `4 ≤ Δ` when `n_Δ < n / (Δ - 1)`.
- `Papers.«arxiv-2102.02415».forgottenIndex_le_of_modEq_one`,
  `Papers.«arxiv-2102.02415».forgottenIndex_lt_of_modEq_one_of_degreeCount_lt`:
  repaired Theorem 4 (`n ≡ 1 [MOD Δ - 1]`, `F(G) ≤ (Δ^2 + Δ + 2) * n - (Δ^2 + Δ - 62)`, repairing
  `6` to `62`) and strict inequality for `5 ≤ Δ` when `n_Δ < n / (Δ - 1)`.
- `Papers.«arxiv-2102.02415».forgottenIndex_le_of_modEq`,
  `Papers.«arxiv-2102.02415».forgottenIndex_lt_of_modEq_of_degreeCount_lt`:
  repaired Theorem 5 (`n ≡ p [MOD Δ - 1]` with `p < Δ - 3`, covering `2 ≤ p < Δ - 3`, restoring
  the leading factor `n`) and strict inequality when `n_Δ < n / (Δ - 1)`.

## Source correspondence

- `main.tex` (`arXiv:2102.02415v1`):
  - Section 2, Theorem 3 and proof Cases 0–4 (`main.tex` lines 189–317):
    `degreeCount_maxDegree_le_of_card_eq`, `sum_subMaxDegree_degreeCount_eq`,
    `forgottenIndex_le_of_modEq_zero`, `forgottenIndex_lt_of_modEq_zero_of_degreeCount_lt`.
  - Section 2, Theorem 4 and proof Cases 0–4 (`main.tex` lines 319–464, repaired constant `62`):
    `forgottenIndex_le_of_modEq_one`, `forgottenIndex_lt_of_modEq_one_of_degreeCount_lt` (see
    `Papers.«arxiv-2102.02415».Counterexamples` for literal counterexamples).
  - Section 2, Theorem 5 and proof Cases 0–4 (`main.tex` lines 467–607, repaired leading term):
    `forgottenIndex_le_of_modEq`, `forgottenIndex_lt_of_modEq_of_degreeCount_lt` (see
    `Papers.«arxiv-2102.02415».Counterexamples` for a literal counterexample).

## Formalization notes

See `README.md` (`## Formalization Notes`, items 2 and 3) and compiling counterexamples in
`Papers.«arxiv-2102.02415».Counterexamples`.
-/

public section

open SimpleGraph
open scoped BigOperators Finset

namespace Papers.arxiv_2102_02415

/-! ### 1. Deficiency Decomposition (`r = k - n_Δ`) and Dominant-Partition Evaluation -/

section DeficiencyAndDominantEval

variable {V : Type*} [Fintype V]

/-- When `Fintype.card V = (G.maxDegree - 1) * k + p` with `p + 2 < G.maxDegree - 1`, a connected
bicyclic graph `G` has at most `k` vertices of maximum degree (`n_Δ ≤ k`, ruling out `r ≤ -1`). -/
theorem degreeCount_maxDegree_le_of_card_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBicyclic) {k p : ℕ} (hn : Fintype.card V = (G.maxDegree - 1) * k + p)
    (hp : p + 2 < G.maxDegree - 1) :
    degreeCount G G.maxDegree ≤ k := by
  have hΔ : 3 ≤ G.maxDegree := three_le_maxDegree_of_isBicyclic hG
  have hsum := sum_pred_mul_degreeCount_eq_card_add_two hG
  have hmem : G.maxDegree ∈ Finset.Icc 2 G.maxDegree := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hsingle : (G.maxDegree - 1) * degreeCount G G.maxDegree ≤
      ∑ i ∈ Finset.Icc 2 G.maxDegree, (i - 1) * degreeCount G i :=
    Finset.single_le_sum (f := fun i ↦ (i - 1) * degreeCount G i) (fun _ _ ↦ Nat.zero_le _) hmem
  have hlt : (G.maxDegree - 1) * degreeCount G G.maxDegree < (G.maxDegree - 1) * (k + 1) := by
    rw [hsum, hn] at hsingle
    have hmul : (G.maxDegree - 1) * (k + 1) = (G.maxDegree - 1) * k + (G.maxDegree - 1) :=
      Nat.mul_succ _ _
    omega
  have hlt_k : degreeCount G G.maxDegree < k + 1 := Nat.lt_of_mul_lt_mul_left hlt
  omega

/-- Sub-maximum degree-excess identity: when `Fintype.card V = (G.maxDegree - 1) * k + p` and
`p + 2 < G.maxDegree - 1`, setting `r = k - degreeCount G G.maxDegree` gives
`∑_{i = 2}^{Δ - 1} (i - 1) * n_i = (Δ - 1) * r + p + 2`. -/
theorem sum_subMaxDegree_degreeCount_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBicyclic) {k p : ℕ} (hn : Fintype.card V = (G.maxDegree - 1) * k + p)
    (hp : p + 2 < G.maxDegree - 1) :
    ∑ i ∈ Finset.Icc 2 (G.maxDegree - 1), (i - 1) * degreeCount G i =
      (G.maxDegree - 1) * (k - degreeCount G G.maxDegree) + p + 2 := by
  have hΔ : 3 ≤ G.maxDegree := three_le_maxDegree_of_isBicyclic hG
  have hle : degreeCount G G.maxDegree ≤ k := degreeCount_maxDegree_le_of_card_eq hG hn hp
  have hsum := sum_pred_mul_degreeCount_eq_card_add_two hG
  have hIcc : Finset.Icc 2 G.maxDegree =
      insert G.maxDegree (Finset.Icc 2 (G.maxDegree - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotMem : G.maxDegree ∉ Finset.Icc 2 (G.maxDegree - 1) := by
    simp only [Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert hnotMem, hn] at hsum
  have hsplit : (G.maxDegree - 1) * (k - degreeCount G G.maxDegree) +
      (G.maxDegree - 1) * degreeCount G G.maxDegree = (G.maxDegree - 1) * k := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  omega

/-- Whenever `degreeCount G G.maxDegree < (Fintype.card V + 2) / (G.maxDegree - 1)` (corresponding
to positive deficiency `r ≥ 1`), `G.forgottenIndex` is strictly smaller than the
`(G.maxDegree - 1)`-dominant partition bound. -/
theorem forgottenIndex_lt_dominant_of_degreeCount_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBicyclic)
    (hlt : degreeCount G G.maxDegree < (Fintype.card V + 2) / (G.maxDegree - 1)) :
    G.forgottenIndex < (Fintype.card V : ℝ) +
      (shiftedCubeExcess (dominantPartition (G.maxDegree - 1) (Fintype.card V + 2)
        (by have := three_le_maxDegree_of_isBicyclic hG; omega)) : ℝ) := by
  have hΔ : 3 ≤ G.maxDegree := three_le_maxDegree_of_isBicyclic hG
  have hM : 1 ≤ G.maxDegree - 1 := by omega
  have hne : degreeExcessPartition G hG ≠ dominantPartition (G.maxDegree - 1)
      (Fintype.card V + 2) hM := by
    intro heq
    have hcnt := count_degreeExcessPartition_parts hG (k := G.maxDegree - 1) hM
    rw [Nat.sub_add_cancel (by omega : 1 ≤ G.maxDegree), heq,
      count_dominantPartition_self] at hcnt
    omega
  rw [forgottenIndex_eq_card_add_shiftedCubeExcess hG]
  have hlt_nat := shiftedCubeExcess_lt_of_ne_dominant hM
    (degreeExcessPartition_isBoundedPartition hG) hne
  have hlt_real : (shiftedCubeExcess (degreeExcessPartition G hG) : ℝ) <
      (shiftedCubeExcess (dominantPartition (G.maxDegree - 1) (Fintype.card V + 2) hM) : ℝ) := by
    exact_mod_cast hlt_nat
  linarith

private lemma cast_shiftedCubeExcess_dominantPartition (M m : ℕ) (hM : 1 ≤ M) :
    (shiftedCubeExcess (dominantPartition M m hM) : ℝ) =
      ((m / M : ℕ) : ℝ) * (((M : ℝ) + 1) ^ 3 - 1) +
        ((((m % M : ℕ) : ℝ) + 1) ^ 3 - 1) := by
  rw [shiftedCubeExcess_dominantPartition M m hM]
  have h1 : 1 ≤ (M + 1) ^ 3 := Nat.one_le_pow 3 (M + 1) (by omega)
  have h2 : 1 ≤ (m % M + 1) ^ 3 := Nat.one_le_pow 3 (m % M + 1) (by omega)
  push_cast [h1, h2]
  rfl

private lemma dominant_eval_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBicyclic) (k r : ℕ)
    (hdiv : (Fintype.card V + 2) / (G.maxDegree - 1) = k)
    (hrem : (Fintype.card V + 2) % (G.maxDegree - 1) = r) :
    (Fintype.card V : ℝ) +
      (shiftedCubeExcess (dominantPartition (G.maxDegree - 1) (Fintype.card V + 2)
        (by have := three_le_maxDegree_of_isBicyclic hG; omega)) : ℝ) =
      (Fintype.card V : ℝ) +
        ((k : ℝ) * ((((G.maxDegree - 1 : ℕ) : ℝ) + 1) ^ 3 - 1) +
          (((r : ℝ) + 1) ^ 3 - 1)) := by
  have hM : 1 ≤ G.maxDegree - 1 := by have := three_le_maxDegree_of_isBicyclic hG; omega
  rw [cast_shiftedCubeExcess_dominantPartition (G.maxDegree - 1) (Fintype.card V + 2) hM,
    hdiv, hrem]

private lemma forgottenIndex_le_dominant_eval {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBicyclic) (k r : ℕ)
    (hdiv : (Fintype.card V + 2) / (G.maxDegree - 1) = k)
    (hrem : (Fintype.card V + 2) % (G.maxDegree - 1) = r) :
    G.forgottenIndex ≤ (Fintype.card V : ℝ) +
      ((k : ℝ) * ((((G.maxDegree - 1 : ℕ) : ℝ) + 1) ^ 3 - 1) +
        (((r : ℝ) + 1) ^ 3 - 1)) :=
  (forgottenIndex_le_dominantPartition hG).trans_eq (dominant_eval_eq hG k r hdiv hrem)

end DeficiencyAndDominantEval

/-! ### 2. Main Upper Bounds and Strict Suboptimality (Cases `r ≥ 1`) -/

section MainBounds

variable {V : Type*} [Fintype V]

/-- For every connected bicyclic graph `G` of order `n` and maximum degree `Δ` satisfying
`n ≡ 0 [MOD Δ - 1]`, `G.forgottenIndex ≤ (Δ^2 + Δ + 2) * n + 26`. -/
theorem forgottenIndex_le_of_modEq_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBicyclic) (hmod : Fintype.card V ≡ 0 [MOD G.maxDegree - 1]) :
    G.forgottenIndex ≤
      ((G.maxDegree : ℝ) ^ 2 + (G.maxDegree : ℝ) + 2) * (Fintype.card V : ℝ) + 26 := by
  have hΔ : 3 ≤ G.maxDegree := three_le_maxDegree_of_isBicyclic hG
  have hrem : Fintype.card V % (G.maxDegree - 1) = 0 := by simpa [Nat.ModEq] using hmod
  set k := Fintype.card V / (G.maxDegree - 1)
  have hn_eq : Fintype.card V = (G.maxDegree - 1) * k := by
    have hdiv := Nat.div_add_mod (Fintype.card V) (G.maxDegree - 1)
    rw [hrem, add_zero] at hdiv
    exact hdiv.symm
  rcases eq_or_lt_of_le hΔ with hΔ3 | hΔ4
  · have hΔ_val : G.maxDegree = 3 := hΔ3.symm
    have hm : Fintype.card V + 2 = 2 * (k + 1) := by rw [hn_eq, hΔ_val]; omega
    have hbound := forgottenIndex_le_dominant_eval hG (k + 1) 0
      (by rw [show G.maxDegree - 1 = 2 by omega, hm, Nat.mul_div_right _ (by decide)])
      (by rw [show G.maxDegree - 1 = 2 by omega, hm, Nat.mul_mod_right])
    rw [hΔ_val] at hbound ⊢
    norm_num at hbound ⊢
    have hn_real : (Fintype.card V : ℝ) = 2 * (k : ℝ) := by rw [hn_eq, hΔ_val]; norm_num
    linarith
  · have hbound := forgottenIndex_le_dominant_eval hG k 2
      (by rw [hn_eq, add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < G.maxDegree - 1),
        Nat.div_eq_of_lt (by omega : 2 < G.maxDegree - 1), zero_add])
      (by rw [hn_eq, add_comm, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega : 2 < G.maxDegree - 1)])
    have hsub : ((G.maxDegree - 1 : ℕ) : ℝ) = (G.maxDegree : ℝ) - 1 := by
      push_cast [show 1 ≤ G.maxDegree by omega]; rfl
    have hn_real : (Fintype.card V : ℝ) = ((G.maxDegree : ℝ) - 1) * (k : ℝ) := by
      rw [hn_eq]; push_cast [show 1 ≤ G.maxDegree by omega]; rfl
    rw [hsub] at hbound
    calc G.forgottenIndex
        ≤ (Fintype.card V : ℝ) + ((k : ℝ) * (((G.maxDegree : ℝ) - 1 + 1) ^ 3 - 1) +
            (((2 : ℝ) + 1) ^ 3 - 1)) := hbound
      _ = ((G.maxDegree : ℝ) ^ 2 + (G.maxDegree : ℝ) + 2) * (Fintype.card V : ℝ) + 26 := by
          rw [hn_real]; ring

/-- For `4 ≤ G.maxDegree` and `n ≡ 0 [MOD Δ - 1]`, any connected bicyclic graph `G` with fewer than
`n / (Δ - 1)` maximum-degree vertices (`r ≥ 1`) satisfies the strict inequality
`G.forgottenIndex < (Δ^2 + Δ + 2) * n + 26`. -/
theorem forgottenIndex_lt_of_modEq_zero_of_degreeCount_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBicyclic) (hΔ4 : 4 ≤ G.maxDegree)
    (hmod : Fintype.card V ≡ 0 [MOD G.maxDegree - 1])
    (hlt : degreeCount G G.maxDegree < Fintype.card V / (G.maxDegree - 1)) :
    G.forgottenIndex <
      ((G.maxDegree : ℝ) ^ 2 + (G.maxDegree : ℝ) + 2) * (Fintype.card V : ℝ) + 26 := by
  have hrem : Fintype.card V % (G.maxDegree - 1) = 0 := by simpa [Nat.ModEq] using hmod
  set k := Fintype.card V / (G.maxDegree - 1)
  have hn_eq : Fintype.card V = (G.maxDegree - 1) * k := by
    have hdiv := Nat.div_add_mod (Fintype.card V) (G.maxDegree - 1)
    rw [hrem, add_zero] at hdiv
    exact hdiv.symm
  have hdiv : (Fintype.card V + 2) / (G.maxDegree - 1) = k := by
    rw [hn_eq, add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < G.maxDegree - 1),
      Nat.div_eq_of_lt (by omega : 2 < G.maxDegree - 1), zero_add]
  have hmod2 : (Fintype.card V + 2) % (G.maxDegree - 1) = 2 := by
    rw [hn_eq, add_comm, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : 2 < G.maxDegree - 1)]
  have hlt_dom := forgottenIndex_lt_dominant_of_degreeCount_lt hG (hdiv.symm ▸ hlt)
  rw [dominant_eval_eq hG k 2 hdiv hmod2] at hlt_dom
  have hsub : ((G.maxDegree - 1 : ℕ) : ℝ) = (G.maxDegree : ℝ) - 1 := by
    push_cast [show 1 ≤ G.maxDegree by omega]; rfl
  have hn_real : (Fintype.card V : ℝ) = ((G.maxDegree : ℝ) - 1) * (k : ℝ) := by
    rw [hn_eq]; push_cast [show 1 ≤ G.maxDegree by omega]; rfl
  rw [hsub] at hlt_dom
  calc G.forgottenIndex
      < (Fintype.card V : ℝ) + ((k : ℝ) * (((G.maxDegree : ℝ) - 1 + 1) ^ 3 - 1) +
          (((2 : ℝ) + 1) ^ 3 - 1)) := hlt_dom
    _ = ((G.maxDegree : ℝ) ^ 2 + (G.maxDegree : ℝ) + 2) * (Fintype.card V : ℝ) + 26 := by
        rw [hn_real]; ring

/-- For every connected bicyclic graph `G` of order `n` and maximum degree `Δ` satisfying
`n ≡ 1 [MOD Δ - 1]`, `G.forgottenIndex ≤ (Δ^2 + Δ + 2) * n - (Δ^2 + Δ - 62)`. -/
theorem forgottenIndex_le_of_modEq_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBicyclic) (hmod : Fintype.card V ≡ 1 [MOD G.maxDegree - 1]) :
    G.forgottenIndex ≤
      ((G.maxDegree : ℝ) ^ 2 + (G.maxDegree : ℝ) + 2) * (Fintype.card V : ℝ) -
        ((G.maxDegree : ℝ) ^ 2 + (G.maxDegree : ℝ) - 62) := by
  have hΔ : 3 ≤ G.maxDegree := three_le_maxDegree_of_isBicyclic hG
  have hrem : Fintype.card V % (G.maxDegree - 1) = 1 := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < G.maxDegree - 1)] using hmod
  set k := Fintype.card V / (G.maxDegree - 1)
  have hn_eq : Fintype.card V = (G.maxDegree - 1) * k + 1 := by
    have hdiv := Nat.div_add_mod (Fintype.card V) (G.maxDegree - 1)
    rw [hrem] at hdiv
    exact hdiv.symm
  by_cases hΔ3 : G.maxDegree = 3
  · have hm : Fintype.card V + 2 = 1 + 2 * (k + 1) := by rw [hn_eq, hΔ3]; omega
    have hbound := forgottenIndex_le_dominant_eval hG (k + 1) 1
      (by rw [show G.maxDegree - 1 = 2 by omega, hm, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (by decide : 1 < 2), zero_add])
      (by rw [show G.maxDegree - 1 = 2 by omega, hm, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by decide : 1 < 2)])
    rw [hΔ3] at hbound ⊢
    norm_num at hbound ⊢
    have hn_real : (Fintype.card V : ℝ) = 2 * (k : ℝ) + 1 := by rw [hn_eq, hΔ3]; norm_num
    linarith
  · by_cases hΔ4 : G.maxDegree = 4
    · have hm : Fintype.card V + 2 = 3 * (k + 1) := by rw [hn_eq, hΔ4]; omega
      have hbound := forgottenIndex_le_dominant_eval hG (k + 1) 0
        (by rw [show G.maxDegree - 1 = 3 by omega, hm, Nat.mul_div_right _ (by decide)])
        (by rw [show G.maxDegree - 1 = 3 by omega, hm, Nat.mul_mod_right])
      rw [hΔ4] at hbound ⊢
      norm_num at hbound ⊢
      have hn_real : (Fintype.card V : ℝ) = 3 * (k : ℝ) + 1 := by rw [hn_eq, hΔ4]; norm_num
      linarith
    · have hm : Fintype.card V + 2 = 3 + (G.maxDegree - 1) * k := by rw [hn_eq]; omega
      have hbound := forgottenIndex_le_dominant_eval hG k 3
        (by rw [hm, Nat.add_mul_div_left _ _ (by omega : 0 < G.maxDegree - 1),
          Nat.div_eq_of_lt (by omega : 3 < G.maxDegree - 1), zero_add])
        (by rw [hm, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega : 3 < G.maxDegree - 1)])
      have hsub : ((G.maxDegree - 1 : ℕ) : ℝ) = (G.maxDegree : ℝ) - 1 := by
        push_cast [show 1 ≤ G.maxDegree by omega]; rfl
      have hn_real : (Fintype.card V : ℝ) = ((G.maxDegree : ℝ) - 1) * (k : ℝ) + 1 := by
        rw [hn_eq]; push_cast [show 1 ≤ G.maxDegree by omega]; rfl
      rw [hsub] at hbound
      calc G.forgottenIndex
          ≤ (Fintype.card V : ℝ) + ((k : ℝ) * (((G.maxDegree : ℝ) - 1 + 1) ^ 3 - 1) +
              (((3 : ℝ) + 1) ^ 3 - 1)) := hbound
        _ = ((G.maxDegree : ℝ) ^ 2 + (G.maxDegree : ℝ) + 2) * (Fintype.card V : ℝ) -
              ((G.maxDegree : ℝ) ^ 2 + (G.maxDegree : ℝ) - 62) := by
            rw [hn_real]; ring

/-- For `5 ≤ G.maxDegree` and `n ≡ 1 [MOD Δ - 1]`, any connected bicyclic graph `G` with fewer than
`n / (Δ - 1)` maximum-degree vertices (`r ≥ 1`) satisfies the strict inequality
`G.forgottenIndex < (Δ^2 + Δ + 2) * n - (Δ^2 + Δ - 62)`. -/
theorem forgottenIndex_lt_of_modEq_one_of_degreeCount_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBicyclic) (hΔ5 : 5 ≤ G.maxDegree)
    (hmod : Fintype.card V ≡ 1 [MOD G.maxDegree - 1])
    (hlt : degreeCount G G.maxDegree < Fintype.card V / (G.maxDegree - 1)) :
    G.forgottenIndex <
      ((G.maxDegree : ℝ) ^ 2 + (G.maxDegree : ℝ) + 2) * (Fintype.card V : ℝ) -
        ((G.maxDegree : ℝ) ^ 2 + (G.maxDegree : ℝ) - 62) := by
  have hrem : Fintype.card V % (G.maxDegree - 1) = 1 := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < G.maxDegree - 1)] using hmod
  set k := Fintype.card V / (G.maxDegree - 1)
  have hn_eq : Fintype.card V = (G.maxDegree - 1) * k + 1 := by
    have hdiv := Nat.div_add_mod (Fintype.card V) (G.maxDegree - 1)
    rw [hrem] at hdiv
    exact hdiv.symm
  have hm : Fintype.card V + 2 = 3 + (G.maxDegree - 1) * k := by rw [hn_eq]; omega
  have hdiv : (Fintype.card V + 2) / (G.maxDegree - 1) = k := by
    rw [hm, Nat.add_mul_div_left _ _ (by omega : 0 < G.maxDegree - 1),
      Nat.div_eq_of_lt (by omega : 3 < G.maxDegree - 1), zero_add]
  have hmod3 : (Fintype.card V + 2) % (G.maxDegree - 1) = 3 := by
    rw [hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 3 < G.maxDegree - 1)]
  have hlt_dom := forgottenIndex_lt_dominant_of_degreeCount_lt hG (hdiv.symm ▸ hlt)
  rw [dominant_eval_eq hG k 3 hdiv hmod3] at hlt_dom
  have hsub : ((G.maxDegree - 1 : ℕ) : ℝ) = (G.maxDegree : ℝ) - 1 := by
    push_cast [show 1 ≤ G.maxDegree by omega]; rfl
  have hn_real : (Fintype.card V : ℝ) = ((G.maxDegree : ℝ) - 1) * (k : ℝ) + 1 := by
    rw [hn_eq]; push_cast [show 1 ≤ G.maxDegree by omega]; rfl
  rw [hsub] at hlt_dom
  calc G.forgottenIndex
      < (Fintype.card V : ℝ) + ((k : ℝ) * (((G.maxDegree : ℝ) - 1 + 1) ^ 3 - 1) +
          (((3 : ℝ) + 1) ^ 3 - 1)) := hlt_dom
    _ = ((G.maxDegree : ℝ) ^ 2 + (G.maxDegree : ℝ) + 2) * (Fintype.card V : ℝ) -
          ((G.maxDegree : ℝ) ^ 2 + (G.maxDegree : ℝ) - 62) := by
        rw [hn_real]; ring

/-- For every connected bicyclic graph `G` of order `n` and maximum degree `Δ` satisfying
`n ≡ p [MOD Δ - 1]` with `p < Δ - 3` (including `2 ≤ p < Δ - 3`),
`G.forgottenIndex ≤ (Δ^2 + Δ + 2) * n - p * (Δ^2 + Δ + 2) + p^3 + 9 * p^2 + 28 * p + 26`. -/
theorem forgottenIndex_le_of_modEq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBicyclic) {p : ℕ} (hp : p < G.maxDegree - 3)
    (hmod : Fintype.card V ≡ p [MOD G.maxDegree - 1]) :
    G.forgottenIndex ≤
      ((G.maxDegree : ℝ) ^ 2 + (G.maxDegree : ℝ) + 2) * (Fintype.card V : ℝ) -
        (p : ℝ) * ((G.maxDegree : ℝ) ^ 2 + (G.maxDegree : ℝ) + 2) +
        (p : ℝ) ^ 3 + 9 * (p : ℝ) ^ 2 + 28 * (p : ℝ) + 26 := by
  have hΔ : 3 ≤ G.maxDegree := three_le_maxDegree_of_isBicyclic hG
  have hrem : Fintype.card V % (G.maxDegree - 1) = p := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : p < G.maxDegree - 1)] using hmod
  set k := Fintype.card V / (G.maxDegree - 1)
  have hm : Fintype.card V + 2 = (p + 2) + (G.maxDegree - 1) * k := by
    have hdiv := Nat.div_add_mod (Fintype.card V) (G.maxDegree - 1)
    rw [hrem] at hdiv
    change (G.maxDegree - 1) * k + p = Fintype.card V at hdiv
    omega
  have hbound := forgottenIndex_le_dominant_eval hG k (p + 2)
    (by rw [hm, Nat.add_mul_div_left _ _ (by omega : 0 < G.maxDegree - 1),
      Nat.div_eq_of_lt (by omega : p + 2 < G.maxDegree - 1), zero_add])
    (by rw [hm, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : p + 2 < G.maxDegree - 1)])
  have hsub : ((G.maxDegree - 1 : ℕ) : ℝ) = (G.maxDegree : ℝ) - 1 := by
    push_cast [show 1 ≤ G.maxDegree by omega]; rfl
  have hn_real : (Fintype.card V : ℝ) = ((G.maxDegree : ℝ) - 1) * (k : ℝ) + (p : ℝ) := by
    have hdiv := Nat.div_add_mod (Fintype.card V) (G.maxDegree - 1)
    rw [hrem] at hdiv
    rw [← hdiv]
    push_cast [show 1 ≤ G.maxDegree by omega]; rfl
  rw [hsub] at hbound
  push_cast at hbound
  calc G.forgottenIndex
      ≤ (Fintype.card V : ℝ) + ((k : ℝ) * (((G.maxDegree : ℝ) - 1 + 1) ^ 3 - 1) +
          (((p : ℝ) + 2 + 1) ^ 3 - 1)) := hbound
    _ = ((G.maxDegree : ℝ) ^ 2 + (G.maxDegree : ℝ) + 2) * (Fintype.card V : ℝ) -
          (p : ℝ) * ((G.maxDegree : ℝ) ^ 2 + (G.maxDegree : ℝ) + 2) +
          (p : ℝ) ^ 3 + 9 * (p : ℝ) ^ 2 + 28 * (p : ℝ) + 26 := by
        rw [hn_real]; ring

/-- For `p < G.maxDegree - 3` and `n ≡ p [MOD Δ - 1]`, any connected bicyclic graph `G` with fewer
than `n / (Δ - 1)` maximum-degree vertices (`r ≥ 1`) satisfies the strict inequality
`G.forgottenIndex < (Δ^2 + Δ + 2) * n - p * (Δ^2 + Δ + 2) + p^3 + 9 * p^2 + 28 * p + 26`. -/
theorem forgottenIndex_lt_of_modEq_of_degreeCount_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBicyclic) {p : ℕ} (hp : p < G.maxDegree - 3)
    (hmod : Fintype.card V ≡ p [MOD G.maxDegree - 1])
    (hlt : degreeCount G G.maxDegree < Fintype.card V / (G.maxDegree - 1)) :
    G.forgottenIndex <
      ((G.maxDegree : ℝ) ^ 2 + (G.maxDegree : ℝ) + 2) * (Fintype.card V : ℝ) -
        (p : ℝ) * ((G.maxDegree : ℝ) ^ 2 + (G.maxDegree : ℝ) + 2) +
        (p : ℝ) ^ 3 + 9 * (p : ℝ) ^ 2 + 28 * (p : ℝ) + 26 := by
  have hΔ : 3 ≤ G.maxDegree := three_le_maxDegree_of_isBicyclic hG
  have hrem : Fintype.card V % (G.maxDegree - 1) = p := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : p < G.maxDegree - 1)] using hmod
  set k := Fintype.card V / (G.maxDegree - 1)
  have hm : Fintype.card V + 2 = (p + 2) + (G.maxDegree - 1) * k := by
    have hdiv := Nat.div_add_mod (Fintype.card V) (G.maxDegree - 1)
    rw [hrem] at hdiv
    change (G.maxDegree - 1) * k + p = Fintype.card V at hdiv
    omega
  have hdiv : (Fintype.card V + 2) / (G.maxDegree - 1) = k := by
    rw [hm, Nat.add_mul_div_left _ _ (by omega : 0 < G.maxDegree - 1),
      Nat.div_eq_of_lt (by omega : p + 2 < G.maxDegree - 1), zero_add]
  have hmodp : (Fintype.card V + 2) % (G.maxDegree - 1) = p + 2 := by
    rw [hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : p + 2 < G.maxDegree - 1)]
  have hlt_dom := forgottenIndex_lt_dominant_of_degreeCount_lt hG (hdiv.symm ▸ hlt)
  rw [dominant_eval_eq hG k (p + 2) hdiv hmodp] at hlt_dom
  have hsub : ((G.maxDegree - 1 : ℕ) : ℝ) = (G.maxDegree : ℝ) - 1 := by
    push_cast [show 1 ≤ G.maxDegree by omega]; rfl
  have hn_real : (Fintype.card V : ℝ) = ((G.maxDegree : ℝ) - 1) * (k : ℝ) + (p : ℝ) := by
    have hdiv_n := Nat.div_add_mod (Fintype.card V) (G.maxDegree - 1)
    rw [hrem] at hdiv_n
    rw [← hdiv_n]
    push_cast [show 1 ≤ G.maxDegree by omega]; rfl
  rw [hsub] at hlt_dom
  push_cast at hlt_dom
  calc G.forgottenIndex
      < (Fintype.card V : ℝ) + ((k : ℝ) * (((G.maxDegree : ℝ) - 1 + 1) ^ 3 - 1) +
          (((p : ℝ) + 2 + 1) ^ 3 - 1)) := hlt_dom
    _ = ((G.maxDegree : ℝ) ^ 2 + (G.maxDegree : ℝ) + 2) * (Fintype.card V : ℝ) -
          (p : ℝ) * ((G.maxDegree : ℝ) ^ 2 + (G.maxDegree : ℝ) + 2) +
          (p : ℝ) ^ 3 + 9 * (p : ℝ) ^ 2 + 28 * (p : ℝ) + 26 := by
        rw [hn_real]; ring

end MainBounds

end Papers.arxiv_2102_02415
