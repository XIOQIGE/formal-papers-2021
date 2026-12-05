module

/- Source paper attribution (adapted work):
   Title: "Semicomplete Arithmetic Sequences, Division of Hypercubes, and the Pell Constant"
   Author: Zachary Hoelscher
   Source: arXiv:2102.07083 (arXiv:2102.07083v1, https://arxiv.org/abs/2102.07083);
   The PUMP Journal of Undergraduate Research, 4 (2021), 108-116.
   Copyright (c) 2021 Zachary Hoelscher. Licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode; provided without
   warranties per Section 5 of CC BY 4.0).
   Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the
   source paper; attribution does not imply endorsement by the original author. -/

public import Papers.arxiv_2102_07083.HypercubeGeometry
public import Papers.arxiv_2102_07083.SemicompleteAPI

import Mathlib.Tactic.Positivity

/-!
# Division of Hypercubes by Hyperplanes and Semicompleteness (`arXiv:2102.07083v1`)

This module formalizes the recurrence relations, exact rational closed-form polynomials, prefix
sums, domination thresholds, and semicompleteness of the hypercube piece-count sequences $C_M^N$
from Sections 1 and 3 of Zachary Hoelscher, *Semicomplete Arithmetic Sequences, Division of
Hypercubes, and the Pell Constant* (`arXiv:2102.07083v1`), building directly on the geometric model
`Papers.arxiv_2102_07083.hypercubePieces` in `Papers.arxiv_2102_07083.HypercubeGeometry` and
the semicompleteness API in `Papers.arxiv_2102_07083.SemicompleteAPI`:
1. The base value `hypercubePieces M 1 = 1` and Pascal-type recurrences for `hypercubePieces M N`.
2. Closed-form rational polynomials, explicit two-dimensional values, prefix-sum identities, and
   sharp prefix-sum domination thresholds for dimensions `M = 1, 2, 3, 4`.
3. An unconditional proof that `i ↦ hypercubePieces M (i + 1)` is strongly complete and semicomplete
   for **every** dimension `1 ≤ M` (proving Conjecture 1.0.3 unconditionally), from which
   Theorem 1.0.2 (`M ∈ {1, 2, 3, 4}`) follows immediately.

## Main declarations

- Recurrence and closed-form polynomials:
  - `Papers.arxiv_2102_07083.hypercubePieces_one_right`
  - `Papers.arxiv_2102_07083.hypercubePieces_succ_recurrence`
  - `Papers.arxiv_2102_07083.hypercubePieces_recurrence`
  - `Papers.arxiv_2102_07083.hypercubePieces_one`
  - `Papers.arxiv_2102_07083.hypercubePieces_two_rat`
  - `Papers.arxiv_2102_07083.hypercubePieces_two_values`
  - `Papers.arxiv_2102_07083.hypercubePieces_three_rat`
  - `Papers.arxiv_2102_07083.hypercubePieces_four_rat`
- Prefix sums and sharp domination thresholds:
  - `Papers.arxiv_2102_07083.sum_hypercubePieces_two_rat`
  - `Papers.arxiv_2102_07083.sum_hypercubePieces_three_rat`
  - `Papers.arxiv_2102_07083.sum_hypercubePieces_four_rat`
  - `Papers.arxiv_2102_07083.hypercubePieces_two_succ_lt_sum_iff`
  - `Papers.arxiv_2102_07083.hypercubePieces_three_succ_lt_sum_iff`
  - `Papers.arxiv_2102_07083.hypercubePieces_four_succ_lt_sum_iff`
- Completeness, semicompleteness, Conjecture 1.0.3, and Theorem 1.0.2:
  - `Papers.arxiv_2102_07083.hypercubePieces_pos`
  - `Papers.arxiv_2102_07083.strictMono_hypercubePieces_seq`
  - `Papers.arxiv_2102_07083.hypercubePieces_seq_succ_le_two_mul`
  - `Papers.arxiv_2102_07083.isStronglyCompleteSeq_hypercubePieces`
  - `Papers.arxiv_2102_07083.isCompleteSeq_hypercubePieces`
  - `Papers.arxiv_2102_07083.isSemicompleteSeq_hypercubePieces`
  - `Papers.arxiv_2102_07083.isSemicompleteIntSeq_hypercubePieces`
  - `Papers.arxiv_2102_07083.HypercubeSemicompleteConjecture`
  - `Papers.arxiv_2102_07083.hypercubeSemicompleteConjecture_def`
  - `Papers.arxiv_2102_07083.hypercubeSemicompleteConjecture_iff`
  - `Papers.arxiv_2102_07083.hypercubeSemicompleteConjecture`
  - `Papers.arxiv_2102_07083.isSemicompleteSeq_hypercubePieces_of_mem_one_two_three_four`
  - `Papers.arxiv_2102_07083.isSemicompleteIntSeq_hypercubePieces_of_mem_one_two_three_four`
  - `Papers.arxiv_2102_07083.isSemicompleteSeq_hypercubePieces_one`
  - `Papers.arxiv_2102_07083.isSemicompleteSeq_hypercubePieces_two`
  - `Papers.arxiv_2102_07083.isSemicompleteSeq_hypercubePieces_three`
  - `Papers.arxiv_2102_07083.isSemicompleteSeq_hypercubePieces_four`

## Source correspondence

- `main.tex`, Section 1 (`Introduction`):
  - Lines 192–194, Theorem 1.0.2 (``):
    `Papers.arxiv_2102_07083.isSemicompleteSeq_hypercubePieces_of_mem_one_two_three_four`,
    `Papers.arxiv_2102_07083.isSemicompleteIntSeq_hypercubePieces_of_mem_one_two_three_four`,
    `Papers.arxiv_2102_07083.isSemicompleteSeq_hypercubePieces_one`,
    `Papers.arxiv_2102_07083.isSemicompleteSeq_hypercubePieces_two`,
    `Papers.arxiv_2102_07083.isSemicompleteSeq_hypercubePieces_three`,
    `Papers.arxiv_2102_07083.isSemicompleteSeq_hypercubePieces_four`.
  - Lines 196–198, Conjecture 1.0.3:
    `Papers.arxiv_2102_07083.HypercubeSemicompleteConjecture`,
    `Papers.arxiv_2102_07083.hypercubeSemicompleteConjecture_def`,
    `Papers.arxiv_2102_07083.hypercubeSemicompleteConjecture_iff`,
    `Papers.arxiv_2102_07083.hypercubeSemicompleteConjecture`,
    `Papers.arxiv_2102_07083.isSemicompleteSeq_hypercubePieces`,
    `Papers.arxiv_2102_07083.isSemicompleteIntSeq_hypercubePieces`.
- `main.tex`, Section 3 (`Proof for Theorem 1.0.2`, ``):
  - Line 269 ($C_1^N = N$): `Papers.arxiv_2102_07083.hypercubePieces_one`.
  - Lines 271–284, Eqs. (3.0.1)–(3.0.3) (two-dimensional lazy caterer formula, prefix sum, and
    $3 < t$ threshold): `Papers.arxiv_2102_07083.hypercubePieces_two_rat`,
    `Papers.arxiv_2102_07083.sum_hypercubePieces_two_rat`,
    `Papers.arxiv_2102_07083.hypercubePieces_two_succ_lt_sum_iff`.
  - Lines 285–305, Eqs. (3.0.4)–(3.0.8) (Brown induction step and initial values
    `{1, 2, 4, 7, 11}`): `Papers.arxiv_2102_07083.hypercubePieces_two_values`.
  - Lines 308–315, Eq. (3.0.9) ($C_M^N = C_M^{N - 1} + C_{M - 1}^{N - 1}$ and unnumbered
    $C_M^1 = 1$): `Papers.arxiv_2102_07083.hypercubePieces_one_right`,
    `Papers.arxiv_2102_07083.hypercubePieces_succ_recurrence`,
    `Papers.arxiv_2102_07083.hypercubePieces_recurrence`.
  - Lines 317–330, Eqs. (3.0.10)–(3.0.12) (three-dimensional cake numbers formula, prefix sum, and
    $4 < t$ threshold): `Papers.arxiv_2102_07083.hypercubePieces_three_rat`,
    `Papers.arxiv_2102_07083.sum_hypercubePieces_three_rat`,
    `Papers.arxiv_2102_07083.hypercubePieces_three_succ_lt_sum_iff`.
  - Lines 332–345, Eqs. (3.0.13)–(3.0.15) (four-dimensional hypercube formula, prefix sum, and
    $5 < t$ threshold): `Papers.arxiv_2102_07083.hypercubePieces_four_rat`,
    `Papers.arxiv_2102_07083.sum_hypercubePieces_four_rat`,
    `Papers.arxiv_2102_07083.hypercubePieces_four_succ_lt_sum_iff`.
- `Papers.arxiv_2102_07083.HypercubeGeometry` supplies the geometric hypercube-cutting model
  (`unitHypercube`, `openUnitHypercube`, `IsGenuineArrangement`, `hypercubeCutPieceCount`,
  `hypercubePieces`, `hypercubePieces_eq_sum_choose`, `hypercubePieces_succ_eq_sum_choose`).
- `Papers.arxiv_2102_07083.SemicompleteAPI` supplies the prefix-subset-sum and strong-completeness
  bridges (`IsStronglyCompleteSeq.isSemicompleteSeq`).
-/

public section

namespace Papers.arxiv_2102_07083

open PaperLib
open scoped Finset

/-! ### 1. Recurrence, Polynomial Closed Forms, Prefix Sums, and Domination Thresholds -/

/-- With `0` cutting hyperplanes (`N = 1`), any `M`-dimensional hypercube (`1 ≤ M`) consists of
`1` piece. -/
theorem hypercubePieces_one_right {M : ℕ} (hM : 1 ≤ M) : hypercubePieces M 1 = 1 := by
  rw [hypercubePieces_eq_sum_choose hM le_rfl, Nat.sub_self, Finset.sum_range_succ']
  simp

private lemma sum_range_choose_succ (d n : ℕ) :
    ∑ k ∈ Finset.range (d + 1), (n + 1).choose k =
      ∑ k ∈ Finset.range (d + 1), n.choose k + ∑ k ∈ Finset.range d, n.choose k := by
  calc
    ∑ k ∈ Finset.range (d + 1), (n + 1).choose k
        = (∑ k ∈ Finset.range d, (n + 1).choose (k + 1)) + (n + 1).choose 0 :=
      Finset.sum_range_succ' _ _
    _ = (∑ k ∈ Finset.range d, (n.choose k + n.choose (k + 1))) + 1 := by
      simp [Nat.choose_succ_succ]
    _ = ((∑ k ∈ Finset.range d, n.choose (k + 1)) + n.choose 0) +
          ∑ k ∈ Finset.range d, n.choose k := by
      rw [Finset.sum_add_distrib, Nat.choose_zero_right]
      omega
    _ = ∑ k ∈ Finset.range (d + 1), n.choose k + ∑ k ∈ Finset.range d, n.choose k := by
      rw [← Finset.sum_range_succ']

/-- Successor recurrence for `hypercubePieces`: for `2 ≤ M` and `1 ≤ N`,
`hypercubePieces M (N + 1) = hypercubePieces M N + hypercubePieces (M - 1) N`. -/
theorem hypercubePieces_succ_recurrence {M N : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ N) :
    hypercubePieces M (N + 1) = hypercubePieces M N + hypercubePieces (M - 1) N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hM
  have hd1 : 1 ≤ d + 2 := by omega
  have hd0 : 1 ≤ d + 1 := by omega
  have hdsub : d + 2 - 1 = d + 1 := rfl
  rw [hypercubePieces_succ_eq_sum_choose hd1 (n + 1), hypercubePieces_succ_eq_sum_choose hd1 n,
    hdsub, hypercubePieces_succ_eq_sum_choose hd0 n]
  exact sum_range_choose_succ (d + 2) n

/-- Pascal-type recurrence for `hypercubePieces`: for `2 ≤ M` and `2 ≤ N`,
`hypercubePieces M N = hypercubePieces M (N - 1) + hypercubePieces (M - 1) (N - 1)`. -/
theorem hypercubePieces_recurrence {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) :
    hypercubePieces M N = hypercubePieces M (N - 1) + hypercubePieces (M - 1) (N - 1) := by
  have hsub : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
  rw [← hsub, hypercubePieces_succ_recurrence hM (by omega), Nat.add_sub_cancel]

/-- In one dimension (`M = 1`), `N - 1` points divide a line segment into `N` pieces for all
`1 ≤ N`. -/
theorem hypercubePieces_one {N : ℕ} (hN : 1 ≤ N) : hypercubePieces 1 N = N := by
  rw [hypercubePieces_eq_sum_choose le_rfl hN]
  simp [Finset.sum_range_succ]
  omega

private lemma hypercubePieces_rat_of_recurrence {M : ℕ} (hM : 2 ≤ M) (P Q : ℚ → ℚ)
    (h1 : P 1 = 1) (hQ : ∀ N : ℕ, 1 ≤ N → (hypercubePieces (M - 1) N : ℚ) = Q N)
    (hstep : ∀ x : ℚ, P (x + 1) = P x + Q x) {N : ℕ} (hN : 1 ≤ N) :
    (hypercubePieces M N : ℚ) = P N := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [hypercubePieces_one_right (by omega)]
    simpa using h1.symm
  | succ k hk ih =>
    rw [hypercubePieces_succ_recurrence hM hk, Nat.cast_add, ih, hQ k hk, Nat.cast_add,
      Nat.cast_one, hstep]

/-- Closed-form rational formula for the two-dimensional piece counts (lazy caterer's sequence):
for all `1 ≤ N`, `(hypercubePieces 2 N : ℚ) = (N^2 - N + 2) / 2`. -/
theorem hypercubePieces_two_rat {N : ℕ} (hN : 1 ≤ N) :
    (hypercubePieces 2 N : ℚ) = ((N : ℚ) ^ 2 - (N : ℚ) + 2) / 2 :=
  hypercubePieces_rat_of_recurrence le_rfl (fun x ↦ (x ^ 2 - x + 2) / 2) (fun x ↦ x)
    (by norm_num) (fun k hk ↦ by simp [hypercubePieces_one hk]) (fun x ↦ by ring) hN

/-- Explicit initial values of the two-dimensional piece-count sequence for `N = 1, 2, 3, 4, 5`:
`1, 2, 4, 7, 11`. -/
theorem hypercubePieces_two_values :
    hypercubePieces 2 1 = 1 ∧ hypercubePieces 2 2 = 2 ∧ hypercubePieces 2 3 = 4 ∧
      hypercubePieces 2 4 = 7 ∧ hypercubePieces 2 5 = 11 := by
  have h (N : ℕ) (hN : 1 ≤ N) :
      hypercubePieces 2 N = ∑ k ∈ Finset.range 3, (N - 1).choose k :=
    hypercubePieces_eq_sum_choose (by omega) hN
  rw [h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega)]
  decide

/-- Closed-form rational formula for the three-dimensional piece counts (cake numbers): for all
`1 ≤ N`, `(hypercubePieces 3 N : ℚ) = (N^3 - 3 N^2 + 8 N) / 6`. -/
theorem hypercubePieces_three_rat {N : ℕ} (hN : 1 ≤ N) :
    (hypercubePieces 3 N : ℚ) = ((N : ℚ) ^ 3 - 3 * (N : ℚ) ^ 2 + 8 * (N : ℚ)) / 6 :=
  hypercubePieces_rat_of_recurrence (by omega)
    (fun x ↦ (x ^ 3 - 3 * x ^ 2 + 8 * x) / 6) (fun x ↦ (x ^ 2 - x + 2) / 2)
    (by norm_num) (fun _ hk ↦ hypercubePieces_two_rat hk) (fun x ↦ by ring) hN

/-- Closed-form rational formula for the four-dimensional piece counts: for all `1 ≤ N`,
`(hypercubePieces 4 N : ℚ) = (N^4 - 6 N^3 + 23 N^2 - 18 N + 24) / 24`. -/
theorem hypercubePieces_four_rat {N : ℕ} (hN : 1 ≤ N) :
    (hypercubePieces 4 N : ℚ) =
      ((N : ℚ) ^ 4 - 6 * (N : ℚ) ^ 3 + 23 * (N : ℚ) ^ 2 - 18 * (N : ℚ) + 24) / 24 :=
  hypercubePieces_rat_of_recurrence (by omega)
    (fun x ↦ (x ^ 4 - 6 * x ^ 3 + 23 * x ^ 2 - 18 * x + 24) / 24)
    (fun x ↦ (x ^ 3 - 3 * x ^ 2 + 8 * x) / 6)
    (by norm_num) (fun _ hk ↦ hypercubePieces_three_rat hk) (fun x ↦ by ring) hN

private lemma sum_Icc_one_rat_of_step (M : ℕ) (S P : ℚ → ℚ) (h0 : S 0 = 0)
    (hP : ∀ N : ℕ, 1 ≤ N → (hypercubePieces M N : ℚ) = P N)
    (hstep : ∀ x : ℚ, S (x + 1) = S x + P (x + 1)) (t : ℕ) :
    (∑ N ∈ Finset.Icc 1 t, (hypercubePieces M N : ℚ)) = S t := by
  induction t with
  | zero => simp [h0]
  | succ t ih =>
    have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotMem : t + 1 ∉ Finset.Icc 1 t := by simp
    rw [hIcc, Finset.sum_insert hnotMem, ih, hP (t + 1) (Nat.succ_pos t), Nat.cast_add,
      Nat.cast_one, hstep, add_comm]

/-- Rational prefix-sum identity for two-dimensional hypercube piece counts:
`∑_{N = 1}^t C_2^N = t (t^2 + 5) / 6`. -/
theorem sum_hypercubePieces_two_rat (t : ℕ) :
    (∑ N ∈ Finset.Icc 1 t, (hypercubePieces 2 N : ℚ)) =
      (t : ℚ) * ((t : ℚ) ^ 2 + 5) / 6 :=
  sum_Icc_one_rat_of_step 2 (fun x ↦ x * (x ^ 2 + 5) / 6) (fun x ↦ (x ^ 2 - x + 2) / 2)
    (by norm_num) (fun _ hN ↦ hypercubePieces_two_rat hN) (fun x ↦ by ring) t

/-- Rational prefix-sum identity for three-dimensional hypercube piece counts:
`∑_{N = 1}^t C_3^N = t (t + 1) (t^2 - 3 t + 14) / 24`. -/
theorem sum_hypercubePieces_three_rat (t : ℕ) :
    (∑ N ∈ Finset.Icc 1 t, (hypercubePieces 3 N : ℚ)) =
      (t : ℚ) * ((t : ℚ) + 1) * ((t : ℚ) ^ 2 - 3 * (t : ℚ) + 14) / 24 :=
  sum_Icc_one_rat_of_step 3 (fun x ↦ x * (x + 1) * (x ^ 2 - 3 * x + 14) / 24)
    (fun x ↦ (x ^ 3 - 3 * x ^ 2 + 8 * x) / 6)
    (by norm_num) (fun _ hN ↦ hypercubePieces_three_rat hN) (fun x ↦ by ring) t

/-- Rational prefix-sum identity for four-dimensional hypercube piece counts:
`∑_{N = 1}^t C_4^N = t (t^4 - 5 t^3 + 25 t^2 + 5 t + 94) / 120`. -/
theorem sum_hypercubePieces_four_rat (t : ℕ) :
    (∑ N ∈ Finset.Icc 1 t, (hypercubePieces 4 N : ℚ)) =
      (t : ℚ) * ((t : ℚ) ^ 4 - 5 * (t : ℚ) ^ 3 + 25 * (t : ℚ) ^ 2 + 5 * (t : ℚ) + 94) / 120 :=
  sum_Icc_one_rat_of_step 4 (fun x ↦ x * (x ^ 4 - 5 * x ^ 3 + 25 * x ^ 2 + 5 * x + 94) / 120)
    (fun x ↦ (x ^ 4 - 6 * x ^ 3 + 23 * x ^ 2 - 18 * x + 24) / 24)
    (by norm_num) (fun _ hN ↦ hypercubePieces_four_rat hN) (fun x ↦ by ring) t

/-- Sharp prefix-sum domination threshold in two dimensions:
`hypercubePieces 2 (t + 1) < ∑ N ∈ Finset.Icc 1 t, hypercubePieces 2 N` holds if and only if
`3 < t`. -/
theorem hypercubePieces_two_succ_lt_sum_iff {t : ℕ} :
    hypercubePieces 2 (t + 1) < ∑ N ∈ Finset.Icc 1 t, hypercubePieces 2 N ↔ 3 < t := by
  rw [← @Nat.cast_lt ℚ, Nat.cast_sum, sum_hypercubePieces_two_rat,
    hypercubePieces_two_rat (by omega), Nat.cast_add, Nat.cast_one]
  by_cases ht : 3 < t
  · refine iff_of_true ?_ ht
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt ht)
    rw [Nat.cast_add]
    have hdiff : ((d : ℚ) + (4 : ℕ)) * (((d : ℚ) + (4 : ℕ)) ^ 2 + 5) / 6 -
        ((((d : ℚ) + (4 : ℕ) + 1) ^ 2 - ((d : ℚ) + (4 : ℕ) + 1) + 2) / 2) =
        ((d : ℚ) ^ 3 + 9 * (d : ℚ) ^ 2 + 26 * (d : ℚ) + 18) / 6 := by
      push_cast
      ring
    have hpos : 0 < ((d : ℚ) ^ 3 + 9 * (d : ℚ) ^ 2 + 26 * (d : ℚ) + 18) / 6 := by positivity
    linarith
  · refine iff_of_false ?_ ht
    have htle : t ≤ 3 := not_lt.mp ht
    interval_cases t <;> norm_num

/-- Sharp prefix-sum domination threshold in three dimensions:
`hypercubePieces 3 (t + 1) < ∑ N ∈ Finset.Icc 1 t, hypercubePieces 3 N` holds if and only if
`4 < t`. -/
theorem hypercubePieces_three_succ_lt_sum_iff {t : ℕ} :
    hypercubePieces 3 (t + 1) < ∑ N ∈ Finset.Icc 1 t, hypercubePieces 3 N ↔ 4 < t := by
  rw [← @Nat.cast_lt ℚ, Nat.cast_sum, sum_hypercubePieces_three_rat,
    hypercubePieces_three_rat (by omega), Nat.cast_add, Nat.cast_one]
  by_cases ht : 4 < t
  · refine iff_of_true ?_ ht
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt ht)
    rw [Nat.cast_add]
    have hdiff :
        ((d : ℚ) + (5 : ℕ)) * (((d : ℚ) + (5 : ℕ)) + 1) *
            (((d : ℚ) + (5 : ℕ)) ^ 2 - 3 * ((d : ℚ) + (5 : ℕ)) + 14) / 24 -
          ((((d : ℚ) + (5 : ℕ) + 1) ^ 3 - 3 * ((d : ℚ) + (5 : ℕ) + 1) ^ 2 +
              8 * ((d : ℚ) + (5 : ℕ) + 1)) / 6) =
          (((d : ℚ) + 6) * ((d : ℚ) ^ 3 + 8 * (d : ℚ) ^ 2 + 23 * (d : ℚ) + 16)) / 24 := by
      push_cast
      ring
    have hpos :
        0 < (((d : ℚ) + 6) * ((d : ℚ) ^ 3 + 8 * (d : ℚ) ^ 2 + 23 * (d : ℚ) + 16)) / 24 := by
      positivity
    linarith
  · refine iff_of_false ?_ ht
    have htle : t ≤ 4 := not_lt.mp ht
    interval_cases t <;> norm_num

/-- Sharp prefix-sum domination threshold in four dimensions:
`hypercubePieces 4 (t + 1) < ∑ N ∈ Finset.Icc 1 t, hypercubePieces 4 N` holds if and only if
`5 < t`. -/
theorem hypercubePieces_four_succ_lt_sum_iff {t : ℕ} :
    hypercubePieces 4 (t + 1) < ∑ N ∈ Finset.Icc 1 t, hypercubePieces 4 N ↔ 5 < t := by
  rw [← @Nat.cast_lt ℚ, Nat.cast_sum, sum_hypercubePieces_four_rat,
    hypercubePieces_four_rat (by omega), Nat.cast_add, Nat.cast_one]
  by_cases ht : 5 < t
  · refine iff_of_true ?_ ht
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt ht)
    rw [Nat.cast_add]
    have hdiff :
        ((d : ℚ) + (6 : ℕ)) * (((d : ℚ) + (6 : ℕ)) ^ 4 - 5 * ((d : ℚ) + (6 : ℕ)) ^ 3 +
            25 * ((d : ℚ) + (6 : ℕ)) ^ 2 + 5 * ((d : ℚ) + (6 : ℕ)) + 94) / 120 -
          ((((d : ℚ) + (6 : ℕ) + 1) ^ 4 - 6 * ((d : ℚ) + (6 : ℕ) + 1) ^ 3 +
              23 * ((d : ℚ) + (6 : ℕ) + 1) ^ 2 - 18 * ((d : ℚ) + (6 : ℕ) + 1) + 24) / 24) =
          ((d : ℚ) ^ 5 + 20 * (d : ℚ) ^ 4 + 155 * (d : ℚ) ^ 3 + 580 * (d : ℚ) ^ 2 +
            1044 * (d : ℚ) + 600) / 120 := by
      push_cast
      ring
    have hpos :
        0 < ((d : ℚ) ^ 5 + 20 * (d : ℚ) ^ 4 + 155 * (d : ℚ) ^ 3 + 580 * (d : ℚ) ^ 2 +
            1044 * (d : ℚ) + 600) / 120 := by
      positivity
    linarith
  · refine iff_of_false ?_ ht
    have htle : t ≤ 5 := not_lt.mp ht
    interval_cases t <;> norm_num

/-! ### 2. Unconditional Completeness and Semicompleteness for All Dimensions `M ≥ 1` -/

/-- Every piece-count term `hypercubePieces M N` with `1 ≤ M` and `1 ≤ N` is strictly positive. -/
theorem hypercubePieces_pos {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    0 < hypercubePieces M N := by
  rw [hypercubePieces_eq_sum_choose hM hN, Finset.sum_range_succ']
  simp

/-- For every dimension `1 ≤ M`, the 0-indexed hypercube piece-count sequence
`i ↦ hypercubePieces M (i + 1)` is strictly increasing. -/
theorem strictMono_hypercubePieces_seq {M : ℕ} (hM : 1 ≤ M) :
    StrictMono (fun i : ℕ ↦ hypercubePieces M (i + 1)) := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  rw [hypercubePieces_succ_eq_sum_choose hM i, hypercubePieces_succ_eq_sum_choose hM (i + 1)]
  refine Finset.sum_lt_sum (fun k _ ↦ Nat.choose_le_choose k (Nat.le_succ i)) ?_
  exact ⟨1, Finset.mem_range.mpr (by omega), by simp⟩

/-- Doubling bound for hypercube piece counts: for every dimension `1 ≤ M` and index `i : ℕ`,
adding one more cutting hyperplane at most doubles the maximum number of pieces:
`hypercubePieces M (i + 2) ≤ 2 * hypercubePieces M (i + 1)`. -/
theorem hypercubePieces_seq_succ_le_two_mul {M : ℕ} (hM : 1 ≤ M) (i : ℕ) :
    hypercubePieces M (i + 2) ≤ 2 * hypercubePieces M (i + 1) := by
  rw [hypercubePieces_succ_eq_sum_choose hM (i + 1), hypercubePieces_succ_eq_sum_choose hM i,
    sum_range_choose_succ M i]
  have hsub : ∑ k ∈ Finset.range M, i.choose k ≤ ∑ k ∈ Finset.range (M + 1), i.choose k :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ M))
  omega

/-- For every dimension `1 ≤ M`, the hypercube piece-count sequence
`i ↦ hypercubePieces M (i + 1)` is strongly complete (every natural number is a finite subset
sum). -/
theorem isStronglyCompleteSeq_hypercubePieces {M : ℕ} (hM : 1 ≤ M) :
    Nat.IsStronglyCompleteSeq (fun i : ℕ ↦ hypercubePieces M (i + 1)) :=
  Nat.isStronglyCompleteSeq_of_le_two_mul (hypercubePieces_one_right hM)
    (strictMono_hypercubePieces_seq hM).monotone (hypercubePieces_seq_succ_le_two_mul hM)

/-- For every dimension `1 ≤ M`, the hypercube piece-count sequence
`i ↦ hypercubePieces M (i + 1)` is complete. -/
theorem isCompleteSeq_hypercubePieces {M : ℕ} (hM : 1 ≤ M) :
    Nat.IsCompleteSeq (fun i : ℕ ↦ hypercubePieces M (i + 1)) :=
  (isStronglyCompleteSeq_hypercubePieces hM).isCompleteSeq

/-- Unconditional semicompleteness in arbitrary dimension: for **every** `1 ≤ M`, the hypercube
piece-count sequence `i ↦ hypercubePieces M (i + 1)` is semicomplete over `ℕ`. -/
theorem isSemicompleteSeq_hypercubePieces {M : ℕ} (hM : 1 ≤ M) :
    IsSemicompleteSeq (fun i : ℕ ↦ hypercubePieces M (i + 1)) :=
  IsStronglyCompleteSeq.isSemicompleteSeq (isStronglyCompleteSeq_hypercubePieces hM)
    (strictMono_hypercubePieces_seq hM) (fun i ↦ hypercubePieces_pos hM (Nat.succ_pos i))

/-- Integer-valued formulation of unconditional semicompleteness in arbitrary dimension `1 ≤ M`. -/
theorem isSemicompleteIntSeq_hypercubePieces {M : ℕ} (hM : 1 ≤ M) :
    IsSemicompleteIntSeq (fun i : ℕ ↦ (hypercubePieces M (i + 1) : ℤ)) :=
  isSemicompleteIntSeq_natCast_iff.mpr (isSemicompleteSeq_hypercubePieces hM)

/-- Conjecture asserting that for every dimension `M ≥ 1`, the hypercube piece-count sequence
`i ↦ hypercubePieces M (i + 1)` is semicomplete over `ℕ`. -/
def HypercubeSemicompleteConjecture : Prop :=
  ∀ M : ℕ, 1 ≤ M → IsSemicompleteSeq (fun i : ℕ ↦ hypercubePieces M (i + 1))

/-- Definitional equality for `HypercubeSemicompleteConjecture`. -/
theorem hypercubeSemicompleteConjecture_def :
    HypercubeSemicompleteConjecture =
      (∀ M : ℕ, 1 ≤ M → IsSemicompleteSeq (fun i : ℕ ↦ hypercubePieces M (i + 1))) := by
  rfl

/-- Logical characterization of `HypercubeSemicompleteConjecture`. -/
theorem hypercubeSemicompleteConjecture_iff :
    HypercubeSemicompleteConjecture ↔
      ∀ M : ℕ, 1 ≤ M → IsSemicompleteSeq (fun i : ℕ ↦ hypercubePieces M (i + 1)) := by
  rfl

/-- Unconditional proof of `HypercubeSemicompleteConjecture` for all dimensions `M ≥ 1`. -/
theorem hypercubeSemicompleteConjecture : HypercubeSemicompleteConjecture :=
  hypercubeSemicompleteConjecture_iff.mpr fun _ hM ↦ isSemicompleteSeq_hypercubePieces hM

/-- For `M` equal to `1`, `2`, `3`, or `4`, the hypercube piece-count sequence
`i ↦ hypercubePieces M (i + 1)` is semicomplete over `ℕ`. -/
theorem isSemicompleteSeq_hypercubePieces_of_mem_one_two_three_four {M : ℕ}
    (hM : M = 1 ∨ M = 2 ∨ M = 3 ∨ M = 4) :
    IsSemicompleteSeq (fun i : ℕ ↦ hypercubePieces M (i + 1)) :=
  isSemicompleteSeq_hypercubePieces (by omega)

/-- Integer-valued semicompleteness of `i ↦ (hypercubePieces M (i + 1) : ℤ)` for
`M ∈ {1, 2, 3, 4}`. -/
theorem isSemicompleteIntSeq_hypercubePieces_of_mem_one_two_three_four {M : ℕ}
    (hM : M = 1 ∨ M = 2 ∨ M = 3 ∨ M = 4) :
    IsSemicompleteIntSeq (fun i : ℕ ↦ (hypercubePieces M (i + 1) : ℤ)) :=
  isSemicompleteIntSeq_natCast_iff.mpr
    (isSemicompleteSeq_hypercubePieces_of_mem_one_two_three_four hM)

/-- The one-dimensional hypercube piece-count sequence `{C_1^N}` is semicomplete. -/
theorem isSemicompleteSeq_hypercubePieces_one :
    IsSemicompleteSeq (fun i : ℕ ↦ hypercubePieces 1 (i + 1)) :=
  isSemicompleteSeq_hypercubePieces le_rfl

/-- The two-dimensional hypercube piece-count sequence `{C_2^N}` (lazy caterer's sequence) is
semicomplete. -/
theorem isSemicompleteSeq_hypercubePieces_two :
    IsSemicompleteSeq (fun i : ℕ ↦ hypercubePieces 2 (i + 1)) :=
  isSemicompleteSeq_hypercubePieces (by omega)

/-- The three-dimensional hypercube piece-count sequence `{C_3^N}` (cake numbers) is
semicomplete. -/
theorem isSemicompleteSeq_hypercubePieces_three :
    IsSemicompleteSeq (fun i : ℕ ↦ hypercubePieces 3 (i + 1)) :=
  isSemicompleteSeq_hypercubePieces (by omega)

/-- The four-dimensional hypercube piece-count sequence `{C_4^N}` is semicomplete. -/
theorem isSemicompleteSeq_hypercubePieces_four :
    IsSemicompleteSeq (fun i : ℕ ↦ hypercubePieces 4 (i + 1)) :=
  isSemicompleteSeq_hypercubePieces (by omega)

end Papers.arxiv_2102_07083
