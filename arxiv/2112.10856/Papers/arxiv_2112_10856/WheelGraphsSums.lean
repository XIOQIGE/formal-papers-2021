module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Mariela Morillas, "Expressions and
   characterizations for the Moore-Penrose inverse", arXiv:2112.10856,
   https://arxiv.org/abs/2112.10856, DOI: https://doi.org/10.13001/ela.2023.7315. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summation Identities and Row-Circulant Relations for Odd Wheel Graphs

This module proves the combinatorial summation identities and row-circulant matrix identities
needed for the explicit Moore--Penrose inverse of the distance matrix of an odd wheel graph
`W(n)` (`n ≥ 5` odd) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_10856.wheelZNat`, `Papers.arxiv_2112_10856.wheelZ`:
  the explicit vector `z` of length `n - 1` appearing in `(D + aaᵀ)⁻¹`.
- `Papers.arxiv_2112_10856.wheelU`, `Papers.arxiv_2112_10856.wheelAlt`:
  the wheel cycle distance vector `u = (0, 1, 2, ..., 2, 1)` and alternating vector
  `v = (1, -1, 1, ..., -1)` of length `n - 1`.
- Summation identities over even and odd integers up to `(n - 3) / 2`.
- All nine identities for `wheelZ` (`sum_wheelZNat_even_half_*`, `sum_wheelZNat_odd_half_*`,
  `sum_wheelZNat_even`, `sum_wheelZNat_odd`, `two_mul_sum_wheelZNat_*`,
  `two_mul_wheelZNat_add_neighbors_*`).
- `Papers.arxiv_2112_10856.vecMul_rowCirculant_wheelZ`,
  `Papers.arxiv_2112_10856.rowCirculant_wheelZ_mulVec`,
  `Papers.arxiv_2112_10856.rowCirculant_wheelUV_mul_rowCirculant_wheelZ`:
  the row-sum and matrix-product identities `eᵀ circ(z) = 0` and
  `circ(u + v) circ(z) = (n - 1)^2 I - (n - 1) e eᵀ`.

## Source correspondence

- `main.tex`:
  - `\label{L MPI dmwgo sums}`: `wheelSums_of_five_add_four_mul`,
    `wheelSums_of_seven_add_four_mul`, and the individual `sum_*` lemmas.
  - `\label{L MPI dmwgo z1}`: `wheelZNat`, `wheelZ`, and the nine identities
    `\label{E L MPI dmwgo z1 sum even n-3}` through
    `\label{E L MPI dmwgo z1 2sum  k-1 k+1 odd}`.
  - `\label{L MPI dmwgo z2}`: `vecMul_rowCirculant_wheelZ`, `rowCirculant_wheelZ_mulVec`,
    `rowCirculant_wheelUV_mul_rowCirculant_wheelZ`.
-/

public section

namespace Papers.arxiv_2112_10856

open scoped BigOperators Matrix

/-! ### Parity decomposition and interval-sum lemmas -/

/-- Any odd natural number `n ≥ 5` has the form `5 + 4 * m` or `7 + 4 * m`. -/
theorem odd_ge_five_eq_five_or_seven_add_four_mul {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    (∃ m : ℕ, n = 5 + 4 * m) ∨ (∃ m : ℕ, n = 7 + 4 * m) := by
  obtain ⟨k, rfl⟩ := hn_odd
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left; exact ⟨m - 1, by omega⟩
  · right; exact ⟨m - 1, by omega⟩

private lemma even_or_odd_mod_four {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    n % 4 = 1 ∨ n % 4 = 3 := by
  rcases odd_ge_five_eq_five_or_seven_add_four_mul hn_odd hn5 with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left; omega
  · right; omega

private lemma mod_four_eq_one_iff_five_add {n : ℕ} (hn5 : 5 ≤ n) :
    n % 4 = 1 ↔ ∃ m : ℕ, n = 5 + 4 * m :=
  ⟨fun h ↦ ⟨(n - 5) / 4, by omega⟩, fun ⟨m, hm⟩ ↦ by omega⟩

private lemma mod_four_eq_three_iff_seven_add {n : ℕ} (hn5 : 5 ≤ n) :
    n % 4 = 3 ↔ ∃ m : ℕ, n = 7 + 4 * m :=
  ⟨fun h ↦ ⟨(n - 7) / 4, by omega⟩, fun ⟨m, hm⟩ ↦ by omega⟩

private lemma filter_Icc_one_even_eq_two (u : ℕ) :
    (Finset.Icc 1 u).filter Even = (Finset.Icc 2 u).filter Even := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨⟨h1, h2⟩, he⟩ ↦ ⟨⟨?_, h2⟩, he⟩, fun ⟨⟨h1, h2⟩, he⟩ ↦ ⟨⟨by omega, h2⟩, he⟩⟩
  by_contra hlt
  have : x = 1 := by omega
  subst this
  exact (by decide : ¬ Even 1) he

private lemma sum_range_id (t : ℕ) :
    ∑ i ∈ Finset.range t, (i : ℝ) = (t : ℝ) * ((t : ℝ) - 1) / 2 := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_sq (t : ℕ) :
    ∑ i ∈ Finset.range t, (i : ℝ) ^ 2 =
      (t : ℝ) * ((t : ℝ) - 1) * (2 * (t : ℝ) - 1) / 6 := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_Icc_even_eq (u : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ (Finset.Icc 1 u).filter Even, f k =
      ∑ i ∈ Finset.range (u / 2), f (2 * (i + 1)) := by
  refine (Finset.sum_bij (fun i _ ↦ 2 * (i + 1)) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hi ⊢
    exact ⟨⟨by omega, by omega⟩, ⟨i + 1, by omega⟩⟩
  · intro a _ b _ hab; omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hk ⊢
    obtain ⟨r, hr⟩ := hk.2
    exact ⟨r - 1, by omega, by omega⟩

private lemma sum_Icc_odd_eq (u : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ (Finset.Icc 1 u).filter Odd, f k =
      ∑ i ∈ Finset.range ((u + 1) / 2), f (2 * i + 1) := by
  refine (Finset.sum_bij (fun i _ ↦ 2 * i + 1) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hi ⊢
    exact ⟨⟨by omega, by omega⟩, ⟨i, by omega⟩⟩
  · intro a _ b _ hab; omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hk ⊢
    obtain ⟨r, hr⟩ := hk.2
    exact ⟨r, by omega, by omega⟩

private lemma sum_Icc_even_one (u : ℕ) :
    ∑ _k ∈ (Finset.Icc 1 u).filter Even, (1 : ℝ) = ((u / 2 : ℕ) : ℝ) := by
  rw [sum_Icc_even_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private lemma sum_Icc_even_id (u : ℕ) :
    ∑ k ∈ (Finset.Icc 1 u).filter Even, (k : ℝ) =
      ((u / 2 : ℕ) : ℝ) * (((u / 2 : ℕ) : ℝ) + 1) := by
  rw [sum_Icc_even_eq]
  have h : ∀ i : ℕ, ((2 * (i + 1) : ℕ) : ℝ) = 2 * (i : ℝ) + 2 := fun i ↦ by push_cast; ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sum_range_id]
  ring

private lemma sum_Icc_even_sq (u : ℕ) :
    ∑ k ∈ (Finset.Icc 1 u).filter Even, (k : ℝ) ^ 2 =
      2 * ((u / 2 : ℕ) : ℝ) * (((u / 2 : ℕ) : ℝ) + 1) * (2 * ((u / 2 : ℕ) : ℝ) + 1) / 3 := by
  rw [sum_Icc_even_eq]
  have h : ∀ i : ℕ, ((2 * (i + 1) : ℕ) : ℝ) ^ 2 = 4 * (i : ℝ) ^ 2 + 8 * (i : ℝ) + 4 :=
    fun i ↦ by push_cast; ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sum_range_id, sum_range_sq]
  ring

private lemma sum_Icc_odd_one (u : ℕ) :
    ∑ _k ∈ (Finset.Icc 1 u).filter Odd, (1 : ℝ) = (((u + 1) / 2 : ℕ) : ℝ) := by
  rw [sum_Icc_odd_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private lemma sum_Icc_odd_id (u : ℕ) :
    ∑ k ∈ (Finset.Icc 1 u).filter Odd, (k : ℝ) = (((u + 1) / 2 : ℕ) : ℝ) ^ 2 := by
  rw [sum_Icc_odd_eq]
  have h : ∀ i : ℕ, ((2 * i + 1 : ℕ) : ℝ) = 2 * (i : ℝ) + 1 := fun i ↦ by push_cast; ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, sum_range_id]
  ring

private lemma sum_Icc_odd_sq (u : ℕ) :
    ∑ k ∈ (Finset.Icc 1 u).filter Odd, (k : ℝ) ^ 2 =
      (((u + 1) / 2 : ℕ) : ℝ) * (2 * (((u + 1) / 2 : ℕ) : ℝ) - 1) *
        (2 * (((u + 1) / 2 : ℕ) : ℝ) + 1) / 3 := by
  rw [sum_Icc_odd_eq]
  have h : ∀ i : ℕ, ((2 * i + 1 : ℕ) : ℝ) ^ 2 = 4 * (i : ℝ) ^ 2 + 4 * (i : ℝ) + 1 :=
    fun i ↦ by push_cast; ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, sum_range_id, sum_range_sq]
  ring

/-- Sum of even integers in `[1, (n - 3) / 2]` when `n = 5 + 4 * m`. -/
theorem sum_even_Icc_of_five_add_four_mul {n : ℕ} (hm : ∃ m : ℕ, n = 5 + 4 * m) :
    ∑ k ∈ (Finset.Icc 1 ((n - 3) / 2)).filter Even, (k : ℝ) =
      ((n : ℝ) - 5) * (n - 1) / 16 := by
  obtain ⟨m, rfl⟩ := hm
  rw [sum_Icc_even_id, show (5 + 4 * m - 3) / 2 / 2 = m by omega]
  push_cast; ring

/-- Sum of odd integers in `[1, (n - 3) / 2]` when `n = 5 + 4 * m`. -/
theorem sum_odd_Icc_of_five_add_four_mul {n : ℕ} (hm : ∃ m : ℕ, n = 5 + 4 * m) :
    ∑ k ∈ (Finset.Icc 1 ((n - 3) / 2)).filter Odd, (k : ℝ) =
      ((n : ℝ) - 1) ^ 2 / 16 := by
  obtain ⟨m, rfl⟩ := hm
  rw [sum_Icc_odd_id, show ((5 + 4 * m - 3) / 2 + 1) / 2 = m + 1 by omega]
  push_cast; ring

/-- Sum of squares of even integers in `[1, (n - 3) / 2]` when `n = 5 + 4 * m`. -/
theorem sum_sq_even_Icc_of_five_add_four_mul {n : ℕ} (hm : ∃ m : ℕ, n = 5 + 4 * m) :
    ∑ k ∈ (Finset.Icc 1 ((n - 3) / 2)).filter Even, (k : ℝ) ^ 2 =
      ((n : ℝ) - 5) * (n - 1) * (n - 3) / 48 := by
  obtain ⟨m, rfl⟩ := hm
  rw [sum_Icc_even_sq, show (5 + 4 * m - 3) / 2 / 2 = m by omega]
  push_cast; ring

/-- Sum of squares of odd integers in `[1, (n - 3) / 2]` when `n = 5 + 4 * m`. -/
theorem sum_sq_odd_Icc_of_five_add_four_mul {n : ℕ} (hm : ∃ m : ℕ, n = 5 + 4 * m) :
    ∑ k ∈ (Finset.Icc 1 ((n - 3) / 2)).filter Odd, (k : ℝ) ^ 2 =
      ((n : ℝ) - 1) * (n - 3) * (n + 1) / 48 := by
  obtain ⟨m, rfl⟩ := hm
  rw [sum_Icc_odd_sq, show ((5 + 4 * m - 3) / 2 + 1) / 2 = m + 1 by omega]
  push_cast; ring

/-- Sum of even integers in `[2, (n - 3) / 2]` when `n = 7 + 4 * m`. -/
theorem sum_even_Icc_of_seven_add_four_mul {n : ℕ} (hm : ∃ m : ℕ, n = 7 + 4 * m) :
    ∑ k ∈ (Finset.Icc 2 ((n - 3) / 2)).filter Even, (k : ℝ) =
      ((n : ℝ) - 3) * (n + 1) / 16 := by
  obtain ⟨m, rfl⟩ := hm
  rw [← filter_Icc_one_even_eq_two, sum_Icc_even_id,
    show (7 + 4 * m - 3) / 2 / 2 = m + 1 by omega]
  push_cast; ring

/-- Sum of odd integers in `[1, (n - 3) / 2]` when `n = 7 + 4 * m`. -/
theorem sum_odd_Icc_of_seven_add_four_mul {n : ℕ} (hm : ∃ m : ℕ, n = 7 + 4 * m) :
    ∑ k ∈ (Finset.Icc 1 ((n - 3) / 2)).filter Odd, (k : ℝ) =
      ((n : ℝ) - 3) ^ 2 / 16 := by
  obtain ⟨m, rfl⟩ := hm
  rw [sum_Icc_odd_id, show ((7 + 4 * m - 3) / 2 + 1) / 2 = m + 1 by omega]
  push_cast; ring

/-- Sum of squares of even integers in `[1, (n - 3) / 2]` when `n = 7 + 4 * m`. -/
theorem sum_sq_even_Icc_of_seven_add_four_mul {n : ℕ} (hm : ∃ m : ℕ, n = 7 + 4 * m) :
    ∑ k ∈ (Finset.Icc 1 ((n - 3) / 2)).filter Even, (k : ℝ) ^ 2 =
      ((n : ℝ) - 3) * (n + 1) * (n - 1) / 48 := by
  obtain ⟨m, rfl⟩ := hm
  rw [sum_Icc_even_sq, show (7 + 4 * m - 3) / 2 / 2 = m + 1 by omega]
  push_cast; ring

/-- Sum of squares of odd integers in `[1, (n - 3) / 2]` when `n = 7 + 4 * m`. -/
theorem sum_sq_odd_Icc_of_seven_add_four_mul {n : ℕ} (hm : ∃ m : ℕ, n = 7 + 4 * m) :
    ∑ k ∈ (Finset.Icc 1 ((n - 3) / 2)).filter Odd, (k : ℝ) ^ 2 =
      ((n : ℝ) - 3) * (n - 1) * (n - 5) / 48 := by
  obtain ⟨m, rfl⟩ := hm
  rw [sum_Icc_odd_sq, show ((7 + 4 * m - 3) / 2 + 1) / 2 = m + 1 by omega]
  push_cast; ring

/-- Bundled summation identities for `n = 5 + 4 * m`, including expanded polynomial forms. -/
theorem wheelSums_of_five_add_four_mul {n : ℕ} (hm : ∃ m : ℕ, n = 5 + 4 * m) :
    (∑ k ∈ (Finset.Icc 1 ((n - 3) / 2)).filter Even, (k : ℝ) =
        ((n : ℝ) ^ 2 - 6 * n + 5) / 16) ∧
      (∑ k ∈ (Finset.Icc 1 ((n - 3) / 2)).filter Odd, (k : ℝ) =
        ((n : ℝ) ^ 2 - 2 * n + 1) / 16) ∧
      (∑ k ∈ (Finset.Icc 1 ((n - 3) / 2)).filter Even, (k : ℝ) ^ 2 =
        ((n : ℝ) ^ 3 - 9 * n ^ 2 + 23 * n - 15) / 48) ∧
      (∑ k ∈ (Finset.Icc 1 ((n - 3) / 2)).filter Odd, (k : ℝ) ^ 2 =
        ((n : ℝ) ^ 3 - 3 * n ^ 2 - n + 3) / 48) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sum_even_Icc_of_five_add_four_mul hm]; ring
  · rw [sum_odd_Icc_of_five_add_four_mul hm]; ring
  · rw [sum_sq_even_Icc_of_five_add_four_mul hm]; ring
  · rw [sum_sq_odd_Icc_of_five_add_four_mul hm]; ring

/-- Bundled summation identities for `n = 7 + 4 * m`, including expanded polynomial forms. -/
theorem wheelSums_of_seven_add_four_mul {n : ℕ} (hm : ∃ m : ℕ, n = 7 + 4 * m) :
    (∑ k ∈ (Finset.Icc 2 ((n - 3) / 2)).filter Even, (k : ℝ) =
        ((n : ℝ) ^ 2 - 2 * n - 3) / 16) ∧
      (∑ k ∈ (Finset.Icc 1 ((n - 3) / 2)).filter Odd, (k : ℝ) =
        ((n : ℝ) ^ 2 - 6 * n + 9) / 16) ∧
      (∑ k ∈ (Finset.Icc 1 ((n - 3) / 2)).filter Even, (k : ℝ) ^ 2 =
        ((n : ℝ) ^ 3 - 3 * n ^ 2 - n + 3) / 48) ∧
      (∑ k ∈ (Finset.Icc 1 ((n - 3) / 2)).filter Odd, (k : ℝ) ^ 2 =
        ((n : ℝ) ^ 3 - 9 * n ^ 2 + 23 * n - 15) / 48) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sum_even_Icc_of_seven_add_four_mul hm]; ring
  · rw [sum_odd_Icc_of_seven_add_four_mul hm]; ring
  · rw [sum_sq_even_Icc_of_seven_add_four_mul hm]; ring
  · rw [sum_sq_odd_Icc_of_seven_add_four_mul hm]; ring

/-! ### Definition and polynomial representation of `wheelZ`, `wheelU`, `wheelAlt` -/

/-- Natural-indexed entry `z(k)` for the lower-right block of `(D + aaᵀ)⁻¹` for odd `n ≥ 5`. -/
noncomputable def wheelZNat (n k : ℕ) : ℝ :=
  let m := min k (n - 1 - k)
  if m = 0 then (-(n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + n + 9) / 12
  else if m = (n - 1) / 2 then
    if n % 4 = 1 then ((n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 + 11 * n + 15) / 24
    else (-(n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + n - 27) / 24
  else if Even m then
    (-6 * ((n : ℝ) - 1) * (m : ℝ) ^ 2 + 6 * ((n : ℝ) - 1) ^ 2 * (m : ℝ) -
      (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + n + 9) / 12
  else
    (6 * ((n : ℝ) - 1) * (m : ℝ) ^ 2 - 6 * ((n : ℝ) - 1) ^ 2 * (m : ℝ) +
      (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 + 5 * n - 15) / 12

theorem wheelZNat_def :
    wheelZNat = fun (n k : ℕ) ↦
      let m := min k (n - 1 - k)
      if m = 0 then (-(n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + n + 9) / 12
      else if m = (n - 1) / 2 then
        if n % 4 = 1 then ((n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 + 11 * n + 15) / 24
        else (-(n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + n - 27) / 24
      else if Even m then
        (-6 * ((n : ℝ) - 1) * (m : ℝ) ^ 2 + 6 * ((n : ℝ) - 1) ^ 2 * (m : ℝ) -
          (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + n + 9) / 12
      else
        (6 * ((n : ℝ) - 1) * (m : ℝ) ^ 2 - 6 * ((n : ℝ) - 1) ^ 2 * (m : ℝ) +
          (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 + 5 * n - 15) / 12 := by rfl

/-- Vector `z ∈ ℝ^(n - 1)` defining `circ(z)` in `(D + aaᵀ)⁻¹` for odd `n ≥ 5`. -/
noncomputable def wheelZ (n : ℕ) : Fin (n - 1) → ℝ :=
  fun k ↦ wheelZNat n k.val

theorem wheelZ_def (n : ℕ) : wheelZ n = fun k ↦ wheelZNat n k.val := by rfl

@[simp]
theorem wheelZ_apply (n : ℕ) (k : Fin (n - 1)) : wheelZ n k = wheelZNat n k.val := by rfl

/-- Vector `u = (0, 1, 2, ..., 2, 1) ∈ ℝ^(n - 1)` giving `circ(u)` in the wheel distance
matrix. -/
noncomputable def wheelU (n : ℕ) : Fin (n - 1) → ℝ :=
  fun k ↦ if k.val = 0 then 0 else if k.val = 1 ∨ k.val = n - 2 then 1 else 2

theorem wheelU_def (n : ℕ) :
    wheelU n = fun k ↦ if k.val = 0 then 0 else if k.val = 1 ∨ k.val = n - 2 then 1 else 2 := by
  rfl

@[simp]
theorem wheelU_apply (n : ℕ) (k : Fin (n - 1)) :
    wheelU n k = if k.val = 0 then 0 else if k.val = 1 ∨ k.val = n - 2 then 1 else 2 := by
  rfl

/-- Alternating vector `v = (1, -1, 1, ..., -1) ∈ ℝ^(n - 1)`. -/
noncomputable def wheelAlt (n : ℕ) : Fin (n - 1) → ℝ :=
  fun k ↦ (-1 : ℝ) ^ k.val

theorem wheelAlt_def (n : ℕ) : wheelAlt n = fun k ↦ (-1 : ℝ) ^ k.val := by rfl

@[simp]
theorem wheelAlt_apply (n : ℕ) (k : Fin (n - 1)) : wheelAlt n k = (-1 : ℝ) ^ k.val := by rfl

theorem wheelZNat_zero (n : ℕ) :
    wheelZNat n 0 = (-(n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + n + 9) / 12 := by
  simp [wheelZNat_def]

theorem wheelZNat_symm {n k : ℕ} (hk : k ≤ n - 1) :
    wheelZNat n (n - 1 - k) = wheelZNat n k := by
  have hmin : min (n - 1 - k) (n - 1 - (n - 1 - k)) = min k (n - 1 - k) := by
    rw [Nat.sub_sub_self hk, min_comm]
  simp only [wheelZNat_def, hmin]

theorem wheelZ_neg {n : ℕ} (hn5 : 5 ≤ n) (k : Fin (n - 1)) :
    wheelZ n (-k) = wheelZ n k := by
  have : NeZero (n - 1) := ⟨by omega⟩
  rw [wheelZ_apply, wheelZ_apply, Fin.val_neg]
  split_ifs with hk0
  · simp [hk0]
  · exact wheelZNat_symm (by omega)

theorem transpose_rowCirculant_wheelZ {n : ℕ} (hn5 : 5 ≤ n) :
    (Matrix.rowCirculant (wheelZ n))ᵀ = Matrix.rowCirculant (wheelZ n) := by
  have : NeZero (n - 1) := ⟨by omega⟩
  ext i j
  simp only [Matrix.transpose_apply, Matrix.rowCirculant_apply]
  rw [← wheelZ_neg hn5 (i - j), neg_sub]

theorem wheelU_neg {n : ℕ} (hn5 : 5 ≤ n) (k : Fin (n - 1)) :
    wheelU n (-k) = wheelU n k := by
  have : NeZero (n - 1) := ⟨by omega⟩
  simp only [wheelU_apply, Fin.val_neg]
  split_ifs with hk0 <;> simp_all <;> omega

private lemma even_sub_iff_even {n k : ℕ} (hn_odd : Odd n) (hn1 : 1 ≤ n) (hk : k ≤ n - 1) :
    Even (n - 1 - k) ↔ Even k := by
  obtain ⟨t, ht⟩ := hn_odd
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨t - r, by omega⟩, fun ⟨r, hr⟩ ↦ ⟨t - r, by omega⟩⟩

theorem wheelAlt_neg {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) (k : Fin (n - 1)) :
    wheelAlt n (-k) = wheelAlt n k := by
  have : NeZero (n - 1) := ⟨by omega⟩
  simp only [wheelAlt_apply, Fin.val_neg]
  split_ifs with hk0
  · simp [hk0]
  · have hpar := even_sub_iff_even hn_odd (by omega) (Nat.le_of_lt k.isLt)
    rcases Nat.even_or_odd k.val with h | h
    · rw [h.neg_one_pow, (hpar.mpr h).neg_one_pow]
    · have ho : Odd (n - 1 - k.val) := by
        rw [← Nat.not_even_iff_odd, hpar, Nat.not_even_iff_odd]; exact h
      rw [h.neg_one_pow, ho.neg_one_pow]

private lemma cast_half_sub_one {n : ℕ} (hn_odd : Odd n) (hn1 : 1 ≤ n) :
    (((n - 1) / 2 : ℕ) : ℝ) = ((n : ℝ) - 1) / 2 := by
  obtain ⟨t, rfl⟩ := hn_odd
  have h1 : (2 * t + 1 - 1) / 2 = t := by omega
  rw [h1]; push_cast; ring

/-- For `k ≤ n - 1` even and odd `n ≥ 5`, `wheelZNat n k` agrees with the even quadratic
polynomial in `k`. -/
theorem wheelZNat_eq_even_poly {n k : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) (hk : k ≤ n - 1)
    (heven : Even k) :
    wheelZNat n k =
      (-6 * ((n : ℝ) - 1) * (k : ℝ) ^ 2 + 6 * ((n : ℝ) - 1) ^ 2 * (k : ℝ) -
        (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + n + 9) / 12 := by
  set m := min k (n - 1 - k)
  have hm_even : Even m := by
    rcases le_total k (n - 1 - k) with hle | hle
    · simpa [m, min_eq_left hle] using heven
    · simpa [m, min_eq_right hle] using (even_sub_iff_even hn_odd (by omega) hk).mpr heven
  have hm_poly :
      (-6 * ((n : ℝ) - 1) * (m : ℝ) ^ 2 + 6 * ((n : ℝ) - 1) ^ 2 * (m : ℝ) -
        (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + n + 9) / 12 =
      (-6 * ((n : ℝ) - 1) * (k : ℝ) ^ 2 + 6 * ((n : ℝ) - 1) ^ 2 * (k : ℝ) -
        (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + n + 9) / 12 := by
    rcases le_total k (n - 1 - k) with hle | hle
    · simp [m, min_eq_left hle]
    · simp only [m, min_eq_right hle]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
  rw [← hm_poly, wheelZNat_def]
  dsimp only
  change (if m = 0 then _ else _) = _
  split_ifs with hm0 hmmid hmod4
  · rw [hm0]; push_cast; ring
  · have hmn : (m : ℝ) = ((n : ℝ) - 1) / 2 := by
      change m = (n - 1) / 2 at hmmid
      rw [hmmid, cast_half_sub_one hn_odd (by omega)]
    rw [hmn]; ring
  · exfalso
    rcases even_or_odd_mod_four hn_odd hn5 with h1 | h3
    · exact hmod4 h1
    · obtain ⟨t, ht⟩ := (mod_four_eq_three_iff_seven_add hn5).mp h3
      have ho : Odd ((n - 1) / 2) := ⟨t + 1, by omega⟩
      change m = (n - 1) / 2 at hmmid
      rw [hmmid] at hm_even
      exact (Nat.not_even_iff_odd.mpr ho) hm_even
  · rfl

/-- For `k ≤ n - 1` odd and odd `n ≥ 5`, `wheelZNat n k` agrees with the odd quadratic
polynomial in `k`. -/
theorem wheelZNat_eq_odd_poly {n k : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) (hk : k ≤ n - 1)
    (hodd : Odd k) :
    wheelZNat n k =
      (6 * ((n : ℝ) - 1) * (k : ℝ) ^ 2 - 6 * ((n : ℝ) - 1) ^ 2 * (k : ℝ) +
        (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 + 5 * n - 15) / 12 := by
  set m := min k (n - 1 - k)
  have hm_odd : Odd m := by
    rcases le_total k (n - 1 - k) with hle | hle
    · simpa [m, min_eq_left hle] using hodd
    · simp only [m, min_eq_right hle]
      rw [← Nat.not_even_iff_odd, even_sub_iff_even hn_odd (by omega) hk, Nat.not_even_iff_odd]
      exact hodd
  have hm_not_even : ¬ Even m := Nat.not_even_iff_odd.mpr hm_odd
  have hm_poly :
      (6 * ((n : ℝ) - 1) * (m : ℝ) ^ 2 - 6 * ((n : ℝ) - 1) ^ 2 * (m : ℝ) +
        (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 + 5 * n - 15) / 12 =
      (6 * ((n : ℝ) - 1) * (k : ℝ) ^ 2 - 6 * ((n : ℝ) - 1) ^ 2 * (k : ℝ) +
        (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 + 5 * n - 15) / 12 := by
    rcases le_total k (n - 1 - k) with hle | hle
    · simp [m, min_eq_left hle]
    · simp only [m, min_eq_right hle]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
  rw [← hm_poly, wheelZNat_def]
  dsimp only
  change (if m = 0 then _ else _) = _
  split_ifs with hm0 hmmid hmod4
  · rw [hm0] at hm_odd; exact absurd hm_odd (by decide)
  · exfalso
    obtain ⟨t, ht⟩ := (mod_four_eq_one_iff_five_add hn5).mp hmod4
    have hev : Even ((n - 1) / 2) := ⟨t + 1, by omega⟩
    change m = (n - 1) / 2 at hmmid
    rw [hmmid] at hm_not_even
    exact hm_not_even hev
  · have hmn : (m : ℝ) = ((n : ℝ) - 1) / 2 := by
      change m = (n - 1) / 2 at hmmid
      rw [hmmid, cast_half_sub_one hn_odd (by omega)]
    rw [hmn]; ring
  · rfl

/-! ### Identities for `wheelZ` -/

private lemma sum_poly_div_twelve (s : Finset ℕ) (a b c : ℝ) :
    ∑ k ∈ s, (a * (k : ℝ) ^ 2 + b * (k : ℝ) + c) / 12 =
      (a * ∑ k ∈ s, (k : ℝ) ^ 2 + b * ∑ k ∈ s, (k : ℝ) +
        c * ∑ _k ∈ s, (1 : ℝ)) / 12 := by
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  congr 1
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one,
    mul_comm c]

/-- Sum of `z(k)` over even `1 ≤ k ≤ (n - 3) / 2` when `n = 5 + 4 * m`. -/
theorem sum_wheelZNat_even_half_of_five_add {n : ℕ} (hm : ∃ m : ℕ, n = 5 + 4 * m) :
    ∑ k ∈ (Finset.Icc 1 ((n - 3) / 2)).filter Even, wheelZNat n k =
      ((n : ℝ) ^ 3 - 3 * n ^ 2 - n - 45) / 48 := by
  obtain ⟨m, rfl⟩ := hm
  have hodd : Odd (5 + 4 * m) := ⟨2 * m + 2, by omega⟩
  rw [show (5 + 4 * m - 3) / 2 = 2 * m + 1 by omega]
  have hcongr :
      ∑ k ∈ (Finset.Icc 1 (2 * m + 1)).filter Even, wheelZNat (5 + 4 * m) k =
        ∑ k ∈ (Finset.Icc 1 (2 * m + 1)).filter Even,
          ((-6 * (((5 + 4 * m : ℕ) : ℝ) - 1)) * (k : ℝ) ^ 2 +
            (6 * (((5 + 4 * m : ℕ) : ℝ) - 1) ^ 2) * (k : ℝ) +
            (-((5 + 4 * m : ℕ) : ℝ) ^ 3 + 3 * ((5 + 4 * m : ℕ) : ℝ) ^ 2 +
              ((5 + 4 * m : ℕ) : ℝ) + 9)) / 12 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    rw [wheelZNat_eq_even_poly hodd (by omega) (by omega) hk.2]; ring
  rw [hcongr, sum_poly_div_twelve, sum_Icc_even_one, sum_Icc_even_id, sum_Icc_even_sq,
    show (2 * m + 1) / 2 = m by omega]
  push_cast; ring

/-- Sum of `z(k)` over odd `1 ≤ k ≤ (n - 3) / 2` when `n = 5 + 4 * m`. -/
theorem sum_wheelZNat_odd_half_of_five_add {n : ℕ} (hm : ∃ m : ℕ, n = 5 + 4 * m) :
    ∑ k ∈ (Finset.Icc 1 ((n - 3) / 2)).filter Odd, wheelZNat n k =
      -((n : ℝ) - 1) / 4 := by
  obtain ⟨m, rfl⟩ := hm
  have hodd : Odd (5 + 4 * m) := ⟨2 * m + 2, by omega⟩
  rw [show (5 + 4 * m - 3) / 2 = 2 * m + 1 by omega]
  have hcongr :
      ∑ k ∈ (Finset.Icc 1 (2 * m + 1)).filter Odd, wheelZNat (5 + 4 * m) k =
        ∑ k ∈ (Finset.Icc 1 (2 * m + 1)).filter Odd,
          ((6 * (((5 + 4 * m : ℕ) : ℝ) - 1)) * (k : ℝ) ^ 2 +
            (-6 * (((5 + 4 * m : ℕ) : ℝ) - 1) ^ 2) * (k : ℝ) +
            (((5 + 4 * m : ℕ) : ℝ) ^ 3 - 3 * ((5 + 4 * m : ℕ) : ℝ) ^ 2 +
              5 * ((5 + 4 * m : ℕ) : ℝ) - 15)) / 12 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    rw [wheelZNat_eq_odd_poly hodd (by omega) (by omega) hk.2]; ring
  rw [hcongr, sum_poly_div_twelve, sum_Icc_odd_one, sum_Icc_odd_id, sum_Icc_odd_sq,
    show (2 * m + 1 + 1) / 2 = m + 1 by omega]
  push_cast; ring

/-- Sum of `z(k)` over even `1 ≤ k ≤ (n - 3) / 2` when `n = 7 + 4 * m`. -/
theorem sum_wheelZNat_even_half_of_seven_add {n : ℕ} (hm : ∃ m : ℕ, n = 7 + 4 * m) :
    ∑ k ∈ (Finset.Icc 1 ((n - 3) / 2)).filter Even, wheelZNat n k =
      (2 * (n : ℝ) ^ 3 - 6 * n ^ 2 + 10 * n - 30) / 48 := by
  obtain ⟨m, rfl⟩ := hm
  have hodd : Odd (7 + 4 * m) := ⟨2 * m + 3, by omega⟩
  rw [show (7 + 4 * m - 3) / 2 = 2 * m + 2 by omega]
  have hcongr :
      ∑ k ∈ (Finset.Icc 1 (2 * m + 2)).filter Even, wheelZNat (7 + 4 * m) k =
        ∑ k ∈ (Finset.Icc 1 (2 * m + 2)).filter Even,
          ((-6 * (((7 + 4 * m : ℕ) : ℝ) - 1)) * (k : ℝ) ^ 2 +
            (6 * (((7 + 4 * m : ℕ) : ℝ) - 1) ^ 2) * (k : ℝ) +
            (-((7 + 4 * m : ℕ) : ℝ) ^ 3 + 3 * ((7 + 4 * m : ℕ) : ℝ) ^ 2 +
              ((7 + 4 * m : ℕ) : ℝ) + 9)) / 12 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    rw [wheelZNat_eq_even_poly hodd (by omega) (by omega) hk.2]; ring
  rw [hcongr, sum_poly_div_twelve, sum_Icc_even_one, sum_Icc_even_id, sum_Icc_even_sq,
    show (2 * m + 2) / 2 = m + 1 by omega]
  push_cast; ring

/-- Sum of `z(k)` over odd `1 ≤ k ≤ (n - 3) / 2` when `n = 7 + 4 * m`. -/
theorem sum_wheelZNat_odd_half_of_seven_add {n : ℕ} (hm : ∃ m : ℕ, n = 7 + 4 * m) :
    ∑ k ∈ (Finset.Icc 1 ((n - 3) / 2)).filter Odd, wheelZNat n k =
      ((n : ℝ) ^ 3 - 3 * n ^ 2 - 13 * n + 39) / 48 := by
  obtain ⟨m, rfl⟩ := hm
  have hodd : Odd (7 + 4 * m) := ⟨2 * m + 3, by omega⟩
  rw [show (7 + 4 * m - 3) / 2 = 2 * m + 2 by omega]
  have hcongr :
      ∑ k ∈ (Finset.Icc 1 (2 * m + 2)).filter Odd, wheelZNat (7 + 4 * m) k =
        ∑ k ∈ (Finset.Icc 1 (2 * m + 2)).filter Odd,
          ((6 * (((7 + 4 * m : ℕ) : ℝ) - 1)) * (k : ℝ) ^ 2 +
            (-6 * (((7 + 4 * m : ℕ) : ℝ) - 1) ^ 2) * (k : ℝ) +
            (((7 + 4 * m : ℕ) : ℝ) ^ 3 - 3 * ((7 + 4 * m : ℕ) : ℝ) ^ 2 +
              5 * ((7 + 4 * m : ℕ) : ℝ) - 15)) / 12 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    rw [wheelZNat_eq_odd_poly hodd (by omega) (by omega) hk.2]; ring
  rw [hcongr, sum_poly_div_twelve, sum_Icc_odd_one, sum_Icc_odd_id, sum_Icc_odd_sq,
    show (2 * m + 2 + 1) / 2 = m + 1 by omega]
  push_cast; ring

private lemma sum_wheelZNat_upper_half {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) (p : ℕ → Prop)
    [DecidablePred p] (hp : ∀ k ≤ n - 1, p (n - 1 - k) ↔ p k) :
    ∑ k ∈ (Finset.Icc ((n + 1) / 2) (n - 2)).filter p, wheelZNat n k =
      ∑ k ∈ (Finset.Icc 1 ((n - 3) / 2)).filter p, wheelZNat n k := by
  obtain ⟨t, ht⟩ := hn_odd
  refine Finset.sum_bij (fun k _ ↦ n - 1 - k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    exact ⟨⟨by omega, by omega⟩, (hp k (by omega)).mpr hk.2⟩
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
    omega
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb
    refine ⟨n - 1 - b, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, (hp b (by omega)).mpr hb.2⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    exact (wheelZNat_symm (by omega)).symm

private lemma sum_Icc_zero_to_sub_two_split {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n)
    (p : ℕ → Prop) [DecidablePred p] (hp : ∀ k ≤ n - 1, p (n - 1 - k) ↔ p k) :
    ∑ k ∈ (Finset.Icc 0 (n - 2)).filter p, wheelZNat n k =
      (if p 0 then wheelZNat n 0 else 0) +
        2 * ∑ k ∈ (Finset.Icc 1 ((n - 3) / 2)).filter p, wheelZNat n k +
        (if p ((n - 1) / 2) then wheelZNat n ((n - 1) / 2) else 0) := by
  obtain ⟨t, ht⟩ := hn_odd
  have hIcc_eq : ∀ a b : ℕ, Finset.Icc a b = Finset.Ico a (b + 1) := fun a b ↦ by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  let f : ℕ → ℝ := fun k ↦ if p k then wheelZNat n k else 0
  have hconv : ∀ a b : ℕ,
      ∑ k ∈ (Finset.Icc a b).filter p, wheelZNat n k = ∑ k ∈ Finset.Ico a (b + 1), f k := by
    intro a b
    rw [Finset.sum_filter, hIcc_eq]
  rw [hconv 0 (n - 2), hconv 1 ((n - 3) / 2)]
  have hs1 : ∑ k ∈ Finset.Ico 0 1, f k + ∑ k ∈ Finset.Ico 1 (n - 1), f k =
      ∑ k ∈ Finset.Ico 0 (n - 1), f k :=
    Finset.sum_Ico_consecutive f (by omega) (by omega)
  have hs2 : ∑ k ∈ Finset.Ico 1 ((n - 1) / 2), f k +
      ∑ k ∈ Finset.Ico ((n - 1) / 2) (n - 1), f k = ∑ k ∈ Finset.Ico 1 (n - 1), f k :=
    Finset.sum_Ico_consecutive f (by omega) (by omega)
  have hs3 : ∑ k ∈ Finset.Ico ((n - 1) / 2) ((n + 1) / 2), f k +
      ∑ k ∈ Finset.Ico ((n + 1) / 2) (n - 1), f k =
      ∑ k ∈ Finset.Ico ((n - 1) / 2) (n - 1), f k :=
    Finset.sum_Ico_consecutive f (by omega) (by omega)
  have h0 : Finset.Ico 0 1 = {0} := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  have hm : Finset.Ico ((n - 1) / 2) ((n + 1) / 2) = {(n - 1) / 2} := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  have hup := sum_wheelZNat_upper_half ⟨t, ht⟩ hn5 p hp
  rw [hconv ((n + 1) / 2) (n - 2), hconv 1 ((n - 3) / 2)] at hup
  have heq1 : (n - 2 + 1) = n - 1 := by omega
  have heq2 : ((n - 3) / 2 + 1) = (n - 1) / 2 := by omega
  rw [heq1] at hup ⊢
  rw [heq2] at hup ⊢
  rw [h0, Finset.sum_singleton] at hs1
  rw [hm, Finset.sum_singleton] at hs3
  linarith

/-- Sum of `z(k)` over all even `0 ≤ k ≤ n - 2`. -/
theorem sum_wheelZNat_even {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    ∑ k ∈ (Finset.Icc 0 (n - 2)).filter Even, wheelZNat n k = ((n : ℝ) - 1) / 2 := by
  rw [sum_Icc_zero_to_sub_two_split hn_odd hn5 Even
    (fun k hk ↦ even_sub_iff_even hn_odd (by omega) hk)]
  have hev0 : Even 0 := ⟨0, rfl⟩
  simp only [hev0, ↓reduceIte, wheelZNat_zero]
  rcases odd_ge_five_eq_five_or_seven_add_four_mul hn_odd hn5 with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hmid : Even ((n - 1) / 2) := ⟨m + 1, by omega⟩
    have hmid_val : wheelZNat n ((n - 1) / 2) =
        ((n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 + 11 * n + 15) / 24 := by
      rw [wheelZNat_eq_even_poly hn_odd hn5 (by omega) hmid, cast_half_sub_one hn_odd (by omega)]
      ring
    simp only [hmid, ↓reduceIte, hmid_val, sum_wheelZNat_even_half_of_five_add ⟨m, hm⟩]
    ring
  · have hmid : ¬ Even ((n - 1) / 2) := Nat.not_even_iff_odd.mpr ⟨m + 1, by omega⟩
    simp only [hmid, ↓reduceIte, sum_wheelZNat_even_half_of_seven_add ⟨m, hm⟩]
    ring

/-- Sum of `z(k)` over all odd `0 ≤ k ≤ n - 2`. -/
theorem sum_wheelZNat_odd {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    ∑ k ∈ (Finset.Icc 0 (n - 2)).filter Odd, wheelZNat n k = -((n : ℝ) - 1) / 2 := by
  have hodd_symm : ∀ k ≤ n - 1, Odd (n - 1 - k) ↔ Odd k := fun k hk ↦ by
    rw [← Nat.not_even_iff_odd, even_sub_iff_even hn_odd (by omega) hk, Nat.not_even_iff_odd]
  rw [sum_Icc_zero_to_sub_two_split hn_odd hn5 Odd hodd_symm]
  have hnot0 : ¬ Odd 0 := by decide
  simp only [hnot0, ↓reduceIte, zero_add]
  rcases odd_ge_five_eq_five_or_seven_add_four_mul hn_odd hn5 with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hmid : ¬ Odd ((n - 1) / 2) := Nat.not_odd_iff_even.mpr ⟨m + 1, by omega⟩
    simp only [hmid, ↓reduceIte, add_zero, sum_wheelZNat_odd_half_of_five_add ⟨m, hm⟩]
    ring
  · have hmid : Odd ((n - 1) / 2) := ⟨m + 1, by omega⟩
    have hmid_val : wheelZNat n ((n - 1) / 2) =
        (-(n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + n - 27) / 24 := by
      rw [wheelZNat_eq_odd_poly hn_odd hn5 (by omega) hmid, cast_half_sub_one hn_odd (by omega)]
      ring
    simp only [hmid, ↓reduceIte, hmid_val, sum_wheelZNat_odd_half_of_seven_add ⟨m, hm⟩]
    ring

/-- Even-index boundary identity for `wheelZNat`. -/
theorem two_mul_sum_wheelZNat_even_sub {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    2 * ∑ l ∈ (Finset.Icc 2 (n - 3)).filter Even, wheelZNat n l -
        wheelZNat n 1 - wheelZNat n (n - 2) =
      ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  have hpart : (Finset.Icc 0 (n - 2)).filter Even =
      insert 0 ((Finset.Icc 2 (n - 3)).filter Even) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    obtain ⟨t, ht⟩ := hn_odd
    constructor
    · rintro ⟨⟨_, hx2⟩, hev⟩
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · refine Or.inr ⟨⟨?_, ?_⟩, hev⟩
        · by_contra hlt; have : x = 1 := by omega
          subst this; exact (by decide : ¬ Even 1) hev
        · by_contra hlt; have : x = n - 2 := by omega
          subst this; exact (Nat.not_even_iff_odd.mpr ⟨t - 1, by omega⟩) hev
    · rintro (rfl | ⟨⟨_, _⟩, hev⟩)
      · exact ⟨⟨by omega, by omega⟩, ⟨0, rfl⟩⟩
      · exact ⟨⟨by omega, by omega⟩, hev⟩
  have hnot0 : 0 ∉ (Finset.Icc 2 (n - 3)).filter Even := by
    simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  have hsum_eq : ∑ l ∈ (Finset.Icc 2 (n - 3)).filter Even, wheelZNat n l =
      ((n : ℝ) - 1) / 2 - wheelZNat n 0 := by
    have hs := sum_wheelZNat_even hn_odd hn5
    rw [hpart, Finset.sum_insert hnot0] at hs
    linarith
  have hnm2 : wheelZNat n (n - 2) = wheelZNat n 1 := by
    rw [show n - 2 = n - 1 - 1 by omega]
    exact wheelZNat_symm (by omega)
  have hz1 : wheelZNat n 1 =
      ((n : ℝ) ^ 3 - 9 * (n : ℝ) ^ 2 + 23 * n - 27) / 12 := by
    rw [wheelZNat_eq_odd_poly hn_odd hn5 (by omega) (by decide : Odd 1)]
    push_cast; ring
  rw [hsum_eq, hnm2, wheelZNat_zero, hz1]
  ring

/-- Local recurrence identity `2 z(k) + z(k - 1) + z(k + 1) = 2 (n - 1)` for even
`2 ≤ k ≤ n - 3`. -/
theorem two_mul_wheelZNat_add_neighbors_even {n k : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n)
    (hk2 : 2 ≤ k) (hk3 : k ≤ n - 3) (hke : Even k) :
    2 * wheelZNat n k + wheelZNat n (k - 1) + wheelZNat n (k + 1) = 2 * ((n : ℝ) - 1) := by
  obtain ⟨r, hr⟩ := hke
  have hk_odd_sub : Odd (k - 1) := ⟨r - 1, by omega⟩
  have hk_odd_add : Odd (k + 1) := ⟨r, by omega⟩
  rw [wheelZNat_eq_even_poly hn_odd hn5 (by omega) ⟨r, hr⟩,
    wheelZNat_eq_odd_poly hn_odd hn5 (by omega) hk_odd_sub,
    wheelZNat_eq_odd_poly hn_odd hn5 (by omega) hk_odd_add,
    Nat.cast_sub (by omega), Nat.cast_add]
  push_cast; ring

/-- Sum-exclusion identity at even `2 ≤ k ≤ n - 3` for `wheelZNat`. -/
theorem two_mul_sum_wheelZNat_even_ne_sub {n k : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n)
    (hk2 : 2 ≤ k) (hk3 : k ≤ n - 3) (hke : Even k) :
    2 * ∑ l ∈ (Finset.Icc 0 (n - 2)).filter (fun l ↦ Even l ∧ l ≠ k), wheelZNat n l -
        wheelZNat n (k - 1) - wheelZNat n (k + 1) =
      -((n : ℝ) - 1) := by
  have hmem : k ∈ (Finset.Icc 0 (n - 2)).filter Even := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hke⟩
  have herase :
      (Finset.Icc 0 (n - 2)).filter (fun l ↦ Even l ∧ l ≠ k) =
        ((Finset.Icc 0 (n - 2)).filter Even).erase k := by
    ext l; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase]; tauto
  rw [herase]
  have hadd := Finset.add_sum_erase ((Finset.Icc 0 (n - 2)).filter Even) (wheelZNat n) hmem
  have htot := sum_wheelZNat_even hn_odd hn5
  have hrec := two_mul_wheelZNat_add_neighbors_even hn_odd hn5 hk2 hk3 hke
  linarith

/-- Local recurrence identity `2 z(k) + z(k - 1) + z(k + 1) = 0` for odd `1 ≤ k ≤ n - 3`. -/
theorem two_mul_wheelZNat_add_neighbors_odd {n k : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n)
    (hk1 : 1 ≤ k) (hk3 : k ≤ n - 3) (hko : Odd k) :
    2 * wheelZNat n k + wheelZNat n (k - 1) + wheelZNat n (k + 1) = 0 := by
  obtain ⟨r, hr⟩ := hko
  have hk_ev_sub : Even (k - 1) := ⟨r, by omega⟩
  have hk_ev_add : Even (k + 1) := ⟨r + 1, by omega⟩
  rw [wheelZNat_eq_odd_poly hn_odd hn5 (by omega) ⟨r, hr⟩,
    wheelZNat_eq_even_poly hn_odd hn5 (by omega) hk_ev_sub,
    wheelZNat_eq_even_poly hn_odd hn5 (by omega) hk_ev_add,
    Nat.cast_sub (by omega), Nat.cast_add]
  push_cast; ring

/-- Sum-exclusion identity at odd `1 ≤ k ≤ n - 3` for `wheelZNat`. -/
theorem two_mul_sum_wheelZNat_odd_ne_sub {n k : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n)
    (hk1 : 1 ≤ k) (hk3 : k ≤ n - 3) (hko : Odd k) :
    2 * ∑ l ∈ (Finset.Icc 0 (n - 2)).filter (fun l ↦ Odd l ∧ l ≠ k), wheelZNat n l -
        wheelZNat n (k - 1) - wheelZNat n (k + 1) =
      -((n : ℝ) - 1) := by
  have hmem : k ∈ (Finset.Icc 0 (n - 2)).filter Odd := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hko⟩
  have herase :
      (Finset.Icc 0 (n - 2)).filter (fun l ↦ Odd l ∧ l ≠ k) =
        ((Finset.Icc 0 (n - 2)).filter Odd).erase k := by
    ext l; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase]; tauto
  rw [herase]
  have hadd := Finset.add_sum_erase ((Finset.Icc 0 (n - 2)).filter Odd) (wheelZNat n) hmem
  have htot := sum_wheelZNat_odd hn_odd hn5
  have hrec := two_mul_wheelZNat_add_neighbors_odd hn_odd hn5 hk1 hk3 hko
  linarith

/-- Odd-index boundary identity for `wheelZNat`. -/
theorem two_mul_sum_wheelZNat_odd_sub {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    2 * ∑ l ∈ (Finset.Icc 1 (n - 4)).filter Odd, wheelZNat n l -
        wheelZNat n 0 - wheelZNat n (n - 3) =
      -((n : ℝ) - 1) := by
  have hpart : (Finset.Icc 0 (n - 2)).filter Odd =
      insert (n - 2) ((Finset.Icc 1 (n - 4)).filter Odd) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    obtain ⟨t, ht⟩ := hn_odd
    constructor
    · rintro ⟨⟨_, hx2⟩, hodd⟩
      by_cases hxnm2 : x = n - 2
      · exact Or.inl hxnm2
      · refine Or.inr ⟨⟨?_, ?_⟩, hodd⟩
        · by_contra hlt; have : x = 0 := by omega
          subst this; exact (by decide : ¬ Odd 0) hodd
        · by_contra hlt; have : x = n - 3 := by omega
          subst this; exact (Nat.not_odd_iff_even.mpr ⟨t - 1, by omega⟩) hodd
    · rintro (rfl | ⟨⟨_, _⟩, hodd⟩)
      · exact ⟨⟨by omega, by omega⟩, ⟨t - 1, by omega⟩⟩
      · exact ⟨⟨by omega, by omega⟩, hodd⟩
  have hnot : n - 2 ∉ (Finset.Icc 1 (n - 4)).filter Odd := by
    simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  have hsum_eq : ∑ l ∈ (Finset.Icc 1 (n - 4)).filter Odd, wheelZNat n l =
      -((n : ℝ) - 1) / 2 - wheelZNat n (n - 2) := by
    have hs := sum_wheelZNat_odd hn_odd hn5
    rw [hpart, Finset.sum_insert hnot] at hs
    linarith
  have hnm2 : wheelZNat n (n - 2) = wheelZNat n 1 := by
    rw [show n - 2 = n - 1 - 1 by omega]; exact wheelZNat_symm (by omega)
  have hnm3 : wheelZNat n (n - 3) = wheelZNat n 2 := by
    rw [show n - 3 = n - 1 - 2 by omega]; exact wheelZNat_symm (by omega)
  have h1 := two_mul_wheelZNat_add_neighbors_odd hn_odd hn5 le_rfl (by omega) ⟨0, rfl⟩
  rw [hsum_eq, hnm2, hnm3]
  norm_num at h1
  linarith

/-! ### Row-circulant matrix identities (`L MPI dmwgo z2`) -/

/-- Sum of all entries of `wheelZ n` equals `0` for odd `n ≥ 5`. -/
theorem sum_wheelZ_eq_zero {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    ∑ k : Fin (n - 1), wheelZ n k = 0 := by
  have hfin : ∑ k : Fin (n - 1), wheelZ n k =
      ∑ l ∈ Finset.Icc 0 (n - 2), wheelZNat n l := by
    refine Finset.sum_bij (fun k _ ↦ k.val) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro k _; simp only [Finset.mem_Icc]; exact ⟨Nat.zero_le _, by omega⟩
    · intro a _ b _ hab; exact Fin.ext hab
    · intro l hl; simp only [Finset.mem_Icc] at hl; exact ⟨⟨l, by omega⟩, Finset.mem_univ _, rfl⟩
  rw [hfin]
  have hnot : (Finset.Icc 0 (n - 2)).filter (fun l ↦ ¬ Even l) =
      (Finset.Icc 0 (n - 2)).filter Odd := by
    ext l; simp [Nat.not_even_iff_odd]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 0 (n - 2)) Even, hnot,
    sum_wheelZNat_even hn_odd hn5, sum_wheelZNat_odd hn_odd hn5]
  ring

/-- Left multiplication of `rowCirculant (wheelZ n)` by the all-ones vector is zero. -/
theorem vecMul_rowCirculant_wheelZ {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    (fun _ : Fin (n - 1) ↦ (1 : ℝ)) ᵥ* Matrix.rowCirculant (wheelZ n) = 0 := by
  have : NeZero (n - 1) := ⟨by omega⟩
  ext j
  simp only [Matrix.vecMul, dotProduct, Matrix.rowCirculant_apply, one_mul, Pi.zero_apply]
  have heq : ∑ i : Fin (n - 1), wheelZ n (j - i) = ∑ k : Fin (n - 1), wheelZ n k :=
    Fintype.sum_equiv (Equiv.subLeft j) _ _ fun _ ↦ rfl
  rw [heq]
  exact sum_wheelZ_eq_zero hn_odd hn5

/-- Right multiplication of `rowCirculant (wheelZ n)` by the all-ones vector is zero. -/
theorem rowCirculant_wheelZ_mulVec {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    Matrix.rowCirculant (wheelZ n) *ᵥ (fun _ : Fin (n - 1) ↦ (1 : ℝ)) = 0 := by
  have : NeZero (n - 1) := ⟨by omega⟩
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.rowCirculant_apply, mul_one, Pi.zero_apply]
  have heq : ∑ j : Fin (n - 1), wheelZ n (j - i) = ∑ k : Fin (n - 1), wheelZ n k :=
    Fintype.sum_equiv (Equiv.subRight i) _ _ fun _ ↦ rfl
  rw [heq]
  exact sum_wheelZ_eq_zero hn_odd hn5

/-- Entrywise formula for `wheelU n + wheelAlt n` for odd `n ≥ 5`. -/
theorem wheelU_add_wheelAlt_apply {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) (k : Fin (n - 1)) :
    (wheelU n + wheelAlt n) k =
      if k.val = 0 then 1
      else if k.val = 1 ∨ k.val = n - 2 then 0
      else if Even k.val then 3
      else 1 := by
  simp only [Pi.add_apply, wheelU_apply, wheelAlt_apply]
  split_ifs with h0 h12 hev
  · simp [h0]
  · rcases h12 with h1 | hnm2
    · rw [h1]; norm_num
    · obtain ⟨t, ht⟩ := hn_odd
      have hodd_nm2 : Odd (n - 2) := ⟨t - 1, by omega⟩
      rw [hnm2, hodd_nm2.neg_one_pow]; norm_num
  · rw [hev.neg_one_pow]; norm_num
  · rw [(Nat.not_even_iff_odd.mp hev).neg_one_pow]; norm_num

/-- At `n = 5`, `wheelU 5 + wheelAlt 5` equals `![1, 0, 3, 0]`. -/
theorem wheelU_add_wheelAlt_five :
    wheelU 5 + wheelAlt 5 = ![1, 0, 3, 0] := by
  ext i
  fin_cases i <;> simp [wheelU_apply, wheelAlt_apply] <;> norm_num

private lemma wheelU_add_wheelAlt_decomp {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n)
    (r : Fin (n - 1)) :
    (wheelU n + wheelAlt n) r =
      1 + (if Even r.val ∧ r.val ≠ 0 then (2 : ℝ) else 0) -
        (if r.val = 1 then (1 : ℝ) else 0) -
        (if r.val = n - 2 then (1 : ℝ) else 0) := by
  rw [wheelU_add_wheelAlt_apply hn_odd hn5 r]
  obtain ⟨t, ht⟩ := hn_odd
  have hodd_nm2 : Odd (n - 2) := ⟨t - 1, by omega⟩
  have hnm2_ne0 : n - 2 ≠ 0 := by omega
  have hnm2_ne1 : n - 2 ≠ 1 := by omega
  by_cases h0 : r.val = 0
  · simp [h0, hnm2_ne0.symm]
  · by_cases h1 : r.val = 1
    · simp [h1, hnm2_ne1.symm, (by decide : ¬ Even (1 : ℕ))]
    · by_cases hnm2 : r.val = n - 2
      · have hnot : ¬ Even (n - 2) := Nat.not_even_iff_odd.mpr hodd_nm2
        simp [hnm2, hnm2_ne0, hnm2_ne1, hnot]
      · by_cases hev : Even r.val
        · simp [h0, h1, hnm2, hev]; norm_num
        · simp [h0, h1, hnm2, hev]

private lemma fin_even_sub_iff {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) (a b : Fin (n - 1)) :
    Even (a - b).val ↔ (Even a.val ↔ Even b.val) := by
  rw [Fin.val_sub]
  rcases le_or_gt b.val a.val with hba | hab
  · have hsub : (n - 1 - b.val + a.val) % (n - 1) = a.val - b.val := by
      rw [show n - 1 - b.val + a.val = (n - 1) + (a.val - b.val) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
    rw [hsub]
    constructor
    · rintro ⟨r, hr⟩; exact ⟨fun ⟨s, hs⟩ ↦ ⟨s - r, by omega⟩, fun ⟨s, hs⟩ ↦ ⟨r + s, by omega⟩⟩
    · intro h
      rcases Nat.even_or_odd a.val with ⟨ra, hra⟩ | ⟨ra, hra⟩
      · obtain ⟨rb, hrb⟩ := h.mp ⟨ra, hra⟩; exact ⟨ra - rb, by omega⟩
      · have hnot : ¬ Even b.val := fun hb ↦ (Nat.not_even_iff_odd.mpr ⟨ra, hra⟩) (h.mpr hb)
        obtain ⟨rb, hrb⟩ := Nat.not_even_iff_odd.mp hnot; exact ⟨ra - rb, by omega⟩
  · have hsub : (n - 1 - b.val + a.val) % (n - 1) = n - 1 - (b.val - a.val) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hsub, even_sub_iff_even hn_odd (by omega) (by omega)]
    constructor
    · rintro ⟨r, hr⟩; exact ⟨fun ⟨s, hs⟩ ↦ ⟨r + s, by omega⟩, fun ⟨s, hs⟩ ↦ ⟨s - r, by omega⟩⟩
    · intro h
      rcases Nat.even_or_odd b.val with ⟨rb, hrb⟩ | ⟨rb, hrb⟩
      · obtain ⟨ra, hra⟩ := h.mpr ⟨rb, hrb⟩; exact ⟨rb - ra, by omega⟩
      · have hnot : ¬ Even a.val := fun ha ↦ (Nat.not_even_iff_odd.mpr ⟨rb, hrb⟩) (h.mp ha)
        obtain ⟨ra, hra⟩ := Nat.not_even_iff_odd.mp hnot; exact ⟨rb - ra, by omega⟩

private lemma conv_wheelUV_wheelZ {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) (k : Fin (n - 1)) :
    ∑ r : Fin (n - 1), (wheelU n + wheelAlt n) r * wheelZ n (k - r) =
      if k.val = 0 then ((n : ℝ) - 1) * ((n : ℝ) - 2) else -((n : ℝ) - 1) := by
  have : NeZero (n - 1) := ⟨by omega⟩
  have hdecomp :
      ∑ r : Fin (n - 1), (wheelU n + wheelAlt n) r * wheelZ n (k - r) =
        ∑ r : Fin (n - 1), wheelZ n (k - r) +
          2 * ∑ r ∈ Finset.univ.filter (fun r : Fin (n - 1) ↦ Even r.val ∧ r.val ≠ 0),
            wheelZ n (k - r) -
          wheelZ n (k - ⟨1, by omega⟩) -
          wheelZ n (k - ⟨n - 2, by omega⟩) := by
    have hpt : ∀ r : Fin (n - 1),
        (wheelU n + wheelAlt n) r * wheelZ n (k - r) =
          wheelZ n (k - r) +
            (if Even r.val ∧ r.val ≠ 0 then 2 * wheelZ n (k - r) else 0) -
            (if r = ⟨1, by omega⟩ then wheelZ n (k - ⟨1, by omega⟩) else 0) -
            (if r = ⟨n - 2, by omega⟩ then wheelZ n (k - ⟨n - 2, by omega⟩) else 0) := by
      intro r
      rw [wheelU_add_wheelAlt_decomp hn_odd hn5 r]
      simp only [sub_mul, add_mul, one_mul, ite_mul, zero_mul]
      have h1 : (if r.val = 1 then wheelZ n (k - r) else 0) =
          if r = ⟨1, by omega⟩ then wheelZ n (k - ⟨1, by omega⟩) else 0 := by
        by_cases hb : r = ⟨1, by omega⟩
        · subst hb; simp
        · have hb' : r.val ≠ 1 := fun h ↦ hb (Fin.ext h)
          simp [hb, hb']
      have h2 : (if r.val = n - 2 then wheelZ n (k - r) else 0) =
          if r = ⟨n - 2, by omega⟩ then wheelZ n (k - ⟨n - 2, by omega⟩) else 0 := by
        by_cases hc : r = ⟨n - 2, by omega⟩
        · subst hc; simp
        · have hc' : r.val ≠ n - 2 := fun h ↦ hc (Fin.ext h)
          simp [hc, hc']
      rw [h1, h2]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_filter,
      ← Finset.mul_sum]
  rw [hdecomp]
  have hsum1 : ∑ r : Fin (n - 1), wheelZ n (k - r) = 0 := by
    have heq : ∑ r : Fin (n - 1), wheelZ n (k - r) = ∑ t : Fin (n - 1), wheelZ n t :=
      Fintype.sum_equiv (Equiv.subLeft k) _ _ fun _ ↦ rfl
    rw [heq]; exact sum_wheelZ_eq_zero hn_odd hn5
  rw [hsum1, zero_add]
  have heq_sub : ∀ (p : ℕ → Prop) [DecidablePred p],
      (∀ l : Fin (n - 1), p l.val ↔ Even (k - l).val) →
      ∑ r ∈ Finset.univ.filter (fun r : Fin (n - 1) ↦ Even r.val ∧ r.val ≠ 0), wheelZ n (k - r) =
        ∑ l ∈ (Finset.Icc 0 (n - 2)).filter (fun l ↦ p l ∧ l ≠ k.val), wheelZNat n l := by
    intro p _ hp
    have hbij :
        ∑ r ∈ Finset.univ.filter (fun r : Fin (n - 1) ↦ Even r.val ∧ r.val ≠ 0),
          wheelZ n (k - r) =
          ∑ l ∈ Finset.univ.filter (fun l : Fin (n - 1) ↦ p l.val ∧ l ≠ k), wheelZ n l := by
      refine Finset.sum_bij (fun r _ ↦ k - r) ?_ ?_ ?_ fun _ _ ↦ rfl
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        have hkl : k - (k - r) = r := by abel
        refine ⟨(hp (k - r)).mpr ?_, fun h ↦ hr.2 ?_⟩
        · rw [hkl]; exact hr.1
        · have : r = k - (k - r) := by abel
          rw [this, h, sub_self]; rfl
      · intro a _ b _ hab
        have h1 : k - (k - a) = a := by abel
        have h2 : k - (k - b) = b := by abel
        rw [← h1, ← h2, hab]
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        refine ⟨k - l, ?_, by abel⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(hp l).mp hl.1, fun h ↦ hl.2 (sub_eq_zero.mp (Fin.ext h)).symm⟩
    rw [hbij]
    refine Finset.sum_bij (fun l _ ↦ l.val) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hl ⊢
      exact ⟨⟨Nat.zero_le _, by omega⟩, hl.1, fun heq ↦ hl.2 (Fin.ext heq)⟩
    · intro a _ b _ hab; exact Fin.ext hab
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_Icc] at hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨l, by omega⟩, ⟨hl.2.1, fun h ↦ hl.2.2 (congrArg Fin.val h)⟩, rfl⟩
  have hneg_nm2 : -(⟨n - 2, by omega⟩ : Fin (n - 1)) = ⟨1, by omega⟩ := by
    apply Fin.ext
    rw [Fin.val_neg]
    have hne : (⟨n - 2, by omega⟩ : Fin (n - 1)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp only [hne, ↓reduceIte]
    change (n - 1) - (n - 2) = 1
    omega
  have hval_sub_one : ∀ hk1 : 1 ≤ k.val,
      (k - ⟨1, by omega⟩ : Fin (n - 1)).val = k.val - 1 := by
    intro hk1
    rw [Fin.val_sub, show (⟨1, by omega⟩ : Fin (n - 1)).val = 1 from rfl,
      show n - 1 - 1 + k.val = (n - 1) + (k.val - 1) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  have hval_sub_nm2 : ∀ hk3 : k.val ≤ n - 3,
      (k - ⟨n - 2, by omega⟩ : Fin (n - 1)).val = k.val + 1 := by
    intro hk3
    rw [sub_eq_add_neg, hneg_nm2, Fin.val_add,
      show (⟨1, by omega⟩ : Fin (n - 1)).val = 1 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  by_cases hk0 : k.val = 0
  · have hkz : k = 0 := Fin.ext hk0
    subst hkz
    simp only [Fin.val_zero, ↓reduceIte]
    have hfilt_eq :
        (Finset.Icc 0 (n - 2)).filter (fun l ↦ Even l ∧ l ≠ (0 : Fin (n - 1)).val) =
          (Finset.Icc 2 (n - 3)).filter Even := by
      apply Finset.ext
      intro l
      simp only [Finset.mem_filter, Finset.mem_Icc]
      rw [Fin.val_zero]
      obtain ⟨t, ht⟩ := hn_odd
      constructor
      · rintro ⟨⟨_, hl2⟩, hev, hne0⟩
        refine ⟨⟨?_, ?_⟩, hev⟩
        · by_contra hlt; have : l = 1 := by omega
          subst this; exact (by decide : ¬ Even 1) hev
        · by_contra hlt; have : l = n - 2 := by omega
          subst this; exact (Nat.not_even_iff_odd.mpr ⟨t - 1, by omega⟩) hev
      · rintro ⟨⟨_, _⟩, hev⟩; exact ⟨⟨by omega, by omega⟩, hev, by omega⟩
    have hev0 : Even (0 : Fin (n - 1)).val := ⟨0, rfl⟩
    have hsum_even0 :
        ∑ r ∈ Finset.univ.filter (fun r : Fin (n - 1) ↦ Even r.val ∧ r.val ≠ 0),
          wheelZ n (0 - r) =
          ∑ l ∈ (Finset.Icc 2 (n - 3)).filter Even, wheelZNat n l := by
      rw [heq_sub Even fun l ↦ by simp only [fin_even_sub_iff hn_odd hn5 0 l, hev0, true_iff],
        hfilt_eq]
    have hsub1 : wheelZ n (0 - ⟨1, by omega⟩) = wheelZNat n (n - 2) := by
      rw [wheelZ_apply, zero_sub, Fin.val_neg]
      have hne : (⟨1, by omega⟩ : Fin (n - 1)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this
      simp only [hne, ↓reduceIte]
      change wheelZNat n (n - 1 - 1) = wheelZNat n (n - 2)
      rw [show n - 1 - 1 = n - 2 by omega]
    have hsub2 : wheelZ n (0 - ⟨n - 2, by omega⟩) = wheelZNat n 1 := by
      rw [zero_sub, hneg_nm2]; rfl
    rw [hsum_even0, hsub1, hsub2]
    linarith [two_mul_sum_wheelZNat_even_sub hn_odd hn5]
  · simp only [hk0, ↓reduceIte]
    rcases Nat.even_or_odd k.val with hkev | hkodd
    · have hk2 : 2 ≤ k.val := by
        by_contra hlt; have : k.val = 1 := by omega
        rw [this] at hkev; exact (by decide : ¬ Even 1) hkev
      have hk3 : k.val ≤ n - 3 := by
        obtain ⟨t, ht⟩ := hn_odd
        by_contra hlt; have : k.val = n - 2 := by omega
        rw [this] at hkev; exact (Nat.not_even_iff_odd.mpr ⟨t - 1, by omega⟩) hkev
      rw [heq_sub Even fun l ↦ by simp [fin_even_sub_iff hn_odd hn5 k l, hkev]]
      rw [wheelZ_apply, hval_sub_one (by omega), wheelZ_apply, hval_sub_nm2 hk3]
      exact two_mul_sum_wheelZNat_even_ne_sub hn_odd hn5 hk2 hk3 hkev
    · have hsum2 :
          ∑ r ∈ Finset.univ.filter (fun r : Fin (n - 1) ↦ Even r.val ∧ r.val ≠ 0),
            wheelZ n (k - r) =
            ∑ l ∈ (Finset.Icc 0 (n - 2)).filter (fun l ↦ Odd l ∧ l ≠ k.val), wheelZNat n l := by
        refine heq_sub Odd fun l ↦ ?_
        rw [fin_even_sub_iff hn_odd hn5 k l, ← Nat.not_even_iff_odd]
        have := Nat.not_even_iff_odd.mpr hkodd
        tauto
      by_cases hknm2 : k.val = n - 2
      · have hpart :
            (Finset.Icc 0 (n - 2)).filter (fun l ↦ Odd l ∧ l ≠ k.val) =
              (Finset.Icc 1 (n - 4)).filter Odd := by
          ext l; simp only [Finset.mem_filter, Finset.mem_Icc]
          obtain ⟨t, ht⟩ := hn_odd
          constructor
          · rintro ⟨⟨_, hl2⟩, hlodd, hlne⟩
            refine ⟨⟨?_, ?_⟩, hlodd⟩
            · by_contra hlt; have : l = 0 := by omega
              subst this; exact (by decide : ¬ Odd 0) hlodd
            · by_contra hlt; have : l = n - 3 := by omega
              subst this; exact (Nat.not_odd_iff_even.mpr ⟨t - 1, by omega⟩) hlodd
          · rintro ⟨⟨_, _⟩, hlodd⟩; exact ⟨⟨by omega, by omega⟩, hlodd, by omega⟩
        have hsub1 : wheelZ n (k - ⟨1, by omega⟩) = wheelZNat n (n - 3) := by
          rw [wheelZ_apply, hval_sub_one (by omega), hknm2, show n - 2 - 1 = n - 3 by omega]
        have hsub2 : wheelZ n (k - ⟨n - 2, by omega⟩) = wheelZNat n 0 := by
          have hk_eq : k - ⟨n - 2, by omega⟩ = 0 := sub_eq_zero.mpr (Fin.ext hknm2)
          rw [hk_eq]; rfl
        rw [hsum2, hpart, hsub1, hsub2]
        linarith [two_mul_sum_wheelZNat_odd_sub hn_odd hn5]
      · have hk3 : k.val ≤ n - 3 := by omega
        rw [hsum2, wheelZ_apply, hval_sub_one (by omega), wheelZ_apply, hval_sub_nm2 hk3]
        exact two_mul_sum_wheelZNat_odd_ne_sub hn_odd hn5 (by omega) hk3 hkodd

/-- Key matrix product identity `circ(u + v) circ(z) = (n - 1)^2 I - (n - 1) e eᵀ` for odd
`n ≥ 5`. -/
theorem rowCirculant_wheelUV_mul_rowCirculant_wheelZ {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    Matrix.rowCirculant (wheelU n + wheelAlt n) * Matrix.rowCirculant (wheelZ n) =
      (((n : ℝ) - 1) ^ 2) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) -
        ((n : ℝ) - 1) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  have : NeZero (n - 1) := ⟨by omega⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, smul_eq_mul, smul_eq_mul]
  have hreidx :
      ∑ l : Fin (n - 1), Matrix.rowCirculant (wheelU n + wheelAlt n) i l *
          Matrix.rowCirculant (wheelZ n) l j =
        ∑ r : Fin (n - 1), (wheelU n + wheelAlt n) r * wheelZ n ((j - i) - r) := by
    refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun l ↦ ?_
    simp only [Equiv.subRight_apply, Matrix.rowCirculant_apply]
    congr 2; abel
  rw [hreidx, conv_wheelUV_wheelZ hn_odd hn5 (j - i)]
  by_cases hij : i = j
  · subst hij; simp only [sub_self, Fin.val_zero, ↓reduceIte, mul_one]; ring
  · have hne : (j - i).val ≠ 0 := fun h ↦ hij (sub_eq_zero.mp (Fin.ext h)).symm
    simp only [hne, ↓reduceIte, hij, mul_zero, zero_sub]; ring

/-- Commuted product identity `circ(z) circ(u + v) = (n - 1)^2 I - (n - 1) e eᵀ` for odd
`n ≥ 5`. -/
theorem rowCirculant_wheelZ_mul_rowCirculant_wheelUV {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    Matrix.rowCirculant (wheelZ n) * Matrix.rowCirculant (wheelU n + wheelAlt n) =
      (((n : ℝ) - 1) ^ 2) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) -
        ((n : ℝ) - 1) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  rw [Matrix.rowCirculant_mul_comm]
  exact rowCirculant_wheelUV_mul_rowCirculant_wheelZ hn_odd hn5

end Papers.arxiv_2112_10856
