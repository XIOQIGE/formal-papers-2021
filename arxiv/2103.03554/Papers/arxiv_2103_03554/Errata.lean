module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shirali Kadyrov, Nurdaulet Shynarbek,
   Alibek Orynbassar, "On the solutions of second order difference equations with variable
   coefficients", arXiv:2103.03554v2, https://arxiv.org/abs/2103.03554. Original paper
   copyright (c) 2021-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Complex.Basic

import Mathlib.Tactic.NormNum

/-!
# Counterexamples for Literal Statement Discrepancies and Non-Vacuity Witnesses

Standard-Lean-axioms counterexamples showing that two literal statements in S. Kadyrov,
N. Shynarbek, and A. Orynbassar, *On the solutions of second order difference equations with
variable coefficients* (`arXiv:2103.03554v2`, 2024-02-01,
`interacttfssample.tex`) fail under all standing and local
hypotheses due to index/equation typos (both repaired and proved in `ShiftFactorization.lean`),
together with a joint non-vacuity witness for the paper's standing factorization hypotheses.

## Main declarations

* `Papers.«arxiv-2103.03554».thm_mainh_literal_false`:
  counterexample over `ℂ` to the literal statement of Theorem 1.2 (`\label{thm:mainh}`,
  `interacttfssample.tex:91-100`, line 98) with product factor `c i` instead of `c j`.
* `Papers.«arxiv-2103.03554».cor_main_literal_false`:
  counterexample over `ℂ` to the literal statement of Corollary 1.3 (`\label{cor:main}`,
  `interacttfssample.tex:106-112`, line 107) referring to the nonhomogeneous equation
  `\eqref{eq:main}` instead of the homogeneous equation `\eqref{eq:mainh}`.
* `Papers.«arxiv-2103.03554».standing_hypotheses_nonvacuous`:
  intended-domain non-vacuity theorem showing that non-constant complex sequences `a, b, c, d, f`
  with `a_n ≠ 0`, `c_n ≠ 0`, `d_n ≠ 0`, `y_{-1} ≠ 0`, `d_1 = y_0 / y_{-1}`, and a solution `y` to
  `\eqref{eq:main}` jointly exist.

## Source correspondence

From `interacttfssample.tex` (`arXiv:2103.03554v2`, 2024-02-01):

* Theorem 1.2 (`\label{thm:mainh}`, `interacttfssample.tex:91-100`, line 98):
  `thm_mainh_literal_false`.
* Corollary 1.3 (`\label{cor:main}`, `interacttfssample.tex:106-112`, line 107):
  `cor_main_literal_false`.

## Source notes

See `Papers/arxiv-2103.03554/README.md` (`#formalization-notes`) for full details on each
discrepancy and its repair.
-/

public section

namespace Papers.arxiv_2103_03554

open Finset

private def witA (n : ℕ) : ℂ := -(n : ℂ)

private def witB (n : ℕ) : ℂ := (n : ℂ) + 1

private def witC (n : ℕ) : ℂ := (n : ℂ)

private def witD (_ : ℕ) : ℂ := 1

private def witF : ℕ → ℂ
  | 1 => 1
  | 2 => -2
  | _ => 0

private lemma witA_ne_zero {n : ℕ} (hn : 1 ≤ n) : witA n ≠ 0 := by
  have hpos : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simpa [witA] using hpos

private lemma wit_cd_add (n : ℕ) : witC n + witD (n + 1) = witB n := rfl

private lemma wit_cd_mul (n : ℕ) : witC n * witD n = -witA n := by
  dsimp only [witA, witC, witD]
  ring

private def witHomogNat : ℕ → ℂ
  | 0 => 1
  | 1 => 2
  | k + 2 => witB (k + 2) * witHomogNat (k + 1) + witA (k + 2) * witHomogNat k

private def witHomogSol : ℤ → ℂ
  | Int.ofNat n => witHomogNat n
  | Int.negSucc _ => 0

private lemma witHomogSol_eq (n : ℕ) (hn : 1 ≤ n) :
    witHomogSol (n : ℤ) - witB n * witHomogSol ((n : ℤ) - 1) -
      witA n * witHomogSol ((n : ℤ) - 2) = 0 := by
  rcases n with _ | _ | k
  · omega
  · have h0 : ((1 : ℕ) : ℤ) - 1 = Int.ofNat 0 := rfl
    have hm1 : ((1 : ℕ) : ℤ) - 2 = Int.negSucc 0 := rfl
    rw [h0, hm1]
    norm_num [witHomogSol, witHomogNat, witA, witB]
  · have h1 : ((k + 2 : ℕ) : ℤ) - 1 = Int.ofNat (k + 1) := by
      rw [Int.ofNat_eq_natCast]
      omega
    have h2 : ((k + 2 : ℕ) : ℤ) - 2 = Int.ofNat k := by
      rw [Int.ofNat_eq_natCast]
      omega
    rw [h1, h2]
    change witHomogNat (k + 2) - witB (k + 2) * witHomogNat (k + 1) -
        witA (k + 2) * witHomogNat k = 0
    rw [witHomogNat]
    ring

private def witInhomogSol : ℤ → ℂ
  | Int.ofNat 0 => 1
  | Int.ofNat (_ + 1) => 2
  | Int.negSucc 0 => 1
  | Int.negSucc (_ + 1) => 0

private lemma witInhomogSol_eq (n : ℕ) (hn : 1 ≤ n) :
    witInhomogSol (n : ℤ) - witB n * witInhomogSol ((n : ℤ) - 1) -
      witA n * witInhomogSol ((n : ℤ) - 2) = witF n := by
  rcases n with _ | _ | _ | m
  · omega
  · have h0 : ((1 : ℕ) : ℤ) - 1 = Int.ofNat 0 := rfl
    have hm1 : ((1 : ℕ) : ℤ) - 2 = Int.negSucc 0 := rfl
    rw [h0, hm1]
    norm_num [witA, witB, witF, witInhomogSol]
  · have h1 : ((2 : ℕ) : ℤ) - 1 = Int.ofNat 1 := rfl
    have h0 : ((2 : ℕ) : ℤ) - 2 = Int.ofNat 0 := rfl
    rw [h1, h0]
    norm_num [witA, witB, witF, witInhomogSol]
  · have h1 : ((m + 3 : ℕ) : ℤ) - 1 = Int.ofNat (m + 2) := by
      rw [Int.ofNat_eq_natCast]
      omega
    have h2 : ((m + 3 : ℕ) : ℤ) - 2 = Int.ofNat (m + 1) := by
      rw [Int.ofNat_eq_natCast]
      omega
    rw [h1, h2]
    simp only [witInhomogSol, witA, witB, witF]
    push_cast
    ring

/-- Counterexample over `ℂ` to the literal statement of Theorem 1.2 (`\label{thm:mainh}`,
`interacttfssample.tex:91-100`, line 98): even when `a_n ≠ 0`, `c_n + d_{n+1} = b_n`,
`c_n d_n = -a_n`, and `y` solves the homogeneous equation `y_n - b_n y_{n-1} - a_n y_{n-2} = 0` for
all `n ≥ 1`, the literal formula with `∏_{j=1}^{i-1} c_i` fails (at `n = 2`, giving `12 ≠ 4`). -/
theorem thm_mainh_literal_false :
    ∃ (a b c d : ℕ → ℂ) (y : ℤ → ℂ),
      (∀ n : ℕ, 1 ≤ n → a n ≠ 0) ∧
      (∀ n : ℕ, 1 ≤ n → c n + d (n + 1) = b n) ∧
      (∀ n : ℕ, 1 ≤ n → c n * d n = -a n) ∧
      (∀ n : ℕ, 1 ≤ n → y (n : ℤ) - b n * y ((n : ℤ) - 1) - a n * y ((n : ℤ) - 2) = 0) ∧
      ∃ n : ℕ, 1 ≤ n ∧
        y (n : ℤ) ≠
          (y 0 - d 1 * y (-1)) *
            ∑ i ∈ Finset.Icc 1 (n + 1),
              (∏ _j ∈ Finset.Icc 1 (i - 1), c i) * (∏ j ∈ Finset.Icc (i + 1) (n + 1), d j) +
            y (-1) * ∏ j ∈ Finset.Icc 1 (n + 1), d j := by
  refine ⟨witA, witB, witC, witD, witHomogSol, fun _ hn ↦ witA_ne_zero hn,
    fun n _ ↦ wit_cd_add n, fun n _ ↦ wit_cd_mul n, witHomogSol_eq, 2, by omega, ?_⟩
  have hy2 : witHomogSol ((2 : ℕ) : ℤ) = 4 := by
    change witHomogNat 2 = 4
    norm_num [witHomogNat, witA, witB]
  have hrhs :
      (witHomogSol 0 - witD 1 * witHomogSol (-1)) *
          ∑ i ∈ Finset.Icc 1 (2 + 1),
            (∏ _j ∈ Finset.Icc 1 (i - 1), witC i) *
              (∏ j ∈ Finset.Icc (i + 1) (2 + 1), witD j) +
        witHomogSol (-1) * ∏ j ∈ Finset.Icc 1 (2 + 1), witD j = 12 := by
    have h0 : witHomogSol 0 = 1 := rfl
    have hm1 : witHomogSol (-1) = 0 := by rw [show (-1 : ℤ) = Int.negSucc 0 from rfl]; rfl
    rw [h0, hm1]
    have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
    simp only [witD, witC, mul_one, mul_zero, add_zero, sub_zero, Finset.prod_const_one,
      show (2 : ℕ) + 1 = 3 by rfl, hIcc]
    norm_num [Finset.sum_insert, Finset.sum_singleton]
  rw [hy2, hrhs]
  norm_num

/-- Counterexample over `ℂ` to the literal statement of Corollary 1.3 (`\label{cor:main}`,
`interacttfssample.tex:106-112`, line 107): when the forcing term `f` in `\eqref{eq:main}` is
nonzero (`f_1 = 1`), the product formula `y_n = y_{-1} ∏_{j=1}^{n+1} d_j` with `d_1 = y_0 / y_{-1}`
fails to satisfy `\eqref{eq:main}` (and differs from the unique solution of `\eqref{eq:main}`). -/
theorem cor_main_literal_false :
    ∃ (a b f c d : ℕ → ℂ) (yNeg1 y0 : ℂ),
      (∀ n : ℕ, 1 ≤ n → a n ≠ 0) ∧
      (∀ n : ℕ, 1 ≤ n → c n + d (n + 1) = b n) ∧
      (∀ n : ℕ, 1 ≤ n → c n * d n = -a n) ∧
      yNeg1 ≠ 0 ∧
      d 1 = y0 / yNeg1 ∧
      (let yProd : ℤ → ℂ := fun k ↦ match k with
        | Int.ofNat n => yNeg1 * ∏ j ∈ Finset.Icc 1 (n + 1), d j
        | Int.negSucc 0 => yNeg1
        | Int.negSucc (_ + 1) => 0
      ¬ (∀ n : ℕ, 1 ≤ n →
          yProd (n : ℤ) - b n * yProd ((n : ℤ) - 1) - a n * yProd ((n : ℤ) - 2) = f n)) ∧
      ∃ ySol : ℤ → ℂ,
        ySol (-1) = yNeg1 ∧ ySol 0 = y0 ∧
        (∀ n : ℕ, 1 ≤ n →
          ySol (n : ℤ) - b n * ySol ((n : ℤ) - 1) - a n * ySol ((n : ℤ) - 2) = f n) ∧
        ySol (1 : ℤ) ≠ yNeg1 * ∏ j ∈ Finset.Icc 1 (1 + 1), d j := by
  refine ⟨witA, witB, witF, witC, witD, 1, 1, fun _ hn ↦ witA_ne_zero hn,
    fun n _ ↦ wit_cd_add n, fun n _ ↦ wit_cd_mul n, one_ne_zero, by norm_num [witD], ?_,
    witInhomogSol, by rw [show (-1 : ℤ) = Int.negSucc 0 from rfl]; rfl, rfl, witInhomogSol_eq,
    by norm_num [witInhomogSol, witD]⟩
  intro yProd hsol
  have h1 := hsol 1 le_rfl
  have h0 : ((1 : ℕ) : ℤ) - 1 = Int.ofNat 0 := rfl
  have hm1 : ((1 : ℕ) : ℤ) - 2 = Int.negSucc 0 := rfl
  rw [h0, hm1] at h1
  simp only [yProd, witA, witB, witF, witD, mul_one, Finset.prod_const_one, Nat.cast_one] at h1
  norm_num at h1

/-- Joint intended-domain non-vacuity witness: there exist non-constant complex sequences
`a, b, c, d, f` with `a_n ≠ 0`, `c_n ≠ 0`, `d_n ≠ 0`, initial values `y_{-1} ≠ 0`,
`d_1 = y_0 / y_{-1}`, and a solution `y` to `\eqref{eq:main}` satisfying all hypotheses of
Theorems 1.1–1.2, Corollary 1.3 (homogeneous case), and Lemma 1.4 (`\eqref{eqn:dandc}`)
simultaneously. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (a b f c d : ℕ → ℂ) (y : ℤ → ℂ),
      (∀ n : ℕ, 1 ≤ n → a n ≠ 0 ∧ c n ≠ 0 ∧ d n ≠ 0) ∧
      (∀ n : ℕ, 1 ≤ n → c n + d (n + 1) = b n) ∧
      (∀ n : ℕ, 1 ≤ n → c n * d n = -a n) ∧
      y (-1) ≠ 0 ∧
      d 1 = y 0 / y (-1) ∧
      (∀ n : ℕ, 1 ≤ n → y (n : ℤ) - b n * y ((n : ℤ) - 1) - a n * y ((n : ℤ) - 2) = f n) := by
  refine ⟨witA, witB, witF, witC, witD, witInhomogSol, ?_, fun n _ ↦ wit_cd_add n,
    fun n _ ↦ wit_cd_mul n, ?_, ?_, witInhomogSol_eq⟩
  · intro n hn
    have hpos : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact ⟨witA_ne_zero hn, hpos, one_ne_zero⟩
  · rw [show (-1 : ℤ) = Int.negSucc 0 from rfl]
    norm_num [witInhomogSol]
  · rw [show (-1 : ℤ) = Int.negSucc 0 from rfl]
    norm_num [witD, witInhomogSol]

end Papers.arxiv_2103_03554
