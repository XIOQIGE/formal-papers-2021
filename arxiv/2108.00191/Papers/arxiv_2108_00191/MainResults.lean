module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauseer, "Proof of
   the Bessenrodt--Ono inequality by Induction", arXiv:2108.00191v1,
   https://arxiv.org/abs/2108.00191, DOI: https://doi.org/10.1007/s40993-021-00301-w. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DArcais
public import Papers.arxiv_2108_00191.BessenrodtOno
public import Papers.arxiv_2108_00191.TwoColoredAndTuran
public import Papers.arxiv_2108_00191.DArcaisRecurrence
public import Papers.arxiv_2108_00191.DArcaisShifted
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Polynomized and Colored Bessenrodt--Ono Inequalities and Largest Real Roots

This module completes the formalization of Heim and Neuhauser (*Proof of the Bessenrodt--Ono
inequality by Induction*, `arXiv:2108.00191v1`), establishing the polynomized Bessenrodt--Ono
inequality above `9 / 5` (`1.8`), the largest real root theory and `9 / 5` root bound for the
D'Arcais difference polynomials `P_{a, b}(X)`, the Heim--Neuhauser inequality above `2`, the
Chern--Fu--Tang inequality and exact six-triple exception classification for `k`-colored
partitions, and joint intended-domain non-vacuity and sharpness witnesses under standard Lean
axioms:

- **Polynomized Bessenrodt--Ono inequality on `[9 / 5, ∞)` and `(9 / 5, ∞)`**:
  Strong induction on `a + b` via the Euler--D'Arcais `L + R` recurrence decomposition,
  low-index monotonicity bounds on `[9 / 5, ∞)`, the shifted-polynomial certificate for
  `1 ≤ a, b ≤ 19`, and the `5 a^2 (1 + log (2 a)) < P_{a - 1}(x)` dominance bound for `a ≥ 20`
  yield `0 < (dArcaisBessenrodtOno ℝ a b).eval x` and
  `(dArcais ℝ (a + b)).eval x < (dArcais ℝ a).eval x * (dArcais ℝ b).eval x` whenever `1 ≤ a`,
  `1 ≤ b`, `4 < a + b`, and `9 / 5 ≤ x` (and in particular `9 / 5 < x`).
- **Largest real roots of `dArcaisBessenrodtOno ℝ a b`**:
  Definition and order API for `dArcaisBessenrodtOnoLargestRoot a b`, exact evaluations `3` at
  `(1, 1)` and `2` at `(2, 1), (1, 2), (3, 1), (1, 3)`, and the strict global bound
  `dArcaisBessenrodtOnoLargestRoot a b < 9 / 5` for every other pair `(a, b)` with `1 ≤ a, b`.
- **Polynomized Bessenrodt--Ono inequality above `2` and at `x = 2`**:
  Strict log-superadditivity
  `(dArcais ℝ (a + b)).eval x < (dArcais ℝ a).eval x * (dArcais ℝ b).eval x`
  for `1 ≤ a, b` whenever `(2 < x ∧ 2 < a + b) ∨ (x = 2 ∧ 4 < a + b)`.
- **Chern--Fu--Tang `k`-colored partition inequality**:
  Exact exception finset `bessenrodtOnoColoredExceptions` of six triples
  `{(1, 1, 2), (1, 2, 2), (2, 1, 2), (1, 3, 2), (3, 1, 2), (1, 1, 3)}` and forward and
  biconditional (`iff`) strict log-superadditivity theorems for both
  `Combinatorics.weightedPartitionCount (fun _ ↦ k)` and
  `Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ k) _)`.
- **Joint intended-domain and sharpness witnesses**:
  Concrete witness `exists_heimNeuhauser_main_witness` under standard Lean axioms simultaneously
  certifying ordinary partitions, `k`-colored partitions (admissible and exceptional), D'Arcais
  polynomials on `(2, ∞)` and `(9 / 5, 2)`, boundary sharpness at `x = 2` and `a + b = 4`, and
  largest real root bounds for `dArcaisBessenrodtOnoLargestRoot` and `dArcaisTuranLargestRoot`.

## Main declarations

- `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_pos_of_nine_fifths_le`,
  `Papers.arxiv_2108_00191.eval_dArcais_add_lt_mul_of_nine_fifths_le`,
  `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_pos_of_nine_fifths_lt`,
  `Papers.arxiv_2108_00191.eval_dArcais_add_lt_mul_of_nine_fifths_lt`: positivity and strict
  log-superadditivity of D'Arcais polynomials above `9 / 5` for `4 < a + b`.
- `Papers.arxiv_2108_00191.dArcaisBessenrodtOnoLargestRoot`,
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOnoLargestRoot_def`,
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOnoLargestRoot_comm`,
  `Papers.arxiv_2108_00191.zero_mem_dArcaisBessenrodtOno_zeroSet`,
  `Papers.arxiv_2108_00191.finite_dArcaisBessenrodtOno_zeroSet`,
  `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_largestRoot`,
  `Papers.arxiv_2108_00191.le_dArcaisBessenrodtOnoLargestRoot_of_eval_eq_zero`,
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOnoLargestRoot_nonneg`,
  `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_pos_of_largestRoot_lt`,
  `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_nonneg_of_largestRoot_le`,
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOnoLargestRoot_lt_iff`: largest real root theory for
  `P_{a, b}(X)`.
- `Papers.arxiv_2108_00191.dArcaisBessenrodtOnoLargestRoot_one_one`,
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOnoLargestRoot_two_one`,
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOnoLargestRoot_one_two`,
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOnoLargestRoot_three_one`,
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOnoLargestRoot_one_three`,
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOnoLargestRoot_lt_nine_fifths`,
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOnoLargestRoot_le_three`,
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOnoLargestRoot_le_two`: exact exceptional largest
  roots and global `< 9 / 5`, `≤ 3`, and `≤ 2` bounds.
- `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_pos_of_two_lt`,
  `Papers.arxiv_2108_00191.eval_dArcais_add_lt_mul_of_two_lt`,
  `Papers.arxiv_2108_00191.eval_dArcais_add_lt_mul_of_two_le`: polynomized Bessenrodt--Ono
  inequality for `2 < x` (`2 < a + b`) and `x = 2` (`4 < a + b`).
- `Papers.arxiv_2108_00191.bessenrodtOnoColoredExceptions`,
  `Papers.arxiv_2108_00191.bessenrodtOnoColoredExceptions_def`,
  `Papers.arxiv_2108_00191.mem_bessenrodtOnoColoredExceptions`,
  `Papers.arxiv_2108_00191.weightedPartitionCount_add_lt_mul`,
  `Papers.arxiv_2108_00191.weightedPartitionCount_add_lt_mul_iff`,
  `Papers.arxiv_2108_00191.card_coloredPartition_add_lt_mul`,
  `Papers.arxiv_2108_00191.card_coloredPartition_add_lt_mul_iff`: Chern--Fu--Tang `k`-colored
  partition inequality and exact exception characterization.
- `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_one_one_neg_of_pos_of_lt_three`,
  `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_two_one_neg_of_pos_of_lt_two`,
  `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_three_one_neg_of_pos_of_lt_two`,
  `Papers.arxiv_2108_00191.exists_heimNeuhauser_main_witness`: sharpness on `(0, 3)` / `(0, 2)`
  and joint intended-domain witness.

## Source correspondence

Source file: `main.tex` (`arXiv:2108.00191v1`):
- ``, ``: `Papers.arxiv_2108_00191.bessenrodtOnoColoredExceptions`,
  `Papers.arxiv_2108_00191.bessenrodtOnoColoredExceptions_def`,
  `Papers.arxiv_2108_00191.mem_bessenrodtOnoColoredExceptions`,
  `Papers.arxiv_2108_00191.weightedPartitionCount_add_lt_mul`,
  `Papers.arxiv_2108_00191.weightedPartitionCount_add_lt_mul_iff`,
  `Papers.arxiv_2108_00191.card_coloredPartition_add_lt_mul`,
  `Papers.arxiv_2108_00191.card_coloredPartition_add_lt_mul_iff`.
- ``, ``:
  `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_pos_of_two_lt`,
  `Papers.arxiv_2108_00191.eval_dArcais_add_lt_mul_of_two_lt`,
  `Papers.arxiv_2108_00191.eval_dArcais_add_lt_mul_of_two_le`,
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOnoLargestRoot_le_two`.
- ``, ``, ``:
  `Papers.arxiv_2108_00191.sum_dArcaisRightTerm_lt_two_term_bound_twenty_nine_one`,
  `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_pos_of_nine_fifths_le`,
  `Papers.arxiv_2108_00191.eval_dArcais_add_lt_mul_of_nine_fifths_le`,
  `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_pos_of_nine_fifths_lt`,
  `Papers.arxiv_2108_00191.eval_dArcais_add_lt_mul_of_nine_fifths_lt`.
- ``: `Papers.arxiv_2108_00191.dArcaisBessenrodtOnoLargestRoot`,
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOnoLargestRoot_def`,
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOnoLargestRoot_comm`,
  `Papers.arxiv_2108_00191.zero_mem_dArcaisBessenrodtOno_zeroSet`,
  `Papers.arxiv_2108_00191.finite_dArcaisBessenrodtOno_zeroSet`,
  `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_largestRoot`,
  `Papers.arxiv_2108_00191.le_dArcaisBessenrodtOnoLargestRoot_of_eval_eq_zero`,
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOnoLargestRoot_nonneg`,
  `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_pos_of_largestRoot_lt`,
  `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_nonneg_of_largestRoot_le`,
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOnoLargestRoot_lt_iff`,
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOnoLargestRoot_one_one`,
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOnoLargestRoot_two_one`,
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOnoLargestRoot_one_two`,
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOnoLargestRoot_three_one`,
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOnoLargestRoot_one_three`,
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOnoLargestRoot_lt_nine_fifths`,
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOnoLargestRoot_le_three`,
  `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_one_one_neg_of_pos_of_lt_three`,
  `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_two_one_neg_of_pos_of_lt_two`,
  `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_three_one_neg_of_pos_of_lt_two`,
  `Papers.arxiv_2108_00191.exists_heimNeuhauser_main_witness`.

## Formalization Notes

All theorem statements in this module (``, ``, ``, and
Table ``) hold verbatim as stated in `arXiv:2108.00191v1`. In the proof of
Theorem 1.4 (``, `main.tex` lines 737–741), the inline `R_{3, 1}` lower bound omits the
`k = a - 1` (`a - k = 1`) summands `(1, 1), (1, 2), (1, 3)` where `P_{1, b}(9 / 5) < 0`
(`sum_dArcaisRightTerm_lt_two_term_bound_twenty_nine_one`); retaining the `k = a - 1` summand uses
`five_mul_sq_mul_one_add_log_lt_eval_dArcais` (`a ≥ 20`) together with the shifted-polynomial
certificate up to `a, b ≤ 19` to prove `eval_dArcais_add_lt_mul_of_nine_fifths_lt` verbatim.
-/

public section

open scoped Nat

namespace Papers.arxiv_2108_00191

open Polynomial Combinatorics

/-! ### Section 1: Polynomized Bessenrodt--Ono Inequality Above `9 / 5` -/

private lemma dArcaisRightTerm_ge_sigma_div_mul {a b k : ℕ} {x : ℝ}
    (ha : 1 ≤ a) (hka : k ≤ a) (hx : 0 ≤ x) :
    ((ArithmeticFunction.sigma 1 k : ℝ) / (a : ℝ)) *
        (dArcaisBessenrodtOno ℝ (a - k) b).eval x ≤
      dArcaisRightTerm a b k x := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hab_pos : (0 : ℝ) < ((a + b : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv : (dArcais ℝ (a + b - k)).eval x / ((a + b : ℕ) : ℝ) ≤
      (dArcais ℝ (a + b - k)).eval x / (a : ℝ) :=
    div_le_div_of_nonneg_left (eval_dArcais_nonneg hx _) ha_pos
      (by exact_mod_cast (by omega : a ≤ a + b))
  have hbo : (dArcaisBessenrodtOno ℝ (a - k) b).eval x / (a : ℝ) ≤
      (dArcais ℝ (a - k)).eval x * (dArcais ℝ b).eval x / (a : ℝ) -
        (dArcais ℝ (a + b - k)).eval x / ((a + b : ℕ) : ℝ) := by
    rw [eval_dArcaisBessenrodtOno, show a - k + b = a + b - k by omega, sub_div]
    linarith
  rw [dArcaisRightTerm_def]
  have hmul := mul_le_mul_of_nonneg_left hbo (Nat.cast_nonneg (ArithmeticFunction.sigma 1 k))
  linarith [show (ArithmeticFunction.sigma 1 k : ℝ) *
      ((dArcaisBessenrodtOno ℝ (a - k) b).eval x / (a : ℝ)) =
    ((ArithmeticFunction.sigma 1 k : ℝ) / (a : ℝ)) *
      (dArcaisBessenrodtOno ℝ (a - k) b).eval x by ring]

private lemma sigma_div_le_one_add_log {a b k : ℕ} (ha : 1 ≤ a) (hk1 : 1 ≤ k) (hka : k ≤ a) :
    (ArithmeticFunction.sigma 1 k : ℝ) / (a : ℝ) ≤ 1 + Real.log ((a + b : ℕ) : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  rw [div_le_iff₀ ha_pos]
  have hsig := ArithmeticFunction.sigma_one_le_mul_one_add_log hk1
  have hlog_k : Real.log (k : ℝ) ≤ Real.log ((a + b : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : k ≤ a + b))
  have hlog_pos : 0 ≤ 1 + Real.log ((a + b : ℕ) : ℝ) := by
    have : 0 ≤ Real.log ((a + b : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a + b))
    linarith
  have hk_le : (k : ℝ) ≤ (a : ℝ) := by exact_mod_cast hka
  calc (ArithmeticFunction.sigma 1 k : ℝ)
      ≤ (k : ℝ) * (1 + Real.log (k : ℝ)) := hsig
    _ ≤ (k : ℝ) * (1 + Real.log ((a + b : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ (a : ℝ) * (1 + Real.log ((a + b : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hk_le hlog_pos
    _ = (1 + Real.log ((a + b : ℕ) : ℝ)) * (a : ℝ) := mul_comm _ _

private lemma dArcaisRightTerm_ge_neg_const_mul_log {a b k : ℕ} {x c : ℝ}
    (ha : 1 ≤ a) (hk1 : 1 ≤ k) (hka : k ≤ a) (hx : 0 ≤ x) (hc : 0 ≤ c)
    (hbo : -c ≤ (dArcaisBessenrodtOno ℝ (a - k) b).eval x) :
    -c * (1 + Real.log ((a + b : ℕ) : ℝ)) ≤ dArcaisRightTerm a b k x := by
  have h1 := dArcaisRightTerm_ge_sigma_div_mul (b := b) ha hka hx
  have hsig_le := sigma_div_le_one_add_log (b := b) ha hk1 hka
  have hsig_nn : 0 ≤ (ArithmeticFunction.sigma 1 k : ℝ) / (a : ℝ) := by positivity
  have h2 : ((ArithmeticFunction.sigma 1 k : ℝ) / (a : ℝ)) * (-c) ≤
      ((ArithmeticFunction.sigma 1 k : ℝ) / (a : ℝ)) *
        (dArcaisBessenrodtOno ℝ (a - k) b).eval x :=
    mul_le_mul_of_nonneg_left hbo hsig_nn
  have h3 : -c * (1 + Real.log ((a + b : ℕ) : ℝ)) ≤
      ((ArithmeticFunction.sigma 1 k : ℝ) / (a : ℝ)) * (-c) := by nlinarith
  exact h3.trans (h2.trans h1)

private lemma dArcaisRightTerm_one_gt_of_ih {a b : ℕ} {x : ℝ}
    (ha : 5 ≤ a) (hb : 1 ≤ b) (hba : b ≤ a) (hx : 0 < x)
    (ih : ∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → 4 < a' + b' → a' + b' < a + b →
      0 < (dArcaisBessenrodtOno ℝ a' b').eval x) :
    (b : ℝ) / (2 * (a : ℝ) ^ 2) * (dArcais ℝ (a - 1)).eval x * (dArcais ℝ b).eval x <
      dArcaisRightTerm a b 1 x := by
  have hih := ih (a - 1) b (by omega) hb (by omega) (by omega)
  rw [eval_dArcaisBessenrodtOno, sub_pos, show a - 1 + b = a + b - 1 by omega] at hih
  rw [dArcaisRightTerm_def, ArithmeticFunction.sigma_one, Nat.cast_one, one_mul]
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hab_pos : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by positivity
  have hprod_pos : 0 < (dArcais ℝ (a - 1)).eval x * (dArcais ℝ b).eval x :=
    mul_pos (eval_dArcais_pos hx _) (eval_dArcais_pos hx _)
  have hdiv := div_lt_div_of_pos_right hih hab_pos
  have hident : (dArcais ℝ (a - 1)).eval x * (dArcais ℝ b).eval x / (a : ℝ) -
        (dArcais ℝ (a - 1)).eval x * (dArcais ℝ b).eval x / ((a + b : ℕ) : ℝ) =
      (dArcais ℝ (a - 1)).eval x * (dArcais ℝ b).eval x *
        ((b : ℝ) / ((a : ℝ) * ((a + b : ℕ) : ℝ))) := by
    push_cast; field_simp [ha_pos.ne', hab_pos.ne']; ring
  have hab_le : (a : ℝ) * ((a + b : ℕ) : ℝ) ≤ 2 * (a : ℝ) ^ 2 := by
    nlinarith [show ((a + b : ℕ) : ℝ) ≤ 2 * (a : ℝ) by exact_mod_cast (by omega : a + b ≤ 2 * a)]
  have hle := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (Nat.cast_nonneg b) (mul_pos ha_pos hab_pos) hab_le) hprod_pos.le
  linarith [show (b : ℝ) / (2 * (a : ℝ) ^ 2) * (dArcais ℝ (a - 1)).eval x * (dArcais ℝ b).eval x =
      (dArcais ℝ (a - 1)).eval x * (dArcais ℝ b).eval x * ((b : ℝ) / (2 * (a : ℝ) ^ 2)) by ring]

private lemma eval_dArcaisBessenrodtOno_one_one_ge {x : ℝ} (hx : 9 / 5 ≤ x) :
    -(27 / 25 : ℝ) ≤ (dArcaisBessenrodtOno ℝ 1 1).eval x := by
  have h := monotoneOn_eval_dArcaisBessenrodtOno_one_one (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp only at h
  rwa [eval_dArcaisBessenrodtOno_one_one_nine_fifths, neg_div] at h

private lemma eval_dArcaisBessenrodtOno_two_one_ge {x : ℝ} (hx : 9 / 5 ≤ x) :
    -(57 / 125 : ℝ) ≤ (dArcaisBessenrodtOno ℝ 2 1).eval x := by
  have h := monotoneOn_eval_dArcaisBessenrodtOno_two_one (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp only at h
  rwa [eval_dArcaisBessenrodtOno_two_one_nine_fifths, neg_div] at h

private lemma eval_dArcaisBessenrodtOno_three_one_ge {x : ℝ} (hx : 9 / 5 ≤ x) :
    -(693 / 625 : ℝ) ≤ (dArcaisBessenrodtOno ℝ 3 1).eval x := by
  have h := monotoneOn_eval_dArcaisBessenrodtOno_three_one (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp only at h
  rwa [eval_dArcaisBessenrodtOno_three_one_nine_fifths, neg_div] at h

private lemma sum_Icc_two_dArcaisRightTerm_ge {a b : ℕ} {x : ℝ}
    (ha : 20 ≤ a) (hb : 1 ≤ b) (hx : 9 / 5 ≤ x)
    (ih : ∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → 4 < a' + b' → a' + b' < a + b →
      0 < (dArcaisBessenrodtOno ℝ a' b').eval x) :
    -(1671 / 625 : ℝ) * (1 + Real.log ((a + b : ℕ) : ℝ)) ≤
      ∑ k ∈ Finset.Icc 2 a, dArcaisRightTerm a b k x := by
  have ha1 : 1 ≤ a := by omega
  have hx0 : 0 ≤ x := by linarith
  have hlog_nn : 0 ≤ 1 + Real.log ((a + b : ℕ) : ℝ) := by
    have : 0 ≤ Real.log ((a + b : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a + b))
    linarith
  have hsplit : Finset.Icc 2 a =
      Finset.Icc 2 (a - 4) ∪ {a - 3, a - 2, a - 1, a} := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hdisj : Disjoint (Finset.Icc 2 (a - 4)) ({a - 3, a - 2, a - 1, a} : Finset ℕ) := by
    refine Finset.disjoint_left.mpr fun k hk1 hk2 ↦ ?_
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hk1 hk2
    omega
  rw [hsplit, Finset.sum_union hdisj,
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_pair (by omega)]
  have hbulk : 0 ≤ ∑ k ∈ Finset.Icc 2 (a - 4), dArcaisRightTerm a b k x := by
    refine Finset.sum_nonneg fun k hk ↦ ?_
    obtain ⟨hk2, hka4⟩ := Finset.mem_Icc.mp hk
    exact (mul_nonneg (by positivity : 0 ≤ (ArithmeticFunction.sigma 1 k : ℝ) / (a : ℝ))
      (ih (a - k) b (by omega) hb (by omega) (by omega)).le).trans
      (dArcaisRightTerm_ge_sigma_div_mul (b := b) ha1 (by omega) hx0)
  have hterm_a : 0 ≤ dArcaisRightTerm a b a x := by
    have h := dArcaisRightTerm_ge_sigma_div_mul (b := b) ha1 le_rfl hx0
    simpa [Nat.sub_self] using h
  have hterm_3 : -(693 / 625 : ℝ) * (1 + Real.log ((a + b : ℕ) : ℝ)) ≤
      dArcaisRightTerm a b (a - 3) x := by
    refine dArcaisRightTerm_ge_neg_const_mul_log ha1 (by omega) (by omega) hx0 (by positivity) ?_
    rw [show a - (a - 3) = 3 by omega]
    rcases eq_or_lt_of_le hb with rfl | hb2
    · exact eval_dArcaisBessenrodtOno_three_one_ge hx
    · exact (by norm_num : -(693 / 625 : ℝ) ≤ 0).trans
        (ih 3 b (by omega) hb (by omega) (by omega)).le
  have hterm_2 : -(57 / 125 : ℝ) * (1 + Real.log ((a + b : ℕ) : ℝ)) ≤
      dArcaisRightTerm a b (a - 2) x := by
    refine dArcaisRightTerm_ge_neg_const_mul_log ha1 (by omega) (by omega) hx0 (by positivity) ?_
    rw [show a - (a - 2) = 2 by omega]
    rcases eq_or_lt_of_le hb with rfl | hb2
    · exact eval_dArcaisBessenrodtOno_two_one_ge hx
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hb2) with rfl | hb3
      · exact (by norm_num : -(57 / 125 : ℝ) ≤ 0).trans
          (eval_dArcaisBessenrodtOno_two_two_pos_of_nine_fifths_le hx).le
      · exact (by norm_num : -(57 / 125 : ℝ) ≤ 0).trans
          (ih 2 b (by omega) hb (by omega) (by omega)).le
  have hterm_1 : -(693 / 625 : ℝ) * (1 + Real.log ((a + b : ℕ) : ℝ)) ≤
      dArcaisRightTerm a b (a - 1) x := by
    refine dArcaisRightTerm_ge_neg_const_mul_log ha1 (by omega) (by omega) hx0 (by positivity) ?_
    rw [show a - (a - 1) = 1 by omega]
    rcases eq_or_lt_of_le hb with rfl | hb2
    · linarith [eval_dArcaisBessenrodtOno_one_one_ge hx]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hb2) with rfl | hb3
      · rw [dArcaisBessenrodtOno_comm]
        linarith [eval_dArcaisBessenrodtOno_two_one_ge hx]
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hb3) with rfl | hb4
        · rw [dArcaisBessenrodtOno_comm]
          exact eval_dArcaisBessenrodtOno_three_one_ge hx
        · exact (by norm_num : -(693 / 625 : ℝ) ≤ 0).trans
            (ih 1 b le_rfl hb (by omega) (by omega)).le
  linarith

/-- At `a = 29`, `b = 1`, and `x = 181 / 100 > 9 / 5`, the three-term tail sum
`∑ k ∈ Icc 26 28, dArcaisRightTerm 29 1 k (181 / 100)` is strictly smaller than the two-term ratio
`(σ(26) * P_{3, 1}(181 / 100) + σ(27) * P_{2, 1}(181 / 100)) / 29` because the `k = 28` summand
evaluates `P_{1, 1}(181 / 100) < 0`. -/
theorem sum_dArcaisRightTerm_lt_two_term_bound_twenty_nine_one :
    (∑ k ∈ Finset.Icc 26 28, dArcaisRightTerm 29 1 k (181 / 100)) <
      ((ArithmeticFunction.sigma 1 26 : ℝ) * (dArcaisBessenrodtOno ℝ 3 1).eval (181 / 100) +
        (ArithmeticFunction.sigma 1 27 : ℝ) * (dArcaisBessenrodtOno ℝ 2 1).eval (181 / 100)) /
        (29 : ℝ) := by
  have hs26 : ArithmeticFunction.sigma 1 26 = 42 := by decide
  have hs27 : ArithmeticFunction.sigma 1 27 = 40 := by decide
  have hs28 : ArithmeticFunction.sigma 1 28 = 56 := by decide
  rw [show Finset.Icc 26 28 = {26, 27, 28} by decide,
    Finset.sum_insert (by decide : (26 : ℕ) ∉ ({27, 28} : Finset ℕ)),
    Finset.sum_pair (by decide : (27 : ℕ) ≠ 28)]
  simp only [dArcaisRightTerm_def, Nat.reduceAdd, Nat.reduceSub, hs26, hs27, hs28,
    eval_dArcaisBessenrodtOno, dArcais_one, dArcais_two, dArcais_three, dArcais_four,
    eval_mul, eval_add, eval_pow, eval_C, eval_X]
  norm_num

/-- Closed-endpoint positivity of `dArcaisBessenrodtOno` above `9 / 5`: for all integers `1 ≤ a`
and `1 ≤ b` with `4 < a + b` and every real `x ≥ 9 / 5`,
`0 < (dArcaisBessenrodtOno ℝ a b).eval x`. -/
theorem eval_dArcaisBessenrodtOno_pos_of_nine_fifths_le {a b : ℕ} {x : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 4 < a + b) (hx : 9 / 5 ≤ x) :
    0 < (dArcaisBessenrodtOno ℝ a b).eval x := by
  suffices hmain : ∀ n : ℕ, ∀ a b : ℕ, a + b = n → 1 ≤ a → 1 ≤ b → 4 < n →
      0 < (dArcaisBessenrodtOno ℝ a b).eval x from
    hmain (a + b) a b rfl ha hb hab
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hEq ha hb hn
    wlog hba : b ≤ a generalizing a b
    · rw [dArcaisBessenrodtOno_comm]
      exact this b a (by omega) hb ha (by omega)
    by_cases ha19 : a ≤ 19
    · exact eval_dArcaisBessenrodtOno_pos_of_le_nineteen ha hb ha19 (by omega) (by omega) hx
    · have ha20 : 20 ≤ a := by omega
      have hx_pos : 0 < x := by linarith
      have ih' : ∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → 4 < a' + b' → a' + b' < a + b →
          0 < (dArcaisBessenrodtOno ℝ a' b').eval x := fun a' b' ha' hb' h4' _ ↦
        ih (a' + b') (by omega) a' b' rfl ha' hb' h4'
      rw [eval_dArcaisBessenrodtOno_eq_mul_add ha hb x]
      refine mul_pos hx_pos ?_
      rw [dArcaisRightSum_def, show Finset.Icc 1 a = insert 1 (Finset.Icc 2 a) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
      have hL := neg_mul_eval_dArcais_mul_one_add_log_lt_dArcaisLeftSum ha hb (by linarith)
      have hR1 := dArcaisRightTerm_one_gt_of_ih (by omega) hb hba hx_pos ih'
      have hR2 := sum_Icc_two_dArcaisRightTerm_ge ha20 hb hx ih'
      have hbPb : 9 / 5 ≤ (b : ℝ) * (dArcais ℝ b).eval x := by
        have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
        have hp1 : 9 / 5 ≤ (dArcais ℝ b).eval x := by
          have hm : x ≤ (dArcais ℝ b).eval x := by
            simpa using monotone_eval_dArcais_of_one_le (x := x) (by linarith) hb
          exact hx.trans hm
        nlinarith
      have hlog_pos : 0 < 1 + Real.log ((a + b : ℕ) : ℝ) := by
        have : 0 ≤ Real.log ((a + b : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a + b))
        linarith
      have hlog2a : Real.log ((a + b : ℕ) : ℝ) ≤ Real.log (2 * (a : ℝ)) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : a + b ≤ 2 * a))
      have hlog2a_pos : 0 < 1 + Real.log (2 * (a : ℝ)) := by linarith
      have hdom5 := five_mul_sq_mul_one_add_log_lt_eval_dArcais ha20 hx
      have ha_sq_pos : (0 : ℝ) < (a : ℝ) ^ 2 := by positivity
      have hbPb_pos : 0 < (b : ℝ) * (dArcais ℝ b).eval x := by linarith
      have hdom : (1864 / 375 : ℝ) * (a : ℝ) ^ 2 * (1 + Real.log ((a + b : ℕ) : ℝ)) <
          (dArcais ℝ (a - 1)).eval x := by
        calc (1864 / 375 : ℝ) * (a : ℝ) ^ 2 * (1 + Real.log ((a + b : ℕ) : ℝ))
            ≤ (1864 / 375 : ℝ) * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ))) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ < 5 * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ))) := by nlinarith
          _ < (dArcais ℝ (a - 1)).eval x := hdom5
      have hident :
          (b : ℝ) * (dArcais ℝ b).eval x / (2 * (a : ℝ) ^ 2) *
              ((dArcais ℝ (a - 1)).eval x -
                (1864 / 375 : ℝ) * (a : ℝ) ^ 2 * (1 + Real.log ((a + b : ℕ) : ℝ))) =
            -(b : ℝ) * (dArcais ℝ b).eval x * (1 + Real.log ((a + b : ℕ) : ℝ)) +
              (b : ℝ) / (2 * (a : ℝ) ^ 2) * (dArcais ℝ (a - 1)).eval x * (dArcais ℝ b).eval x -
              (557 / 375 : ℝ) * ((b : ℝ) * (dArcais ℝ b).eval x) *
                (1 + Real.log ((a + b : ℕ) : ℝ)) := by
        field_simp [ha_sq_pos.ne']
        ring
      have hconst_le : (1671 / 625 : ℝ) * (1 + Real.log ((a + b : ℕ) : ℝ)) ≤
          (557 / 375 : ℝ) * ((b : ℝ) * (dArcais ℝ b).eval x) *
            (1 + Real.log ((a + b : ℕ) : ℝ)) := by nlinarith
      have hpos_lhs :
          0 < (b : ℝ) * (dArcais ℝ b).eval x / (2 * (a : ℝ) ^ 2) *
            ((dArcais ℝ (a - 1)).eval x -
              (1864 / 375 : ℝ) * (a : ℝ) ^ 2 * (1 + Real.log ((a + b : ℕ) : ℝ))) :=
        mul_pos (div_pos hbPb_pos (by positivity)) (sub_pos.mpr hdom)
      linarith

/-- Closed-endpoint strict log-superadditivity of the D'Arcais polynomials above `9 / 5`: for all
integers `1 ≤ a` and `1 ≤ b` with `4 < a + b` and every real `x ≥ 9 / 5`,
`(dArcais ℝ (a + b)).eval x < (dArcais ℝ a).eval x * (dArcais ℝ b).eval x`. -/
theorem eval_dArcais_add_lt_mul_of_nine_fifths_le {a b : ℕ} {x : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 4 < a + b) (hx : 9 / 5 ≤ x) :
    (dArcais ℝ (a + b)).eval x < (dArcais ℝ a).eval x * (dArcais ℝ b).eval x := by
  have h := eval_dArcaisBessenrodtOno_pos_of_nine_fifths_le ha hb hab hx
  rwa [eval_dArcaisBessenrodtOno, sub_pos] at h

/-- **Heim--Neuhauser polynomized Bessenrodt--Ono inequality above `9 / 5`** (difference form):
for all integers `1 ≤ a` and `1 ≤ b` with `4 < a + b` and every real `x > 9 / 5`,
`0 < (dArcaisBessenrodtOno ℝ a b).eval x`. -/
theorem eval_dArcaisBessenrodtOno_pos_of_nine_fifths_lt {a b : ℕ} {x : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 4 < a + b) (hx : 9 / 5 < x) :
    0 < (dArcaisBessenrodtOno ℝ a b).eval x :=
  eval_dArcaisBessenrodtOno_pos_of_nine_fifths_le ha hb hab hx.le

/-- **Heim--Neuhauser polynomized Bessenrodt--Ono inequality above `9 / 5`**: for all integers
`1 ≤ a` and `1 ≤ b` with `4 < a + b` and every real `x > 9 / 5`,
`(dArcais ℝ (a + b)).eval x < (dArcais ℝ a).eval x * (dArcais ℝ b).eval x`. -/
theorem eval_dArcais_add_lt_mul_of_nine_fifths_lt {a b : ℕ} {x : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 4 < a + b) (hx : 9 / 5 < x) :
    (dArcais ℝ (a + b)).eval x < (dArcais ℝ a).eval x * (dArcais ℝ b).eval x :=
  eval_dArcais_add_lt_mul_of_nine_fifths_le ha hb hab hx.le

/-! ### Section 2: Largest Real Roots of `dArcaisBessenrodtOno` -/

/-- The **largest real root** of the D'Arcais Bessenrodt--Ono difference polynomial
`dArcaisBessenrodtOno ℝ a b`, defined as
`sSup {x : ℝ | (dArcaisBessenrodtOno ℝ a b).eval x = 0}`. -/
noncomputable def dArcaisBessenrodtOnoLargestRoot (a b : ℕ) : ℝ :=
  sSup {x : ℝ | (dArcaisBessenrodtOno ℝ a b).eval x = 0}

/-- Definitional unfolding of `dArcaisBessenrodtOnoLargestRoot`. -/
theorem dArcaisBessenrodtOnoLargestRoot_def (a b : ℕ) :
    dArcaisBessenrodtOnoLargestRoot a b =
      sSup {x : ℝ | (dArcaisBessenrodtOno ℝ a b).eval x = 0} := by rfl

/-- Symmetry `dArcaisBessenrodtOnoLargestRoot a b = dArcaisBessenrodtOnoLargestRoot b a`. -/
theorem dArcaisBessenrodtOnoLargestRoot_comm (a b : ℕ) :
    dArcaisBessenrodtOnoLargestRoot a b = dArcaisBessenrodtOnoLargestRoot b a := by
  simp only [dArcaisBessenrodtOnoLargestRoot_def, dArcaisBessenrodtOno_comm ℝ a b]

/-- For `1 ≤ a` and `1 ≤ b`, `0` is a real root of `dArcaisBessenrodtOno ℝ a b`. -/
theorem zero_mem_dArcaisBessenrodtOno_zeroSet {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (dArcaisBessenrodtOno ℝ a b).eval 0 = 0 := by
  rw [eval_dArcaisBessenrodtOno, eval_zero_dArcais ℝ a, ite_eq_right (by omega : a ≠ 0),
    zero_mul, eval_zero_dArcais ℝ (a + b), ite_eq_right (by omega : a + b ≠ 0), sub_self]

/-- For `1 ≤ a` and `1 ≤ b`, the set of real roots of `dArcaisBessenrodtOno ℝ a b` is finite. -/
theorem finite_dArcaisBessenrodtOno_zeroSet {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    {x : ℝ | (dArcaisBessenrodtOno ℝ a b).eval x = 0}.Finite := by
  have hne : dArcaisBessenrodtOno ℝ a b ≠ 0 := by
    intro h0
    have hdeg := natDegree_dArcaisBessenrodtOno ℝ ha hb
    rw [h0, natDegree_zero] at hdeg
    omega
  refine (dArcaisBessenrodtOno ℝ a b).roots.toFinset.finite_toSet.subset fun x hx ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne]
  exact hx

/-- For `1 ≤ a` and `1 ≤ b`, `dArcaisBessenrodtOnoLargestRoot a b` is itself a real root of
`dArcaisBessenrodtOno ℝ a b`. -/
theorem eval_dArcaisBessenrodtOno_largestRoot {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (dArcaisBessenrodtOno ℝ a b).eval (dArcaisBessenrodtOnoLargestRoot a b) = 0 := by
  rw [dArcaisBessenrodtOnoLargestRoot_def]
  exact Set.Nonempty.csSup_mem ⟨0, zero_mem_dArcaisBessenrodtOno_zeroSet ha hb⟩
    (finite_dArcaisBessenrodtOno_zeroSet ha hb)

/-- For `1 ≤ a` and `1 ≤ b`, every real root `x` of `dArcaisBessenrodtOno ℝ a b` satisfies
`x ≤ dArcaisBessenrodtOnoLargestRoot a b`. -/
theorem le_dArcaisBessenrodtOnoLargestRoot_of_eval_eq_zero {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {x : ℝ} (hx : (dArcaisBessenrodtOno ℝ a b).eval x = 0) :
    x ≤ dArcaisBessenrodtOnoLargestRoot a b := by
  rw [dArcaisBessenrodtOnoLargestRoot_def]
  exact le_csSup (finite_dArcaisBessenrodtOno_zeroSet ha hb).bddAbove hx

/-- For `1 ≤ a` and `1 ≤ b`, `dArcaisBessenrodtOnoLargestRoot a b` is nonnegative. -/
theorem dArcaisBessenrodtOnoLargestRoot_nonneg {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    0 ≤ dArcaisBessenrodtOnoLargestRoot a b :=
  le_dArcaisBessenrodtOnoLargestRoot_of_eval_eq_zero ha hb
    (zero_mem_dArcaisBessenrodtOno_zeroSet ha hb)

/-- For `1 ≤ a` and `1 ≤ b`, `dArcaisBessenrodtOno ℝ a b` is strictly positive on
`(dArcaisBessenrodtOnoLargestRoot a b, ∞)`. -/
theorem eval_dArcaisBessenrodtOno_pos_of_largestRoot_lt {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {x : ℝ} (hx : dArcaisBessenrodtOnoLargestRoot a b < x) :
    0 < (dArcaisBessenrodtOno ℝ a b).eval x :=
  zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
    (fun _ hy ↦ (le_dArcaisBessenrodtOnoLargestRoot_of_eval_eq_zero ha hb hy).trans_lt hx)
    (leadingCoeff_dArcaisBessenrodtOno_pos ha hb).le

/-- For `1 ≤ a` and `1 ≤ b`, `dArcaisBessenrodtOno ℝ a b` is nonnegative on
`[dArcaisBessenrodtOnoLargestRoot a b, ∞)`. -/
theorem eval_dArcaisBessenrodtOno_nonneg_of_largestRoot_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {x : ℝ} (hx : dArcaisBessenrodtOnoLargestRoot a b ≤ x) :
    0 ≤ (dArcaisBessenrodtOno ℝ a b).eval x := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · rw [eval_dArcaisBessenrodtOno_largestRoot ha hb]
  · exact (eval_dArcaisBessenrodtOno_pos_of_largestRoot_lt ha hb hlt).le

/-- Order characterization of `dArcaisBessenrodtOnoLargestRoot a b < x` for `1 ≤ a` and `1 ≤ b`:
`dArcaisBessenrodtOnoLargestRoot a b < x` if and only if `(dArcaisBessenrodtOno ℝ a b).eval y > 0`
for all `y ≥ x`. -/
theorem dArcaisBessenrodtOnoLargestRoot_lt_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {x : ℝ} :
    dArcaisBessenrodtOnoLargestRoot a b < x ↔
      ∀ y : ℝ, x ≤ y → 0 < (dArcaisBessenrodtOno ℝ a b).eval y := by
  refine ⟨fun hlt y hxy ↦ eval_dArcaisBessenrodtOno_pos_of_largestRoot_lt ha hb
    (hlt.trans_le hxy), fun hpos ↦ ?_⟩
  by_contra! hge
  linarith [hpos _ hge, eval_dArcaisBessenrodtOno_largestRoot ha hb]

/-- For every real `x ∈ (0, 3)`, `(dArcaisBessenrodtOno ℝ 1 1).eval x < 0`. -/
theorem eval_dArcaisBessenrodtOno_one_one_neg_of_pos_of_lt_three {x : ℝ}
    (hx0 : 0 < x) (hx3 : x < 3) :
    (dArcaisBessenrodtOno ℝ 1 1).eval x < 0 := by
  rw [dArcaisBessenrodtOno_one_one]
  simp only [eval_mul, eval_C, eval_X, eval_sub]
  exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) hx0) (by linarith)

/-- For every real `x ∈ (0, 2)`, `(dArcaisBessenrodtOno ℝ 2 1).eval x < 0`. -/
theorem eval_dArcaisBessenrodtOno_two_one_neg_of_pos_of_lt_two {x : ℝ}
    (hx0 : 0 < x) (hx2 : x < 2) :
    (dArcaisBessenrodtOno ℝ 2 1).eval x < 0 := by
  rw [dArcaisBessenrodtOno_two_one]
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  rw [show (1 / 3 : ℝ) * x ^ 3 - (4 / 3 : ℝ) * x = (1 / 3 : ℝ) * x * (x + 2) * (x - 2) by ring]
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num) hx0) (by linarith)) (by linarith)

/-- For every real `x ∈ (0, 2)`, `(dArcaisBessenrodtOno ℝ 3 1).eval x < 0`. -/
theorem eval_dArcaisBessenrodtOno_three_one_neg_of_pos_of_lt_two {x : ℝ}
    (hx0 : 0 < x) (hx2 : x < 2) :
    (dArcaisBessenrodtOno ℝ 3 1).eval x < 0 := by
  rw [dArcaisBessenrodtOno_three_one]
  simp only [eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  rw [show (1 / 8 : ℝ) * x ^ 4 + (3 / 4 : ℝ) * x ^ 3 - (9 / 8 : ℝ) * x ^ 2 - (7 / 4 : ℝ) * x =
      (1 / 8 : ℝ) * x * (x + 1) * (x + 7) * (x - 2) by ring]
  exact mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (mul_pos (by norm_num) hx0) (by linarith)) (by linarith)) (by linarith)

/-- The largest real root of `dArcaisBessenrodtOno ℝ 1 1` is `3`. -/
@[simp, grind =]
theorem dArcaisBessenrodtOnoLargestRoot_one_one :
    dArcaisBessenrodtOnoLargestRoot 1 1 = 3 := by
  refine le_antisymm ?_ (le_dArcaisBessenrodtOnoLargestRoot_of_eval_eq_zero le_rfl le_rfl ?_)
  · by_contra! hgt
    linarith [eval_dArcaisBessenrodtOno_pos_of_three_lt le_rfl le_rfl hgt,
      eval_dArcaisBessenrodtOno_largestRoot le_rfl le_rfl]
  · rw [dArcaisBessenrodtOno_one_one]
    simp only [eval_mul, eval_C, eval_X, eval_sub]
    norm_num

/-- The largest real root of `dArcaisBessenrodtOno ℝ 1 2` is `2`. -/
@[simp, grind =]
theorem dArcaisBessenrodtOnoLargestRoot_one_two :
    dArcaisBessenrodtOnoLargestRoot 1 2 = 2 := by
  have heval : (dArcaisBessenrodtOno ℝ 1 2).eval 2 = 0 := eval_dArcaisBessenrodtOno_two_table.2.1
  refine le_antisymm ?_
    (le_dArcaisBessenrodtOnoLargestRoot_of_eval_eq_zero le_rfl (by omega) heval)
  by_contra! hgt
  have hpos := eval_dArcaisBessenrodtOno_two_one_pos_of_two_lt hgt
  rw [dArcaisBessenrodtOno_comm] at hpos
  linarith [eval_dArcaisBessenrodtOno_largestRoot le_rfl (by omega : 1 ≤ 2)]

/-- The largest real root of `dArcaisBessenrodtOno ℝ 2 1` is `2`. -/
@[simp, grind =]
theorem dArcaisBessenrodtOnoLargestRoot_two_one :
    dArcaisBessenrodtOnoLargestRoot 2 1 = 2 := by
  rw [dArcaisBessenrodtOnoLargestRoot_comm, dArcaisBessenrodtOnoLargestRoot_one_two]

/-- The largest real root of `dArcaisBessenrodtOno ℝ 1 3` is `2`. -/
@[simp, grind =]
theorem dArcaisBessenrodtOnoLargestRoot_one_three :
    dArcaisBessenrodtOnoLargestRoot 1 3 = 2 := by
  have heval : (dArcaisBessenrodtOno ℝ 1 3).eval 2 = 0 := eval_dArcaisBessenrodtOno_two_table.2.2.1
  refine le_antisymm ?_
    (le_dArcaisBessenrodtOnoLargestRoot_of_eval_eq_zero le_rfl (by omega) heval)
  by_contra! hgt
  have hpos := eval_dArcaisBessenrodtOno_three_one_pos_of_two_lt hgt
  rw [dArcaisBessenrodtOno_comm] at hpos
  linarith [eval_dArcaisBessenrodtOno_largestRoot le_rfl (by omega : 1 ≤ 3)]

/-- The largest real root of `dArcaisBessenrodtOno ℝ 3 1` is `2`. -/
@[simp, grind =]
theorem dArcaisBessenrodtOnoLargestRoot_three_one :
    dArcaisBessenrodtOnoLargestRoot 3 1 = 2 := by
  rw [dArcaisBessenrodtOnoLargestRoot_comm, dArcaisBessenrodtOnoLargestRoot_one_three]

/-- For all integers `1 ≤ a` and `1 ≤ b` outside the five exceptional pairs
`{(1, 1), (2, 1), (1, 2), (3, 1), (1, 3)}`, the largest real root of
`dArcaisBessenrodtOno ℝ a b` is strictly less than `9 / 5`. -/
theorem dArcaisBessenrodtOnoLargestRoot_lt_nine_fifths {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hne : (a, b) ∉ ({(1, 1), (2, 1), (1, 2), (3, 1), (1, 3)} : Finset (ℕ × ℕ))) :
    dArcaisBessenrodtOnoLargestRoot a b < 9 / 5 := by
  rw [dArcaisBessenrodtOnoLargestRoot_lt_iff ha hb]
  intro y hy
  by_cases hab : 4 < a + b
  · exact eval_dArcaisBessenrodtOno_pos_of_nine_fifths_le ha hb hab hy
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hne
    obtain ⟨rfl, rfl⟩ : a = 2 ∧ b = 2 := by omega
    exact eval_dArcaisBessenrodtOno_two_two_pos_of_nine_fifths_le hy

/-- For all integers `1 ≤ a` and `1 ≤ b`, `dArcaisBessenrodtOnoLargestRoot a b ≤ 3`. -/
theorem dArcaisBessenrodtOnoLargestRoot_le_three {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    dArcaisBessenrodtOnoLargestRoot a b ≤ 3 := by
  by_contra! hgt
  linarith [eval_dArcaisBessenrodtOno_pos_of_three_lt ha hb hgt,
    eval_dArcaisBessenrodtOno_largestRoot ha hb]

/-- For all integers `1 ≤ a` and `1 ≤ b` with `2 < a + b`,
`dArcaisBessenrodtOnoLargestRoot a b ≤ 2`. -/
theorem dArcaisBessenrodtOnoLargestRoot_le_two {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : 2 < a + b) :
    dArcaisBessenrodtOnoLargestRoot a b ≤ 2 := by
  by_cases hmem : (a, b) ∈ ({(2, 1), (1, 2), (3, 1), (1, 3)} : Finset (ℕ × ℕ))
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact dArcaisBessenrodtOnoLargestRoot_two_one.le
    · exact dArcaisBessenrodtOnoLargestRoot_one_two.le
    · exact dArcaisBessenrodtOnoLargestRoot_three_one.le
    · exact dArcaisBessenrodtOnoLargestRoot_one_three.le
  · have hne : (a, b) ∉ ({(1, 1), (2, 1), (1, 2), (3, 1), (1, 3)} : Finset (ℕ × ℕ)) := by
      intro hm
      rcases Finset.mem_insert.mp hm with h11 | hrest
      · injection h11 with ha1 hb1; omega
      · exact hmem hrest
    linarith [dArcaisBessenrodtOnoLargestRoot_lt_nine_fifths ha hb hne]

/-! ### Section 3: Polynomized Bessenrodt--Ono Inequality Above `2` -/

/-- **Heim--Neuhauser polynomized Bessenrodt--Ono inequality above `2`** (difference form):
for all integers `1 ≤ a` and `1 ≤ b` with `2 < a + b` and every real `x > 2`,
`0 < (dArcaisBessenrodtOno ℝ a b).eval x`. -/
theorem eval_dArcaisBessenrodtOno_pos_of_two_lt {a b : ℕ} {x : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 2 < a + b) (hx : 2 < x) :
    0 < (dArcaisBessenrodtOno ℝ a b).eval x :=
  eval_dArcaisBessenrodtOno_pos_of_largestRoot_lt ha hb
    ((dArcaisBessenrodtOnoLargestRoot_le_two ha hb hab).trans_lt hx)

/-- **Heim--Neuhauser polynomized Bessenrodt--Ono inequality above `2`**: for all integers
`1 ≤ a` and `1 ≤ b` with `2 < a + b` and every real `x > 2`,
`(dArcais ℝ (a + b)).eval x < (dArcais ℝ a).eval x * (dArcais ℝ b).eval x`. -/
theorem eval_dArcais_add_lt_mul_of_two_lt {a b : ℕ} {x : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 2 < a + b) (hx : 2 < x) :
    (dArcais ℝ (a + b)).eval x < (dArcais ℝ a).eval x * (dArcais ℝ b).eval x := by
  have h := eval_dArcaisBessenrodtOno_pos_of_two_lt ha hb hab hx
  rwa [eval_dArcaisBessenrodtOno, sub_pos] at h

/-- **Heim--Neuhauser polynomized Bessenrodt--Ono inequality on `[2, ∞)`**: for all integers
`1 ≤ a` and `1 ≤ b` and every real `x` satisfying `(2 < x ∧ 2 < a + b) ∨ (x = 2 ∧ 4 < a + b)`,
`(dArcais ℝ (a + b)).eval x < (dArcais ℝ a).eval x * (dArcais ℝ b).eval x`. -/
theorem eval_dArcais_add_lt_mul_of_two_le {a b : ℕ} {x : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (h : (2 < x ∧ 2 < a + b) ∨ (x = 2 ∧ 4 < a + b)) :
    (dArcais ℝ (a + b)).eval x < (dArcais ℝ a).eval x * (dArcais ℝ b).eval x := by
  rcases h with ⟨hx, hab⟩ | ⟨rfl, hab⟩
  · exact eval_dArcais_add_lt_mul_of_two_lt ha hb hab hx
  · exact eval_dArcais_two_add_lt_mul ha hb hab

/-! ### Section 4: Chern--Fu--Tang Bessenrodt--Ono Inequality for `k`-Colored Partitions -/

/-- The six exceptional triples `(a, b, k)` of positive integers with `k > 1` for which the strict
Bessenrodt--Ono inequality for `k`-colored partitions fails:
`{(1, 1, 2), (1, 2, 2), (2, 1, 2), (1, 3, 2), (3, 1, 2), (1, 1, 3)}`. -/
def bessenrodtOnoColoredExceptions : Finset (ℕ × ℕ × ℕ) :=
  {(1, 1, 2), (1, 2, 2), (2, 1, 2), (1, 3, 2), (3, 1, 2), (1, 1, 3)}

/-- Definitional unfolding of `bessenrodtOnoColoredExceptions`. -/
theorem bessenrodtOnoColoredExceptions_def :
    bessenrodtOnoColoredExceptions =
      {(1, 1, 2), (1, 2, 2), (2, 1, 2), (1, 3, 2), (3, 1, 2), (1, 1, 3)} := by rfl

/-- Membership characterization for `bessenrodtOnoColoredExceptions`. -/
@[simp, grind =]
theorem mem_bessenrodtOnoColoredExceptions (t : ℕ × ℕ × ℕ) :
    t ∈ bessenrodtOnoColoredExceptions ↔
      t = (1, 1, 2) ∨ t = (1, 2, 2) ∨ t = (2, 1, 2) ∨
        t = (1, 3, 2) ∨ t = (3, 1, 2) ∨ t = (1, 1, 3) := by
  simp [bessenrodtOnoColoredExceptions_def]

/-- **Chern--Fu--Tang Bessenrodt--Ono inequality** for `k`-colored partition counts: for all
integers `1 ≤ a`, `1 ≤ b`, and `1 < k` with `(a, b, k) ∉ bessenrodtOnoColoredExceptions`,
`weightedPartitionCount (fun _ ↦ k) (a + b) <
  weightedPartitionCount (fun _ ↦ k) a * weightedPartitionCount (fun _ ↦ k) b`. -/
theorem weightedPartitionCount_add_lt_mul {a b k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : 1 < k)
    (hne : (a, b, k) ∉ bessenrodtOnoColoredExceptions) :
    weightedPartitionCount (fun _ ↦ k) (a + b) <
      weightedPartitionCount (fun _ ↦ k) a * weightedPartitionCount (fun _ ↦ k) b := by
  have hroot_lt : dArcaisBessenrodtOnoLargestRoot a b < (k : ℝ) := by
    by_cases hp : (a, b) ∈ ({(1, 1), (2, 1), (1, 2), (3, 1), (1, 3)} : Finset (ℕ × ℕ))
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
      simp only [mem_bessenrodtOnoColoredExceptions, Prod.mk.injEq, not_or] at hne
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [dArcaisBessenrodtOnoLargestRoot_one_one]
        exact_mod_cast (by omega : 3 < k)
      · rw [dArcaisBessenrodtOnoLargestRoot_two_one]
        exact_mod_cast (by omega : 2 < k)
      · rw [dArcaisBessenrodtOnoLargestRoot_one_two]
        exact_mod_cast (by omega : 2 < k)
      · rw [dArcaisBessenrodtOnoLargestRoot_three_one]
        exact_mod_cast (by omega : 2 < k)
      · rw [dArcaisBessenrodtOnoLargestRoot_one_three]
        exact_mod_cast (by omega : 2 < k)
    · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith [dArcaisBessenrodtOnoLargestRoot_lt_nine_fifths ha hb hp]
  have hpos := eval_dArcaisBessenrodtOno_pos_of_largestRoot_lt ha hb hroot_lt
  rw [eval_dArcaisBessenrodtOno, eval_natCast_dArcais,
    eval_natCast_dArcais, eval_natCast_dArcais, sub_pos] at hpos
  exact_mod_cast hpos

/-- Biconditional **Chern--Fu--Tang Bessenrodt--Ono inequality** for `k`-colored partition counts:
for all integers `1 ≤ a`, `1 ≤ b`, and `1 < k`, strict log-superadditivity
`weightedPartitionCount (fun _ ↦ k) (a + b) <
  weightedPartitionCount (fun _ ↦ k) a * weightedPartitionCount (fun _ ↦ k) b` holds if and only if
`(a, b, k) ∉ bessenrodtOnoColoredExceptions`. -/
theorem weightedPartitionCount_add_lt_mul_iff {a b k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : 1 < k) :
    weightedPartitionCount (fun _ ↦ k) (a + b) <
        weightedPartitionCount (fun _ ↦ k) a * weightedPartitionCount (fun _ ↦ k) b ↔
      (a, b, k) ∉ bessenrodtOnoColoredExceptions := by
  refine ⟨fun hlt hmem ↦ ?_, weightedPartitionCount_add_lt_mul ha hb hk⟩
  rw [mem_bessenrodtOnoColoredExceptions] at hmem
  rcases hmem with h | h | h | h | h | h <;>
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [← weightedPartitionCompute_eq] at hlt
    revert hlt
    decide

/-- **Chern--Fu--Tang Bessenrodt--Ono inequality** for the canonical `k`-colored partition carrier
`ColoredPartition (fun _ ↦ k)`: for all integers `1 ≤ a`, `1 ≤ b`, and `1 < k` with
`(a, b, k) ∉ bessenrodtOnoColoredExceptions`,
`Fintype.card (ColoredPartition (fun _ ↦ k) (a + b)) <
  Fintype.card (ColoredPartition (fun _ ↦ k) a) * Fintype.card (ColoredPartition (fun _ ↦ k) b)`. -/
theorem card_coloredPartition_add_lt_mul {a b k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : 1 < k)
    (hne : (a, b, k) ∉ bessenrodtOnoColoredExceptions) :
    Fintype.card (ColoredPartition (fun _ ↦ k) (a + b)) <
      Fintype.card (ColoredPartition (fun _ ↦ k) a) *
        Fintype.card (ColoredPartition (fun _ ↦ k) b) := by
  simp only [card_coloredPartition]
  exact weightedPartitionCount_add_lt_mul ha hb hk hne

/-- Biconditional **Chern--Fu--Tang Bessenrodt--Ono inequality** for the canonical `k`-colored
partition carrier `ColoredPartition (fun _ ↦ k)` (`1 ≤ a`, `1 ≤ b`, `1 < k`). -/
theorem card_coloredPartition_add_lt_mul_iff {a b k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : 1 < k) :
    Fintype.card (ColoredPartition (fun _ ↦ k) (a + b)) <
        Fintype.card (ColoredPartition (fun _ ↦ k) a) *
          Fintype.card (ColoredPartition (fun _ ↦ k) b) ↔
      (a, b, k) ∉ bessenrodtOnoColoredExceptions := by
  simp only [card_coloredPartition]
  exact weightedPartitionCount_add_lt_mul_iff ha hb hk

/-! ### Section 5: Joint Intended-Domain Non-Vacuity and Sharpness Witnesses -/

/-- Joint intended-domain non-vacuity and sharpness witness for ordinary, colored, and polynomized
Bessenrodt--Ono and Turán inequalities certifying:
1. the ordinary partition Bessenrodt--Ono inequality at `(a, b) = (5, 5)`,
2. the `k`-colored partition Bessenrodt--Ono inequality at admissible `(3, 2, 2)` and its failure at
   the exceptional triple `(1, 1, 3)`,
3. polynomized log-superadditivity at `(2, 1)`, `x = 5 / 2 > 2` and root sharpness at `x = 2`,
4. polynomized log-superadditivity strictly inside the interval `(9 / 5, 2)` at `(3, 2)`,
   `x = 19 / 10` together with sharpness of `4 < a + b` at `(3, 1)`, `x = 19 / 10`, and
5. exact values and strict interval bounds for `dArcaisBessenrodtOnoLargestRoot` and
   `dArcaisTuranLargestRoot`. -/
theorem exists_heimNeuhauser_main_witness :
    Fintype.card (10 : ℕ).Partition <
        Fintype.card (5 : ℕ).Partition * Fintype.card (5 : ℕ).Partition ∧
      Fintype.card (ColoredPartition (fun _ ↦ 2) 5) <
        Fintype.card (ColoredPartition (fun _ ↦ 2) 3) *
          Fintype.card (ColoredPartition (fun _ ↦ 2) 2) ∧
      ¬ (Fintype.card (ColoredPartition (fun _ ↦ 3) 2) <
          Fintype.card (ColoredPartition (fun _ ↦ 3) 1) *
            Fintype.card (ColoredPartition (fun _ ↦ 3) 1)) ∧
      (dArcais ℝ 3).eval (5 / 2) < (dArcais ℝ 2).eval (5 / 2) * (dArcais ℝ 1).eval (5 / 2) ∧
      (dArcaisBessenrodtOno ℝ 2 1).eval 2 = 0 ∧
      (dArcais ℝ 5).eval (19 / 10) <
        (dArcais ℝ 3).eval (19 / 10) * (dArcais ℝ 2).eval (19 / 10) ∧
      (dArcaisBessenrodtOno ℝ 3 1).eval (19 / 10) < 0 ∧
      dArcaisBessenrodtOnoLargestRoot 1 1 = 3 ∧
      dArcaisBessenrodtOnoLargestRoot 3 1 = 2 ∧
      dArcaisBessenrodtOnoLargestRoot 3 2 < 9 / 5 ∧
      2 < dArcaisTuranLargestRoot 6 4 ∧
      dArcaisTuranLargestRoot 6 4 < 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
    dArcaisBessenrodtOnoLargestRoot_one_one,
    dArcaisBessenrodtOnoLargestRoot_three_one,
    dArcaisBessenrodtOnoLargestRoot_lt_nine_fifths (by decide) (by decide) (by decide),
    two_lt_dArcaisTuranLargestRoot_six_four,
    dArcaisTuranLargestRoot_six_four_lt_three⟩
  · exact card_add_lt_mul (a := 5) (b := 5) (by decide) (by decide) (by decide)
  · exact card_coloredPartition_add_lt_mul (a := 3) (b := 2) (k := 2)
      (by decide) (by decide) (by decide) (by decide)
  · rw [card_coloredPartition_add_lt_mul_iff (a := 1) (b := 1) (k := 3)
      (by decide) (by decide) (by decide)]
    decide
  · exact eval_dArcais_add_lt_mul_of_two_lt (a := 2) (b := 1) (x := 5 / 2)
      (by decide) (by decide) (by decide) (by norm_num)
  · exact eval_dArcaisBessenrodtOno_two_table.2.2.2.2.1
  · exact eval_dArcais_add_lt_mul_of_nine_fifths_lt (a := 3) (b := 2) (x := 19 / 10)
      (by decide) (by decide) (by decide) (by norm_num)
  · exact eval_dArcaisBessenrodtOno_three_one_neg_of_pos_of_lt_two (by norm_num) (by norm_num)

end Papers.arxiv_2108_00191
