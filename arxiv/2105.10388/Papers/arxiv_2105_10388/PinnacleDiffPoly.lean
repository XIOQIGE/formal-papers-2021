module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Domagalski, Jinting Liang, Quinn
   Minnich, Bruce E. Sagan, Jamie Schmidt, Alexander Sietsema, "Pinnacle set properties",
   arXiv:2105.10388, https://arxiv.org/abs/2105.10388, DOI:
   https://doi.org/10.1016/j.disc.2022.112882. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Papers.arxiv_2105_10388.Defs

import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Field

/-!
# Finite-Difference Polynomial for Pinnacle Sets with Prescribed Maximum

Construction and finite-difference properties of the rational polynomial `p_d(m)` interpolating
`pinnacleMaxCardCount m d` under standard Lean axioms:

- Rational polynomial `Papers.arxiv_2105_10388.pinnacleDiffPoly` (`p_d(X)`) and integer
  evaluation `Papers.arxiv_2105_10388.pinnacleDiffEval` (`p_d(m)`), with degree `d - 1` for
  `2 ≤ d` (`Papers.arxiv_2105_10388.natDegree_pinnacleDiffPoly`).
- Forward-difference identity `fwdDiff 1 (pinnacleDiffEval d) = pinnacleDiffEval (d - 1)` for
  `3 ≤ d` (`Papers.arxiv_2105_10388.fwdDiff_pinnacleDiffEval`), rational binomial-coefficient
  representation for `2 ≤ d` and `2 ≤ m`
  (`Papers.arxiv_2105_10388.pinnacleDiffEval_eq_choose_rat`), and Catalan boundary value
  `pinnacleDiffEval d (2 * d + 1) = catalan d` for `2 ≤ d`
  (`Papers.arxiv_2105_10388.pinnacleDiffEval_two_mul_add_one`).
- Sharp `d = 1, 2` boundary witnesses (`Papers.arxiv_2105_10388.natDegree_pinnacleDiffPoly_one`,
  `Papers.arxiv_2105_10388.natDegree_pinnacleDiffPoly_one_ne`,
  `Papers.arxiv_2105_10388.fwdDiff_pinnacleDiffEval_two_three_ne`,
  `Papers.arxiv_2105_10388.fwdDiff_pinnacleDiffEval_two_ne`,
  `Papers.arxiv_2105_10388.pinnacleDiffEval_one_three_ne_catalan`).

## Main declarations

- `Papers.arxiv_2105_10388.pinnacleDiffPoly`,
  `Papers.arxiv_2105_10388.pinnacleDiffEval`,
  `Papers.arxiv_2105_10388.pinnacleDiffEval_apply`,
  `Papers.arxiv_2105_10388.natDegree_pinnacleDiffPoly`.
- `Papers.arxiv_2105_10388.fwdDiff_pinnacleDiffEval`,
  `Papers.arxiv_2105_10388.pinnacleDiffEval_eq_choose_rat`,
  `Papers.arxiv_2105_10388.pinnacleDiffEval_two_mul_add_one`.
- `Papers.arxiv_2105_10388.natDegree_pinnacleDiffPoly_one`,
  `Papers.arxiv_2105_10388.natDegree_pinnacleDiffPoly_one_ne`,
  `Papers.arxiv_2105_10388.fwdDiff_pinnacleDiffEval_two_three_ne`,
  `Papers.arxiv_2105_10388.fwdDiff_pinnacleDiffEval_two_ne`,
  `Papers.arxiv_2105_10388.pinnacleDiffEval_one_three_ne_catalan`.

## Source correspondence

`main.tex`:
- Section 3 (``, lines 913–920): `pinnacleDiffPoly`, `pinnacleDiffEval`,
  `pinnacleDiffEval_apply`, and `natDegree_pinnacleDiffPoly`.
- Section 3 (``, lines 924–954): `fwdDiff_pinnacleDiffEval`,
  `pinnacleDiffEval_eq_choose_rat`, and `pinnacleDiffEval_two_mul_add_one`.

## Formalization Notes

In `main.tex` lines 917–954, the displayed product formula
`p_d(m) = \frac{m - 2d + 1}{(d - 1)!} \prod_{i=2}^{d-1} (m - i)` omits the `(m - 1)` denominator
cancellation at `d = 1`: the empty product `\prod_{i=2}^{0} (m - i) = 1` gives `p_1(m) = m - 1`
(degree `1`) rather than `1` (degree `0`), while `p_2(m) = m - 3`. Consequently:
1. At `d = 1`, `(pinnacleDiffPoly 1).natDegree = 1 ≠ 0 = 1 - 1`
   (`Papers.arxiv_2105_10388.natDegree_pinnacleDiffPoly_one`,
   `Papers.arxiv_2105_10388.natDegree_pinnacleDiffPoly_one_ne`), and the degree identity
   `(pinnacleDiffPoly d).natDegree = d - 1` holds sharply for `2 ≤ d`
   (`Papers.arxiv_2105_10388.natDegree_pinnacleDiffPoly`).
2. In `` (lines 924–934), at `d = 2`, `\Delta p_2(m) = 1 \neq m - 1 = p_1(m)`
   (`Papers.arxiv_2105_10388.fwdDiff_pinnacleDiffEval_two_three_ne`,
   `Papers.arxiv_2105_10388.fwdDiff_pinnacleDiffEval_two_ne`), and at `d = 1`,
   `p_1(3) = 2 \neq 1 = C_1` (`Papers.arxiv_2105_10388.pinnacleDiffEval_one_three_ne_catalan`);
   the sharp domains are `3 ≤ d` for `\Delta p_d = p_{d-1}`
   (`Papers.arxiv_2105_10388.fwdDiff_pinnacleDiffEval`) and `2 ≤ d` for `p_d(2d + 1) = C_d`
   (`Papers.arxiv_2105_10388.pinnacleDiffEval_two_mul_add_one`).
-/

@[expose] public section

namespace Papers.arxiv_2105_10388

section PinnacleDiffPoly

open Polynomial

/-- The rational polynomial
`p_d(X) = ((d - 1)!)⁻¹ * (X - (2d - 1)) * ∏ i ∈ Finset.Icc 2 (d - 1), (X - i)` interpolating
`pinnacleMaxCardCount m d` for `2 ≤ d` and `2 * d < m`. -/
noncomputable def pinnacleDiffPoly (d : ℕ) : Polynomial ℚ :=
  C (((d - 1).factorial : ℚ)⁻¹) * (X - C (2 * (d : ℚ) - 1)) *
    ∏ i ∈ Finset.Icc 2 (d - 1), (X - C (i : ℚ))

theorem pinnacleDiffPoly_def (d : ℕ) :
    pinnacleDiffPoly d =
      C (((d - 1).factorial : ℚ)⁻¹) * (X - C (2 * (d : ℚ) - 1)) *
        ∏ i ∈ Finset.Icc 2 (d - 1), (X - C (i : ℚ)) := rfl

/-- Evaluation `p_d(m)` of `pinnacleDiffPoly d` at `m : ℕ` in `ℚ`. -/
noncomputable def pinnacleDiffEval (d m : ℕ) : ℚ :=
  (pinnacleDiffPoly d).eval (m : ℚ)

theorem pinnacleDiffEval_def (d m : ℕ) :
    pinnacleDiffEval d m = (pinnacleDiffPoly d).eval (m : ℚ) := rfl

@[simp, grind =]
theorem pinnacleDiffEval_apply (d m : ℕ) :
    pinnacleDiffEval d m =
      ((m : ℚ) - 2 * (d : ℚ) + 1) / ((d - 1).factorial : ℚ) *
        ∏ i ∈ Finset.Icc 2 (d - 1), ((m : ℚ) - (i : ℚ)) := by
  rw [pinnacleDiffEval_def, pinnacleDiffPoly_def, eval_mul, eval_mul, eval_C, eval_sub, eval_X,
    eval_C, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  ring

/-- For `2 ≤ d`, `pinnacleDiffPoly d` has degree `d - 1`. -/
theorem natDegree_pinnacleDiffPoly {d : ℕ} (hd : 2 ≤ d) :
    (pinnacleDiffPoly d).natDegree = d - 1 := by
  have hc : (((d - 1).factorial : ℚ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d - 1)))
  have hmon₁ : (X - C (2 * (d : ℚ) - 1)).Monic := monic_X_sub_C _
  have hmon₂ : (∏ i ∈ Finset.Icc 2 (d - 1), (X - C (i : ℚ))).Monic :=
    monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _
  rw [pinnacleDiffPoly_def, mul_assoc, natDegree_C_mul hc, hmon₁.natDegree_mul hmon₂,
    natDegree_X_sub_C, natDegree_prod_of_monic (h := fun i _ ↦ monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
  omega

/-- At `d = 1`, the empty product `∏ i ∈ Finset.Icc 2 0, (X - i) = 1` leaves `pinnacleDiffPoly 1 =
X - 1` of degree `1`. -/
theorem natDegree_pinnacleDiffPoly_one :
    (pinnacleDiffPoly 1).natDegree = 1 := by
  have hp : pinnacleDiffPoly 1 = X - C 1 := by
    rw [pinnacleDiffPoly_def]
    have hemp : Finset.Icc (2 : ℕ) (1 - 1) = ∅ := by decide
    have h21 : 2 * ((1 : ℕ) : ℚ) - 1 = 1 := by norm_num
    rw [hemp, h21]
    simp
  rw [hp, natDegree_X_sub_C]

/-- Boundary disproof at `d = 1`: `(pinnacleDiffPoly 1).natDegree ≠ 1 - 1`. -/
theorem natDegree_pinnacleDiffPoly_one_ne :
    (pinnacleDiffPoly 1).natDegree ≠ 1 - 1 := by
  rw [natDegree_pinnacleDiffPoly_one]
  decide

/-- Concrete boundary disproof for `\Delta p_2 = p_1` at `m = 3`:
`fwdDiff 1 (pinnacleDiffEval 2) 3 = 1 ≠ 2 = pinnacleDiffEval 1 3`. -/
theorem fwdDiff_pinnacleDiffEval_two_three_ne :
    fwdDiff 1 (pinnacleDiffEval 2) 3 ≠ pinnacleDiffEval 1 3 := by
  have hemp₂ : Finset.Icc (2 : ℕ) (2 - 1) = ∅ := by decide
  have hemp₁ : Finset.Icc (2 : ℕ) (1 - 1) = ∅ := by decide
  simp only [fwdDiff, pinnacleDiffEval_apply, hemp₂, hemp₁, Finset.prod_empty]
  norm_num

/-- Boundary disproof at `d = 2`: `fwdDiff 1 (pinnacleDiffEval 2) ≠ pinnacleDiffEval 1`. -/
theorem fwdDiff_pinnacleDiffEval_two_ne :
    fwdDiff 1 (pinnacleDiffEval 2) ≠ pinnacleDiffEval 1 := fun h ↦
  fwdDiff_pinnacleDiffEval_two_three_ne (congrFun h 3)

/-- Boundary disproof at `d = 1`: `pinnacleDiffEval 1 (2 * 1 + 1) = 2 ≠ 1 = catalan 1`. -/
theorem pinnacleDiffEval_one_three_ne_catalan :
    pinnacleDiffEval 1 (2 * 1 + 1) ≠ (catalan 1 : ℚ) := by
  have hemp₁ : Finset.Icc (2 : ℕ) (1 - 1) = ∅ := by decide
  simp only [pinnacleDiffEval_apply, hemp₁, Finset.prod_empty, catalan_one]
  norm_num

private lemma prod_Icc_two_add_one_sub (k m : ℕ) :
    ∏ i ∈ Finset.Icc 2 (k + 2), ((m : ℚ) + 1 - (i : ℚ)) =
      ((m : ℚ) - 1) * ∏ j ∈ Finset.Icc 2 (k + 1), ((m : ℚ) - (j : ℚ)) := by
  induction k with
  | zero =>
    have h₁ : Finset.Icc (2 : ℕ) 2 = {2} := by decide
    have h₂ : Finset.Icc (2 : ℕ) 1 = ∅ := by decide
    rw [h₁, h₂, Finset.prod_singleton, Finset.prod_empty]
    ring
  | succ k ih =>
    have hsplit₁ : Finset.Icc 2 (k + 3) = insert (k + 3) (Finset.Icc 2 (k + 2)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit₂ : Finset.Icc 2 (k + 2) = insert (k + 2) (Finset.Icc 2 (k + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot₁ : k + 3 ∉ Finset.Icc 2 (k + 2) := by simp [Finset.mem_Icc]
    have hnot₂ : k + 2 ∉ Finset.Icc 2 (k + 1) := by simp [Finset.mem_Icc]
    rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega,
      hsplit₁, Finset.prod_insert hnot₁, ih, hsplit₂, Finset.prod_insert hnot₂]
    push_cast
    ring

private lemma prod_Icc_two_succ (k m : ℕ) :
    ∏ i ∈ Finset.Icc 2 (k + 2), ((m : ℚ) - (i : ℚ)) =
      ((m : ℚ) - ((k + 2 : ℕ) : ℚ)) * ∏ j ∈ Finset.Icc 2 (k + 1), ((m : ℚ) - (j : ℚ)) := by
  have hsplit : Finset.Icc 2 (k + 2) = insert (k + 2) (Finset.Icc 2 (k + 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : k + 2 ∉ Finset.Icc 2 (k + 1) := by simp [Finset.mem_Icc]
  rw [hsplit, Finset.prod_insert hnot]

/-- Forward difference of `pinnacleDiffEval`: for `3 ≤ d`,
`fwdDiff 1 (pinnacleDiffEval d) = pinnacleDiffEval (d - 1)`. -/
theorem fwdDiff_pinnacleDiffEval {d : ℕ} (hd : 3 ≤ d) :
    fwdDiff 1 (pinnacleDiffEval d) = pinnacleDiffEval (d - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  ext m
  simp only [fwdDiff, pinnacleDiffEval_apply]
  rw [show 3 + k - 1 = k + 2 by omega, show k + 2 - 1 = k + 1 by omega,
     Nat.cast_add, Nat.cast_one, prod_Icc_two_add_one_sub k m, prod_Icc_two_succ k m,
    Nat.factorial_succ (k + 1)]
  have hfac : ((k + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk2 : ((k : ℚ) + 2) ≠ 0 := by positivity
  push_cast
  field

private lemma cast_descFactorial_eq_prod_range (n r : ℕ) :
    (n.descFactorial r : ℚ) = ∏ j ∈ Finset.range r, ((n : ℚ) - (j : ℚ)) := by
  rcases lt_or_ge n r with hlt | hge
  · rw [Nat.descFactorial_of_lt hlt, Nat.cast_zero,
      Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (sub_self _)]
  · rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ n := (Finset.mem_range.mp hj).le.trans hge
    rw [Nat.cast_sub hj_le]

private lemma mul_prod_Icc_two_eq_prod_range {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ((m : ℚ) - 1) * ∏ i ∈ Finset.Icc 2 (k + 1), ((m : ℚ) - (i : ℚ)) =
      ∏ j ∈ Finset.range (k + 1), (((m - 1 : ℕ) : ℚ) - (j : ℚ)) := by
  induction k with
  | zero =>
    have hemp : Finset.Icc (2 : ℕ) 1 = ∅ := by decide
    rw [hemp, Finset.prod_empty, mul_one, Finset.prod_range_one, Nat.cast_zero, sub_zero,
      Nat.cast_sub hm, Nat.cast_one]
  | succ k ih =>
    have hsplit : Finset.Icc 2 (k + 2) = insert (k + 2) (Finset.Icc 2 (k + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 2 ∉ Finset.Icc 2 (k + 1) := by simp [Finset.mem_Icc]
    rw [show k + 1 + 1 = k + 2 by omega, hsplit, Finset.prod_insert hnot,
      Finset.prod_range_succ, ← ih, Nat.cast_sub hm]
    push_cast
    ring

/-- For `2 ≤ d` and `2 ≤ m`, `pinnacleDiffEval d m` equals the rational binomial expression
`((m - 2d + 1) / (m - 1)) * (m - 1).choose (d - 1)`. -/
theorem pinnacleDiffEval_eq_choose_rat {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) :
    pinnacleDiffEval d m =
      ((m : ℚ) - 2 * (d : ℚ) + 1) / ((m : ℚ) - 1) * ((m - 1).choose (d - 1) : ℚ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  have hm₁ : 1 ≤ m := by omega
  have hm_ne : (m : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ (m : ℚ) := Nat.ofNat_le_cast.mpr hm
    linarith
  have hfac_ne : ((k + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hprod := mul_prod_Icc_two_eq_prod_range hm₁ k
  rw [← cast_descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul] at hprod
  rw [pinnacleDiffEval_apply, show 2 + k - 1 = k + 1 by omega]
  apply mul_left_cancel₀ hm_ne
  calc
    ((m : ℚ) - 1) * (((m : ℚ) - 2 * ↑(2 + k) + 1) / ↑(k + 1).factorial *
        ∏ i ∈ Finset.Icc 2 (k + 1), ((m : ℚ) - ↑i))
        = (((m : ℚ) - 2 * ↑(2 + k) + 1) / ↑(k + 1).factorial) *
            (((m : ℚ) - 1) * ∏ i ∈ Finset.Icc 2 (k + 1), ((m : ℚ) - ↑i)) := by ring
    _ = (((m : ℚ) - 2 * ↑(2 + k) + 1) / ↑(k + 1).factorial) *
          (↑(k + 1).factorial * ↑((m - 1).choose (k + 1))) := by rw [hprod]
    _ = ((m : ℚ) - 1) * (((m : ℚ) - 2 * ↑(2 + k) + 1) / ((m : ℚ) - 1) *
          ↑((m - 1).choose (k + 1))) := by field

/-- For `2 ≤ d`, evaluating `pinnacleDiffEval d` at `2 * d + 1` yields the `d`-th Catalan number
`catalan d`. -/
theorem pinnacleDiffEval_two_mul_add_one {d : ℕ} (hd : 2 ≤ d) :
    pinnacleDiffEval d (2 * d + 1) = (catalan d : ℚ) := by
  rw [pinnacleDiffEval_eq_choose_rat hd (by omega), show 2 * d + 1 - 1 = 2 * d by omega]
  have habs : (2 * d).choose d * d = (2 * d).choose (d - 1) * (d + 1) := by
    have h := Nat.choose_succ_right_eq (2 * d) (d - 1)
    rwa [show d - 1 + 1 = d by omega, show 2 * d - (d - 1) = d + 1 by omega] at h
  have hcat : (2 * d).choose (d - 1) = d * catalan d := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos d)
    rw [Nat.succ_eq_add_one, ← habs, ← Nat.centralBinom_eq_two_mul_choose,
      ← succ_mul_catalan_eq_centralBinom]
    ring
  rw [hcat]
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field

end PinnacleDiffPoly

end Papers.arxiv_2105_10388
