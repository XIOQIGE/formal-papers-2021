module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahbaz Ali, Raúl M. Falcón, Muhammad
   Khalid Mahmood, "Local fractional metric dimension of rotationally symmetric planar graphs
   arisen from planar chorded cycles", arXiv:2105.07808 (v1), https://arxiv.org/abs/2105.07808.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07808.Preliminaries
public import Papers.arxiv_2105_07808.Coalescence
public import Papers.arxiv_2105_07808.StripRepresentations
public import Papers.arxiv_2105_07808.ChordedCycles
public import Papers.arxiv_2105_07808.PentagonalEngine

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local Fractional Metric Dimension of Pentagonal Rotationally Symmetric Planar Graphs

Formalizes Section 4.1 (``) and the pentagonal rows of Table 8 (``) of
Shahbaz Ali, Raúl M. Falcón, and Muhammad Khalid Mahmood, *"Local fractional metric dimension of
rotationally symmetric planar graphs arisen from planar chorded cycles"*, `arXiv:2105.07808v1`,
in Lean with standard Lean axioms on canonical `SimpleGraph` carriers from `Mathlib`,
`Preliminaries`, `Coalescence`, `StripRepresentations`, `ChordedCycles`, and `PentagonalEngine`.

## Main declarations

* **Minimum local resolving neighborhood cardinalities ($\ell(\mathcal{G}^m(P_i))$)**:
  `minLocalResolvingCard_rotSymm_pent1`, `two_mul_minLocalResolvingCard_rotSymm_pent2`,
  `minLocalResolvingCard_rotSymm_pent2`, `two_mul_minLocalResolvingCard_rotSymm_pent3`,
  `minLocalResolvingCard_rotSymm_pent3`, `card_resolvingFinset_pent3_four_five_even`,
  `two_mul_minLocalResolvingCard_rotSymm_pent4`, `minLocalResolvingCard_rotSymm_pent4`,
  `two_mul_minLocalResolvingCard_rotSymm_pent5`, `minLocalResolvingCard_rotSymm_pent5`,
  `two_mul_minLocalResolvingCard_rotSymm_pent6`, `minLocalResolvingCard_rotSymm_pent6`,
  `minLocalResolvingCard_rotSymm_pent`.
* **Local fractional metric dimension upper bounds and exact small-$m$ values**:
  `localFracMetricDim_rotSymm_pent_even_le`, `localFracMetricDim_rotSymm_pent2_two`,
  `localFracMetricDim_rotSymm_pent4_two`, `localFracMetricDim_rotSymm_pent6_two`,
  `localFracMetricDim_rotSymm_pent1_le`, `localFracMetricDim_rotSymm_pent1_le_sharp`,
  `localFracMetricDim_rotSymm_pent2_le`, `localFracMetricDim_rotSymm_pent3_le`,
  `localFracMetricDim_rotSymm_pent4_le`, `localFracMetricDim_rotSymm_pent5_le`,
  `localFracMetricDim_rotSymm_pent6_le`, `localFracMetricDim_rotSymm_pent456_le`,
  `localFracMetricDim_rotSymm_pent_le`.
* **Table 8 pentagonal asymptotic bounds (``)**:
  `localFracMetricDim_rotSymm_pent_bounded_le_two`,
  `localFracMetricDim_rotSymm_pent_upperBound_tendsto_two`.
* **Discrepancy witnesses**:
  `card_resolvingFinset_pent3_four_five_eight_ne`,
  `minLocalResolvingCard_rotSymm_pent1_three`, `minLocalResolvingCard_rotSymm_pent1_three_ne`,
  `minLocalResolvingCard_rotSymm_pent2_four_real_ne`,
  `minLocalResolvingCard_rotSymm_pent3_two`, `minLocalResolvingCard_rotSymm_pent3_two_ne`,
  `minLocalResolvingCard_rotSymm_pent3_three`, `minLocalResolvingCard_rotSymm_pent3_three_ne`,
  `minLocalResolvingCard_rotSymm_pent4_two`, `minLocalResolvingCard_rotSymm_pent4_two_real_ne`,
  `minLocalResolvingCard_rotSymm_pent4_four_real_ne`,
  `minLocalResolvingCard_rotSymm_pent6_two`, `minLocalResolvingCard_rotSymm_pent6_two_real_ne`,
  `minLocalResolvingCard_rotSymm_pent6_three`, `minLocalResolvingCard_rotSymm_pent6_three_ne`,
  `minLocalResolvingCard_rotSymm_pent6_four_real_ne`,
  `localFracMetricDim_rotSymm_pent6_two_gt_formula`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2105.07808v1`):
* `` (Section 4.1): pentagonal families $\mathcal{G}^m(P_1), \dots,
  \mathcal{G}^m(P_6)$.
* ``: `localFracMetricDim_rotSymm_pent_even_le`, plus the correction on
  $\mathcal{G}^m(P_3)$ (`card_resolvingFinset_pent3_four_five_even`,
  `card_resolvingFinset_pent3_four_five_eight_ne`).
* ``, ``, ``: exact $\ell(\mathcal{G}^m(P_i))$ formulas
  and resolving-neighborhood cardinality tables for all $m \ge 2$ and $1 \le i \le 6$.
* ``: upper bounds on $\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^m(P_i))$ and exact
  values at $m = 2$ for $P_2, P_4, P_6$.
* `` (Table 8): uniform upper bound `≤ 2` and asymptotic upper-bound limit `→ 2` for
  $P_2, \dots, P_6$.

## Formalization Notes

In `arXiv:2105.07808v1` (`main.tex`):
* `` (Proposition 4.2(1)): states $\ell(\mathcal{G}^m(P_1)) = m + 2$ for $m \in
  \{2, 3\}$; at $m = 3$ the actual value is $2m = 6 \neq 5$
  (`minLocalResolvingCard_rotSymm_pent1_three`, `minLocalResolvingCard_rotSymm_pent1_three_ne`).
* `` (Proposition 4.2(2)): states $\ell(\mathcal{G}^m(P_2)) = \frac{3m+3}{2}$ for all
  $m \ge 2$, which is non-integral for even $m$ (e.g. $7 \neq \frac{15}{2}$ at $m = 4$,
  `minLocalResolvingCard_rotSymm_pent2_four_real_ne`); the value for even $m$ is $\frac{3m+2}{2}$.
* `` (Proposition 4.2(3)): states $\ell(\mathcal{G}^2(P_3)) = 3$ and
  $\ell(\mathcal{G}^3(P_3)) = 5$, whereas the edge $v_4^1 v_4^2$ has resolving neighborhood
  cardinality $2$ at $m = 2$ (`minLocalResolvingCard_rotSymm_pent3_two_ne`) and $4$ at $m = 3$
  (`minLocalResolvingCard_rotSymm_pent3_three_ne`).
* `` (Proposition 4.2(4)): states
  $\ell(\mathcal{G}^m(P_4)) = \ell(\mathcal{G}^m(P_6)) = 5$ if $m = 3$ and $\frac{3m+3}{2}$
  otherwise. In fact $\ell(\mathcal{G}^2(P_4)) = 3 \neq \frac{9}{2}$,
  $\ell(\mathcal{G}^2(P_6)) = 2 \neq \frac{9}{2}$, $\ell(\mathcal{G}^3(P_6)) = 4 \neq 5$, and for
  even $m \ge 4$ both equal $\frac{3m+2}{2}$ rather than $\frac{3m+3}{2}$
  (`minLocalResolvingCard_rotSymm_pent4_two_real_ne`,
  `minLocalResolvingCard_rotSymm_pent6_three_ne`,
  `minLocalResolvingCard_rotSymm_pent6_four_real_ne`).
* `` (Theorem 4.3(4)): assigns upper bound $2$ only to $(i, m) = (5, 2)$, placing
  $(i, m) = (6, 2)$ in the "otherwise" branch $\frac{6m}{3m+2} = \frac{3}{2}$, even though its
  proof computes $\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^2(P_6)) = 2 > \frac{3}{2}$
  (`localFracMetricDim_rotSymm_pent6_two_gt_formula`). Including $(i, m) = (6, 2)$ in the $m = 2$
  branch restores validity (`localFracMetricDim_rotSymm_pent456_le`).
-/

public section

namespace Papers.arxiv_2105_07808

/-! ### 1. Exact Minimum Local Resolving Neighborhood Cardinalities -/

private def pentMinCardFormula (i : Fin 6) (m : ℕ) : ℕ :=
  match i.val with
  | 0 => if m = 2 then 4 else if m = 3 then 6 else 8
  | 1 => (3 * m + 2 + m % 2) / 2
  | 2 => if m = 2 then 2 else if m = 3 then 4
         else if m % 2 = 1 then (3 * m + 5) / 2 else (3 * m + 4) / 2
  | 3 => if m = 2 then 3 else if m = 3 then 5
         else if m % 2 = 1 then (3 * m + 3) / 2 else (3 * m + 2) / 2
  | 4 => if m = 2 then 3 else if m = 3 then 5
         else if m % 2 = 1 then (3 * m + 3) / 2 else (3 * m + 2) / 2
  | _ => if m = 2 then 2 else if m = 3 then 4
         else if m % 2 = 1 then (3 * m + 3) / 2 else (3 * m + 2) / 2

private lemma minLocalResolvingCard_rotSymm_pent1_eq {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph pentChordedCycle1 m).minLocalResolvingCard =
      if m = 2 then 4 else if m = 3 then 6 else 8 := by
  rw [← pentChordedCycle_zero]
  refine minLocalResolvingCard_rotSymm_pent_of_table 0 (pentMinCardFormula 0) 0 8 8 ?_ (by decide)
    (by decide) hm
  intro q₀ r hr; simp only [pentMinCardFormula, Fin.val_zero]; split_ifs <;> omega

/-- Minimum local resolving neighborhood cardinality of $\mathcal{G}^m(P_1)$ (`m ≥ 2`).
Sharper than the source statement at `m = 3`, where $\ell(\mathcal{G}^3(P_1)) = 6 \neq 5$. -/
theorem minLocalResolvingCard_rotSymm_pent1 {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph pentChordedCycle1 m).minLocalResolvingCard =
      if m = 2 then 4 else if m = 3 then 6 else 8 :=
  minLocalResolvingCard_rotSymm_pent1_eq hm

/-- Exact value witness $\ell(\mathcal{G}^3(P_1)) = 6$. -/
theorem minLocalResolvingCard_rotSymm_pent1_three :
    (rotSymmGraph pentChordedCycle1 3).minLocalResolvingCard = 6 := by
  rw [minLocalResolvingCard_rotSymm_pent1 (by decide)]; decide

/-- Refutation witness for the source claim $\ell(\mathcal{G}^3(P_1)) = 3 + 2$. -/
theorem minLocalResolvingCard_rotSymm_pent1_three_ne :
    (rotSymmGraph pentChordedCycle1 3).minLocalResolvingCard ≠ 3 + 2 := by
  rw [minLocalResolvingCard_rotSymm_pent1_three]; decide

private lemma minLocalResolvingCard_rotSymm_pent2_eq {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph pentChordedCycle2 m).minLocalResolvingCard = (3 * m + 2 + m % 2) / 2 := by
  rw [← pentChordedCycle_one]
  refine minLocalResolvingCard_rotSymm_pent_of_table 1 (pentMinCardFormula 1) 3 16 18 ?_
    (by decide) (by decide) hm
  intro q₀ r hr; simp only [pentMinCardFormula, Fin.val_one]
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · simp; ring_nf; omega
  · simp only [one_ne_zero, ↓reduceIte]; omega

/-- Twice the minimum local resolving neighborhood cardinality of $\mathcal{G}^m(P_2)$
(`m ≥ 2`). -/
theorem two_mul_minLocalResolvingCard_rotSymm_pent2 {m : ℕ} (hm : 2 ≤ m) :
    2 * (rotSymmGraph pentChordedCycle2 m).minLocalResolvingCard = 3 * m + 2 + m % 2 := by
  rw [minLocalResolvingCard_rotSymm_pent2_eq hm]; omega

/-- Minimum local resolving neighborhood cardinality of $\mathcal{G}^m(P_2)$ (`m ≥ 2`). -/
theorem minLocalResolvingCard_rotSymm_pent2 {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph pentChordedCycle2 m).minLocalResolvingCard = (3 * m + 2 + m % 2) / 2 :=
  minLocalResolvingCard_rotSymm_pent2_eq hm

/-- Refutation witness at `m = 4`: the paper's formula `(3 * 4 + 3) / 2` is not an integer. -/
theorem minLocalResolvingCard_rotSymm_pent2_four_real_ne :
    ((rotSymmGraph pentChordedCycle2 4).minLocalResolvingCard : ℝ) ≠ (3 * 4 + 3) / 2 := by
  rw [minLocalResolvingCard_rotSymm_pent2 (by decide)]; norm_num

private lemma minLocalResolvingCard_rotSymm_pent3_eq {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph pentChordedCycle3 m).minLocalResolvingCard =
      if m = 2 then 2 else if m = 3 then 4
      else if m % 2 = 1 then (3 * m + 5) / 2 else (3 * m + 4) / 2 := by
  rw [← pentChordedCycle_two]
  refine minLocalResolvingCard_rotSymm_pent_of_table 2 (pentMinCardFormula 2) 3 17 19 ?_
    (by decide) (by decide) hm
  intro q₀ r hr; simp only [pentMinCardFormula, Fin.val_two]
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · split_ifs <;> omega
  · simp only [one_ne_zero, ↓reduceIte]; split_ifs <;> omega

/-- Twice the minimum local resolving neighborhood cardinality of $\mathcal{G}^m(P_3)$
(`m ≥ 4`). -/
theorem two_mul_minLocalResolvingCard_rotSymm_pent3 {m : ℕ} (hm : 4 ≤ m) :
    2 * (rotSymmGraph pentChordedCycle3 m).minLocalResolvingCard =
      if m % 2 = 1 then 3 * m + 5 else 3 * m + 4 := by
  rw [minLocalResolvingCard_rotSymm_pent3_eq (by omega)]
  split_ifs <;> omega

/-- Minimum local resolving neighborhood cardinality of $\mathcal{G}^m(P_3)$ (`m ≥ 2`). -/
theorem minLocalResolvingCard_rotSymm_pent3 {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph pentChordedCycle3 m).minLocalResolvingCard =
      if m = 2 then 2 else if m = 3 then 4
      else if m % 2 = 1 then (3 * m + 5) / 2 else (3 * m + 4) / 2 :=
  minLocalResolvingCard_rotSymm_pent3_eq hm

/-- Exact value witness $\ell(\mathcal{G}^2(P_3)) = 2$. -/
theorem minLocalResolvingCard_rotSymm_pent3_two :
    (rotSymmGraph pentChordedCycle3 2).minLocalResolvingCard = 2 := by
  rw [minLocalResolvingCard_rotSymm_pent3 (by decide)]; decide

/-- Refutation witness for the source claim $\ell(\mathcal{G}^2(P_3)) = 3$. -/
theorem minLocalResolvingCard_rotSymm_pent3_two_ne :
    (rotSymmGraph pentChordedCycle3 2).minLocalResolvingCard ≠ 3 := by
  rw [minLocalResolvingCard_rotSymm_pent3_two]; decide

/-- Exact value witness $\ell(\mathcal{G}^3(P_3)) = 4$. -/
theorem minLocalResolvingCard_rotSymm_pent3_three :
    (rotSymmGraph pentChordedCycle3 3).minLocalResolvingCard = 4 := by
  rw [minLocalResolvingCard_rotSymm_pent3 (by decide)]; decide

/-- Refutation witness for the source claim $\ell(\mathcal{G}^3(P_3)) = 5$. -/
theorem minLocalResolvingCard_rotSymm_pent3_three_ne :
    (rotSymmGraph pentChordedCycle3 3).minLocalResolvingCard ≠ 5 := by
  rw [minLocalResolvingCard_rotSymm_pent3_three]; decide

private lemma minLocalResolvingCard_rotSymm_pent4_eq {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph pentChordedCycle4 m).minLocalResolvingCard =
      if m = 2 then 3 else if m = 3 then 5
      else if m % 2 = 1 then (3 * m + 3) / 2 else (3 * m + 2) / 2 := by
  rw [← pentChordedCycle_three]
  refine minLocalResolvingCard_rotSymm_pent_of_table 3 (pentMinCardFormula 3) 3 16 18 ?_
    (by decide) (by decide) hm
  intro q₀ r hr; simp only [pentMinCardFormula, show (3 : Fin 6).val = 3 from rfl]
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · split_ifs <;> omega
  · simp only [one_ne_zero, ↓reduceIte]; split_ifs <;> omega

/-- Twice the minimum local resolving neighborhood cardinality of $\mathcal{G}^m(P_4)$
(`m ≥ 2`). -/
theorem two_mul_minLocalResolvingCard_rotSymm_pent4 {m : ℕ} (hm : 2 ≤ m) :
    2 * (rotSymmGraph pentChordedCycle4 m).minLocalResolvingCard =
      if m = 2 then 6 else if m = 3 then 10 else if m % 2 = 1 then 3 * m + 3 else 3 * m + 2 := by
  rw [minLocalResolvingCard_rotSymm_pent4_eq hm]
  split_ifs <;> omega

/-- Minimum local resolving neighborhood cardinality of $\mathcal{G}^m(P_4)$ (`m ≥ 2`). -/
theorem minLocalResolvingCard_rotSymm_pent4 {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph pentChordedCycle4 m).minLocalResolvingCard =
      if m = 2 then 3 else if m = 3 then 5
      else if m % 2 = 1 then (3 * m + 3) / 2 else (3 * m + 2) / 2 :=
  minLocalResolvingCard_rotSymm_pent4_eq hm

/-- Exact value witness $\ell(\mathcal{G}^2(P_4)) = 3$. -/
theorem minLocalResolvingCard_rotSymm_pent4_two :
    (rotSymmGraph pentChordedCycle4 2).minLocalResolvingCard = 3 := by
  rw [minLocalResolvingCard_rotSymm_pent4 (by decide)]; decide

/-- Refutation witness at `m = 2`: `3 ≠ (3 * 2 + 3) / 2`. -/
theorem minLocalResolvingCard_rotSymm_pent4_two_real_ne :
    ((rotSymmGraph pentChordedCycle4 2).minLocalResolvingCard : ℝ) ≠ (3 * 2 + 3) / 2 := by
  rw [minLocalResolvingCard_rotSymm_pent4_two]; norm_num

/-- Refutation witness at `m = 4`: `7 ≠ (3 * 4 + 3) / 2`. -/
theorem minLocalResolvingCard_rotSymm_pent4_four_real_ne :
    ((rotSymmGraph pentChordedCycle4 4).minLocalResolvingCard : ℝ) ≠ (3 * 4 + 3) / 2 := by
  rw [minLocalResolvingCard_rotSymm_pent4 (by decide)]; norm_num

private lemma minLocalResolvingCard_rotSymm_pent5_eq {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph pentChordedCycle5 m).minLocalResolvingCard =
      if m = 2 then 3 else if m = 3 then 5
      else if m % 2 = 1 then (3 * m + 3) / 2 else (3 * m + 2) / 2 := by
  rw [← pentChordedCycle_four]
  refine minLocalResolvingCard_rotSymm_pent_of_table 4 (pentMinCardFormula 4) 3 16 18 ?_
    (by decide) (by decide) hm
  intro q₀ r hr; simp only [pentMinCardFormula, show (4 : Fin 6).val = 4 from rfl]
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · split_ifs <;> omega
  · simp only [one_ne_zero, ↓reduceIte]; split_ifs <;> omega

/-- Twice the minimum local resolving neighborhood cardinality of $\mathcal{G}^m(P_5)$
(`m ≥ 2`). -/
theorem two_mul_minLocalResolvingCard_rotSymm_pent5 {m : ℕ} (hm : 2 ≤ m) :
    2 * (rotSymmGraph pentChordedCycle5 m).minLocalResolvingCard =
      if m = 2 then 6 else if m = 3 then 10 else if m % 2 = 1 then 3 * m + 3 else 3 * m + 2 := by
  rw [minLocalResolvingCard_rotSymm_pent5_eq hm]
  split_ifs <;> omega

/-- Minimum local resolving neighborhood cardinality of $\mathcal{G}^m(P_5)$ (`m ≥ 2`). -/
theorem minLocalResolvingCard_rotSymm_pent5 {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph pentChordedCycle5 m).minLocalResolvingCard =
      if m = 2 then 3 else if m = 3 then 5
      else if m % 2 = 1 then (3 * m + 3) / 2 else (3 * m + 2) / 2 :=
  minLocalResolvingCard_rotSymm_pent5_eq hm

private lemma minLocalResolvingCard_rotSymm_pent6_eq {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph pentChordedCycle6 m).minLocalResolvingCard =
      if m = 2 then 2 else if m = 3 then 4
      else if m % 2 = 1 then (3 * m + 3) / 2 else (3 * m + 2) / 2 := by
  rw [← pentChordedCycle_five]
  refine minLocalResolvingCard_rotSymm_pent_of_table 5 (pentMinCardFormula 5) 3 16 18 ?_
    (by decide) (by decide) hm
  intro q₀ r hr; simp only [pentMinCardFormula, show (5 : Fin 6).val = 5 from rfl]
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · split_ifs <;> omega
  · simp only [one_ne_zero, ↓reduceIte]; split_ifs <;> omega

/-- Twice the minimum local resolving neighborhood cardinality of $\mathcal{G}^m(P_6)$
(`m ≥ 2`). -/
theorem two_mul_minLocalResolvingCard_rotSymm_pent6 {m : ℕ} (hm : 2 ≤ m) :
    2 * (rotSymmGraph pentChordedCycle6 m).minLocalResolvingCard =
      if m = 2 then 4 else if m = 3 then 8 else if m % 2 = 1 then 3 * m + 3 else 3 * m + 2 := by
  rw [minLocalResolvingCard_rotSymm_pent6_eq hm]
  split_ifs <;> omega

/-- Minimum local resolving neighborhood cardinality of $\mathcal{G}^m(P_6)$ (`m ≥ 2`). -/
theorem minLocalResolvingCard_rotSymm_pent6 {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph pentChordedCycle6 m).minLocalResolvingCard =
      if m = 2 then 2 else if m = 3 then 4
      else if m % 2 = 1 then (3 * m + 3) / 2 else (3 * m + 2) / 2 :=
  minLocalResolvingCard_rotSymm_pent6_eq hm

/-- Exact value witness $\ell(\mathcal{G}^2(P_6)) = 2$. -/
theorem minLocalResolvingCard_rotSymm_pent6_two :
    (rotSymmGraph pentChordedCycle6 2).minLocalResolvingCard = 2 := by
  rw [minLocalResolvingCard_rotSymm_pent6 (by decide)]; decide

/-- Refutation witness at `m = 2`: `2 ≠ 9 / 2`. -/
theorem minLocalResolvingCard_rotSymm_pent6_two_real_ne :
    ((rotSymmGraph pentChordedCycle6 2).minLocalResolvingCard : ℝ) ≠ 9 / 2 := by
  rw [minLocalResolvingCard_rotSymm_pent6_two]; norm_num

/-- Exact value witness $\ell(\mathcal{G}^3(P_6)) = 4$. -/
theorem minLocalResolvingCard_rotSymm_pent6_three :
    (rotSymmGraph pentChordedCycle6 3).minLocalResolvingCard = 4 := by
  rw [minLocalResolvingCard_rotSymm_pent6 (by decide)]; decide

/-- Refutation witness for the source claim $\ell(\mathcal{G}^3(P_6)) = 5$. -/
theorem minLocalResolvingCard_rotSymm_pent6_three_ne :
    (rotSymmGraph pentChordedCycle6 3).minLocalResolvingCard ≠ 5 := by
  rw [minLocalResolvingCard_rotSymm_pent6_three]; decide

/-- Refutation witness at `m = 4`: `7 ≠ 15 / 2`. -/
theorem minLocalResolvingCard_rotSymm_pent6_four_real_ne :
    ((rotSymmGraph pentChordedCycle6 4).minLocalResolvingCard : ℝ) ≠ 15 / 2 := by
  rw [minLocalResolvingCard_rotSymm_pent6 (by decide)]; norm_num

/-- Unified formula for $\ell(\mathcal{G}^m(P_i))$ across all `i : Fin 6` and `m ≥ 2`. -/
theorem minLocalResolvingCard_rotSymm_pent (i : Fin 6) {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph (pentChordedCycle i) m).minLocalResolvingCard =
      match i.val with
      | 0 => if m = 2 then 4 else if m = 3 then 6 else 8
      | 1 => (3 * m + 2 + m % 2) / 2
      | 2 => if m = 2 then 2 else if m = 3 then 4
             else if m % 2 = 1 then (3 * m + 5) / 2 else (3 * m + 4) / 2
      | 3 => if m = 2 then 3 else if m = 3 then 5
             else if m % 2 = 1 then (3 * m + 3) / 2 else (3 * m + 2) / 2
      | 4 => if m = 2 then 3 else if m = 3 then 5
             else if m % 2 = 1 then (3 * m + 3) / 2 else (3 * m + 2) / 2
      | _ => if m = 2 then 2 else if m = 3 then 4
             else if m % 2 = 1 then (3 * m + 3) / 2 else (3 * m + 2) / 2 := by
  fin_cases i
  · exact minLocalResolvingCard_rotSymm_pent1 hm
  · exact minLocalResolvingCard_rotSymm_pent2 hm
  · exact minLocalResolvingCard_rotSymm_pent3 hm
  · exact minLocalResolvingCard_rotSymm_pent4 hm
  · exact minLocalResolvingCard_rotSymm_pent5 hm
  · exact minLocalResolvingCard_rotSymm_pent6 hm

/-! ### 2. Liu et al. Even-Case Upper Bound (``) and $P_3$ Correction -/

private lemma localFracMetricDim_pent_le_of_minCard {i : Fin 6} {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph (pentChordedCycle i) m).localFracMetricDim ≤
      (3 * (m : ℝ)) / ((rotSymmGraph (pentChordedCycle i) m).minLocalResolvingCard : ℝ) := by
  have h := SimpleGraph.localFracMetricDim_le_card_div_minLocalResolvingCard
    (exists_adj_rotSymm_pent i hm)
  rwa [card_rotSymm_pent hm, Nat.cast_mul, Nat.cast_ofNat] at h

private lemma pent_dim_le_of_two_mul_minCard {i : Fin 6} {m c : ℕ} (hm : 2 ≤ m)
    (h2 : 2 * (rotSymmGraph (pentChordedCycle i) m).minLocalResolvingCard = 3 * m + c) :
    (rotSymmGraph (pentChordedCycle i) m).localFracMetricDim ≤
      6 * (m : ℝ) / (3 * (m : ℝ) + (c : ℝ)) := by
  have h := localFracMetricDim_pent_le_of_minCard (i := i) hm
  have h2r : (2 : ℝ) * ((rotSymmGraph (pentChordedCycle i) m).minLocalResolvingCard : ℝ) =
      3 * (m : ℝ) + (c : ℝ) := by exact_mod_cast h2
  have hℓ : ((rotSymmGraph (pentChordedCycle i) m).minLocalResolvingCard : ℝ) =
      (3 * (m : ℝ) + (c : ℝ)) / 2 := by linarith
  have hpos : 3 * (m : ℝ) + (c : ℝ) ≠ 0 := by positivity
  rw [hℓ] at h; refine h.trans_eq ?_; field_simp [hpos]; ring

private lemma pent_dim_le_two_mul_div_add_one {i : Fin 6} {m : ℕ} (hm : 2 ≤ m)
    (h2 : 2 * (rotSymmGraph (pentChordedCycle i) m).minLocalResolvingCard = 3 * m + 3) :
    (rotSymmGraph (pentChordedCycle i) m).localFracMetricDim ≤
      2 * (m : ℝ) / ((m : ℝ) + 1) := by
  refine (pent_dim_le_of_two_mul_minCard hm h2).trans_eq ?_
  have hpos : (m : ℝ) + 1 ≠ 0 := by positivity
  push_cast; field_simp [hpos]; ring

/-- Exact resolving-neighborhood cardinality of the edge $v_4^k v_5^k$ in $\mathcal{G}^m(P_3)$
for even `m ≥ 4`, refuting the value $2m - 1$ cited from Liu et al. -/
theorem card_resolvingFinset_pent3_four_five_even {m : ℕ} (hm : 4 ≤ m) (heven : m % 2 = 0)
    (k : Fin m) :
    ((rotSymmGraph pentChordedCycle3 m).localResolvingFinset
      s(rotSymmMk (k, 3), rotSymmMk (k, 4))).card = (3 * m + 4) / 2 := by
  rw [← pentChordedCycle_two, card_resolvingFinset_rotSymm_pent_v4_v5 2 (by omega) k]
  by_cases hm10 : m < 10
  · simp only [hm10, ↓reduceIte]
    have hcases : m = 4 ∨ m = 6 ∨ m = 8 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide
  · simp only [hm10, ↓reduceIte]
    have hslope : pentEdgeSlope (pentTable 2) 1 2 0 = 3 := by decide
    have hconst : pentEdgeConst (pentTable 2) 1 2 0 0 = 17 := by decide
    have hrem : (m - 10) % 2 = 0 := by omega
    rw [hrem, hslope, hconst]; omega

/-- Concrete discrepancy witness at `m = 8`: $|\mathcal{R}\{v_4^0, v_5^0\}| = 14 \neq 15$. -/
theorem card_resolvingFinset_pent3_four_five_eight_ne :
    ((rotSymmGraph pentChordedCycle3 8).localResolvingFinset
      s(rotSymmMk (0, 3), rotSymmMk (0, 4))).card ≠ 2 * 8 - 1 := by
  rw [card_resolvingFinset_pent3_four_five_even (by decide) (by decide) 0]; decide

/-- Even-case upper bound for $\mathcal{G}^m(P_i)$ ($i \in \{2, 4, 6\}$, i.e. 0-based
`i ∈ {1, 3, 5}`) with even `m ≥ 4`: $\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^m(P_i)) \le
\frac{6m}{3m+2}$. -/
theorem localFracMetricDim_rotSymm_pent_even_le {i : Fin 6}
    (hi : i ∈ ({1, 3, 5} : Finset (Fin 6))) {m : ℕ} (hm : 4 ≤ m) (heven : m % 2 = 0) :
    (rotSymmGraph (pentChordedCycle i) m).localFracMetricDim ≤
      6 * (m : ℝ) / (3 * (m : ℝ) + 2) := by
  refine pent_dim_le_of_two_mul_minCard (by omega) ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · rw [pentChordedCycle_one, two_mul_minLocalResolvingCard_rotSymm_pent2 (by omega), heven]
  · rw [pentChordedCycle_three, minLocalResolvingCard_rotSymm_pent4 (by omega)]
    split_ifs <;> omega
  · rw [pentChordedCycle_five, minLocalResolvingCard_rotSymm_pent6 (by omega)]
    split_ifs <;> omega

/-! ### 3. Local Fractional Metric Dimension Bounds (``) and $m = 2$ Exact Values -/

private lemma pent_wt_le_div_two {i : Fin 6} {m : ℕ} (hm : 2 ≤ m) (wt : Fin m × Fin 3 → ℕ)
    (hle : (List.finRange m).all (fun k ↦ (List.finRange 3).all (fun a ↦
      decide (wt (k, a) ≤ 2))) = true)
    (hres : (List.finRange m).all (fun k₁ ↦ (List.finRange 3).all (fun a₁ ↦
      (List.finRange m).all (fun k₂ ↦ (List.finRange 3).all (fun a₂ ↦
        !pentStripAdjB i m (k₁, a₁) (k₂, a₂) ||
        decide (2 ≤ (List.finRange m).foldl (fun acc k ↦ acc + (List.finRange 3).foldl
          (fun acc' b ↦ acc' +
            if pentStripDistNat (pentTable i) m k.val b k₁.val a₁ ≠
               pentStripDistNat (pentTable i) m k.val b k₂.val a₂
            then wt (k, b) else 0) 0) 0))))) = true)
    {s : ℕ}
    (hs : (List.finRange m).foldl (fun acc k ↦ acc + (List.finRange 3).foldl
      (fun acc' b ↦ acc' + wt (k, b)) 0) 0 = s) :
    (rotSymmGraph (pentChordedCycle i) m).localFracMetricDim ≤ (s : ℝ) / 2 := by
  have hub := localFracMetricDim_rotSymm_pent_le_of_weights i hm 2 (by decide) wt hle hres
  simpa [hs] using hub

/-- Exact local fractional metric dimension $\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^2(P_2)) =
\frac{3}{2}$. -/
theorem localFracMetricDim_rotSymm_pent2_two :
    (rotSymmGraph pentChordedCycle2 2).localFracMetricDim = 3 / 2 := by
  rw [← pentChordedCycle_one]
  refine le_antisymm ?_ ?_
  · let wt : Fin 2 × Fin 3 → ℕ := fun w ↦ if w = (0, 0) ∨ w = (0, 2) ∨ w = (1, 2) then 1 else 0
    exact (pent_wt_le_div_two (by decide) wt (by decide) (by decide)
      (s := 3) (by decide)).trans_eq (by norm_num)
  · exact three_div_two_le_localFracMetricDim_rotSymm_pent_of_triangle 1 (by decide)
      (0, 0) (0, 2) (1, 2) (by decide) (by decide) (by decide)

/-- Exact local fractional metric dimension $\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^2(P_4)) =
\frac{3}{2}$. -/
theorem localFracMetricDim_rotSymm_pent4_two :
    (rotSymmGraph pentChordedCycle4 2).localFracMetricDim = 3 / 2 := by
  rw [← pentChordedCycle_three]
  refine le_antisymm ?_ ?_
  · let wt : Fin 2 × Fin 3 → ℕ := fun w ↦ if w = (0, 0) ∨ w = (0, 1) ∨ w = (1, 1) then 1 else 0
    exact (pent_wt_le_div_two (by decide) wt (by decide) (by decide)
      (s := 3) (by decide)).trans_eq (by norm_num)
  · exact three_div_two_le_localFracMetricDim_rotSymm_pent_of_triangle 3 (by decide)
      (0, 0) (0, 1) (0, 2) (by decide) (by decide) (by decide)

/-- Exact local fractional metric dimension $\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^2(P_6)) =
2$. -/
theorem localFracMetricDim_rotSymm_pent6_two :
    (rotSymmGraph pentChordedCycle6 2).localFracMetricDim = 2 := by
  rw [← pentChordedCycle_five]
  refine le_antisymm ?_ ?_
  · let wt : Fin 2 × Fin 3 → ℕ := fun w ↦ if w.2 = 1 ∨ w.2 = 2 then 1 else 0
    exact (pent_wt_le_div_two (by decide) wt (by decide) (by decide)
      (s := 4) (by decide)).trans_eq (by norm_num)
  · exact two_le_localFracMetricDim_rotSymm_pent_of_pair 5 (by decide)
      (0, 1) (1, 1) (0, 2) (1, 2) (by decide) (by decide) (by decide)

/-- Discrepancy witness for `(i, m) = (6, 2)`: the value `2` of
$\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^2(P_6))$ (`localFracMetricDim_rotSymm_pent6_two`) strictly
exceeds $\frac{6 \cdot 2}{3 \cdot 2 + 2} = \frac{3}{2}$. -/
theorem localFracMetricDim_rotSymm_pent6_two_gt_formula :
    (6 * (2 : ℝ)) / (3 * (2 : ℝ) + 2) <
      (rotSymmGraph pentChordedCycle6 2).localFracMetricDim := by
  rw [localFracMetricDim_rotSymm_pent6_two]; norm_num

/-- Upper bound for $\mathcal{G}^m(P_1)$ (`m ≥ 2`):
$\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^m(P_1)) \le \frac{3m}{m+2}$ if $m \in \{2, 3\}$ and
$\frac{3m}{8}$ otherwise. -/
theorem localFracMetricDim_rotSymm_pent1_le {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph pentChordedCycle1 m).localFracMetricDim ≤
      if m ≤ 3 then 3 * (m : ℝ) / ((m : ℝ) + 2) else 3 * (m : ℝ) / 8 := by
  have h := localFracMetricDim_pent_le_of_minCard (i := 0) hm
  rw [pentChordedCycle_zero, minLocalResolvingCard_rotSymm_pent1 hm] at h
  rcases (by omega : m = 2 ∨ m = 3 ∨ 4 ≤ m) with rfl | rfl | hm4
  · refine h.trans_eq ?_; norm_num
  · refine h.trans ?_; norm_num
  · simpa [show ¬ (m ≤ 3) by omega, show m ≠ 2 by omega, show m ≠ 3 by omega] using h

/-- Sharper upper bound $\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^3(P_1)) \le \frac{3}{2}$
from $\ell(\mathcal{G}^3(P_1)) = 6$. -/
theorem localFracMetricDim_rotSymm_pent1_le_sharp {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph pentChordedCycle1 m).localFracMetricDim ≤
      if m = 2 then 3 / 2 else if m = 3 then 3 / 2 else 3 * (m : ℝ) / 8 := by
  have h := localFracMetricDim_pent_le_of_minCard (i := 0) hm
  rw [pentChordedCycle_zero, minLocalResolvingCard_rotSymm_pent1 hm] at h
  rcases (by omega : m = 2 ∨ m = 3 ∨ 4 ≤ m) with rfl | rfl | hm4
  · refine h.trans_eq ?_; norm_num
  · refine h.trans_eq ?_; norm_num
  · simpa [show m ≠ 2 by omega, show m ≠ 3 by omega] using h

/-- Upper bound for $\mathcal{G}^m(P_2)$ (`m ≥ 2`): $\frac{2m}{m+1}$ if $m$ is odd and
$\frac{6m}{3m+2}$ otherwise. -/
theorem localFracMetricDim_rotSymm_pent2_le {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph pentChordedCycle2 m).localFracMetricDim ≤
      if m % 2 = 1 then 2 * (m : ℝ) / ((m : ℝ) + 1) else 6 * (m : ℝ) / (3 * (m : ℝ) + 2) := by
  have h2 := two_mul_minLocalResolvingCard_rotSymm_pent2 hm
  rw [← pentChordedCycle_one] at h2 ⊢
  split_ifs with hodd
  · exact pent_dim_le_two_mul_div_add_one (i := 1) hm (by rw [h2, hodd])
  · exact pent_dim_le_of_two_mul_minCard (i := 1) hm (by rw [h2, show m % 2 = 0 by omega])

/-- Upper bound for $\mathcal{G}^m(P_3)$ (`m ≥ 2`): $2$ if $m = 2$, $\frac{9}{5}$ if $m = 3$,
$\frac{6m}{3m+5}$ if $m > 3$ is odd, and $\frac{6m}{3m+4}$ otherwise. -/
theorem localFracMetricDim_rotSymm_pent3_le {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph pentChordedCycle3 m).localFracMetricDim ≤
      if m = 2 then 2 else if m = 3 then 9 / 5
      else if m % 2 = 1 then 6 * (m : ℝ) / (3 * (m : ℝ) + 5)
      else 6 * (m : ℝ) / (3 * (m : ℝ) + 4) := by
  rcases (by omega : m = 2 ∨ m = 3 ∨ 4 ≤ m) with rfl | rfl | hm4
  · simp only [↓reduceIte]; rw [← pentChordedCycle_two]
    let wt : Fin 2 × Fin 3 → ℕ := fun w ↦ if w = (0, 0) ∨ w = (0, 1) ∨ w = (1, 1) then 1 else 0
    have hub := pent_wt_le_div_two (i := 2) (m := 2) (by decide) wt (by decide) (by decide)
      (s := 3) (by decide)
    linarith
  · simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]; rw [← pentChordedCycle_two]
    let wt : Fin 3 × Fin 3 → ℕ := fun w ↦ if w.2 = 1 then 1 else 0
    have hub := pent_wt_le_div_two (i := 2) (m := 3) (by decide) wt (by decide) (by decide)
      (s := 3) (by decide)
    linarith
  · simp only [show m ≠ 2 by omega, show m ≠ 3 by omega, ↓reduceIte]
    have h2 := two_mul_minLocalResolvingCard_rotSymm_pent3 hm4
    rw [← pentChordedCycle_two] at h2 ⊢
    split_ifs at h2 ⊢ <;> exact pent_dim_le_of_two_mul_minCard hm h2

/-- Upper bound for $\mathcal{G}^m(P_4)$ (`m ≥ 2`): $\frac{9}{5}$ if $m = 3$, $\frac{2m}{m+1}$ if
$m > 3$ is odd, and $\frac{6m}{3m+2}$ otherwise. -/
theorem localFracMetricDim_rotSymm_pent4_le {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph pentChordedCycle4 m).localFracMetricDim ≤
      if m = 3 then 9 / 5 else if m % 2 = 1 then 2 * (m : ℝ) / ((m : ℝ) + 1)
      else 6 * (m : ℝ) / (3 * (m : ℝ) + 2) := by
  rcases (by omega : m = 2 ∨ m = 3 ∨ 4 ≤ m) with rfl | rfl | hm4
  · rw [localFracMetricDim_rotSymm_pent4_two]; norm_num
  · have h := localFracMetricDim_pent_le_of_minCard (i := 3) hm
    have hℓ := minLocalResolvingCard_rotSymm_pent4 hm
    rw [← pentChordedCycle_three] at hℓ
    simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at hℓ
    rw [hℓ] at h; simpa using h.trans_eq (by norm_num)
  · have h2 := two_mul_minLocalResolvingCard_rotSymm_pent4 hm
    rw [← pentChordedCycle_three] at h2 ⊢
    simp only [show m ≠ 2 by omega, show m ≠ 3 by omega, ↓reduceIte] at h2 ⊢
    split_ifs at h2 ⊢
    · exact pent_dim_le_two_mul_div_add_one hm h2
    · exact pent_dim_le_of_two_mul_minCard hm h2

/-- Upper bound for $\mathcal{G}^m(P_5)$ (`m ≥ 2`): $2$ if $m = 2$, $\frac{9}{5}$ if $m = 3$,
$\frac{2m}{m+1}$ if $m > 3$ is odd, and $\frac{6m}{3m+2}$ otherwise. -/
theorem localFracMetricDim_rotSymm_pent5_le {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph pentChordedCycle5 m).localFracMetricDim ≤
      if m = 2 then 2 else if m = 3 then 9 / 5
      else if m % 2 = 1 then 2 * (m : ℝ) / ((m : ℝ) + 1)
      else 6 * (m : ℝ) / (3 * (m : ℝ) + 2) := by
  rcases (by omega : m = 2 ∨ m = 3 ∨ 4 ≤ m) with rfl | rfl | hm4
  · have h := localFracMetricDim_pent_le_of_minCard (i := 4) hm
    have hℓ := minLocalResolvingCard_rotSymm_pent5 hm
    rw [← pentChordedCycle_four] at hℓ
    simp only [↓reduceIte] at hℓ ⊢
    rw [hℓ] at h; exact h.trans (by norm_num)
  · have h := localFracMetricDim_pent_le_of_minCard (i := 4) hm
    have hℓ := minLocalResolvingCard_rotSymm_pent5 hm
    rw [← pentChordedCycle_four] at hℓ
    simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at hℓ ⊢
    rw [hℓ] at h; exact h.trans_eq (by norm_num)
  · have h2 := two_mul_minLocalResolvingCard_rotSymm_pent5 hm
    rw [← pentChordedCycle_four] at h2 ⊢
    simp only [show m ≠ 2 by omega, show m ≠ 3 by omega, ↓reduceIte] at h2 ⊢
    split_ifs at h2 ⊢
    · exact pent_dim_le_two_mul_div_add_one hm h2
    · exact pent_dim_le_of_two_mul_minCard hm h2

/-- Upper bound for $\mathcal{G}^m(P_6)$ (`m ≥ 2`): $2$ if $m = 2$, $\frac{9}{5}$ if $m = 3$,
$\frac{2m}{m+1}$ if $m > 3$ is odd, and $\frac{6m}{3m+2}$ otherwise. -/
theorem localFracMetricDim_rotSymm_pent6_le {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph pentChordedCycle6 m).localFracMetricDim ≤
      if m = 2 then 2 else if m = 3 then 9 / 5
      else if m % 2 = 1 then 2 * (m : ℝ) / ((m : ℝ) + 1)
      else 6 * (m : ℝ) / (3 * (m : ℝ) + 2) := by
  rcases (by omega : m = 2 ∨ m = 3 ∨ 4 ≤ m) with rfl | rfl | hm4
  · simp only [↓reduceIte]; rw [localFracMetricDim_rotSymm_pent6_two]
  · simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]; rw [← pentChordedCycle_five]
    let wt : Fin 3 × Fin 3 → ℕ := fun w ↦ if w.2 = 1 then 1 else 0
    have hub := pent_wt_le_div_two (i := 5) (m := 3) (by decide) wt (by decide) (by decide)
      (s := 3) (by decide)
    linarith
  · have h2 := two_mul_minLocalResolvingCard_rotSymm_pent6 hm
    rw [← pentChordedCycle_five] at h2 ⊢
    simp only [show m ≠ 2 by omega, show m ≠ 3 by omega, ↓reduceIte] at h2 ⊢
    split_ifs at h2 ⊢
    · exact pent_dim_le_two_mul_div_add_one hm h2
    · exact pent_dim_le_of_two_mul_minCard hm h2

/-- Repaired upper bound for $i \in \{4, 5, 6\}$ (0-based `i ∈ {3, 4, 5}`) and `m ≥ 2`,
including both `(i, m) = (5, 2)` and `(6, 2)` in the `2` branch (whereas `(4, 2)` already satisfies
`3 / 2 ≤ 3 / 2`). -/
theorem localFracMetricDim_rotSymm_pent456_le {i : Fin 6}
    (hi : i ∈ ({3, 4, 5} : Finset (Fin 6))) {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph (pentChordedCycle i) m).localFracMetricDim ≤
      if (i = 4 ∨ i = 5) ∧ m = 2 then 2
      else if m = 3 then 9 / 5
      else if m % 2 = 1 then 2 * (m : ℝ) / ((m : ℝ) + 1)
      else 6 * (m : ℝ) / (3 * (m : ℝ) + 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · rw [pentChordedCycle_three]
    have h := localFracMetricDim_rotSymm_pent4_le hm
    simpa [show ¬ ((3 : Fin 6) = 4 ∨ (3 : Fin 6) = 5) by decide] using h
  · rw [pentChordedCycle_four]
    have h := localFracMetricDim_rotSymm_pent5_le hm
    simpa [show (4 : Fin 6) = 4 ∨ (4 : Fin 6) = 5 from Or.inl rfl] using h
  · rw [pentChordedCycle_five]
    have h := localFracMetricDim_rotSymm_pent6_le hm
    simpa [show (5 : Fin 6) = 4 ∨ (5 : Fin 6) = 5 from Or.inr rfl] using h

/-- Unified upper bound for $\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^m(P_i))$ across all
`i : Fin 6` and `m ≥ 2`. -/
theorem localFracMetricDim_rotSymm_pent_le (i : Fin 6) {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph (pentChordedCycle i) m).localFracMetricDim ≤
      match i.val with
      | 0 => if m ≤ 3 then 3 * (m : ℝ) / ((m : ℝ) + 2) else 3 * (m : ℝ) / 8
      | 1 => if m % 2 = 1 then 2 * (m : ℝ) / ((m : ℝ) + 1) else 6 * (m : ℝ) / (3 * (m : ℝ) + 2)
      | 2 => if m = 2 then 2 else if m = 3 then 9 / 5
             else if m % 2 = 1 then 6 * (m : ℝ) / (3 * (m : ℝ) + 5)
             else 6 * (m : ℝ) / (3 * (m : ℝ) + 4)
      | 3 => if m = 3 then 9 / 5 else if m % 2 = 1 then 2 * (m : ℝ) / ((m : ℝ) + 1)
             else 6 * (m : ℝ) / (3 * (m : ℝ) + 2)
      | _ => if m = 2 then 2 else if m = 3 then 9 / 5
             else if m % 2 = 1 then 2 * (m : ℝ) / ((m : ℝ) + 1)
             else 6 * (m : ℝ) / (3 * (m : ℝ) + 2) := by
  fin_cases i
  · exact pentChordedCycle_zero ▸ localFracMetricDim_rotSymm_pent1_le hm
  · exact pentChordedCycle_one ▸ localFracMetricDim_rotSymm_pent2_le hm
  · exact pentChordedCycle_two ▸ localFracMetricDim_rotSymm_pent3_le hm
  · exact pentChordedCycle_three ▸ localFracMetricDim_rotSymm_pent4_le hm
  · exact pentChordedCycle_four ▸ localFracMetricDim_rotSymm_pent5_le hm
  · exact pentChordedCycle_five ▸ localFracMetricDim_rotSymm_pent6_le hm

/-! ### 4. Table 8 Pentagonal Asymptotic Upper Bounds (``) -/

private lemma tendsto_six_mul_div_three_mul_add (c : ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ 6 * (m : ℝ) / (3 * (m : ℝ) + c)) Filter.atTop (nhds 2) := by
  have hinv : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hden : Filter.Tendsto (fun m : ℕ ↦ 3 + c * (m : ℝ)⁻¹) Filter.atTop (nhds 3) := by
    simpa using (tendsto_const_nhds (x := (3 : ℝ))).add (tendsto_const_nhds.mul hinv)
  have hdiv : Filter.Tendsto (fun m : ℕ ↦ (6 : ℝ) / (3 + c * (m : ℝ)⁻¹))
      Filter.atTop (nhds (6 / 3)) := tendsto_const_nhds.div hden (by norm_num)
  rw [show (6 : ℝ) / 3 = 2 by norm_num] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil |c| + 1)] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : Nat.ceil |c| < m := by omega
  have hden_pos : 0 < 3 * (m : ℝ) + c := by
    have hc : |c| < (m : ℝ) := lt_of_le_of_lt (Nat.le_ceil |c|) (Nat.cast_lt.mpr hlt)
    linarith [neg_abs_le c]
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hden_ne : 3 * (m : ℝ) + c ≠ 0 := hden_pos.ne'
  field_simp

/-- Uniform upper bound $\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^m(P_i)) \le 2$ for all `m ≥ 3`
across the five pentagonal families $P_2, \dots, P_6$ (`0`-based `i ∈ {1, 2, 3, 4, 5}`). -/
theorem localFracMetricDim_rotSymm_pent_bounded_le_two {i : Fin 6}
    (hi : i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6))) {m : ℕ} (hm : 3 ≤ m) :
    (rotSymmGraph (pentChordedCycle i) m).localFracMetricDim ≤ 2 := by
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · rw [pentChordedCycle_one]
    refine (localFracMetricDim_rotSymm_pent2_le (by omega)).trans ?_
    split_ifs <;> rw [div_le_iff₀ (by linarith)] <;> linarith
  · rw [pentChordedCycle_two]
    refine (localFracMetricDim_rotSymm_pent3_le (by omega)).trans ?_
    split_ifs <;> try norm_num
    all_goals rw [div_le_iff₀ (by linarith)]; linarith
  · rw [pentChordedCycle_three]
    refine (localFracMetricDim_rotSymm_pent4_le (by omega)).trans ?_
    split_ifs <;> try norm_num
    all_goals rw [div_le_iff₀ (by linarith)]; linarith
  · rw [pentChordedCycle_four]
    refine (localFracMetricDim_rotSymm_pent5_le (by omega)).trans ?_
    split_ifs <;> try norm_num
    all_goals rw [div_le_iff₀ (by linarith)]; linarith
  · rw [pentChordedCycle_five]
    refine (localFracMetricDim_rotSymm_pent6_le (by omega)).trans ?_
    split_ifs <;> try norm_num
    all_goals rw [div_le_iff₀ (by linarith)]; linarith

/-- Asymptotic limit `2` of the upper bound $3m / \ell(\mathcal{G}^m(P_i))$ as $m \to \infty$
for the five pentagonal families $P_2, \dots, P_6$ (`0`-based `i ∈ {1, 2, 3, 4, 5}`). -/
theorem localFracMetricDim_rotSymm_pent_upperBound_tendsto_two {i : Fin 6}
    (hi : i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6))) :
    Filter.Tendsto
      (fun m : ℕ ↦
        3 * (m : ℝ) / ((rotSymmGraph (pentChordedCycle i) m).minLocalResolvingCard : ℝ))
      Filter.atTop (nhds 2) := by
  have h2bd : ∀ {m : ℕ}, 4 ≤ m →
      3 * m + 2 ≤ 2 * (rotSymmGraph (pentChordedCycle i) m).minLocalResolvingCard ∧
      2 * (rotSymmGraph (pentChordedCycle i) m).minLocalResolvingCard ≤ 3 * m + 5 := fun hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · rw [pentChordedCycle_one, minLocalResolvingCard_rotSymm_pent2 (by omega)]; omega
    · rw [pentChordedCycle_two, minLocalResolvingCard_rotSymm_pent3 (by omega)]
      split_ifs <;> omega
    · rw [pentChordedCycle_three, minLocalResolvingCard_rotSymm_pent4 (by omega)]
      split_ifs <;> omega
    · rw [pentChordedCycle_four, minLocalResolvingCard_rotSymm_pent5 (by omega)]
      split_ifs <;> omega
    · rw [pentChordedCycle_five, minLocalResolvingCard_rotSymm_pent6 (by omega)]
      split_ifs <;> omega
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_six_mul_div_three_mul_add 5) (tendsto_six_mul_div_three_mul_add 2) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 4] with m hm
    obtain ⟨hlo, hhi⟩ := h2bd hm
    have hℓ_pos : (0 : ℝ) < ((rotSymmGraph (pentChordedCycle i) m).minLocalResolvingCard : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    rw [div_le_div_iff₀ (by positivity) hℓ_pos]
    have hhi_r : (2 : ℝ) * ((rotSymmGraph (pentChordedCycle i) m).minLocalResolvingCard : ℝ) ≤
        3 * (m : ℝ) + 5 := by exact_mod_cast hhi
    nlinarith
  · filter_upwards [Filter.eventually_ge_atTop 4] with m hm
    obtain ⟨hlo, _⟩ := h2bd hm
    have hℓ_pos : (0 : ℝ) < ((rotSymmGraph (pentChordedCycle i) m).minLocalResolvingCard : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    rw [div_le_div_iff₀ hℓ_pos (by positivity)]
    have hlo_r : 3 * (m : ℝ) + 2 ≤
        (2 : ℝ) * ((rotSymmGraph (pentChordedCycle i) m).minLocalResolvingCard : ℝ) := by
      exact_mod_cast hlo
    nlinarith

end Papers.arxiv_2105_07808
