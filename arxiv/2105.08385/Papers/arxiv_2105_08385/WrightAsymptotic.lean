module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Peter Lindqvist, "Two Formulas for Plane Partitions",
arXiv:2105.08385 (v1), https://arxiv.org/abs/2105.08385.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.Combinatorics.PlanePartition.WrightAsymptotics

/-!
# Wright's Asymptotic Formula for Plane Partitions and Section 1 Sign Discrepancy

This module formalizes the passing Section 1 citation of E. M. Wright's 1931 asymptotic formula
for the plane-partition counting function $pp(n)$ from Peter Lindqvist,
*"Two Formulas for Plane Partitions"*, `arXiv:2105.08385v1`
(`main.tex`, lines 67–71), inside
`namespace Papers.arxiv_2105_08385`:

1. **Elementary saddle-point upper bound and refutation of the printed positive exponent** (proved
   under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` only):
   - `natCard_volume_le_exp` recalls the unconditional upper bound
     $pp(n) \le \exp\bigl(3 \zeta(3)^{1/3} (n/2)^{2/3}\bigr)$.
   - `printedWrightAsymptotic` encodes the expression printed on `main.tex:69` with exponent
     $+\frac{25}{36}$ on $n/2$.
   - `tendsto_natCard_volume_div_printedWrightAsymptotic_zero` and
     `not_tendsto_natCard_volume_div_printedWrightAsymptotic_one` prove unconditionally that
     $pp(n) / W_{\mathrm{printed}}(n) \to 0$ as $n \to \infty$ and therefore does not converge to
     $1$.
2. **Wright's 1931 asymptotic formula** (recalled from
   `PaperLib.Combinatorics.PlanePartition.WrightAsymptotics`, proved unconditionally under
   standard Lean axioms):
   - `wrightAsymptotic` recalls Wright's leading asymptotic expression $W(n)$ with exponent
     $-\frac{25}{36}$.
   - `wright_planePartition_asymptotic` and `isEquivalent_natCard_volume_wrightAsymptotic` recall
     $pp(n) / W(n) \to 1$ and $pp(n) \sim W(n)$ as $n \to \infty$.

## Main declarations

- `Papers.arxiv_2105_08385.wrightAsymptotic`,
  `Papers.arxiv_2105_08385.natCard_volume_le_exp`,
  `Papers.arxiv_2105_08385.printedWrightAsymptotic`,
  `Papers.arxiv_2105_08385.printedWrightAsymptotic_def`,
  `Papers.arxiv_2105_08385.tendsto_natCard_volume_div_printedWrightAsymptotic_zero`,
  `Papers.arxiv_2105_08385.not_tendsto_natCard_volume_div_printedWrightAsymptotic_one`,
  `Papers.arxiv_2105_08385.wright_planePartition_asymptotic`,
  `Papers.arxiv_2105_08385.isEquivalent_natCard_volume_wrightAsymptotic`.

## Source correspondence

Source file: `main.tex` (`arXiv:2105.08385v1`):
- Section 1, unnumbered passing citation of Wright's asymptotic formula (`main.tex:67-71`):
  `Papers.arxiv_2105_08385.wrightAsymptotic`,
  `Papers.arxiv_2105_08385.wright_planePartition_asymptotic`,
  `Papers.arxiv_2105_08385.isEquivalent_natCard_volume_wrightAsymptotic`,
  `Papers.arxiv_2105_08385.natCard_volume_le_exp`,
  `Papers.arxiv_2105_08385.printedWrightAsymptotic`,
  `Papers.arxiv_2105_08385.tendsto_natCard_volume_div_printedWrightAsymptotic_zero`,
  `Papers.arxiv_2105_08385.not_tendsto_natCard_volume_div_printedWrightAsymptotic_one`.

## Formalization notes

- On `main.tex:69`, the exponent of $n/2$ in Wright's asymptotic formula for $pp(n)$ is printed as
  $+\frac{25}{36}$ in place of $-\frac{25}{36}$;
  `Papers.arxiv_2105_08385.not_tendsto_natCard_volume_div_printedWrightAsymptotic_one` disproves
  asymptotic equivalence with the printed expression under standard Lean axioms alone, while
  `Papers.arxiv_2105_08385.wright_planePartition_asymptotic` recalls the corrected Wright (1931)
  formula with exponent $-\frac{25}{36}$.
-/

public section

namespace Papers.arxiv_2105_08385

open scoped Asymptotics

/-- Wright's (1931) leading asymptotic expression $W(n)$ for the number $pp(n)$ of plane partitions
of volume $n$ (with the corrected exponent $-\frac{25}{36}$ on $n/2$). -/
noncomputable abbrev wrightAsymptotic : ℕ → ℝ := PlanePartition.wrightAsymptotic

/-- Elementary saddle-point upper bound for plane partitions (proved under standard Lean axioms):
$pp(n) \le \exp\bigl(3 \zeta(3)^{1/3} (n/2)^{2/3}\bigr)$ for all $n \in \mathbb{N}$. -/
theorem natCard_volume_le_exp (n : ℕ) :
    (Nat.card {π : PlanePartition // π.volume = n} : ℝ) ≤
      Real.exp (3 * (riemannZeta 3).re ^ (1 / 3 : ℝ) * ((n : ℝ) / 2) ^ (2 / 3 : ℝ)) :=
  PlanePartition.natCard_volume_le_exp n

/-- The asymptotic expression printed verbatim on `main.tex:69`, with positive exponent
$+\frac{25}{36}$ on $n/2$:
$$W_{\mathrm{printed}}(n) = \frac{\zeta(3)^{7/36}}{\sqrt{12\pi}} \left(\frac{n}{2}\right)^{25/36}
  \exp\!\left(3\,\zeta(3)^{1/3}\left(\frac{n}{2}\right)^{2/3} + \zeta'(-1)\right).$$ -/
noncomputable def printedWrightAsymptotic (n : ℕ) : ℝ :=
  ((riemannZeta 3).re ^ (7 / 36 : ℝ) / Real.sqrt (12 * Real.pi)) *
    (((n : ℝ) / 2) ^ (25 / 36 : ℝ)) *
    Real.exp (3 * (riemannZeta 3).re ^ (1 / 3 : ℝ) * ((n : ℝ) / 2) ^ (2 / 3 : ℝ) +
      (deriv riemannZeta (-1)).re)

/-- Explicit defining formula for `printedWrightAsymptotic`. -/
theorem printedWrightAsymptotic_def (n : ℕ) :
    printedWrightAsymptotic n =
      ((riemannZeta 3).re ^ (7 / 36 : ℝ) / Real.sqrt (12 * Real.pi)) *
        (((n : ℝ) / 2) ^ (25 / 36 : ℝ)) *
        Real.exp (3 * (riemannZeta 3).re ^ (1 / 3 : ℝ) * ((n : ℝ) / 2) ^ (2 / 3 : ℝ) +
          (deriv riemannZeta (-1)).re) := by rfl

private lemma wrightPrefactor_pos :
    0 < (riemannZeta 3).re ^ (7 / 36 : ℝ) / Real.sqrt (12 * Real.pi) :=
  div_pos (Real.rpow_pos_of_pos PlanePartition.re_riemannZeta_three_pos _)
    (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos))

/-- For every $n \ge 1$, the printed asymptotic expression $W_{\mathrm{printed}}(n)$ is strictly
positive (so dividing $pp(n)$ by $W_{\mathrm{printed}}(n)$ is non-degenerate). -/
theorem printedWrightAsymptotic_pos {n : ℕ} (hn : 1 ≤ n) : 0 < printedWrightAsymptotic n := by
  rw [printedWrightAsymptotic_def]
  have hpref : 0 < (riemannZeta 3).re ^ (7 / 36 : ℝ) / Real.sqrt (12 * Real.pi) :=
    wrightPrefactor_pos
  have hn' : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  positivity

/-- Under standard Lean axioms alone, the ratio $pp(n) / W_{\mathrm{printed}}(n)$ for the
positive-exponent expression printed on `main.tex:69` converges to $0$ as $n \to \infty$. -/
theorem tendsto_natCard_volume_div_printedWrightAsymptotic_zero :
    Filter.Tendsto
      (fun n : ℕ ↦
        (Nat.card {π : PlanePartition // π.volume = n} : ℝ) / printedWrightAsymptotic n)
      Filter.atTop (nhds 0) := by
  simpa only [printedWrightAsymptotic_def] using
    PlanePartition.tendsto_natCard_volume_div_exp_mul_rpow_zero
      wrightPrefactor_pos (by norm_num : (0 : ℝ) < 25 / 36) (deriv riemannZeta (-1)).re

/-- Disproof (under standard Lean axioms alone) of the positive-exponent asymptotic formula printed
on `main.tex:69`: $pp(n) / W_{\mathrm{printed}}(n)$ does not converge to $1$ as $n \to \infty$. -/
theorem not_tendsto_natCard_volume_div_printedWrightAsymptotic_one :
    ¬ Filter.Tendsto
      (fun n : ℕ ↦
        (Nat.card {π : PlanePartition // π.volume = n} : ℝ) / printedWrightAsymptotic n)
      Filter.atTop (nhds 1) := by
  simpa only [printedWrightAsymptotic_def] using
    PlanePartition.not_tendsto_natCard_volume_div_exp_mul_rpow_one
      wrightPrefactor_pos (by norm_num : (0 : ℝ) < 25 / 36) (deriv riemannZeta (-1)).re

/-- **Wright's 1931 asymptotic formula for plane partitions (repaired exponent $-\frac{25}{36}$)**:
as $n \to \infty$, $pp(n) / W(n) \to 1$. -/
theorem wright_planePartition_asymptotic :
    Filter.Tendsto
      (fun n : ℕ ↦
        (Nat.card {π : PlanePartition // π.volume = n} : ℝ) / wrightAsymptotic n)
      Filter.atTop (nhds 1) :=
  PlanePartition.wright_planePartition_asymptotic

/-- **Asymptotic equivalence form of Wright's 1931 theorem**: $pp(n) \sim W(n)$ as
$n \to \infty$. -/
theorem isEquivalent_natCard_volume_wrightAsymptotic :
    (fun n : ℕ ↦ (Nat.card {π : PlanePartition // π.volume = n} : ℝ)) ~[Filter.atTop]
      wrightAsymptotic :=
  PlanePartition.isEquivalent_natCard_volume_wrightAsymptotic

end Papers.arxiv_2105_08385

end
