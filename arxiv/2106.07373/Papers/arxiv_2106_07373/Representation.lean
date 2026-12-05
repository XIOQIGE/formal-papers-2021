module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Goldberg,
"Triangle Sides for Congruent Numbers less than 10,000", arXiv:2106.07373 (v1),
https://arxiv.org/abs/2106.07373. Original paper copyright (c) 2021 David Goldberg,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.NumberTheory.EllipticCurve.CongruentNumber.Basic

import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Representation Height, Side Properties, and Euclid Compression for Congruent Numbers

Lean 4 formalization (under standard Lean axioms) of Sections 1, 2, and 3 of David Goldberg,
*Triangle Sides for Congruent Numbers less than 10,000* (`arXiv:2106.07373v1`):

1. **Representation height, reduced-height table entries ($n < 1000$), and the $n = 199$
   obstruction**:
   - `Papers.arxiv_2106_07373.example_five_isCongruentNumber` and
     `Papers.arxiv_2106_07373.infinite_rightTriangles_of_isCongruentNumber`: the Section 1
     numerical witness $(3/2, 20/3, 41/6)$ of area $5$ and infinitude of rational right-triangle
     representations for every congruent number $N$.
   - `Papers.arxiv_2106_07373.congruentSideHeight`: the representation height
     $\max(\alpha_1, \alpha_2, \beta_1, \beta_2)$ of perpendicular rational legs
     $(\alpha_1 / \alpha_2, \beta_1 / \beta_2)$, together with leg-swap symmetry.
   - `Papers.arxiv_2106_07373.CongruentHeightComparisonRow` and
     `Papers.arxiv_2106_07373.CongruentHeightComparisonRow.IsCertified`: comparison carrier and
     Diophantine certification predicate for entries comparing previous and strictly lower-height
     right-triangle representations of square-free congruent numbers $n < 1000$, paired with the
     negative benchmark
     `Papers.arxiv_2106_07373.CongruentHeightComparisonRow.not_isCertified_of_le`.
   - `Papers.arxiv_2106_07373.tableLowerHeightSevenRows` and
     `Papers.arxiv_2106_07373.tableLowerHeightSevenRows_certified`: machine-checked certification
     of all seven reduced-height entries $n \in \{219, 323, 330, 410, 434, 609, 915\}$.
   - `Papers.arxiv_2106_07373.congruum_199_q_typo_obstruction`: proof that $199$ is
     square-free, $273{,}684{,}876{,}201 = 1 \cdot 523{,}149^2$, and no integer $P$ forms a valid
     Euclid parameter pair with the truncated value $Q = 27{,}368{,}486{,}201$.
2. **Square-free side scaling, reduced-leg coprimality and parity, and numerator height**:
   - `Papers.arxiv_2106_07373.isCongruentNumber_sqfreeCore_iff` and
     `Papers.arxiv_2106_07373.sqfreeCoreRightTriangleEquiv`: congruence invariance under
     square-free core reduction and explicit bijection between positive rational right triangles of
     area `N.sqfreeCore` and positive rational right triangles of area `N` via scaling by
     `(N.sqfreeRoot : ℚ)` and its inverse.
   - `Papers.arxiv_2106_07373.coprime_and_opposite_parity_of_sqfree_sideRep`: for square-free
     $N$, reduced perpendicular legs $(\alpha_1 / \alpha_2, \beta_1 / \beta_2)$ satisfy
     $\gcd(\alpha_1, \beta_1) = 1$, $\gcd(\alpha_2, \beta_2) = 1$, and opposite parity of
     $\alpha_1$ and $\beta_1$.
   - `Papers.arxiv_2106_07373.sum_sq_div_eq_of_isCongruentSideRep` and
     `Papers.arxiv_2106_07373.line147_denom_typo_counterexample_five`: repaired common-denominator
     sum-of-squares identity with denominator $\alpha_2^2 \beta_2^2$, paired with a counterexample
     on $N = 5$ and $(3/2, 20/3)$ refuting the printed denominator $\beta_1^2 \beta_2^2$.
   - `Papers.arxiv_2106_07373.congruentSideHeight_eq_max_num`: equality of the four-term
     representation height with $\max(\alpha_1, \beta_1)$ for any reduced side representation.
3. **Side reconstruction from $(P, Q)$, the $N = 559$ parity glitch, and square-free compression**:
   - `Papers.arxiv_2106_07373.congruentOddSideEquivPQ`,
     `Papers.arxiv_2106_07373.congruentOrderedRatSidesEquivPQ`, and
     `Papers.arxiv_2106_07373.reconstruction_spec_of_isCongruentPQ`: 1-to-1 bijections between
     rational right-triangle sides of square-free area $N$ and Euclid parameters $(P, Q)$, and
     complete verification of the reconstruction formulas $A = P^2 - Q^2$, $B = 2 P Q$, $D = \sqrt{A
     B / (2 N)}$,
     $d_1 = \gcd(A, D)$, $d_2 = \gcd(B, D)$, $d_1 d_2 = D$, oddness of $A / d_1$, and the factored
     quartic relation $P Q (P - Q) (P + Q) = N (D / d_1)^2 (D / d_2)^2$.
   - `Papers.arxiv_2106_07373.glitch_559_both_odd_not_isCongruentPQ`: parity obstruction refuting
     the odd-odd pair $(2{,}608{,}225,\; 4{,}489)$ for $N = 559$, alongside the valid Euclid
     parameter pair $(1{,}306{,}357,\; 1{,}301{,}868)$.
   - `Papers.arxiv_2106_07373.exists_unique_sqfree_compression_of_isCongruentPQ`,
     `Papers.arxiv_2106_07373.exists_sqfree_compression_of_isCongruentPQ`, and
     `Papers.arxiv_2106_07373.compression_example_53`: existence and uniqueness of the positive
     square-free compression $P = P_0 P_1^2$, $Q = Q_0 Q_1^2$ with $P_0 Q_0 \mid N$ (making
     explicit the square-freeness of $P_0, Q_0$ constructed in the proof and used in the Section 6
     table), instantiated on $N = 53$ with
     $(P, Q) = (1{,}873{,}180{,}325,\; 1{,}158{,}313{,}156) = (53 \cdot 5945^2,\; 1 \cdot 34034^2)$.

## Main declarations

- `Papers.arxiv_2106_07373.example_five_isCongruentNumber`,
  `Papers.arxiv_2106_07373.infinite_rightTriangles_of_isCongruentNumber`,
  `Papers.arxiv_2106_07373.congruentSideHeight`,
  `Papers.arxiv_2106_07373.congruentSideHeight_def`,
  `Papers.arxiv_2106_07373.congruentSideHeight_symm`.
- `Papers.arxiv_2106_07373.CongruentHeightComparisonRow`,
  `Papers.arxiv_2106_07373.CongruentHeightComparisonRow.IsCertified`,
  `Papers.arxiv_2106_07373.CongruentHeightComparisonRow.isCertified_def`,
  `Papers.arxiv_2106_07373.CongruentHeightComparisonRow.isCertified_iff`,
  `Papers.arxiv_2106_07373.CongruentHeightComparisonRow.not_isCertified_of_le`,
  `Papers.arxiv_2106_07373.tableLowerHeightSevenRows`,
  `Papers.arxiv_2106_07373.tableLowerHeightSevenRows_def`,
  `Papers.arxiv_2106_07373.tableLowerHeightSevenRows_certified`,
  `Papers.arxiv_2106_07373.congruum_199_q_typo_obstruction`.
- `Papers.arxiv_2106_07373.isCongruentNumber_sqfreeCore_iff`,
  `Papers.arxiv_2106_07373.sqfreeCoreRightTriangleEquiv`,
  `Papers.arxiv_2106_07373.sqfreeCoreRightTriangleEquiv_apply`,
  `Papers.arxiv_2106_07373.sqfreeCoreRightTriangleEquiv_symm_apply`,
  `Papers.arxiv_2106_07373.coprime_and_opposite_parity_of_sqfree_sideRep`,
  `Papers.arxiv_2106_07373.sum_sq_div_eq_of_isCongruentSideRep`,
  `Papers.arxiv_2106_07373.line147_denom_typo_counterexample_five`,
  `Papers.arxiv_2106_07373.congruentSideHeight_eq_max_num`.
- `Papers.arxiv_2106_07373.congruentOddSideEquivPQ`,
  `Papers.arxiv_2106_07373.congruentOrderedRatSidesEquivPQ`,
  `Papers.arxiv_2106_07373.reconstruction_spec_of_isCongruentPQ`,
  `Papers.arxiv_2106_07373.glitch_559_both_odd_not_isCongruentPQ`,
  `Papers.arxiv_2106_07373.exists_unique_sqfree_compression_of_isCongruentPQ`,
  `Papers.arxiv_2106_07373.exists_sqfree_compression_of_isCongruentPQ`,
  `Papers.arxiv_2106_07373.compression_example_53`.

## Source correspondence

`congruent.tex` (`arXiv:2106.07373v1`):

- Section 1 ("Introduction", lines 56–98):
  `Papers.arxiv_2106_07373.example_five_isCongruentNumber`,
  `Papers.arxiv_2106_07373.infinite_rightTriangles_of_isCongruentNumber`,
  `Papers.arxiv_2106_07373.congruentSideHeight`,
  `Papers.arxiv_2106_07373.congruentSideHeight_def`,
  `Papers.arxiv_2106_07373.congruentSideHeight_symm`,
  `Papers.arxiv_2106_07373.CongruentHeightComparisonRow`,
  `Papers.arxiv_2106_07373.CongruentHeightComparisonRow.IsCertified`,
  `Papers.arxiv_2106_07373.CongruentHeightComparisonRow.not_isCertified_of_le`,
  `Papers.arxiv_2106_07373.tableLowerHeightSevenRows`,
  `Papers.arxiv_2106_07373.tableLowerHeightSevenRows_certified`.
- Section 1, Footnote 1 (lines 62–63):
  `Papers.arxiv_2106_07373.congruum_199_q_typo_obstruction`.
- Section 2 ("Properties of the Representation", lines 118–119):
  `Papers.arxiv_2106_07373.isCongruentNumber_sqfreeCore_iff`,
  `Papers.arxiv_2106_07373.sqfreeCoreRightTriangleEquiv`,
  `Papers.arxiv_2106_07373.sqfreeCoreRightTriangleEquiv_apply`,
  `Papers.arxiv_2106_07373.sqfreeCoreRightTriangleEquiv_symm_apply`.
- Section 2, Theorem 1 (``, lines 121–164, equations `` and
  ``):
  `Papers.arxiv_2106_07373.coprime_and_opposite_parity_of_sqfree_sideRep`,
  `Papers.arxiv_2106_07373.sum_sq_div_eq_of_isCongruentSideRep`,
  `Papers.arxiv_2106_07373.line147_denom_typo_counterexample_five`.
- Section 2, Theorem 2 (``, lines 168–176):
  `Papers.arxiv_2106_07373.congruentSideHeight_eq_max_num`.
- Section 3 ("Representation using $P$ and $Q$", lines 183–228):
  `Papers.arxiv_2106_07373.congruentOddSideEquivPQ`,
  `Papers.arxiv_2106_07373.congruentOrderedRatSidesEquivPQ`,
  `Papers.arxiv_2106_07373.reconstruction_spec_of_isCongruentPQ`,
  `Papers.arxiv_2106_07373.glitch_559_both_odd_not_isCongruentPQ`.
- Section 3, Theorem 3 (``, lines 233–253, equation ``):
  `Papers.arxiv_2106_07373.exists_unique_sqfree_compression_of_isCongruentPQ`,
  `Papers.arxiv_2106_07373.exists_sqfree_compression_of_isCongruentPQ`,
  `Papers.arxiv_2106_07373.compression_example_53`.

## Formalization Notes

Statement discrepancy in `arXiv:2106.07373v1` (`congruent.tex`):

- **Section 2, proof of Theorem 1 (`congruent.tex`, lines 146–149)**: In the unnumbered display
  combining $\alpha_1^2 / \alpha_2^2 + \beta_1^2 / \beta_2^2$ over a common denominator, the
  left-hand fraction is printed as
  $(\alpha_1^2 \beta_2^2 + \alpha_2^2 \beta_1^2) / (\beta_1^2 \beta_2^2)$ with $\beta_1^2$ in the
  denominator instead of $\alpha_2^2$. On the square-free congruent number $N = 5$ with reduced
  sides $(3/2, 20/3)$, this expression evaluates to $1681 / 3600 \neq 1681 / 36$
  (`Papers.arxiv_2106_07373.line147_denom_typo_counterexample_five`). Replacing the denominator by
  $\alpha_2^2 \beta_2^2$ yields the intended identity
  (`Papers.arxiv_2106_07373.sum_sq_div_eq_of_isCongruentSideRep`), and equation
  `(\ref{eq:pythag})` ($(\alpha_1 \beta_2)^2 + (\alpha_2 \beta_1)^2 = C^2$) together with
  Theorem 1 itself hold without change.
-/

@[expose] public section

namespace Papers.arxiv_2106_07373

open PaperLib

/-! ### 1. Representation Height, Reduced-Height Entries ($n < 1000$), and $n = 199$ Obstruction -/

/-- Section 1 numerical example: $5$ is a congruent number, being the area of the rational right
triangle with perpendicular sides $3/2$, $20/3$, and hypotenuse $41/6$. -/
theorem example_five_isCongruentNumber :
    Rat.IsRightTriangleWithArea (3 / 2) (20 / 3) (41 / 6) 5 ∧ Nat.IsCongruentNumber 5 :=
  ⟨Rat.isRightTriangleWithArea_iff.mpr
      ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    Nat.isCongruentNumber_five⟩

/-- When $N$ is a congruent number, there are infinitely many representations by positive rational
right triangles of area $N$. -/
theorem infinite_rightTriangles_of_isCongruentNumber {N : ℕ} (hN : Nat.IsCongruentNumber N) :
    { t : ℚ × ℚ × ℚ | Rat.IsRightTriangleWithArea t.1 t.2.1 t.2.2 (N : ℚ) }.Infinite :=
  Nat.infinite_rightTriangles_of_isCongruentNumber hN

/-- Height $\max(\alpha_1, \alpha_2, \beta_1, \beta_2)$ of a numerator-denominator representation
$(\alpha_1 / \alpha_2, \beta_1 / \beta_2)$ of the perpendicular rational legs of a right
triangle. -/
def congruentSideHeight (α₁ α₂ β₁ β₂ : ℕ) : ℕ :=
  max (max α₁ α₂) (max β₁ β₂)

/-- Defining formula for `congruentSideHeight`. -/
theorem congruentSideHeight_def (α₁ α₂ β₁ β₂ : ℕ) :
    congruentSideHeight α₁ α₂ β₁ β₂ = max (max α₁ α₂) (max β₁ β₂) :=
  rfl

/-- Swapping the two perpendicular legs $(\alpha_1, \alpha_2)$ and $(\beta_1, \beta_2)$ preserves
`congruentSideHeight`. -/
theorem congruentSideHeight_symm (α₁ α₂ β₁ β₂ : ℕ) :
    congruentSideHeight β₁ β₂ α₁ α₂ = congruentSideHeight α₁ α₂ β₁ β₂ :=
  max_comm (max β₁ β₂) (max α₁ α₂)

/-- Eleven-column comparison entry `(n, prevα₁, prevα₂, prevβ₁, prevβ₂, prevHeight, newα₁,
newα₂, newβ₁, newβ₂, newHeight)` recording a square-free congruent number $n < 1000$ together with
a previous perpendicular side representation and a strictly lower-height representation. -/
@[ext]
structure CongruentHeightComparisonRow where
  /-- The square-free congruent number $n < 1000$ equal to the area of both right triangles. -/
  n : ℕ
  /-- Numerator $\alpha_1$ of the first reduced leg in the previous representation. -/
  prevα₁ : ℕ
  /-- Denominator $\alpha_2$ of the first reduced leg in the previous representation. -/
  prevα₂ : ℕ
  /-- Numerator $\beta_1$ of the second reduced leg in the previous representation. -/
  prevβ₁ : ℕ
  /-- Denominator $\beta_2$ of the second reduced leg in the previous representation. -/
  prevβ₂ : ℕ
  /-- Height $\max(\alpha_1, \alpha_2, \beta_1, \beta_2)$ of the previous representation. -/
  prevHeight : ℕ
  /-- Numerator $\alpha_1$ of the first reduced leg in the lower-height representation. -/
  newα₁ : ℕ
  /-- Denominator $\alpha_2$ of the first reduced leg in the lower-height representation. -/
  newα₂ : ℕ
  /-- Numerator $\beta_1$ of the second reduced leg in the lower-height representation. -/
  newβ₁ : ℕ
  /-- Denominator $\beta_2$ of the second reduced leg in the lower-height representation. -/
  newβ₂ : ℕ
  /-- Strictly smaller height $\max(\alpha_1, \alpha_2, \beta_1, \beta_2)$ of the new
  representation. -/
  newHeight : ℕ

namespace CongruentHeightComparisonRow

/-- Certification predicate for a height-comparison row `r`: `r.n < 1000` is square-free, both the
previous and new four-tuples are reduced perpendicular side representations of area `r.n` with
heights `r.prevHeight` and `r.newHeight`, and `r.newHeight < r.prevHeight`. -/
def IsCertified (r : CongruentHeightComparisonRow) : Prop :=
  r.n < 1000 ∧
    Squarefree r.n ∧
    Nat.IsCongruentSideRep r.n r.prevα₁ r.prevα₂ r.prevβ₁ r.prevβ₂ ∧
    congruentSideHeight r.prevα₁ r.prevα₂ r.prevβ₁ r.prevβ₂ = r.prevHeight ∧
    Nat.IsCongruentSideRep r.n r.newα₁ r.newα₂ r.newβ₁ r.newβ₂ ∧
    congruentSideHeight r.newα₁ r.newα₂ r.newβ₁ r.newβ₂ = r.newHeight ∧
    r.newHeight < r.prevHeight

/-- Defining formula for `CongruentHeightComparisonRow.IsCertified`. -/
theorem isCertified_def (r : CongruentHeightComparisonRow) :
    r.IsCertified =
      (r.n < 1000 ∧
        Squarefree r.n ∧
        Nat.IsCongruentSideRep r.n r.prevα₁ r.prevα₂ r.prevβ₁ r.prevβ₂ ∧
        congruentSideHeight r.prevα₁ r.prevα₂ r.prevβ₁ r.prevβ₂ = r.prevHeight ∧
        Nat.IsCongruentSideRep r.n r.newα₁ r.newα₂ r.newβ₁ r.newβ₂ ∧
        congruentSideHeight r.newα₁ r.newα₂ r.newβ₁ r.newβ₂ = r.newHeight ∧
        r.newHeight < r.prevHeight) :=
  rfl

@[simp, grind =]
theorem isCertified_iff {r : CongruentHeightComparisonRow} :
    r.IsCertified ↔
      r.n < 1000 ∧
        Squarefree r.n ∧
        Nat.IsCongruentSideRep r.n r.prevα₁ r.prevα₂ r.prevβ₁ r.prevβ₂ ∧
        congruentSideHeight r.prevα₁ r.prevα₂ r.prevβ₁ r.prevβ₂ = r.prevHeight ∧
        Nat.IsCongruentSideRep r.n r.newα₁ r.newα₂ r.newβ₁ r.newβ₂ ∧
        congruentSideHeight r.newα₁ r.newα₂ r.newβ₁ r.newβ₂ = r.newHeight ∧
        r.newHeight < r.prevHeight :=
  Iff.rfl

/-- Negative benchmark: a comparison row whose new height is at least its previous height cannot
satisfy `CongruentHeightComparisonRow.IsCertified`. -/
theorem not_isCertified_of_le {r : CongruentHeightComparisonRow} (h : r.prevHeight ≤ r.newHeight) :
    ¬ r.IsCertified := fun hcert ↦
  Nat.not_lt_of_ge h (isCertified_iff.mp hcert).2.2.2.2.2.2

end CongruentHeightComparisonRow

private lemma sqfree_prime {p : ℕ} (hp : p.Prime) : Squarefree p :=
  hp.squarefree

private lemma sqfree_mul_prime {p m : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ m) (hm : Squarefree m) :
    Squarefree (p * m) :=
  Nat.squarefree_mul_iff.mpr ⟨hp.coprime_iff_not_dvd.mpr hndvd, hp.squarefree, hm⟩

private lemma sqfree_of_eq {n m : ℕ} (h : n = m) (hm : Squarefree m) : Squarefree n :=
  h ▸ hm

private lemma heightRow_isCertified_of_cert {r : CongruentHeightComparisonRow} {c₁ c₂ : ℕ}
    (hsq : Squarefree r.n)
    (hcert :
      r.n < 1000 ∧ 0 < r.n ∧
        0 < r.prevα₁ ∧ 0 < r.prevα₂ ∧ 0 < r.prevβ₁ ∧ 0 < r.prevβ₂ ∧
        Nat.gcd r.prevα₁ r.prevα₂ = 1 ∧ Nat.gcd r.prevβ₁ r.prevβ₂ = 1 ∧
        r.prevα₁ * r.prevβ₁ = 2 * r.n * r.prevα₂ * r.prevβ₂ ∧
        (r.prevα₁ * r.prevβ₂) ^ 2 + (r.prevα₂ * r.prevβ₁) ^ 2 = c₁ * c₁ ∧
        max (max r.prevα₁ r.prevα₂) (max r.prevβ₁ r.prevβ₂) = r.prevHeight ∧
        0 < r.newα₁ ∧ 0 < r.newα₂ ∧ 0 < r.newβ₁ ∧ 0 < r.newβ₂ ∧
        Nat.gcd r.newα₁ r.newα₂ = 1 ∧ Nat.gcd r.newβ₁ r.newβ₂ = 1 ∧
        r.newα₁ * r.newβ₁ = 2 * r.n * r.newα₂ * r.newβ₂ ∧
        (r.newα₁ * r.newβ₂) ^ 2 + (r.newα₂ * r.newβ₁) ^ 2 = c₂ * c₂ ∧
        max (max r.newα₁ r.newα₂) (max r.newβ₁ r.newβ₂) = r.newHeight ∧
        r.newHeight < r.prevHeight) :
    r.IsCertified := by
  obtain ⟨hlt1000, hn,
    hpα₁, hpα₂, hpβ₁, hpβ₂, hgpα, hgpβ, hpmul, hpsq, hpmax,
    hnα₁, hnα₂, hnβ₁, hnβ₂, hgnα, hgnβ, hnmul, hnsq, hnmax, hlt_h⟩ := hcert
  refine CongruentHeightComparisonRow.isCertified_iff.mpr
    ⟨hlt1000, hsq, ?_, ?_, ?_, ?_, hlt_h⟩
  · exact Nat.isCongruentSideRep_iff.mpr ⟨hn, hpα₁, hpα₂, hpβ₁, hpβ₂,
      Nat.coprime_iff_gcd_eq_one.mpr hgpα, Nat.coprime_iff_gcd_eq_one.mpr hgpβ,
      hpmul, ⟨c₁, hpsq⟩⟩
  · rw [congruentSideHeight_def]
    exact hpmax
  · exact Nat.isCongruentSideRep_iff.mpr ⟨hn, hnα₁, hnα₂, hnβ₁, hnβ₂,
      Nat.coprime_iff_gcd_eq_one.mpr hgnα, Nat.coprime_iff_gcd_eq_one.mpr hgnβ,
      hnmul, ⟨c₂, hnsq⟩⟩
  · rw [congruentSideHeight_def]
    exact hnmax

/-- The seven square-free congruent numbers $n < 1000$ ($219, 323, 330, 410, 434, 609, 915$) whose
perpendicular side representations have strictly lower height than in the previous public table. -/
def tableLowerHeightSevenRows : List CongruentHeightComparisonRow :=
  [ ⟨219, 1752, 55, 55, 4, 1752, 264, 13, 949, 44, 949⟩,
    ⟨323, 12920, 297, 297, 20, 12920, 1785, 92, 3496, 105, 3496⟩,
    ⟨330, 60, 1, 11, 1, 60, 24, 1, 55, 2, 55⟩,
    ⟨410, 1640, 9, 9, 2, 1640, 451, 18, 360, 11, 451⟩,
    ⟨434, 496, 3, 21, 4, 496, 279, 10, 280, 9, 280⟩,
    ⟨609, 20, 1, 609, 10, 609, 28, 3, 261, 2, 261⟩,
    ⟨915, 3660, 11, 11, 2, 3660, 244, 63, 945, 2, 945⟩ ]

/-- Defining list formula for `tableLowerHeightSevenRows`. -/
theorem tableLowerHeightSevenRows_def :
    tableLowerHeightSevenRows =
      [ ⟨219, 1752, 55, 55, 4, 1752, 264, 13, 949, 44, 949⟩,
        ⟨323, 12920, 297, 297, 20, 12920, 1785, 92, 3496, 105, 3496⟩,
        ⟨330, 60, 1, 11, 1, 60, 24, 1, 55, 2, 55⟩,
        ⟨410, 1640, 9, 9, 2, 1640, 451, 18, 360, 11, 451⟩,
        ⟨434, 496, 3, 21, 4, 496, 279, 10, 280, 9, 280⟩,
        ⟨609, 20, 1, 609, 10, 609, 28, 3, 261, 2, 261⟩,
        ⟨915, 3660, 11, 11, 2, 3660, 244, 63, 945, 2, 945⟩ ] :=
  rfl

/-- Complete certification of all seven entries in `tableLowerHeightSevenRows`: the list has
length $7$, covers the exact area sequence $[219, 323, 330, 410, 434, 609, 915]$, and every entry
satisfies `CongruentHeightComparisonRow.IsCertified`. -/
theorem tableLowerHeightSevenRows_certified :
    tableLowerHeightSevenRows.length = 7 ∧
      tableLowerHeightSevenRows.map CongruentHeightComparisonRow.n =
        [219, 323, 330, 410, 434, 609, 915] ∧
      ∀ r ∈ tableLowerHeightSevenRows, r.IsCertified := by
  refine ⟨rfl, rfl, ?_⟩
  rw [tableLowerHeightSevenRows_def, List.forall_mem_cons]
  refine ⟨heightRow_isCertified_of_cert (c₁ := 7633) (c₂ := 16945)
      (sqfree_of_eq (m := 3 * 73) (by norm_num)
        (sqfree_mul_prime (by norm_num) (by norm_num) (sqfree_prime (by norm_num))))
      (by norm_num), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨heightRow_isCertified_of_cert (c₁ := 273041) (c₂ := 372257)
      (sqfree_of_eq (m := 17 * 19) (by norm_num)
        (sqfree_mul_prime (by norm_num) (by norm_num) (sqfree_prime (by norm_num))))
      (by norm_num), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨heightRow_isCertified_of_cert (c₁ := 61) (c₂ := 73)
      (sqfree_of_eq (m := 2 * (3 * (5 * 11))) (by norm_num)
        (sqfree_mul_prime (by norm_num) (by norm_num)
          (sqfree_mul_prime (by norm_num) (by norm_num)
            (sqfree_mul_prime (by norm_num) (by norm_num) (sqfree_prime (by norm_num))))))
      (by norm_num), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨heightRow_isCertified_of_cert (c₁ := 3281) (c₂ := 8161)
      (sqfree_of_eq (m := 2 * (5 * 41)) (by norm_num)
        (sqfree_mul_prime (by norm_num) (by norm_num)
          (sqfree_mul_prime (by norm_num) (by norm_num) (sqfree_prime (by norm_num)))))
      (by norm_num), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨heightRow_isCertified_of_cert (c₁ := 1985) (c₂ := 3761)
      (sqfree_of_eq (m := 2 * (7 * 31)) (by norm_num)
        (sqfree_mul_prime (by norm_num) (by norm_num)
          (sqfree_mul_prime (by norm_num) (by norm_num) (sqfree_prime (by norm_num)))))
      (by norm_num), ?_⟩
  rw [List.forall_mem_cons]
  refine ⟨heightRow_isCertified_of_cert (c₁ := 641) (c₂ := 785)
      (sqfree_of_eq (m := 3 * (7 * 29)) (by norm_num)
        (sqfree_mul_prime (by norm_num) (by norm_num)
          (sqfree_mul_prime (by norm_num) (by norm_num) (sqfree_prime (by norm_num)))))
      (by norm_num), ?_⟩
  rw [List.forall_mem_cons]
  exact ⟨heightRow_isCertified_of_cert (c₁ := 7321) (c₂ := 59537)
      (sqfree_of_eq (m := 3 * (5 * 61)) (by norm_num)
        (sqfree_mul_prime (by norm_num) (by norm_num)
          (sqfree_mul_prime (by norm_num) (by norm_num) (sqfree_prime (by norm_num)))))
      (by norm_num), List.forall_mem_nil _⟩

/-- Arithmetic obstruction for the $n = 199$ digit omission: $199$ is square-free, the intended
parameter $273{,}684{,}876{,}201$ equals $1 \cdot 523{,}149^2$, whereas no natural number $P$
satisfies `Nat.IsCongruentPQ 199 P 27368486201` because the square-free core of
$27{,}368{,}486{,}201$ divides neither $1$ (as $27{,}368{,}486{,}201$ lies strictly between
$165{,}434^2$ and $165{,}435^2$) nor $199$ (as $199 \nmid 27{,}368{,}486{,}201$). -/
theorem congruum_199_q_typo_obstruction :
    Squarefree 199 ∧
      273684876201 = 1 * 523149 ^ 2 ∧
      ∀ P : ℕ, ¬ Nat.IsCongruentPQ 199 P 27368486201 := by
  refine ⟨sqfree_prime (by norm_num), by norm_num, fun P hpq ↦ ?_⟩
  obtain ⟨_, hQ_fac, _, _, hdvd⟩ := hpq.sqfreeCore_mul_dvd
  have hdvd_q : (27368486201 : ℕ).sqfreeCore ∣ 199 := dvd_of_mul_left_dvd hdvd
  rcases (Nat.dvd_prime (by norm_num)).mp hdvd_q with hcore1 | hcore199
  · set r := (27368486201 : ℕ).sqfreeRoot
    have hr2 : 27368486201 = r ^ 2 := by
      calc 27368486201 = (27368486201 : ℕ).sqfreeCore * r ^ 2 := hQ_fac
        _ = 1 * r ^ 2 := by rw [hcore1]
        _ = r ^ 2 := one_mul _
    rcases lt_or_ge r 165435 with hr | hr
    · have hr' : r ≤ 165434 := by omega
      have hle : r ^ 2 ≤ 165434 ^ 2 := Nat.pow_le_pow_left hr' 2
      rw [← hr2] at hle
      norm_num at hle
    · have hge : 165435 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hr 2
      rw [← hr2] at hge
      norm_num at hge
  · have h199_dvd : 199 ∣ 27368486201 :=
      hcore199 ▸ ⟨(27368486201 : ℕ).sqfreeRoot ^ 2, hQ_fac⟩
    norm_num at h199_dvd

/-! ### 2. Square-Free Side Scaling, Reduced-Leg Coprimality and Parity, and Numerator Height -/

/-- For $N > 0$, $N$ is a congruent number if and only if its square-free core `N.sqfreeCore` is
a congruent number. -/
theorem isCongruentNumber_sqfreeCore_iff {N : ℕ} (hN : 0 < N) :
    Nat.IsCongruentNumber N.sqfreeCore ↔ Nat.IsCongruentNumber N :=
  Nat.isCongruentNumber_sqfreeCore_iff hN

/-- Explicit bijection between positive rational right triangles of area `N.sqfreeCore` and
positive rational right triangles of area `N` for $N > 0$, given by scaling all three sides by
`(N.sqfreeRoot : ℚ)` and its inverse `(N.sqfreeRoot : ℚ)⁻¹`. -/
def sqfreeCoreRightTriangleEquiv {N : ℕ} (hN : 0 < N) :
    { t : ℚ × ℚ × ℚ // Rat.IsRightTriangleWithArea t.1 t.2.1 t.2.2 (N.sqfreeCore : ℚ) } ≃
      { t : ℚ × ℚ × ℚ // Rat.IsRightTriangleWithArea t.1 t.2.1 t.2.2 (N : ℚ) } where
  toFun t :=
    ⟨((N.sqfreeRoot : ℚ) * t.1.1, (N.sqfreeRoot : ℚ) * t.1.2.1, (N.sqfreeRoot : ℚ) * t.1.2.2),
      by
        have hk : (0 : ℚ) < (N.sqfreeRoot : ℚ) := Nat.cast_pos.mpr (Nat.sqfreeRoot_pos hN)
        have hfac : (N.sqfreeRoot : ℚ) ^ 2 * (N.sqfreeCore : ℚ) = (N : ℚ) := by
          exact_mod_cast Nat.sqfreeRoot_sq_mul_sqfreeCore N
        exact hfac ▸ t.2.scale hk⟩
  invFun t :=
    ⟨((N.sqfreeRoot : ℚ)⁻¹ * t.1.1, (N.sqfreeRoot : ℚ)⁻¹ * t.1.2.1,
        (N.sqfreeRoot : ℚ)⁻¹ * t.1.2.2),
      by
        have hk : (0 : ℚ) < (N.sqfreeRoot : ℚ) := Nat.cast_pos.mpr (Nat.sqfreeRoot_pos hN)
        have hfac : (N.sqfreeRoot : ℚ) ^ 2 * (N.sqfreeCore : ℚ) = (N : ℚ) := by
          exact_mod_cast Nat.sqfreeRoot_sq_mul_sqfreeCore N
        have harea : ((N.sqfreeRoot : ℚ)⁻¹) ^ 2 * (N : ℚ) = (N.sqfreeCore : ℚ) := by
          rw [← hfac]
          field_simp [hk.ne']
        exact harea ▸ t.2.scale (inv_pos.mpr hk)⟩
  left_inv t := by
    have hk_ne : (N.sqfreeRoot : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sqfreeRoot_pos hN).ne'
    apply Subtype.ext
    exact Prod.ext (inv_mul_cancel_left₀ hk_ne t.1.1)
      (Prod.ext (inv_mul_cancel_left₀ hk_ne t.1.2.1) (inv_mul_cancel_left₀ hk_ne t.1.2.2))
  right_inv t := by
    have hk_ne : (N.sqfreeRoot : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sqfreeRoot_pos hN).ne'
    apply Subtype.ext
    exact Prod.ext (mul_inv_cancel_left₀ hk_ne t.1.1)
      (Prod.ext (mul_inv_cancel_left₀ hk_ne t.1.2.1) (mul_inv_cancel_left₀ hk_ne t.1.2.2))

@[simp, grind =]
theorem sqfreeCoreRightTriangleEquiv_apply {N : ℕ} (hN : 0 < N)
    (t : { t : ℚ × ℚ × ℚ //
      Rat.IsRightTriangleWithArea t.1 t.2.1 t.2.2 (N.sqfreeCore : ℚ) }) :
    ((sqfreeCoreRightTriangleEquiv hN t :
        { t : ℚ × ℚ × ℚ // Rat.IsRightTriangleWithArea t.1 t.2.1 t.2.2 (N : ℚ) }) :
      ℚ × ℚ × ℚ) =
      ((N.sqfreeRoot : ℚ) * t.1.1, (N.sqfreeRoot : ℚ) * t.1.2.1,
        (N.sqfreeRoot : ℚ) * t.1.2.2) :=
  rfl

@[simp, grind =]
theorem sqfreeCoreRightTriangleEquiv_symm_apply {N : ℕ} (hN : 0 < N)
    (t : { t : ℚ × ℚ × ℚ // Rat.IsRightTriangleWithArea t.1 t.2.1 t.2.2 (N : ℚ) }) :
    (((sqfreeCoreRightTriangleEquiv hN).symm t :
        { t : ℚ × ℚ × ℚ //
          Rat.IsRightTriangleWithArea t.1 t.2.1 t.2.2 (N.sqfreeCore : ℚ) }) :
      ℚ × ℚ × ℚ) =
      ((N.sqfreeRoot : ℚ)⁻¹ * t.1.1, (N.sqfreeRoot : ℚ)⁻¹ * t.1.2.1,
        (N.sqfreeRoot : ℚ)⁻¹ * t.1.2.2) :=
  rfl

/-- If $N$ is a square-free congruent number represented by perpendicular rational sides
$\alpha_1 / \alpha_2$ and $\beta_1 / \beta_2$ in reduced form, then $\gcd(\alpha_1, \beta_1) = 1$,
$\gcd(\alpha_2, \beta_2) = 1$, and $\alpha_1$ and $\beta_1$ have opposite parity. -/
theorem coprime_and_opposite_parity_of_sqfree_sideRep {N α₁ α₂ β₁ β₂ : ℕ}
    (hN : Squarefree N) (h : Nat.IsCongruentSideRep N α₁ α₂ β₁ β₂) :
    Nat.Coprime α₁ β₁ ∧ Nat.Coprime α₂ β₂ ∧ (Even α₁ ↔ Odd β₁) :=
  h.coprime_and_opposite_parity hN

/-- Common-denominator sum-of-squares identity for the perpendicular rational legs of any reduced
side representation:
$(\alpha_1^2 \beta_2^2 + \alpha_2^2 \beta_1^2) / (\alpha_2^2 \beta_2^2) =
(\alpha_1 / \alpha_2)^2 + (\beta_1 / \beta_2)^2$. -/
theorem sum_sq_div_eq_of_isCongruentSideRep {N α₁ α₂ β₁ β₂ : ℕ}
    (h : Nat.IsCongruentSideRep N α₁ α₂ β₁ β₂) :
    (((α₁ : ℚ) ^ 2 * β₂ ^ 2 + α₂ ^ 2 * β₁ ^ 2) / ((α₂ : ℚ) ^ 2 * β₂ ^ 2)) =
      ((α₁ : ℚ) / α₂) ^ 2 + ((β₁ : ℚ) / β₂) ^ 2 := by
  have hα₂ : (α₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h.den_left_pos.ne'
  have hβ₂ : (β₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h.den_right_pos.ne'
  field_simp [hα₂, hβ₂]

/-- Counterexample on the square-free congruent number $N = 5$ with reduced perpendicular sides
$3/2$ and $20/3$ showing that replacing the common denominator $\alpha_2^2 \beta_2^2$ by
$\beta_1^2 \beta_2^2$ yields $1681 / 3600 \neq (3/2)^2 + (20/3)^2$. -/
theorem line147_denom_typo_counterexample_five :
    Squarefree 5 ∧
      Nat.IsCongruentSideRep 5 3 2 20 3 ∧
      (((3 : ℚ) ^ 2 * 3 ^ 2 + 2 ^ 2 * 20 ^ 2) / ((20 : ℚ) ^ 2 * 3 ^ 2)) ≠
        ((3 : ℚ) / 2) ^ 2 + ((20 : ℚ) / 3) ^ 2 := by
  refine ⟨sqfree_prime (by norm_num), ?_, by norm_num⟩
  exact Nat.isCongruentSideRep_iff.mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, Nat.coprime_iff_gcd_eq_one.mpr (by norm_num),
    Nat.coprime_iff_gcd_eq_one.mpr (by norm_num), by norm_num, ⟨41, by norm_num⟩⟩

/-- For any reduced perpendicular side representation, the representation height
`congruentSideHeight α₁ α₂ β₁ β₂` equals `max α₁ β₁`. -/
theorem congruentSideHeight_eq_max_num {N α₁ α₂ β₁ β₂ : ℕ}
    (h : Nat.IsCongruentSideRep N α₁ α₂ β₁ β₂) :
    congruentSideHeight α₁ α₂ β₁ β₂ = max α₁ β₁ := by
  rw [congruentSideHeight_def]
  exact h.max_all_eq_max_num

/-! ### 3. Reconstruction from $(P, Q)$, the $N = 559$ Parity Glitch, and Compression -/

/-- Section 3 1-to-1 correspondence for square-free $N > 0$: reduced perpendicular side
representations $(\alpha_1, \alpha_2, \beta_1, \beta_2)$ with odd first numerator $\alpha_1$ are
in explicit bijection with Euclid parameter pairs $(P, Q)$ satisfying `Nat.IsCongruentPQ N P Q`. -/
def congruentOddSideEquivPQ {N : ℕ} (hN : Squarefree N) (hpos : 0 < N) :
    { s : ℕ × ℕ × ℕ × ℕ // Nat.IsCongruentSideRep N s.1 s.2.1 s.2.2.1 s.2.2.2 ∧ Odd s.1 } ≃
      { pq : ℕ × ℕ // Nat.IsCongruentPQ N pq.1 pq.2 } :=
  Nat.congruentOddSideEquivPQ hN hpos

/-- Section 3 1-to-1 correspondence for square-free $N > 0$: ordered rational right-triangle
legs $(\alpha, \beta)$ with $\alpha < \beta$ and area $N$ are in explicit bijection with Euclid
parameter pairs $(P, Q)$ satisfying `Nat.IsCongruentPQ N P Q`. -/
def congruentOrderedRatSidesEquivPQ {N : ℕ} (hN : Squarefree N) (hpos : 0 < N) :
    { ab : ℚ × ℚ //
        ab.1 < ab.2 ∧ ∃ γ : ℚ, Rat.IsRightTriangleWithArea ab.1 ab.2 γ (N : ℚ) } ≃
      { pq : ℕ × ℕ // Nat.IsCongruentPQ N pq.1 pq.2 } :=
  Nat.congruentOrderedRatSidesEquivPQ hN hpos

/-- Complete arithmetic specification of perpendicular-side reconstruction from Euclid parameters
`(P, Q)` satisfying `Nat.IsCongruentPQ N P Q`: setting `A := P ^ 2 - Q ^ 2`, `B := 2 * P * Q`,
`D := Nat.sqrt (A * B / (2 * N))`, `d₁ := Nat.gcd A D`, and `d₂ := Nat.gcd B D`, one has `0 < D`,
`A * B = 2 * N * D ^ 2`, `d₁ * d₂ = D`,
`Nat.congruentPQToSide N P Q = (A / d₁, D / d₁, B / d₂, D / d₂)`,
`Nat.IsCongruentSideRep N (A / d₁) (D / d₁) (B / d₂) (D / d₂)`, `Odd (A / d₁)`, and the factored
quartic relation `P * Q * (P - Q) * (P + Q) = N * (D / d₁) ^ 2 * (D / d₂) ^ 2`. -/
theorem reconstruction_spec_of_isCongruentPQ {N P Q : ℕ} (hpq : Nat.IsCongruentPQ N P Q) :
    let A := P ^ 2 - Q ^ 2
    let B := 2 * P * Q
    let D := Nat.sqrt (A * B / (2 * N))
    let d₁ := Nat.gcd A D
    let d₂ := Nat.gcd B D
    0 < D ∧
      A * B = 2 * N * D ^ 2 ∧
      d₁ * d₂ = D ∧
      Nat.congruentPQToSide N P Q = (A / d₁, D / d₁, B / d₂, D / d₂) ∧
      Nat.IsCongruentSideRep N (A / d₁) (D / d₁) (B / d₂) (D / d₂) ∧
      Odd (A / d₁) ∧
      P * Q * (P - Q) * (P + Q) = N * (D / d₁) ^ 2 * (D / d₂) ^ 2 := by
  obtain ⟨hN, _, _, _, _, D₀, hD₀_pos, hPQ_eq⟩ := Nat.isCongruentPQ_iff.mp hpq
  set A := P ^ 2 - Q ^ 2
  set B := 2 * P * Q
  set D := Nat.sqrt (A * B / (2 * N))
  set d₁ := Nat.gcd A D
  set d₂ := Nat.gcd B D
  have hAB_D₀ : A * B = 2 * N * D₀ ^ 2 := by
    calc A * B = 2 * (P * Q * (P ^ 2 - Q ^ 2)) := by ring
      _ = 2 * (N * D₀ ^ 2) := by rw [hPQ_eq]
      _ = 2 * N * D₀ ^ 2 := by ring
  have hD_eq : D = D₀ := by
    change Nat.sqrt (A * B / (2 * N)) = D₀
    rw [hAB_D₀, Nat.mul_div_right _ (by positivity), Nat.sqrt_eq']
  have hD_pos : 0 < D := hD_eq ▸ hD₀_pos
  have hAB_D : A * B = 2 * N * D ^ 2 := hD_eq ▸ hAB_D₀
  have htoSide : Nat.congruentPQToSide N P Q = (A / d₁, D / d₁, B / d₂, D / d₂) :=
    Nat.congruentPQToSide_def N P Q
  obtain ⟨hside, hodd, _, _, hD_rec⟩ := hpq.isCongruentSideRep
  rw [htoSide] at hside hodd hD_rec
  dsimp only at hside hodd hD_rec
  have hprod_sq : ((D / d₁) * (D / d₂)) ^ 2 = D ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_right hN
    calc ((D / d₁) * (D / d₂)) ^ 2 * N = P * Q * (P ^ 2 - Q ^ 2) := hD_rec
      _ = N * D₀ ^ 2 := hPQ_eq
      _ = D ^ 2 * N := by rw [hD_eq, mul_comm]
  have hprod_eq : (D / d₁) * (D / d₂) = D :=
    (Nat.pow_left_inj (n := 2) two_ne_zero).mp hprod_sq
  have hd₂_eq : D / d₂ = d₁ := by
    apply Nat.eq_of_mul_eq_mul_left hside.den_left_pos
    rw [hprod_eq, Nat.div_mul_cancel (Nat.gcd_dvd_right A D)]
  have hd₁_eq : D / d₁ = d₂ := by
    apply Nat.eq_of_mul_eq_mul_right hside.den_right_pos
    rw [hprod_eq, mul_comm d₂ (D / d₂), Nat.div_mul_cancel (Nat.gcd_dvd_right B D)]
  have hd₁d₂ : d₁ * d₂ = D := by
    calc d₁ * d₂ = (D / d₂) * (D / d₁) := by rw [hd₂_eq, hd₁_eq]
      _ = (D / d₁) * (D / d₂) := mul_comm _ _
      _ = D := hprod_eq
  have hdiff_sq : (P - Q) * (P + Q) = P ^ 2 - Q ^ 2 := by
    rw [mul_comm, ← Nat.sq_sub_sq]
  have hquartic : P * Q * (P - Q) * (P + Q) = N * (D / d₁) ^ 2 * (D / d₂) ^ 2 := by
    calc P * Q * (P - Q) * (P + Q)
        = P * Q * ((P - Q) * (P + Q)) := by ring
      _ = P * Q * (P ^ 2 - Q ^ 2) := by rw [hdiff_sq]
      _ = ((D / d₁) * (D / d₂)) ^ 2 * N := hD_rec.symm
      _ = N * (D / d₁) ^ 2 * (D / d₂) ^ 2 := by ring
  exact ⟨hD_pos, hAB_D, hd₁d₂, htoSide, hside, hodd, hquartic⟩

private lemma even_iff_odd_of_add_mod_two {P Q : ℕ} (h : (P + Q) % 2 = 1) :
    Even P ↔ Odd Q := by
  rcases Nat.even_or_odd P with hPe | hPo <;> rcases Nat.even_or_odd Q with hQe | hQo
  · obtain ⟨a, ha⟩ := hPe; obtain ⟨b, hb⟩ := hQe; omega
  · exact ⟨fun _ ↦ hQo, fun _ ↦ hPe⟩
  · exact ⟨fun h' ↦ absurd h' (Nat.not_even_iff_odd.mpr hPo),
      fun h' ↦ absurd h' (Nat.not_odd_iff_even.mpr hQe)⟩
  · obtain ⟨a, ha⟩ := hPo; obtain ⟨b, hb⟩ := hQo; omega

/-- Parity obstruction for $N = 559 = 13 \cdot 43$: $559$ is square-free, the previously listed
parameters $P = 2{,}608{,}225$ and $Q = 4{,}489$ are both odd and therefore violate
`Nat.IsCongruentPQ 559 2608225 4489`, whereas $(1{,}306{,}357,\; 1{,}301{,}868)$ is a valid Euclid
parameter pair for $559$. -/
theorem glitch_559_both_odd_not_isCongruentPQ :
    Squarefree 559 ∧
      Odd 2608225 ∧
      Odd 4489 ∧
      ¬ Nat.IsCongruentPQ 559 2608225 4489 ∧
      Nat.IsCongruentPQ 559 1306357 1301868 := by
  have hoddP : Odd 2608225 := ⟨1304112, by norm_num⟩
  have hoddQ : Odd 4489 := ⟨2244, by norm_num⟩
  refine ⟨sqfree_of_eq (m := 13 * 43) (by norm_num)
      (sqfree_mul_prime (by norm_num) (by norm_num) (sqfree_prime (by norm_num))),
    hoddP, hoddQ, fun hpq ↦ ?_, ?_⟩
  · exact (Nat.not_even_iff_odd.mpr hoddP)
      ((Nat.isCongruentPQ_iff.mp hpq).2.2.2.2.1.mpr hoddQ)
  · exact Nat.isCongruentPQ_iff.mpr ⟨by norm_num, by norm_num, by norm_num,
      Nat.coprime_iff_gcd_eq_one.mpr (by norm_num),
      even_iff_odd_of_add_mod_two (by norm_num),
      5968371390, by norm_num, by norm_num⟩

/-- Every valid Euclid parameter pair `(P, Q)` satisfying `Nat.IsCongruentPQ N P Q` admits a unique
four-tuple `(P₀, P₁, Q₀, Q₁)` of natural numbers with `P₀, Q₀` square-free, `0 < P₁`, `0 < Q₁`,
`P = P₀ * P₁ ^ 2`, `Q = Q₀ * Q₁ ^ 2`, and `P₀ * Q₀ ∣ N`. -/
theorem exists_unique_sqfree_compression_of_isCongruentPQ {N P Q : ℕ}
    (hpq : Nat.IsCongruentPQ N P Q) :
    ∃! c : ℕ × ℕ × ℕ × ℕ,
      Squarefree c.1 ∧
        0 < c.2.1 ∧
        Squarefree c.2.2.1 ∧
        0 < c.2.2.2 ∧
        P = c.1 * c.2.1 ^ 2 ∧
        Q = c.2.2.1 * c.2.2.2 ^ 2 ∧
        c.1 * c.2.2.1 ∣ N := by
  have hpq_iff := Nat.isCongruentPQ_iff.mp hpq
  have hQ_pos : 0 < Q := hpq_iff.2.1
  have hP_pos : 0 < P := lt_trans hQ_pos hpq_iff.2.2.1
  obtain ⟨hP_fac, hQ_fac, hsP, hsQ, hdvd⟩ := hpq.sqfreeCore_mul_dvd
  refine ⟨(P.sqfreeCore, P.sqfreeRoot, Q.sqfreeCore, Q.sqfreeRoot),
    ⟨hsP, Nat.sqfreeRoot_pos hP_pos, hsQ, Nat.sqfreeRoot_pos hQ_pos, hP_fac, hQ_fac, hdvd⟩, ?_⟩
  rintro ⟨P₀, P₁, Q₀, Q₁⟩ hc
  have hP_uniq : P₀ = P.sqfreeCore ∧ P₁ = P.sqfreeRoot :=
    (Nat.sq_mul_squarefree_iff hP_pos).mp
      ⟨hc.2.1, hc.1, by rw [mul_comm, ← hc.2.2.2.2.1]⟩
  have hQ_uniq : Q₀ = Q.sqfreeCore ∧ Q₁ = Q.sqfreeRoot :=
    (Nat.sq_mul_squarefree_iff hQ_pos).mp
      ⟨hc.2.2.2.1, hc.2.2.1, by rw [mul_comm, ← hc.2.2.2.2.2.1]⟩
  exact Prod.ext hP_uniq.1 (Prod.ext hP_uniq.2 (Prod.ext hQ_uniq.1 hQ_uniq.2))

/-- Existential square-free compression of Euclid parameters `(P, Q)` satisfying
`Nat.IsCongruentPQ N P Q` into `P = P₀ * P₁ ^ 2` and `Q = Q₀ * Q₁ ^ 2` with `Squarefree P₀`,
`0 < P₁`, `Squarefree Q₀`, `0 < Q₁`, and `P₀ * Q₀ ∣ N`. -/
theorem exists_sqfree_compression_of_isCongruentPQ {N P Q : ℕ}
    (hpq : Nat.IsCongruentPQ N P Q) :
    ∃ P₀ P₁ Q₀ Q₁ : ℕ,
      Squarefree P₀ ∧
        0 < P₁ ∧
        Squarefree Q₀ ∧
        0 < Q₁ ∧
        P = P₀ * P₁ ^ 2 ∧
        Q = Q₀ * Q₁ ^ 2 ∧
        P₀ * Q₀ ∣ N := by
  obtain ⟨c, hc⟩ := (exists_unique_sqfree_compression_of_isCongruentPQ hpq).exists
  exact ⟨c.1, c.2.1, c.2.2.1, c.2.2.2, hc⟩

/-- Explicit square-free compression witness for $N = 53$: $53$ is square-free,
$(1{,}873{,}180{,}325,\; 1{,}158{,}313{,}156)$ satisfies `Nat.IsCongruentPQ 53 1873180325
1158313156`, and compresses as $1{,}873{,}180{,}325 = 53 \cdot 5945^2$ and
$1{,}158{,}313{,}156 = 1 \cdot 34034^2$ with $53 \cdot 1 \mid 53$. -/
theorem compression_example_53 :
    Squarefree 53 ∧
      Nat.IsCongruentPQ 53 1873180325 1158313156 ∧
      Squarefree 1 ∧
      1873180325 = 53 * 5945 ^ 2 ∧
      1158313156 = 1 * 34034 ^ 2 ∧
      53 * 1 ∣ 53 :=
  ⟨sqfree_prime (by norm_num),
    Nat.isCongruentPQ_iff.mpr ⟨by norm_num, by norm_num, by norm_num,
      Nat.coprime_iff_gcd_eq_one.mpr (by norm_num),
      even_iff_odd_of_add_mod_two (by norm_num),
      297855654284978790, by norm_num, by norm_num⟩,
    squarefree_one, by norm_num, by norm_num, by norm_num⟩

end Papers.arxiv_2106_07373

end
