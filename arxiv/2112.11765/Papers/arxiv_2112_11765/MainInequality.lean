module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mazen Bou Khuzam, "A Degree Six Inequality
   on Convex Quadrilaterals", arXiv:2112.11765, https://arxiv.org/abs/2112.11765. Original paper
   copyright (c) 2021 Mazen Bou Khuzam, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11765.MultiplicityTerms

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Proof of the Degree-Six Quadrilateral Inequality (`arXiv:2112.11765`, Sections 1 and 4)

Formalizes Corollary 1, Theorem 2, Remark `(5)`, and the main degree-six inequality Theorem 1
`(1)` of `arXiv:2112.11765`, both under the Figure 1 vertex-labeling hypothesis
$\gamma_2 + \gamma_3 \le \pi \land \gamma_3 + \gamma_4 \le \pi$ and unconditionally for every
strictly positively convex quadrilateral via cyclic vertex relabeling, together with the complex
plane specialization and a concrete non-degenerate witness reproducing Figure 1.

## Main declarations

* `corollary_one_first`, `corollary_one_second`, `corollary_one_third`, `corollary_one`:
  the three half-angle sine inequalities of Corollary 1 (`arXiv:2112.11765`, Section 4).
* `theorem_two_lhs`, `remark_five_remainder`, `theorem_two_lhs_eq`, `theorem_two`:
  the non-negativity of the combined $X, Y, W$-terms and $P_1 - \frac{1}{2}$ terms
  (`arXiv:2112.11765`,
  Theorem 2 `(4)` and Remark `(5)`).
* `theorem_one_of_angle_le_pi`, `exists_rotate_angle_le_pi`, `theorem_one`,
  `theorem_one_complex`: the degree-six quadrilateral inequality
  $E_{12} + E_{23} + E_{34} + E_{41} \ge E_{13} + E_{24}$ (`arXiv:2112.11765`, Theorem 1 `(1)`).
* `exampleConvexQuad`, `exampleConvexQuad_isStrictlyPosConvex`, `exampleConvexQuad_ineq`:
  concrete non-degenerate Figure-1 convex quadrilateral witness in `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* `main.tex` (`arXiv:2112.11765`):
  - Section 4 (lines 372--441): `corollary_one_first`, `corollary_one_second`,
    `corollary_one_third`, `corollary_one` (Corollary 1), `theorem_two_lhs`, `theorem_two`
    (Theorem 2, display `(4)`).
  - Section 4 (lines 445--548): `remark_five_remainder`, `theorem_two_lhs_eq` (Remark `(5)`),
    `theorem_one_of_angle_le_pi`.
  - Section 1 (lines 58--125, 134--148): `exists_rotate_angle_le_pi`, `theorem_one`,
    `theorem_one_complex` (Theorem 1, display `(1)`), `exampleConvexQuad` (Figure 1).
-/

@[expose] public section

open Module
open scoped Real

namespace Papers.arxiv_2112_11765

/-! ### Helper Trigonometric Identities and Angle Bounds -/

section Helpers

private lemma sin_sub_add_sin_add {a b : ℝ} :
    Real.sin ((a - b) / 2) + Real.sin ((a + b) / 2) =
      2 * Real.sin (a / 2) * Real.cos (b / 2) := by
  have h1 : (a - b) / 2 = a / 2 - b / 2 := by ring
  have h2 : (a + b) / 2 = a / 2 + b / 2 := by ring
  rw [h1, h2, Real.sin_sub, Real.sin_add]
  ring

private lemma sin_add_sub_sin_sub {a b : ℝ} :
    Real.sin ((a + b) / 2) - Real.sin ((a - b) / 2) =
      2 * Real.cos (a / 2) * Real.sin (b / 2) := by
  have h1 : (a + b) / 2 = a / 2 + b / 2 := by ring
  have h2 : (a - b) / 2 = a / 2 - b / 2 := by ring
  rw [h1, h2, Real.sin_add, Real.sin_sub]
  ring

private lemma theorem_two_core_trig {x y w : ℝ} :
    Real.sin x * Real.sin ((π - w) / 2) * Real.sin (y / 2) *
        Real.sin ((y - (π - w)) / 2) +
      Real.sin y * Real.sin (w / 2) * Real.sin (x / 2) *
        Real.sin ((x - w) / 2) +
      Real.sin w * Real.cos (x / 2) * Real.cos (y / 2) *
        Real.sin ((x + y) / 2) -
      2 * Real.sin (x / 2) ^ 2 * Real.cos (w / 2) ^ 2 *
        Real.cos (y / 2) ^ 2 -
      2 * Real.cos (x / 2) ^ 2 * Real.cos ((π - w) / 2) ^ 2 *
        Real.sin (y / 2) ^ 2 =
    2 * Real.sin (((π - w) - y) / 2) * Real.sin ((w - x) / 2) *
      Real.sin ((x + y) / 2) := by
  have hp1 : (π - w) / 2 = π / 2 - w / 2 := by ring
  have hp2 : (y - (π - w)) / 2 = (y / 2 + w / 2) - π / 2 := by ring
  have hp3 : ((π - w) - y) / 2 = π / 2 - (y / 2 + w / 2) := by ring
  have hp4 : (w - x) / 2 = w / 2 - x / 2 := by ring
  have hp5 : (x - w) / 2 = x / 2 - w / 2 := by ring
  have hp6 : (x + y) / 2 = x / 2 + y / 2 := by ring
  have hx : Real.sin x = Real.sin (2 * (x / 2)) := by ring_nf
  have hy : Real.sin y = Real.sin (2 * (y / 2)) := by ring_nf
  have hw : Real.sin w = Real.sin (2 * (w / 2)) := by ring_nf
  rw [hp1, hp2, hp3, hp4, hp5, hp6, hx, hy, hw,
    Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
    Real.sin_sub_pi_div_two, Real.sin_pi_div_two_sub]
  simp only [Real.sin_add, Real.sin_sub, Real.cos_add, Real.sin_two_mul]
  ring_nf

variable {E P : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable [MetricSpace P] [NormedAddTorsor E P]

private lemma angleX_mem_Ico {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) (hX : angleGamma3 poly + angleGamma4 poly ≤ π) :
    0 ≤ angleX poly ∧ angleX poly < π := by
  rw [angleX_def]
  exact ⟨by linarith, by linarith [(angleGamma3_mem_Ioo hconv).1, (angleGamma4_mem_Ioo hconv).1]⟩

private lemma angleY_mem_Ico {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) (hY : angleGamma2 poly + angleGamma3 poly ≤ π) :
    0 ≤ angleY poly ∧ angleY poly < π := by
  rw [angleY_def]
  exact ⟨by linarith, by linarith [(angleGamma2_mem_Ioo hconv).1, (angleGamma3_mem_Ioo hconv).1]⟩

private lemma wPrime_sub_y_mem_Ioo {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) (hY : angleGamma2 poly + angleGamma3 poly ≤ π) :
    0 < angleWPrime poly - angleY poly ∧ angleWPrime poly - angleY poly < π := by
  have hy := angleY_mem_Ico hconv hY
  have hw := angleWPrime_mem_Ioo hconv
  have hpos : 0 < angleWPrime poly - angleY poly := by
    linarith [angleAlpha3_add_angleBeta2 hconv, (angleAlpha3_mem_Ioo hconv).1,
      (angleBeta2_mem_Ioo hconv).1]
  exact ⟨hpos, by linarith⟩

private lemma w_sub_x_mem_Ioo {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) (hX : angleGamma3 poly + angleGamma4 poly ≤ π) :
    0 < angleW poly - angleX poly ∧ angleW poly - angleX poly < π := by
  have hx := angleX_mem_Ico hconv hX
  have hw := angleW_mem_Ioo hconv
  have hpos : 0 < angleW poly - angleX poly := by
    linarith [angleAlpha4_add_angleBeta3 hconv, (angleAlpha4_mem_Ioo hconv).1,
      (angleBeta3_mem_Ioo hconv).1]
  exact ⟨hpos, by linarith⟩

private lemma x_add_y_mem_Ico {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) (hY : angleGamma2 poly + angleGamma3 poly ≤ π)
    (hX : angleGamma3 poly + angleGamma4 poly ≤ π) :
    0 ≤ angleX poly + angleY poly ∧ angleX poly + angleY poly < π := by
  have hx := (angleX_mem_Ico hconv hX).1
  have hy := (angleY_mem_Ico hconv hY).1
  have hlt : angleX poly + angleY poly < π := by
    linarith [angleGamma1_sub_angleGamma3 hconv, (angleGamma1_mem_Ioo hconv).2,
      (angleGamma3_mem_Ioo hconv).1]
  exact ⟨by linarith, hlt⟩

end Helpers

/-! ### Section 4: Corollary 1, Theorem 2, and Remark `(5)` (`main.tex:372-513`) -/

section CorollaryAndTheoremTwo

variable {E P : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable [MetricSpace P] [NormedAddTorsor E P]

/-- Corollary 1, First Inequality (`main.tex:397`):
$|\sin((\alpha_1 - \beta_4)/2)| \le \sin((W' - Y)/2)$. -/
theorem corollary_one_first {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    |Real.sin ((angleAlpha1 poly - angleBeta4 poly) / 2)| ≤
      Real.sin ((angleWPrime poly - angleY poly) / 2) := by
  have ha3 := angleAlpha3_mem_Ioo hconv
  have hb2 := angleBeta2_mem_Ioo hconv
  have hsin_a3 : 0 ≤ Real.sin (angleAlpha3 poly / 2) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  have hcos_a3 : 0 ≤ Real.cos (angleAlpha3 poly / 2) :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).le
  have hsin_b2 : 0 ≤ Real.sin (angleBeta2 poly / 2) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  have hcos_b2 : 0 ≤ Real.cos (angleBeta2 poly / 2) :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).le
  have hsub : (angleAlpha3 poly - angleBeta2 poly) / 2 =
      (angleAlpha1 poly - angleBeta4 poly) / 2 := by
    linarith [angleAlpha3_sub_angleBeta2 hconv]
  have hadd : (angleAlpha3 poly + angleBeta2 poly) / 2 =
      (angleWPrime poly - angleY poly) / 2 := by
    linarith [angleAlpha3_add_angleBeta2 hconv]
  have hid1 : Real.sin ((angleAlpha1 poly - angleBeta4 poly) / 2) +
      Real.sin ((angleWPrime poly - angleY poly) / 2) =
      2 * Real.sin (angleAlpha3 poly / 2) * Real.cos (angleBeta2 poly / 2) := by
    rw [← hsub, ← hadd]; exact sin_sub_add_sin_add
  have hid2 : Real.sin ((angleWPrime poly - angleY poly) / 2) -
      Real.sin ((angleAlpha1 poly - angleBeta4 poly) / 2) =
      2 * Real.cos (angleAlpha3 poly / 2) * Real.sin (angleBeta2 poly / 2) := by
    rw [← hsub, ← hadd]; exact sin_add_sub_sin_sub
  have hnonneg1 : 0 ≤ 2 * Real.sin (angleAlpha3 poly / 2) * Real.cos (angleBeta2 poly / 2) := by
    positivity
  have hnonneg2 : 0 ≤ 2 * Real.cos (angleAlpha3 poly / 2) * Real.sin (angleBeta2 poly / 2) := by
    positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Corollary 1, Second Inequality (`main.tex:399`):
$|\sin((\beta_1 - \alpha_2)/2)| \le \sin((W - X)/2)$. -/
theorem corollary_one_second {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    |Real.sin ((angleBeta1 poly - angleAlpha2 poly) / 2)| ≤
      Real.sin ((angleW poly - angleX poly) / 2) := by
  have hb3 := angleBeta3_mem_Ioo hconv
  have ha4 := angleAlpha4_mem_Ioo hconv
  have hsin_b3 : 0 ≤ Real.sin (angleBeta3 poly / 2) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  have hcos_b3 : 0 ≤ Real.cos (angleBeta3 poly / 2) :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).le
  have hsin_a4 : 0 ≤ Real.sin (angleAlpha4 poly / 2) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  have hcos_a4 : 0 ≤ Real.cos (angleAlpha4 poly / 2) :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).le
  have hsub : (angleAlpha4 poly - angleBeta3 poly) / 2 =
      (angleBeta1 poly - angleAlpha2 poly) / 2 := by
    linarith [angleAlpha4_sub_angleBeta3 hconv]
  have hadd : (angleAlpha4 poly + angleBeta3 poly) / 2 =
      (angleW poly - angleX poly) / 2 := by
    linarith [angleAlpha4_add_angleBeta3 hconv]
  have hid1 : Real.sin ((angleBeta1 poly - angleAlpha2 poly) / 2) +
      Real.sin ((angleW poly - angleX poly) / 2) =
      2 * Real.sin (angleAlpha4 poly / 2) * Real.cos (angleBeta3 poly / 2) := by
    rw [← hsub, ← hadd]; exact sin_sub_add_sin_add
  have hid2 : Real.sin ((angleW poly - angleX poly) / 2) -
      Real.sin ((angleBeta1 poly - angleAlpha2 poly) / 2) =
      2 * Real.cos (angleAlpha4 poly / 2) * Real.sin (angleBeta3 poly / 2) := by
    rw [← hsub, ← hadd]; exact sin_add_sub_sin_sub
  have hnonneg1 : 0 ≤ 2 * Real.sin (angleAlpha4 poly / 2) * Real.cos (angleBeta3 poly / 2) := by
    positivity
  have hnonneg2 : 0 ≤ 2 * Real.cos (angleAlpha4 poly / 2) * Real.sin (angleBeta3 poly / 2) := by
    positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Corollary 1, Third Inequality (`main.tex:402`):
$\sin((\gamma_1 + \gamma_3)/2) \ge \sin((X + Y)/2)$. -/
theorem corollary_one_third {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    Real.sin ((angleX poly + angleY poly) / 2) ≤
      Real.sin ((angleGamma1 poly + angleGamma3 poly) / 2) := by
  have hg1 := angleGamma1_mem_Ioo hconv
  have hg3 := angleGamma3_mem_Ioo hconv
  have hcos_g1 : 0 ≤ Real.cos (angleGamma1 poly / 2) :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).le
  have hsin_g3 : 0 ≤ Real.sin (angleGamma3 poly / 2) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  have hsub : (angleGamma1 poly - angleGamma3 poly) / 2 =
      (angleX poly + angleY poly) / 2 := by
    linarith [angleGamma1_sub_angleGamma3 hconv]
  have hid : Real.sin ((angleGamma1 poly + angleGamma3 poly) / 2) -
      Real.sin ((angleX poly + angleY poly) / 2) =
      2 * Real.cos (angleGamma1 poly / 2) * Real.sin (angleGamma3 poly / 2) := by
    rw [← hsub]; exact sin_add_sub_sin_sub
  have hnonneg : 0 ≤ 2 * Real.cos (angleGamma1 poly / 2) * Real.sin (angleGamma3 poly / 2) := by
    positivity
  linarith

/-- Corollary 1 (`main.tex:395-403`): combined statement of all three half-angle inequalities. -/
theorem corollary_one {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    |Real.sin ((angleAlpha1 poly - angleBeta4 poly) / 2)| ≤
        Real.sin ((angleWPrime poly - angleY poly) / 2) ∧
      |Real.sin ((angleBeta1 poly - angleAlpha2 poly) / 2)| ≤
        Real.sin ((angleW poly - angleX poly) / 2) ∧
      Real.sin ((angleX poly + angleY poly) / 2) ≤
        Real.sin ((angleGamma1 poly + angleGamma3 poly) / 2) :=
  ⟨corollary_one_first hconv, corollary_one_second hconv, corollary_one_third hconv⟩

/-- Left-hand side of display `(4)` in Theorem 2 (`main.tex:378-384`), combining the normalized
$X, Y, W$-terms and $P_1 - \frac{1}{2}$. -/
noncomputable def theorem_two_lhs (poly : Polygon P 4) : ℝ :=
  Real.sin (angleX poly) * Real.sin (angleWPrime poly / 2) *
      Real.sin (angleY poly / 2) *
      Real.sin ((angleAlpha1 poly - angleBeta4 poly) / 2) +
    Real.sin (angleY poly) * Real.sin (angleW poly / 2) *
      Real.sin (angleX poly / 2) *
      Real.sin ((angleBeta1 poly - angleAlpha2 poly) / 2) +
    Real.sin (angleW poly) * Real.cos (angleX poly / 2) *
      Real.cos (angleY poly / 2) *
      Real.sin ((angleGamma1 poly + angleGamma3 poly) / 2) -
    2 * Real.sin (angleX poly / 2) ^ 2 * Real.cos (angleW poly / 2) ^ 2 *
      Real.cos (angleY poly / 2) ^ 2 -
    2 * Real.cos (angleX poly / 2) ^ 2 * Real.cos (angleWPrime poly / 2) ^ 2 *
      Real.sin (angleY poly / 2) ^ 2

/-- The three non-negative remainder terms `(5)` from substituting the Corollary 1 identities
into the left-hand side of Theorem 2 (`main.tex:507-512`). -/
noncomputable def remark_five_remainder (poly : Polygon P 4) : ℝ :=
  2 * Real.sin (angleX poly) * Real.sin (angleWPrime poly / 2) *
      Real.sin (angleY poly / 2) * Real.sin (angleAlpha3 poly / 2) *
      Real.cos (angleBeta2 poly / 2) +
    2 * Real.sin (angleY poly) * Real.sin (angleW poly / 2) *
      Real.sin (angleX poly / 2) * Real.sin (angleAlpha4 poly / 2) *
      Real.cos (angleBeta3 poly / 2) +
    2 * Real.sin (angleW poly) * Real.cos (angleX poly / 2) *
      Real.cos (angleY poly / 2) * Real.cos (angleGamma1 poly / 2) *
      Real.sin (angleGamma3 poly / 2)

omit [Fact (finrank ℝ E = 2)] in
theorem theorem_two_lhs_def (poly : Polygon P 4) :
    theorem_two_lhs poly =
      Real.sin (angleX poly) * Real.sin (angleWPrime poly / 2) *
          Real.sin (angleY poly / 2) *
          Real.sin ((angleAlpha1 poly - angleBeta4 poly) / 2) +
        Real.sin (angleY poly) * Real.sin (angleW poly / 2) *
          Real.sin (angleX poly / 2) *
          Real.sin ((angleBeta1 poly - angleAlpha2 poly) / 2) +
        Real.sin (angleW poly) * Real.cos (angleX poly / 2) *
          Real.cos (angleY poly / 2) *
          Real.sin ((angleGamma1 poly + angleGamma3 poly) / 2) -
        2 * Real.sin (angleX poly / 2) ^ 2 * Real.cos (angleW poly / 2) ^ 2 *
          Real.cos (angleY poly / 2) ^ 2 -
        2 * Real.cos (angleX poly / 2) ^ 2 * Real.cos (angleWPrime poly / 2) ^ 2 *
          Real.sin (angleY poly / 2) ^ 2 := rfl

omit [Fact (finrank ℝ E = 2)] in
theorem remark_five_remainder_def (poly : Polygon P 4) :
    remark_five_remainder poly =
      2 * Real.sin (angleX poly) * Real.sin (angleWPrime poly / 2) *
          Real.sin (angleY poly / 2) * Real.sin (angleAlpha3 poly / 2) *
          Real.cos (angleBeta2 poly / 2) +
        2 * Real.sin (angleY poly) * Real.sin (angleW poly / 2) *
          Real.sin (angleX poly / 2) * Real.sin (angleAlpha4 poly / 2) *
          Real.cos (angleBeta3 poly / 2) +
        2 * Real.sin (angleW poly) * Real.cos (angleX poly / 2) *
          Real.cos (angleY poly / 2) * Real.cos (angleGamma1 poly / 2) *
          Real.sin (angleGamma3 poly / 2) := rfl

/-- Exact algebraic decomposition of `theorem_two_lhs` into the product
$2 \sin((W' - Y)/2) \sin((W - X)/2) \sin((X + Y)/2)$ plus the Remark `(5)` remainder
(`main.tex:494, 503-513`). -/
theorem theorem_two_lhs_eq {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    theorem_two_lhs poly =
      2 * Real.sin ((angleWPrime poly - angleY poly) / 2) *
          Real.sin ((angleW poly - angleX poly) / 2) *
          Real.sin ((angleX poly + angleY poly) / 2) +
        remark_five_remainder poly := by
  have heq1 : Real.sin ((angleAlpha1 poly - angleBeta4 poly) / 2) =
      Real.sin ((angleY poly - angleWPrime poly) / 2) +
        2 * Real.sin (angleAlpha3 poly / 2) * Real.cos (angleBeta2 poly / 2) := by
    have hsub : (angleAlpha3 poly - angleBeta2 poly) / 2 =
        (angleAlpha1 poly - angleBeta4 poly) / 2 := by
      linarith [angleAlpha3_sub_angleBeta2 hconv]
    have hadd : (angleAlpha3 poly + angleBeta2 poly) / 2 =
        -((angleY poly - angleWPrime poly) / 2) := by
      linarith [angleAlpha3_add_angleBeta2 hconv]
    have hid : Real.sin ((angleAlpha3 poly - angleBeta2 poly) / 2) +
        Real.sin ((angleAlpha3 poly + angleBeta2 poly) / 2) =
        2 * Real.sin (angleAlpha3 poly / 2) * Real.cos (angleBeta2 poly / 2) := sin_sub_add_sin_add
    rw [hsub, hadd, Real.sin_neg] at hid
    linarith
  have heq2 : Real.sin ((angleBeta1 poly - angleAlpha2 poly) / 2) =
      Real.sin ((angleX poly - angleW poly) / 2) +
        2 * Real.sin (angleAlpha4 poly / 2) * Real.cos (angleBeta3 poly / 2) := by
    have hsub : (angleAlpha4 poly - angleBeta3 poly) / 2 =
        (angleBeta1 poly - angleAlpha2 poly) / 2 := by
      linarith [angleAlpha4_sub_angleBeta3 hconv]
    have hadd : (angleAlpha4 poly + angleBeta3 poly) / 2 =
        -((angleX poly - angleW poly) / 2) := by
      linarith [angleAlpha4_add_angleBeta3 hconv]
    have hid : Real.sin ((angleAlpha4 poly - angleBeta3 poly) / 2) +
        Real.sin ((angleAlpha4 poly + angleBeta3 poly) / 2) =
        2 * Real.sin (angleAlpha4 poly / 2) * Real.cos (angleBeta3 poly / 2) := sin_sub_add_sin_add
    rw [hsub, hadd, Real.sin_neg] at hid
    linarith
  have heq3 : Real.sin ((angleGamma1 poly + angleGamma3 poly) / 2) =
      Real.sin ((angleX poly + angleY poly) / 2) +
        2 * Real.cos (angleGamma1 poly / 2) * Real.sin (angleGamma3 poly / 2) := by
    have hsub : (angleGamma1 poly - angleGamma3 poly) / 2 =
        (angleX poly + angleY poly) / 2 := by
      linarith [angleGamma1_sub_angleGamma3 hconv]
    have hid : Real.sin ((angleGamma1 poly + angleGamma3 poly) / 2) -
        Real.sin ((angleGamma1 poly - angleGamma3 poly) / 2) =
        2 * Real.cos (angleGamma1 poly / 2) * Real.sin (angleGamma3 poly / 2) := sin_add_sub_sin_sub
    rw [hsub] at hid
    linarith
  rw [theorem_two_lhs_def, remark_five_remainder_def, heq1, heq2, heq3, angleWPrime_def]
  calc
    Real.sin (angleX poly) * Real.sin ((π - angleW poly) / 2) * Real.sin (angleY poly / 2) *
          (Real.sin ((angleY poly - (π - angleW poly)) / 2) +
            2 * Real.sin (angleAlpha3 poly / 2) * Real.cos (angleBeta2 poly / 2)) +
        Real.sin (angleY poly) * Real.sin (angleW poly / 2) * Real.sin (angleX poly / 2) *
          (Real.sin ((angleX poly - angleW poly) / 2) +
            2 * Real.sin (angleAlpha4 poly / 2) * Real.cos (angleBeta3 poly / 2)) +
        Real.sin (angleW poly) * Real.cos (angleX poly / 2) * Real.cos (angleY poly / 2) *
          (Real.sin ((angleX poly + angleY poly) / 2) +
            2 * Real.cos (angleGamma1 poly / 2) * Real.sin (angleGamma3 poly / 2)) -
        2 * Real.sin (angleX poly / 2) ^ 2 * Real.cos (angleW poly / 2) ^ 2 *
          Real.cos (angleY poly / 2) ^ 2 -
        2 * Real.cos (angleX poly / 2) ^ 2 * Real.cos ((π - angleW poly) / 2) ^ 2 *
          Real.sin (angleY poly / 2) ^ 2 =
      (Real.sin (angleX poly) * Real.sin ((π - angleW poly) / 2) * Real.sin (angleY poly / 2) *
          Real.sin ((angleY poly - (π - angleW poly)) / 2) +
        Real.sin (angleY poly) * Real.sin (angleW poly / 2) * Real.sin (angleX poly / 2) *
          Real.sin ((angleX poly - angleW poly) / 2) +
        Real.sin (angleW poly) * Real.cos (angleX poly / 2) * Real.cos (angleY poly / 2) *
          Real.sin ((angleX poly + angleY poly) / 2) -
        2 * Real.sin (angleX poly / 2) ^ 2 * Real.cos (angleW poly / 2) ^ 2 *
          Real.cos (angleY poly / 2) ^ 2 -
        2 * Real.cos (angleX poly / 2) ^ 2 * Real.cos ((π - angleW poly) / 2) ^ 2 *
          Real.sin (angleY poly / 2) ^ 2) +
      (2 * Real.sin (angleX poly) * Real.sin ((π - angleW poly) / 2) *
          Real.sin (angleY poly / 2) * Real.sin (angleAlpha3 poly / 2) *
          Real.cos (angleBeta2 poly / 2) +
        2 * Real.sin (angleY poly) * Real.sin (angleW poly / 2) *
          Real.sin (angleX poly / 2) * Real.sin (angleAlpha4 poly / 2) *
          Real.cos (angleBeta3 poly / 2) +
        2 * Real.sin (angleW poly) * Real.cos (angleX poly / 2) *
          Real.cos (angleY poly / 2) * Real.cos (angleGamma1 poly / 2) *
          Real.sin (angleGamma3 poly / 2)) := by ring
    _ = _ := by rw [theorem_two_core_trig]

private lemma remark_five_remainder_nonneg {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) (hY : angleGamma2 poly + angleGamma3 poly ≤ π)
    (hX : angleGamma3 poly + angleGamma4 poly ≤ π) :
    0 ≤ remark_five_remainder poly := by
  have hx := angleX_mem_Ico hconv hX
  have hy := angleY_mem_Ico hconv hY
  have hw := angleW_mem_Ioo hconv
  have hwp := angleWPrime_mem_Ioo hconv
  have ha3 := angleAlpha3_mem_Ioo hconv
  have hb2 := angleBeta2_mem_Ioo hconv
  have hb3 := angleBeta3_mem_Ioo hconv
  have ha4 := angleAlpha4_mem_Ioo hconv
  have hg1 := angleGamma1_mem_Ioo hconv
  have hg3 := angleGamma3_mem_Ioo hconv
  have h1 : 0 ≤ Real.sin (angleX poly) := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2.le
  have h2 : 0 ≤ Real.sin (angleWPrime poly / 2) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  have h3 : 0 ≤ Real.sin (angleY poly / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h4 : 0 ≤ Real.sin (angleAlpha3 poly / 2) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  have h5 : 0 ≤ Real.cos (angleBeta2 poly / 2) :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).le
  have h6 : 0 ≤ Real.sin (angleY poly) := Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2.le
  have h7 : 0 ≤ Real.sin (angleW poly / 2) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  have h8 : 0 ≤ Real.sin (angleX poly / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h9 : 0 ≤ Real.sin (angleAlpha4 poly / 2) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  have h10 : 0 ≤ Real.cos (angleBeta3 poly / 2) :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).le
  have h11 : 0 ≤ Real.sin (angleW poly) :=
    (Real.sin_pos_of_pos_of_lt_pi hw.1 hw.2).le
  have h12 : 0 ≤ Real.cos (angleX poly / 2) :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).le
  have h13 : 0 ≤ Real.cos (angleY poly / 2) :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).le
  have h14 : 0 ≤ Real.cos (angleGamma1 poly / 2) :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).le
  have h15 : 0 ≤ Real.sin (angleGamma3 poly / 2) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  rw [remark_five_remainder_def]
  have ht1 : 0 ≤ 2 * Real.sin (angleX poly) * Real.sin (angleWPrime poly / 2) *
      Real.sin (angleY poly / 2) * Real.sin (angleAlpha3 poly / 2) *
      Real.cos (angleBeta2 poly / 2) := by positivity
  have ht2 : 0 ≤ 2 * Real.sin (angleY poly) * Real.sin (angleW poly / 2) *
      Real.sin (angleX poly / 2) * Real.sin (angleAlpha4 poly / 2) *
      Real.cos (angleBeta3 poly / 2) := by positivity
  have ht3 : 0 ≤ 2 * Real.sin (angleW poly) * Real.cos (angleX poly / 2) *
      Real.cos (angleY poly / 2) * Real.cos (angleGamma1 poly / 2) *
      Real.sin (angleGamma3 poly / 2) := by positivity
  linarith

/-- Theorem 2 (`main.tex:372-389`, display `(4)`): when $\gamma_2 + \gamma_3 \le \pi$ and
$\gamma_3 + \gamma_4 \le \pi$, the sum of the normalized $X, Y, W$-terms and $P_1 - \frac{1}{2}$
is non-negative. -/
theorem theorem_two {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) (hY : angleGamma2 poly + angleGamma3 poly ≤ π)
    (hX : angleGamma3 poly + angleGamma4 poly ≤ π) :
    0 ≤ theorem_two_lhs poly := by
  have hwpy := wPrime_sub_y_mem_Ioo hconv hY
  have hwx := w_sub_x_mem_Ioo hconv hX
  have hxy := x_add_y_mem_Ico hconv hY hX
  have hs1 : 0 ≤ Real.sin ((angleWPrime poly - angleY poly) / 2) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  have hs2 : 0 ≤ Real.sin ((angleW poly - angleX poly) / 2) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  have hs3 : 0 ≤ Real.sin ((angleX poly + angleY poly) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hrem := remark_five_remainder_nonneg hconv hY hX
  rw [theorem_two_lhs_eq hconv]
  have hprod : 0 ≤ 2 * Real.sin ((angleWPrime poly - angleY poly) / 2) *
      Real.sin ((angleW poly - angleX poly) / 2) *
      Real.sin ((angleX poly + angleY poly) / 2) := by positivity
  linarith

end CorollaryAndTheoremTwo

/-! ### Main Theorem (`arXiv:2112.11765`, Theorem 1 `(1)`) -/

section MainTheorem

variable {E P : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable [MetricSpace P] [NormedAddTorsor E P]

/-- Proof of Theorem 1 under the Figure 1 vertex-labeling condition
$\gamma_2 + \gamma_3 \le \pi \land \gamma_3 + \gamma_4 \le \pi$ (`main.tex:519-548`). -/
theorem theorem_one_of_angle_le_pi {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) (hY : angleGamma2 poly + angleGamma3 poly ≤ π)
    (hX : angleGamma3 poly + angleGamma4 poly ≤ π) :
    exprE13 o poly + exprE24 o poly ≤
      exprE12 o poly + exprE23 o poly + exprE34 o poly + exprE41 o poly := by
  suffices h0 : 0 ≤ quadSixSum o poly by
    rw [quadSixSum_def] at h0; linarith
  have hfact : quadSixSum o poly =
      (sideA poly * sideB poly * sideC poly * sideD poly * sideE poly * sideF poly) *
        (theorem_two_lhs poly -
          2 * Real.sin ((angleBeta4 poly - angleAlpha1 poly) / 2) *
            Real.sin ((angleAlpha2 poly - angleBeta1 poly) / 2) *
            Real.sin ((angleGamma1 poly + angleGamma3 poly) / 2)) := by
    rw [quadSixSum_factorization hconv, theorem_two_lhs_def,
      show (angleAlpha1 poly - angleBeta4 poly) / 2 =
        -((angleBeta4 poly - angleAlpha1 poly) / 2) by ring,
      show (angleBeta1 poly - angleAlpha2 poly) / 2 =
        -((angleAlpha2 poly - angleBeta1 poly) / 2) by ring,
      Real.sin_neg, Real.sin_neg]
    ring
  rw [hfact]
  refine mul_nonneg (prod_sides_pos hconv).le ?_
  set sA : ℝ := Real.sin ((angleBeta4 poly - angleAlpha1 poly) / 2)
  set sB : ℝ := Real.sin ((angleAlpha2 poly - angleBeta1 poly) / 2)
  set sG : ℝ := Real.sin ((angleGamma1 poly + angleGamma3 poly) / 2)
  have hg1 := angleGamma1_mem_Ioo hconv
  have hg3 := angleGamma3_mem_Ioo hconv
  have hsG_pos : 0 < sG := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rcases le_or_gt (sA * sB) 0 with hle | hgt
  · have ht2 := theorem_two hconv hY hX
    have hprod_nonpos : 2 * (sA * sB) * sG ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hsG_pos.le
    linarith
  · have hc1 : |sA| ≤ Real.sin ((angleWPrime poly - angleY poly) / 2) := by
      have h := corollary_one_first hconv
      rwa [show (angleAlpha1 poly - angleBeta4 poly) / 2 =
          -((angleBeta4 poly - angleAlpha1 poly) / 2) by ring,
        Real.sin_neg, abs_neg] at h
    have hc2 : |sB| ≤ Real.sin ((angleW poly - angleX poly) / 2) := by
      have h := corollary_one_second hconv
      rwa [show (angleBeta1 poly - angleAlpha2 poly) / 2 =
          -((angleAlpha2 poly - angleBeta1 poly) / 2) by ring,
        Real.sin_neg, abs_neg] at h
    have hc3 : Real.sin ((angleX poly + angleY poly) / 2) ≤ sG := corollary_one_third hconv
    have hprod_le_abs : sA * sB ≤
        Real.sin ((angleWPrime poly - angleY poly) / 2) *
          Real.sin ((angleW poly - angleX poly) / 2) := by
      calc sA * sB ≤ |sA * sB| := le_abs_self _
        _ = |sA| * |sB| := abs_mul _ _
        _ ≤ Real.sin ((angleWPrime poly - angleY poly) / 2) *
              Real.sin ((angleW poly - angleX poly) / 2) :=
            mul_le_mul hc1 hc2 (abs_nonneg _)
              (le_trans (abs_nonneg _) hc1)
    have hxy := x_add_y_mem_Ico hconv hY hX
    have hsin_xy : 0 ≤ Real.sin ((angleX poly + angleY poly) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hstepA :
        2 * Real.sin ((angleWPrime poly - angleY poly) / 2) *
          Real.sin ((angleW poly - angleX poly) / 2) *
          Real.sin ((angleX poly + angleY poly) / 2) -
        2 * sA * sB * sG ≥
        -4 * sA * sB * Real.cos (angleGamma1 poly / 2) * Real.sin (angleGamma3 poly / 2) := by
      have h1 : 2 * (sA * sB) * Real.sin ((angleX poly + angleY poly) / 2) ≤
          2 * (Real.sin ((angleWPrime poly - angleY poly) / 2) *
            Real.sin ((angleW poly - angleX poly) / 2)) *
            Real.sin ((angleX poly + angleY poly) / 2) :=
        mul_le_mul_of_nonneg_right (by linarith) hsin_xy
      have hsub : (angleGamma1 poly - angleGamma3 poly) / 2 =
          (angleX poly + angleY poly) / 2 := by
        linarith [angleGamma1_sub_angleGamma3 hconv]
      have hid : sG - Real.sin ((angleX poly + angleY poly) / 2) =
          2 * Real.cos (angleGamma1 poly / 2) * Real.sin (angleGamma3 poly / 2) := by
        rw [← hsub]; exact sin_add_sub_sin_sub
      have h2 : 2 * (sA * sB) * (Real.sin ((angleX poly + angleY poly) / 2) - sG) =
          -4 * sA * sB * Real.cos (angleGamma1 poly / 2) * Real.sin (angleGamma3 poly / 2) := by
        have : Real.sin ((angleX poly + angleY poly) / 2) - sG =
            -(2 * Real.cos (angleGamma1 poly / 2) * Real.sin (angleGamma3 poly / 2)) := by
          linarith
        rw [this]; ring
      linarith
    have hx := angleX_mem_Ico hconv hX
    have hy := angleY_mem_Ico hconv hY
    have hw := angleW_mem_Ioo hconv
    have hwp := angleWPrime_mem_Ioo hconv
    have ha3 := angleAlpha3_mem_Ioo hconv
    have hb2 := angleBeta2_mem_Ioo hconv
    have hb3 := angleBeta3_mem_Ioo hconv
    have ha4 := angleAlpha4_mem_Ioo hconv
    have hrem1 : 0 ≤ 2 * Real.sin (angleX poly) * Real.sin (angleWPrime poly / 2) *
        Real.sin (angleY poly / 2) * Real.sin (angleAlpha3 poly / 2) *
        Real.cos (angleBeta2 poly / 2) := by
      have hwp_pos : 0 < angleWPrime poly / 2 := by linarith
      have hwp_lt : angleWPrime poly / 2 < π := by linarith
      have hy_nonneg : 0 ≤ angleY poly / 2 := by linarith
      have hy_le : angleY poly / 2 ≤ π := by linarith
      have ha3_pos : 0 < angleAlpha3 poly / 2 := by linarith
      have ha3_lt : angleAlpha3 poly / 2 < π := by linarith
      have := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2.le
      have := (Real.sin_pos_of_pos_of_lt_pi hwp_pos hwp_lt).le
      have := Real.sin_nonneg_of_nonneg_of_le_pi hy_nonneg hy_le
      have := (Real.sin_pos_of_pos_of_lt_pi ha3_pos ha3_lt).le
      have := (Real.cos_pos_of_mem_Ioo (x := angleBeta2 poly / 2)
        ⟨by linarith [hb2.1], by linarith [hb2.2]⟩).le
      positivity
    have hrem2 : 0 ≤ 2 * Real.sin (angleY poly) * Real.sin (angleW poly / 2) *
        Real.sin (angleX poly / 2) * Real.sin (angleAlpha4 poly / 2) *
        Real.cos (angleBeta3 poly / 2) := by
      have hw_pos : 0 < angleW poly / 2 := by linarith
      have hw_lt : angleW poly / 2 < π := by linarith
      have hx_nonneg : 0 ≤ angleX poly / 2 := by linarith
      have hx_le : angleX poly / 2 ≤ π := by linarith
      have ha4_pos : 0 < angleAlpha4 poly / 2 := by linarith
      have ha4_lt : angleAlpha4 poly / 2 < π := by linarith
      have := Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2.le
      have := (Real.sin_pos_of_pos_of_lt_pi hw_pos hw_lt).le
      have := Real.sin_nonneg_of_nonneg_of_le_pi hx_nonneg hx_le
      have := (Real.sin_pos_of_pos_of_lt_pi ha4_pos ha4_lt).le
      have := (Real.cos_pos_of_mem_Ioo (x := angleBeta3 poly / 2)
        ⟨by linarith [hb3.1], by linarith [hb3.2]⟩).le
      positivity
    have hsinW : 2 * Real.sin (angleW poly) * Real.cos (angleX poly / 2) *
        Real.cos (angleY poly / 2) * Real.cos (angleGamma1 poly / 2) *
        Real.sin (angleGamma3 poly / 2) =
        4 * Real.cos (angleGamma1 poly / 2) * Real.sin (angleGamma3 poly / 2) *
          (Real.sin (angleW poly / 2) * Real.cos (angleW poly / 2) *
            Real.cos (angleX poly / 2) * Real.cos (angleY poly / 2)) := by
      have hw2 : Real.sin (angleW poly) = Real.sin (2 * (angleW poly / 2)) := by ring_nf
      rw [hw2, Real.sin_two_mul]; ring
    have hbnd_wx : Real.sin ((angleW poly - angleX poly) / 2) ≤
        Real.sin (angleW poly / 2) * Real.cos (angleX poly / 2) := by
      have : (angleW poly - angleX poly) / 2 = angleW poly / 2 - angleX poly / 2 := by ring
      rw [this, Real.sin_sub]
      have hcw : 0 ≤ Real.cos (angleW poly / 2) :=
        (Real.cos_pos_of_mem_Ioo (x := angleW poly / 2)
          ⟨by linarith [hw.1], by linarith [hw.2]⟩).le
      have hsx : 0 ≤ Real.sin (angleX poly / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2])
      nlinarith
    have hbnd_wpy : Real.sin ((angleWPrime poly - angleY poly) / 2) ≤
        Real.cos (angleW poly / 2) * Real.cos (angleY poly / 2) := by
      have : (angleWPrime poly - angleY poly) / 2 =
          (π / 2 - angleW poly / 2) - angleY poly / 2 := by
        rw [angleWPrime_def]; ring
      rw [this, Real.sin_sub, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
      have hsw : 0 ≤ Real.sin (angleW poly / 2) :=
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [hw.1]) (by linarith [hw.2])).le
      have hsy : 0 ≤ Real.sin (angleY poly / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hy.1]) (by linarith [hy.2])
      have hprod0 : 0 ≤ Real.sin (angleW poly / 2) * Real.sin (angleY poly / 2) :=
        mul_nonneg hsw hsy
      linarith only [hprod0]
    have hhwpy := wPrime_sub_y_mem_Ioo hconv hY
    have hhwx := w_sub_x_mem_Ioo hconv hX
    have hs_wpy_nonneg : 0 ≤ Real.sin ((angleWPrime poly - angleY poly) / 2) :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
    have hs_wx_nonneg : 0 ≤ Real.sin ((angleW poly - angleX poly) / 2) :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
    have hprod_bound : sA * sB ≤
        Real.sin (angleW poly / 2) * Real.cos (angleW poly / 2) *
          Real.cos (angleX poly / 2) * Real.cos (angleY poly / 2) := by
      have hmul : Real.sin ((angleWPrime poly - angleY poly) / 2) *
            Real.sin ((angleW poly - angleX poly) / 2) ≤
          (Real.cos (angleW poly / 2) * Real.cos (angleY poly / 2)) *
            (Real.sin (angleW poly / 2) * Real.cos (angleX poly / 2)) :=
        mul_le_mul hbnd_wpy hbnd_wx hs_wx_nonneg (le_trans hs_wpy_nonneg hbnd_wpy)
      have hring : (Real.cos (angleW poly / 2) * Real.cos (angleY poly / 2)) *
            (Real.sin (angleW poly / 2) * Real.cos (angleX poly / 2)) =
          Real.sin (angleW poly / 2) * Real.cos (angleW poly / 2) *
            Real.cos (angleX poly / 2) * Real.cos (angleY poly / 2) := by ring
      exact le_trans hprod_le_abs (hring ▸ hmul)
    have hcg1 : 0 ≤ Real.cos (angleGamma1 poly / 2) :=
      (Real.cos_pos_of_mem_Ioo (x := angleGamma1 poly / 2)
        ⟨by linarith [hg1.1], by linarith [hg1.2]⟩).le
    have hsg3 : 0 ≤ Real.sin (angleGamma3 poly / 2) :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hg3.1]) (by linarith [hg3.2])).le
    have hdiff_nonneg : 0 ≤ Real.sin (angleW poly / 2) * Real.cos (angleW poly / 2) *
        Real.cos (angleX poly / 2) * Real.cos (angleY poly / 2) - sA * sB :=
      sub_nonneg.mpr hprod_bound
    have hfinal : 0 ≤ 4 * Real.cos (angleGamma1 poly / 2) * Real.sin (angleGamma3 poly / 2) *
        (Real.sin (angleW poly / 2) * Real.cos (angleW poly / 2) *
          Real.cos (angleX poly / 2) * Real.cos (angleY poly / 2) - sA * sB) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcg1) hsg3) hdiff_nonneg
    rw [theorem_two_lhs_eq hconv, remark_five_remainder_def]
    linarith only [hfact, hrem1, hrem2, hstepA, hsinW, hfinal]

/-- Because $\gamma_1 + \gamma_2 + \gamma_3 + \gamma_4 = 2\pi$, at least one of the four cyclic
vertex relabelings of a strictly positively convex quadrilateral satisfies both
$\gamma_2 + \gamma_3 \le \pi$ and $\gamma_3 + \gamma_4 \le \pi$. -/
theorem exists_rotate_angle_le_pi {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    ∃ q : Polygon P 4, q.IsStrictlyPosConvex o ∧ quadSixSum o q = quadSixSum o poly ∧
      angleGamma2 q + angleGamma3 q ≤ π ∧ angleGamma3 q + angleGamma4 q ≤ π := by
  have hsum := sum_angleGamma_eq_two_pi hconv
  rcases le_or_gt (angleGamma2 poly + angleGamma3 poly) π with h23 | h23
  · rcases le_or_gt (angleGamma3 poly + angleGamma4 poly) π with h34 | h34
    · exact ⟨poly, hconv, rfl, h23, h34⟩
    · refine ⟨poly.rotate.rotate.rotate, ?_, ?_, ?_, ?_⟩
      · simp [hconv]
      · simp
      · simp only [angleGamma2_rotate, angleGamma3_rotate, angleGamma4_rotate, angleGamma1_rotate]
        linarith
      · simp only [angleGamma3_rotate, angleGamma4_rotate, angleGamma1_rotate, angleGamma2_rotate]
        exact h23
  · rcases le_or_gt (angleGamma3 poly + angleGamma4 poly) π with h34 | h34
    · refine ⟨poly.rotate, ?_, ?_, ?_, ?_⟩
      · simp [hconv]
      · simp
      · simp only [angleGamma2_rotate, angleGamma3_rotate]
        exact h34
      · simp only [angleGamma3_rotate, angleGamma4_rotate]
        linarith
    · refine ⟨poly.rotate.rotate, ?_, ?_, ?_, ?_⟩
      · simp [hconv]
      · simp
      · simp only [angleGamma2_rotate, angleGamma3_rotate, angleGamma4_rotate]
        linarith
      · simp only [angleGamma3_rotate, angleGamma4_rotate, angleGamma1_rotate]
        linarith

/-- **Theorem 1** (`arXiv:2112.11765`, display `(1)`, lines 140--148): for any strictly
positively convex quadrilateral $z_1 z_2 z_3 z_4$ in an oriented Euclidean plane,
$$E_{12} + E_{23} + E_{34} + E_{41} \ge E_{13} + E_{24}.$$ -/
theorem theorem_one {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    exprE13 o poly + exprE24 o poly ≤
      exprE12 o poly + exprE23 o poly + exprE34 o poly + exprE41 o poly := by
  obtain ⟨q, hq_conv, hq_sum, hq_Y, hq_X⟩ := exists_rotate_angle_le_pi hconv
  have hq_ineq := theorem_one_of_angle_le_pi hq_conv hq_Y hq_X
  have h0 : 0 ≤ quadSixSum o poly := by
    rw [← hq_sum, quadSixSum_def]; linarith
  rw [quadSixSum_def] at h0
  linarith

end MainTheorem

/-! ### Complex-Plane Specialization and Non-Vacuity Witness (`main.tex:58-148`) -/

section ComplexAndWitness

local instance instFactFinrankComplex : Fact (finrank ℝ ℂ = 2) :=
  ⟨Complex.finrank_real_complex⟩

/-- Specialization of Theorem 1 (`arXiv:2112.11765`, Section 1, lines 134--148) to four vertices
in the complex plane $\mathbb{C}$ equipped with `Complex.orientation`. -/
theorem theorem_one_complex {poly : Polygon ℂ 4}
    (hconv : poly.IsStrictlyPosConvex Complex.orientation) :
    exprE13 Complex.orientation poly + exprE24 Complex.orientation poly ≤
      exprE12 Complex.orientation poly + exprE23 Complex.orientation poly +
        exprE34 Complex.orientation poly + exprE41 Complex.orientation poly :=
  theorem_one hconv

/-- Concrete convex quadrilateral with the vertex coordinates of Figure 1 (`main.tex:68-90`):
$Z_1 = (1, -33/25)$, $Z_2 = (-1/2, -2)$, $Z_3 = (1, -4)$, $Z_4 = (5/2, -2)$. -/
noncomputable def exampleConvexQuad : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![(!₂[1, -33 / 25] : EuclideanSpace ℝ (Fin 2)), !₂[-1 / 2, -2], !₂[1, -4], !₂[5 / 2, -2]]⟩

/-- Joint verification that `exampleConvexQuad` is strictly positively convex with respect to
`EuclideanGeometry.stdPlaneOrientation`. -/
theorem exampleConvexQuad_isStrictlyPosConvex
    (hdim : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩) :
    exampleConvexQuad.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation := by
  have := hdim
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def,
    EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
  fin_cases i <;> fin_cases k <;>
    first
    | exact absurd rfl hki
    | exact absurd rfl hkr
    | (simp [exampleConvexQuad, finRotate_apply]; norm_num)

/-- Non-vacuity instantiation of Theorem 1 on `exampleConvexQuad`. -/
theorem exampleConvexQuad_ineq
    (hdim : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩) :
    exprE13 EuclideanGeometry.stdPlaneOrientation exampleConvexQuad +
        exprE24 EuclideanGeometry.stdPlaneOrientation exampleConvexQuad ≤
      exprE12 EuclideanGeometry.stdPlaneOrientation exampleConvexQuad +
        exprE23 EuclideanGeometry.stdPlaneOrientation exampleConvexQuad +
        exprE34 EuclideanGeometry.stdPlaneOrientation exampleConvexQuad +
        exprE41 EuclideanGeometry.stdPlaneOrientation exampleConvexQuad := by
  have := hdim
  exact theorem_one exampleConvexQuad_isStrictlyPosConvex

/-- Witness for Section 3, line 265 of `main.tex`: on `exampleConvexQuad`, the intermediate display
sign $-\sin\gamma_2\sin\gamma_4$ differs strictly from the true $+\sin\gamma_2\sin\gamma_4$. -/
theorem exampleConvexQuad_erratum_265
    (hdim : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩) :
    -Real.sin (angleGamma2 exampleConvexQuad) * Real.sin (angleGamma4 exampleConvexQuad) ≠
      Real.sin (angleGamma2 exampleConvexQuad) * Real.sin (angleGamma4 exampleConvexQuad) := by
  have := hdim
  have hg2 := angleGamma2_mem_Ioo exampleConvexQuad_isStrictlyPosConvex
  have hg4 := angleGamma4_mem_Ioo exampleConvexQuad_isStrictlyPosConvex
  have hs2 : 0 < Real.sin (angleGamma2 exampleConvexQuad) :=
    Real.sin_pos_of_pos_of_lt_pi hg2.1 hg2.2
  have hs4 : 0 < Real.sin (angleGamma4 exampleConvexQuad) :=
    Real.sin_pos_of_pos_of_lt_pi hg4.1 hg4.2
  have hpos : 0 < Real.sin (angleGamma2 exampleConvexQuad) *
      Real.sin (angleGamma4 exampleConvexQuad) := mul_pos hs2 hs4
  linarith

end ComplexAndWitness

end Papers.arxiv_2112_11765
