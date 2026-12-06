module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Dujella, Gökhan Soydan, "On elliptic
   curves induced by rational Diophantine quadruples", arXiv:2105.07293,
   https://arxiv.org/abs/2105.07293, DOI: https://doi.org/10.3792/pjaa.98.001. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Papers.arxiv_2105_07293.Quadruple
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.XSubT
public import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms

/-!
# Birational Quartic Inverse, Regularity Criterion, and 2-Descent Tools

This module develops the birational inverse, regularity criterion, elementary $2$-descent doubling
characterizations, and $2$-descent parity homomorphisms for elliptic curves induced by rational
Diophantine quadruples (`arXiv:2105.07293v1`, Sections 1–5):

1. **Quartic birational inverse and symmetric rational points**:
   verification that `(inducedToQuarticX, inducedToQuarticY)` maps rational points on
   `inducedCurve a b c d` (away from $dx = a(d - b)(d - c)$) back to the genus-$1$ quartic
   $Y^2 = (aX + 1)(bX + 1)(cX + 1)(dX + 1)$ as a two-sided inverse to
   `(quarticToInducedX, quarticToInducedY)`, together with the four canonical rational points
   $P_a, P_b, P_c, P_d$.
2. **Regularity criterion (`[D-irr, Proposition 1]`)**:
   proof that a rational Diophantine quadruple $(a, b, c, d)$ satisfies
   $(a + b - c - d)^2 = 4(ab + 1)(cd + 1)$ if and only if $2P = \pm Q$, and deduction that
   $3Q = \mathcal{O}$ ($Q \ne \mathcal{O}$) implies $\mathrm{ord}(P) = 6$.
3. **Knapp $2$-descent doubling criteria (`[Knapp, Theorem 4.2]`)**:
   explicit algebraic characterization of $2 \cdot E(\mathbb{Q})$ on $y^2 = x(x + p_1)(x + p_2)$,
   necessary conditions for $A, B, C \in 2 \cdot E(\mathbb{Q})$, and a positivity/non-square
   criterion excluding points of order $4$.
4. **$2$-descent parity homomorphisms and Mordell–Weil rank lower bounds**:
   construction of additive homomorphisms `descentParityHom : W.toAffine.Point →+ ZMod 2` via
   `WeierstrassCurve.Affine.μ` and $p$-adic valuations / real sign, together with a general rank
   lower-bound theorem from torsion-vanishing parity homomorphisms.

## Main declarations

In `namespace Papers.arxiv_2105_07293`:

* `inducedToQuarticY_quarticToInduced`, `quartic_equation_inducedToQuartic`, and
  `quarticToInduced_inducedToQuartic`:
  two-sided birational equivalence between the genus-$1$ quartic and `inducedCurve a b c d`.
* `pointPb`, `pointPc`, and `pointPd`:
  canonical symmetric rational points on `inducedCurve a b c d`.
* `isRegularQuadruple_iff_two_nsmul_pointP` and
  `addOrderOf_eq_six_of_two_nsmul_eq_or_neg`:
  characterization of regular quadruples via $2P = \pm Q$ and order-$6$ criterion.
* `exists_two_nsmul_eq_some_iff`, `exists_two_nsmul_eq_pointA_imp`,
  `exists_two_nsmul_eq_pointB_imp`, `exists_two_nsmul_eq_pointC_imp`, and
  `no_order_four_of_pos_of_not_isSquare`:
  elementary $2$-descent criteria on `inducedCurve a b c d`.
* `valModTwoHom`, `sgnModTwoHom`, `evalAtRoot`, `descentParityHom`, and
  `le_finrank_of_parity_hom_of_torsion`:
  $2$-descent parity homomorphisms and Mordell–Weil rank lower bounds.

## Source correspondence

* `arXiv:2105.07293v1`, Section 1 (Equation `(1)`), Section 2, Section 3 (`[Knapp, Theorem 4.2]`),
  Section 4 (`[D-irr, Proposition 1]`), and Section 5.

## Formalization notes

None.
-/

public section

open WeierstrassCurve Affine Polynomial

namespace Papers.arxiv_2105_07293

/-! ### Birational quartic inverse and canonical points -/

section QuarticInverse

/-- On the open locus $dX + 1 \ne 0$ and $(d - a)(d - b)(d - c) \ne 0$, `inducedToQuarticY` is
left inverse to `(quarticToInducedX, quarticToInducedY)`. -/
theorem inducedToQuarticY_quarticToInduced {a b c d X Y : ℚ}
    (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d) (hdX : d * X + 1 ≠ 0) :
    inducedToQuarticY a b c d (quarticToInducedX a b c d X) (quarticToInducedY a b c d X Y) =
      Y := by
  rw [inducedToQuarticY_def, inducedToQuarticX_quarticToInducedX had hbd hcd hdX]
  simp only [quarticToInducedY_def]
  have hda : d - a ≠ 0 := sub_ne_zero.mpr had.symm
  have hdb : d - b ≠ 0 := sub_ne_zero.mpr hbd.symm
  have hdc : d - c ≠ 0 := sub_ne_zero.mpr hcd.symm
  have hprod : (d - a) * (d - b) * (d - c) ≠ 0 := mul_ne_zero (mul_ne_zero hda hdb) hdc
  have hdX2 : (d * X + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hdX
  field_simp [hdX2, hprod]

/-- Any solution `(x, y)` on `inducedCurve a b c d` with $dx - a(d - b)(d - c) \ne 0$ maps via
`(inducedToQuarticX, inducedToQuarticY)` to a solution of
$Y^2 = (aX + 1)(bX + 1)(cX + 1)(dX + 1)$ with $dX + 1 \ne 0$. -/
theorem quartic_equation_inducedToQuartic {a b c d x y : ℚ}
    (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d)
    (hden : d * x - a * (d - b) * (d - c) ≠ 0)
    (heq : (inducedCurve a b c d).toAffine.Equation x y) :
    let X := inducedToQuarticX a b c d x
    let Y := inducedToQuarticY a b c d x y
    d * X + 1 ≠ 0 ∧ Y ^ 2 = (a * X + 1) * (b * X + 1) * (c * X + 1) * (d * X + 1) := by
  dsimp only
  have hda : d - a ≠ 0 := sub_ne_zero.mpr had.symm
  have hdb : d - b ≠ 0 := sub_ne_zero.mpr hbd.symm
  have hdc : d - c ≠ 0 := sub_ne_zero.mpr hcd.symm
  have hprod : (d - a) * (d - b) * (d - c) ≠ 0 := mul_ne_zero (mul_ne_zero hda hdb) hdc
  have hdX : d * inducedToQuarticX a b c d x + 1 ≠ 0 := by
    simp only [inducedToQuarticX_def]
    rw [mul_div_assoc', div_add' _ _ _ hden]
    have hnum : d * ((d - b) * (d - c) - x) + 1 * (d * x - a * (d - b) * (d - c)) =
        (d - a) * (d - b) * (d - c) := by ring
    rw [hnum]
    exact div_ne_zero hprod hden
  refine ⟨hdX, ?_⟩
  have hy2 : y ^ 2 = x * (x + (b - a) * (d - c)) * (x + (c - a) * (d - b)) :=
    (inducedCurve_equation_iff a b c d x y).mp heq
  have haX : a * inducedToQuarticX a b c d x + 1 =
      (d - a) * x / (d * x - a * (d - b) * (d - c)) := by
    simp only [inducedToQuarticX_def]
    rw [mul_div_assoc', div_add' _ _ _ hden]
    congr 1
    ring
  have hbX : b * inducedToQuarticX a b c d x + 1 =
      (d - b) * (x + (b - a) * (d - c)) / (d * x - a * (d - b) * (d - c)) := by
    simp only [inducedToQuarticX_def]
    rw [mul_div_assoc', div_add' _ _ _ hden]
    congr 1
    ring
  have hcX : c * inducedToQuarticX a b c d x + 1 =
      (d - c) * (x + (c - a) * (d - b)) / (d * x - a * (d - b) * (d - c)) := by
    simp only [inducedToQuarticX_def]
    rw [mul_div_assoc', div_add' _ _ _ hden]
    congr 1
    ring
  have hdX_eq : d * inducedToQuarticX a b c d x + 1 =
      (d - a) * (d - b) * (d - c) / (d * x - a * (d - b) * (d - c)) := by
    simp only [inducedToQuarticX_def]
    rw [mul_div_assoc', div_add' _ _ _ hden]
    congr 1
    ring
  simp only [inducedToQuarticY_def]
  rw [haX, hbX, hcX, hdX_eq, div_pow, mul_pow, hy2]
  field_simp [hprod, hden]

/-- On the open locus $dx - a(d - b)(d - c) \ne 0$ and $(d - a)(d - b)(d - c) \ne 0$,
`(quarticToInducedX, quarticToInducedY)` is left inverse to
`(inducedToQuarticX, inducedToQuarticY)`. -/
theorem quarticToInduced_inducedToQuartic {a b c d x y : ℚ}
    (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d)
    (hden : d * x - a * (d - b) * (d - c) ≠ 0) :
    quarticToInducedX a b c d (inducedToQuarticX a b c d x) = x ∧
      quarticToInducedY a b c d (inducedToQuarticX a b c d x) (inducedToQuarticY a b c d x y) =
        y := by
  have hda : d - a ≠ 0 := sub_ne_zero.mpr had.symm
  have hdb : d - b ≠ 0 := sub_ne_zero.mpr hbd.symm
  have hdc : d - c ≠ 0 := sub_ne_zero.mpr hcd.symm
  have hprod : (d - a) * (d - b) * (d - c) ≠ 0 := mul_ne_zero (mul_ne_zero hda hdb) hdc
  have haX : a * inducedToQuarticX a b c d x + 1 =
      (d - a) * x / (d * x - a * (d - b) * (d - c)) := by
    simp only [inducedToQuarticX_def]
    rw [mul_div_assoc', div_add' _ _ _ hden]
    congr 1
    ring
  have hdX_eq : d * inducedToQuarticX a b c d x + 1 =
      (d - a) * (d - b) * (d - c) / (d * x - a * (d - b) * (d - c)) := by
    simp only [inducedToQuarticX_def]
    rw [mul_div_assoc', div_add' _ _ _ hden]
    congr 1
    ring
  have hdX_ne : d * inducedToQuarticX a b c d x + 1 ≠ 0 := by
    rw [hdX_eq]
    exact div_ne_zero hprod hden
  refine ⟨?_, ?_⟩
  · simp only [quarticToInducedX_def]
    rw [haX, hdX_eq]
    field_simp [hprod, hden]
  · simp only [quarticToInducedY_def, inducedToQuarticY_def]
    field_simp [hdX_ne, hprod]

/-- The canonical rational point $P_b = ((a - b)(d - b), (a - b)(c - b)(d - b))$ on
`inducedCurve a b c d`. -/
def pointPb (a b c d : ℚ) (hE : (inducedCurve a b c d).IsElliptic) :
    (inducedCurve a b c d).toAffine.Point :=
  .some ((a - b) * (d - b)) ((a - b) * (c - b) * (d - b))
    (inducedCurve_nonsingular_of_equation hE (by ring))

theorem pointPb_def (a b c d : ℚ) (hE : (inducedCurve a b c d).IsElliptic) :
    pointPb a b c d hE =
      .some ((a - b) * (d - b)) ((a - b) * (c - b) * (d - b))
        (inducedCurve_nonsingular_of_equation hE (by ring)) := by
  rw [pointPb]

/-- The canonical rational point $P_c = ((a - c)(d - c), (a - c)(b - c)(d - c))$ on
`inducedCurve a b c d`. -/
def pointPc (a b c d : ℚ) (hE : (inducedCurve a b c d).IsElliptic) :
    (inducedCurve a b c d).toAffine.Point :=
  .some ((a - c) * (d - c)) ((a - c) * (b - c) * (d - c))
    (inducedCurve_nonsingular_of_equation hE (by ring))

theorem pointPc_def (a b c d : ℚ) (hE : (inducedCurve a b c d).IsElliptic) :
    pointPc a b c d hE =
      .some ((a - c) * (d - c)) ((a - c) * (b - c) * (d - c))
        (inducedCurve_nonsingular_of_equation hE (by ring)) := by
  rw [pointPc]

/-- The canonical rational point $P_d = ((d - b)(d - c), (d - a)(d - b)(d - c))$ on
`inducedCurve a b c d`, corresponding to $(X, Y) = (0, 1)$ on the quartic. -/
def pointPd (a b c d : ℚ) (hE : (inducedCurve a b c d).IsElliptic) :
    (inducedCurve a b c d).toAffine.Point :=
  .some ((d - b) * (d - c)) ((d - a) * (d - b) * (d - c))
    (inducedCurve_nonsingular_of_equation hE (by ring))

theorem pointPd_def (a b c d : ℚ) (hE : (inducedCurve a b c d).IsElliptic) :
    pointPd a b c d hE =
      .some ((d - b) * (d - c)) ((d - a) * (d - b) * (d - c))
        (inducedCurve_nonsingular_of_equation hE (by ring)) := by
  rw [pointPd]

end QuarticInverse

/-! ### Regularity criterion (`[D-irr, Proposition 1]`) -/

section RegularityCriterion

/-- Explicit formula for `2 • pointP a b c d hE` when `(b - a)(c - a)(d - a) ≠ 0`, showing its
`x`-coordinate differs from `(a * d + 1) * (b * c + 1)` by
`((a + b - c - d) ^ 2 - 4 * (a * b + 1) * (c * d + 1)) / 4`. -/
theorem two_nsmul_pointP_eq_some {a b c d : ℚ} (hE : (inducedCurve a b c d).IsElliptic)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
    ∃ (y₂ : ℚ) (hns : (inducedCurve a b c d).toAffine.Nonsingular
      ((a * d + 1) * (b * c + 1) +
        ((a + b - c - d) ^ 2 - 4 * (a * b + 1) * (c * d + 1)) / 4) y₂),
      2 • pointP a b c d hE = .some _ y₂ hns := by
  have hy_ne : (b - a) * (c - a) * (d - a) ≠
      (inducedCurve a b c d).toAffine.negY ((b - a) * (c - a))
        ((b - a) * (c - a) * (d - a)) := by
    simp only [negY, inducedCurve_a₁, inducedCurve_a₃]
    intro h0
    have hy0 : (b - a) * (c - a) * (d - a) = 0 := by linear_combination (1 / 2 : ℚ) * h0
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hac.symm))
      (sub_ne_zero.mpr had.symm) hy0
  have h2y_ne : 2 * ((b - a) * (c - a) * (d - a)) ≠ 0 :=
    mul_ne_zero two_ne_zero (mul_ne_zero
      (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hac.symm))
      (sub_ne_zero.mpr had.symm))
  have h2y : (b - a) * (c - a) * (d - a) -
      (inducedCurve a b c d).toAffine.negY ((b - a) * (c - a))
        ((b - a) * (c - a) * (d - a)) =
      2 * ((b - a) * (c - a) * (d - a)) := by
    simp only [negY, inducedCurve_a₁, inducedCurve_a₃]
    ring
  have hx_eq :
      (inducedCurve a b c d).toAffine.addX ((b - a) * (c - a)) ((b - a) * (c - a))
        ((inducedCurve a b c d).toAffine.slope ((b - a) * (c - a)) ((b - a) * (c - a))
          ((b - a) * (c - a) * (d - a)) ((b - a) * (c - a) * (d - a))) =
      (a * d + 1) * (b * c + 1) +
        ((a + b - c - d) ^ 2 - 4 * (a * b + 1) * (c * d + 1)) / 4 := by
    rw [Affine.slope_of_Y_ne rfl hy_ne, inducedCurve_a₁, zero_mul, sub_zero, h2y]
    simp only [addX, inducedCurve_a₁, inducedCurve_a₂, inducedCurve_a₄]
    field_simp [h2y_ne]
    ring
  have hnsP : (inducedCurve a b c d).toAffine.Nonsingular ((b - a) * (c - a))
      ((b - a) * (c - a) * (d - a)) :=
    inducedCurve_nonsingular_of_equation hE (by ring)
  rw [two_nsmul, pointP_def, Point.add_self_of_Y_ne hy_ne]
  set y₂ := (inducedCurve a b c d).toAffine.addY ((b - a) * (c - a)) ((b - a) * (c - a))
    ((b - a) * (c - a) * (d - a))
    ((inducedCurve a b c d).toAffine.slope ((b - a) * (c - a)) ((b - a) * (c - a))
      ((b - a) * (c - a) * (d - a)) ((b - a) * (c - a) * (d - a)))
  have hns₀ := Affine.nonsingular_add hnsP hnsP fun hxy ↦ hy_ne hxy.right
  have hns₁ : (inducedCurve a b c d).toAffine.Nonsingular
      ((a * d + 1) * (b * c + 1) +
        ((a + b - c - d) ^ 2 - 4 * (a * b + 1) * (c * d + 1)) / 4) y₂ := by
    rwa [← hx_eq]
  refine ⟨y₂, hns₁, ?_⟩
  simp only [Point.some.injEq, hx_eq]
  exact ⟨trivial, rfl⟩

/-- **`[D-irr, Proposition 1]`**: For pairwise distinct rationals `(a, b, c, d)` with square-root
witnesses `r_ab, ..., r_cd`, the quadruple is regular (`(a + b - c - d)^2 = 4(ab + 1)(cd + 1)`)
if and only if `2 • pointP = pointQ ∨ 2 • pointP = -pointQ` (`arXiv:2105.07293v1`, Section 4). -/
theorem isRegularQuadruple_iff_two_nsmul_pointP {a b c d r_ab r_ac r_ad r_bc r_bd r_cd : ℚ}
    (hE : (inducedCurve a b c d).IsElliptic)
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (had_ne : a ≠ d)
    (hab : r_ab ^ 2 = a * b + 1) (hac : r_ac ^ 2 = a * c + 1) (had : r_ad ^ 2 = a * d + 1)
    (hbc : r_bc ^ 2 = b * c + 1) (hbd : r_bd ^ 2 = b * d + 1) (hcd : r_cd ^ 2 = c * d + 1) :
    IsRegularQuadruple a b c d ↔
      2 • pointP a b c d hE =
        pointQ a b c d r_ab r_ac r_ad r_bc r_bd r_cd hE hab hac had hbc hbd hcd ∨
      2 • pointP a b c d hE =
        -pointQ a b c d r_ab r_ac r_ad r_bc r_bd r_cd hE hab hac had hbc hbd hcd := by
  obtain ⟨y₂, hns₂, h2P⟩ := two_nsmul_pointP_eq_some hE hab_ne hac_ne had_ne
  set xQ := (a * d + 1) * (b * c + 1)
  set yQ := r_ab * r_ac * r_ad * r_bc * r_bd * r_cd
  have hnegQ :
      -pointQ a b c d r_ab r_ac r_ad r_bc r_bd r_cd hE hab hac had hbc hbd hcd =
        .some xQ (-yQ) (inducedCurve_nonsingular_of_equation hE <| by
          have hp1 :
              (a * d + 1) * (b * c + 1) + (b - a) * (d - c) = (a * c + 1) * (b * d + 1) := by
            ring
          have hp2 :
              (a * d + 1) * (b * c + 1) + (c - a) * (d - b) = (a * b + 1) * (c * d + 1) := by
            ring
          change (-yQ) ^ 2 =
            ((a * d + 1) * (b * c + 1)) *
              ((a * d + 1) * (b * c + 1) + (b - a) * (d - c)) *
              ((a * d + 1) * (b * c + 1) + (c - a) * (d - b))
          rw [hp1, hp2, ← hab, ← hac, ← had, ← hbc, ← hbd, ← hcd]
          dsimp only [yQ]
          ring) := by
    rw [pointQ_def, Point.neg_some]
    simp only [negY, inducedCurve_a₁, inducedCurve_a₃, zero_mul, sub_zero]
    rfl
  constructor
  · intro hreg
    have hdiff : ((a + b - c - d) ^ 2 - 4 * (a * b + 1) * (c * d + 1)) / 4 = 0 := by
      rw [isRegularQuadruple_def] at hreg
      linarith
    have hy₂_eq : y₂ ^ 2 = yQ ^ 2 := by
      have heq₂ := (inducedCurve_equation_iff a b c d _ y₂).mp hns₂.left
      rw [hdiff, add_zero] at heq₂
      have hp1 :
          (a * d + 1) * (b * c + 1) + (b - a) * (d - c) = (a * c + 1) * (b * d + 1) := by
        ring
      have hp2 :
          (a * d + 1) * (b * c + 1) + (c - a) * (d - b) = (a * b + 1) * (c * d + 1) := by
        ring
      rw [heq₂, hp1, hp2]
      dsimp only [xQ, yQ]
      rw [← hab, ← hac, ← had, ← hbc, ← hbd, ← hcd]
      ring
    have hy_cases : y₂ = yQ ∨ y₂ = -yQ := sq_eq_sq_iff_eq_or_eq_neg.mp hy₂_eq
    rcases hy_cases with rfl | rfl
    · left
      rw [h2P, pointQ_def, Point.some.injEq]
      exact ⟨by linarith, rfl⟩
    · right
      rw [h2P, hnegQ, Point.some.injEq]
      exact ⟨by linarith, rfl⟩
  · rintro (h | h)
    · rw [h2P, pointQ_def, Point.some.injEq] at h
      rw [isRegularQuadruple_def]
      linarith [h.1]
    · rw [h2P, hnegQ, Point.some.injEq] at h
      rw [isRegularQuadruple_def]
      linarith [h.1]

/-- If `2 • P = Q` or `2 • P = -Q`, `3 • Q = 0`, `Q ≠ 0`, and `3 • P ≠ 0`, then `addOrderOf P = 6`.
Notice that `3 • P ≠ 0` is essential (equivalently `2 • P ≠ -P`): when `Q = -P` has order `3`,
`2 • P = Q` holds while `addOrderOf P = 3`. -/
theorem addOrderOf_eq_six_of_two_nsmul_eq_or_neg {E : WeierstrassCurve ℚ}
    {P Q : E.toAffine.Point} (hPQ : 2 • P = Q ∨ 2 • P = -Q)
    (h3Q : 3 • Q = 0) (hQ : Q ≠ 0) (h3P : 3 • P ≠ 0) :
    addOrderOf P = 6 := by
  have h2P_ne : 2 • P ≠ 0 := by
    rcases hPQ with h | h <;> rw [h]
    · exact hQ
    · exact neg_ne_zero.mpr hQ
  have h6P : 6 • P = 0 := by
    have h6 : 6 • P = 3 • (2 • P) := by rw [← mul_nsmul]
    rw [h6]
    rcases hPQ with h | h <;> rw [h]
    · exact h3Q
    · rw [show (3 : ℕ) • (-Q) = -(3 • Q) by module, h3Q, neg_zero]
  rw [addOrderOf_eq_iff (by decide)]
  refine ⟨h6P, fun m hm hm0 hmP ↦ ?_⟩
  match m with
  | 0 => exact absurd hm0 (lt_irrefl 0)
  | 1 =>
    rw [one_nsmul] at hmP
    exact h2P_ne (by rw [hmP, nsmul_zero])
  | 2 => exact h2P_ne hmP
  | 3 => exact h3P hmP
  | 4 =>
    have h2P0 : 2 • P = 0 := by
      have : 2 • P = 6 • P - 4 • P := by module
      rw [h6P, hmP, sub_zero] at this
      exact this
    exact h2P_ne h2P0
  | 5 =>
    have hP0 : P = 0 := by
      have : P = 6 • P - 5 • P := by module
      rw [h6P, hmP, sub_zero] at this
      exact this
    exact h2P_ne (by rw [hP0, nsmul_zero])
  | _ + 6 => exact absurd hm (by omega)

end RegularityCriterion

/-! ### Elementary 2-descent doubling criteria (`[Knapp, Theorem 4.2]`) -/

section TwoDescentDoubling

/-- On `inducedCurve a b c d`, any affine point `R = .some x y hns` with `y ≠ 0` has
`2 • R = .some x₂ y₂ hns₂` where `x₂`, `x₂ + p₁`, and `x₂ + p₂` are explicit squares in `ℚ`. -/
theorem two_nsmul_some_squares {a b c d x y : ℚ}
    (hns : (inducedCurve a b c d).toAffine.Nonsingular x y)
    (hy : y ≠ 0) :
    let p₁ := (b - a) * (d - c)
    let p₂ := (c - a) * (d - b)
    ∃ (x₂ y₂ : ℚ) (hns₂ : (inducedCurve a b c d).toAffine.Nonsingular x₂ y₂),
      2 • (Point.some x y hns : (inducedCurve a b c d).toAffine.Point) = .some x₂ y₂ hns₂ ∧
      x₂ = ((x ^ 2 - p₁ * p₂) / (2 * y)) ^ 2 ∧
      x₂ + p₁ = ((x ^ 2 + 2 * p₁ * x + p₁ * p₂) / (2 * y)) ^ 2 ∧
      x₂ + p₂ = ((x ^ 2 + 2 * p₂ * x + p₁ * p₂) / (2 * y)) ^ 2 := by
  dsimp only
  have hy_ne : y ≠ (inducedCurve a b c d).toAffine.negY x y := by
    simp only [negY, inducedCurve_a₁, inducedCurve_a₃]
    intro h0
    exact hy (by linear_combination (1 / 2 : ℚ) * h0)
  have h2y_ne : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hy
  have h2y : y - (inducedCurve a b c d).toAffine.negY x y = 2 * y := by
    simp only [negY, inducedCurve_a₁, inducedCurve_a₃]
    ring
  have heq : y ^ 2 = x * (x + (b - a) * (d - c)) * (x + (c - a) * (d - b)) :=
    (inducedCurve_equation_iff a b c d x y).mp hns.left
  have hsl : (inducedCurve a b c d).toAffine.slope x x y y =
      (3 * x ^ 2 + 2 * (inducedCurve a b c d).a₂ * x + (inducedCurve a b c d).a₄) / (2 * y) := by
    rw [Affine.slope_of_Y_ne rfl hy_ne, inducedCurve_a₁, zero_mul, sub_zero, h2y]
  have hns₀ := Affine.nonsingular_add hns hns fun hxy ↦ hy_ne hxy.right
  set x₂ := (inducedCurve a b c d).toAffine.addX x x
    ((inducedCurve a b c d).toAffine.slope x x y y)
  set y₂ := (inducedCurve a b c d).toAffine.addY x x y
    ((inducedCurve a b c d).toAffine.slope x x y y)
  refine ⟨x₂, y₂, hns₀, ?_, ?_, ?_, ?_⟩
  · rw [two_nsmul, Point.add_self_of_Y_ne hy_ne]
  · simp only [x₂, addX, hsl, inducedCurve_a₁, inducedCurve_a₂, inducedCurve_a₄]
    field_simp [h2y_ne]
    rw [heq]
    ring
  · simp only [x₂, addX, hsl, inducedCurve_a₁, inducedCurve_a₂, inducedCurve_a₄]
    field_simp [h2y_ne]
    rw [heq]
    ring
  · simp only [x₂, addX, hsl, inducedCurve_a₁, inducedCurve_a₂, inducedCurve_a₄]
    field_simp [h2y_ne]
    rw [heq]
    ring

/-- Reverse half of `[Knapp, Theorem 4.2]`: if `x₁, x₁ + p₁, x₁ + p₂` are all squares in `ℚ` for
an affine point `(x₁, y₁)` on `inducedCurve a b c d` with `p₁ ≠ 0, p₂ ≠ 0, p₁ ≠ p₂`, then
`(x₁, y₁) ∈ 2 • E(ℚ)`. -/
theorem exists_two_nsmul_eq_some_of_isSquare {a b c d x₁ y₁ : ℚ}
    (hE : (inducedCurve a b c d).IsElliptic)
    (hp₁ : (b - a) * (d - c) ≠ 0) (hp₂ : (c - a) * (d - b) ≠ 0)
    (hp₁₂ : (b - a) * (d - c) ≠ (c - a) * (d - b))
    (hns₁ : (inducedCurve a b c d).toAffine.Nonsingular x₁ y₁)
    (hs₀ : IsSquare x₁) (hs₁ : IsSquare (x₁ + (b - a) * (d - c)))
    (hs₂ : IsSquare (x₁ + (c - a) * (d - b))) :
    ∃ R : (inducedCurve a b c d).toAffine.Point,
      2 • R = .some x₁ y₁ hns₁ := by
  rcases hs₀ with ⟨r₀, hr₀_raw⟩
  rcases hs₁ with ⟨r₁, hr₁_raw⟩
  rcases hs₂ with ⟨r₂, hr₂_raw⟩
  have hr₀ : r₀ ^ 2 = x₁ := by linear_combination -hr₀_raw
  have hr₁ : r₁ ^ 2 = x₁ + (b - a) * (d - c) := by linear_combination -hr₁_raw
  have hr₂ : r₂ ^ 2 = x₁ + (c - a) * (d - b) := by linear_combination -hr₂_raw
  have heq : y₁ ^ 2 = x₁ * (x₁ + (b - a) * (d - c)) * (x₁ + (c - a) * (d - b)) :=
    (inducedCurve_equation_iff a b c d x₁ y₁).mp hns₁.left
  have hy_sq : (r₀ * r₁ * r₂) ^ 2 = y₁ ^ 2 := by
    rw [heq]
    rw [← hr₀]
    calc
      (r₀ * r₁ * r₂) ^ 2 = r₀ ^ 2 * r₁ ^ 2 * r₂ ^ 2 := by ring
      _ = r₀ ^ 2 * (r₀ ^ 2 + (b - a) * (d - c)) * (r₀ ^ 2 + (c - a) * (d - b)) := by
          rw [hr₁, hr₂, hr₀]
  have hy_cases : r₀ * r₁ * r₂ = y₁ ∨ r₀ * r₁ * r₂ = -y₁ :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq
  have hnsR : ∀ (u₀ u₁ u₂ : ℚ), u₀ ^ 2 = x₁ → u₁ ^ 2 = x₁ + (b - a) * (d - c) →
      u₂ ^ 2 = x₁ + (c - a) * (d - b) →
      (inducedCurve a b c d).toAffine.Nonsingular ((u₀ + u₁) * (u₀ + u₂))
        ((u₀ + u₁) * (u₀ + u₂) * (u₁ + u₂)) := by
    intro u₀ u₁ u₂ hu₀ hu₁ hu₂
    refine inducedCurve_nonsingular_of_equation hE ?_
    have h1 : (b - a) * (d - c) = u₁ ^ 2 - u₀ ^ 2 := by linear_combination -hu₁ + hu₀
    have h2 : (c - a) * (d - b) = u₂ ^ 2 - u₀ ^ 2 := by linear_combination -hu₂ + hu₀
    rw [h1, h2]
    ring
  have hdouble : ∀ (u₀ u₁ u₂ : ℚ) (hu₀ : u₀ ^ 2 = x₁)
      (hu₁ : u₁ ^ 2 = x₁ + (b - a) * (d - c)) (hu₂ : u₂ ^ 2 = x₁ + (c - a) * (d - b))
      (hyprod : u₀ * u₁ * u₂ = y₁) (hyR : (u₀ + u₁) * (u₀ + u₂) * (u₁ + u₂) ≠ 0),
      2 • (Point.some ((u₀ + u₁) * (u₀ + u₂)) ((u₀ + u₁) * (u₀ + u₂) * (u₁ + u₂))
        (hnsR u₀ u₁ u₂ hu₀ hu₁ hu₂) : (inducedCurve a b c d).toAffine.Point) =
        .some x₁ y₁ hns₁ := by
    intro u₀ u₁ u₂ hu₀ hu₁ hu₂ hyprod hyR
    have hy_ne : (u₀ + u₁) * (u₀ + u₂) * (u₁ + u₂) ≠
        (inducedCurve a b c d).toAffine.negY ((u₀ + u₁) * (u₀ + u₂))
          ((u₀ + u₁) * (u₀ + u₂) * (u₁ + u₂)) := by
      simp only [negY, inducedCurve_a₁, inducedCurve_a₃]
      intro h0
      exact hyR (by linear_combination (1 / 2 : ℚ) * h0)
    have h2y_ne : 2 * ((u₀ + u₁) * (u₀ + u₂) * (u₁ + u₂)) ≠ 0 := mul_ne_zero two_ne_zero hyR
    have h2y : (u₀ + u₁) * (u₀ + u₂) * (u₁ + u₂) -
        (inducedCurve a b c d).toAffine.negY ((u₀ + u₁) * (u₀ + u₂))
          ((u₀ + u₁) * (u₀ + u₂) * (u₁ + u₂)) =
        2 * ((u₀ + u₁) * (u₀ + u₂) * (u₁ + u₂)) := by
      simp only [negY, inducedCurve_a₁, inducedCurve_a₃]
      ring
    have h1 : (b - a) * (d - c) = u₁ ^ 2 - u₀ ^ 2 := by linear_combination -hu₁ + hu₀
    have h2 : (c - a) * (d - b) = u₂ ^ 2 - u₀ ^ 2 := by linear_combination -hu₂ + hu₀
    have hsl : (inducedCurve a b c d).toAffine.slope ((u₀ + u₁) * (u₀ + u₂))
        ((u₀ + u₁) * (u₀ + u₂)) ((u₀ + u₁) * (u₀ + u₂) * (u₁ + u₂))
        ((u₀ + u₁) * (u₀ + u₂) * (u₁ + u₂)) = u₀ + u₁ + u₂ := by
      rw [Affine.slope_of_Y_ne rfl hy_ne, inducedCurve_a₁, zero_mul, sub_zero, h2y,
        div_eq_iff h2y_ne]
      simp only [inducedCurve_a₂, inducedCurve_a₄]
      rw [h1, h2]
      ring
    rw [two_nsmul, Point.add_self_of_Y_ne hy_ne, Point.some.injEq]
    refine ⟨?_, ?_⟩
    · simp only [addX, hsl, inducedCurve_a₁, inducedCurve_a₂]
      rw [h1, h2, ← hu₀]
      ring
    · simp only [addY, addX, negAddY, negY, hsl, inducedCurve_a₁, inducedCurve_a₂,
        inducedCurve_a₃]
      rw [h1, h2, ← hyprod]
      ring
  have hex_good : ∃ u₀ u₁ u₂ : ℚ,
      u₀ ^ 2 = x₁ ∧ u₁ ^ 2 = x₁ + (b - a) * (d - c) ∧ u₂ ^ 2 = x₁ + (c - a) * (d - b) ∧
      u₀ * u₁ * u₂ = y₁ := by
    rcases hy_cases with h | h
    · exact ⟨r₀, r₁, r₂, hr₀, hr₁, hr₂, h⟩
    · exact ⟨-r₀, r₁, r₂, by linear_combination hr₀, hr₁, hr₂, by linear_combination -h⟩
  rcases hex_good with ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, hyprod⟩
  have hu10 : u₁ ^ 2 - u₀ ^ 2 = (b - a) * (d - c) := by
    rw [hu₁, hu₀]
    ring
  have hu20 : u₂ ^ 2 - u₀ ^ 2 = (c - a) * (d - b) := by
    rw [hu₂, hu₀]
    ring
  have hu21 : u₂ ^ 2 - u₁ ^ 2 = (c - a) * (d - b) - (b - a) * (d - c) := by
    linear_combination hu20 - hu10
  have hu01_ne : u₀ + u₁ ≠ 0 := fun h ↦ hp₁ (by
    have hsq : u₁ ^ 2 - u₀ ^ 2 = 0 := by linear_combination (u₁ - u₀) * h
    exact hu10 ▸ hsq)
  have hu02_ne : u₀ + u₂ ≠ 0 := fun h ↦ hp₂ (by
    have hsq : u₂ ^ 2 - u₀ ^ 2 = 0 := by linear_combination (u₂ - u₀) * h
    exact hu20 ▸ hsq)
  by_cases hu12 : u₁ + u₂ = 0
  · have hu0_zero : u₀ = 0 := by
      have hsq : u₂ ^ 2 - u₁ ^ 2 = 0 := by linear_combination (u₂ - u₁) * hu12
      exact absurd (hu21 ▸ hsq) (sub_ne_zero.mpr hp₁₂.symm)
    have hu2'_ne : u₀ + -u₂ ≠ 0 := by
      rw [hu0_zero, zero_add, neg_ne_zero]
      intro h0
      rw [hu0_zero, h0] at hu20
      have h0' : (c - a) * (d - b) = 0 := by linarith
      exact hp₂ h0'
    have hu12'_ne : u₁ + -u₂ ≠ 0 := by
      intro h0
      have hu1_zero : u₁ = 0 := by linear_combination (1 / 2 : ℚ) * (hu12 + h0)
      rw [hu0_zero, hu1_zero] at hu10
      have h0' : (b - a) * (d - c) = 0 := by linarith
      exact hp₁ h0'
    have hyprod' : u₀ * u₁ * (-u₂) = y₁ := by
      rw [hu0_zero] at hyprod ⊢
      linarith
    exact ⟨_, hdouble u₀ u₁ (-u₂) hu₀ hu₁ (by linear_combination hu₂) hyprod'
      (mul_ne_zero (mul_ne_zero hu01_ne hu2'_ne) hu12'_ne)⟩
  · exact ⟨_, hdouble u₀ u₁ u₂ hu₀ hu₁ hu₂ hyprod
      (mul_ne_zero (mul_ne_zero hu01_ne hu02_ne) hu12)⟩

/-- **`[Knapp, Theorem 4.2]`**: An affine point `(x₁, y₁)` on `inducedCurve a b c d` (for pairwise
distinct `a, b, c, d`) lies in `2 • E(ℚ)` if and only if `x₁`, `x₁ + (b - a)(d - c)`, and
`x₁ + (c - a)(d - b)` are all squares in `ℚ` (`arXiv:2105.07293v1`, Section 3). -/
theorem exists_two_nsmul_eq_some_iff {a b c d x₁ y₁ : ℚ}
    (hE : (inducedCurve a b c d).IsElliptic)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hns₁ : (inducedCurve a b c d).toAffine.Nonsingular x₁ y₁) :
    (∃ R : (inducedCurve a b c d).toAffine.Point, 2 • R = .some x₁ y₁ hns₁) ↔
      IsSquare x₁ ∧ IsSquare (x₁ + (b - a) * (d - c)) ∧ IsSquare (x₁ + (c - a) * (d - b)) := by
  have hp₁ : (b - a) * (d - c) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hcd.symm)
  have hp₂ : (c - a) * (d - b) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hac.symm) (sub_ne_zero.mpr hbd.symm)
  have hp₁₂ : (b - a) * (d - c) ≠ (c - a) * (d - b) := by
    intro h0
    have hfac : (c - a) * (d - b) - (b - a) * (d - c) = (c - b) * (d - a) := by ring
    exact mul_ne_zero (sub_ne_zero.mpr hbc.symm) (sub_ne_zero.mpr had.symm)
      (by linear_combination -hfac - h0)
  constructor
  · rintro ⟨R, hR⟩
    cases R with
    | zero =>
      have h0 : (2 : ℕ) • (0 : (inducedCurve a b c d).toAffine.Point) = 0 := nsmul_zero 0
      change (2 : ℕ) • (0 : (inducedCurve a b c d).toAffine.Point) = .some x₁ y₁ hns₁ at hR
      rw [h0] at hR
      exact absurd hR (Point.some_ne_zero _).symm
    | @some x y hns =>
      by_cases hy : y = 0
      · subst hy
        have hy_eq : (0 : ℚ) = (inducedCurve a b c d).toAffine.negY x 0 := by simp [negY]
        rw [two_nsmul, Point.add_self_of_Y_eq hy_eq] at hR
        exact absurd hR (Point.some_ne_zero _).symm
      · obtain ⟨x₂, y₂, hns₂, h2R, hx₂, hx₂p1, hx₂p2⟩ := two_nsmul_some_squares hns hy
        rw [h2R, Point.some.injEq] at hR
        rcases hR with ⟨rfl, rfl⟩
        exact ⟨⟨_, by rw [hx₂, sq]⟩, ⟨_, by rw [hx₂p1, sq]⟩, ⟨_, by rw [hx₂p2, sq]⟩⟩
  · rintro ⟨hs₀, hs₁, hs₂⟩
    exact exists_two_nsmul_eq_some_of_isSquare hE hp₁ hp₂ hp₁₂ hns₁ hs₀ hs₁ hs₂

/-- If `pointA = (0, 0)` lies in `2 • E(ℚ)`, then `(b - a)(d - c)` and `(c - a)(d - b)` are
squares in `ℚ`. -/
theorem exists_two_nsmul_eq_pointA_imp {a b c d : ℚ}
    (hE : (inducedCurve a b c d).IsElliptic)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hA : ∃ R : (inducedCurve a b c d).toAffine.Point, 2 • R = pointA a b c d hE) :
    IsSquare ((b - a) * (d - c)) ∧ IsSquare ((c - a) * (d - b)) := by
  rw [pointA_def, exists_two_nsmul_eq_some_iff hE hab hac had hbc hbd hcd] at hA
  simpa only [zero_add] using hA.2

/-- If `pointB = (-(b - a)(d - c), 0)` lies in `2 • E(ℚ)`, then `-((b - a)(d - c))` is a square
in `ℚ`. -/
theorem exists_two_nsmul_eq_pointB_imp {a b c d : ℚ}
    (hE : (inducedCurve a b c d).IsElliptic)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hB : ∃ R : (inducedCurve a b c d).toAffine.Point, 2 • R = pointB a b c d hE) :
    IsSquare (-((b - a) * (d - c))) := by
  rw [pointB_def, exists_two_nsmul_eq_some_iff hE hab hac had hbc hbd hcd] at hB
  exact hB.1

/-- If `pointC = (-(c - a)(d - b), 0)` lies in `2 • E(ℚ)`, then `-((c - a)(d - b))` is a square
in `ℚ`. -/
theorem exists_two_nsmul_eq_pointC_imp {a b c d : ℚ}
    (hE : (inducedCurve a b c d).IsElliptic)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hC : ∃ R : (inducedCurve a b c d).toAffine.Point, 2 • R = pointC a b c d hE) :
    IsSquare (-((c - a) * (d - b))) := by
  rw [pointC_def, exists_two_nsmul_eq_some_iff hE hab hac had hbc hbd hcd] at hC
  exact hC.1

/-- Any point `T` on `inducedCurve a b c d` with `2 • T = 0` is one of `0, A, B, C`. -/
theorem eq_zero_or_pointA_or_pointB_or_pointC_of_two_nsmul_eq_zero {a b c d : ℚ}
    (hE : (inducedCurve a b c d).IsElliptic)
    {T : (inducedCurve a b c d).toAffine.Point} (h2T : 2 • T = 0) :
    T = 0 ∨ T = pointA a b c d hE ∨ T = pointB a b c d hE ∨ T = pointC a b c d hE := by
  cases T with
  | zero => exact Or.inl rfl
  | @some x y hns =>
    have hy0 : y = 0 := y_eq_zero_of_order_two (two_ne_zero : (2 : ℚ) ≠ 0) hns h2T
    have heq := (inducedCurve_equation_iff a b c d x 0).mp (hy0 ▸ hns.left)
    have hprod : x * (x + (b - a) * (d - c)) * (x + (c - a) * (d - b)) = 0 := by
      linear_combination -heq
    have hx_cases : x = 0 ∨ x + (b - a) * (d - c) = 0 ∨ x + (c - a) * (d - b) = 0 := by
      rcases mul_eq_zero.mp hprod with h12 | hp2
      · rcases mul_eq_zero.mp h12 with hx | hp1
        · exact Or.inl hx
        · exact Or.inr (Or.inl hp1)
      · exact Or.inr (Or.inr hp2)
    rcases hx_cases with hx | hp1 | hp2
    · exact Or.inr (Or.inl (by simp [pointA_def, hx, hy0]))
    · have hx : x = -((b - a) * (d - c)) := by linear_combination hp1
      exact Or.inr (Or.inr (Or.inl (by simp [pointB_def, hx, hy0])))
    · have hx : x = -((c - a) * (d - b)) := by linear_combination hp2
      exact Or.inr (Or.inr (Or.inr (by simp [pointC_def, hx, hy0])))

/-- General `2`-descent criterion excluding rational points of order `4` on `inducedCurve a b c d`:
if `A ∉ 2 • E(ℚ)`, `B ∉ 2 • E(ℚ)`, and `C ∉ 2 • E(ℚ)`, then no rational point has order `4`. -/
theorem no_order_four_of_not_isSquare {a b c d : ℚ}
    (hE : (inducedCurve a b c d).IsElliptic)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hA : ¬ IsSquare ((b - a) * (d - c)) ∨ ¬ IsSquare ((c - a) * (d - b)))
    (hB : ¬ IsSquare (-((b - a) * (d - c))))
    (hC : ¬ IsSquare (-((c - a) * (d - b)))) :
    ∀ R : (inducedCurve a b c d).toAffine.Point, addOrderOf R ≠ 4 := by
  intro R hR
  have h4R : 4 • R = 0 := hR ▸ addOrderOf_nsmul_eq_zero R
  have h2R_ne : 2 • R ≠ 0 := by
    intro h0
    have hdvd : addOrderOf R ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [hR] at hdvd
    exact absurd hdvd (by decide)
  have h2_2R : 2 • (2 • R) = 0 := by
    have : 2 • (2 • R) = 4 • R := by rw [← mul_nsmul]
    rw [this, h4R]
  rcases eq_zero_or_pointA_or_pointB_or_pointC_of_two_nsmul_eq_zero hE h2_2R with
    h0 | hptA | hptB | hptC
  · exact h2R_ne h0
  · have hsq := exists_two_nsmul_eq_pointA_imp hE hab hac had hbc hbd hcd ⟨R, hptA⟩
    rcases hA with hA1 | hA2
    · exact hA1 hsq.1
    · exact hA2 hsq.2
  · exact hB (exists_two_nsmul_eq_pointB_imp hE hab hac had hbc hbd hcd ⟨R, hptB⟩)
  · exact hC (exists_two_nsmul_eq_pointC_imp hE hab hac had hbc hbd hcd ⟨R, hptC⟩)

/-- If `(b - a)(d - c) > 0`, `(c - a)(d - b) > 0`, and `(b - a)(d - c)` is not a square in `ℚ`,
then `inducedCurve a b c d` has no rational point of order `4`. -/
theorem no_order_four_of_pos_of_not_isSquare {a b c d : ℚ}
    (hE : (inducedCurve a b c d).IsElliptic)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hp₁_pos : 0 < (b - a) * (d - c)) (hp₂_pos : 0 < (c - a) * (d - b))
    (hnsq : ¬ IsSquare ((b - a) * (d - c))) :
    ∀ R : (inducedCurve a b c d).toAffine.Point, addOrderOf R ≠ 4 :=
  no_order_four_of_not_isSquare hE hab hac had hbc hbd hcd (Or.inl hnsq)
    (fun ⟨s, hs⟩ ↦ by
      have hsq : 0 ≤ s * s := mul_self_nonneg s
      linarith)
    (fun ⟨s, hs⟩ ↦ by
      have hsq : 0 ≤ s * s := mul_self_nonneg s
      linarith)

end TwoDescentDoubling

/-! ### 2-descent parity homomorphisms and Mordell–Weil rank lower bounds -/

section ParityHomAndRank

/-- The `p`-adic valuation modulo `2` homomorphism `ℚˣ →* Multiplicative (ZMod 2)`. -/
noncomputable def valModTwoHom (p : ℕ) [Fact p.Prime] : ℚˣ →* Multiplicative (ZMod 2) where
  toFun u := Multiplicative.ofAdd (padicValRat p (u : ℚ) : ZMod 2)
  map_one' := by simp
  map_mul' u v := by
    simp only [Units.val_mul, padicValRat.mul u.ne_zero v.ne_zero, Int.cast_add, ofAdd_add]

theorem valModTwoHom_sq (p : ℕ) [Fact p.Prime] (u : ℚˣ) :
    valModTwoHom p (u ^ 2) = 1 := by
  rw [map_pow]
  change (Multiplicative.ofAdd (padicValRat p (u : ℚ) : ZMod 2)) ^ 2 = 1
  rw [← ofAdd_nsmul]
  have h2 : (2 : ℕ) • (padicValRat p (u : ℚ) : ZMod 2) = 0 := by
    rw [nsmul_eq_mul]
    simp [CharTwo.two_eq_zero]
  rw [h2, ofAdd_zero]

/-- The real-sign homomorphism `ℚˣ →* Multiplicative (ZMod 2)` sending negative units to `1`. -/
noncomputable def sgnModTwoHom : ℚˣ →* Multiplicative (ZMod 2) where
  toFun u := Multiplicative.ofAdd (if (u : ℚ) < 0 then 1 else 0)
  map_one' := by simp
  map_mul' u v := by
    have hu : (u : ℚ) ≠ 0 := u.ne_zero
    have hv : (v : ℚ) ≠ 0 := v.ne_zero
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases lt_trichotomy (u : ℚ) 0 with hu_neg | hu0 | hu_pos <;>
      rcases lt_trichotomy (v : ℚ) 0 with hv_neg | hv0 | hv_pos
    · have huv : 0 < (u : ℚ) * v := mul_pos_of_neg_of_neg hu_neg hv_neg
      simp [hu_neg, hv_neg, not_lt.mpr huv.le, ← ofAdd_add, h11]
    · exact absurd hv0 hv
    · have huv : (u : ℚ) * v < 0 := mul_neg_of_neg_of_pos hu_neg hv_pos
      simp [hu_neg, not_lt.mpr hv_pos.le, huv]
    · exact absurd hu0 hu
    · exact absurd hu0 hu
    · exact absurd hu0 hu
    · have huv : (u : ℚ) * v < 0 := mul_neg_of_pos_of_neg hu_pos hv_neg
      simp [not_lt.mpr hu_pos.le, hv_neg, huv]
    · exact absurd hv0 hv
    · have huv : 0 < (u : ℚ) * v := mul_pos hu_pos hv_pos
      simp [not_lt.mpr hu_pos.le, not_lt.mpr hv_pos.le, not_lt.mpr huv.le]

theorem sgnModTwoHom_sq (u : ℚˣ) : sgnModTwoHom (u ^ 2) = 1 := by
  have hpos : 0 < ((u ^ 2 : ℚˣ) : ℚ) := by
    rw [Units.val_pow_eq_pow_val]
    exact sq_pos_of_ne_zero u.ne_zero
  change Multiplicative.ofAdd (if ((u ^ 2 : ℚˣ) : ℚ) < 0 then 1 else 0) = 1
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hpos.le))]
  rfl

/-- Evaluation ring homomorphism `W.toAffine.A →+* ℚ` at a rational root `r` of `W.toAffine.f`. -/
noncomputable def evalAtRoot (W : WeierstrassCurve ℚ) {r : ℚ}
    (hr : W.toAffine.f.eval r = 0) : W.toAffine.A →+* ℚ :=
  AdjoinRoot.lift (algebraMap ℚ ℚ) r hr

@[simp]
theorem evalAtRoot_mk (W : WeierstrassCurve ℚ) {r : ℚ}
    (hr : W.toAffine.f.eval r = 0) (p : ℚ[X]) :
    evalAtRoot W hr (AdjoinRoot.mk W.toAffine.f p) = p.eval r := by
  simp [evalAtRoot]

/-- Additive $2$-descent parity homomorphism `W.toAffine.Point →+ ZMod 2` induced by a ring
homomorphism `ev : W.toAffine.A →+* ℚ` and a square-vanishing unit character
`χ : ℚˣ →* Multiplicative (ZMod 2)`. -/
noncomputable def descentParityHom (W : WeierstrassCurve ℚ) [W.IsElliptic] [W.IsCharNeTwoNF]
    (ev : W.toAffine.A →+* ℚ)
    (χ : ℚˣ →* Multiplicative (ZMod 2)) (hχ : ∀ u : ℚˣ, χ (u ^ 2) = 1) :
    W.toAffine.Point →+ ZMod 2 where
  toFun P := Multiplicative.toAdd (QuotientGroup.lift (powMonoidHom 2 : W.toAffine.Aˣ →* _).range
    (χ.comp (Units.map ev.toMonoidHom)) (by
      rintro _ ⟨u, rfl⟩
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, powMonoidHom_apply, map_pow]
      exact hχ (Units.map ev.toMonoidHom u)) (W.toAffine.μ₀ P))
  map_zero' := by
    rw [W.toAffine.μ₀_zero]
    simp only [map_one]
    rfl
  map_add' P Q := by
    have hmul : W.toAffine.μ₀ (P + Q) = W.toAffine.μ₀ P * W.toAffine.μ₀ Q := by
      have h1 := W.toAffine.μ₀_mul_mul_eq_one_of_add_add_eq_zero (P := P) (Q := Q) (R := -(P + Q))
        (add_neg_cancel (P + Q))
      have h2 := W.toAffine.μ₀_mul_eq_one (P + Q)
      calc
        W.toAffine.μ₀ (P + Q) = W.toAffine.μ₀ (P + Q) * 1 := (mul_one _).symm
        _ = W.toAffine.μ₀ (P + Q) *
              (W.toAffine.μ₀ P * W.toAffine.μ₀ Q * W.toAffine.μ₀ (-(P + Q))) := by
          rw [h1]
        _ = (W.toAffine.μ₀ P * W.toAffine.μ₀ Q) *
              (W.toAffine.μ₀ (P + Q) * W.toAffine.μ₀ (-(P + Q))) := by
          ac_rfl
        _ = W.toAffine.μ₀ P * W.toAffine.μ₀ Q := by rw [h2, mul_one]
    rw [hmul, map_mul, toAdd_mul]

@[simp]
theorem descentParityHom_zero (W : WeierstrassCurve ℚ) [W.IsElliptic] [W.IsCharNeTwoNF]
    (ev : W.toAffine.A →+* ℚ)
    (χ : ℚˣ →* Multiplicative (ZMod 2)) (hχ : ∀ u : ℚˣ, χ (u ^ 2) = 1) :
    descentParityHom W ev χ hχ 0 = 0 :=
  map_zero _

theorem descentParityHom_some_of_ne (W : WeierstrassCurve ℚ) [W.IsElliptic] [W.IsCharNeTwoNF]
    (ev : W.toAffine.A →+* ℚ)
    (χ : ℚˣ →* Multiplicative (ZMod 2)) (hχ : ∀ u : ℚˣ, χ (u ^ 2) = 1)
    {x y : ℚ} (hns : W.toAffine.Nonsingular x y) (hx : W.toAffine.f.eval x ≠ 0) :
    descentParityHom W ev χ hχ (.some x y hns) =
      Multiplicative.toAdd (χ (Units.map ev.toMonoidHom
        (W.toAffine.isUnit_mk_sub_X_of_eval_f_ne_zero hx).unit)) := by
  change Multiplicative.toAdd (QuotientGroup.lift (powMonoidHom 2 : W.toAffine.Aˣ →* _).range
    (χ.comp (Units.map ev.toMonoidHom)) _ (W.toAffine.μ₀ (.some x y hns))) = _
  rw [W.toAffine.μ₀_some hns, W.toAffine.μX_of_eval_f_ne_zero hx]
  rfl

theorem descentParityHom_some_of_eq (W : WeierstrassCurve ℚ) [W.IsElliptic] [W.IsCharNeTwoNF]
    (ev : W.toAffine.A →+* ℚ)
    (χ : ℚˣ →* Multiplicative (ZMod 2)) (hχ : ∀ u : ℚˣ, χ (u ^ 2) = 1)
    {x y : ℚ} (hns : W.toAffine.Nonsingular x y) (hx : W.toAffine.f.eval x = 0) :
    descentParityHom W ev χ hχ (.some x y hns) =
      Multiplicative.toAdd (χ (Units.map ev.toMonoidHom
        (W.toAffine.isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).unit)) := by
  change Multiplicative.toAdd (QuotientGroup.lift (powMonoidHom 2 : W.toAffine.Aˣ →* _).range
    (χ.comp (Units.map ev.toMonoidHom)) _ (W.toAffine.μ₀ (.some x y hns))) = _
  rw [W.toAffine.μ₀_some hns, W.toAffine.μX_of_eval_f_eq_zero hx]
  rfl

/-- Evaluation of `descentParityHom W (evalAtRoot W hr) χ hχ` at `.some x y hns` when `x ≠ r` and
`W.toAffine.f.eval x ≠ 0`. -/
theorem descentParityHom_evalAtRoot_of_ne (W : WeierstrassCurve ℚ) [W.IsElliptic] [W.IsCharNeTwoNF]
    {r : ℚ} (hr : W.toAffine.f.eval r = 0)
    (χ : ℚˣ →* Multiplicative (ZMod 2)) (hχ : ∀ u : ℚˣ, χ (u ^ 2) = 1)
    {x y : ℚ} (hns : W.toAffine.Nonsingular x y) (hx : W.toAffine.f.eval x ≠ 0)
    (hxr : x - r ≠ 0) :
    descentParityHom W (evalAtRoot W hr) χ hχ (.some x y hns) =
      Multiplicative.toAdd (χ (Units.mk0 (x - r) hxr)) := by
  rw [descentParityHom_some_of_ne W (evalAtRoot W hr) χ hχ hns hx]
  congr 2
  ext
  change evalAtRoot W hr (AdjoinRoot.mk W.toAffine.f (C x - X)) = x - r
  rw [evalAtRoot_mk]
  simp

/-- Evaluation of `descentParityHom W (evalAtRoot W hr) χ hχ` at the $2$-torsion point `(r, 0)`. -/
theorem descentParityHom_evalAtRoot_self (W : WeierstrassCurve ℚ) [W.IsElliptic] [W.IsCharNeTwoNF]
    {r : ℚ} (hr : W.toAffine.f.eval r = 0)
    (χ : ℚˣ →* Multiplicative (ZMod 2)) (hχ : ∀ u : ℚˣ, χ (u ^ 2) = 1)
    {y : ℚ} (hns : W.toAffine.Nonsingular r y)
    (hderiv : 3 * r ^ 2 + 2 * W.a₂ * r + W.a₄ ≠ 0) :
    descentParityHom W (evalAtRoot W hr) χ hχ (.some r y hns) =
      Multiplicative.toAdd (χ (Units.mk0 (3 * r ^ 2 + 2 * W.a₂ * r + W.a₄) hderiv)) := by
  rw [descentParityHom_some_of_eq W (evalAtRoot W hr) χ hχ hns hr]
  congr 2
  ext
  change evalAtRoot W hr (AdjoinRoot.mk W.toAffine.f (C r - X + W.toAffine.fCofactor r)) =
    3 * r ^ 2 + 2 * W.a₂ * r + W.a₄
  rw [evalAtRoot_mk]
  simp [W.toAffine.eval_fCofactor_self]

/-- **Mordell–Weil rank lower bound from $2$-descent parity homomorphisms**: if `r` rational points
`P : Fin r → W.toAffine.Point` pair with `r` additive homomorphisms
`φ : Fin r → (W.toAffine.Point →+ ZMod 2)` that vanish on all torsion points and have trivial
right-kernel on `P`, then `r ≤ Module.finrank ℤ W.toAffine.Point`. -/
theorem le_finrank_of_parity_hom_of_torsion (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {r : ℕ} (φ : Fin r → (W.toAffine.Point →+ ZMod 2)) (P : Fin r → W.toAffine.Point)
    (htor : ∀ i : Fin r, ∀ T : W.toAffine.Point, IsOfFinAddOrder T → φ i T = 0)
    (hker : ∀ v : Fin r → ZMod 2, (∀ i : Fin r, ∑ j : Fin r, v j * φ i (P j) = 0) → v = 0) :
    r ≤ Module.finrank ℤ W.toAffine.Point := by
  have h_indep : ∀ (N : ℕ) (c : Fin r → ℤ),
      (∑ j : Fin r, (c j).natAbs = N) → IsOfFinAddOrder (∑ j : Fin r, c j • P j) → c = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro c hN hfin
      by_cases hN0 : N = 0
      · subst hN0
        rw [Finset.sum_eq_zero_iff] at hN
        ext j
        exact Int.natAbs_eq_zero.mp (hN j (Finset.mem_univ j))
      · have hmod : ∀ i : Fin r, ∑ j : Fin r, (c j : ZMod 2) * φ i (P j) = 0 := by
          intro i
          have h0 : φ i (∑ j : Fin r, c j • P j) = 0 := htor i _ hfin
          rw [map_sum] at h0
          simpa only [map_zsmul, zsmul_eq_mul] using h0
        have hv0 : (fun j ↦ (c j : ZMod 2)) = 0 := hker _ hmod
        have hdvd2 : ∀ j : Fin r, ∃ d : ℤ, c j = 2 * d := by
          intro j
          have hj : (c j : ZMod 2) = 0 := congrFun hv0 j
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hj
          exact hj
        choose d hd using hdvd2
        have hsum_eq : ∑ j : Fin r, c j • P j = 2 • (∑ j : Fin r, d j • P j) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h2d : (2 * d j) • P j = (2 : ℤ) • (d j • P j) := mul_zsmul (P j) 2 (d j)
          rw [hd j, h2d]
          rfl
        have hfin' : IsOfFinAddOrder (∑ j : Fin r, d j • P j) := by
          rw [hsum_eq, isOfFinAddOrder_iff_nsmul_eq_zero] at hfin
          rw [isOfFinAddOrder_iff_nsmul_eq_zero]
          obtain ⟨m, hm_pos, hm0⟩ := hfin
          refine ⟨m * 2, Nat.mul_pos hm_pos two_pos, ?_⟩
          rw [mul_comm, mul_nsmul]
          exact hm0
        have hlt : ∑ j : Fin r, (d j).natAbs < N := by
          have h2sum : 2 * ∑ j : Fin r, (d j).natAbs = N := by
            rw [← hN, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hd j, Int.natAbs_mul]
            rfl
          omega
        have hd0 : d = 0 := ih (∑ j : Fin r, (d j).natAbs) hlt d rfl hfin'
        ext j
        rw [hd j, congrFun hd0 j, Pi.zero_apply, mul_zero]
  let f : (Fin r → ℤ) →+ W.toAffine.Point :=
    { toFun := fun c ↦ ∑ j : Fin r, c j • P j
      map_zero' := by simp
      map_add' := fun c₁ c₂ ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Pi.add_apply, add_zsmul] }
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hc' : ∑ j : Fin r, c j • P j = 0 := hc
    exact h_indep _ c rfl (hc' ▸ IsOfFinAddOrder.zero)
  have hfg : AddGroup.FG W.toAffine.Point := W.toAffine.fg_point_of_numberField
  have hfin : Module.Finite ℤ W.toAffine.Point := Module.Finite.iff_addGroup_fg.mpr hfg
  have hle := LinearMap.finrank_le_finrank_of_injective (f := f.toIntLinearMap) hf_inj
  rwa [Module.finrank_fin_fun] at hle

end ParityHomAndRank

end Papers.arxiv_2105_07293

end
