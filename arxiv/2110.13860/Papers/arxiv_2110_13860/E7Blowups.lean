module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shoko Sasaki, Shun Takagi, Kouichi Takemura, "q-Heun equation and initial-value space of
q-Painlevé equation", arXiv:2110.13860 (v1), https://arxiv.org/abs/2110.13860. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2110_13860.Defs

/-!
# The $q$-$P(E_7^{(1)})$ Lax Pair and Blow-Up Reductions to the Degree-Four $q$-Heun Equation

Formalization of the first two subsections of Section 2.3 of `arXiv:2110.13860v1`: the
$q$-Painlev\'e $E_7^{(1)}$ evolution equations and Lax pair $(L_1, L_2)$ (both in literal
four-term source form and `qDiffEval`-decomposed form), parameter permutation symmetries among
$(\nu_1, \dots, \nu_4)$ and $(\nu_5, \dots, \nu_8)$, and degenerations of $L_1 y(z) = 0$ on the
eight blow-ups $P_1, \dots, P_4$ at $(\nu_i, 1 / \nu_i)$ and $P_5, \dots, P_8$ at
$(\kappa_1 / \nu_i, \nu_i / \kappa_2)$ into the degree-four $q$-Heun operator `qHeunE7Eval` via
multiplicative power-rational gauge transformations, under standard Lean axioms.

## Main declarations

- **Evolution & Lax pair**: `qPainleveE7FRel`, `qPainleveE7GRel`, `l1RawEval`, `l1CoeffMinus`,
  `l1CoeffPlus`, `l1CoeffZero`, `l1Eval`, `l2Eval` (with `_def`, `_iff`, and
  `l1Eval_eq_qDiffEval`), `l1RawEval_eq_l1Eval`, `l1Eval_swap_nu1`, `l1Eval_swap_nu5`.
- **Blow-ups $P_1, \dots, P_4$**: `e7P1BlowupEval`, `e7P1YEval`, `e7P1K1`, `e7P1K2`, `e7P1E`,
  `e7_P1_blowup_eq`, `e7_P1_blowup_at_zero`, `e7_P1_prodHalf_sq`, `e7_P1_qHeun_eval_eq`,
  `e7_P1_eq_qHeun`, `e7_P1_eq_qHeun_cpow`, `e7_Pi_blowup_eq`, `e7_Pi_eq_qHeun`,
  `e7_Pi_eq_qHeun_cpow`.
- **Blow-ups $P_5, \dots, P_8$**: `e7P5BlowupEval`, `e7P5YEval`, `e7P5K1`, `e7P5K2`, `e7P5E`,
  `e7_P5_blowup_eq`, `e7_P5_blowup_at_zero`, `e7_P5_prodHalf_sq`, `e7_P5_qHeun_eval_eq`,
  `e7_P5_eq_qHeun`, `e7_P5_eq_qHeun_cpow`, `e7_P5i_blowup_eq`, `e7_P5i_eq_qHeun`,
  `e7_P5i_eq_qHeun_cpow`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.13860v1`, Section 2.3):
- Lines 508–525: `qPainleveE7FRel`, `qPainleveE7GRel`, `l1RawEval`, `l1CoeffMinus`,
  `l1CoeffPlus`, `l1CoeffZero`, `l1Eval`, `l1RawEval_eq_l1Eval`, `l2Eval`.
- Lines 537–578: `e7P1BlowupEval`, `e7P1YEval`, `e7P1K1`, `e7P1K2`, `e7P1E`, `e7_P1_blowup_eq`,
  `e7_P1_blowup_at_zero`, `e7_P1_prodHalf_sq`, `e7_P1_qHeun_eval_eq`, `e7_P1_eq_qHeun`,
  `e7_P1_eq_qHeun_cpow`, `e7_Pi_blowup_eq`, `e7_Pi_eq_qHeun`, `e7_Pi_eq_qHeun_cpow`.
- Lines 579–619: `e7P5BlowupEval`, `e7P5YEval`, `e7P5K1`, `e7P5K2`, `e7P5E`, `e7_P5_blowup_eq`,
  `e7_P5_blowup_at_zero`, `e7_P5_prodHalf_sq`, `e7_P5_qHeun_eval_eq`, `e7_P5_eq_qHeun`,
  `e7_P5_eq_qHeun_cpow`, `e7_P5i_blowup_eq`, `e7_P5i_eq_qHeun`, `e7_P5i_eq_qHeun_cpow`.

## Formalization Notes

None in this module (the Section 2.3.3 accessory-parameter misprint on line 644 is formalized and
witnessed in `Papers/arxiv_2110_13860/E7.lean`).
-/

public section

namespace Papers.arxiv_2110_13860.E7

section Field

variable {K : Type*} [Field K]

/-- Forward time-evolution relation for `f` and `fBar` in $q$-$P(E_7^{(1)})$. -/
def qPainleveE7FRel (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f fBar g : K) : Prop :=
  (f * g - κ₁ / κ₂) * (fBar * g - κ₁ / (q * κ₂)) / ((f * g - 1) * (fBar * g - 1)) =
    (g - ν₅ / κ₂) * (g - ν₆ / κ₂) * (g - ν₇ / κ₂) * (g - ν₈ / κ₂) /
      ((g - 1 / ν₁) * (g - 1 / ν₂) * (g - 1 / ν₃) * (g - 1 / ν₄))

/-- Definitional expansion of `qPainleveE7FRel`. -/
theorem qPainleveE7FRel_def (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f fBar g : K) :
    qPainleveE7FRel q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f fBar g ↔
      (f * g - κ₁ / κ₂) * (fBar * g - κ₁ / (q * κ₂)) / ((f * g - 1) * (fBar * g - 1)) =
        (g - ν₅ / κ₂) * (g - ν₆ / κ₂) * (g - ν₇ / κ₂) * (g - ν₈ / κ₂) /
          ((g - 1 / ν₁) * (g - 1 / ν₂) * (g - 1 / ν₃) * (g - 1 / ν₄)) := Iff.rfl

/-- Simp characterization of `qPainleveE7FRel`. -/
@[simp, grind =]
theorem qPainleveE7FRel_iff (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f fBar g : K) :
    qPainleveE7FRel q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f fBar g ↔
      (f * g - κ₁ / κ₂) * (fBar * g - κ₁ / (q * κ₂)) / ((f * g - 1) * (fBar * g - 1)) =
        (g - ν₅ / κ₂) * (g - ν₆ / κ₂) * (g - ν₇ / κ₂) * (g - ν₈ / κ₂) /
          ((g - 1 / ν₁) * (g - 1 / ν₂) * (g - 1 / ν₃) * (g - 1 / ν₄)) := Iff.rfl

/-- Backward time-evolution relation for `g` and `gUnder` in $q$-$P(E_7^{(1)})$. -/
def qPainleveE7GRel (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g gUnder : K) : Prop :=
  (f * g - κ₁ / κ₂) * (f * gUnder - q * κ₁ / κ₂) / ((f * g - 1) * (f * gUnder - 1)) =
    (f - κ₁ / ν₅) * (f - κ₁ / ν₆) * (f - κ₁ / ν₇) * (f - κ₁ / ν₈) /
      ((f - ν₁) * (f - ν₂) * (f - ν₃) * (f - ν₄))

/-- Definitional expansion of `qPainleveE7GRel`. -/
theorem qPainleveE7GRel_def (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g gUnder : K) :
    qPainleveE7GRel q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g gUnder ↔
      (f * g - κ₁ / κ₂) * (f * gUnder - q * κ₁ / κ₂) / ((f * g - 1) * (f * gUnder - 1)) =
        (f - κ₁ / ν₅) * (f - κ₁ / ν₆) * (f - κ₁ / ν₇) * (f - κ₁ / ν₈) /
          ((f - ν₁) * (f - ν₂) * (f - ν₃) * (f - ν₄)) := Iff.rfl

/-- Simp characterization of `qPainleveE7GRel`. -/
@[simp, grind =]
theorem qPainleveE7GRel_iff (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g gUnder : K) :
    qPainleveE7GRel q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g gUnder ↔
      (f * g - κ₁ / κ₂) * (f * gUnder - q * κ₁ / κ₂) / ((f * g - 1) * (f * gUnder - 1)) =
        (f - κ₁ / ν₅) * (f - κ₁ / ν₆) * (f - κ₁ / ν₇) * (f - κ₁ / ν₈) /
          ((f - ν₁) * (f - ν₂) * (f - ν₃) * (f - ν₄)) := Iff.rfl

/-- Literal unsimplified four-term evaluation of the $q$-$P(E_7^{(1)})$ Lax operator $L_1$. -/
def l1RawEval (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g : K) (y : K → K) (z : K) : K :=
  q * (κ₁ - κ₂) * (g * κ₂ - ν₅) * (g * κ₂ - ν₆) * (g * κ₂ - ν₇) * (g * κ₂ - ν₈) /
      (g * κ₁ * κ₂ ^ 2 * (f * g * κ₂ - κ₁) * (g * κ₂ * z - κ₁)) * y z -
    q * (κ₁ - κ₂) * (g * ν₁ - 1) * (g * ν₂ - 1) * (g * ν₃ - 1) * (g * ν₄ - 1) /
      (g * (f * g - 1) * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * (g * z - q)) * y z +
    (q * ν₁ - z) * (q * ν₂ - z) * (q * ν₃ - z) * (q * ν₄ - z) *
      ((g * κ₂ * z - κ₁ * q) * y z - κ₁ * (g * z - q) * y (z / q)) /
      (q * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * (f * q - z) * z ^ 2 * (q - g * z)) -
    q * (κ₁ - ν₅ * z) * (κ₁ - ν₆ * z) * (κ₁ - ν₇ * z) * (κ₁ - ν₈ * z) *
      (κ₁ * (g * z - 1) * y z - (g * κ₂ * z - κ₁) * y (q * z)) /
      (κ₁ ^ 4 * (f - z) * z ^ 2 * (g * κ₂ * z - κ₁))

/-- Definitional expansion of `l1RawEval`. -/
theorem l1RawEval_def (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g : K) (y : K → K) (z : K) :
    l1RawEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g y z =
      q * (κ₁ - κ₂) * (g * κ₂ - ν₅) * (g * κ₂ - ν₆) * (g * κ₂ - ν₇) * (g * κ₂ - ν₈) /
          (g * κ₁ * κ₂ ^ 2 * (f * g * κ₂ - κ₁) * (g * κ₂ * z - κ₁)) * y z -
        q * (κ₁ - κ₂) * (g * ν₁ - 1) * (g * ν₂ - 1) * (g * ν₃ - 1) * (g * ν₄ - 1) /
          (g * (f * g - 1) * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * (g * z - q)) * y z +
        (q * ν₁ - z) * (q * ν₂ - z) * (q * ν₃ - z) * (q * ν₄ - z) *
          ((g * κ₂ * z - κ₁ * q) * y z - κ₁ * (g * z - q) * y (z / q)) /
          (q * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * (f * q - z) * z ^ 2 * (q - g * z)) -
        q * (κ₁ - ν₅ * z) * (κ₁ - ν₆ * z) * (κ₁ - ν₇ * z) * (κ₁ - ν₈ * z) *
          (κ₁ * (g * z - 1) * y z - (g * κ₂ * z - κ₁) * y (q * z)) /
          (κ₁ ^ 4 * (f - z) * z ^ 2 * (g * κ₂ * z - κ₁)) := (rfl)

/-- Backward-shift coefficient `y (z / q)` of the $q$-$P(E_7^{(1)})$ Lax operator $L_1$. -/
def l1CoeffMinus (q ν₁ ν₂ ν₃ ν₄ f z : K) : K :=
  (q * ν₁ - z) * (q * ν₂ - z) * (q * ν₃ - z) * (q * ν₄ - z) /
    (q * ν₁ * ν₂ * ν₃ * ν₄ * (f * q - z) * z ^ 2)

/-- Definitional expansion of `l1CoeffMinus`. -/
theorem l1CoeffMinus_def (q ν₁ ν₂ ν₃ ν₄ f z : K) :
    l1CoeffMinus q ν₁ ν₂ ν₃ ν₄ f z =
      (q * ν₁ - z) * (q * ν₂ - z) * (q * ν₃ - z) * (q * ν₄ - z) /
        (q * ν₁ * ν₂ * ν₃ * ν₄ * (f * q - z) * z ^ 2) := (rfl)

/-- Forward-shift coefficient `y (q * z)` of the $q$-$P(E_7^{(1)})$ Lax operator $L_1$. -/
def l1CoeffPlus (q κ₁ ν₅ ν₆ ν₇ ν₈ f z : K) : K :=
  q * (κ₁ - ν₅ * z) * (κ₁ - ν₆ * z) * (κ₁ - ν₇ * z) * (κ₁ - ν₈ * z) /
    (κ₁ ^ 4 * (f - z) * z ^ 2)

/-- Definitional expansion of `l1CoeffPlus`. -/
theorem l1CoeffPlus_def (q κ₁ ν₅ ν₆ ν₇ ν₈ f z : K) :
    l1CoeffPlus q κ₁ ν₅ ν₆ ν₇ ν₈ f z =
      q * (κ₁ - ν₅ * z) * (κ₁ - ν₆ * z) * (κ₁ - ν₇ * z) * (κ₁ - ν₈ * z) /
        (κ₁ ^ 4 * (f - z) * z ^ 2) := (rfl)

/-- Zero-shift coefficient `y z` of the $q$-$P(E_7^{(1)})$ Lax operator $L_1$. -/
def l1CoeffZero (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g z : K) : K :=
  q * (κ₁ - κ₂) * (g * κ₂ - ν₅) * (g * κ₂ - ν₆) * (g * κ₂ - ν₇) * (g * κ₂ - ν₈) /
      (g * κ₁ * κ₂ ^ 2 * (f * g * κ₂ - κ₁) * (g * κ₂ * z - κ₁)) -
    q * (κ₁ - κ₂) * (g * ν₁ - 1) * (g * ν₂ - 1) * (g * ν₃ - 1) * (g * ν₄ - 1) /
      (g * (f * g - 1) * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * (g * z - q)) +
    (q * ν₁ - z) * (q * ν₂ - z) * (q * ν₃ - z) * (q * ν₄ - z) * (g * κ₂ * z - κ₁ * q) /
      (q * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * (f * q - z) * z ^ 2 * (q - g * z)) -
    q * (κ₁ - ν₅ * z) * (κ₁ - ν₆ * z) * (κ₁ - ν₇ * z) * (κ₁ - ν₈ * z) * κ₁ * (g * z - 1) /
      (κ₁ ^ 4 * (f - z) * z ^ 2 * (g * κ₂ * z - κ₁))

/-- Definitional expansion of `l1CoeffZero`. -/
theorem l1CoeffZero_def (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g z : K) :
    l1CoeffZero q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g z =
      q * (κ₁ - κ₂) * (g * κ₂ - ν₅) * (g * κ₂ - ν₆) * (g * κ₂ - ν₇) * (g * κ₂ - ν₈) /
          (g * κ₁ * κ₂ ^ 2 * (f * g * κ₂ - κ₁) * (g * κ₂ * z - κ₁)) -
        q * (κ₁ - κ₂) * (g * ν₁ - 1) * (g * ν₂ - 1) * (g * ν₃ - 1) * (g * ν₄ - 1) /
          (g * (f * g - 1) * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * (g * z - q)) +
        (q * ν₁ - z) * (q * ν₂ - z) * (q * ν₃ - z) * (q * ν₄ - z) * (g * κ₂ * z - κ₁ * q) /
          (q * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * (f * q - z) * z ^ 2 * (q - g * z)) -
        q * (κ₁ - ν₅ * z) * (κ₁ - ν₆ * z) * (κ₁ - ν₇ * z) * (κ₁ - ν₈ * z) * κ₁ * (g * z - 1) /
          (κ₁ ^ 4 * (f - z) * z ^ 2 * (g * κ₂ * z - κ₁)) := (rfl)

/-- `qDiffEval`-decomposed evaluation of the $q$-$P(E_7^{(1)})$ Lax operator $L_1$ on `y` at
`z`. -/
def l1Eval (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g : K) (y : K → K) (z : K) : K :=
  qDiffEval q (l1CoeffMinus q ν₁ ν₂ ν₃ ν₄ f)
    (l1CoeffZero q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g) (l1CoeffPlus q κ₁ ν₅ ν₆ ν₇ ν₈ f) y z

/-- Rewrites `l1Eval` directly as `qDiffEval`. -/
theorem l1Eval_eq_qDiffEval (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g : K) (y : K → K) (z : K) :
    l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g y z =
      qDiffEval q (l1CoeffMinus q ν₁ ν₂ ν₃ ν₄ f)
        (l1CoeffZero q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g)
        (l1CoeffPlus q κ₁ ν₅ ν₆ ν₇ ν₈ f) y z := (rfl)

/-- Explicit three-term sum expansion of `l1Eval`. -/
theorem l1Eval_def (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g : K) (y : K → K) (z : K) :
    l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g y z =
      l1CoeffMinus q ν₁ ν₂ ν₃ ν₄ f z * y (z / q) +
        l1CoeffZero q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g z * y z +
        l1CoeffPlus q κ₁ ν₅ ν₆ ν₇ ν₈ f z * y (q * z) := by
  rw [l1Eval_eq_qDiffEval, qDiffEval_def]

/-- Equivalence between the literal four-term Lax operator `l1RawEval` and the `qDiffEval`
decomposition `l1Eval` away from cancelled shift factors. -/
theorem l1RawEval_eq_l1Eval {q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g z : K}
    (hκ₁ : κ₁ ≠ 0) (hgz : q - g * z ≠ 0) (hgkz : g * κ₂ * z - κ₁ ≠ 0) (y : K → K) :
    l1RawEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g y z =
      l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g y z := by
  rw [l1RawEval_def, l1Eval_def, l1CoeffMinus_def, l1CoeffZero_def, l1CoeffPlus_def]
  have h1 :
      (q * ν₁ - z) * (q * ν₂ - z) * (q * ν₃ - z) * (q * ν₄ - z) *
          ((g * κ₂ * z - κ₁ * q) * y z - κ₁ * (g * z - q) * y (z / q)) /
          (q * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * (f * q - z) * z ^ 2 * (q - g * z)) =
        (q * ν₁ - z) * (q * ν₂ - z) * (q * ν₃ - z) * (q * ν₄ - z) * (g * κ₂ * z - κ₁ * q) /
            (q * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * (f * q - z) * z ^ 2 * (q - g * z)) * y z +
          (q * ν₁ - z) * (q * ν₂ - z) * (q * ν₃ - z) * (q * ν₄ - z) /
            (q * ν₁ * ν₂ * ν₃ * ν₄ * (f * q - z) * z ^ 2) * y (z / q) := by
    set N := (q * ν₁ - z) * (q * ν₂ - z) * (q * ν₃ - z) * (q * ν₄ - z)
    set D := q * ν₁ * ν₂ * ν₃ * ν₄ * (f * q - z) * z ^ 2
    have hD : q * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * (f * q - z) * z ^ 2 * (q - g * z) =
        D * (κ₁ * (q - g * z)) := by ring
    have hnum : N * ((g * κ₂ * z - κ₁ * q) * y z - κ₁ * (g * z - q) * y (z / q)) =
        N * (g * κ₂ * z - κ₁ * q) * y z + (N * y (z / q)) * (κ₁ * (q - g * z)) := by ring
    rw [hD, hnum, add_div, mul_div_mul_right _ _ (mul_ne_zero hκ₁ hgz)]; ring
  have h2 :
      q * (κ₁ - ν₅ * z) * (κ₁ - ν₆ * z) * (κ₁ - ν₇ * z) * (κ₁ - ν₈ * z) *
          (κ₁ * (g * z - 1) * y z - (g * κ₂ * z - κ₁) * y (q * z)) /
          (κ₁ ^ 4 * (f - z) * z ^ 2 * (g * κ₂ * z - κ₁)) =
        q * (κ₁ - ν₅ * z) * (κ₁ - ν₆ * z) * (κ₁ - ν₇ * z) * (κ₁ - ν₈ * z) *
            κ₁ * (g * z - 1) / (κ₁ ^ 4 * (f - z) * z ^ 2 * (g * κ₂ * z - κ₁)) * y z -
          q * (κ₁ - ν₅ * z) * (κ₁ - ν₆ * z) * (κ₁ - ν₇ * z) * (κ₁ - ν₈ * z) /
            (κ₁ ^ 4 * (f - z) * z ^ 2) * y (q * z) := by
    set N := q * (κ₁ - ν₅ * z) * (κ₁ - ν₆ * z) * (κ₁ - ν₇ * z) * (κ₁ - ν₈ * z)
    have hnum : N * (κ₁ * (g * z - 1) * y z - (g * κ₂ * z - κ₁) * y (q * z)) =
        N * κ₁ * (g * z - 1) * y z - (N * y (q * z)) * (g * κ₂ * z - κ₁) := by ring
    rw [hnum, sub_div, mul_div_mul_right _ _ hgkz]; ring
  rw [h1, h2]; ring

/-- Evaluation of the time-evolution Lax operator $L_2$ on `(y, yBar)` at `z`. -/
def l2Eval (q κ₁ κ₂ f g : K) (y yBar : K → K) (z : K) : K :=
  (1 - z * g * κ₂ / κ₁) * y (q * z) - (1 - z * g) * y z + z * (z - f) * g * yBar z

/-- Definitional expansion of `l2Eval`. -/
theorem l2Eval_def (q κ₁ κ₂ f g : K) (y yBar : K → K) (z : K) :
    l2Eval q κ₁ κ₂ f g y yBar z =
      (1 - z * g * κ₂ / κ₁) * y (q * z) - (1 - z * g) * y z + z * (z - f) * g * yBar z := (rfl)

/-- Symmetry of `l1Eval` under swapping `ν 0` with `ν i` (`i : Fin 4`) among `ν₁, ν₂, ν₃, ν₄`. -/
theorem l1Eval_swap_nu1 (q κ₁ κ₂ : K) (ν : Fin 4 → K) (ν₅ ν₆ ν₇ ν₈ f g : K)
    (y : K → K) (z : K) (i : Fin 4) :
    l1Eval q κ₁ κ₂ (ν 0) (ν 1) (ν 2) (ν 3) ν₅ ν₆ ν₇ ν₈ f g y z =
      l1Eval q κ₁ κ₂ (ν (Equiv.swap 0 i 0)) (ν (Equiv.swap 0 i 1))
        (ν (Equiv.swap 0 i 2)) (ν (Equiv.swap 0 i 3)) ν₅ ν₆ ν₇ ν₈ f g y z := by
  fin_cases i <;>
    simp [Equiv.swap_apply_def, l1Eval_def, l1CoeffMinus_def, l1CoeffPlus_def, l1CoeffZero_def] <;>
    ring

/-- Symmetry of `l1Eval` under swapping `μ 0` with `μ i` (`i : Fin 4`) among `ν₅, ν₆, ν₇, ν₈`. -/
theorem l1Eval_swap_nu5 (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ : K) (μ : Fin 4 → K) (f g : K)
    (y : K → K) (z : K) (i : Fin 4) :
    l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ (μ 0) (μ 1) (μ 2) (μ 3) f g y z =
      l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ (μ (Equiv.swap 0 i 0)) (μ (Equiv.swap 0 i 1))
        (μ (Equiv.swap 0 i 2)) (μ (Equiv.swap 0 i 3)) f g y z := by
  fin_cases i <;>
    simp [Equiv.swap_apply_def, l1Eval_def, l1CoeffMinus_def, l1CoeffPlus_def, l1CoeffZero_def] <;>
    ring

private lemma qDiffEval_congr_coeffs {q z : K} {a₁ b₁ c₁ a₂ b₂ c₂ : K → K}
    (ha : a₁ z = a₂ z) (hb : b₁ z = b₂ z) (hc : c₁ z = c₂ z) (y : K → K) :
    qDiffEval q a₁ b₁ c₁ y z = qDiffEval q a₂ b₂ c₂ y z := by
  rw [qDiffEval_def, qDiffEval_def, ha, hb, hc]

private lemma nu8_of_rel {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ : K}
    (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈)) :
    qHalf ≠ 0 ∧ ν₁ ≠ 0 ∧ ν₂ ≠ 0 ∧ ν₃ ≠ 0 ∧ ν₄ ≠ 0 ∧ ν₅ ≠ 0 ∧ ν₆ ≠ 0 ∧ ν₇ ≠ 0 ∧
      ν₈ = κ₁ ^ 2 * κ₂ ^ 2 / (qHalf ^ 2 * ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇) := by
  have hprod : qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈) ≠ 0 :=
    hrel ▸ mul_ne_zero (pow_ne_zero 2 hκ₁) (pow_ne_zero 2 hκ₂)
  have hq2 : qHalf ^ 2 ≠ 0 := left_ne_zero_of_mul hprod
  have h18 : ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈ ≠ 0 := right_ne_zero_of_mul hprod
  have h17 : ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ ≠ 0 := left_ne_zero_of_mul h18
  have h16 : ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ ≠ 0 := left_ne_zero_of_mul h17
  have h15 : ν₁ * ν₂ * ν₃ * ν₄ * ν₅ ≠ 0 := left_ne_zero_of_mul h16
  have h14 : ν₁ * ν₂ * ν₃ * ν₄ ≠ 0 := left_ne_zero_of_mul h15
  have h13 : ν₁ * ν₂ * ν₃ ≠ 0 := left_ne_zero_of_mul h14
  have h12 : ν₁ * ν₂ ≠ 0 := left_ne_zero_of_mul h13
  have hden : qHalf ^ 2 * ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ ≠ 0 := by
    simpa [mul_assoc] using mul_ne_zero hq2 h17
  refine ⟨pow_ne_zero_iff two_ne_zero |>.mp hq2, left_ne_zero_of_mul h12,
    right_ne_zero_of_mul h12, right_ne_zero_of_mul h13, right_ne_zero_of_mul h14,
    right_ne_zero_of_mul h15, right_ne_zero_of_mul h16, right_ne_zero_of_mul h17, ?_⟩
  rw [eq_div_iff hden]; linear_combination -hrel

private lemma prod_swap_fin4 (v : Fin 4 → K) (i : Fin 4) :
    v i * v (Equiv.swap 0 i 1) * v (Equiv.swap 0 i 2) * v (Equiv.swap 0 i 3) =
      v 0 * v 1 * v 2 * v 3 := by
  fin_cases i <;> dsimp [Equiv.swap_apply_def] <;> ring

private lemma qHeunE7Eval_div_gauge {qHalf qLam s z : K}
    {h₁ h₂ h₃ h₄ l₁ l₂ l₃ l₄ E prodHalf : K} {m d a b c y : K → K}
    (hm_mul : m (qHalf ^ 2 * z) = qLam * m z) (hm_div : m (z / qHalf ^ 2) = qLam⁻¹ * m z)
    (ha : (z - h₁ * qHalf) * (z - h₂ * qHalf) * (z - h₃ * qHalf) * (z - h₄ * qHalf) *
        qLam⁻¹ / d (z / qHalf ^ 2) = s * a z)
    (hb : (-(qHalf + qHalf⁻¹) * z ^ 4 + (h₁ + h₂ + h₃ + h₄ + l₁ + l₂ + l₃ + l₄) * z ^ 3 +
        E * z ^ 2 + prodHalf * ((h₁⁻¹ + h₂⁻¹ + h₃⁻¹ + h₄⁻¹ + l₁⁻¹ + l₂⁻¹ + l₃⁻¹ + l₄⁻¹) * z -
          (qHalf + qHalf⁻¹))) / d z = s * b z)
    (hc : (z - l₁ * qHalf⁻¹) * (z - l₂ * qHalf⁻¹) * (z - l₃ * qHalf⁻¹) * (z - l₄ * qHalf⁻¹) *
        qLam / d (qHalf ^ 2 * z) = s * c z) :
    qHeunE7Eval qHalf h₁ h₂ h₃ h₄ l₁ l₂ l₃ l₄ E prodHalf (fun w ↦ m w * y w / d w) z =
      m z * s * qDiffEval (qHalf ^ 2) a b c y z := by
  rw [qHeunE7Eval_eq_qDiffEval, qDiffEval_def, qDiffEval_def, hm_mul, hm_div]
  have h1 : (z - h₁ * qHalf) * (z - h₂ * qHalf) * (z - h₃ * qHalf) * (z - h₄ * qHalf) *
      (qLam⁻¹ * m z * y (z / qHalf ^ 2) / d (z / qHalf ^ 2)) =
      ((z - h₁ * qHalf) * (z - h₂ * qHalf) * (z - h₃ * qHalf) * (z - h₄ * qHalf) *
        qLam⁻¹ / d (z / qHalf ^ 2)) * (m z * y (z / qHalf ^ 2)) := by ring
  have h2 : (-(qHalf + qHalf⁻¹) * z ^ 4 + (h₁ + h₂ + h₃ + h₄ + l₁ + l₂ + l₃ + l₄) * z ^ 3 +
      E * z ^ 2 + prodHalf * ((h₁⁻¹ + h₂⁻¹ + h₃⁻¹ + h₄⁻¹ + l₁⁻¹ + l₂⁻¹ + l₃⁻¹ + l₄⁻¹) * z -
        (qHalf + qHalf⁻¹))) * (m z * y z / d z) =
      ((-(qHalf + qHalf⁻¹) * z ^ 4 + (h₁ + h₂ + h₃ + h₄ + l₁ + l₂ + l₃ + l₄) * z ^ 3 +
        E * z ^ 2 + prodHalf * ((h₁⁻¹ + h₂⁻¹ + h₃⁻¹ + h₄⁻¹ + l₁⁻¹ + l₂⁻¹ + l₃⁻¹ + l₄⁻¹) * z -
          (qHalf + qHalf⁻¹))) / d z) * (m z * y z) := by ring
  have h3 : (z - l₁ * qHalf⁻¹) * (z - l₂ * qHalf⁻¹) * (z - l₃ * qHalf⁻¹) * (z - l₄ * qHalf⁻¹) *
      (qLam * m z * y (qHalf ^ 2 * z) / d (qHalf ^ 2 * z)) =
      ((z - l₁ * qHalf⁻¹) * (z - l₂ * qHalf⁻¹) * (z - l₃ * qHalf⁻¹) * (z - l₄ * qHalf⁻¹) *
        qLam / d (qHalf ^ 2 * z)) * (m z * y (qHalf ^ 2 * z)) := by ring
  rw [h1, h2, h3, ha, hb, hc]; ring

/-! ### Blow-ups $P_1, \dots, P_4$ at $(\nu_i, 1 / \nu_i)$ -/

/-- Blown-up $q$-difference operator at $P_1 = (\nu_1, 1 / \nu_1)$ in chart
`(f, g) = (f₁ * g₁ + ν₁, g₁ + 1 / ν₁)` after cancelling `g₁` in `(g * ν₁ - 1) / (f * g - 1)`. -/
def e7P1BlowupEval (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ : K) (y : K → K) (z : K) : K :=
  qDiffEval q (l1CoeffMinus q ν₁ ν₂ ν₃ ν₄ (f₁ * g₁ + ν₁))
    (fun t ↦
      q * (κ₁ - κ₂) * ((g₁ + 1 / ν₁) * κ₂ - ν₅) * ((g₁ + 1 / ν₁) * κ₂ - ν₆) *
          ((g₁ + 1 / ν₁) * κ₂ - ν₇) * ((g₁ + 1 / ν₁) * κ₂ - ν₈) /
          ((g₁ + 1 / ν₁) * κ₁ * κ₂ ^ 2 *
            ((f₁ * g₁ + ν₁) * (g₁ + 1 / ν₁) * κ₂ - κ₁) * ((g₁ + 1 / ν₁) * κ₂ * t - κ₁)) -
        q * (κ₁ - κ₂) * ν₁ * ((g₁ + 1 / ν₁) * ν₂ - 1) * ((g₁ + 1 / ν₁) * ν₃ - 1) *
          ((g₁ + 1 / ν₁) * ν₄ - 1) /
          ((g₁ + 1 / ν₁) * (f₁ * g₁ + f₁ / ν₁ + ν₁) * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ *
            ((g₁ + 1 / ν₁) * t - q)) +
        (q * ν₁ - t) * (q * ν₂ - t) * (q * ν₃ - t) * (q * ν₄ - t) *
          ((g₁ + 1 / ν₁) * κ₂ * t - κ₁ * q) /
          (q * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * ((f₁ * g₁ + ν₁) * q - t) * t ^ 2 *
            (q - (g₁ + 1 / ν₁) * t)) -
        q * (κ₁ - ν₅ * t) * (κ₁ - ν₆ * t) * (κ₁ - ν₇ * t) * (κ₁ - ν₈ * t) *
          κ₁ * ((g₁ + 1 / ν₁) * t - 1) /
          (κ₁ ^ 4 * (f₁ * g₁ + ν₁ - t) * t ^ 2 * ((g₁ + 1 / ν₁) * κ₂ * t - κ₁)))
    (l1CoeffPlus q κ₁ ν₅ ν₆ ν₇ ν₈ (f₁ * g₁ + ν₁)) y z

/-- Definitional expansion of `e7P1BlowupEval`. -/
theorem e7P1BlowupEval_def (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ : K) (y : K → K) (z : K) :
    e7P1BlowupEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ y z =
      qDiffEval q (l1CoeffMinus q ν₁ ν₂ ν₃ ν₄ (f₁ * g₁ + ν₁))
        (fun t ↦
          q * (κ₁ - κ₂) * ((g₁ + 1 / ν₁) * κ₂ - ν₅) * ((g₁ + 1 / ν₁) * κ₂ - ν₆) *
              ((g₁ + 1 / ν₁) * κ₂ - ν₇) * ((g₁ + 1 / ν₁) * κ₂ - ν₈) /
              ((g₁ + 1 / ν₁) * κ₁ * κ₂ ^ 2 *
                ((f₁ * g₁ + ν₁) * (g₁ + 1 / ν₁) * κ₂ - κ₁) * ((g₁ + 1 / ν₁) * κ₂ * t - κ₁)) -
            q * (κ₁ - κ₂) * ν₁ * ((g₁ + 1 / ν₁) * ν₂ - 1) * ((g₁ + 1 / ν₁) * ν₃ - 1) *
              ((g₁ + 1 / ν₁) * ν₄ - 1) /
              ((g₁ + 1 / ν₁) * (f₁ * g₁ + f₁ / ν₁ + ν₁) * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ *
                ((g₁ + 1 / ν₁) * t - q)) +
            (q * ν₁ - t) * (q * ν₂ - t) * (q * ν₃ - t) * (q * ν₄ - t) *
              ((g₁ + 1 / ν₁) * κ₂ * t - κ₁ * q) /
              (q * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * ((f₁ * g₁ + ν₁) * q - t) * t ^ 2 *
                (q - (g₁ + 1 / ν₁) * t)) -
            q * (κ₁ - ν₅ * t) * (κ₁ - ν₆ * t) * (κ₁ - ν₇ * t) * (κ₁ - ν₈ * t) *
              κ₁ * ((g₁ + 1 / ν₁) * t - 1) /
              (κ₁ ^ 4 * (f₁ * g₁ + ν₁ - t) * t ^ 2 * ((g₁ + 1 / ν₁) * κ₂ * t - κ₁)))
        (l1CoeffPlus q κ₁ ν₅ ν₆ ν₇ ν₈ (f₁ * g₁ + ν₁)) y z := (rfl)

/-- Substituting `(f, g) = (f₁ * g₁ + ν₁, g₁ + 1 / ν₁)` for `ν₁ ≠ 0` and `g₁ ≠ 0` cancels `g₁` in
`l1Eval`. -/
theorem e7_P1_blowup_eq {q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ z : K}
    (hν₁ : ν₁ ≠ 0) (hg₁ : g₁ ≠ 0) (y : K → K) :
    l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ (f₁ * g₁ + ν₁) (g₁ + 1 / ν₁) y z =
      e7P1BlowupEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ y z := by
  rw [l1Eval_eq_qDiffEval, e7P1BlowupEval_def]; refine qDiffEval_congr_coeffs rfl ?_ rfl y
  rw [l1CoeffZero_def]
  have hnum : (g₁ + 1 / ν₁) * ν₁ - 1 = g₁ * ν₁ := by field_simp; ring
  have hden : (f₁ * g₁ + ν₁) * (g₁ + 1 / ν₁) - 1 = g₁ * (f₁ * g₁ + f₁ / ν₁ + ν₁) := by
    field_simp; ring
  rw [hnum, hden]; congr 2; congr 1
  set A := q * (κ₁ - κ₂)
  set B := ((g₁ + 1 / ν₁) * ν₂ - 1) * ((g₁ + 1 / ν₁) * ν₃ - 1) * ((g₁ + 1 / ν₁) * ν₄ - 1)
  set C := f₁ * g₁ + f₁ / ν₁ + ν₁
  have hmul1 : A * (g₁ * ν₁) * B = (A * ν₁ * B) * g₁ := by ring
  have hmul2 : (g₁ + 1 / ν₁) * (g₁ * C) * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * ((g₁ + 1 / ν₁) * z - q) =
      ((g₁ + 1 / ν₁) * C * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * ((g₁ + 1 / ν₁) * z - q)) * g₁ := by ring
  rw [show q * (κ₁ - κ₂) * (g₁ * ν₁) * ((g₁ + 1 / ν₁) * ν₂ - 1) *
        ((g₁ + 1 / ν₁) * ν₃ - 1) * ((g₁ + 1 / ν₁) * ν₄ - 1) = A * (g₁ * ν₁) * B by ring,
      show q * (κ₁ - κ₂) * ν₁ * ((g₁ + 1 / ν₁) * ν₂ - 1) *
        ((g₁ + 1 / ν₁) * ν₃ - 1) * ((g₁ + 1 / ν₁) * ν₄ - 1) = A * ν₁ * B by ring,
      hmul1, hmul2, mul_div_mul_right _ _ hg₁]

/-- Evaluates the $P_1$ blow-up limit operator at `g₁ = 0` on `y` at `z`. -/
def e7P1YEval (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ : K) (y : K → K) (z : K) : K :=
  qDiffEval q
    (fun t ↦ (q * ν₂ - t) * (q * ν₃ - t) * (q * ν₄ - t) / (q * ν₁ * ν₂ * ν₃ * ν₄ * t ^ 2))
    (fun t ↦
      -q * (κ₁ - κ₂) * (ν₁ - ν₂) * (ν₁ - ν₃) * (ν₁ - ν₄) /
          (κ₁ * (f₁ + ν₁ ^ 2) * ν₂ * ν₃ * ν₄ * (q * ν₁ - t)) +
        q * (κ₂ - ν₁ * ν₅) * (κ₂ - ν₁ * ν₆) * (κ₂ - ν₁ * ν₇) * (κ₂ - ν₁ * ν₈) /
          (κ₁ * κ₂ ^ 2 * ν₁ ^ 2 * (κ₁ * ν₁ - κ₂ * t)) -
        (q * ν₂ - t) * (q * ν₃ - t) * (q * ν₄ - t) * (κ₁ * q * ν₁ - κ₂ * t) /
          (κ₁ * q * ν₁ * ν₂ * ν₃ * ν₄ * (q * ν₁ - t) * t ^ 2) -
        q * (κ₁ - ν₅ * t) * (κ₁ - ν₆ * t) * (κ₁ - ν₇ * t) * (κ₁ - ν₈ * t) /
          (κ₁ ^ 3 * t ^ 2 * (κ₁ * ν₁ - κ₂ * t)))
    (fun t ↦
      q * (κ₁ - ν₅ * t) * (κ₁ - ν₆ * t) * (κ₁ - ν₇ * t) * (κ₁ - ν₈ * t) /
        (κ₁ ^ 4 * (ν₁ - t) * t ^ 2)) y z

/-- Definitional expansion of `e7P1YEval`. -/
theorem e7P1YEval_def (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ : K) (y : K → K) (z : K) :
    e7P1YEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ y z =
      qDiffEval q
        (fun t ↦ (q * ν₂ - t) * (q * ν₃ - t) * (q * ν₄ - t) / (q * ν₁ * ν₂ * ν₃ * ν₄ * t ^ 2))
        (fun t ↦
          -q * (κ₁ - κ₂) * (ν₁ - ν₂) * (ν₁ - ν₃) * (ν₁ - ν₄) /
              (κ₁ * (f₁ + ν₁ ^ 2) * ν₂ * ν₃ * ν₄ * (q * ν₁ - t)) +
            q * (κ₂ - ν₁ * ν₅) * (κ₂ - ν₁ * ν₆) * (κ₂ - ν₁ * ν₇) * (κ₂ - ν₁ * ν₈) /
              (κ₁ * κ₂ ^ 2 * ν₁ ^ 2 * (κ₁ * ν₁ - κ₂ * t)) -
            (q * ν₂ - t) * (q * ν₃ - t) * (q * ν₄ - t) * (κ₁ * q * ν₁ - κ₂ * t) /
              (κ₁ * q * ν₁ * ν₂ * ν₃ * ν₄ * (q * ν₁ - t) * t ^ 2) -
            q * (κ₁ - ν₅ * t) * (κ₁ - ν₆ * t) * (κ₁ - ν₇ * t) * (κ₁ - ν₈ * t) /
              (κ₁ ^ 3 * t ^ 2 * (κ₁ * ν₁ - κ₂ * t)))
        (fun t ↦
          q * (κ₁ - ν₅ * t) * (κ₁ - ν₆ * t) * (κ₁ - ν₇ * t) * (κ₁ - ν₈ * t) /
            (κ₁ ^ 4 * (ν₁ - t) * t ^ 2)) y z := (rfl)

/-- Setting `g₁ = 0` in `e7P1BlowupEval` yields `e7P1YEval` away from poles. -/
theorem e7_P1_blowup_at_zero {q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ z : K}
    (hq : q ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hκ₁₂ : κ₁ - κ₂ ≠ 0)
    (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (hν₃ : ν₃ ≠ 0) (hν₄ : ν₄ ≠ 0)
    (hf₁ : f₁ + ν₁ ^ 2 ≠ 0) (hz : z ≠ 0) (hz₁ : ν₁ - z ≠ 0) (hz₂ : q * ν₁ - z ≠ 0)
    (hzk : κ₁ * ν₁ - κ₂ * z ≠ 0) (y : K → K) :
    e7P1BlowupEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ 0 y z =
      e7P1YEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ y z := by
  rw [e7P1BlowupEval_def, e7P1YEval_def]; refine qDiffEval_congr_coeffs ?_ ?_ ?_ y
  · simp only [l1CoeffMinus_def, mul_zero, zero_add]; field_simp (disch := grind)
  · simp only [mul_zero, zero_add]; field_simp (disch := grind); ring
  · simp only [l1CoeffPlus_def, mul_zero, zero_add]

/-- Numerator constant $K_1$ in the accessory parameter of the $P_1$ $q$-Heun equation. -/
def e7P1K1 (κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ : K) : K :=
  ν₁ * (κ₁ - κ₂) * (ν₁ - ν₂) * (ν₁ - ν₃) * (ν₁ - ν₄)

/-- Definitional expansion of `e7P1K1`. -/
theorem e7P1K1_def (κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ : K) :
    e7P1K1 κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ = ν₁ * (κ₁ - κ₂) * (ν₁ - ν₂) * (ν₁ - ν₃) * (ν₁ - ν₄) := (rfl)

/-- Constant shift $K_2$ in the accessory parameter of the $P_1$ $q$-Heun equation. -/
def e7P1K2 (κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ : K) : K :=
  κ₁ * ν₁ * ((-ν₁ + ν₂ + ν₃ + ν₄) / κ₂ + 1 / ν₅ + 1 / ν₆ + 1 / ν₇ + 1 / ν₈) +
    ν₂ * ν₃ * ν₄ * (-1 / ν₁ + 1 / ν₂ + 1 / ν₃ + 1 / ν₄ + (ν₅ + ν₆ + ν₇ + ν₈) / κ₂)

/-- Definitional expansion of `e7P1K2`. -/
theorem e7P1K2_def (κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ : K) :
    e7P1K2 κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ =
      κ₁ * ν₁ * ((-ν₁ + ν₂ + ν₃ + ν₄) / κ₂ + 1 / ν₅ + 1 / ν₆ + 1 / ν₇ + 1 / ν₈) +
        ν₂ * ν₃ * ν₄ * (-1 / ν₁ + 1 / ν₂ + 1 / ν₃ + 1 / ν₄ + (ν₅ + ν₆ + ν₇ + ν₈) / κ₂) := (rfl)

/-- Accessory parameter `E` of the $P_1$ degree-four $q$-Heun equation. -/
def e7P1E (qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ : K) : K :=
  -qHalf ^ 3 * (e7P1K1 κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ / (κ₂ * (f₁ + ν₁ ^ 2)) +
    e7P1K2 κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈)

/-- Definitional expansion of `e7P1E`. -/
theorem e7P1E_def (qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ : K) :
    e7P1E qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ =
      -qHalf ^ 3 * (e7P1K1 κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ / (κ₂ * (f₁ + ν₁ ^ 2)) +
        e7P1K2 κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈) := (rfl)

/-- Verification that `prodHalf = qHalf ^ 6 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ / κ₂` squares to
`h₁ * h₂ * h₃ * h₄ * l₁ * l₂ * l₃ * l₄` under the parameter constraint for $P_1$. -/
theorem e7_P1_prodHalf_sq {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ : K}
    (hκ₂ : κ₂ ≠ 0) (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈)) :
    (qHalf ^ 6 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ / κ₂) ^ 2 =
      (qHalf ^ 3 * ν₁) * (qHalf * ν₂) * (qHalf * ν₃) * (qHalf * ν₄) *
        (qHalf * κ₁ / ν₅) * (qHalf * κ₁ / ν₆) * (qHalf * κ₁ / ν₇) * (qHalf * κ₁ / ν₈) := by
  field_simp
  linear_combination -qHalf ^ 10 * κ₁ ^ 2 * ν₁ * ν₂ * ν₃ * ν₄ * hrel

/-- Exact operator-scaling identity relating `qHeunE7Eval` on
`w ↦ m w * y w / (qHalf ^ 2 * ν₁ - w)` to `e7P1YEval` on `y`. -/
theorem e7_P1_qHeun_eval_eq {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ z : K}
    (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (hf₁ : f₁ + ν₁ ^ 2 ≠ 0) (hz : z ≠ 0) (hz₁ : ν₁ - z ≠ 0)
    (hz₂ : qHalf ^ 2 * ν₁ - z ≠ 0) (hz₄ : qHalf ^ 4 * ν₁ - z ≠ 0) (hzk : κ₁ * ν₁ - κ₂ * z ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    {m y : K → K}
    (hm_mul : m (qHalf ^ 2 * z) = (qHalf ^ 3 * κ₂ / κ₁) * m z)
    (hm_div : m (z / qHalf ^ 2) = (qHalf ^ 3 * κ₂ / κ₁)⁻¹ * m z) :
    qHeunE7Eval qHalf (qHalf ^ 3 * ν₁) (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄)
        (qHalf * κ₁ / ν₅) (qHalf * κ₁ / ν₆) (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
        (e7P1E qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁)
        (qHalf ^ 6 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ / κ₂)
        (fun w ↦ m w * y w / (qHalf ^ 2 * ν₁ - w)) z =
      m z * ((qHalf ^ 4 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * z ^ 2) / (qHalf ^ 3 * κ₂)) *
        e7P1YEval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ y z := by
  obtain ⟨hqHalf, hν₁, hν₂, hν₃, hν₄, hν₅, hν₆, hν₇, hν₈_eq⟩ := nu8_of_rel hκ₁ hκ₂ hrel
  rw [e7P1YEval_def]; refine qHeunE7Eval_div_gauge hm_mul hm_div ?_ ?_ ?_
  · field_simp (disch := grind); ring
  · rw [e7P1E_def, e7P1K1_def, e7P1K2_def, hν₈_eq]; field_simp (disch := grind); ring
  · rw [hν₈_eq]; field_simp (disch := grind); ring

/-- Algebraic reduction of `e7P1YEval` to `qHeunE7Eval` over any field `K`. -/
theorem e7_P1_eq_qHeun {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ z : K}
    (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (hf₁ : f₁ + ν₁ ^ 2 ≠ 0) (hz : z ≠ 0) (hz₁ : ν₁ - z ≠ 0)
    (hz₂ : qHalf ^ 2 * ν₁ - z ≠ 0) (hz₄ : qHalf ^ 4 * ν₁ - z ≠ 0) (hzk : κ₁ * ν₁ - κ₂ * z ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    {m y : K → K}
    (hm_mul : m (qHalf ^ 2 * z) = (qHalf ^ 3 * κ₂ / κ₁) * m z)
    (hm_div : m (z / qHalf ^ 2) = (qHalf ^ 3 * κ₂ / κ₁)⁻¹ * m z)
    (hy : e7P1YEval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ y z = 0) :
    qHeunE7Eval qHalf (qHalf ^ 3 * ν₁) (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄)
      (qHalf * κ₁ / ν₅) (qHalf * κ₁ / ν₆) (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
      (e7P1E qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁)
      (qHalf ^ 6 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ / κ₂)
      (fun w ↦ m w * y w / (qHalf ^ 2 * ν₁ - w)) z = 0 := by
  rw [e7_P1_qHeun_eval_eq hκ₁ hκ₂ hf₁ hz hz₁ hz₂ hz₄ hzk hrel hm_mul hm_div, hy, mul_zero]

private lemma complex_cpow_shifts {qHalf : ℝ} (hqHalf : 0 < qHalf) (z : ℂ) {lam qLam : ℂ}
    (hlam : ((qHalf : ℂ) ^ 2) ^ lam = qLam) :
    ((qHalf : ℂ) ^ 2 * z) ^ lam = qLam * z ^ lam ∧
      (z / (qHalf : ℂ) ^ 2) ^ lam = qLam⁻¹ * z ^ lam := by
  have hq : 0 < qHalf ^ 2 := sq_pos_of_pos hqHalf
  have hm := cpow_shift_mul hq z lam
  have hd := cpow_shift_div hq z lam
  rw [Complex.ofReal_pow, hlam] at hm hd
  exact ⟨hm, hd⟩

/-- Reduction of `e7P1YEval` on `ℂ` via `w ↦ w ^ lam * y w / ((qHalf : ℂ) ^ 2 * ν₁ - w)` for
`0 < qHalf` and arbitrary nonzero complex parameters. -/
theorem e7_P1_eq_qHeun_cpow {qHalf : ℝ} (hqHalf : 0 < qHalf)
    {κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ lam z : ℂ}
    (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (hf₁ : f₁ + ν₁ ^ 2 ≠ 0) (hz : z ≠ 0) (hz₁ : ν₁ - z ≠ 0)
    (hz₂ : (qHalf : ℂ) ^ 2 * ν₁ - z ≠ 0) (hz₄ : (qHalf : ℂ) ^ 4 * ν₁ - z ≠ 0)
    (hzk : κ₁ * ν₁ - κ₂ * z ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = (qHalf : ℂ) ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hlam : ((qHalf : ℂ) ^ 2) ^ lam = (qHalf : ℂ) ^ 3 * κ₂ / κ₁) {y : ℂ → ℂ}
    (hy : e7P1YEval ((qHalf : ℂ) ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ y z = 0) :
    qHeunE7Eval (qHalf : ℂ) ((qHalf : ℂ) ^ 3 * ν₁) (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄)
      (qHalf * κ₁ / ν₅) (qHalf * κ₁ / ν₆) (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
      (e7P1E (qHalf : ℂ) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁)
      ((qHalf : ℂ) ^ 6 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ / κ₂)
      (fun w ↦ w ^ lam * y w / ((qHalf : ℂ) ^ 2 * ν₁ - w)) z = 0 := by
  obtain ⟨hm_mul, hm_div⟩ := complex_cpow_shifts hqHalf z hlam
  exact e7_P1_eq_qHeun hκ₁ hκ₂ hf₁ hz hz₁ hz₂ hz₄ hzk hrel hm_mul hm_div hy

/-- Blow-up identity at $P_i = (\nu_i, 1 / \nu_i)$ for any `i : Fin 4` via `l1Eval_swap_nu1`. -/
theorem e7_Pi_blowup_eq {q κ₁ κ₂ : K} {ν : Fin 4 → K} {ν₅ ν₆ ν₇ ν₈ f₁ g₁ z : K}
    (i : Fin 4) (hνi : ν i ≠ 0) (hg₁ : g₁ ≠ 0) (y : K → K) :
    l1Eval q κ₁ κ₂ (ν 0) (ν 1) (ν 2) (ν 3) ν₅ ν₆ ν₇ ν₈ (f₁ * g₁ + ν i) (g₁ + 1 / ν i) y z =
      e7P1BlowupEval q κ₁ κ₂ (ν i) (ν (Equiv.swap 0 i 1))
        (ν (Equiv.swap 0 i 2)) (ν (Equiv.swap 0 i 3)) ν₅ ν₆ ν₇ ν₈ f₁ g₁ y z := by
  rw [l1Eval_swap_nu1 (i := i), Equiv.swap_apply_left]; exact e7_P1_blowup_eq hνi hg₁ y

/-- Algebraic reduction of the $P_i$ blow-up limit equation (`i : Fin 4`) to `qHeunE7Eval`. -/
theorem e7_Pi_eq_qHeun {qHalf κ₁ κ₂ : K} {ν : Fin 4 → K} {ν₅ ν₆ ν₇ ν₈ f₁ z : K}
    (i : Fin 4) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (hf₁ : f₁ + ν i ^ 2 ≠ 0) (hz : z ≠ 0) (hz₁ : ν i - z ≠ 0)
    (hz₂ : qHalf ^ 2 * ν i - z ≠ 0) (hz₄ : qHalf ^ 4 * ν i - z ≠ 0) (hzk : κ₁ * ν i - κ₂ * z ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν 0 * ν 1 * ν 2 * ν 3 * ν₅ * ν₆ * ν₇ * ν₈))
    {m y : K → K}
    (hm_mul : m (qHalf ^ 2 * z) = (qHalf ^ 3 * κ₂ / κ₁) * m z)
    (hm_div : m (z / qHalf ^ 2) = (qHalf ^ 3 * κ₂ / κ₁)⁻¹ * m z)
    (hy : e7P1YEval (qHalf ^ 2) κ₁ κ₂ (ν i) (ν (Equiv.swap 0 i 1))
      (ν (Equiv.swap 0 i 2)) (ν (Equiv.swap 0 i 3)) ν₅ ν₆ ν₇ ν₈ f₁ y z = 0) :
    qHeunE7Eval qHalf (qHalf ^ 3 * ν i) (qHalf * ν (Equiv.swap 0 i 1))
      (qHalf * ν (Equiv.swap 0 i 2)) (qHalf * ν (Equiv.swap 0 i 3))
      (qHalf * κ₁ / ν₅) (qHalf * κ₁ / ν₆) (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
      (e7P1E qHalf κ₁ κ₂ (ν i) (ν (Equiv.swap 0 i 1)) (ν (Equiv.swap 0 i 2))
        (ν (Equiv.swap 0 i 3)) ν₅ ν₆ ν₇ ν₈ f₁)
      (qHalf ^ 6 * κ₁ * (ν 0 * ν 1 * ν 2 * ν 3) / κ₂)
      (fun w ↦ m w * y w / (qHalf ^ 2 * ν i - w)) z = 0 := by
  have hp := prod_swap_fin4 ν i
  have hprod : qHalf ^ 6 * κ₁ * (ν 0 * ν 1 * ν 2 * ν 3) / κ₂ =
      qHalf ^ 6 * κ₁ * ν i * ν (Equiv.swap 0 i 1) * ν (Equiv.swap 0 i 2) *
        ν (Equiv.swap 0 i 3) / κ₂ := by rw [← hp]; ring
  rw [hprod]
  exact e7_P1_eq_qHeun hκ₁ hκ₂ hf₁ hz hz₁ hz₂ hz₄ hzk
    (by rw [hrel]; linear_combination -qHalf ^ 2 * ν₅ * ν₆ * ν₇ * ν₈ * hp) hm_mul hm_div hy

/-- Reduction of the $P_i$ blow-up limit equation (`i : Fin 4`) on `ℂ` via
`w ↦ w ^ lam * y w / ((qHalf : ℂ) ^ 2 * ν i - w)`. -/
theorem e7_Pi_eq_qHeun_cpow {qHalf : ℝ} (hqHalf : 0 < qHalf)
    {ν : Fin 4 → ℂ} {κ₁ κ₂ ν₅ ν₆ ν₇ ν₈ f₁ lam z : ℂ} (i : Fin 4)
    (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (hf₁ : f₁ + ν i ^ 2 ≠ 0) (hz : z ≠ 0) (hz₁ : ν i - z ≠ 0)
    (hz₂ : (qHalf : ℂ) ^ 2 * ν i - z ≠ 0) (hz₄ : (qHalf : ℂ) ^ 4 * ν i - z ≠ 0)
    (hzk : κ₁ * ν i - κ₂ * z ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = (qHalf : ℂ) ^ 2 * (ν 0 * ν 1 * ν 2 * ν 3 * ν₅ * ν₆ * ν₇ * ν₈))
    (hlam : ((qHalf : ℂ) ^ 2) ^ lam = (qHalf : ℂ) ^ 3 * κ₂ / κ₁) {y : ℂ → ℂ}
    (hy : e7P1YEval ((qHalf : ℂ) ^ 2) κ₁ κ₂ (ν i) (ν (Equiv.swap 0 i 1))
      (ν (Equiv.swap 0 i 2)) (ν (Equiv.swap 0 i 3)) ν₅ ν₆ ν₇ ν₈ f₁ y z = 0) :
    qHeunE7Eval (qHalf : ℂ) ((qHalf : ℂ) ^ 3 * ν i) (qHalf * ν (Equiv.swap 0 i 1))
      (qHalf * ν (Equiv.swap 0 i 2)) (qHalf * ν (Equiv.swap 0 i 3))
      (qHalf * κ₁ / ν₅) (qHalf * κ₁ / ν₆) (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
      (e7P1E (qHalf : ℂ) κ₁ κ₂ (ν i) (ν (Equiv.swap 0 i 1)) (ν (Equiv.swap 0 i 2))
        (ν (Equiv.swap 0 i 3)) ν₅ ν₆ ν₇ ν₈ f₁)
      ((qHalf : ℂ) ^ 6 * κ₁ * (ν 0 * ν 1 * ν 2 * ν 3) / κ₂)
      (fun w ↦ w ^ lam * y w / ((qHalf : ℂ) ^ 2 * ν i - w)) z = 0 := by
  obtain ⟨hm_mul, hm_div⟩ := complex_cpow_shifts hqHalf z hlam
  exact e7_Pi_eq_qHeun i hκ₁ hκ₂ hf₁ hz hz₁ hz₂ hz₄ hzk hrel hm_mul hm_div hy

/-! ### Blow-ups $P_5, \dots, P_8$ at $(\kappa_1 / \nu_i, \nu_i / \kappa_2)$ -/

/-- Blown-up $q$-difference operator at $P_5 = (\kappa_1 / \nu_5, \nu_5 / \kappa_2)$ in chart
`(f, g) = (f₁ * g₁ + κ₁ / ν₅, g₁ + ν₅ / κ₂)` after cancelling `g₁` in
`(g * κ₂ - ν₅) / (f * g * κ₂ - κ₁)`. -/
def e7P5BlowupEval (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ : K) (y : K → K) (z : K) : K :=
  qDiffEval q (l1CoeffMinus q ν₁ ν₂ ν₃ ν₄ (f₁ * g₁ + κ₁ / ν₅))
    (fun t ↦
      q * (κ₁ - κ₂) * κ₂ * ((g₁ + ν₅ / κ₂) * κ₂ - ν₆) *
          ((g₁ + ν₅ / κ₂) * κ₂ - ν₇) * ((g₁ + ν₅ / κ₂) * κ₂ - ν₈) /
          ((g₁ + ν₅ / κ₂) * κ₁ * κ₂ ^ 2 * (f₁ * g₁ * κ₂ + f₁ * ν₅ + κ₁ * κ₂ / ν₅) *
            ((g₁ + ν₅ / κ₂) * κ₂ * t - κ₁)) -
        q * (κ₁ - κ₂) * ((g₁ + ν₅ / κ₂) * ν₁ - 1) * ((g₁ + ν₅ / κ₂) * ν₂ - 1) *
          ((g₁ + ν₅ / κ₂) * ν₃ - 1) * ((g₁ + ν₅ / κ₂) * ν₄ - 1) /
          ((g₁ + ν₅ / κ₂) * ((f₁ * g₁ + κ₁ / ν₅) * (g₁ + ν₅ / κ₂) - 1) *
            κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * ((g₁ + ν₅ / κ₂) * t - q)) +
        (q * ν₁ - t) * (q * ν₂ - t) * (q * ν₃ - t) * (q * ν₄ - t) *
          ((g₁ + ν₅ / κ₂) * κ₂ * t - κ₁ * q) /
          (q * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * ((f₁ * g₁ + κ₁ / ν₅) * q - t) * t ^ 2 *
            (q - (g₁ + ν₅ / κ₂) * t)) -
        q * (κ₁ - ν₅ * t) * (κ₁ - ν₆ * t) * (κ₁ - ν₇ * t) * (κ₁ - ν₈ * t) *
          κ₁ * ((g₁ + ν₅ / κ₂) * t - 1) /
          (κ₁ ^ 4 * (f₁ * g₁ + κ₁ / ν₅ - t) * t ^ 2 * ((g₁ + ν₅ / κ₂) * κ₂ * t - κ₁)))
    (l1CoeffPlus q κ₁ ν₅ ν₆ ν₇ ν₈ (f₁ * g₁ + κ₁ / ν₅)) y z

/-- Definitional expansion of `e7P5BlowupEval`. -/
theorem e7P5BlowupEval_def (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ : K) (y : K → K) (z : K) :
    e7P5BlowupEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ y z =
      qDiffEval q (l1CoeffMinus q ν₁ ν₂ ν₃ ν₄ (f₁ * g₁ + κ₁ / ν₅))
        (fun t ↦
          q * (κ₁ - κ₂) * κ₂ * ((g₁ + ν₅ / κ₂) * κ₂ - ν₆) *
              ((g₁ + ν₅ / κ₂) * κ₂ - ν₇) * ((g₁ + ν₅ / κ₂) * κ₂ - ν₈) /
              ((g₁ + ν₅ / κ₂) * κ₁ * κ₂ ^ 2 * (f₁ * g₁ * κ₂ + f₁ * ν₅ + κ₁ * κ₂ / ν₅) *
                ((g₁ + ν₅ / κ₂) * κ₂ * t - κ₁)) -
            q * (κ₁ - κ₂) * ((g₁ + ν₅ / κ₂) * ν₁ - 1) * ((g₁ + ν₅ / κ₂) * ν₂ - 1) *
              ((g₁ + ν₅ / κ₂) * ν₃ - 1) * ((g₁ + ν₅ / κ₂) * ν₄ - 1) /
              ((g₁ + ν₅ / κ₂) * ((f₁ * g₁ + κ₁ / ν₅) * (g₁ + ν₅ / κ₂) - 1) *
                κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * ((g₁ + ν₅ / κ₂) * t - q)) +
            (q * ν₁ - t) * (q * ν₂ - t) * (q * ν₃ - t) * (q * ν₄ - t) *
              ((g₁ + ν₅ / κ₂) * κ₂ * t - κ₁ * q) /
              (q * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * ((f₁ * g₁ + κ₁ / ν₅) * q - t) * t ^ 2 *
                (q - (g₁ + ν₅ / κ₂) * t)) -
            q * (κ₁ - ν₅ * t) * (κ₁ - ν₆ * t) * (κ₁ - ν₇ * t) * (κ₁ - ν₈ * t) *
              κ₁ * ((g₁ + ν₅ / κ₂) * t - 1) /
              (κ₁ ^ 4 * (f₁ * g₁ + κ₁ / ν₅ - t) * t ^ 2 * ((g₁ + ν₅ / κ₂) * κ₂ * t - κ₁)))
        (l1CoeffPlus q κ₁ ν₅ ν₆ ν₇ ν₈ (f₁ * g₁ + κ₁ / ν₅)) y z := (rfl)

/-- Substituting `(f, g) = (f₁ * g₁ + κ₁ / ν₅, g₁ + ν₅ / κ₂)` for `κ₂ ≠ 0`, `ν₅ ≠ 0`, and `g₁ ≠ 0`
cancels `g₁` in `l1Eval`. -/
theorem e7_P5_blowup_eq {q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ z : K}
    (hκ₂ : κ₂ ≠ 0) (hν₅ : ν₅ ≠ 0) (hg₁ : g₁ ≠ 0) (y : K → K) :
    l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ (f₁ * g₁ + κ₁ / ν₅) (g₁ + ν₅ / κ₂) y z =
      e7P5BlowupEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ y z := by
  rw [l1Eval_eq_qDiffEval, e7P5BlowupEval_def]; refine qDiffEval_congr_coeffs rfl ?_ rfl y
  rw [l1CoeffZero_def]
  have hnum : (g₁ + ν₅ / κ₂) * κ₂ - ν₅ = g₁ * κ₂ := by field_simp; ring
  have hden : (f₁ * g₁ + κ₁ / ν₅) * (g₁ + ν₅ / κ₂) * κ₂ - κ₁ =
      g₁ * (f₁ * g₁ * κ₂ + f₁ * ν₅ + κ₁ * κ₂ / ν₅) := by field_simp; ring
  rw [hnum, hden]; congr 3
  set A := q * (κ₁ - κ₂)
  set B := ((g₁ + ν₅ / κ₂) * κ₂ - ν₆) * ((g₁ + ν₅ / κ₂) * κ₂ - ν₇) * ((g₁ + ν₅ / κ₂) * κ₂ - ν₈)
  set C := f₁ * g₁ * κ₂ + f₁ * ν₅ + κ₁ * κ₂ / ν₅
  have hmul1 : q * (κ₁ - κ₂) * (g₁ * κ₂) * ((g₁ + ν₅ / κ₂) * κ₂ - ν₆) *
      ((g₁ + ν₅ / κ₂) * κ₂ - ν₇) * ((g₁ + ν₅ / κ₂) * κ₂ - ν₈) = (A * κ₂ * B) * g₁ := by ring
  have hmul2 : q * (κ₁ - κ₂) * κ₂ * ((g₁ + ν₅ / κ₂) * κ₂ - ν₆) *
      ((g₁ + ν₅ / κ₂) * κ₂ - ν₇) * ((g₁ + ν₅ / κ₂) * κ₂ - ν₈) = A * κ₂ * B := by ring
  have hmul3 : (g₁ + ν₅ / κ₂) * κ₁ * κ₂ ^ 2 * (g₁ * C) * ((g₁ + ν₅ / κ₂) * κ₂ * z - κ₁) =
      ((g₁ + ν₅ / κ₂) * κ₁ * κ₂ ^ 2 * C * ((g₁ + ν₅ / κ₂) * κ₂ * z - κ₁)) * g₁ := by ring
  rw [hmul1, hmul2, hmul3, mul_div_mul_right _ _ hg₁]

/-- Evaluates the $P_5$ blow-up limit operator at `g₁ = 0` on `y` at `z`. -/
def e7P5YEval (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ : K) (y : K → K) (z : K) : K :=
  qDiffEval q
    (fun t ↦ ν₅ * (q * ν₁ - t) * (q * ν₂ - t) * (q * ν₃ - t) * (q * ν₄ - t) /
      (q * ν₁ * ν₂ * ν₃ * ν₄ * t ^ 2 * (κ₁ * q - ν₅ * t)))
    (fun t ↦
      -q * (κ₁ - κ₂) * (ν₅ - ν₆) * (ν₅ - ν₇) * (ν₅ - ν₈) /
          (κ₁ * (κ₁ * κ₂ + f₁ * ν₅ ^ 2) * (κ₁ - ν₅ * t)) -
        κ₂ * ν₅ * (q * ν₁ - t) * (q * ν₂ - t) * (q * ν₃ - t) * (q * ν₄ - t) /
          (q * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * t ^ 2 * (κ₂ * q - ν₅ * t)) +
        q * (κ₂ - ν₁ * ν₅) * (κ₂ - ν₂ * ν₅) * (κ₂ - ν₃ * ν₅) * (κ₂ - ν₄ * ν₅) /
          (κ₁ * κ₂ * ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * (κ₂ * q - ν₅ * t)) -
        q * ν₅ * (κ₂ - ν₅ * t) * (κ₁ - ν₆ * t) * (κ₁ - ν₇ * t) * (κ₁ - ν₈ * t) /
          (κ₁ ^ 3 * κ₂ * t ^ 2 * (κ₁ - ν₅ * t)))
    (fun t ↦ q * ν₅ * (κ₁ - ν₆ * t) * (κ₁ - ν₇ * t) * (κ₁ - ν₈ * t) / (κ₁ ^ 4 * t ^ 2)) y z

/-- Definitional expansion of `e7P5YEval`. -/
theorem e7P5YEval_def (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ : K) (y : K → K) (z : K) :
    e7P5YEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ y z =
      qDiffEval q
        (fun t ↦ ν₅ * (q * ν₁ - t) * (q * ν₂ - t) * (q * ν₃ - t) * (q * ν₄ - t) /
          (q * ν₁ * ν₂ * ν₃ * ν₄ * t ^ 2 * (κ₁ * q - ν₅ * t)))
        (fun t ↦
          -q * (κ₁ - κ₂) * (ν₅ - ν₆) * (ν₅ - ν₇) * (ν₅ - ν₈) /
              (κ₁ * (κ₁ * κ₂ + f₁ * ν₅ ^ 2) * (κ₁ - ν₅ * t)) -
            κ₂ * ν₅ * (q * ν₁ - t) * (q * ν₂ - t) * (q * ν₃ - t) * (q * ν₄ - t) /
              (q * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * t ^ 2 * (κ₂ * q - ν₅ * t)) +
            q * (κ₂ - ν₁ * ν₅) * (κ₂ - ν₂ * ν₅) * (κ₂ - ν₃ * ν₅) * (κ₂ - ν₄ * ν₅) /
              (κ₁ * κ₂ * ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * (κ₂ * q - ν₅ * t)) -
            q * ν₅ * (κ₂ - ν₅ * t) * (κ₁ - ν₆ * t) * (κ₁ - ν₇ * t) * (κ₁ - ν₈ * t) /
              (κ₁ ^ 3 * κ₂ * t ^ 2 * (κ₁ - ν₅ * t)))
        (fun t ↦ q * ν₅ * (κ₁ - ν₆ * t) * (κ₁ - ν₇ * t) * (κ₁ - ν₈ * t) / (κ₁ ^ 4 * t ^ 2))
        y z := (rfl)

/-- Setting `g₁ = 0` in `e7P5BlowupEval` yields `e7P5YEval` away from poles. -/
theorem e7_P5_blowup_at_zero {q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ z : K}
    (hq : q ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hκ₁₂ : κ₁ - κ₂ ≠ 0)
    (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (hν₃ : ν₃ ≠ 0) (hν₄ : ν₄ ≠ 0) (hν₅ : ν₅ ≠ 0)
    (hf₁ : κ₁ * κ₂ + f₁ * ν₅ ^ 2 ≠ 0) (hz : z ≠ 0) (hz₁ : κ₁ - ν₅ * z ≠ 0)
    (hz₂ : κ₁ * q - ν₅ * z ≠ 0) (hz₃ : κ₂ * q - ν₅ * z ≠ 0) (y : K → K) :
    e7P5BlowupEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ 0 y z =
      e7P5YEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ y z := by
  rw [e7P5BlowupEval_def, e7P5YEval_def]; refine qDiffEval_congr_coeffs ?_ ?_ ?_ y
  · simp only [l1CoeffMinus_def, mul_zero, zero_add]; field_simp (disch := grind)
  · simp only [mul_zero, zero_add]; field_simp (disch := grind); ring
  · simp only [l1CoeffPlus_def, mul_zero, zero_add]; field_simp (disch := grind)

/-- Numerator constant $K_1$ in the accessory parameter of the $P_5$ $q$-Heun equation. -/
def e7P5K1 (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ : K) : K :=
  q * ν₁ * ν₂ * ν₃ * ν₄ * (κ₁ - κ₂) * (ν₅ - ν₆) * (ν₅ - ν₇) * (ν₅ - ν₈)

/-- Definitional expansion of `e7P5K1`. -/
theorem e7P5K1_def (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ : K) :
    e7P5K1 q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ =
      q * ν₁ * ν₂ * ν₃ * ν₄ * (κ₁ - κ₂) * (ν₅ - ν₆) * (ν₅ - ν₇) * (ν₅ - ν₈) := (rfl)

/-- Constant shift $K_2$ in the accessory parameter of the $P_5$ $q$-Heun equation. -/
def e7P5K2 (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ : K) : K :=
  κ₁ * κ₂ / ν₅ * ((ν₁ + ν₂ + ν₃ + ν₄) / κ₂ - 1 / ν₅ + 1 / ν₆ + 1 / ν₇ + 1 / ν₈) +
    q * ν₁ * ν₂ * ν₃ * ν₄ * (ν₅ / κ₂) *
      (1 / ν₁ + 1 / ν₂ + 1 / ν₃ + 1 / ν₄ + (-ν₅ + ν₆ + ν₇ + ν₈) / κ₂)

/-- Definitional expansion of `e7P5K2`. -/
theorem e7P5K2_def (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ : K) :
    e7P5K2 q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ =
      κ₁ * κ₂ / ν₅ * ((ν₁ + ν₂ + ν₃ + ν₄) / κ₂ - 1 / ν₅ + 1 / ν₆ + 1 / ν₇ + 1 / ν₈) +
        q * ν₁ * ν₂ * ν₃ * ν₄ * (ν₅ / κ₂) *
          (1 / ν₁ + 1 / ν₂ + 1 / ν₃ + 1 / ν₄ + (-ν₅ + ν₆ + ν₇ + ν₈) / κ₂) := (rfl)

/-- Accessory parameter `E` of the $P_5$ degree-four $q$-Heun equation. -/
def e7P5E (qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ : K) : K :=
  -qHalf * (e7P5K1 (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ /
      (κ₂ * ν₅ * (f₁ * ν₅ ^ 2 + κ₁ * κ₂)) +
    e7P5K2 (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈)

/-- Definitional expansion of `e7P5E`. -/
theorem e7P5E_def (qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ : K) :
    e7P5E qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ =
      -qHalf * (e7P5K1 (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ /
          (κ₂ * ν₅ * (f₁ * ν₅ ^ 2 + κ₁ * κ₂)) +
        e7P5K2 (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈) := (rfl)

/-- Verification that `prodHalf = qHalf ^ 4 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ / κ₂` squares to
`h₁ * h₂ * h₃ * h₄ * l₁ * l₂ * l₃ * l₄` under the parameter constraint for $P_5$. -/
theorem e7_P5_prodHalf_sq {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ : K}
    (hqHalf : qHalf ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈)) :
    (qHalf ^ 4 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ / κ₂) ^ 2 =
      (qHalf * ν₁) * (qHalf * ν₂) * (qHalf * ν₃) * (qHalf * ν₄) *
        (κ₁ / (qHalf * ν₅)) * (qHalf * κ₁ / ν₆) * (qHalf * κ₁ / ν₇) * (qHalf * κ₁ / ν₈) := by
  field_simp
  linear_combination -κ₁ ^ 2 * ν₁ * ν₂ * ν₃ * ν₄ * hrel

/-- Exact operator-scaling identity relating `qHeunE7Eval` on
`w ↦ m w * y w / (κ₁ - ν₅ * w)` to `e7P5YEval` on `y`. -/
theorem e7_P5_qHeun_eval_eq {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ z : K}
    (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (hf₁ : f₁ * ν₅ ^ 2 + κ₁ * κ₂ ≠ 0) (hz : z ≠ 0)
    (hz₁ : κ₁ - ν₅ * z ≠ 0) (hz₂ : κ₁ * qHalf ^ 2 - ν₅ * z ≠ 0)
    (hz₃ : κ₁ - ν₅ * (qHalf ^ 2 * z) ≠ 0) (hz₄ : κ₂ * qHalf ^ 2 - ν₅ * z ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    {m y : K → K}
    (hm_mul : m (qHalf ^ 2 * z) = (qHalf ^ 3 * κ₂ / κ₁) * m z)
    (hm_div : m (z / qHalf ^ 2) = (qHalf ^ 3 * κ₂ / κ₁)⁻¹ * m z) :
    qHeunE7Eval qHalf (qHalf * ν₁) (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄)
        (κ₁ / (qHalf * ν₅)) (qHalf * κ₁ / ν₆) (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
        (e7P5E qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁)
        (qHalf ^ 4 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ / κ₂)
        (fun w ↦ m w * y w / (κ₁ - ν₅ * w)) z =
      m z * (qHalf * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * z ^ 2 / (κ₂ * ν₅)) *
        e7P5YEval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ y z := by
  obtain ⟨hqHalf, hν₁, hν₂, hν₃, hν₄, hν₅, hν₆, hν₇, hν₈_eq⟩ := nu8_of_rel hκ₁ hκ₂ hrel
  rw [e7P5YEval_def]; refine qHeunE7Eval_div_gauge hm_mul hm_div ?_ ?_ ?_
  · field_simp (disch := grind); ring
  · rw [e7P5E_def, e7P5K1_def, e7P5K2_def, hν₈_eq]; field_simp (disch := grind); ring
  · rw [hν₈_eq]; field_simp (disch := grind); ring

/-- Algebraic reduction of `e7P5YEval` to `qHeunE7Eval` over any field `K`. -/
theorem e7_P5_eq_qHeun {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ z : K}
    (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (hf₁ : f₁ * ν₅ ^ 2 + κ₁ * κ₂ ≠ 0) (hz : z ≠ 0)
    (hz₁ : κ₁ - ν₅ * z ≠ 0) (hz₂ : κ₁ * qHalf ^ 2 - ν₅ * z ≠ 0)
    (hz₃ : κ₁ - ν₅ * (qHalf ^ 2 * z) ≠ 0) (hz₄ : κ₂ * qHalf ^ 2 - ν₅ * z ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    {m y : K → K}
    (hm_mul : m (qHalf ^ 2 * z) = (qHalf ^ 3 * κ₂ / κ₁) * m z)
    (hm_div : m (z / qHalf ^ 2) = (qHalf ^ 3 * κ₂ / κ₁)⁻¹ * m z)
    (hy : e7P5YEval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ y z = 0) :
    qHeunE7Eval qHalf (qHalf * ν₁) (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄)
      (κ₁ / (qHalf * ν₅)) (qHalf * κ₁ / ν₆) (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
      (e7P5E qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁)
      (qHalf ^ 4 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ / κ₂)
      (fun w ↦ m w * y w / (κ₁ - ν₅ * w)) z = 0 := by
  rw [e7_P5_qHeun_eval_eq hκ₁ hκ₂ hf₁ hz hz₁ hz₂ hz₃ hz₄ hrel hm_mul hm_div, hy, mul_zero]

/-- Reduction of `e7P5YEval` on `ℂ` via `w ↦ w ^ lam * y w / (κ₁ - ν₅ * w)` for `0 < qHalf` and
arbitrary nonzero complex parameters. -/
theorem e7_P5_eq_qHeun_cpow {qHalf : ℝ} (hqHalf : 0 < qHalf)
    {κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ lam z : ℂ}
    (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (hf₁ : f₁ * ν₅ ^ 2 + κ₁ * κ₂ ≠ 0) (hz : z ≠ 0)
    (hz₁ : κ₁ - ν₅ * z ≠ 0) (hz₂ : κ₁ * (qHalf : ℂ) ^ 2 - ν₅ * z ≠ 0)
    (hz₃ : κ₁ - ν₅ * ((qHalf : ℂ) ^ 2 * z) ≠ 0) (hz₄ : κ₂ * (qHalf : ℂ) ^ 2 - ν₅ * z ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = (qHalf : ℂ) ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hlam : ((qHalf : ℂ) ^ 2) ^ lam = (qHalf : ℂ) ^ 3 * κ₂ / κ₁) {y : ℂ → ℂ}
    (hy : e7P5YEval ((qHalf : ℂ) ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ y z = 0) :
    qHeunE7Eval (qHalf : ℂ) (qHalf * ν₁) (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄)
      (κ₁ / (qHalf * ν₅)) (qHalf * κ₁ / ν₆) (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
      (e7P5E (qHalf : ℂ) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁)
      ((qHalf : ℂ) ^ 4 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ / κ₂)
      (fun w ↦ w ^ lam * y w / (κ₁ - ν₅ * w)) z = 0 := by
  obtain ⟨hm_mul, hm_div⟩ := complex_cpow_shifts hqHalf z hlam
  exact e7_P5_eq_qHeun hκ₁ hκ₂ hf₁ hz hz₁ hz₂ hz₃ hz₄ hrel hm_mul hm_div hy

/-- Blow-up identity at $P_{5+i} = (\kappa_1 / \mu_i, \mu_i / \kappa_2)$ (`i : Fin 4`) via
`l1Eval_swap_nu5`. -/
theorem e7_P5i_blowup_eq {q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ : K} {μ : Fin 4 → K} {f₁ g₁ z : K}
    (i : Fin 4) (hκ₂ : κ₂ ≠ 0) (hμi : μ i ≠ 0) (hg₁ : g₁ ≠ 0) (y : K → K) :
    l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ (μ 0) (μ 1) (μ 2) (μ 3)
        (f₁ * g₁ + κ₁ / μ i) (g₁ + μ i / κ₂) y z =
      e7P5BlowupEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ (μ i) (μ (Equiv.swap 0 i 1))
        (μ (Equiv.swap 0 i 2)) (μ (Equiv.swap 0 i 3)) f₁ g₁ y z := by
  rw [l1Eval_swap_nu5 (i := i), Equiv.swap_apply_left]; exact e7_P5_blowup_eq hκ₂ hμi hg₁ y

/-- Algebraic reduction of the $P_{5+i}$ blow-up limit equation (`i : Fin 4`) to `qHeunE7Eval`. -/
theorem e7_P5i_eq_qHeun {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ : K} {μ : Fin 4 → K} {f₁ z : K}
    (i : Fin 4) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (hf₁ : f₁ * μ i ^ 2 + κ₁ * κ₂ ≠ 0) (hz : z ≠ 0)
    (hz₁ : κ₁ - μ i * z ≠ 0) (hz₂ : κ₁ * qHalf ^ 2 - μ i * z ≠ 0)
    (hz₃ : κ₁ - μ i * (qHalf ^ 2 * z) ≠ 0) (hz₄ : κ₂ * qHalf ^ 2 - μ i * z ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * μ 0 * μ 1 * μ 2 * μ 3))
    {m y : K → K}
    (hm_mul : m (qHalf ^ 2 * z) = (qHalf ^ 3 * κ₂ / κ₁) * m z)
    (hm_div : m (z / qHalf ^ 2) = (qHalf ^ 3 * κ₂ / κ₁)⁻¹ * m z)
    (hy : e7P5YEval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ (μ i) (μ (Equiv.swap 0 i 1))
      (μ (Equiv.swap 0 i 2)) (μ (Equiv.swap 0 i 3)) f₁ y z = 0) :
    qHeunE7Eval qHalf (qHalf * ν₁) (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄)
      (κ₁ / (qHalf * μ i)) (qHalf * κ₁ / μ (Equiv.swap 0 i 1))
      (qHalf * κ₁ / μ (Equiv.swap 0 i 2)) (qHalf * κ₁ / μ (Equiv.swap 0 i 3))
      (e7P5E qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ (μ i) (μ (Equiv.swap 0 i 1))
        (μ (Equiv.swap 0 i 2)) (μ (Equiv.swap 0 i 3)) f₁)
      (qHalf ^ 4 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ / κ₂)
      (fun w ↦ m w * y w / (κ₁ - μ i * w)) z = 0 := by
  have hp := prod_swap_fin4 μ i
  exact e7_P5_eq_qHeun hκ₁ hκ₂ hf₁ hz hz₁ hz₂ hz₃ hz₄
    (by rw [hrel]; linear_combination -qHalf ^ 2 * ν₁ * ν₂ * ν₃ * ν₄ * hp) hm_mul hm_div hy

/-- Reduction of the $P_{5+i}$ blow-up limit equation (`i : Fin 4`) on `ℂ` via
`w ↦ w ^ lam * y w / (κ₁ - μ i * w)`. -/
theorem e7_P5i_eq_qHeun_cpow {qHalf : ℝ} (hqHalf : 0 < qHalf)
    {μ : Fin 4 → ℂ} {κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ f₁ lam z : ℂ} (i : Fin 4)
    (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (hf₁ : f₁ * μ i ^ 2 + κ₁ * κ₂ ≠ 0) (hz : z ≠ 0)
    (hz₁ : κ₁ - μ i * z ≠ 0) (hz₂ : κ₁ * (qHalf : ℂ) ^ 2 - μ i * z ≠ 0)
    (hz₃ : κ₁ - μ i * ((qHalf : ℂ) ^ 2 * z) ≠ 0) (hz₄ : κ₂ * (qHalf : ℂ) ^ 2 - μ i * z ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = (qHalf : ℂ) ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * μ 0 * μ 1 * μ 2 * μ 3))
    (hlam : ((qHalf : ℂ) ^ 2) ^ lam = (qHalf : ℂ) ^ 3 * κ₂ / κ₁) {y : ℂ → ℂ}
    (hy : e7P5YEval ((qHalf : ℂ) ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ (μ i) (μ (Equiv.swap 0 i 1))
      (μ (Equiv.swap 0 i 2)) (μ (Equiv.swap 0 i 3)) f₁ y z = 0) :
    qHeunE7Eval (qHalf : ℂ) (qHalf * ν₁) (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄)
      (κ₁ / (qHalf * μ i)) (qHalf * κ₁ / μ (Equiv.swap 0 i 1))
      (qHalf * κ₁ / μ (Equiv.swap 0 i 2)) (qHalf * κ₁ / μ (Equiv.swap 0 i 3))
      (e7P5E (qHalf : ℂ) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ (μ i) (μ (Equiv.swap 0 i 1))
        (μ (Equiv.swap 0 i 2)) (μ (Equiv.swap 0 i 3)) f₁)
      ((qHalf : ℂ) ^ 4 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ / κ₂)
      (fun w ↦ w ^ lam * y w / (κ₁ - μ i * w)) z = 0 := by
  obtain ⟨hm_mul, hm_div⟩ := complex_cpow_shifts hqHalf z hlam
  exact e7_P5i_eq_qHeun i hκ₁ hκ₂ hf₁ hz hz₁ hz₂ hz₃ hz₄ hrel hm_mul hm_div hy

end Field

end Papers.arxiv_2110_13860.E7
