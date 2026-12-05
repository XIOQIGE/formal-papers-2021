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
# The $q$-$P(D_5^{(1)})$ Equation, Blow-Ups, and the Canonical $q$-Heun Equation

This module formalizes the $q$-Painlev\'e equation of type $D_5^{(1)}$ ($q$-$P(D_5^{(1)})$), its
Lax pair $(L_1, L_2)$, the blow-up resolution of its time evolution at $P_5$, and the reduction of
$L_1 y(z) = 0$ to the canonical $q$-Heun equation (`qHeunD5Eval`) across all eight
base points $P_1, \dots, P_8$ of the initial-value space as well as the four additional parameter
restrictions $f = \kappa_1 / \nu_{7,8}$ and $f = \nu_{3,4}$, under standard Lean axioms.

## Main declarations

- **$q$-$P(D_5^{(1)})$ time evolution & Lax pair**: `qPainleveD5FRel`, `qPainleveD5GRel`,
  `fTimeEvol`, `fTimeEvolP5Blowup`, `fTimeEvol_blowup_P5_eq`, `l2Eval`, `l1CoeffMinus`,
  `l1CoeffPlus`, `l1CoeffZero`, `l1Eval`, `l1Eval_eq_qDiffEval`, and parameter symmetries
  `l1Eval_swap_nu5_nu6`, `l1Eval_swap_nu7_nu8`, `l1Eval_swap_nu1_nu2`, `l1Eval_swap_nu3_nu4`.
- **Blow-ups at $P_5$ and $P_6$**: `d5P5BlowupEval`, `d5P5YEval`, `d5P5E`, `d5_P5_blowup_eq`,
  `d5_P5_blowup_at_zero`, `d5_P5_prodHalf_sq`, `d5_P5_eq_qHeun`, `d5_P6_eq_qHeun`,
  `erratum_d5_P5_h3_counterexample`.
- **Blow-ups at $P_7$ and $P_8$**: `d5P7BlowupEval`, `d5P7YEval`, `d5P7E`, `d5_P7_blowup_eq`,
  `d5_P7_blowup_at_zero`, `d5_P7_prodHalf_sq`, `d5_P7_eq_qHeun`, `d5_P8_eq_qHeun`.
- **Blow-ups at $P_1$ and $P_2$**: `d5P1BlowupEval`, `d5P1YEval`, `d5P1E`, `d5_P1_blowup_eq`,
  `d5_P1_blowup_at_zero`, `d5_P1_prodHalf_sq`, `d5_P1_eq_qHeun`, `d5_P2_eq_qHeun`.
- **Blow-ups at $P_3$ and $P_4$**: `d5P3BlowupEval`, `d5P3YEval`, `d5P3E`, `d5_P3_blowup_eq`,
  `d5_P3_blowup_at_zero`, `d5_P3_prodHalf_sq`, `d5_P3_eq_qHeun`, `d5_P4_eq_qHeun`.
- **Other parameter restrictions & non-vacuity**: `d5Restr7E`, `d5_restr7_prodHalf_sq`,
  `d5_restr7_eq_qHeun`, `d5_restr8_eq_qHeun`, `d5Restr3E`, `d5_restr3_prodHalf_sq`,
  `d5_restr3_eq_qHeun`, `d5_restr4_eq_qHeun`, `erratum_d5_restr3_E_counterexample`,
  `d5_rational_nonvacuity_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.13860v1`, Section 1 lines
95--141 and Section 2.1 lines 160--333):
- $q$-$P(D_5^{(1)})$ evolution, and $P_5$ blow-up resolution (lines
  107--126, 162--170): `qPainleveD5FRel`, `qPainleveD5GRel`, `fTimeEvol`, `fTimeEvolP5Blowup`,
  `fTimeEvol_blowup_P5_eq`.
- Lax operators $L_1$ and $L_2$ (lines 98--100, 173--175): `l1CoeffMinus`, `l1CoeffPlus`,
  `l1CoeffZero`, `l1Eval`, `l2Eval`.
- Subsection 2.1.1, `\label{sec:D15P5P6}` and `\label{eq:D5P5}` (lines 129--139, 185--217):
  `d5P5BlowupEval`, `d5P5YEval`, `d5_P5_blowup_eq`, `d5_P5_blowup_at_zero`, `d5_P5_prodHalf_sq`,
  `d5_P5_eq_qHeun`, `d5_P6_eq_qHeun`.
- Subsection 2.1.2 (lines 219--252): `d5P7BlowupEval`, `d5P7YEval`, `d5_P7_blowup_eq`,
  `d5_P7_blowup_at_zero`, `d5_P7_prodHalf_sq`, `d5_P7_eq_qHeun`, `d5_P8_eq_qHeun`.
- Subsection 2.1.3 (lines 253--276): `d5P1BlowupEval`, `d5P1YEval`, `d5_P1_blowup_eq`,
  `d5_P1_blowup_at_zero`, `d5_P1_prodHalf_sq`, `d5_P1_eq_qHeun`, `d5_P2_eq_qHeun`.
- Subsection 2.1.4 (lines 277--308): `d5P3BlowupEval`, `d5P3YEval`, `d5_P3_blowup_eq`,
  `d5_P3_blowup_at_zero`, `d5_P3_prodHalf_sq`, `d5_P3_eq_qHeun`, `d5_P4_eq_qHeun`.
- Subsection 2.1.5 (lines 309--333): `d5_restr7_eq_qHeun`, `d5_restr8_eq_qHeun`,
  `d5_restr3_eq_qHeun`, `d5_restr4_eq_qHeun`.

## Formalization Notes

- Lines 136, 206, and 211 (`arXiv:2110.13860v1`, Subsection 2.1.1, $P_5$ parameter
  correspondence): dividing the constant term
  $q^2 \nu_1 \nu_2 \nu_3 \nu_4 \nu_5 / \kappa_2 + \kappa_1^2 \kappa_2 / (\nu_5 \nu_7 \nu_8)$ of
  `\label{eq:D5P5}` by $\nu_1 \nu_2$ under $\kappa_1^2 \kappa_2^2 = q \nu_1 \dots \nu_8$ yields
  $q^2 \nu_3 \nu_4 \nu_5 / \kappa_2 + q \nu_3 \nu_4 \nu_6 / \kappa_2$. Matching
  $(l_1 l_2 l_3 l_4 h_1 h_2)^{1/2} (h_3^{1/2} + h_3^{-1/2})$ requires $h_3 = q \nu_5 / \nu_6$
  rather than the printed $h_3 = q \nu_6 / \nu_5$ (which produces
  $q^2 \nu_3 \nu_4 \nu_6 / \kappa_2 + q \nu_3 \nu_4 \nu_5 / \kappa_2$). Repaired in
  `d5_P5_eq_qHeun` and witnessed over `ℚ` by `erratum_d5_P5_h3_counterexample`.
- Line 326 (`arXiv:2110.13860v1`, Subsection 2.1.5, restriction $f = \nu_3$): in the linear
  $z$-coefficient of the rescaled equation, the $(1 / g)$-term inside the negated parenthesis is
  printed as $+\frac{(\nu_3 \nu_7 - \kappa_1)(\nu_4 \nu_7 - \kappa_1)}{\nu_1 \nu_2 \nu_3 \nu_7
  \nu_7}\frac{1}{g}$, whereas expanding $(q / (\nu_1 \nu_2))(z - \nu_3) L_1 y(z)$ at $f = \nu_3$
  gives $-\frac{(\nu_3 \nu_7 - \kappa_1)(\nu_3 \nu_8 - \kappa_1)}{\nu_1 \nu_2 \nu_3 \nu_7
  \nu_8}\frac{1}{g}$. Repaired in `d5Restr3E` / `d5_restr3_eq_qHeun` and witnessed over `ℚ` by
  `erratum_d5_restr3_E_counterexample`.
-/

public section

namespace Papers.arxiv_2110_13860.D5

section TimeEvolutionAndLax

variable {K : Type*} [Field K]

/-- Forward $f$-evolution relation of $q$-$P(D_5^{(1)})$:
`f * fBar = ν₃ * ν₄ * (g - ν₅ / κ₂) * (g - ν₆ / κ₂) / ((g - 1 / ν₁) * (g - 1 / ν₂))`. -/
def qPainleveD5FRel (ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ κ₂ f fBar g : K) : Prop :=
  f * fBar = ν₃ * ν₄ * (g - ν₅ / κ₂) * (g - ν₆ / κ₂) / ((g - 1 / ν₁) * (g - 1 / ν₂))

/-- Definitional expansion of `qPainleveD5FRel`. -/
theorem qPainleveD5FRel_def (ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ κ₂ f fBar g : K) :
    qPainleveD5FRel ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ κ₂ f fBar g ↔
      f * fBar = ν₃ * ν₄ * (g - ν₅ / κ₂) * (g - ν₆ / κ₂) / ((g - 1 / ν₁) * (g - 1 / ν₂)) :=
  Iff.rfl

/-- Backward $g$-evolution relation of $q$-$P(D_5^{(1)})$:
`g * gUnder = 1 / (ν₁ * ν₂) * ((f - κ₁ / ν₇) * (f - κ₁ / ν₈)) / ((f - ν₃) * (f - ν₄))`. -/
def qPainleveD5GRel (ν₁ ν₂ ν₃ ν₄ ν₇ ν₈ κ₁ f g gUnder : K) : Prop :=
  g * gUnder = 1 / (ν₁ * ν₂) * ((f - κ₁ / ν₇) * (f - κ₁ / ν₈)) / ((f - ν₃) * (f - ν₄))

/-- Definitional expansion of `qPainleveD5GRel`. -/
theorem qPainleveD5GRel_def (ν₁ ν₂ ν₃ ν₄ ν₇ ν₈ κ₁ f g gUnder : K) :
    qPainleveD5GRel ν₁ ν₂ ν₃ ν₄ ν₇ ν₈ κ₁ f g gUnder ↔
      g * gUnder = 1 / (ν₁ * ν₂) * ((f - κ₁ / ν₇) * (f - κ₁ / ν₈)) / ((f - ν₃) * (f - ν₄)) :=
  Iff.rfl

/-- Forward time-evolution map `\overline{f}` of $q$-$P(D_5^{(1)})$. -/
def fTimeEvol (ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ κ₂ f g : K) : K :=
  ν₃ * ν₄ * (g - ν₅ / κ₂) * (g - ν₆ / κ₂) / (f * (g - 1 / ν₁) * (g - 1 / ν₂))

/-- Definitional expansion of `fTimeEvol`. -/
theorem fTimeEvol_def (ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ κ₂ f g : K) :
    fTimeEvol ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ κ₂ f g =
      ν₃ * ν₄ * (g - ν₅ / κ₂) * (g - ν₆ / κ₂) / (f * (g - 1 / ν₁) * (g - 1 / ν₂)) :=
  (rfl)

/-- Resolved forward time-evolution formula for `\overline{f}` in the $P_5$ blow-up chart
`(f, g) = (f₁, f₁ * g₁ + ν₅ / κ₂)`. -/
def fTimeEvolP5Blowup (ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ κ₂ f₁ g₁ : K) : K :=
  ν₃ * ν₄ * g₁ * (f₁ * g₁ + (ν₅ - ν₆) / κ₂) /
    ((f₁ * g₁ + ν₅ / κ₂ - 1 / ν₁) * (f₁ * g₁ + ν₅ / κ₂ - 1 / ν₂))

/-- Definitional expansion of `fTimeEvolP5Blowup`. -/
theorem fTimeEvolP5Blowup_def (ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ κ₂ f₁ g₁ : K) :
    fTimeEvolP5Blowup ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ κ₂ f₁ g₁ =
      ν₃ * ν₄ * g₁ * (f₁ * g₁ + (ν₅ - ν₆) / κ₂) /
        ((f₁ * g₁ + ν₅ / κ₂ - 1 / ν₁) * (f₁ * g₁ + ν₅ / κ₂ - 1 / ν₂)) :=
  (rfl)

/-- Compatibility of `fTimeEvol` with `qPainleveD5FRel` for `f ≠ 0`. -/
theorem qPainleveD5FRel_fTimeEvol {ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ κ₂ f g : K} (hf : f ≠ 0) :
    qPainleveD5FRel ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ κ₂ f (fTimeEvol ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ κ₂ f g) g := by
  rw [qPainleveD5FRel_def, fTimeEvol_def]
  field_simp

/-- Resolution of the `0 / 0` indeterminacy of `fTimeEvol` at $P_5 = (0, \nu_5 / \kappa_2)$:
for `f₁ ≠ 0` and `κ₂ ≠ 0`, substituting `g = f₁ * g₁ + ν₅ / κ₂` into `fTimeEvol` cancels `f₁`
and yields `fTimeEvolP5Blowup`, which extends regularly to the exceptional line `f₁ = 0`. -/
theorem fTimeEvol_blowup_P5_eq {ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ κ₂ f₁ g₁ : K}
    (hf₁ : f₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) :
    fTimeEvol ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ κ₂ f₁ (f₁ * g₁ + ν₅ / κ₂) =
      fTimeEvolP5Blowup ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ κ₂ f₁ g₁ := by
  rw [fTimeEvol_def, fTimeEvolP5Blowup_def]
  have hsub : f₁ * g₁ + ν₅ / κ₂ - ν₆ / κ₂ = f₁ * g₁ + (ν₅ - ν₆) / κ₂ := by
    field_simp
    ring
  rw [add_sub_cancel_right, hsub]
  field_simp

/-- Evaluation of the auxiliary Lax operator $L_2 = (1 - f / z) T + T_z - 1 / g$ on `(y, yBar)` at
`z`. -/
def l2Eval (q f g : K) (y yBar : K → K) (z : K) : K :=
  (1 - f / z) * yBar z + y (q * z) - 1 / g * y z

/-- Definitional expansion of `l2Eval`. -/
theorem l2Eval_def (q f g : K) (y yBar : K → K) (z : K) :
    l2Eval q f g y yBar z = (1 - f / z) * yBar z + y (q * z) - 1 / g * y z :=
  (rfl)

/-- Backward-shift coefficient `y (z / q)` of the $q$-$P(D_5^{(1)})$ Lax operator $L_1$. -/
def l1CoeffMinus (q ν₁ ν₂ ν₃ ν₄ f z : K) : K :=
  -(ν₁ * ν₂ * (z - q * ν₃) * (z - q * ν₄) / (q * (q * f - z)))

/-- Definitional expansion of `l1CoeffMinus`. -/
theorem l1CoeffMinus_def (q ν₁ ν₂ ν₃ ν₄ f z : K) :
    l1CoeffMinus q ν₁ ν₂ ν₃ ν₄ f z =
      -(ν₁ * ν₂ * (z - q * ν₃) * (z - q * ν₄) / (q * (q * f - z))) :=
  (rfl)

/-- Forward-shift coefficient `y (q * z)` of the $q$-$P(D_5^{(1)})$ Lax operator $L_1$. -/
def l1CoeffPlus (q κ₁ ν₇ ν₈ f z : K) : K :=
  -((z - κ₁ / ν₇) * (z - κ₁ / ν₈) / (q * (f - z)))

/-- Definitional expansion of `l1CoeffPlus`. -/
theorem l1CoeffPlus_def (q κ₁ ν₇ ν₈ f z : K) :
    l1CoeffPlus q κ₁ ν₇ ν₈ f z = -((z - κ₁ / ν₇) * (z - κ₁ / ν₈) / (q * (f - z))) :=
  (rfl)

/-- Zero-shift coefficient `y z` of the $q$-$P(D_5^{(1)})$ Lax operator $L_1$. -/
def l1CoeffZero (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g z : K) : K :=
  z * (g * ν₁ - 1) * (g * ν₂ - 1) / (q * g) -
    ν₁ * ν₂ * ν₃ * ν₄ * (g - ν₅ / κ₂) * (g - ν₆ / κ₂) / (f * g) +
    ν₁ * ν₂ * (z - q * ν₃) * (z - q * ν₄) / (q * (q * f - z)) * g +
    (z - κ₁ / ν₇) * (z - κ₁ / ν₈) / (q * (f - z)) * (1 / g)

/-- Definitional expansion of `l1CoeffZero`. -/
theorem l1CoeffZero_def (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g z : K) :
    l1CoeffZero q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g z =
      z * (g * ν₁ - 1) * (g * ν₂ - 1) / (q * g) -
        ν₁ * ν₂ * ν₃ * ν₄ * (g - ν₅ / κ₂) * (g - ν₆ / κ₂) / (f * g) +
        ν₁ * ν₂ * (z - q * ν₃) * (z - q * ν₄) / (q * (q * f - z)) * g +
        (z - κ₁ / ν₇) * (z - κ₁ / ν₈) / (q * (f - z)) * (1 / g) :=
  (rfl)

/-- Evaluation of the $q$-$P(D_5^{(1)})$ Lax operator $L_1$ on `y` at `z`. -/
def l1Eval (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g : K) (y : K → K) (z : K) : K :=
  qDiffEval q (l1CoeffMinus q ν₁ ν₂ ν₃ ν₄ f)
    (l1CoeffZero q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g) (l1CoeffPlus q κ₁ ν₇ ν₈ f) y z

/-- Rewrites `l1Eval` directly as `qDiffEval`. -/
theorem l1Eval_eq_qDiffEval (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g : K) (y : K → K) (z : K) :
    l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g y z =
      qDiffEval q (l1CoeffMinus q ν₁ ν₂ ν₃ ν₄ f)
        (l1CoeffZero q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g) (l1CoeffPlus q κ₁ ν₇ ν₈ f) y z :=
  (rfl)

/-- Explicit three-term expansion of `l1Eval`. -/
theorem l1Eval_def (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g : K) (y : K → K) (z : K) :
    l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g y z =
      l1CoeffMinus q ν₁ ν₂ ν₃ ν₄ f z * y (z / q) +
        l1CoeffZero q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g z * y z +
        l1CoeffPlus q κ₁ ν₇ ν₈ f z * y (q * z) :=
  qDiffEval_def _ _ _ _ _ _

/-- Symmetry of `l1Eval` under exchanging `ν₅` and `ν₆` ($P_5 \leftrightarrow P_6$). -/
theorem l1Eval_swap_nu5_nu6 (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g : K) (y : K → K) (z : K) :
    l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g y z =
      l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₆ ν₅ ν₇ ν₈ f g y z := by
  rw [l1Eval_def, l1Eval_def, l1CoeffMinus_def, l1CoeffPlus_def,
    l1CoeffZero_def, l1CoeffZero_def]
  ring

/-- Symmetry of `l1Eval` under exchanging `ν₇` and `ν₈` ($P_7 \leftrightarrow P_8$). -/
theorem l1Eval_swap_nu7_nu8 (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g : K) (y : K → K) (z : K) :
    l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g y z =
      l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₈ ν₇ f g y z := by
  rw [l1Eval_def, l1Eval_def, l1CoeffMinus_def, l1CoeffPlus_def, l1CoeffPlus_def,
    l1CoeffZero_def, l1CoeffZero_def]
  ring

/-- Symmetry of `l1Eval` under exchanging `ν₁` and `ν₂` ($P_1 \leftrightarrow P_2$). -/
theorem l1Eval_swap_nu1_nu2 (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g : K) (y : K → K) (z : K) :
    l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g y z =
      l1Eval q κ₁ κ₂ ν₂ ν₁ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g y z := by
  rw [l1Eval_def, l1Eval_def, l1CoeffMinus_def, l1CoeffMinus_def, l1CoeffPlus_def,
    l1CoeffZero_def, l1CoeffZero_def]
  ring

/-- Symmetry of `l1Eval` under exchanging `ν₃` and `ν₄` ($P_3 \leftrightarrow P_4$). -/
theorem l1Eval_swap_nu3_nu4 (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g : K) (y : K → K) (z : K) :
    l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g y z =
      l1Eval q κ₁ κ₂ ν₁ ν₂ ν₄ ν₃ ν₅ ν₆ ν₇ ν₈ f g y z := by
  rw [l1Eval_def, l1Eval_def, l1CoeffMinus_def, l1CoeffMinus_def, l1CoeffPlus_def,
    l1CoeffZero_def, l1CoeffZero_def]
  ring

end TimeEvolutionAndLax

section Helpers

variable {K : Type*} [Field K]

private lemma h3Half_ne_zero {a b h : K} (ha : a ≠ 0) (hb : b ≠ 0) (hh : h ^ 2 = a / b) :
    h ≠ 0 := by
  intro h0
  rw [h0, zero_pow two_ne_zero] at hh
  exact div_ne_zero ha hb hh.symm

private lemma prodHalf_mul_sum {c a b h p : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hh : h ^ 2 = a / b) (hp : p * h = c) :
    p * (h + h⁻¹) = c + c * b / a := by
  have hh0 : h ≠ 0 := h3Half_ne_zero ha hb hh
  have hp' : p = c / h := by field_simp; exact hp
  have hinv : h⁻¹ = h / (a / b) := by rw [← hh, sq, div_mul_cancel_left₀ hh0]
  rw [hp', hinv]
  field_simp

private lemma sq_eq_of_mul_eq {a b c rhs : K} (ha : a ≠ 0) (hb : b ≠ 0) {h p : K}
    (hh : h ^ 2 = a / b) (hp : p * h = c) (hmatch : c ^ 2 = rhs * (a / b)) :
    p ^ 2 = rhs := by
  have hsq : p ^ 2 * (a / b) = rhs * (a / b) := by
    rw [← hh, ← mul_pow, hp, hmatch, hh]
  exact mul_right_cancel₀ (div_ne_zero ha hb) hsq

private lemma kappa1_sq_eq {q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ : K} (hκ₂ : κ₂ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = q * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈)) :
    κ₁ ^ 2 = q * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈) / κ₂ ^ 2 := by
  field_simp; linear_combination hrel

private lemma ne_zero_of_mul_ne {a b : K} (_hb : b ≠ 0) (hab : a * b ≠ 0) : a ≠ 0 :=
  fun ha ↦ hab (by rw [ha, zero_mul])

end Helpers

section BlowupP5P6

variable {K : Type*} [Field K]

/-- Blown-up Lax operator $L_1$ in the chart `(f, g) = (f₁, f₁ * g₁ + ν₅ / κ₂)` near
$P_5 = (0, \nu_5 / \kappa_2)$. -/
def d5P5BlowupEval (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ : K) (y : K → K) (z : K) : K :=
  -g₁ * ν₁ * ν₂ * ν₃ * ν₄ * (f₁ * g₁ * κ₂ + ν₅ - ν₆) / (f₁ * g₁ * κ₂ + ν₅) * y z +
    ν₁ * ν₂ * (q * ν₃ - z) * (q * ν₄ - z) * ((f₁ * g₁ * κ₂ + ν₅) * y z - κ₂ * y (z / q)) /
      (κ₂ * q * (f₁ * q - z)) +
    (ν₁ * ν₅ - κ₂ + f₁ * g₁ * κ₂ * ν₁) * (ν₂ * ν₅ - κ₂ + f₁ * g₁ * κ₂ * ν₂) * z /
      (κ₂ * q * (f₁ * g₁ * κ₂ + ν₅)) * y z -
    (-κ₁ + ν₇ * z) * (-κ₁ + ν₈ * z) * (-κ₂ * y z + (f₁ * g₁ * κ₂ + ν₅) * y (q * z)) /
      (q * (f₁ * g₁ * κ₂ + ν₅) * ν₇ * ν₈ * (f₁ - z))

/-- Definitional expansion of `d5P5BlowupEval`. -/
theorem d5P5BlowupEval_def (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ : K)
    (y : K → K) (z : K) :
    d5P5BlowupEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ y z =
      -g₁ * ν₁ * ν₂ * ν₃ * ν₄ * (f₁ * g₁ * κ₂ + ν₅ - ν₆) / (f₁ * g₁ * κ₂ + ν₅) * y z +
        ν₁ * ν₂ * (q * ν₃ - z) * (q * ν₄ - z) * ((f₁ * g₁ * κ₂ + ν₅) * y z - κ₂ * y (z / q)) /
          (κ₂ * q * (f₁ * q - z)) +
        (ν₁ * ν₅ - κ₂ + f₁ * g₁ * κ₂ * ν₁) * (ν₂ * ν₅ - κ₂ + f₁ * g₁ * κ₂ * ν₂) * z /
          (κ₂ * q * (f₁ * g₁ * κ₂ + ν₅)) * y z -
        (-κ₁ + ν₇ * z) * (-κ₁ + ν₈ * z) * (-κ₂ * y z + (f₁ * g₁ * κ₂ + ν₅) * y (q * z)) /
          (q * (f₁ * g₁ * κ₂ + ν₅) * ν₇ * ν₈ * (f₁ - z)) :=
  (rfl)

/-- Unrescaled limit $q$-difference operator on `y` along the $P_5$ exceptional line `f₁ = 0`. -/
def d5P5YEval (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g₁ : K) (y : K → K) (z : K) : K :=
  ν₁ * ν₂ * (z - q * ν₃) * (z - q * ν₄) * y (z / q) +
    (z - κ₁ / ν₇) * (z - κ₁ / ν₈) * y (q * z) -
    ((ν₁ + ν₂) * z ^ 2 +
      (q * g₁ * ν₁ * ν₂ * ν₃ * ν₄ * (1 - ν₆ / ν₅) -
        q * ν₁ * ν₂ * ν₅ * (ν₃ + ν₄) / κ₂ -
        κ₁ * κ₂ * (ν₇ + ν₈) / (ν₅ * ν₇ * ν₈)) * z +
      q ^ 2 * ν₁ * ν₂ * ν₃ * ν₄ * ν₅ / κ₂ +
      κ₁ ^ 2 * κ₂ / (ν₅ * ν₇ * ν₈)) * y z

/-- Definitional expansion of `d5P5YEval`. -/
theorem d5P5YEval_def (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g₁ : K) (y : K → K) (z : K) :
    d5P5YEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g₁ y z =
      ν₁ * ν₂ * (z - q * ν₃) * (z - q * ν₄) * y (z / q) +
        (z - κ₁ / ν₇) * (z - κ₁ / ν₈) * y (q * z) -
        ((ν₁ + ν₂) * z ^ 2 +
          (q * g₁ * ν₁ * ν₂ * ν₃ * ν₄ * (1 - ν₆ / ν₅) -
            q * ν₁ * ν₂ * ν₅ * (ν₃ + ν₄) / κ₂ -
            κ₁ * κ₂ * (ν₇ + ν₈) / (ν₅ * ν₇ * ν₈)) * z +
          q ^ 2 * ν₁ * ν₂ * ν₃ * ν₄ * ν₅ / κ₂ +
          κ₁ ^ 2 * κ₂ / (ν₅ * ν₇ * ν₈)) * y z :=
  (rfl)

/-- Accessory parameter `E` of the $q$-Heun equation obtained on the $P_5$ exceptional line. -/
def d5P5E (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g₁ : K) : K :=
  q * g₁ * ν₃ * ν₄ * (1 - ν₆ / ν₅) - q * ν₅ * (ν₃ + ν₄) / κ₂ -
    κ₁ * κ₂ * (ν₇ + ν₈) / (ν₁ * ν₂ * ν₅ * ν₇ * ν₈)

/-- Definitional expansion of `d5P5E`. -/
theorem d5P5E_def (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g₁ : K) :
    d5P5E q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g₁ =
      q * g₁ * ν₃ * ν₄ * (1 - ν₆ / ν₅) - q * ν₅ * (ν₃ + ν₄) / κ₂ -
        κ₁ * κ₂ * (ν₇ + ν₈) / (ν₁ * ν₂ * ν₅ * ν₇ * ν₈) :=
  (rfl)

/-- Substituting `(f, g) = (f₁, f₁ * g₁ + ν₅ / κ₂)` into `l1Eval` for `f₁ ≠ 0` cancels `f₁` and
yields `d5P5BlowupEval`. -/
theorem d5_P5_blowup_eq {q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ z : K}
    (hq : q ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0) (hf₁ : f₁ ≠ 0)
    (hg : f₁ * g₁ * κ₂ + ν₅ ≠ 0) (hfz : f₁ - z ≠ 0) (hfqz : q * f₁ - z ≠ 0) (y : K → K) :
    l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ (f₁ * g₁ + ν₅ / κ₂) y z =
      d5P5BlowupEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ y z := by
  have hfqz' : f₁ * q - z ≠ 0 := by rw [mul_comm]; exact hfqz
  have hg' : f₁ * g₁ + ν₅ / κ₂ ≠ 0 :=
    ne_zero_of_mul_ne hκ₂ (by convert hg using 1; field_simp)
  rw [l1Eval_def, l1CoeffMinus_def, l1CoeffPlus_def, l1CoeffZero_def, d5P5BlowupEval_def]
  field_simp
  ring

/-- Evaluating `q * z * d5P5BlowupEval` on the exceptional line `f₁ = 0` gives `d5P5YEval`. -/
theorem d5_P5_blowup_at_zero {q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g₁ z : K}
    (hq : q ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₅ : ν₅ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hz : z ≠ 0) (y : K → K) :
    q * z * d5P5BlowupEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ 0 g₁ y z =
      d5P5YEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g₁ y z := by
  have hmz : -z ≠ 0 := neg_ne_zero.mpr hz
  rw [d5P5BlowupEval_def, d5P5YEval_def]
  simp only [zero_mul, zero_add, zero_sub]
  field_simp
  ring

/-- Square-root consistency at $P_5$: `prodHalf ^ 2 = l₁ * l₂ * l₃ * l₄ * h₁ * h₂` for the $P_5$
$q$-Heun parameters. -/
theorem d5_P5_prodHalf_sq {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ h₃Half prodHalf : K}
    (hqHalf : qHalf ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (hν₅ : ν₅ ≠ 0)
    (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₃ : h₃Half ^ 2 = qHalf ^ 2 * ν₅ / ν₆)
    (hprod : prodHalf * h₃Half = qHalf ^ 4 * ν₃ * ν₄ * ν₅ / κ₂) :
    prodHalf ^ 2 =
      (qHalf * κ₁ / ν₇) * (qHalf * κ₁ / ν₈) * (1 / ν₁) * (1 / ν₂) *
        (qHalf * ν₃) * (qHalf * ν₄) := by
  refine sq_eq_of_mul_eq (mul_ne_zero (pow_ne_zero 2 hqHalf) hν₅) hν₆ hh₃ hprod ?_
  have hrhs : (qHalf * κ₁ / ν₇) * (qHalf * κ₁ / ν₈) * (1 / ν₁) * (1 / ν₂) *
      (qHalf * ν₃) * (qHalf * ν₄) =
      qHalf ^ 4 * κ₁ ^ 2 * ν₃ * ν₄ / (ν₁ * ν₂ * ν₇ * ν₈) := by ring
  rw [hrhs, kappa1_sq_eq hκ₂ hrel]
  field_simp

/-- Reduction of the $P_5$ blow-up equation to the canonical $q$-Heun operator `qHeunD5Eval` with
repaired exponent parameter `h₃ = q * ν₅ / ν₆` (`h₃Half ^ 2 = qHalf ^ 2 * ν₅ / ν₆`). -/
theorem d5_P5_eq_qHeun {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g₁ h₃Half prodHalf z : K}
    (hqHalf : qHalf ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (hν₅ : ν₅ ≠ 0)
    (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₃ : h₃Half ^ 2 = qHalf ^ 2 * ν₅ / ν₆)
    (hprod : prodHalf * h₃Half = qHalf ^ 4 * ν₃ * ν₄ * ν₅ / κ₂) (y : K → K) :
    (ν₁ * ν₂)⁻¹ * d5P5YEval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g₁ y z =
      qHeunD5Eval qHalf (qHalf * ν₃) (qHalf * ν₄) h₃Half
        (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈) (1 / ν₁) (1 / ν₂)
        (d5P5E (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g₁) prodHalf y z := by
  rw [d5P5YEval_def, qHeunD5Eval_def, d5P5E_def,
    prodHalf_mul_sum (mul_ne_zero (pow_ne_zero 2 hqHalf) hν₅) hν₆ hh₃ hprod,
    kappa1_sq_eq hκ₂ hrel]
  field_simp
  ring

/-- Blow-up and $q$-Heun reduction at $P_6 = (0, \nu_6 / \kappa_2)$ obtained from $P_5$ via the
`ν₅ ↔ ν₆` symmetry of `l1Eval`. -/
theorem d5_P6_eq_qHeun {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g₁ h₃Half prodHalf z : K}
    (hqHalf : qHalf ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (hν₅ : ν₅ ≠ 0)
    (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0) (hz : z ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₃ : h₃Half ^ 2 = qHalf ^ 2 * ν₆ / ν₅)
    (hprod : prodHalf * h₃Half = qHalf ^ 4 * ν₃ * ν₄ * ν₆ / κ₂) (y : K → K) :
    (∀ f₁ : K, f₁ ≠ 0 → f₁ * g₁ * κ₂ + ν₆ ≠ 0 → f₁ - z ≠ 0 → qHalf ^ 2 * f₁ - z ≠ 0 →
      l1Eval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ (f₁ * g₁ + ν₆ / κ₂) y z =
        d5P5BlowupEval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₆ ν₅ ν₇ ν₈ f₁ g₁ y z) ∧
    (ν₁ * ν₂)⁻¹ * (qHalf ^ 2 * z *
        d5P5BlowupEval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₆ ν₅ ν₇ ν₈ 0 g₁ y z) =
      qHeunD5Eval qHalf (qHalf * ν₃) (qHalf * ν₄) h₃Half
        (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈) (1 / ν₁) (1 / ν₂)
        (d5P5E (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₆ ν₅ ν₇ ν₈ g₁) prodHalf y z := by
  have hrel' : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₆ * ν₅ * ν₇ * ν₈) := by
    linear_combination hrel
  refine ⟨fun f₁ hf₁ hg hfz hfqz ↦ ?_, ?_⟩
  · rw [l1Eval_swap_nu5_nu6]
    exact d5_P5_blowup_eq (pow_ne_zero 2 hqHalf) hκ₂ hν₇ hν₈ hf₁ hg hfz hfqz y
  · rw [d5_P5_blowup_at_zero (pow_ne_zero 2 hqHalf) hκ₂ hν₆ hν₇ hν₈ hz]
    exact d5_P5_eq_qHeun hqHalf hκ₂ hν₁ hν₂ hν₆ hν₅ hν₇ hν₈ hrel' hh₃ hprod y

end BlowupP5P6

section BlowupP7P8

variable {K : Type*} [Field K]

/-- Nonsingular blown-up Lax operator $L_1$ in the chart `(f, g) = (f₁ * g₁ + κ₁ / ν₇, g₁)` near
$P_7 = (\kappa_1 / \nu_7, 0)$ after cancelling the $1 / g_1$ poles via
`κ₁ ^ 2 * κ₂ ^ 2 = q * ν₁ * ⋯ * ν₈`. -/
def d5P7BlowupEval (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ : K) (y : K → K) (z : K) : K :=
  (ν₁ * ν₂ * ν₃ * ν₄ * ν₇ * (-κ₁ * κ₂ ^ 2 * g₁ + κ₁ * κ₂ * (ν₅ + ν₆) + ν₅ * ν₆ * f₁ * ν₇) /
      (κ₁ * κ₂ ^ 2 * (κ₁ + f₁ * g₁ * ν₇)) +
    (g₁ * ν₁ * ν₂ - (ν₁ + ν₂)) * z / q -
    f₁ * ν₇ * (κ₁ - ν₈ * z) / (q * ν₈ * (κ₁ + f₁ * g₁ * ν₇ - ν₇ * z))) * y z +
    ν₁ * ν₂ * ν₇ * (q * ν₃ - z) * (q * ν₄ - z) * (g₁ * y z - y (z / q)) /
      (q * (κ₁ * q + f₁ * g₁ * q * ν₇ - ν₇ * z)) -
    (κ₁ - ν₇ * z) * (κ₁ - ν₈ * z) * y (q * z) /
      (q * ν₈ * (κ₁ + f₁ * g₁ * ν₇ - ν₇ * z))

/-- Definitional expansion of `d5P7BlowupEval`. -/
theorem d5P7BlowupEval_def (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ : K)
    (y : K → K) (z : K) :
    d5P7BlowupEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ y z =
      (ν₁ * ν₂ * ν₃ * ν₄ * ν₇ * (-κ₁ * κ₂ ^ 2 * g₁ + κ₁ * κ₂ * (ν₅ + ν₆) + ν₅ * ν₆ * f₁ * ν₇) /
          (κ₁ * κ₂ ^ 2 * (κ₁ + f₁ * g₁ * ν₇)) +
        (g₁ * ν₁ * ν₂ - (ν₁ + ν₂)) * z / q -
        f₁ * ν₇ * (κ₁ - ν₈ * z) / (q * ν₈ * (κ₁ + f₁ * g₁ * ν₇ - ν₇ * z))) * y z +
        ν₁ * ν₂ * ν₇ * (q * ν₃ - z) * (q * ν₄ - z) * (g₁ * y z - y (z / q)) /
          (q * (κ₁ * q + f₁ * g₁ * q * ν₇ - ν₇ * z)) -
        (κ₁ - ν₇ * z) * (κ₁ - ν₈ * z) * y (q * z) /
          (q * ν₈ * (κ₁ + f₁ * g₁ * ν₇ - ν₇ * z)) :=
  (rfl)

/-- Limit $q$-difference operator on `y` along the $P_7$ exceptional line `g₁ = 0`. -/
def d5P7YEval (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ : K) (y : K → K) (z : K) : K :=
  -((κ₁ - ν₈ * z) / (q * ν₈)) * y (q * z) -
    ν₁ * ν₂ * ν₇ * (z - q * ν₃) * (z - q * ν₄) / (q * (κ₁ * q - ν₇ * z)) * y (z / q) +
    (ν₁ * ν₂ * ν₃ * ν₄ * ν₇ * (ν₅ + ν₆) / (κ₂ * (κ₁ - ν₇ * z)) -
      κ₁ * (ν₁ + ν₂) * z / (q * (κ₁ - ν₇ * z)) -
      ν₁ * ν₂ * ν₃ * ν₄ * (ν₅ + ν₆) * ν₇ ^ 2 * z / (κ₁ * κ₂ * (κ₁ - ν₇ * z)) +
      f₁ * ν₇ * z / (q * (κ₁ - ν₇ * z)) -
      f₁ * ν₇ ^ 2 * z / (q * ν₈ * (κ₁ - ν₇ * z)) +
      (ν₁ + ν₂) * ν₇ * z ^ 2 / (q * (κ₁ - ν₇ * z))) * y z

/-- Definitional expansion of `d5P7YEval`. -/
theorem d5P7YEval_def (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ : K) (y : K → K) (z : K) :
    d5P7YEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ y z =
      -((κ₁ - ν₈ * z) / (q * ν₈)) * y (q * z) -
        ν₁ * ν₂ * ν₇ * (z - q * ν₃) * (z - q * ν₄) / (q * (κ₁ * q - ν₇ * z)) * y (z / q) +
        (ν₁ * ν₂ * ν₃ * ν₄ * ν₇ * (ν₅ + ν₆) / (κ₂ * (κ₁ - ν₇ * z)) -
          κ₁ * (ν₁ + ν₂) * z / (q * (κ₁ - ν₇ * z)) -
          ν₁ * ν₂ * ν₃ * ν₄ * (ν₅ + ν₆) * ν₇ ^ 2 * z / (κ₁ * κ₂ * (κ₁ - ν₇ * z)) +
          f₁ * ν₇ * z / (q * (κ₁ - ν₇ * z)) -
          f₁ * ν₇ ^ 2 * z / (q * ν₈ * (κ₁ - ν₇ * z)) +
          (ν₁ + ν₂) * ν₇ * z ^ 2 / (q * (κ₁ - ν₇ * z))) * y z :=
  (rfl)

/-- Accessory parameter `E` of the $q$-Heun equation obtained at $P_7$. -/
def d5P7E (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ : K) : K :=
  q * f₁ / (ν₁ * ν₂) * (1 - ν₇ / ν₈) - κ₁ * q / ν₇ * (1 / ν₁ + 1 / ν₂) -
    q ^ 2 * ν₃ * ν₄ * ν₇ * (ν₅ + ν₆) / (κ₁ * κ₂)

/-- Definitional expansion of `d5P7E`. -/
theorem d5P7E_def (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ : K) :
    d5P7E q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ =
      q * f₁ / (ν₁ * ν₂) * (1 - ν₇ / ν₈) - κ₁ * q / ν₇ * (1 / ν₁ + 1 / ν₂) -
        q ^ 2 * ν₃ * ν₄ * ν₇ * (ν₅ + ν₆) / (κ₁ * κ₂) :=
  (rfl)

/-- Substituting `(f, g) = (f₁ * g₁ + κ₁ / ν₇, g₁)` for `g₁ ≠ 0` under
`κ₁ ^ 2 * κ₂ ^ 2 = q * ν₁ * ⋯ * ν₈` cancels all `1 / g₁` singularities in `l1Eval` and gives
`d5P7BlowupEval`. -/
theorem d5_P7_blowup_eq {q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ z : K}
    (hq : q ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0) (hg₁ : g₁ ≠ 0)
    (hf : κ₁ + f₁ * g₁ * ν₇ ≠ 0) (hfz : κ₁ + f₁ * g₁ * ν₇ - ν₇ * z ≠ 0)
    (hfqz : κ₁ * q + f₁ * g₁ * q * ν₇ - ν₇ * z ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = q * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈)) (y : K → K) :
    l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ (f₁ * g₁ + κ₁ / ν₇) g₁ y z =
      d5P7BlowupEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ y z := by
  have hf' : f₁ * g₁ + κ₁ / ν₇ ≠ 0 :=
    ne_zero_of_mul_ne hν₇ (by convert hf using 1; field_simp; ring)
  have hfz' : f₁ * g₁ + κ₁ / ν₇ - z ≠ 0 :=
    ne_zero_of_mul_ne hν₇ (by convert hfz using 1; field_simp; ring)
  have hfqz' : q * (f₁ * g₁ + κ₁ / ν₇) - z ≠ 0 :=
    ne_zero_of_mul_ne hν₇ (by convert hfqz using 1; field_simp; ring)
  rw [l1Eval_def, l1CoeffMinus_def, l1CoeffPlus_def, l1CoeffZero_def, d5P7BlowupEval_def]
  have hc0 : z * (g₁ * ν₁ - 1) * (g₁ * ν₂ - 1) / (q * g₁) -
      ν₁ * ν₂ * ν₃ * ν₄ * (g₁ - ν₅ / κ₂) * (g₁ - ν₆ / κ₂) / ((f₁ * g₁ + κ₁ / ν₇) * g₁) +
      (z - κ₁ / ν₇) * (z - κ₁ / ν₈) / (q * (f₁ * g₁ + κ₁ / ν₇ - z)) * (1 / g₁) =
      ν₁ * ν₂ * ν₃ * ν₄ * ν₇ * (-κ₁ * κ₂ ^ 2 * g₁ + κ₁ * κ₂ * (ν₅ + ν₆) + ν₅ * ν₆ * f₁ * ν₇) /
          (κ₁ * κ₂ ^ 2 * (κ₁ + f₁ * g₁ * ν₇)) +
        (g₁ * ν₁ * ν₂ - (ν₁ + ν₂)) * z / q -
        f₁ * ν₇ * (κ₁ - ν₈ * z) / (q * ν₈ * (κ₁ + f₁ * g₁ * ν₇ - ν₇ * z)) := by
    have hk := kappa1_sq_eq hκ₂ hrel
    have h1 : z * (g₁ * ν₁ - 1) * (g₁ * ν₂ - 1) / (q * g₁) =
        z / (q * g₁) + (g₁ * ν₁ * ν₂ - (ν₁ + ν₂)) * z / q := by field_simp; ring
    have h2 : -(ν₁ * ν₂ * ν₃ * ν₄ * (g₁ - ν₅ / κ₂) * (g₁ - ν₆ / κ₂) /
          ((f₁ * g₁ + κ₁ / ν₇) * g₁)) =
        -(ν₁ * ν₂ * ν₃ * ν₄ * ν₇ * (g₁ ^ 2 * κ₂ ^ 2 - g₁ * κ₂ * (ν₅ + ν₆)) /
            (κ₂ ^ 2 * (κ₁ + f₁ * g₁ * ν₇) * g₁)) -
          κ₁ ^ 2 / (g₁ * q * ν₈ * (κ₁ + f₁ * g₁ * ν₇)) := by
      rw [hk]; field_simp; ring
    have h3 : (z - κ₁ / ν₇) * (z - κ₁ / ν₈) / (q * (f₁ * g₁ + κ₁ / ν₇ - z)) * (1 / g₁) =
        (κ₁ - ν₈ * z) / (g₁ * q * ν₈) -
          f₁ * ν₇ * (κ₁ - ν₈ * z) / (q * ν₈ * (κ₁ + f₁ * g₁ * ν₇ - ν₇ * z)) := by
      have hden1 : q * (f₁ * g₁ + κ₁ / ν₇ - z) ≠ 0 := mul_ne_zero hq hfz'
      have hden2 : g₁ * q * ν₈ ≠ 0 := mul_ne_zero (mul_ne_zero hg₁ hq) hν₈
      have hden3 : q * ν₈ * (κ₁ + f₁ * g₁ * ν₇ - ν₇ * z) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hq hν₈) hfz
      rw [div_mul_div_comm, mul_one, div_sub_div _ _ hden2 hden3,
        div_eq_div_iff (mul_ne_zero hden1 hg₁) (mul_ne_zero hden2 hden3)]
      field_simp; ring
    have h4 : z / (q * g₁) + (κ₁ - ν₈ * z) / (g₁ * q * ν₈) -
        κ₁ ^ 2 / (g₁ * q * ν₈ * (κ₁ + f₁ * g₁ * ν₇)) =
        ν₁ * ν₂ * ν₃ * ν₄ * ν₇ * (ν₅ * ν₆ * f₁ * ν₇) /
          (κ₁ * κ₂ ^ 2 * (κ₁ + f₁ * g₁ * ν₇)) := by
      have h4a : z / (q * g₁) + (κ₁ - ν₈ * z) / (g₁ * q * ν₈) = κ₁ / (g₁ * q * ν₈) := by
        field_simp; ring
      have h4b : κ₁ / (g₁ * q * ν₈) - κ₁ ^ 2 / (g₁ * q * ν₈ * (κ₁ + f₁ * g₁ * ν₇)) =
          κ₁ ^ 2 * f₁ * ν₇ / (κ₁ * q * ν₈ * (κ₁ + f₁ * g₁ * ν₇)) := by
        have hd1 : g₁ * q * ν₈ ≠ 0 := mul_ne_zero (mul_ne_zero hg₁ hq) hν₈
        have hd2 : g₁ * q * ν₈ * (κ₁ + f₁ * g₁ * ν₇) ≠ 0 := mul_ne_zero hd1 hf
        have hd3 : κ₁ * q * ν₈ * (κ₁ + f₁ * g₁ * ν₇) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero hκ₁ hq) hν₈) hf
        rw [div_sub_div _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]
        ring
      have h4c : κ₁ ^ 2 * f₁ * ν₇ / (κ₁ * q * ν₈ * (κ₁ + f₁ * g₁ * ν₇)) =
          ν₁ * ν₂ * ν₃ * ν₄ * ν₇ * (ν₅ * ν₆ * f₁ * ν₇) /
            (κ₁ * κ₂ ^ 2 * (κ₁ + f₁ * g₁ * ν₇)) := by
        rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hκ₁ hq) hν₈) hf)
          (mul_ne_zero (mul_ne_zero hκ₁ (pow_ne_zero 2 hκ₂)) hf)]
        linear_combination f₁ * ν₇ * κ₁ * (κ₁ + f₁ * g₁ * ν₇) * hrel
      rw [h4a, h4b, h4c]
    calc
      z * (g₁ * ν₁ - 1) * (g₁ * ν₂ - 1) / (q * g₁) -
          ν₁ * ν₂ * ν₃ * ν₄ * (g₁ - ν₅ / κ₂) * (g₁ - ν₆ / κ₂) / ((f₁ * g₁ + κ₁ / ν₇) * g₁) +
          (z - κ₁ / ν₇) * (z - κ₁ / ν₈) / (q * (f₁ * g₁ + κ₁ / ν₇ - z)) * (1 / g₁)
          = (z / (q * g₁) + (κ₁ - ν₈ * z) / (g₁ * q * ν₈) -
              κ₁ ^ 2 / (g₁ * q * ν₈ * (κ₁ + f₁ * g₁ * ν₇))) -
            ν₁ * ν₂ * ν₃ * ν₄ * ν₇ * (g₁ ^ 2 * κ₂ ^ 2 - g₁ * κ₂ * (ν₅ + ν₆)) /
              (κ₂ ^ 2 * (κ₁ + f₁ * g₁ * ν₇) * g₁) +
            (g₁ * ν₁ * ν₂ - (ν₁ + ν₂)) * z / q -
            f₁ * ν₇ * (κ₁ - ν₈ * z) / (q * ν₈ * (κ₁ + f₁ * g₁ * ν₇ - ν₇ * z)) := by
        rw [h1, sub_eq_add_neg, h2, h3]; ring
      _ = ν₁ * ν₂ * ν₃ * ν₄ * ν₇ * (ν₅ * ν₆ * f₁ * ν₇) / (κ₁ * κ₂ ^ 2 * (κ₁ + f₁ * g₁ * ν₇)) -
            ν₁ * ν₂ * ν₃ * ν₄ * ν₇ * (g₁ ^ 2 * κ₂ ^ 2 - g₁ * κ₂ * (ν₅ + ν₆)) /
              (κ₂ ^ 2 * (κ₁ + f₁ * g₁ * ν₇) * g₁) +
            (g₁ * ν₁ * ν₂ - (ν₁ + ν₂)) * z / q -
            f₁ * ν₇ * (κ₁ - ν₈ * z) / (q * ν₈ * (κ₁ + f₁ * g₁ * ν₇ - ν₇ * z)) := by
        rw [h4]
      _ = _ := by field_simp; ring
  have hshift : -(ν₁ * ν₂ * (z - q * ν₃) * (z - q * ν₄) / (q * (q * (f₁ * g₁ + κ₁ / ν₇) - z))) *
        y (z / q) +
      ν₁ * ν₂ * (z - q * ν₃) * (z - q * ν₄) / (q * (q * (f₁ * g₁ + κ₁ / ν₇) - z)) * g₁ * y z -
      (z - κ₁ / ν₇) * (z - κ₁ / ν₈) / (q * (f₁ * g₁ + κ₁ / ν₇ - z)) * y (q * z) =
      ν₁ * ν₂ * ν₇ * (q * ν₃ - z) * (q * ν₄ - z) * (g₁ * y z - y (z / q)) /
          (q * (κ₁ * q + f₁ * g₁ * q * ν₇ - ν₇ * z)) -
        (κ₁ - ν₇ * z) * (κ₁ - ν₈ * z) * y (q * z) /
          (q * ν₈ * (κ₁ + f₁ * g₁ * ν₇ - ν₇ * z)) := by
    field_simp; ring
  linear_combination y z * hc0 + hshift

/-- Evaluating `d5P7BlowupEval` on the exceptional line `g₁ = 0` gives `d5P7YEval`. -/
theorem d5_P7_blowup_at_zero {q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ z : K}
    (hq : q ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hden : κ₁ - ν₇ * z ≠ 0) (hdenq : κ₁ * q - ν₇ * z ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = q * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈)) (y : K → K) :
    d5P7BlowupEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ 0 y z =
      d5P7YEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ y z := by
  rw [d5P7BlowupEval_def, d5P7YEval_def]
  simp only [mul_zero, zero_mul, add_zero, zero_sub]
  have hc0 : (ν₁ * ν₂ * ν₃ * ν₄ * ν₇ * (κ₁ * κ₂ * (ν₅ + ν₆) + ν₅ * ν₆ * f₁ * ν₇) /
        (κ₁ * κ₂ ^ 2 * κ₁) + -(ν₁ + ν₂) * z / q -
        f₁ * ν₇ * (κ₁ - ν₈ * z) / (q * ν₈ * (κ₁ - ν₇ * z))) =
      ν₁ * ν₂ * ν₃ * ν₄ * ν₇ * (ν₅ + ν₆) / (κ₂ * (κ₁ - ν₇ * z)) -
        κ₁ * (ν₁ + ν₂) * z / (q * (κ₁ - ν₇ * z)) -
        ν₁ * ν₂ * ν₃ * ν₄ * (ν₅ + ν₆) * ν₇ ^ 2 * z / (κ₁ * κ₂ * (κ₁ - ν₇ * z)) +
        f₁ * ν₇ * z / (q * (κ₁ - ν₇ * z)) -
        f₁ * ν₇ ^ 2 * z / (q * ν₈ * (κ₁ - ν₇ * z)) +
        (ν₁ + ν₂) * ν₇ * z ^ 2 / (q * (κ₁ - ν₇ * z)) := by
    have hsplit : ν₁ * ν₂ * ν₃ * ν₄ * ν₇ * (κ₁ * κ₂ * (ν₅ + ν₆) + ν₅ * ν₆ * f₁ * ν₇) /
        (κ₁ * κ₂ ^ 2 * κ₁) =
        ν₁ * ν₂ * ν₃ * ν₄ * ν₇ * (ν₅ + ν₆) / (κ₁ * κ₂) + f₁ * ν₇ / (q * ν₈) := by
      rw [div_add_div _ _ (mul_ne_zero hκ₁ hκ₂) (mul_ne_zero hq hν₈),
        div_eq_div_iff (mul_ne_zero (mul_ne_zero hκ₁ (pow_ne_zero 2 hκ₂)) hκ₁)
          (mul_ne_zero (mul_ne_zero hκ₁ hκ₂) (mul_ne_zero hq hν₈))]
      linear_combination -(f₁ * ν₇ * κ₁ * κ₂) * hrel
    rw [hsplit]; field_simp; ring
  have hm : ν₁ * ν₂ * ν₇ * (q * ν₃ - z) * (q * ν₄ - z) * -y (z / q) / (q * (κ₁ * q - ν₇ * z)) =
      -(ν₁ * ν₂ * ν₇ * (z - q * ν₃) * (z - q * ν₄) / (q * (κ₁ * q - ν₇ * z)) * y (z / q)) := by
    have _ := hdenq
    ring
  have hp : -((κ₁ - ν₇ * z) * (κ₁ - ν₈ * z) * y (q * z) / (q * ν₈ * (κ₁ - ν₇ * z))) =
      -((κ₁ - ν₈ * z) / (q * ν₈)) * y (q * z) := by
    field_simp
  linear_combination y z * hc0 + hm + hp

/-- Square-root consistency at $P_7$: `prodHalf ^ 2 = l₁ * l₂ * l₃ * l₄ * h₁ * h₂`. -/
theorem d5_P7_prodHalf_sq {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ h₃Half prodHalf : K}
    (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0)
    (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₃ : h₃Half ^ 2 = ν₆ / ν₅)
    (hprod : prodHalf * h₃Half = qHalf ^ 4 * ν₃ * ν₄ * ν₆ / κ₂) :
    prodHalf ^ 2 =
      (κ₁ / (qHalf * ν₇)) * (qHalf * κ₁ / ν₈) * (qHalf ^ 2 / ν₁) * (qHalf ^ 2 / ν₂) *
        (qHalf * ν₃) * (qHalf * ν₄) := by
  refine sq_eq_of_mul_eq hν₆ hν₅ hh₃ hprod ?_
  have hrhs : (κ₁ / (qHalf * ν₇)) * (qHalf * κ₁ / ν₈) * (qHalf ^ 2 / ν₁) * (qHalf ^ 2 / ν₂) *
      (qHalf * ν₃) * (qHalf * ν₄) =
      qHalf ^ 6 * κ₁ ^ 2 * ν₃ * ν₄ / (ν₁ * ν₂ * ν₇ * ν₈) := by
    by_cases hq : qHalf = 0 <;> [simp [hq]; field_simp]
  rw [hrhs, kappa1_sq_eq hκ₂ hrel]
  field_simp

/-- Gauge transformation `y t = (ν₇ * t - κ₁) * u t` (`u(z) = y(z) / (ν₇ z - κ₁)`) reduces
`d5P7YEval` to `qHeunD5Eval`. -/
theorem d5_P7_eq_qHeun {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ h₃Half prodHalf z : K}
    (hqHalf : qHalf ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0)
    (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hden : κ₁ - ν₇ * z ≠ 0) (hdenq : κ₁ * qHalf ^ 2 - ν₇ * z ≠ 0)
    (hh₃ : h₃Half ^ 2 = ν₆ / ν₅)
    (hprod : prodHalf * h₃Half = qHalf ^ 4 * ν₃ * ν₄ * ν₆ / κ₂) (u : K → K) :
    qHalf ^ 4 / (ν₁ * ν₂ * ν₇) *
        d5P7YEval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ (fun t ↦ (ν₇ * t - κ₁) * u t) z =
      qHeunD5Eval qHalf (qHalf * ν₃) (qHalf * ν₄) h₃Half
        (κ₁ / (qHalf * ν₇)) (qHalf * κ₁ / ν₈) (qHalf ^ 2 / ν₁) (qHalf ^ 2 / ν₂)
        (d5P7E (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁) prodHalf u z := by
  rw [d5P7YEval_def, qHeunD5Eval_def, d5P7E_def, prodHalf_mul_sum hν₆ hν₅ hh₃ hprod]
  have hm : qHalf ^ 4 / (ν₁ * ν₂ * ν₇) *
      (-(ν₁ * ν₂ * ν₇ * (z - qHalf ^ 2 * ν₃) * (z - qHalf ^ 2 * ν₄) /
        (qHalf ^ 2 * (κ₁ * qHalf ^ 2 - ν₇ * z)) * (ν₇ * (z / qHalf ^ 2) - κ₁))) =
      (z - qHalf * ν₃ * qHalf) * (z - qHalf * ν₄ * qHalf) := by
    have h1 : (ν₇ * (z / qHalf ^ 2) - κ₁) / (qHalf ^ 2 * (κ₁ * qHalf ^ 2 - ν₇ * z)) =
        (-1 : K) / qHalf ^ 4 := by
      rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hqHalf) hdenq) (pow_ne_zero 4 hqHalf)]
      field_simp; ring
    have h2 : qHalf ^ 4 / (ν₁ * ν₂ * ν₇) *
        (-(ν₁ * ν₂ * ν₇ * (z - qHalf ^ 2 * ν₃) * (z - qHalf ^ 2 * ν₄) /
          (qHalf ^ 2 * (κ₁ * qHalf ^ 2 - ν₇ * z)) * (ν₇ * (z / qHalf ^ 2) - κ₁))) =
        -(qHalf ^ 4 * (z - qHalf ^ 2 * ν₃) * (z - qHalf ^ 2 * ν₄)) *
          ((ν₇ * (z / qHalf ^ 2) - κ₁) / (qHalf ^ 2 * (κ₁ * qHalf ^ 2 - ν₇ * z))) := by
      field_simp
    rw [h2, h1, ← mul_div_assoc, mul_comm _ (-1), mul_assoc, div_eq_iff (pow_ne_zero 4 hqHalf)]
    ring
  have hp : qHalf ^ 4 / (ν₁ * ν₂ * ν₇) *
      (-((κ₁ - ν₈ * z) / (qHalf ^ 2 * ν₈)) * (ν₇ * (qHalf ^ 2 * z) - κ₁)) =
      qHalf ^ 2 / ν₁ * (qHalf ^ 2 / ν₂) * (z - κ₁ / (qHalf * ν₇) * qHalf⁻¹) *
        (z - qHalf * κ₁ / ν₈ * qHalf⁻¹) := by
    field_simp; ring
  have h0 : qHalf ^ 4 / (ν₁ * ν₂ * ν₇) *
      ((ν₁ * ν₂ * ν₃ * ν₄ * ν₇ * (ν₅ + ν₆) / (κ₂ * (κ₁ - ν₇ * z)) -
        κ₁ * (ν₁ + ν₂) * z / (qHalf ^ 2 * (κ₁ - ν₇ * z)) -
        ν₁ * ν₂ * ν₃ * ν₄ * (ν₅ + ν₆) * ν₇ ^ 2 * z / (κ₁ * κ₂ * (κ₁ - ν₇ * z)) +
        f₁ * ν₇ * z / (qHalf ^ 2 * (κ₁ - ν₇ * z)) -
        f₁ * ν₇ ^ 2 * z / (qHalf ^ 2 * ν₈ * (κ₁ - ν₇ * z)) +
        (ν₁ + ν₂) * ν₇ * z ^ 2 / (qHalf ^ 2 * (κ₁ - ν₇ * z))) * (ν₇ * z - κ₁)) =
      -((qHalf ^ 2 / ν₁ + qHalf ^ 2 / ν₂) * z ^ 2 +
        (qHalf ^ 2 * f₁ / (ν₁ * ν₂) * (1 - ν₇ / ν₈) - κ₁ * qHalf ^ 2 / ν₇ * (1 / ν₁ + 1 / ν₂) -
          (qHalf ^ 2) ^ 2 * ν₃ * ν₄ * ν₇ * (ν₅ + ν₆) / (κ₁ * κ₂)) * z +
        (qHalf ^ 4 * ν₃ * ν₄ * ν₆ / κ₂ + qHalf ^ 4 * ν₃ * ν₄ * ν₆ / κ₂ * ν₅ / ν₆)) := by
    field_simp; ring
  linear_combination u (z / qHalf ^ 2) * hm + u z * h0 + u (qHalf ^ 2 * z) * hp

/-- Blow-up and $q$-Heun reduction at $P_8 = (\kappa_1 / \nu_8, 0)$ via `ν₇ ↔ ν₈` symmetry. -/
theorem d5_P8_eq_qHeun {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ h₃Half prodHalf z : K}
    (hqHalf : qHalf ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0)
    (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hden : κ₁ - ν₈ * z ≠ 0) (hdenq : κ₁ * qHalf ^ 2 - ν₈ * z ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₃ : h₃Half ^ 2 = ν₆ / ν₅)
    (hprod : prodHalf * h₃Half = qHalf ^ 4 * ν₃ * ν₄ * ν₆ / κ₂) (u : K → K) :
    (∀ (g₁ : K) (y : K → K), g₁ ≠ 0 → κ₁ + f₁ * g₁ * ν₈ ≠ 0 →
      κ₁ + f₁ * g₁ * ν₈ - ν₈ * z ≠ 0 →
      κ₁ * qHalf ^ 2 + f₁ * g₁ * qHalf ^ 2 * ν₈ - ν₈ * z ≠ 0 →
      l1Eval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ (f₁ * g₁ + κ₁ / ν₈) g₁ y z =
        d5P7BlowupEval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₈ ν₇ f₁ g₁ y z) ∧
    qHalf ^ 4 / (ν₁ * ν₂ * ν₈) *
        d5P7BlowupEval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₈ ν₇ f₁ 0
          (fun t ↦ (ν₈ * t - κ₁) * u t) z =
      qHeunD5Eval qHalf (qHalf * ν₃) (qHalf * ν₄) h₃Half
        (κ₁ / (qHalf * ν₈)) (qHalf * κ₁ / ν₇) (qHalf ^ 2 / ν₁) (qHalf ^ 2 / ν₂)
        (d5P7E (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₈ ν₇ f₁) prodHalf u z := by
  have hrel' : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₈ * ν₇) := by
    linear_combination hrel
  refine ⟨fun g₁ y hg₁ hf hfz hfqz ↦ ?_, ?_⟩
  · rw [l1Eval_swap_nu7_nu8]
    exact d5_P7_blowup_eq (pow_ne_zero 2 hqHalf) hκ₁ hκ₂ hν₈ hν₇ hg₁ hf hfz hfqz hrel' y
  · rw [d5_P7_blowup_at_zero (pow_ne_zero 2 hqHalf) hκ₁ hκ₂ hν₇ hden hdenq hrel']
    exact d5_P7_eq_qHeun hqHalf hκ₁ hκ₂ hν₁ hν₂ hν₅ hν₆ hν₈ hν₇ hden hdenq hh₃ hprod u

end BlowupP7P8

section BlowupP1P2

variable {K : Type*} [Field K]

/-- Rescaled blown-up Lax operator `-q ^ 2 / (ν₁ * ν₂ * f₁) * L₁` in the chart
`(f, g) = (1 / f₁, f₁ * g₁ + 1 / ν₁)` near $P_1 = (\infty, 1 / \nu_1)$. -/
def d5P1BlowupEval (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ : K) (y : K → K) (z : K) : K :=
  q * (z - q * ν₃) * (z - q * ν₄) / (q - f₁ * z) * y (z / q) +
    q * (z - κ₁ / ν₇) * (z - κ₁ / ν₈) / (ν₁ * ν₂ * (1 - f₁ * z)) * y (q * z) +
    (-q * z * g₁ * ((f₁ * g₁ + 1 / ν₁) * ν₂ - 1) / (ν₂ * (f₁ * g₁ + 1 / ν₁)) +
      q ^ 2 * ν₃ * ν₄ * (f₁ * g₁ + 1 / ν₁ - ν₅ / κ₂) * (f₁ * g₁ + 1 / ν₁ - ν₆ / κ₂) /
        (f₁ * g₁ + 1 / ν₁) -
      q * (z - q * ν₃) * (z - q * ν₄) * (f₁ * g₁ + 1 / ν₁) / (q - f₁ * z) -
      q * (z - κ₁ / ν₇) * (z - κ₁ / ν₈) /
        (ν₁ * ν₂ * (1 - f₁ * z) * (f₁ * g₁ + 1 / ν₁))) * y z

/-- Definitional expansion of `d5P1BlowupEval`. -/
theorem d5P1BlowupEval_def (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ : K)
    (y : K → K) (z : K) :
    d5P1BlowupEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ y z =
      q * (z - q * ν₃) * (z - q * ν₄) / (q - f₁ * z) * y (z / q) +
        q * (z - κ₁ / ν₇) * (z - κ₁ / ν₈) / (ν₁ * ν₂ * (1 - f₁ * z)) * y (q * z) +
        (-q * z * g₁ * ((f₁ * g₁ + 1 / ν₁) * ν₂ - 1) / (ν₂ * (f₁ * g₁ + 1 / ν₁)) +
          q ^ 2 * ν₃ * ν₄ * (f₁ * g₁ + 1 / ν₁ - ν₅ / κ₂) * (f₁ * g₁ + 1 / ν₁ - ν₆ / κ₂) /
            (f₁ * g₁ + 1 / ν₁) -
          q * (z - q * ν₃) * (z - q * ν₄) * (f₁ * g₁ + 1 / ν₁) / (q - f₁ * z) -
          q * (z - κ₁ / ν₇) * (z - κ₁ / ν₈) /
            (ν₁ * ν₂ * (1 - f₁ * z) * (f₁ * g₁ + 1 / ν₁))) * y z :=
  (rfl)

/-- Limit $q$-difference operator on `y` along the $P_1$ exceptional line `f₁ = 0`. -/
def d5P1YEval (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g₁ : K) (y : K → K) (z : K) : K :=
  (z - q * ν₃) * (z - q * ν₄) * y (z / q) +
    q / (ν₁ * ν₂) * (z - κ₁ / ν₇) * (z - κ₁ / ν₈) * y (q * z) +
    (-q * z * g₁ * (ν₂ - ν₁) / ν₂ +
      q ^ 2 * ν₁ * ν₃ * ν₄ * (1 / ν₁ - ν₅ / κ₂) * (1 / ν₁ - ν₆ / κ₂) -
      (z - q * ν₃) * (z - q * ν₄) / ν₁ -
      q * ν₁ * (z - κ₁ / ν₇) * (z - κ₁ / ν₈) / (ν₁ * ν₂)) * y z

/-- Definitional expansion of `d5P1YEval`. -/
theorem d5P1YEval_def (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g₁ : K) (y : K → K) (z : K) :
    d5P1YEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g₁ y z =
      (z - q * ν₃) * (z - q * ν₄) * y (z / q) +
        q / (ν₁ * ν₂) * (z - κ₁ / ν₇) * (z - κ₁ / ν₈) * y (q * z) +
        (-q * z * g₁ * (ν₂ - ν₁) / ν₂ +
          q ^ 2 * ν₁ * ν₃ * ν₄ * (1 / ν₁ - ν₅ / κ₂) * (1 / ν₁ - ν₆ / κ₂) -
          (z - q * ν₃) * (z - q * ν₄) / ν₁ -
          q * ν₁ * (z - κ₁ / ν₇) * (z - κ₁ / ν₈) / (ν₁ * ν₂)) * y z :=
  (rfl)

/-- Accessory parameter `E` of the $q$-Heun equation obtained at $P_1$. -/
def d5P1E (q κ₁ ν₁ ν₂ ν₃ ν₄ ν₇ ν₈ g₁ : K) : K :=
  g₁ * q * (1 - ν₁ / ν₂) - q / ν₁ * (ν₃ + ν₄) - κ₁ * q / ν₂ * (1 / ν₇ + 1 / ν₈)

/-- Definitional expansion of `d5P1E`. -/
theorem d5P1E_def (q κ₁ ν₁ ν₂ ν₃ ν₄ ν₇ ν₈ g₁ : K) :
    d5P1E q κ₁ ν₁ ν₂ ν₃ ν₄ ν₇ ν₈ g₁ =
      g₁ * q * (1 - ν₁ / ν₂) - q / ν₁ * (ν₃ + ν₄) - κ₁ * q / ν₂ * (1 / ν₇ + 1 / ν₈) :=
  (rfl)

/-- Rescaling `l1Eval` by `-q ^ 2 / (ν₁ * ν₂ * f₁)` in the $P_1$ blow-up chart `(1 / f₁, f₁ * g₁ +
1 / ν₁)` for `f₁ ≠ 0` cancels all singularities in `f₁` and equals `d5P1BlowupEval`. -/
theorem d5_P1_blowup_eq {q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ z : K}
    (hq : q ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hf₁ : f₁ ≠ 0) (hg : f₁ * g₁ + 1 / ν₁ ≠ 0) (hfz : 1 - f₁ * z ≠ 0) (hfqz : q - f₁ * z ≠ 0)
    (y : K → K) :
    -(q ^ 2 / (ν₁ * ν₂ * f₁)) *
        l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ (1 / f₁) (f₁ * g₁ + 1 / ν₁) y z =
      d5P1BlowupEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ y z := by
  have hg' : f₁ * g₁ * ν₁ + 1 ≠ 0 := by
    intro h0; apply hg; field_simp; linear_combination h0
  have _ := hκ₂
  have hfz' : 1 / f₁ - z ≠ 0 :=
    ne_zero_of_mul_ne hf₁ (by convert hfz using 1; field_simp)
  have hfqz' : q * (1 / f₁) - z ≠ 0 :=
    ne_zero_of_mul_ne hf₁ (by convert hfqz using 1; field_simp)
  rw [l1Eval_def, l1CoeffMinus_def, l1CoeffPlus_def, l1CoeffZero_def, d5P1BlowupEval_def]
  field_simp
  ring

/-- Evaluating `d5P1BlowupEval` on the exceptional line `f₁ = 0` yields `d5P1YEval`. -/
theorem d5_P1_blowup_at_zero {q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g₁ z : K}
    (hq : q ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (y : K → K) :
    d5P1BlowupEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ 0 g₁ y z =
      d5P1YEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g₁ y z := by
  rw [d5P1BlowupEval_def, d5P1YEval_def]
  simp only [zero_mul, zero_add, sub_zero]
  field_simp

/-- Square-root consistency at $P_1$: `prodHalf ^ 2 = l₁ * l₂ * l₃ * l₄ * h₁ * h₂`. -/
theorem d5_P1_prodHalf_sq {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ h₃Half prodHalf : K}
    (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0)
    (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₃ : h₃Half ^ 2 = ν₆ / ν₅)
    (hprod : prodHalf * h₃Half = qHalf ^ 4 * ν₃ * ν₄ * ν₆ / κ₂) :
    prodHalf ^ 2 =
      (qHalf * κ₁ / ν₇) * (qHalf * κ₁ / ν₈) * (1 / ν₁) * (qHalf ^ 2 / ν₂) *
        (qHalf * ν₃) * (qHalf * ν₄) := by
  refine sq_eq_of_mul_eq hν₆ hν₅ hh₃ hprod ?_
  have hrhs : (qHalf * κ₁ / ν₇) * (qHalf * κ₁ / ν₈) * (1 / ν₁) * (qHalf ^ 2 / ν₂) *
      (qHalf * ν₃) * (qHalf * ν₄) =
      qHalf ^ 6 * κ₁ ^ 2 * ν₃ * ν₄ / (ν₁ * ν₂ * ν₇ * ν₈) := by ring
  rw [hrhs, kappa1_sq_eq hκ₂ hrel]
  field_simp

/-- Under `κ₁ ^ 2 * κ₂ ^ 2 = q * ν₁ * ⋯ * ν₈`, `d5P1YEval` equals `qHeunD5Eval`. -/
theorem d5_P1_eq_qHeun {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g₁ h₃Half prodHalf z : K}
    (hqHalf : qHalf ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (hν₅ : ν₅ ≠ 0)
    (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₃ : h₃Half ^ 2 = ν₆ / ν₅)
    (hprod : prodHalf * h₃Half = qHalf ^ 4 * ν₃ * ν₄ * ν₆ / κ₂) (y : K → K) :
    d5P1YEval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g₁ y z =
      qHeunD5Eval qHalf (qHalf * ν₃) (qHalf * ν₄) h₃Half
        (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈) (1 / ν₁) (qHalf ^ 2 / ν₂)
        (d5P1E (qHalf ^ 2) κ₁ ν₁ ν₂ ν₃ ν₄ ν₇ ν₈ g₁) prodHalf y z := by
  rw [d5P1YEval_def, qHeunD5Eval_def, d5P1E_def, prodHalf_mul_sum hν₆ hν₅ hh₃ hprod]
  have hc0 : -(qHalf ^ 2 * z * g₁ * (ν₂ - ν₁) / ν₂) +
      (qHalf ^ 2) ^ 2 * ν₁ * ν₃ * ν₄ * (1 / ν₁ - ν₅ / κ₂) * (1 / ν₁ - ν₆ / κ₂) -
      (z - qHalf ^ 2 * ν₃) * (z - qHalf ^ 2 * ν₄) / ν₁ -
      qHalf ^ 2 * ν₁ * (z - κ₁ / ν₇) * (z - κ₁ / ν₈) / (ν₁ * ν₂) =
      -((1 / ν₁ + qHalf ^ 2 / ν₂) * z ^ 2 +
        (g₁ * qHalf ^ 2 * (1 - ν₁ / ν₂) - qHalf ^ 2 / ν₁ * (ν₃ + ν₄) -
          κ₁ * qHalf ^ 2 / ν₂ * (1 / ν₇ + 1 / ν₈)) * z +
        (qHalf ^ 4 * ν₃ * ν₄ * ν₆ / κ₂ + qHalf ^ 4 * ν₃ * ν₄ * ν₆ / κ₂ * ν₅ / ν₆)) := by
    have hconst : (qHalf ^ 2) ^ 2 * ν₁ * ν₃ * ν₄ * (1 / ν₁ - ν₅ / κ₂) * (1 / ν₁ - ν₆ / κ₂) =
        qHalf ^ 4 * ν₃ * ν₄ / ν₁ -
          (qHalf ^ 4 * ν₃ * ν₄ * ν₆ / κ₂ + qHalf ^ 4 * ν₃ * ν₄ * ν₆ / κ₂ * ν₅ / ν₆) +
          qHalf ^ 4 * ν₁ * ν₃ * ν₄ * ν₅ * ν₆ / κ₂ ^ 2 := by
      field_simp; ring
    have hkappa : qHalf ^ 2 * ν₁ * (z - κ₁ / ν₇) * (z - κ₁ / ν₈) / (ν₁ * ν₂) =
        qHalf ^ 2 / ν₂ * z ^ 2 - κ₁ * qHalf ^ 2 / ν₂ * (1 / ν₇ + 1 / ν₈) * z +
          qHalf ^ 4 * ν₁ * ν₃ * ν₄ * ν₅ * ν₆ / κ₂ ^ 2 := by
      have hterm : qHalf ^ 2 * ν₁ * (κ₁ / ν₇) * (κ₁ / ν₈) / (ν₁ * ν₂) =
          qHalf ^ 4 * ν₁ * ν₃ * ν₄ * ν₅ * ν₆ / κ₂ ^ 2 := by
        rw [show qHalf ^ 2 * ν₁ * (κ₁ / ν₇) * (κ₁ / ν₈) / (ν₁ * ν₂) =
            qHalf ^ 2 * κ₁ ^ 2 / (ν₂ * ν₇ * ν₈) by field_simp, kappa1_sq_eq hκ₂ hrel]
        field_simp
      rw [← hterm]
      field_simp
      ring
    rw [hconst, hkappa]
    field_simp
    ring
  have hm : (z - qHalf ^ 2 * ν₃) * (z - qHalf ^ 2 * ν₄) =
      (z - qHalf * ν₃ * qHalf) * (z - qHalf * ν₄ * qHalf) := by ring
  have hp : qHalf ^ 2 / (ν₁ * ν₂) * (z - κ₁ / ν₇) * (z - κ₁ / ν₈) =
      1 / ν₁ * (qHalf ^ 2 / ν₂) * (z - qHalf * κ₁ / ν₇ * qHalf⁻¹) *
        (z - qHalf * κ₁ / ν₈ * qHalf⁻¹) := by
    field_simp
  linear_combination y (z / qHalf ^ 2) * hm + y z * hc0 + y (qHalf ^ 2 * z) * hp

/-- Blow-up and $q$-Heun reduction at $P_2 = (\infty, 1 / \nu_2)$ via `ν₁ ↔ ν₂` symmetry. -/
theorem d5_P2_eq_qHeun {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g₁ h₃Half prodHalf z : K}
    (hqHalf : qHalf ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (hν₅ : ν₅ ≠ 0)
    (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₃ : h₃Half ^ 2 = ν₆ / ν₅)
    (hprod : prodHalf * h₃Half = qHalf ^ 4 * ν₃ * ν₄ * ν₆ / κ₂) (y : K → K) :
    (∀ f₁ : K, f₁ ≠ 0 → f₁ * g₁ + 1 / ν₂ ≠ 0 → 1 - f₁ * z ≠ 0 → qHalf ^ 2 - f₁ * z ≠ 0 →
      -((qHalf ^ 2) ^ 2 / (ν₂ * ν₁ * f₁)) *
          l1Eval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ (1 / f₁) (f₁ * g₁ + 1 / ν₂) y z =
        d5P1BlowupEval (qHalf ^ 2) κ₁ κ₂ ν₂ ν₁ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ y z) ∧
    d5P1BlowupEval (qHalf ^ 2) κ₁ κ₂ ν₂ ν₁ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ 0 g₁ y z =
      qHeunD5Eval qHalf (qHalf * ν₃) (qHalf * ν₄) h₃Half
        (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈) (1 / ν₂) (qHalf ^ 2 / ν₁)
        (d5P1E (qHalf ^ 2) κ₁ ν₂ ν₁ ν₃ ν₄ ν₇ ν₈ g₁) prodHalf y z := by
  have hrel' : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₂ * ν₁ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈) := by
    linear_combination hrel
  refine ⟨fun f₁ hf₁ hg hfz hfqz ↦ ?_, ?_⟩
  · rw [l1Eval_swap_nu1_nu2]
    exact d5_P1_blowup_eq (pow_ne_zero 2 hqHalf) hκ₂ hν₂ hν₁ hν₇ hν₈ hf₁ hg hfz hfqz y
  · rw [d5_P1_blowup_at_zero (pow_ne_zero 2 hqHalf) hν₂ hν₁]
    exact d5_P1_eq_qHeun hqHalf hκ₂ hν₂ hν₁ hν₅ hν₆ hν₇ hν₈ hrel' hh₃ hprod y

end BlowupP1P2

section BlowupP3P4

variable {K : Type*} [Field K]

/-- Nonsingular blown-up Lax operator $L_1$ in the chart `(f, g) = (f₁ * g₁ + ν₃, 1 / g₁)` near
$P_3 = (\nu_3, \infty)$. -/
def d5P3BlowupEval (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ : K) (y : K → K) (z : K) : K :=
  -(ν₁ * ν₂ * (z - q * ν₃) * (z - q * ν₄) / (q * (q * (f₁ * g₁ + ν₃) - z))) * y (z / q) -
    (z - κ₁ / ν₇) * (z - κ₁ / ν₈) / (q * (f₁ * g₁ + ν₃ - z)) * y (q * z) +
    (ν₁ * ν₂ * f₁ * z * (ν₃ - ν₄ + f₁ * g₁) / ((f₁ * g₁ + ν₃) * (q * (f₁ * g₁ + ν₃) - z)) +
      z * (g₁ - ν₁ - ν₂) / q +
      ν₁ * ν₂ * ν₃ * ν₄ * (κ₂ * (ν₅ + ν₆) - g₁ * ν₅ * ν₆) / ((f₁ * g₁ + ν₃) * κ₂ ^ 2) +
      (z - κ₁ / ν₇) * (z - κ₁ / ν₈) * g₁ / (q * (f₁ * g₁ + ν₃ - z))) * y z

/-- Definitional expansion of `d5P3BlowupEval`. -/
theorem d5P3BlowupEval_def (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ : K)
    (y : K → K) (z : K) :
    d5P3BlowupEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ y z =
      -(ν₁ * ν₂ * (z - q * ν₃) * (z - q * ν₄) / (q * (q * (f₁ * g₁ + ν₃) - z))) * y (z / q) -
        (z - κ₁ / ν₇) * (z - κ₁ / ν₈) / (q * (f₁ * g₁ + ν₃ - z)) * y (q * z) +
        (ν₁ * ν₂ * f₁ * z * (ν₃ - ν₄ + f₁ * g₁) / ((f₁ * g₁ + ν₃) * (q * (f₁ * g₁ + ν₃) - z)) +
          z * (g₁ - ν₁ - ν₂) / q +
          ν₁ * ν₂ * ν₃ * ν₄ * (κ₂ * (ν₅ + ν₆) - g₁ * ν₅ * ν₆) / ((f₁ * g₁ + ν₃) * κ₂ ^ 2) +
          (z - κ₁ / ν₇) * (z - κ₁ / ν₈) * g₁ / (q * (f₁ * g₁ + ν₃ - z))) * y z :=
  (rfl)

/-- Limit $q$-difference operator on `y` along the $P_3$ exceptional line `g₁ = 0`. -/
def d5P3YEval (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ : K) (y : K → K) (z : K) : K :=
  -((κ₁ - ν₇ * z) * (κ₁ - ν₈ * z) / (q * ν₇ * ν₈ * (ν₃ - z))) * y (q * z) -
    ν₁ * ν₂ * (q * ν₄ - z) / q * y (z / q) +
    1 / (κ₂ * q * (q * ν₃ - z)) *
      (q ^ 2 * ν₁ * ν₂ * ν₃ * ν₄ * (ν₅ + ν₆) +
        (q * f₁ * κ₂ * ν₁ * ν₂ * (1 - ν₄ / ν₃) - q * κ₂ * ν₃ * (ν₁ + ν₂) -
          q * ν₁ * ν₂ * ν₄ * (ν₅ + ν₆)) * z +
        κ₂ * (ν₁ + ν₂) * z ^ 2) * y z

/-- Definitional expansion of `d5P3YEval`. -/
theorem d5P3YEval_def (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ : K) (y : K → K) (z : K) :
    d5P3YEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ y z =
      -((κ₁ - ν₇ * z) * (κ₁ - ν₈ * z) / (q * ν₇ * ν₈ * (ν₃ - z))) * y (q * z) -
        ν₁ * ν₂ * (q * ν₄ - z) / q * y (z / q) +
        1 / (κ₂ * q * (q * ν₃ - z)) *
          (q ^ 2 * ν₁ * ν₂ * ν₃ * ν₄ * (ν₅ + ν₆) +
            (q * f₁ * κ₂ * ν₁ * ν₂ * (1 - ν₄ / ν₃) - q * κ₂ * ν₃ * (ν₁ + ν₂) -
              q * ν₁ * ν₂ * ν₄ * (ν₅ + ν₆)) * z +
            κ₂ * (ν₁ + ν₂) * z ^ 2) * y z :=
  (rfl)

/-- Accessory parameter `E` of the $q$-Heun equation obtained at $P_3$. -/
def d5P3E (q κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ f₁ : K) : K :=
  q ^ 2 * (f₁ * (1 - ν₄ / ν₃) - ν₃ * (1 / ν₁ + 1 / ν₂) - ν₄ / κ₂ * (ν₅ + ν₆))

/-- Definitional expansion of `d5P3E`. -/
theorem d5P3E_def (q κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ f₁ : K) :
    d5P3E q κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ f₁ =
      q ^ 2 * (f₁ * (1 - ν₄ / ν₃) - ν₃ * (1 / ν₁ + 1 / ν₂) - ν₄ / κ₂ * (ν₅ + ν₆)) :=
  (rfl)

/-- Substituting `(f, g) = (f₁ * g₁ + ν₃, 1 / g₁)` for `g₁ ≠ 0` cancels all `1 / g₁` poles in
`l1Eval` and equals `d5P3BlowupEval`. -/
theorem d5_P3_blowup_eq {q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ z : K}
    (hq : q ≠ 0) (hκ₂ : κ₂ ≠ 0) (hg₁ : g₁ ≠ 0) (hf : f₁ * g₁ + ν₃ ≠ 0)
    (hfz : f₁ * g₁ + ν₃ - z ≠ 0) (hfqz : q * (f₁ * g₁ + ν₃) - z ≠ 0) (y : K → K) :
    l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ (f₁ * g₁ + ν₃) (1 / g₁) y z =
      d5P3BlowupEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ y z := by
  rw [l1Eval_def, l1CoeffMinus_def, l1CoeffPlus_def, l1CoeffZero_def, d5P3BlowupEval_def]
  field_simp
  ring

/-- Evaluating `d5P3BlowupEval` on the exceptional line `g₁ = 0` yields `d5P3YEval`. -/
theorem d5_P3_blowup_at_zero {q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ z : K}
    (hq : q ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₃ : ν₃ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hden : ν₃ - z ≠ 0) (hdenq : q * ν₃ - z ≠ 0) (y : K → K) :
    d5P3BlowupEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ 0 y z =
      d5P3YEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ y z := by
  rw [d5P3BlowupEval_def, d5P3YEval_def]
  simp only [mul_zero, zero_add, add_zero, zero_sub]
  field_simp
  ring

/-- Square-root consistency at $P_3$: `prodHalf ^ 2 = l₁ * l₂ * l₃ * l₄ * h₁ * h₂`. -/
theorem d5_P3_prodHalf_sq {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ h₃Half prodHalf : K}
    (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0)
    (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₃ : h₃Half ^ 2 = ν₆ / ν₅)
    (hprod : prodHalf * h₃Half = qHalf ^ 6 * ν₃ * ν₄ * ν₆ / κ₂) :
    prodHalf ^ 2 =
      (qHalf * κ₁ / ν₇) * (qHalf * κ₁ / ν₈) * (qHalf ^ 2 / ν₁) * (qHalf ^ 2 / ν₂) *
        (qHalf ^ 3 * ν₃) * (qHalf * ν₄) := by
  refine sq_eq_of_mul_eq hν₆ hν₅ hh₃ hprod ?_
  have hrhs : (qHalf * κ₁ / ν₇) * (qHalf * κ₁ / ν₈) * (qHalf ^ 2 / ν₁) * (qHalf ^ 2 / ν₂) *
      (qHalf ^ 3 * ν₃) * (qHalf * ν₄) =
      qHalf ^ 10 * κ₁ ^ 2 * ν₃ * ν₄ / (ν₁ * ν₂ * ν₇ * ν₈) := by ring
  rw [hrhs, kappa1_sq_eq hκ₂ hrel]
  field_simp

/-- Gauge transformation `y t = (t - q * ν₃) * u t` (`u(z) = y(z) / (z - q ν₃)`) reduces
`d5P3YEval` to `qHeunD5Eval`. -/
theorem d5_P3_eq_qHeun {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ h₃Half prodHalf z : K}
    (hqHalf : qHalf ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (hν₃ : ν₃ ≠ 0)
    (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hden : ν₃ - z ≠ 0) (hdenq : qHalf ^ 2 * ν₃ - z ≠ 0)
    (hh₃ : h₃Half ^ 2 = ν₆ / ν₅)
    (hprod : prodHalf * h₃Half = qHalf ^ 6 * ν₃ * ν₄ * ν₆ / κ₂) (u : K → K) :
    qHalf ^ 4 / (ν₁ * ν₂) *
        d5P3YEval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁
          (fun t ↦ (t - qHalf ^ 2 * ν₃) * u t) z =
      qHeunD5Eval qHalf (qHalf ^ 3 * ν₃) (qHalf * ν₄) h₃Half
        (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈) (qHalf ^ 2 / ν₁) (qHalf ^ 2 / ν₂)
        (d5P3E (qHalf ^ 2) κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ f₁) prodHalf u z := by
  rw [d5P3YEval_def, qHeunD5Eval_def, d5P3E_def, prodHalf_mul_sum hν₆ hν₅ hh₃ hprod]
  field_simp
  ring

/-- Blow-up and $q$-Heun reduction at $P_4 = (\nu_4, \infty)$ via `ν₃ ↔ ν₄` symmetry. -/
theorem d5_P4_eq_qHeun {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ h₃Half prodHalf z : K}
    (hqHalf : qHalf ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (hν₄ : ν₄ ≠ 0)
    (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hden : ν₄ - z ≠ 0) (hdenq : qHalf ^ 2 * ν₄ - z ≠ 0)
    (hh₃ : h₃Half ^ 2 = ν₆ / ν₅)
    (hprod : prodHalf * h₃Half = qHalf ^ 6 * ν₄ * ν₃ * ν₆ / κ₂) (u : K → K) :
    (∀ (g₁ : K) (y : K → K), g₁ ≠ 0 → f₁ * g₁ + ν₄ ≠ 0 →
      f₁ * g₁ + ν₄ - z ≠ 0 → qHalf ^ 2 * (f₁ * g₁ + ν₄) - z ≠ 0 →
      l1Eval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ (f₁ * g₁ + ν₄) (1 / g₁) y z =
        d5P3BlowupEval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₄ ν₃ ν₅ ν₆ ν₇ ν₈ f₁ g₁ y z) ∧
    qHalf ^ 4 / (ν₁ * ν₂) *
        d5P3BlowupEval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₄ ν₃ ν₅ ν₆ ν₇ ν₈ f₁ 0
          (fun t ↦ (t - qHalf ^ 2 * ν₄) * u t) z =
      qHeunD5Eval qHalf (qHalf ^ 3 * ν₄) (qHalf * ν₃) h₃Half
        (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈) (qHalf ^ 2 / ν₁) (qHalf ^ 2 / ν₂)
        (d5P3E (qHalf ^ 2) κ₂ ν₁ ν₂ ν₄ ν₃ ν₅ ν₆ f₁) prodHalf u z := by
  refine ⟨fun g₁ y hg₁ hf hfz hfqz ↦ ?_, ?_⟩
  · rw [l1Eval_swap_nu3_nu4]
    exact d5_P3_blowup_eq (pow_ne_zero 2 hqHalf) hκ₂ hg₁ hf hfz hfqz y
  · rw [d5_P3_blowup_at_zero (pow_ne_zero 2 hqHalf) hκ₂ hν₄ hν₇ hν₈ hden hdenq]
    exact d5_P3_eq_qHeun hqHalf hκ₂ hν₁ hν₂ hν₄ hν₅ hν₆ hν₇ hν₈ hden hdenq hh₃ hprod u

end BlowupP3P4

section OtherRestrictions

variable {K : Type*} [Field K]

/-- Accessory parameter `E` for the parameter restriction `f = κ₁ / ν₇`. -/
def d5Restr7E (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ g : K) : K :=
  q * (ν₃ * ν₇ - κ₁) * (ν₄ * ν₇ - κ₁) / (ν₇ * κ₁) * g -
    κ₁ * q / ν₇ * (1 / ν₁ + 1 / ν₂) - q * ν₃ * ν₄ * ν₇ * (ν₅ + ν₆) / (κ₁ * κ₂)

/-- Definitional expansion of `d5Restr7E`. -/
theorem d5Restr7E_def (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ g : K) :
    d5Restr7E q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ g =
      q * (ν₃ * ν₇ - κ₁) * (ν₄ * ν₇ - κ₁) / (ν₇ * κ₁) * g -
        κ₁ * q / ν₇ * (1 / ν₁ + 1 / ν₂) - q * ν₃ * ν₄ * ν₇ * (ν₅ + ν₆) / (κ₁ * κ₂) :=
  (rfl)

/-- Square-root consistency for the restriction `f = κ₁ / ν₇`. -/
theorem d5_restr7_prodHalf_sq {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ h₃Half prodHalf : K}
    (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0)
    (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₃ : h₃Half ^ 2 = ν₆ / ν₅)
    (hprod : prodHalf * h₃Half = qHalf ^ 4 * ν₃ * ν₄ * ν₆ / κ₂) :
    prodHalf ^ 2 =
      (qHalf ^ 3 * κ₁ / ν₇) * (qHalf * κ₁ / ν₈) * (1 / ν₁) * (1 / ν₂) *
        (qHalf * ν₃) * (qHalf * ν₄) := by
  refine sq_eq_of_mul_eq hν₆ hν₅ hh₃ hprod ?_
  have hrhs : (qHalf ^ 3 * κ₁ / ν₇) * (qHalf * κ₁ / ν₈) * (1 / ν₁) * (1 / ν₂) *
      (qHalf * ν₃) * (qHalf * ν₄) =
      qHalf ^ 6 * κ₁ ^ 2 * ν₃ * ν₄ / (ν₁ * ν₂ * ν₇ * ν₈) := by ring
  rw [hrhs, kappa1_sq_eq hκ₂ hrel]
  field_simp

/-- Substituting `f = κ₁ / ν₇` into `l1Eval` and rescaling by `-q * (q * κ₁ / ν₇ - z) / (ν₁ * ν₂)`
produces `qHeunD5Eval` with accessory parameter `d5Restr7E`. -/
theorem d5_restr7_eq_qHeun {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g h₃Half prodHalf z : K}
    (hqHalf : qHalf ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0)
    (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0) (hg : g ≠ 0)
    (hfz : κ₁ / ν₇ - z ≠ 0) (hfqz : qHalf ^ 2 * (κ₁ / ν₇) - z ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₃ : h₃Half ^ 2 = ν₆ / ν₅)
    (hprod : prodHalf * h₃Half = qHalf ^ 4 * ν₃ * ν₄ * ν₆ / κ₂) (y : K → K) :
    -(qHalf ^ 2 * (qHalf ^ 2 * κ₁ / ν₇ - z) / (ν₁ * ν₂)) *
        l1Eval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ (κ₁ / ν₇) g y z =
      qHeunD5Eval qHalf (qHalf * ν₃) (qHalf * ν₄) h₃Half
        (qHalf ^ 3 * κ₁ / ν₇) (qHalf * κ₁ / ν₈) (1 / ν₁) (1 / ν₂)
        (d5Restr7E (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ g) prodHalf y z := by
  have hfz' : κ₁ - ν₇ * z ≠ 0 :=
    ne_zero_of_mul_ne (inv_ne_zero hν₇) (by convert hfz using 1; field_simp)
  have hfqz' : qHalf ^ 2 * κ₁ - ν₇ * z ≠ 0 :=
    ne_zero_of_mul_ne (inv_ne_zero hν₇) (by convert hfqz using 1; field_simp)
  rw [l1Eval_def, l1CoeffMinus_def, l1CoeffPlus_def, l1CoeffZero_def, qHeunD5Eval_def,
    d5Restr7E_def, prodHalf_mul_sum hν₆ hν₅ hh₃ hprod]
  have hm : -(qHalf ^ 2 * (qHalf ^ 2 * κ₁ / ν₇ - z) / (ν₁ * ν₂)) *
      (-(ν₁ * ν₂ * (z - qHalf ^ 2 * ν₃) * (z - qHalf ^ 2 * ν₄) /
        (qHalf ^ 2 * (qHalf ^ 2 * (κ₁ / ν₇) - z)))) =
      (z - qHalf * ν₃ * qHalf) * (z - qHalf * ν₄ * qHalf) := by
    field_simp
  have hp : -(qHalf ^ 2 * (qHalf ^ 2 * κ₁ / ν₇ - z) / (ν₁ * ν₂)) *
      (-((z - κ₁ / ν₇) * (z - κ₁ / ν₈) / (qHalf ^ 2 * (κ₁ / ν₇ - z)))) =
      1 / ν₁ * (1 / ν₂) * (z - qHalf ^ 3 * κ₁ / ν₇ * qHalf⁻¹) *
        (z - qHalf * κ₁ / ν₈ * qHalf⁻¹) := by
    field_simp
    ring
  have h0 : -(qHalf ^ 2 * (qHalf ^ 2 * κ₁ / ν₇ - z) / (ν₁ * ν₂)) *
      (z * (g * ν₁ - 1) * (g * ν₂ - 1) / (qHalf ^ 2 * g) -
        ν₁ * ν₂ * ν₃ * ν₄ * (g - ν₅ / κ₂) * (g - ν₆ / κ₂) / (κ₁ / ν₇ * g) +
        ν₁ * ν₂ * (z - qHalf ^ 2 * ν₃) * (z - qHalf ^ 2 * ν₄) /
          (qHalf ^ 2 * (qHalf ^ 2 * (κ₁ / ν₇) - z)) * g +
        (z - κ₁ / ν₇) * (z - κ₁ / ν₈) / (qHalf ^ 2 * (κ₁ / ν₇ - z)) * (1 / g)) =
      -((1 / ν₁ + 1 / ν₂) * z ^ 2 +
        (qHalf ^ 2 * (ν₃ * ν₇ - κ₁) * (ν₄ * ν₇ - κ₁) / (ν₇ * κ₁) * g -
          κ₁ * qHalf ^ 2 / ν₇ * (1 / ν₁ + 1 / ν₂) -
          qHalf ^ 2 * ν₃ * ν₄ * ν₇ * (ν₅ + ν₆) / (κ₁ * κ₂)) * z +
        (qHalf ^ 4 * ν₃ * ν₄ * ν₆ / κ₂ + qHalf ^ 4 * ν₃ * ν₄ * ν₆ / κ₂ * ν₅ / ν₆)) := by
    have hk := kappa1_sq_eq hκ₂ hrel
    have hterm2 : -(qHalf ^ 2 * (qHalf ^ 2 * κ₁ / ν₇ - z) / (ν₁ * ν₂)) *
        (-(ν₁ * ν₂ * ν₃ * ν₄ * (g - ν₅ / κ₂) * (g - ν₆ / κ₂) / (κ₁ / ν₇ * g))) =
        qHalf ^ 2 * (qHalf ^ 2 * κ₁ / ν₇ - z) * ν₃ * ν₄ * ν₇ / κ₁ * g -
          qHalf ^ 2 * (qHalf ^ 2 * κ₁ / ν₇ - z) * ν₃ * ν₄ * ν₇ * (ν₅ + ν₆) / (κ₁ * κ₂) +
          (qHalf ^ 2 * κ₁ / ν₇ - z) * κ₁ / (ν₁ * ν₂ * ν₈ * g) := by
      have hk' : qHalf ^ 2 * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ / (κ₁ * κ₂ ^ 2) =
          κ₁ / (ν₁ * ν₂ * ν₈) := by
        have hrel' : qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈) =
            κ₁ ^ 2 * κ₂ ^ 2 := hrel.symm
        field_simp
        linear_combination hrel'
      calc
        -(qHalf ^ 2 * (qHalf ^ 2 * κ₁ / ν₇ - z) / (ν₁ * ν₂)) *
            (-(ν₁ * ν₂ * ν₃ * ν₄ * (g - ν₅ / κ₂) * (g - ν₆ / κ₂) / (κ₁ / ν₇ * g)))
            = qHalf ^ 2 * (qHalf ^ 2 * κ₁ / ν₇ - z) * ν₃ * ν₄ * ν₇ / κ₁ * g -
                qHalf ^ 2 * (qHalf ^ 2 * κ₁ / ν₇ - z) * ν₃ * ν₄ * ν₇ * (ν₅ + ν₆) / (κ₁ * κ₂) +
                (qHalf ^ 2 * κ₁ / ν₇ - z) / g *
                  (qHalf ^ 2 * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ / (κ₁ * κ₂ ^ 2)) := by
          field_simp; ring
        _ = qHalf ^ 2 * (qHalf ^ 2 * κ₁ / ν₇ - z) * ν₃ * ν₄ * ν₇ / κ₁ * g -
              qHalf ^ 2 * (qHalf ^ 2 * κ₁ / ν₇ - z) * ν₃ * ν₄ * ν₇ * (ν₅ + ν₆) / (κ₁ * κ₂) +
              (qHalf ^ 2 * κ₁ / ν₇ - z) * κ₁ / (ν₁ * ν₂ * ν₈ * g) := by
          rw [hk']; ring
    have hsum : -(qHalf ^ 2 * (qHalf ^ 2 * κ₁ / ν₇ - z) / (ν₁ * ν₂)) *
        (z * (g * ν₁ - 1) * (g * ν₂ - 1) / (qHalf ^ 2 * g) -
          ν₁ * ν₂ * ν₃ * ν₄ * (g - ν₅ / κ₂) * (g - ν₆ / κ₂) / (κ₁ / ν₇ * g) +
          ν₁ * ν₂ * (z - qHalf ^ 2 * ν₃) * (z - qHalf ^ 2 * ν₄) /
            (qHalf ^ 2 * (qHalf ^ 2 * (κ₁ / ν₇) - z)) * g +
          (z - κ₁ / ν₇) * (z - κ₁ / ν₈) / (qHalf ^ 2 * (κ₁ / ν₇ - z)) * (1 / g)) =
        -(qHalf ^ 2 * (qHalf ^ 2 * κ₁ / ν₇ - z) / (ν₁ * ν₂)) *
            (z * (g * ν₁ - 1) * (g * ν₂ - 1) / (qHalf ^ 2 * g)) +
          -(qHalf ^ 2 * (qHalf ^ 2 * κ₁ / ν₇ - z) / (ν₁ * ν₂)) *
            (-(ν₁ * ν₂ * ν₃ * ν₄ * (g - ν₅ / κ₂) * (g - ν₆ / κ₂) / (κ₁ / ν₇ * g))) +
          -(qHalf ^ 2 * (qHalf ^ 2 * κ₁ / ν₇ - z) / (ν₁ * ν₂)) *
            (ν₁ * ν₂ * (z - qHalf ^ 2 * ν₃) * (z - qHalf ^ 2 * ν₄) /
              (qHalf ^ 2 * (qHalf ^ 2 * (κ₁ / ν₇) - z)) * g) +
          -(qHalf ^ 2 * (qHalf ^ 2 * κ₁ / ν₇ - z) / (ν₁ * ν₂)) *
            ((z - κ₁ / ν₇) * (z - κ₁ / ν₈) / (qHalf ^ 2 * (κ₁ / ν₇ - z)) * (1 / g)) := by
      ring
    have hconst : -(qHalf ^ 4 * ν₃ * ν₄ * ν₇ * (ν₅ + ν₆) / κ₂) =
        -(qHalf ^ 4 * ν₃ * ν₄ * ν₆ / κ₂ + qHalf ^ 4 * ν₃ * ν₄ * ν₆ / κ₂ * ν₅ / ν₆) * ν₇ := by
      field_simp; ring
    have hc_eq : -(qHalf ^ 4 * ν₃ * ν₄ * ν₇ * (ν₅ + ν₆) / κ₂) / ν₇ =
        -(qHalf ^ 4 * ν₃ * ν₄ * ν₆ / κ₂ + qHalf ^ 4 * ν₃ * ν₄ * ν₆ / κ₂ * ν₅ / ν₆) := by
      rw [hconst]; field_simp
    rw [hsum, hterm2]
    rw [show -((1 / ν₁ + 1 / ν₂) * z ^ 2 +
          (qHalf ^ 2 * (ν₃ * ν₇ - κ₁) * (ν₄ * ν₇ - κ₁) / (ν₇ * κ₁) * g -
            κ₁ * qHalf ^ 2 / ν₇ * (1 / ν₁ + 1 / ν₂) -
            qHalf ^ 2 * ν₃ * ν₄ * ν₇ * (ν₅ + ν₆) / (κ₁ * κ₂)) * z +
          (qHalf ^ 4 * ν₃ * ν₄ * ν₆ / κ₂ + qHalf ^ 4 * ν₃ * ν₄ * ν₆ / κ₂ * ν₅ / ν₆)) =
        -((1 / ν₁ + 1 / ν₂) * z ^ 2 +
          (qHalf ^ 2 * (ν₃ * ν₇ - κ₁) * (ν₄ * ν₇ - κ₁) / (ν₇ * κ₁) * g -
            κ₁ * qHalf ^ 2 / ν₇ * (1 / ν₁ + 1 / ν₂) -
            qHalf ^ 2 * ν₃ * ν₄ * ν₇ * (ν₅ + ν₆) / (κ₁ * κ₂)) * z -
          -(qHalf ^ 4 * ν₃ * ν₄ * ν₆ / κ₂ + qHalf ^ 4 * ν₃ * ν₄ * ν₆ / κ₂ * ν₅ / ν₆)) by ring,
      ← hc_eq]
    field_simp
    ring
  linear_combination y (z / qHalf ^ 2) * hm + y z * h0 + y (qHalf ^ 2 * z) * hp

/-- Parameter restriction `f = κ₁ / ν₈` obtained from `d5_restr7_eq_qHeun` via `ν₇ ↔ ν₈`
symmetry. -/
theorem d5_restr8_eq_qHeun {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g h₃Half prodHalf z : K}
    (hqHalf : qHalf ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0)
    (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0) (hg : g ≠ 0)
    (hfz : κ₁ / ν₈ - z ≠ 0) (hfqz : qHalf ^ 2 * (κ₁ / ν₈) - z ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₃ : h₃Half ^ 2 = ν₆ / ν₅)
    (hprod : prodHalf * h₃Half = qHalf ^ 4 * ν₃ * ν₄ * ν₆ / κ₂) (y : K → K) :
    -(qHalf ^ 2 * (qHalf ^ 2 * κ₁ / ν₈ - z) / (ν₁ * ν₂)) *
        l1Eval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ (κ₁ / ν₈) g y z =
      qHeunD5Eval qHalf (qHalf * ν₃) (qHalf * ν₄) h₃Half
        (qHalf ^ 3 * κ₁ / ν₈) (qHalf * κ₁ / ν₇) (1 / ν₁) (1 / ν₂)
        (d5Restr7E (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₈ g) prodHalf y z := by
  have hrel' : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₈ * ν₇) := by
    linear_combination hrel
  rw [l1Eval_swap_nu7_nu8]
  exact d5_restr7_eq_qHeun hqHalf hκ₁ hκ₂ hν₁ hν₂ hν₅ hν₆ hν₈ hν₇ hg hfz hfqz hrel' hh₃ hprod y

/-- Repaired accessory parameter `E` for the parameter restriction `f = ν₃`. -/
def d5Restr3E (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g : K) : K :=
  -(-(ν₃ * ν₇ - κ₁) * (ν₃ * ν₈ - κ₁) / (ν₁ * ν₂ * ν₃ * ν₇ * ν₈) * (1 / g) +
    ν₃ / ν₁ + ν₃ / ν₂ + q * ν₄ * ν₅ / κ₂ + q * ν₄ * ν₆ / κ₂)

/-- Definitional expansion of `d5Restr3E`. -/
theorem d5Restr3E_def (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g : K) :
    d5Restr3E q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g =
      -(-(ν₃ * ν₇ - κ₁) * (ν₃ * ν₈ - κ₁) / (ν₁ * ν₂ * ν₃ * ν₇ * ν₈) * (1 / g) +
        ν₃ / ν₁ + ν₃ / ν₂ + q * ν₄ * ν₅ / κ₂ + q * ν₄ * ν₆ / κ₂) :=
  (rfl)

/-- Square-root consistency for the restriction `f = ν₃`. -/
theorem d5_restr3_prodHalf_sq {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ h₃Half prodHalf : K}
    (hqHalf : qHalf ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (hν₅ : ν₅ ≠ 0)
    (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₃ : h₃Half ^ 2 = ν₆ / ν₅)
    (hprod : prodHalf * h₃Half = qHalf ^ 2 * ν₃ * ν₄ * ν₆ / κ₂) :
    prodHalf ^ 2 =
      (qHalf * κ₁ / ν₇) * (qHalf * κ₁ / ν₈) * (1 / ν₁) * (1 / ν₂) *
        (ν₃ / qHalf) * (qHalf * ν₄) := by
  refine sq_eq_of_mul_eq hν₆ hν₅ hh₃ hprod ?_
  have hrhs : (qHalf * κ₁ / ν₇) * (qHalf * κ₁ / ν₈) * (1 / ν₁) * (1 / ν₂) *
      (ν₃ / qHalf) * (qHalf * ν₄) =
      qHalf ^ 2 * κ₁ ^ 2 * ν₃ * ν₄ / (ν₁ * ν₂ * ν₇ * ν₈) := by
    field_simp
  rw [hrhs, kappa1_sq_eq hκ₂ hrel]
  field_simp

/-- Substituting `f = ν₃` into `l1Eval` and rescaling by `(q / (ν₁ * ν₂)) * (z - ν₃)` produces
`qHeunD5Eval` with repaired accessory parameter `d5Restr3E`, under the $q$-$P(D_5^{(1)})$
parameter relation `κ₁ ^ 2 * κ₂ ^ 2 = q * ν₁ * ⋯ * ν₈`. -/
theorem d5_restr3_eq_qHeun {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g h₃Half prodHalf z : K}
    (hqHalf : qHalf ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (hν₃ : ν₃ ≠ 0)
    (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0) (hg : g ≠ 0)
    (hfz : ν₃ - z ≠ 0) (hfqz : qHalf ^ 2 * ν₃ - z ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₃ : h₃Half ^ 2 = ν₆ / ν₅)
    (hprod : prodHalf * h₃Half = qHalf ^ 2 * ν₃ * ν₄ * ν₆ / κ₂) (y : K → K) :
    qHalf ^ 2 / (ν₁ * ν₂) * (z - ν₃) *
        l1Eval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ ν₃ g y z =
      qHeunD5Eval qHalf (ν₃ / qHalf) (qHalf * ν₄) h₃Half
        (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈) (1 / ν₁) (1 / ν₂)
        (d5Restr3E (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g) prodHalf y z := by
  rw [l1Eval_def, l1CoeffMinus_def, l1CoeffPlus_def, l1CoeffZero_def, qHeunD5Eval_def,
    d5Restr3E_def, prodHalf_mul_sum hν₆ hν₅ hh₃ hprod]
  have hm : qHalf ^ 2 / (ν₁ * ν₂) * (z - ν₃) *
      (-(ν₁ * ν₂ * (z - qHalf ^ 2 * ν₃) * (z - qHalf ^ 2 * ν₄) /
        (qHalf ^ 2 * (qHalf ^ 2 * ν₃ - z)))) =
      (z - ν₃ / qHalf * qHalf) * (z - qHalf * ν₄ * qHalf) := by
    field_simp
    ring
  have hp : qHalf ^ 2 / (ν₁ * ν₂) * (z - ν₃) *
      (-((z - κ₁ / ν₇) * (z - κ₁ / ν₈) / (qHalf ^ 2 * (ν₃ - z)))) =
      1 / ν₁ * (1 / ν₂) * (z - qHalf * κ₁ / ν₇ * qHalf⁻¹) *
        (z - qHalf * κ₁ / ν₈ * qHalf⁻¹) := by
    field_simp
    ring
  have h0 : qHalf ^ 2 / (ν₁ * ν₂) * (z - ν₃) *
      (z * (g * ν₁ - 1) * (g * ν₂ - 1) / (qHalf ^ 2 * g) -
        ν₁ * ν₂ * ν₃ * ν₄ * (g - ν₅ / κ₂) * (g - ν₆ / κ₂) / (ν₃ * g) +
        ν₁ * ν₂ * (z - qHalf ^ 2 * ν₃) * (z - qHalf ^ 2 * ν₄) /
          (qHalf ^ 2 * (qHalf ^ 2 * ν₃ - z)) * g +
        (z - κ₁ / ν₇) * (z - κ₁ / ν₈) / (qHalf ^ 2 * (ν₃ - z)) * (1 / g)) =
      -((1 / ν₁ + 1 / ν₂) * z ^ 2 +
        (-(-(ν₃ * ν₇ - κ₁) * (ν₃ * ν₈ - κ₁) / (ν₁ * ν₂ * ν₃ * ν₇ * ν₈) * (1 / g) +
          ν₃ / ν₁ + ν₃ / ν₂ + qHalf ^ 2 * ν₄ * ν₅ / κ₂ + qHalf ^ 2 * ν₄ * ν₆ / κ₂)) * z +
        (qHalf ^ 2 * ν₃ * ν₄ * ν₆ / κ₂ + qHalf ^ 2 * ν₃ * ν₄ * ν₆ / κ₂ * ν₅ / ν₆)) := by
    have hterm2 : qHalf ^ 2 / (ν₁ * ν₂) * (z - ν₃) *
        (-(ν₁ * ν₂ * ν₃ * ν₄ * (g - ν₅ / κ₂) * (g - ν₆ / κ₂) / (ν₃ * g))) =
        -qHalf ^ 2 * (z - ν₃) * ν₄ * g + qHalf ^ 2 * (z - ν₃) * ν₄ * (ν₅ + ν₆) / κ₂ -
          (z - ν₃) * κ₁ ^ 2 / (ν₁ * ν₂ * ν₃ * ν₇ * ν₈ * g) := by
      have hk' : qHalf ^ 2 * ν₄ * ν₅ * ν₆ / κ₂ ^ 2 = κ₁ ^ 2 / (ν₁ * ν₂ * ν₃ * ν₇ * ν₈) := by
        rw [kappa1_sq_eq hκ₂ hrel]; field_simp
      calc
        qHalf ^ 2 / (ν₁ * ν₂) * (z - ν₃) *
            (-(ν₁ * ν₂ * ν₃ * ν₄ * (g - ν₅ / κ₂) * (g - ν₆ / κ₂) / (ν₃ * g)))
            = -qHalf ^ 2 * (z - ν₃) * ν₄ * g + qHalf ^ 2 * (z - ν₃) * ν₄ * (ν₅ + ν₆) / κ₂ -
                (z - ν₃) / g * (qHalf ^ 2 * ν₄ * ν₅ * ν₆ / κ₂ ^ 2) := by
          field_simp; ring
        _ = -qHalf ^ 2 * (z - ν₃) * ν₄ * g + qHalf ^ 2 * (z - ν₃) * ν₄ * (ν₅ + ν₆) / κ₂ -
              (z - ν₃) * κ₁ ^ 2 / (ν₁ * ν₂ * ν₃ * ν₇ * ν₈ * g) := by
          rw [hk']; ring
    have hsum : qHalf ^ 2 / (ν₁ * ν₂) * (z - ν₃) *
        (z * (g * ν₁ - 1) * (g * ν₂ - 1) / (qHalf ^ 2 * g) -
          ν₁ * ν₂ * ν₃ * ν₄ * (g - ν₅ / κ₂) * (g - ν₆ / κ₂) / (ν₃ * g) +
          ν₁ * ν₂ * (z - qHalf ^ 2 * ν₃) * (z - qHalf ^ 2 * ν₄) /
            (qHalf ^ 2 * (qHalf ^ 2 * ν₃ - z)) * g +
          (z - κ₁ / ν₇) * (z - κ₁ / ν₈) / (qHalf ^ 2 * (ν₃ - z)) * (1 / g)) =
        qHalf ^ 2 / (ν₁ * ν₂) * (z - ν₃) * (z * (g * ν₁ - 1) * (g * ν₂ - 1) / (qHalf ^ 2 * g)) +
          qHalf ^ 2 / (ν₁ * ν₂) * (z - ν₃) *
            (-(ν₁ * ν₂ * ν₃ * ν₄ * (g - ν₅ / κ₂) * (g - ν₆ / κ₂) / (ν₃ * g))) +
          qHalf ^ 2 / (ν₁ * ν₂) * (z - ν₃) *
            (ν₁ * ν₂ * (z - qHalf ^ 2 * ν₃) * (z - qHalf ^ 2 * ν₄) /
              (qHalf ^ 2 * (qHalf ^ 2 * ν₃ - z)) * g) +
          qHalf ^ 2 / (ν₁ * ν₂) * (z - ν₃) *
            ((z - κ₁ / ν₇) * (z - κ₁ / ν₈) / (qHalf ^ 2 * (ν₃ - z)) * (1 / g)) := by
      ring
    have hc_eq : qHalf ^ 2 * ν₃ * ν₄ * (ν₅ + ν₆) / κ₂ =
        qHalf ^ 2 * ν₃ * ν₄ * ν₆ / κ₂ + qHalf ^ 2 * ν₃ * ν₄ * ν₆ / κ₂ * ν₅ / ν₆ := by
      field_simp; ring
    rw [hsum, hterm2, ← hc_eq]
    field_simp
    ring
  linear_combination y (z / qHalf ^ 2) * hm + y z * h0 + y (qHalf ^ 2 * z) * hp

/-- Parameter restriction `f = ν₄` obtained from `d5_restr3_eq_qHeun` via `ν₃ ↔ ν₄` symmetry. -/
theorem d5_restr4_eq_qHeun {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g h₃Half prodHalf z : K}
    (hqHalf : qHalf ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (hν₄ : ν₄ ≠ 0)
    (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0) (hg : g ≠ 0)
    (hfz : ν₄ - z ≠ 0) (hfqz : qHalf ^ 2 * ν₄ - z ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₃ : h₃Half ^ 2 = ν₆ / ν₅)
    (hprod : prodHalf * h₃Half = qHalf ^ 2 * ν₄ * ν₃ * ν₆ / κ₂) (y : K → K) :
    qHalf ^ 2 / (ν₁ * ν₂) * (z - ν₄) *
        l1Eval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ ν₄ g y z =
      qHeunD5Eval qHalf (ν₄ / qHalf) (qHalf * ν₃) h₃Half
        (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈) (1 / ν₁) (1 / ν₂)
        (d5Restr3E (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₄ ν₃ ν₅ ν₆ ν₇ ν₈ g) prodHalf y z := by
  have hrel' : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₄ * ν₃ * ν₅ * ν₆ * ν₇ * ν₈) := by
    linear_combination hrel
  rw [l1Eval_swap_nu3_nu4]
  exact d5_restr3_eq_qHeun hqHalf hκ₂ hν₁ hν₂ hν₄ hν₅ hν₆ hν₇ hν₈ hg hfz hfqz hrel' hh₃ hprod y

end OtherRestrictions

section RationalWitnessAndErrata

private lemma witness_param_rel :
    (20 : ℚ) ^ 2 * 323323 ^ 2 =
      (2 / 3 : ℚ) ^ 2 * (4 * 9 * 25 * 49 * 121 * 169 * 289 * 361) := by
  norm_num

/-- Rational counterexample to the unedited $P_5$ parameter correspondence `h₃ = q * ν₆ / ν₅`:
with eight distinct nonzero square parameters `νᵢ = pᵢ ^ 2` (`p = (2, 3, 5, 7, 11, 13, 17, 19)`),
`qHalf = 2 / 3`, `q = 4 / 9`, `κ₁ = 20`, `κ₂ = 323323` satisfying
`κ₁ ^ 2 * κ₂ ^ 2 = q * ν₁ * ⋯ * ν₈`, and positive rational square roots `prodHalf > 0` and
`h₃HalfPaper > 0` of `q * ν₆ / ν₅`, `qHeunD5Eval` disagrees with `(ν₁ * ν₂)⁻¹ * d5P5YEval` on
`y = 1`. -/
theorem erratum_d5_P5_h3_counterexample :
    let qHalf : ℚ := 2 / 3
    let q : ℚ := qHalf ^ 2
    let prodHalf : ℚ := qHalf ^ 3 * 25 * 49 * 143 / 323323
    let h₃HalfPaper : ℚ := qHalf * 13 / 11
    q = 4 / 9 ∧
      (20 : ℚ) ^ 2 * 323323 ^ 2 = q * (4 * 9 * 25 * 49 * 121 * 169 * 289 * 361) ∧
      [(4 : ℚ), 9, 25, 49, 121, 169, 289, 361].Nodup ∧
      0 < prodHalf ∧
      prodHalf ^ 2 =
        (qHalf * 20 / 289) * (qHalf * 20 / 361) * (1 / 4) * (1 / 9) *
          (qHalf * 25) * (qHalf * 49) ∧
      0 < h₃HalfPaper ∧
      h₃HalfPaper ^ 2 = q * 169 / 121 ∧
      ((4 : ℚ) * 9)⁻¹ * d5P5YEval q 20 323323 4 9 25 49 121 169 289 361 43 (fun _ ↦ 1) 29 ≠
        qHeunD5Eval qHalf (qHalf * 25) (qHalf * 49) h₃HalfPaper
          (qHalf * 20 / 289) (qHalf * 20 / 361) (1 / 4) (1 / 9)
          (d5P5E q 20 323323 4 9 25 49 121 169 289 361 43) prodHalf (fun _ ↦ 1) 29 := by
  dsimp only
  rw [d5P5YEval_def, qHeunD5Eval_def, d5P5E_def]
  refine ⟨by norm_num, witness_param_rel, by decide, ?_⟩
  norm_num

/-- Rational counterexample to the unedited `1 / g`-term in the `f = ν₃` accessory parameter on
the same eight distinct nonzero square parameters over `ℚ`. -/
theorem erratum_d5_restr3_E_counterexample :
    let qHalf : ℚ := 2 / 3
    let q : ℚ := qHalf ^ 2
    let h₃Half : ℚ := 13 / 11
    let prodHalf : ℚ := q * 25 * 49 * 143 / 323323
    let ePaper : ℚ :=
      -(((25 : ℚ) * 289 - 20) * (49 * 289 - 20) / (4 * 9 * 25 * 289 * 289) * (1 / 43) +
        25 / 4 + 25 / 9 + q * 49 * 121 / 323323 + q * 49 * 169 / 323323)
    (20 : ℚ) ^ 2 * 323323 ^ 2 = q * (4 * 9 * 25 * 49 * 121 * 169 * 289 * 361) ∧
      [(4 : ℚ), 9, 25, 49, 121, 169, 289, 361].Nodup ∧
      h₃Half ^ 2 = (169 : ℚ) / 121 ∧
      prodHalf * h₃Half = q * 25 * 49 * 169 / 323323 ∧
      q / (4 * 9) * (29 - 25) *
          l1Eval q 20 323323 4 9 25 49 121 169 289 361 25 43 (fun _ ↦ 1) 29 ≠
        qHeunD5Eval qHalf (25 / qHalf) (qHalf * 49) h₃Half
          (qHalf * 20 / 289) (qHalf * 20 / 361) (1 / 4) (1 / 9)
          ePaper prodHalf (fun _ ↦ 1) 29 := by
  dsimp only
  rw [l1Eval_def, l1CoeffMinus_def, l1CoeffPlus_def, l1CoeffZero_def, qHeunD5Eval_def]
  refine ⟨witness_param_rel, by decide, ?_⟩
  norm_num

/-- Joint rational non-vacuity witness: concrete distinct prime-square parameters
`(ν₁, …, ν₈) = (2^2, 3^2, 5^2, 7^2, 11^2, 13^2, 17^2, 19^2)`, `qHalf = 2 / 3`, `κ₁ = 20`,
`κ₂ = 323323`, `z = 29`, `f₁ = 41`, `g₁ = 43` simultaneously satisfy all hypotheses and
conclusions of `fTimeEvol_blowup_P5_eq`, `d5_P5_eq_qHeun`, `d5_P7_eq_qHeun`, `d5_P1_eq_qHeun`,
`d5_P3_eq_qHeun`, `d5_restr7_eq_qHeun`, and `d5_restr3_eq_qHeun`. -/
theorem d5_rational_nonvacuity_witness :
    let qHalf : ℚ := 2 / 3
    let q : ℚ := qHalf ^ 2
    let h₃HalfP5 : ℚ := qHalf * 11 / 13
    let prodHalfP5 : ℚ := qHalf ^ 3 * 25 * 49 * 143 / 323323
    let h₃Half : ℚ := 13 / 11
    let prodHalfP7 : ℚ := qHalf ^ 4 * 25 * 49 * 143 / 323323
    let prodHalfP3 : ℚ := qHalf ^ 6 * 25 * 49 * 143 / 323323
    let prodHalfR3 : ℚ := qHalf ^ 2 * 25 * 49 * 143 / 323323
    (20 : ℚ) ^ 2 * 323323 ^ 2 = q * (4 * 9 * 25 * 49 * 121 * 169 * 289 * 361) ∧
      [(4 : ℚ), 9, 25, 49, 121, 169, 289, 361].Nodup ∧
      fTimeEvol (4 : ℚ) 9 25 49 121 169 323323 41 (41 * 43 + 121 / 323323) =
        fTimeEvolP5Blowup 4 9 25 49 121 169 323323 41 43 ∧
      (∀ y : ℚ → ℚ,
        ((4 : ℚ) * 9)⁻¹ * d5P5YEval q 20 323323 4 9 25 49 121 169 289 361 43 y 29 =
          qHeunD5Eval qHalf (qHalf * 25) (qHalf * 49) h₃HalfP5
            (qHalf * 20 / 289) (qHalf * 20 / 361) (1 / 4) (1 / 9)
            (d5P5E q 20 323323 4 9 25 49 121 169 289 361 43) prodHalfP5 y 29) ∧
      (∀ u : ℚ → ℚ,
        qHalf ^ 4 / (4 * 9 * 289) *
            d5P7YEval q 20 323323 4 9 25 49 121 169 289 361 41 (fun t ↦ (289 * t - 20) * u t) 29 =
          qHeunD5Eval qHalf (qHalf * 25) (qHalf * 49) h₃Half
            (20 / (qHalf * 289)) (qHalf * 20 / 361) (q / 4) (q / 9)
            (d5P7E q 20 323323 4 9 25 49 121 169 289 361 41) prodHalfP7 u 29) ∧
      (∀ y : ℚ → ℚ,
        d5P1YEval q 20 323323 4 9 25 49 121 169 289 361 43 y 29 =
          qHeunD5Eval qHalf (qHalf * 25) (qHalf * 49) h₃Half
            (qHalf * 20 / 289) (qHalf * 20 / 361) (1 / 4) (q / 9)
            (d5P1E q 20 4 9 25 49 289 361 43) prodHalfP7 y 29) ∧
      (∀ u : ℚ → ℚ,
        qHalf ^ 4 / (4 * 9) *
            d5P3YEval q 20 323323 4 9 25 49 121 169 289 361 41
              (fun t ↦ (t - q * 25) * u t) 29 =
          qHeunD5Eval qHalf (qHalf ^ 3 * 25) (qHalf * 49) h₃Half
            (qHalf * 20 / 289) (qHalf * 20 / 361) (q / 4) (q / 9)
            (d5P3E q 323323 4 9 25 49 121 169 41) prodHalfP3 u 29) ∧
      (∀ y : ℚ → ℚ,
        -(q * (q * 20 / 289 - 29) / (4 * 9)) *
            l1Eval q 20 323323 4 9 25 49 121 169 289 361 (20 / 289) 43 y 29 =
          qHeunD5Eval qHalf (qHalf * 25) (qHalf * 49) h₃Half
            (qHalf ^ 3 * 20 / 289) (qHalf * 20 / 361) (1 / 4) (1 / 9)
            (d5Restr7E q 20 323323 4 9 25 49 121 169 289 43) prodHalfP7 y 29) ∧
      (∀ y : ℚ → ℚ,
        q / (4 * 9) * (29 - 25) *
            l1Eval q 20 323323 4 9 25 49 121 169 289 361 25 43 y 29 =
          qHeunD5Eval qHalf (25 / qHalf) (qHalf * 49) h₃Half
            (qHalf * 20 / 289) (qHalf * 20 / 361) (1 / 4) (1 / 9)
            (d5Restr3E q 20 323323 4 9 25 49 121 169 289 361 43) prodHalfR3 y 29) := by
  dsimp only
  refine ⟨witness_param_rel, by decide,
    fTimeEvol_blowup_P5_eq (by norm_num) (by norm_num),
    fun y ↦ d5_P5_eq_qHeun (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      witness_param_rel (by norm_num) (by norm_num) y,
    fun u ↦ d5_P7_eq_qHeun (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) u,
    fun y ↦ d5_P1_eq_qHeun (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      witness_param_rel (by norm_num) (by norm_num) y,
    fun u ↦ d5_P3_eq_qHeun (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) u,
    fun y ↦ d5_restr7_eq_qHeun (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) witness_param_rel (by norm_num) (by norm_num) y,
    fun y ↦ d5_restr3_eq_qHeun (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) witness_param_rel (by norm_num) (by norm_num) y⟩

end RationalWitnessAndErrata

end Papers.arxiv_2110_13860.D5
