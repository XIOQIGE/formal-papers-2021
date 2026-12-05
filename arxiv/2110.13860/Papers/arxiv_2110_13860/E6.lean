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
# The $q$-$P(E_6^{(1)})$ Lax Pair, Blow-Ups, and the Degree-Three $q$-Heun Equation

Formalization of Section 2.2 of `arXiv:2110.13860v1`: the $q$-Painlev\'e $E_6^{(1)}$ evolution
equations and Lax pair $(L_1, L_2)$, degenerations of $L_1 y(z) = 0$ under the eight blow-ups
$P_1, \dots, P_8$ and six parameter restrictions, and reduction via power and infinite
$q$-Pochhammer gauge transformations to `qHeunE6Eval`, under standard Lean axioms.

## Main declarations

- **Evolution & Lax pair**: `qPainleveE6FRel`, `qPainleveE6GRel`, `l1CoeffMinus`, `l1CoeffPlus`,
  `l1CoeffZero`, `l1Eval`, `l2Eval` (with `_def` and `l1Eval_eq_qDiffEval`), `l1Eval_swap_nu5_nu6`,
  `l1Eval_swap_nu7_nu8`, `l1Eval_swap_nu1`.
- **Gauge bridge**: `qDiffEval_gauge_power_pochhammer`, `qDiff_gauge_power_pochhammer`,
  `qDiffEval_gauge_power_pochhammer_of_inv`.
- **Blow-ups $P_5, P_6$**: `e6P5BlowupEval`, `e6P5YEval`, `e6P5YTildeEval`, `e6P5E`,
  `e6_P5_blowup_eq`, `e6_P5_blowup_at_zero`, `e6_P5_yTilde_eq`, `e6_P5_prodHalf_sq`,
  `e6_P5_eq_qHeun`, `e6_P5_eq_qHeun_cpow`, `e6_P5_eq_qHeun_complex`, `e6_P6_blowup_eq`,
  `e6_P6_eq_qHeun`, `e6_P6_eq_qHeun_cpow`.
- **Blow-ups $P_7, P_8$**: `e6P7BlowupEval`, `e6P7YEval`, `e6P7YTildeEval`, `e6P7E`, `e6P7UEval`,
  `e6_P7_blowup_eq`, `e6_P7_blowup_at_zero`, `e6_P7_shift_eq`, `e6_P7_eq_qHeun`,
  `e6_P7_eq_qHeun_cpow`, `e6_P7_eq_qHeun_complex`, `e6_P8_blowup_eq`, `e6_P8_eq_qHeun`,
  `e6_P8_eq_qHeun_cpow`, `erratum_e6_P7_h1_counterexample`.
- **Blow-ups $P_1, \dots, P_4$**: `e6P1BlowupEval`, `e6P1YEval`, `e6P1E`, `e6_P1_blowup_eq`,
  `e6_P1_blowup_at_zero`, `e6_P1_eq_qHeun`, `e6_P1_eq_qHeun_cpow`, `e6_P1_eq_qHeun_complex`,
  `e6_Pi_blowup_eq`, `e6_Pi_eq_qHeun`, `e6_Pi_eq_qHeun_cpow`.
- **Restrictions & witness**: `e6Restr7YEval`, `e6Restr7E`, `e6_restr7_y_eq`, `e6_restr7_eq_qHeun`,
  `e6_restr7_eq_qHeun_cpow`, `e6_restr7_eq_qHeun_complex`, `e6_restr8_y_eq`, `e6_restr8_eq_qHeun`,
  `e6_restr8_eq_qHeun_cpow`, `e6Restr1YEval`, `e6Restr1E`, `e6_restr1_y_eq`, `e6_restr1_eq_qHeun`,
  `e6_restr1_eq_qHeun_cpow`, `e6_restr1_eq_qHeun_complex`, `e6_restri_y_eq`, `e6_restri_eq_qHeun`,
  `e6_restri_eq_qHeun_cpow`, `e6_complex_nonvacuity_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.13860v1`, Section 2.2):
- Lines 336–352: `qPainleveE6FRel`, `qPainleveE6GRel`, `l1CoeffMinus`, `l1CoeffPlus`,
  `l1CoeffZero`, `l1Eval`, `l2Eval`.
- Lines 363–414: `e6_P5_blowup_eq`,
  `e6_P5_blowup_at_zero`, `e6_P5_yTilde_eq`, `e6_P5_eq_qHeun`, `e6_P5_eq_qHeun_cpow`,
  `e6_P5_eq_qHeun_complex`, `e6_P6_blowup_eq`, `e6_P6_eq_qHeun`, `e6_P6_eq_qHeun_cpow`.
- Lines 416–450: `e6_P7_blowup_eq`, `e6_P7_blowup_at_zero`, `e6_P7_shift_eq`, `e6_P7_eq_qHeun`,
  `e6_P7_eq_qHeun_cpow`, `e6_P7_eq_qHeun_complex`, `e6_P8_blowup_eq`, `e6_P8_eq_qHeun`,
  `e6_P8_eq_qHeun_cpow`.
- Lines 452–505: `e6_P1_blowup_eq`, `e6_P1_blowup_at_zero`, `e6_P1_eq_qHeun`,
  `e6_P1_eq_qHeun_cpow`, `e6_P1_eq_qHeun_complex`, `e6_Pi_blowup_eq`, `e6_Pi_eq_qHeun`,
  `e6_Pi_eq_qHeun_cpow`, `e6_restr7_y_eq`, `e6_restr7_eq_qHeun`, `e6_restr7_eq_qHeun_cpow`,
  `e6_restr7_eq_qHeun_complex`, `e6_restr8_y_eq`, `e6_restr8_eq_qHeun`, `e6_restr8_eq_qHeun_cpow`,
  `e6_restr1_y_eq`, `e6_restr1_eq_qHeun`, `e6_restr1_eq_qHeun_cpow`, `e6_restr1_eq_qHeun_complex`,
  `e6_restri_y_eq`, `e6_restri_eq_qHeun`, `e6_restri_eq_qHeun_cpow`.

## Formalization Notes

- Line 445 (`P_7` parameter correspondence): the source prints $h_1 = q^{1/2} \nu_1$ (duplicating
  $l_1 = q^{1/2} \nu_1$), whereas lines 437–438 have backward-shift factor
  $(z - q\nu_2)(z - q\nu_3)(z - q\nu_4)$ and $z^2$-coefficient
  $q^{1/2}(\nu_1 + \nu_2 + \nu_3 + \nu_4 + \kappa_1 / (\nu_7 q) + \kappa_1 / \nu_8)$, requiring
  $h_1 = q^{1/2} \nu_2$. Witnessed by `erratum_e6_P7_h1_counterexample`.
-/

public section

namespace Papers.arxiv_2110_13860.E6

section Field

variable {K : Type*} [Field K]

/-- Forward time-evolution relation for `f` and `fBar` in $q$-$P(E_6^{(1)})$. -/
def qPainleveE6FRel (κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ f fBar g : K) : Prop :=
  (f * g - 1) * (fBar * g - 1) / (f * fBar) =
    (g - 1 / ν₁) * (g - 1 / ν₂) * (g - 1 / ν₃) * (g - 1 / ν₄) / ((g - ν₅ / κ₂) * (g - ν₆ / κ₂))
/-- Definitional expansion of `qPainleveE6FRel`. -/
theorem qPainleveE6FRel_def (κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ f fBar g : K) :
    qPainleveE6FRel κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ f fBar g ↔ (f * g - 1) * (fBar * g - 1) / (f * fBar) =
      (g - 1 / ν₁) * (g - 1 / ν₂) * (g - 1 / ν₃) * (g - 1 / ν₄) /
        ((g - ν₅ / κ₂) * (g - ν₆ / κ₂)) := Iff.rfl
/-- Backward time-evolution relation for `g` and `gUnder` in $q$-$P(E_6^{(1)})$. -/
def qPainleveE6GRel (κ₁ ν₁ ν₂ ν₃ ν₄ ν₇ ν₈ f g gUnder : K) : Prop :=
  (f * g - 1) * (f * gUnder - 1) / (g * gUnder) =
    (f - ν₁) * (f - ν₂) * (f - ν₃) * (f - ν₄) / ((f - κ₁ / ν₇) * (f - κ₁ / ν₈))
/-- Definitional expansion of `qPainleveE6GRel`. -/
theorem qPainleveE6GRel_def (κ₁ ν₁ ν₂ ν₃ ν₄ ν₇ ν₈ f g gUnder : K) :
    qPainleveE6GRel κ₁ ν₁ ν₂ ν₃ ν₄ ν₇ ν₈ f g gUnder ↔
      (f * g - 1) * (f * gUnder - 1) / (g * gUnder) =
        (f - ν₁) * (f - ν₂) * (f - ν₃) * (f - ν₄) / ((f - κ₁ / ν₇) * (f - κ₁ / ν₈)) := Iff.rfl
/-- Backward-shift coefficient `y (z / q)` of the $q$-$P(E_6^{(1)})$ Lax operator $L_1$. -/
def l1CoeffMinus (q ν₁ ν₂ ν₃ ν₄ f z : K) : K :=
  -(ν₁ - z / q) * (ν₂ - z / q) * (ν₃ - z / q) * (ν₄ - z / q) / (f - z / q)
/-- Definitional expansion of `l1CoeffMinus`. -/
theorem l1CoeffMinus_def (q ν₁ ν₂ ν₃ ν₄ f z : K) : l1CoeffMinus q ν₁ ν₂ ν₃ ν₄ f z =
    -(ν₁ - z / q) * (ν₂ - z / q) * (ν₃ - z / q) * (ν₄ - z / q) / (f - z / q) := (rfl)
/-- Forward-shift coefficient `y (q * z)` of the $q$-$P(E_6^{(1)})$ Lax operator $L_1$. -/
def l1CoeffPlus (q κ₁ ν₇ ν₈ f z : K) : K := -(κ₁ / ν₇ - z) * (κ₁ / ν₈ - z) / (q * (f - z))
/-- Definitional expansion of `l1CoeffPlus`. -/
theorem l1CoeffPlus_def (q κ₁ ν₇ ν₈ f z : K) :
    l1CoeffPlus q κ₁ ν₇ ν₈ f z = -(κ₁ / ν₇ - z) * (κ₁ / ν₈ - z) / (q * (f - z)) := (rfl)
/-- Zero-shift coefficient `y z` of the $q$-$P(E_6^{(1)})$ Lax operator $L_1$. -/
def l1CoeffZero (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g z : K) : K :=
  z * (g * ν₁ - 1) * (g * ν₂ - 1) * (g * ν₃ - 1) * (g * ν₄ - 1) / (g * (f * g - 1) * (g * z - q)) -
    (g * κ₂ / ν₅ - 1) * (g * κ₂ / ν₆ - 1) * κ₁ ^ 2 / (q * f * g * ν₇ * ν₈) +
    (ν₁ - z / q) * (ν₂ - z / q) * (ν₃ - z / q) * (ν₄ - z / q) / (f - z / q) *
      (g / (1 - g * z / q)) + (κ₁ / ν₇ - z) * (κ₁ / ν₈ - z) / (q * (f - z)) * (1 / g - z)
/-- Definitional expansion of `l1CoeffZero`. -/
theorem l1CoeffZero_def (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g z : K) :
    l1CoeffZero q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g z =
      z * (g * ν₁ - 1) * (g * ν₂ - 1) * (g * ν₃ - 1) * (g * ν₄ - 1) /
          (g * (f * g - 1) * (g * z - q)) -
        (g * κ₂ / ν₅ - 1) * (g * κ₂ / ν₆ - 1) * κ₁ ^ 2 / (q * f * g * ν₇ * ν₈) +
        (ν₁ - z / q) * (ν₂ - z / q) * (ν₃ - z / q) * (ν₄ - z / q) / (f - z / q) *
          (g / (1 - g * z / q)) + (κ₁ / ν₇ - z) * (κ₁ / ν₈ - z) / (q * (f - z)) * (1 / g - z) :=
  (rfl)
/-- Evaluation of the $q$-$P(E_6^{(1)})$ Lax operator $L_1$ on `y` at `z`. -/
def l1Eval (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g : K) (y : K → K) (z : K) : K :=
  qDiffEval q (l1CoeffMinus q ν₁ ν₂ ν₃ ν₄ f)
    (l1CoeffZero q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g) (l1CoeffPlus q κ₁ ν₇ ν₈ f) y z
/-- Rewrites `l1Eval` directly as `qDiffEval`. -/
theorem l1Eval_eq_qDiffEval (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g : K) (y : K → K) (z : K) :
    l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g y z = qDiffEval q (l1CoeffMinus q ν₁ ν₂ ν₃ ν₄ f)
      (l1CoeffZero q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g) (l1CoeffPlus q κ₁ ν₇ ν₈ f) y z := (rfl)
/-- Explicit sum expansion of `l1Eval`. -/
theorem l1Eval_def (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g : K) (y : K → K) (z : K) :
    l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g y z =
      l1CoeffMinus q ν₁ ν₂ ν₃ ν₄ f z * y (z / q) +
        l1CoeffZero q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g z * y z +
        l1CoeffPlus q κ₁ ν₇ ν₈ f z * y (q * z) := by rw [l1Eval_eq_qDiffEval, qDiffEval_def]
/-- Evaluation of the time-evolution Lax operator $L_2$ on `(y, yBar)` at `z`. -/
def l2Eval (q f g : K) (y yBar : K → K) (z : K) : K :=
  (1 - f / z) * yBar z + y (q * z) - (1 / g - z) * y z
/-- Definitional expansion of `l2Eval`. -/
theorem l2Eval_def (q f g : K) (y yBar : K → K) (z : K) :
    l2Eval q f g y yBar z = (1 - f / z) * yBar z + y (q * z) - (1 / g - z) * y z := (rfl)
/-- Symmetry of `l1Eval` under exchanging `ν₅` and `ν₆`. -/
theorem l1Eval_swap_nu5_nu6 (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g : K) (y : K → K) (z : K) :
    l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g y z =
      l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₆ ν₅ ν₇ ν₈ f g y z := by
  simp only [l1Eval_def, l1CoeffMinus_def, l1CoeffPlus_def, l1CoeffZero_def]; ring
/-- Symmetry of `l1Eval` under exchanging `ν₇` and `ν₈`. -/
theorem l1Eval_swap_nu7_nu8 (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g : K) (y : K → K) (z : K) :
    l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f g y z =
      l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₈ ν₇ f g y z := by
  simp only [l1Eval_def, l1CoeffMinus_def, l1CoeffPlus_def, l1CoeffZero_def]; ring
/-- Symmetry of `l1Eval` under swapping `ν 0` with `ν i` for any `i : Fin 4`. -/
theorem l1Eval_swap_nu1 (q κ₁ κ₂ : K) (ν : Fin 4 → K) (ν₅ ν₆ ν₇ ν₈ f g : K)
    (y : K → K) (z : K) (i : Fin 4) :
    l1Eval q κ₁ κ₂ (ν 0) (ν 1) (ν 2) (ν 3) ν₅ ν₆ ν₇ ν₈ f g y z =
      l1Eval q κ₁ κ₂ (ν (Equiv.swap 0 i 0)) (ν (Equiv.swap 0 i 1))
        (ν (Equiv.swap 0 i 2)) (ν (Equiv.swap 0 i 3)) ν₅ ν₆ ν₇ ν₈ f g y z := by
  fin_cases i <;>
    simp [Equiv.swap_apply_def, l1Eval_def, l1CoeffMinus_def, l1CoeffPlus_def, l1CoeffZero_def] <;>
    ring

/-- Pure algebraic combined power and $q$-Pochhammer-type gauge identity over any field `K`. -/
theorem qDiffEval_gauge_power_pochhammer {q α β qLam : K} {m P : K → K} {x : K}
    (hm_mul : m (q * x) = qLam * m x) (hm_div : m (x / q) = qLam⁻¹ * m x)
    (hP_mul : (1 - β * x) * P (q * x) = P x) (hP_div : P (x / q) = (1 - α * x) * P x)
    (a b c y : K → K) :
    qDiffEval q a b (fun z ↦ (1 - β * z) * c z) (fun z ↦ m z * P z * y z) x = m x * P x *
      qDiffEval q (fun z ↦ qLam⁻¹ * ((1 - α * z) * a z)) b (fun z ↦ qLam * c z) y x := by
  rw [qDiffEval_def, qDiffEval_def, hm_mul, hm_div, hP_div]
  linear_combination (c x * m x * y (q * x) * qLam) * hP_mul

/-- Algebraic gauge transformation for `P (q * z) = (1 - β * z)⁻¹ * P z` away from poles. -/
theorem qDiffEval_gauge_power_pochhammer_of_inv {q α β qLam : K} (hq : q ≠ 0) (hβ : β = α * q)
    {m P : K → K} {x : K} (hm_mul : m (q * x) = qLam * m x) (hm_div : m (x / q) = qLam⁻¹ * m x)
    (hP_inv : ∀ z, P (q * z) = (1 - β * z)⁻¹ * P z) (hβx : 1 - β * x ≠ 0) (hαx : 1 - α * x ≠ 0)
    (a b c y : K → K) :
    qDiffEval q a b (fun z ↦ (1 - β * z) * c z) (fun z ↦ m z * P z * y z) x = m x * P x *
      qDiffEval q (fun z ↦ qLam⁻¹ * ((1 - α * z) * a z)) b (fun z ↦ qLam * c z) y x := by
  have hP_mul : (1 - β * x) * P (q * x) = P x := by rw [hP_inv x, mul_inv_cancel_left₀ hβx]
  have hP_div : P (x / q) = (1 - α * x) * P x := by
    have h1 := hP_inv (x / q)
    rw [mul_div_cancel₀ x hq, show β * (x / q) = α * x by rw [hβ]; field_simp] at h1
    rw [h1, mul_inv_cancel_left₀ hαx]
  exact qDiffEval_gauge_power_pochhammer hm_mul hm_div hP_mul hP_div a b c y

/-- Solution transfer form of `qDiffEval_gauge_power_pochhammer`. -/
theorem qDiff_gauge_power_pochhammer {q α β qLam : K} {m P : K → K} {x : K}
    (hm_mul : m (q * x) = qLam * m x) (hm_div : m (x / q) = qLam⁻¹ * m x)
    (hP_mul : (1 - β * x) * P (q * x) = P x) (hP_div : P (x / q) = (1 - α * x) * P x)
    {a b c y : K → K}
    (hy : qDiffEval q (fun z ↦ qLam⁻¹ * ((1 - α * z) * a z)) b (fun z ↦ qLam * c z) y x = 0) :
    qDiffEval q a b (fun z ↦ (1 - β * z) * c z) (fun z ↦ m z * P z * y z) x = 0 := by
  rw [qDiffEval_gauge_power_pochhammer hm_mul hm_div hP_mul hP_div, hy, mul_zero]

private lemma qDiffEval_scale_congr {q s z : K} {a₁ b₁ c₁ a₂ b₂ c₂ : K → K}
    (ha : s * a₁ z = a₂ z) (hb : s * b₁ z = b₂ z) (hc : s * c₁ z = c₂ z) (y : K → K) :
    s * qDiffEval q a₁ b₁ c₁ y z = qDiffEval q a₂ b₂ c₂ y z := by
  rw [qDiffEval_def, qDiffEval_def, ← ha, ← hb, ← hc]; ring
private lemma qDiffEval_eq_zero_of_scale {q s z : K} {a₁ b₁ c₁ a₂ b₂ c₂ y : K → K}
    (hy : qDiffEval q a₁ b₁ c₁ y z = 0)
    (ha : s * a₁ z = a₂ z) (hb : s * b₁ z = b₂ z) (hc : s * c₁ z = c₂ z) :
    qDiffEval q a₂ b₂ c₂ y z = 0 := by
  rw [← qDiffEval_scale_congr ha hb hc y, hy, mul_zero]
private lemma qDiffEval_congr_coeffs {q z : K} {a₁ b₁ c₁ a₂ b₂ c₂ : K → K}
    (ha : a₁ z = a₂ z) (hb : b₁ z = b₂ z) (hc : c₁ z = c₂ z) (y : K → K) :
    qDiffEval q a₁ b₁ c₁ y z = qDiffEval q a₂ b₂ c₂ y z := by
  simpa using qDiffEval_scale_congr (s := 1) (by simpa using ha) (by simpa using hb)
    (by simpa using hc) y
private lemma cancel_g1 {g₁ a b n d : K} (hg₁ : g₁ ≠ 0) (hn : a = g₁ * n) (hd : b = g₁ * d) :
    a / b = n / d := by rw [hn, hd, mul_div_mul_left _ _ hg₁]
private lemma prodHalf_mul_inv_add {R A h₄Half prodHalf : K}
    (hR : R ≠ 0) (hh₄ : h₄Half ^ 2 = R) (hprod : prodHalf * h₄Half = A) :
    prodHalf * (h₄Half⁻¹ + h₄Half) = A / R + A := by
  have hh₄_ne : h₄Half ≠ 0 := by rintro rfl; exact hR (by simpa using hh₄.symm)
  rw [mul_add, show prodHalf * h₄Half⁻¹ = A / R by rw [← hh₄, ← hprod]; field_simp, hprod]
private lemma nu8_of_rel {q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ : K}
    (hq : q ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (hν₃ : ν₃ ≠ 0) (hν₄ : ν₄ ≠ 0)
    (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = q * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈)) :
    ν₈ = κ₁ ^ 2 * κ₂ ^ 2 / (q * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇)) := by
  have hd : q * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇) ≠ 0 :=
    mul_ne_zero hq (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hν₁ hν₂) hν₃) hν₄) hν₅) hν₆) hν₇)
  exact eq_div_of_mul_eq hd (by linear_combination -hrel)
private lemma prod_swap_fin4 (ν : Fin 4 → K) (i : Fin 4) :
    ν i * ν (Equiv.swap 0 i 1) * ν (Equiv.swap 0 i 2) * ν (Equiv.swap 0 i 3) =
      ν 0 * ν 1 * ν 2 * ν 3 := by fin_cases i <;> dsimp [Equiv.swap_apply_def] <;> ring

private lemma field_qHeun_of_qDiff {qHalf h₁ h₂ h₃ h₄Half l₁ l₂ l₃ E prodHalf α β qLam s : K}
    {m P : K → K} {x : K} (hm_mul : m (qHalf ^ 2 * x) = qLam * m x)
    (hm_div : m (x / qHalf ^ 2) = qLam⁻¹ * m x) (hP_mul : (1 - β * x) * P (qHalf ^ 2 * x) = P x)
    (hP_div : P (x / qHalf ^ 2) = (1 - α * x) * P x) (cU0 : K → K) {aY bY cY y : K → K}
    (ha : qLam⁻¹ * ((1 - α * x) * ((x - h₁ * qHalf) * (x - h₂ * qHalf) * (x - h₃ * qHalf))) =
      s * aY x)
    (hb : -(qHalf + qHalf⁻¹) * x ^ 3 + (h₁ + h₂ + h₃ + l₁ + l₂ + l₃) * x ^ 2 - E * x +
      prodHalf * (h₄Half⁻¹ + h₄Half) = s * bY x)
    (hc0 : qLam * cU0 x = s * cY x)
    (hc : (1 - β * x) * cU0 x = (x - l₁ * qHalf⁻¹) * (x - l₂ * qHalf⁻¹) * (x - l₃ * qHalf⁻¹))
    (hy : qDiffEval (qHalf ^ 2) aY bY cY y x = 0) :
    qHeunE6Eval qHalf h₁ h₂ h₃ h₄Half l₁ l₂ l₃ E prodHalf (fun z ↦ m z * P z * y z) x = 0 := by
  rw [qHeunE6Eval_eq_qDiffEval]
  have hg := qDiffEval_gauge_power_pochhammer hm_mul hm_div hP_mul hP_div
    (fun z ↦ (z - h₁ * qHalf) * (z - h₂ * qHalf) * (z - h₃ * qHalf))
    (fun z ↦ -(qHalf + qHalf⁻¹) * z ^ 3 + (h₁ + h₂ + h₃ + l₁ + l₂ + l₃) * z ^ 2 -
      E * z + prodHalf * (h₄Half⁻¹ + h₄Half)) cU0 y
  rw [qDiffEval_def] at hg hy ⊢
  rw [← hc, hg, qDiffEval_def, ha, hb, hc0]
  linear_combination (m x * P x * s) * hy
private lemma field_qHeun_div_of_qDiff {qHalf h₁ h₂ h₃ h₄Half l₁ l₂ l₃ E prodHalf ν₁ qLam s : K}
    {m P aY bY cY y : K → K} {x : K} (hm_mul : m (qHalf ^ 2 * x) = qLam * m x)
    (hm_div : m (x / qHalf ^ 2) = qLam⁻¹ * m x) (hP_mul : (1 - x / ν₁) * P (qHalf ^ 2 * x) = P x)
    (hP_div : P (x / qHalf ^ 2) = (1 - x / (qHalf ^ 2 * ν₁)) * P x)
    (hy : qDiffEval (qHalf ^ 2) aY bY cY y x = 0) (cU0 : K → K)
    (ha : qLam⁻¹ * ((1 - (1 / (qHalf ^ 2 * ν₁)) * x) *
        ((x - h₁ * qHalf) * (x - h₂ * qHalf) * (x - h₃ * qHalf))) = s * aY x)
    (hb : -(qHalf + qHalf⁻¹) * x ^ 3 + (h₁ + h₂ + h₃ + l₁ + l₂ + l₃) * x ^ 2 - E * x +
      prodHalf * (h₄Half⁻¹ + h₄Half) = s * bY x)
    (hc0 : qLam * cU0 x = s * cY x)
    (hc : (1 - (1 / ν₁) * x) * cU0 x =
      (x - l₁ * qHalf⁻¹) * (x - l₂ * qHalf⁻¹) * (x - l₃ * qHalf⁻¹)) :
    qHeunE6Eval qHalf h₁ h₂ h₃ h₄Half l₁ l₂ l₃ E prodHalf (fun z ↦ m z * P z * y z) x = 0 := by
  have h1 : 1 - (1 / ν₁) * x = 1 - x / ν₁ := by ring
  have h2 : 1 - (1 / (qHalf ^ 2 * ν₁)) * x = 1 - x / (qHalf ^ 2 * ν₁) := by ring
  exact field_qHeun_of_qDiff hm_mul hm_div (h1.symm ▸ hP_mul) (h2.symm ▸ hP_div)
    cU0 ha hb hc0 hc hy

private lemma cpow_half_mul_eq {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r)
    (hab : a * b = r ^ 2) : ((a : ℂ) ^ (1 / 2 : ℂ)) * ((b : ℂ) ^ (1 / 2 : ℂ)) = (r : ℂ) := by
  rw [← Complex.mul_cpow_ofReal_nonneg ha.le hb.le (1 / 2 : ℂ), ← Complex.ofReal_mul, hab]
  have h : (((r ^ 2 : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) = (r : ℂ) := by
    rw [← Complex.ofReal_cpow (sq_nonneg r), ← Real.sqrt_eq_rpow, Real.sqrt_sq hr]
  simpa using h
private lemma cpow_half_sq {r : ℝ} (hr : 0 < r) : (((r : ℝ) : ℂ) ^ (1 / 2 : ℂ)) ^ 2 = (r : ℂ) := by
  rw [sq]; exact cpow_half_mul_eq hr hr hr.le (sq r).symm
private lemma ne0 {r : ℝ} (hr : 0 < r) : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
private lemma qHalf_norm {qHalf : ℝ} (hqHalf : 0 < qHalf) (hq_lt : qHalf < 1) :
    ‖(qHalf : ℂ) ^ 2‖ < 1 ∧ (qHalf : ℂ) ^ 2 ≠ 0 :=
  ⟨by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hqHalf.le]
      exact pow_lt_one₀ hqHalf.le hq_lt two_ne_zero, pow_ne_zero 2 (ne0 hqHalf)⟩

private lemma complex_prodHalf_eq {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ : ℝ} (m : ℕ)
    (hqHalf : 0 < qHalf) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hν₃ : 0 < ν₃) (hν₄ : 0 < ν₄) (hν₅ : 0 < ν₅) (hν₆ : 0 < ν₆) (hν₇ : 0 < ν₇) (hν₈ : 0 < ν₈)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈)) :
    ((((qHalf ^ 2) ^ m * ν₁ * ν₂ * ν₃ * ν₄ * κ₁ ^ 2 / (ν₇ * ν₈) : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
        (((ν₅ / ν₆ : ℝ) : ℂ) ^ (1 / 2 : ℂ)) =
      (qHalf : ℂ) ^ (m + 1) * ν₁ * ν₂ * ν₃ * ν₄ * ν₅ / κ₂ := by
  rw [cpow_half_mul_eq (r := qHalf ^ (m + 1) * ν₁ * ν₂ * ν₃ * ν₄ * ν₅ / κ₂)
    (by positivity) (by positivity) (by positivity) (by
      rw [eq_div_of_mul_eq (pow_ne_zero 2 hκ₂.ne') hrel]; field_simp
      have hp : (qHalf ^ 2) ^ m * qHalf ^ 2 = (qHalf ^ (m + 1)) ^ 2 := by
        rw [← pow_succ, pow_right_comm]
      linear_combination (ν₁ ^ 2 * ν₂ ^ 2 * ν₃ ^ 2 * ν₄ ^ 2 * ν₅ ^ 2) * hp)]
  push_cast; rfl
private lemma complex_cpow_shifts {qHalf : ℝ} (hqHalf : 0 < qHalf) (z : ℂ)
    {lam qLam : ℂ} (hlam : ((qHalf : ℂ) ^ 2) ^ lam = qLam) :
    (((qHalf : ℂ) ^ 2 * z) ^ lam = qLam * z ^ lam) ∧
      ((z / (qHalf : ℂ) ^ 2) ^ lam = qLam⁻¹ * z ^ lam) := by
  have hq : 0 < qHalf ^ 2 := sq_pos_of_pos hqHalf
  refine ⟨?_, ?_⟩
  · simpa only [Complex.ofReal_pow, hlam] using cpow_shift_mul hq z lam
  · simpa only [Complex.ofReal_pow, hlam] using cpow_shift_div hq z lam
private lemma complex_poch_shifts_div {qHalf : ℝ} (hqHalf : 0 < qHalf) (hq_lt : qHalf < 1)
    (ν₁ z : ℂ) :
    (1 - z / ν₁) *
        TauCeti.qPochhammerInf (((qHalf : ℂ) ^ 2 * z) / ν₁) ((qHalf : ℂ) ^ 2) =
      TauCeti.qPochhammerInf (z / ν₁) ((qHalf : ℂ) ^ 2) ∧
    TauCeti.qPochhammerInf ((z / (qHalf : ℂ) ^ 2) / ν₁) ((qHalf : ℂ) ^ 2) =
      (1 - z / ((qHalf : ℂ) ^ 2 * ν₁)) *
        TauCeti.qPochhammerInf (z / ν₁) ((qHalf : ℂ) ^ 2) := by
  obtain ⟨hq_norm, hq_ne⟩ := qHalf_norm hqHalf hq_lt
  have hm := qPochhammerInf_shift_mul hq_norm (1 / ((qHalf : ℂ) ^ 2 * ν₁)) z
  have hd := qPochhammerInf_shift_div hq_norm hq_ne (1 / ((qHalf : ℂ) ^ 2 * ν₁)) z
  have h1 : 1 / ((qHalf : ℂ) ^ 2 * ν₁) * (qHalf : ℂ) ^ 2 = 1 / ν₁ := by
    have := ne0 hqHalf; field_simp
  rw [h1, one_div_mul_eq_div, one_div_mul_eq_div] at hm
  rw [h1, one_div_mul_eq_div, one_div_mul_eq_div, one_div_mul_eq_div] at hd
  exact ⟨hm, hd⟩
private lemma complex_poch_shifts_mul {qHalf : ℝ} (hqHalf : 0 < qHalf) (hq_lt : qHalf < 1)
    (ν₁ z : ℂ) :
    (1 - (qHalf : ℂ) ^ 2 * z / ν₁) *
        TauCeti.qPochhammerInf ((qHalf : ℂ) ^ 2 * ((qHalf : ℂ) ^ 2 * z) / ν₁)
          ((qHalf : ℂ) ^ 2) =
      TauCeti.qPochhammerInf ((qHalf : ℂ) ^ 2 * z / ν₁) ((qHalf : ℂ) ^ 2) ∧
    TauCeti.qPochhammerInf ((qHalf : ℂ) ^ 2 * (z / (qHalf : ℂ) ^ 2) / ν₁)
        ((qHalf : ℂ) ^ 2) =
      (1 - z / ν₁) *
        TauCeti.qPochhammerInf ((qHalf : ℂ) ^ 2 * z / ν₁) ((qHalf : ℂ) ^ 2) := by
  obtain ⟨hq_norm, hq_ne⟩ := qHalf_norm hqHalf hq_lt
  have hm := qPochhammerInf_shift_mul hq_norm (1 / ν₁) z
  have hd := qPochhammerInf_shift_div hq_norm hq_ne (1 / ν₁) z
  refine ⟨?_, ?_⟩
  · simpa only [one_div, inv_mul_eq_div, div_mul_eq_mul_div] using hm
  · simpa only [one_div, inv_mul_eq_div, div_mul_eq_mul_div] using hd

/-- Blown-up $q$-difference operator at $P_5 = (0, \nu_5 / \kappa_2)$ before setting `g₁ = 0`. -/
def e6P5BlowupEval (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ : K) (y : K → K) (z : K) : K :=
  q * z * qDiffEval q (l1CoeffMinus q ν₁ ν₂ ν₃ ν₄ (f₁ * g₁))
    (fun t ↦ t * ((g₁ + ν₅ / κ₂) * ν₁ - 1) * ((g₁ + ν₅ / κ₂) * ν₂ - 1) *
        ((g₁ + ν₅ / κ₂) * ν₃ - 1) * ((g₁ + ν₅ / κ₂) * ν₄ - 1) /
        ((g₁ + ν₅ / κ₂) * (f₁ * g₁ * (g₁ + ν₅ / κ₂) - 1) * ((g₁ + ν₅ / κ₂) * t - q)) -
      κ₂ / ν₅ * ((g₁ + ν₅ / κ₂) * κ₂ / ν₆ - 1) * κ₁ ^ 2 / (q * f₁ * (g₁ + ν₅ / κ₂) * ν₇ * ν₈) +
      (ν₁ - t / q) * (ν₂ - t / q) * (ν₃ - t / q) * (ν₄ - t / q) / (f₁ * g₁ - t / q) *
        ((g₁ + ν₅ / κ₂) / (1 - (g₁ + ν₅ / κ₂) * t / q)) +
      (κ₁ / ν₇ - t) * (κ₁ / ν₈ - t) / (q * (f₁ * g₁ - t)) * (1 / (g₁ + ν₅ / κ₂) - t))
    (l1CoeffPlus q κ₁ ν₇ ν₈ (f₁ * g₁)) y z

/-- Evaluates the $P_5$ blow-up limit operator at `g₁ = 0` on `y` at `z`. -/
def e6P5YEval (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ : K) (y : K → K) (z : K) : K :=
  qDiffEval q (fun t ↦ (q * ν₁ - t) * (q * ν₂ - t) * (q * ν₃ - t) * (q * ν₄ - t) / q ^ 2)
    (fun t ↦ -(κ₁ ^ 2 * κ₂ ^ 2 * (ν₅ - ν₆)) / (f₁ * ν₅ ^ 2 * ν₆ * ν₇ * ν₈) * t +
      (κ₁ / ν₇ - t) * (κ₁ / ν₈ - t) * t - κ₂ * (κ₁ / ν₇ - t) * (κ₁ / ν₈ - t) / ν₅ +
      ν₅ * (q * ν₁ - t) * (q * ν₂ - t) * (q * ν₃ - t) * (q * ν₄ - t) / (q * (-κ₂ * q + ν₅ * t)) -
      (-κ₂ + ν₁ * ν₅) * (-κ₂ + ν₂ * ν₅) * (-κ₂ + ν₃ * ν₅) * (-κ₂ + ν₄ * ν₅) * q * t ^ 2 /
        (κ₂ ^ 2 * ν₅ * (-κ₂ * q + ν₅ * t))) (fun t ↦ (κ₁ / ν₇ - t) * (κ₁ / ν₈ - t)) y z

/-- Intermediate $q$-difference operator at $P_5$ after the infinite $q$-Pochhammer shift. -/
def e6P5YTildeEval (qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ : K) (yTilde : K → K) (z : K) : K :=
  qDiffEval (qHalf ^ 2)
    (fun t ↦ ν₁ / qHalf * (qHalf ^ 2 * ν₂ - t) * (qHalf ^ 2 * ν₃ - t) * (qHalf ^ 2 * ν₄ - t))
    (fun t ↦ qHalf * (-qHalf ^ 4 * ν₁ * ν₂ * ν₃ * ν₄ * ν₅ / κ₂ - κ₁ ^ 2 * κ₂ / (ν₅ * ν₇ * ν₈) +
      (qHalf ^ 2 * ν₁ * ν₂ * ν₃ * ν₅ / κ₂ + qHalf ^ 2 * ν₁ * ν₂ * ν₄ * ν₅ / κ₂ +
        qHalf ^ 2 * ν₁ * ν₃ * ν₄ * ν₅ / κ₂ + qHalf ^ 2 * ν₂ * ν₃ * ν₄ * ν₅ / κ₂ -
        qHalf ^ 2 * ν₁ * ν₂ * ν₃ * ν₄ * ν₅ ^ 2 / κ₂ ^ 2 + κ₁ * κ₂ / (ν₅ * ν₇) +
        κ₁ * κ₂ / (ν₅ * ν₈) + κ₁ ^ 2 / (ν₇ * ν₈) + κ₁ ^ 2 * κ₂ ^ 2 / (f₁ * ν₅ ^ 2 * ν₇ * ν₈) -
        κ₁ ^ 2 * κ₂ ^ 2 / (f₁ * ν₅ * ν₆ * ν₇ * ν₈)) * t -
      (ν₁ + ν₂ + ν₃ + ν₄ + κ₁ / ν₇ + κ₁ / ν₈) * t ^ 2 + (1 + 1 / qHalf ^ 2) * t ^ 3))
    (fun t ↦ qHalf / ν₁ * (ν₁ - t) * (κ₁ / ν₇ - t) * (κ₁ / ν₈ - t)) yTilde z

/-- Accessory parameter `E` of the $P_5$ $q$-Heun equation. -/
def e6P5E (qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ : K) : K :=
  qHalf ^ 3 * (ν₁ * ν₂ * ν₃ * ν₄ * (ν₆ / ν₅ - 1) * (1 / f₁ + ν₅ ^ 2 / κ₂ ^ 2) +
    ν₁ * ν₂ * ν₃ * ν₄ * ν₅ / κ₂ * (1 / ν₁ + 1 / ν₂ + 1 / ν₃ + 1 / ν₄) +
    κ₂ / (qHalf ^ 2 * ν₅) * (κ₁ / ν₇ + κ₁ / ν₈))

/-- Substituting `(f, g) = (f₁ * g₁, g₁ + ν₅ / κ₂)` for `g₁ ≠ 0` cancels `g₁` in `l1Eval`. -/
theorem e6_P5_blowup_eq {q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ z : K}
    (hκ₂ : κ₂ ≠ 0) (hν₅ : ν₅ ≠ 0) (hg₁ : g₁ ≠ 0) (y : K → K) :
    q * z * l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ (f₁ * g₁) (g₁ + ν₅ / κ₂) y z =
      e6P5BlowupEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ y z := by
  rw [l1Eval_eq_qDiffEval, e6P5BlowupEval]; congr 1; refine qDiffEval_congr_coeffs rfl ?_ rfl y
  rw [l1CoeffZero_def]; congr 2; congr 1; exact cancel_g1 hg₁ (by field_simp; ring) (by ring)

/-- Evaluating `e6P5BlowupEval` at `g₁ = 0` yields `e6P5YEval`. -/
theorem e6_P5_blowup_at_zero {q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ z : K}
    (hq : q ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hf₁ : f₁ ≠ 0) (hz : z ≠ 0) (hden : ν₅ * z - q * κ₂ ≠ 0) (y : K → K) :
    e6P5BlowupEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ 0 y z =
      e6P5YEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ y z := by
  rw [e6P5BlowupEval, e6P5YEval]; refine qDiffEval_scale_congr ?_ ?_ ?_ y
  · simp only [l1CoeffMinus_def, mul_zero, zero_sub]; field_simp
  · simp only [mul_zero, zero_mul, zero_add, zero_sub]; field_simp (disch := grind); ring
  · simp only [l1CoeffPlus_def, mul_zero, zero_sub]; field_simp

/-- Pure algebraic $q$-Pochhammer gauge step at $P_5$. -/
theorem e6_P5_yTilde_eq {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ z : K}
    (hqHalf : qHalf ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0)
    (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0) (hf₁ : f₁ ≠ 0) (hden : ν₅ * z - qHalf ^ 2 * κ₂ ≠ 0)
    {P y : K → K} (hP_mul : (1 - z / ν₁) * P (qHalf ^ 2 * z) = P z)
    (hP_div : P (z / qHalf ^ 2) = (1 - z / (qHalf ^ 2 * ν₁)) * P z)
    (hy : e6P5YEval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ y z = 0) :
    e6P5YTildeEval qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ (fun t ↦ P t * y t) z = 0 := by
  rw [e6P5YEval] at hy; rw [e6P5YTildeEval, qDiffEval_mul_factor]
  refine qDiffEval_eq_zero_of_scale hy (s := qHalf * P z) ?_ ?_ ?_
  · rw [hP_div]; field_simp
  · field_simp (disch := grind); ring
  · rw [← hP_mul]; field_simp

/-- Consistency of the square-root product parameter at $P_5$ with the $q$-Heun parameters. -/
theorem e6_P5_prodHalf_sq {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ h₄Half prodHalf : K}
    (hqHalf : qHalf ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0)
    (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₄ : h₄Half ^ 2 = qHalf ^ 2 * ν₅ / ν₆)
    (hprod : prodHalf * h₄Half = qHalf ^ 5 * ν₁ * ν₂ * ν₃ * ν₄ * ν₅ / κ₂) :
    prodHalf ^ 2 = (qHalf * ν₁) * (qHalf * κ₁ / ν₇) * (qHalf * κ₁ / ν₈) *
      (qHalf * ν₂) * (qHalf * ν₃) * (qHalf * ν₄) := by
  have hsq : prodHalf ^ 2 * (qHalf ^ 2 * ν₅ / ν₆) =
      (qHalf ^ 5 * ν₁ * ν₂ * ν₃ * ν₄ * ν₅ / κ₂) ^ 2 := by rw [← hh₄, ← mul_pow, hprod]
  refine mul_right_cancel₀ (div_ne_zero (mul_ne_zero (pow_ne_zero 2 hqHalf) hν₅) hν₆) ?_
  rw [hsq, show (qHalf * ν₁) * (qHalf * κ₁ / ν₇) * (qHalf * κ₁ / ν₈) * (qHalf * ν₂) *
      (qHalf * ν₃) * (qHalf * ν₄) = qHalf ^ 6 * ν₁ * ν₂ * ν₃ * ν₄ * κ₁ ^ 2 / (ν₇ * ν₈) by ring,
    eq_div_of_mul_eq (pow_ne_zero 2 hκ₂) hrel]; field_simp

/-- Algebraic reduction of `e6P5YEval` to `qHeunE6Eval` over any field `K`. -/
theorem e6_P5_eq_qHeun {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ h₄Half prodHalf z : K}
    (hqHalf : qHalf ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0)
    (hν₃ : ν₃ ≠ 0) (hν₄ : ν₄ ≠ 0) (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hf₁ : f₁ ≠ 0) (hden : ν₅ * z - qHalf ^ 2 * κ₂ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₄ : h₄Half ^ 2 = qHalf ^ 2 * ν₅ / ν₆)
    (hprod : prodHalf * h₄Half = qHalf ^ 5 * ν₁ * ν₂ * ν₃ * ν₄ * ν₅ / κ₂) {m P y : K → K}
    (hm_mul : m (qHalf ^ 2 * z) = (qHalf / ν₁) * m z)
    (hm_div : m (z / qHalf ^ 2) = (qHalf / ν₁)⁻¹ * m z)
    (hP_mul : (1 - z / ν₁) * P (qHalf ^ 2 * z) = P z)
    (hP_div : P (z / qHalf ^ 2) = (1 - z / (qHalf ^ 2 * ν₁)) * P z)
    (hy : e6P5YEval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ y z = 0) :
    qHeunE6Eval qHalf (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄) h₄Half
      (qHalf * ν₁) (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
      (e6P5E qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁) prodHalf (fun t ↦ m t * P t * y t) z = 0 := by
  refine field_qHeun_div_of_qDiff (s := -qHalf) hm_mul hm_div hP_mul hP_div hy
    (fun t ↦ -ν₁ * ((κ₁ / ν₇ - t) * (κ₁ / ν₈ - t)))
    (by field_simp; ring) ?_ (by field_simp) (by field_simp; ring)
  rw [e6P5E, prodHalf_mul_inv_add (div_ne_zero (mul_ne_zero (pow_ne_zero 2 hqHalf) hν₅) hν₆)
    hh₄ hprod, nu8_of_rel (pow_ne_zero 2 hqHalf) hν₁ hν₂ hν₃ hν₄ hν₅ hν₆ hν₇ hrel]
  field_simp (disch := grind); ring

/-- Reduction of `e6P5YEval` on `ℂ` via `w ↦ w ^ lam * (w / ν₁; q)_∞ * y w` for arbitrary nonzero
complex parameters and `0 < qHalf < 1`. -/
theorem e6_P5_eq_qHeun_cpow {qHalf : ℝ} (hqHalf : 0 < qHalf) (hq_lt : qHalf < 1)
    {κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ h₄Half prodHalf lam z : ℂ}
    (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (hν₃ : ν₃ ≠ 0) (hν₄ : ν₄ ≠ 0)
    (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0) (hf₁ : f₁ ≠ 0)
    (hden : ν₅ * z - (qHalf : ℂ) ^ 2 * κ₂ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = (qHalf : ℂ) ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₄ : h₄Half ^ 2 = (qHalf : ℂ) ^ 2 * ν₅ / ν₆)
    (hprod : prodHalf * h₄Half = (qHalf : ℂ) ^ 5 * ν₁ * ν₂ * ν₃ * ν₄ * ν₅ / κ₂)
    (hlam : ((qHalf : ℂ) ^ 2) ^ lam = (qHalf : ℂ) / ν₁) {y : ℂ → ℂ}
    (hy : e6P5YEval ((qHalf : ℂ) ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ y z = 0) :
    qHeunE6Eval (qHalf : ℂ) (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄) h₄Half
      (qHalf * ν₁) (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
      (e6P5E (qHalf : ℂ) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁) prodHalf
      (fun w ↦ w ^ lam * TauCeti.qPochhammerInf (w / ν₁) ((qHalf : ℂ) ^ 2) * y w) z = 0 := by
  obtain ⟨hm_mul, hm_div⟩ := complex_cpow_shifts hqHalf z hlam
  obtain ⟨hP_mul, hP_div⟩ := complex_poch_shifts_div hqHalf hq_lt ν₁ z
  exact e6_P5_eq_qHeun (ne0 hqHalf) hκ₁ hκ₂ hν₁ hν₂ hν₃ hν₄ hν₅ hν₆ hν₇ hν₈ hf₁ hden hrel hh₄
    hprod hm_mul hm_div hP_mul hP_div hy

/-- Complex specialization of `e6_P5_eq_qHeun` for `0 < qHalf < 1` and positive real parameters. -/
theorem e6_P5_eq_qHeun_complex {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ : ℝ}
    (hqHalf : 0 < qHalf) (hq_lt : qHalf < 1) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hν₁ : 0 < ν₁)
    (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃) (hν₄ : 0 < ν₄) (hν₅ : 0 < ν₅) (hν₆ : 0 < ν₆)
    (hν₇ : 0 < ν₇) (hν₈ : 0 < ν₈) {f₁ lam z : ℂ} (hf₁ : f₁ ≠ 0)
    (hden : (ν₅ : ℂ) * z - (qHalf : ℂ) ^ 2 * κ₂ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hlam : ((qHalf : ℂ) ^ 2) ^ lam = (qHalf : ℂ) / ν₁) {y : ℂ → ℂ}
    (hy : e6P5YEval ((qHalf : ℂ) ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ y z = 0) :
    qHeunE6Eval (qHalf : ℂ) (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄)
      (((qHalf ^ 2 * ν₅ / ν₆ : ℝ) : ℂ) ^ (1 / 2 : ℂ))
      (qHalf * ν₁) (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
      (e6P5E (qHalf : ℂ) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁)
      ((((qHalf ^ 2) ^ 3 * ν₁ * ν₂ * ν₃ * ν₄ * κ₁ ^ 2 / (ν₇ * ν₈) : ℝ) : ℂ) ^ (1 / 2 : ℂ))
      (fun w ↦ w ^ lam * TauCeti.qPochhammerInf (w / ν₁) ((qHalf : ℂ) ^ 2) * y w) z = 0 := by
  have hr : ((((qHalf ^ 2) ^ 3 * ν₁ * ν₂ * ν₃ * ν₄ * κ₁ ^ 2 / (ν₇ * ν₈) : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
      (((qHalf ^ 2 * ν₅ / ν₆ : ℝ) : ℂ) ^ (1 / 2 : ℂ)) =
      (qHalf : ℂ) ^ 5 * ν₁ * ν₂ * ν₃ * ν₄ * ν₅ / κ₂ := by
    rw [cpow_half_mul_eq (r := qHalf ^ 5 * ν₁ * ν₂ * ν₃ * ν₄ * ν₅ / κ₂) (by positivity)
      (by positivity) (by positivity)
      (by rw [eq_div_of_mul_eq (pow_ne_zero 2 hκ₂.ne') hrel]; field_simp)]
    push_cast; rfl
  exact e6_P5_eq_qHeun_cpow hqHalf hq_lt (ne0 hκ₁) (ne0 hκ₂) (ne0 hν₁) (ne0 hν₂) (ne0 hν₃)
    (ne0 hν₄) (ne0 hν₅) (ne0 hν₆) (ne0 hν₇) (ne0 hν₈) hf₁ hden (by exact_mod_cast hrel)
    (by exact_mod_cast cpow_half_sq (by positivity : 0 < qHalf ^ 2 * ν₅ / ν₆)) hr hlam hy

/-- Blow-up identity at $P_6 = (0, \nu_6 / \kappa_2)$ via $\nu_5 \leftrightarrow \nu_6$ symmetry. -/
theorem e6_P6_blowup_eq {q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ z : K}
    (hκ₂ : κ₂ ≠ 0) (hν₆ : ν₆ ≠ 0) (hg₁ : g₁ ≠ 0) (y : K → K) :
    q * z * l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ (f₁ * g₁) (g₁ + ν₆ / κ₂) y z =
      e6P5BlowupEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₆ ν₅ ν₇ ν₈ f₁ g₁ y z := by
  rw [l1Eval_swap_nu5_nu6]; exact e6_P5_blowup_eq hκ₂ hν₆ hg₁ y

/-- Algebraic reduction of the $P_6$ blow-up limit equation to `qHeunE6Eval`. -/
theorem e6_P6_eq_qHeun {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ h₄Half prodHalf z : K}
    (hqHalf : qHalf ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0)
    (hν₃ : ν₃ ≠ 0) (hν₄ : ν₄ ≠ 0) (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hf₁ : f₁ ≠ 0) (hden : ν₆ * z - qHalf ^ 2 * κ₂ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₄ : h₄Half ^ 2 = qHalf ^ 2 * ν₆ / ν₅)
    (hprod : prodHalf * h₄Half = qHalf ^ 5 * ν₁ * ν₂ * ν₃ * ν₄ * ν₆ / κ₂) {m P y : K → K}
    (hm_mul : m (qHalf ^ 2 * z) = (qHalf / ν₁) * m z)
    (hm_div : m (z / qHalf ^ 2) = (qHalf / ν₁)⁻¹ * m z)
    (hP_mul : (1 - z / ν₁) * P (qHalf ^ 2 * z) = P z)
    (hP_div : P (z / qHalf ^ 2) = (1 - z / (qHalf ^ 2 * ν₁)) * P z)
    (hy : e6P5YEval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₆ ν₅ ν₇ ν₈ f₁ y z = 0) :
    qHeunE6Eval qHalf (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄) h₄Half
      (qHalf * ν₁) (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
      (e6P5E qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₆ ν₅ ν₇ ν₈ f₁) prodHalf (fun t ↦ m t * P t * y t) z = 0 :=
  e6_P5_eq_qHeun hqHalf hκ₁ hκ₂ hν₁ hν₂ hν₃ hν₄ hν₆ hν₅ hν₇ hν₈ hf₁ hden
    (by linear_combination hrel) hh₄ hprod hm_mul hm_div hP_mul hP_div hy

/-- Reduction of the $P_6$ blow-up equation on `ℂ` via `w ↦ w ^ lam * (w / ν₁; q)_∞ * y w` for
arbitrary nonzero complex parameters and `0 < qHalf < 1`. -/
theorem e6_P6_eq_qHeun_cpow {qHalf : ℝ} (hqHalf : 0 < qHalf) (hq_lt : qHalf < 1)
    {κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ h₄Half prodHalf lam z : ℂ}
    (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (hν₃ : ν₃ ≠ 0) (hν₄ : ν₄ ≠ 0)
    (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0) (hf₁ : f₁ ≠ 0)
    (hden : ν₆ * z - (qHalf : ℂ) ^ 2 * κ₂ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = (qHalf : ℂ) ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₄ : h₄Half ^ 2 = (qHalf : ℂ) ^ 2 * ν₆ / ν₅)
    (hprod : prodHalf * h₄Half = (qHalf : ℂ) ^ 5 * ν₁ * ν₂ * ν₃ * ν₄ * ν₆ / κ₂)
    (hlam : ((qHalf : ℂ) ^ 2) ^ lam = (qHalf : ℂ) / ν₁) {y : ℂ → ℂ}
    (hy : e6P5YEval ((qHalf : ℂ) ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₆ ν₅ ν₇ ν₈ f₁ y z = 0) :
    qHeunE6Eval (qHalf : ℂ) (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄) h₄Half
      (qHalf * ν₁) (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
      (e6P5E (qHalf : ℂ) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₆ ν₅ ν₇ ν₈ f₁) prodHalf
      (fun w ↦ w ^ lam * TauCeti.qPochhammerInf (w / ν₁) ((qHalf : ℂ) ^ 2) * y w) z = 0 :=
  e6_P5_eq_qHeun_cpow hqHalf hq_lt hκ₁ hκ₂ hν₁ hν₂ hν₃ hν₄ hν₆ hν₅ hν₇ hν₈ hf₁ hden
    (by linear_combination hrel) hh₄ hprod hlam hy

/-- Blown-up $q$-difference operator at $P_7 = (\kappa_1 / \nu_7, 0)$ with `1 / g₁` poles
cancelled before setting `g₁ = 0`. -/
def e6P7BlowupEval (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ : K) (y : K → K) (z : K) : K :=
  qDiffEval q (l1CoeffMinus q ν₁ ν₂ ν₃ ν₄ (f₁ * g₁ + κ₁ / ν₇))
    (fun t ↦ t * (q * (ν₁ * (g₁ * ν₂ - 1) * (g₁ * ν₃ - 1) * (g₁ * ν₄ - 1) -
          ν₂ * (g₁ * ν₃ - 1) * (g₁ * ν₄ - 1) + ν₃ * (g₁ * ν₄ - 1) - ν₄) -
        ((f₁ * g₁ + κ₁ / ν₇) * (g₁ * t - q) - t)) /
        (q * ((f₁ * g₁ + κ₁ / ν₇) * g₁ - 1) * (g₁ * t - q)) +
      κ₁ * (f₁ * ν₇ - κ₁ * (κ₂ / ν₅ * (g₁ * κ₂ / ν₆ - 1) - κ₂ / ν₆)) /
        (q * (f₁ * g₁ + κ₁ / ν₇) * ν₇ * ν₈) +
      (ν₁ - t / q) * (ν₂ - t / q) * (ν₃ - t / q) * (ν₄ - t / q) /
        (f₁ * g₁ + κ₁ / ν₇ - t / q) * (g₁ / (1 - g₁ * t / q)) -
      (κ₁ / ν₈ - t) * ((κ₁ / ν₇ - t) * t + f₁) / (q * (f₁ * g₁ + κ₁ / ν₇ - t)))
    (l1CoeffPlus q κ₁ ν₇ ν₈ (f₁ * g₁ + κ₁ / ν₇)) y z
/-- Evaluates the $P_7$ blow-up limit operator at `g₁ = 0` on `y` at `z`. -/
def e6P7YEval (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ : K) (y : K → K) (z : K) : K :=
  qDiffEval q
    (fun t ↦ (q * ν₁ - t) * (q * ν₂ - t) * (q * ν₃ - t) * (q * ν₄ - t) /
      (q ^ 3 * (t - q * κ₁ / ν₇)))
    (fun t ↦ κ₁ ^ 2 * q * (-κ₂ * (ν₅ + ν₆) + ν₅ * ν₆ * (1 - ν₈ / ν₇) * t) /
        (q ^ 2 * ν₅ * ν₆ * ν₇ * ν₈ * (t - κ₁ / ν₇)) +
      t * (f₁ * q * (ν₇ - ν₈) + ν₈ * t * ((q + 1) * t - q * (ν₁ + ν₂ + ν₃ + ν₄))) /
        (q ^ 2 * ν₈ * (t - κ₁ / ν₇)) +
      κ₁ * t * (κ₂ * q * (ν₅ + ν₆) * ν₇ +
          ν₅ * ν₆ * (-(q * ν₇ + ν₈) * t + q * (ν₁ + ν₂ + ν₃ + ν₄) * ν₈)) /
        (q ^ 2 * ν₅ * ν₆ * ν₇ * ν₈ * (t - κ₁ / ν₇))) (fun t ↦ (t - κ₁ / ν₈) / q) y z
/-- Evaluates the $P_7$ operator after substituting `yTilde z = y z / (z - κ₁ / ν₇)`. -/
def e6P7YTildeEval (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ : K) (yTilde : K → K) (z : K) : K :=
  qDiffEval q (fun t ↦ (q * ν₁ - t) * (q * ν₂ - t) * (q * ν₃ - t) * (q * ν₄ - t) / q ^ 4)
    (fun t ↦ κ₁ ^ 2 * q * (-κ₂ * (ν₅ + ν₆) + ν₅ * ν₆ * (1 - ν₈ / ν₇) * t) /
        (q ^ 2 * ν₅ * ν₆ * ν₇ * ν₈) +
      t * (f₁ * q * (ν₇ - ν₈) + ν₈ * t * ((q + 1) * t - q * (ν₁ + ν₂ + ν₃ + ν₄))) / (q ^ 2 * ν₈) +
      κ₁ * t * (κ₂ * q * (ν₅ + ν₆) * ν₇ +
          ν₅ * ν₆ * (-(q * ν₇ + ν₈) * t + q * (ν₁ + ν₂ + ν₃ + ν₄) * ν₈)) /
        (q ^ 2 * ν₅ * ν₆ * ν₇ * ν₈)) (fun t ↦ (t - κ₁ / ν₈) * (q * t - κ₁ / ν₇) / q) yTilde z
/-- Accessory parameter `E` of the $P_7$ $q$-Heun equation. -/
def e6P7E (qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ : K) : K :=
  qHalf * ((f₁ + κ₁ ^ 2 / ν₇ ^ 2) * (ν₇ / ν₈ - 1) +
    κ₁ / ν₇ * (ν₁ + ν₂ + ν₃ + ν₄) + κ₁ / ν₈ * (κ₂ / ν₅ + κ₂ / ν₆))
/-- Evaluates the gauge-transformed $P_7$ degree-three $q$-difference operator on `u` at `z`. -/
def e6P7UEval (qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ h₄Half prodHalf : K)
    (u : K → K) (z : K) : K :=
  (z - qHalf ^ 2 * ν₂) * (z - qHalf ^ 2 * ν₃) * (z - qHalf ^ 2 * ν₄) * u (z / qHalf ^ 2) +
    (z - ν₁) * (z - κ₁ / (ν₇ * qHalf ^ 2)) * (z - κ₁ / ν₈) * u (qHalf ^ 2 * z) +
    (-(qHalf + qHalf⁻¹) * z ^ 3 +
      qHalf * (ν₁ + ν₂ + ν₃ + ν₄ + κ₁ / (ν₇ * qHalf ^ 2) + κ₁ / ν₈) * z ^ 2 -
      e6P7E qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ * z + prodHalf * (h₄Half + h₄Half⁻¹)) * u z
/-- Substituting `(f, g) = (f₁ * g₁ + κ₁ / ν₇, g₁)` for `g₁ ≠ 0` cancels the `1 / g₁` poles. -/
theorem e6_P7_blowup_eq {q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ z : K}
    (hq : q ≠ 0) (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0) (hg₁ : g₁ ≠ 0)
    (hf : f₁ * g₁ + κ₁ / ν₇ ≠ 0) (hfg : (f₁ * g₁ + κ₁ / ν₇) * g₁ - 1 ≠ 0)
    (hgz : g₁ * z - q ≠ 0) (hfz : f₁ * g₁ + κ₁ / ν₇ - z ≠ 0) (y : K → K) :
    l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ (f₁ * g₁ + κ₁ / ν₇) g₁ y z =
      e6P7BlowupEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ y z := by
  rw [l1Eval_eq_qDiffEval, e6P7BlowupEval]; refine qDiffEval_congr_coeffs rfl ?_ rfl y
  rw [l1CoeffZero_def]; field_simp (disch := grind); ring
/-- Evaluating `e6P7BlowupEval` at `g₁ = 0` yields `e6P7YEval`. -/
theorem e6_P7_blowup_at_zero {q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ z : K}
    (hq : q ≠ 0) (hκ₁ : κ₁ ≠ 0) (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hz₁ : z - κ₁ / ν₇ ≠ 0) (hz₂ : z - q * κ₁ / ν₇ ≠ 0) (y : K → K) :
    e6P7BlowupEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ 0 y z =
      e6P7YEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ y z := by
  rw [e6P7BlowupEval, e6P7YEval]; refine qDiffEval_congr_coeffs ?_ ?_ ?_ y
  · simp only [l1CoeffMinus_def, mul_zero, zero_add]; field_simp (disch := grind); ring
  · simp only [mul_zero, zero_mul, zero_add, zero_sub, zero_div, add_zero]
    field_simp (disch := grind); ring
  · simp only [l1CoeffPlus_def, mul_zero, zero_add]; field_simp (disch := grind); ring

/-- Setting `yTilde t = y t / (t - κ₁ / ν₇)` transforms `e6P7YEval` into `e6P7YTildeEval`. -/
theorem e6_P7_shift_eq {q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ z : K}
    (hq : q ≠ 0) (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hz₁ : z - κ₁ / ν₇ ≠ 0) (hz₂ : z - q * κ₁ / ν₇ ≠ 0) (hz₃ : q * z - κ₁ / ν₇ ≠ 0) (y : K → K) :
    e6P7YEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ y z =
      e6P7YTildeEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ (fun t ↦ y t / (t - κ₁ / ν₇)) z := by
  have hzdiv : z / q - κ₁ / ν₇ ≠ 0 := fun h ↦
    hz₂ (by linear_combination q * h + (by field_simp; ring : z - q * (z / q) = 0))
  rw [e6P7YEval, e6P7YTildeEval, qDiffEval_def, qDiffEval_def]
  congr 1; · congr 1 <;> field_simp (disch := grind)
  · field_simp (disch := grind)

/-- Algebraic reduction of `e6P7YTildeEval` to `qHeunE6Eval` over any field `K` (with
$h_1 = q^{1/2} \nu_2$). -/
theorem e6_P7_eq_qHeun {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ h₄Half prodHalf z : K}
    (hqHalf : qHalf ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0)
    (hν₃ : ν₃ ≠ 0) (hν₄ : ν₄ ≠ 0) (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₄ : h₄Half ^ 2 = ν₅ / ν₆)
    (hprod : prodHalf * h₄Half = qHalf ^ 3 * ν₁ * ν₂ * ν₃ * ν₄ * ν₅ / κ₂) {m P yTilde : K → K}
    (hm_mul : m (qHalf ^ 2 * z) = (qHalf ^ 3 / ν₁) * m z)
    (hm_div : m (z / qHalf ^ 2) = (qHalf ^ 3 / ν₁)⁻¹ * m z)
    (hP_mul : (1 - z / ν₁) * P (qHalf ^ 2 * z) = P z)
    (hP_div : P (z / qHalf ^ 2) = (1 - z / (qHalf ^ 2 * ν₁)) * P z)
    (hy : e6P7YTildeEval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ yTilde z = 0) :
    qHeunE6Eval qHalf (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄) h₄Half
      (qHalf * ν₁) (κ₁ / (qHalf * ν₇)) (qHalf * κ₁ / ν₈)
      (e6P7E qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁) prodHalf
      (fun t ↦ m t * P t * yTilde t) z = 0 := by
  refine field_qHeun_div_of_qDiff (s := -qHalf ^ 3) hm_mul hm_div hP_mul hP_div hy
    (fun t ↦ -ν₁ * (t - κ₁ / ν₈) * (qHalf ^ 2 * t - κ₁ / ν₇) / qHalf ^ 2)
    (by field_simp; ring) ?_ (by field_simp) (by field_simp; ring)
  rw [e6P7E, prodHalf_mul_inv_add (div_ne_zero hν₅ hν₆) hh₄ hprod,
    nu8_of_rel (pow_ne_zero 2 hqHalf) hν₁ hν₂ hν₃ hν₄ hν₅ hν₆ hν₇ hrel]
  field_simp (disch := grind); ring

/-- Reduction of `e6P7YTildeEval` on `ℂ` via `w ↦ w ^ lam * (w / ν₁; q)_∞ * yTilde w` for
arbitrary nonzero complex parameters and `0 < qHalf < 1`. -/
theorem e6_P7_eq_qHeun_cpow {qHalf : ℝ} (hqHalf : 0 < qHalf) (hq_lt : qHalf < 1)
    {κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ h₄Half prodHalf lam z : ℂ}
    (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (hν₃ : ν₃ ≠ 0) (hν₄ : ν₄ ≠ 0)
    (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = (qHalf : ℂ) ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₄ : h₄Half ^ 2 = ν₅ / ν₆)
    (hprod : prodHalf * h₄Half = (qHalf : ℂ) ^ 3 * ν₁ * ν₂ * ν₃ * ν₄ * ν₅ / κ₂)
    (hlam : ((qHalf : ℂ) ^ 2) ^ lam = (qHalf : ℂ) ^ 3 / ν₁) {yTilde : ℂ → ℂ}
    (hy : e6P7YTildeEval ((qHalf : ℂ) ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ yTilde z = 0) :
    qHeunE6Eval (qHalf : ℂ) (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄) h₄Half
      (qHalf * ν₁) (κ₁ / (qHalf * ν₇)) (qHalf * κ₁ / ν₈)
      (e6P7E (qHalf : ℂ) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁) prodHalf
      (fun w ↦ w ^ lam * TauCeti.qPochhammerInf (w / ν₁) ((qHalf : ℂ) ^ 2) * yTilde w) z = 0 := by
  obtain ⟨hm_mul, hm_div⟩ := complex_cpow_shifts hqHalf z hlam
  obtain ⟨hP_mul, hP_div⟩ := complex_poch_shifts_div hqHalf hq_lt ν₁ z
  exact e6_P7_eq_qHeun (ne0 hqHalf) hκ₁ hκ₂ hν₁ hν₂ hν₃ hν₄ hν₅ hν₆ hν₇ hν₈ hrel hh₄ hprod
    hm_mul hm_div hP_mul hP_div hy

/-- Complex specialization of `e6_P7_eq_qHeun` for `0 < qHalf < 1` and positive real parameters. -/
theorem e6_P7_eq_qHeun_complex {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ : ℝ}
    (hqHalf : 0 < qHalf) (hq_lt : qHalf < 1) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hν₁ : 0 < ν₁)
    (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃) (hν₄ : 0 < ν₄) (hν₅ : 0 < ν₅) (hν₆ : 0 < ν₆)
    (hν₇ : 0 < ν₇) (hν₈ : 0 < ν₈) {f₁ lam z : ℂ}
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hlam : ((qHalf : ℂ) ^ 2) ^ lam = (qHalf : ℂ) ^ 3 / ν₁) {yTilde : ℂ → ℂ}
    (hy : e6P7YTildeEval ((qHalf : ℂ) ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ yTilde z = 0) :
    qHeunE6Eval (qHalf : ℂ) (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄)
      (((ν₅ / ν₆ : ℝ) : ℂ) ^ (1 / 2 : ℂ)) (qHalf * ν₁) (κ₁ / (qHalf * ν₇)) (qHalf * κ₁ / ν₈)
      (e6P7E (qHalf : ℂ) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁)
      ((((qHalf ^ 2) ^ 2 * κ₁ ^ 2 * ν₁ * ν₂ * ν₃ * ν₄ / (ν₇ * ν₈) : ℝ) : ℂ) ^ (1 / 2 : ℂ))
      (fun w ↦ w ^ lam * TauCeti.qPochhammerInf (w / ν₁) ((qHalf : ℂ) ^ 2) * yTilde w) z = 0 := by
  have hr := complex_prodHalf_eq 2 hqHalf hκ₁ hκ₂ hν₁ hν₂ hν₃ hν₄ hν₅ hν₆ hν₇ hν₈ hrel
  rw [show (qHalf ^ 2) ^ 2 * ν₁ * ν₂ * ν₃ * ν₄ * κ₁ ^ 2 =
    (qHalf ^ 2) ^ 2 * κ₁ ^ 2 * ν₁ * ν₂ * ν₃ * ν₄ by ring] at hr
  exact e6_P7_eq_qHeun_cpow hqHalf hq_lt (ne0 hκ₁) (ne0 hκ₂) (ne0 hν₁) (ne0 hν₂) (ne0 hν₃)
    (ne0 hν₄) (ne0 hν₅) (ne0 hν₆) (ne0 hν₇) (ne0 hν₈) (by exact_mod_cast hrel)
    (by exact_mod_cast cpow_half_sq (by positivity : 0 < ν₅ / ν₆)) hr hlam hy

/-- Blow-up identity at $P_8 = (\kappa_1 / \nu_8, 0)$ via $\nu_7 \leftrightarrow \nu_8$ symmetry. -/
theorem e6_P8_blowup_eq {q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ z : K}
    (hq : q ≠ 0) (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0) (hg₁ : g₁ ≠ 0)
    (hf : f₁ * g₁ + κ₁ / ν₈ ≠ 0) (hfg : (f₁ * g₁ + κ₁ / ν₈) * g₁ - 1 ≠ 0)
    (hgz : g₁ * z - q ≠ 0) (hfz : f₁ * g₁ + κ₁ / ν₈ - z ≠ 0) (y : K → K) :
    l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ (f₁ * g₁ + κ₁ / ν₈) g₁ y z =
      e6P7BlowupEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₈ ν₇ f₁ g₁ y z := by
  rw [l1Eval_swap_nu7_nu8]; exact e6_P7_blowup_eq hq hν₅ hν₆ hν₈ hν₇ hg₁ hf hfg hgz hfz y

/-- Algebraic reduction of the $P_8$ blow-up equation to `qHeunE6Eval`. -/
theorem e6_P8_eq_qHeun {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ h₄Half prodHalf z : K}
    (hqHalf : qHalf ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0)
    (hν₃ : ν₃ ≠ 0) (hν₄ : ν₄ ≠ 0) (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₄ : h₄Half ^ 2 = ν₅ / ν₆)
    (hprod : prodHalf * h₄Half = qHalf ^ 3 * ν₁ * ν₂ * ν₃ * ν₄ * ν₅ / κ₂) {m P yTilde : K → K}
    (hm_mul : m (qHalf ^ 2 * z) = (qHalf ^ 3 / ν₁) * m z)
    (hm_div : m (z / qHalf ^ 2) = (qHalf ^ 3 / ν₁)⁻¹ * m z)
    (hP_mul : (1 - z / ν₁) * P (qHalf ^ 2 * z) = P z)
    (hP_div : P (z / qHalf ^ 2) = (1 - z / (qHalf ^ 2 * ν₁)) * P z)
    (hy : e6P7YTildeEval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₈ ν₇ f₁ yTilde z = 0) :
    qHeunE6Eval qHalf (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄) h₄Half
      (qHalf * ν₁) (κ₁ / (qHalf * ν₈)) (qHalf * κ₁ / ν₇)
      (e6P7E qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₈ ν₇ f₁) prodHalf
      (fun t ↦ m t * P t * yTilde t) z = 0 :=
  e6_P7_eq_qHeun hqHalf hκ₁ hκ₂ hν₁ hν₂ hν₃ hν₄ hν₅ hν₆ hν₈ hν₇ (by linear_combination hrel)
    hh₄ hprod hm_mul hm_div hP_mul hP_div hy

/-- Reduction of the $P_8$ blow-up equation on `ℂ` via `w ↦ w ^ lam * (w / ν₁; q)_∞ * yTilde w`
for arbitrary nonzero complex parameters and `0 < qHalf < 1`. -/
theorem e6_P8_eq_qHeun_cpow {qHalf : ℝ} (hqHalf : 0 < qHalf) (hq_lt : qHalf < 1)
    {κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ h₄Half prodHalf lam z : ℂ}
    (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (hν₃ : ν₃ ≠ 0) (hν₄ : ν₄ ≠ 0)
    (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = (qHalf : ℂ) ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₄ : h₄Half ^ 2 = ν₅ / ν₆)
    (hprod : prodHalf * h₄Half = (qHalf : ℂ) ^ 3 * ν₁ * ν₂ * ν₃ * ν₄ * ν₅ / κ₂)
    (hlam : ((qHalf : ℂ) ^ 2) ^ lam = (qHalf : ℂ) ^ 3 / ν₁) {yTilde : ℂ → ℂ}
    (hy : e6P7YTildeEval ((qHalf : ℂ) ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₈ ν₇ f₁ yTilde z = 0) :
    qHeunE6Eval (qHalf : ℂ) (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄) h₄Half
      (qHalf * ν₁) (κ₁ / (qHalf * ν₈)) (qHalf * κ₁ / ν₇)
      (e6P7E (qHalf : ℂ) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₈ ν₇ f₁) prodHalf
      (fun w ↦ w ^ lam * TauCeti.qPochhammerInf (w / ν₁) ((qHalf : ℂ) ^ 2) * yTilde w) z = 0 :=
  e6_P7_eq_qHeun_cpow hqHalf hq_lt hκ₁ hκ₂ hν₁ hν₂ hν₃ hν₄ hν₅ hν₆ hν₈ hν₇
    (by linear_combination hrel) hh₄ hprod hlam hy

/-- Rational counterexample to the unedited $P_7$ parameter correspondence $h_1 = q^{1/2} \nu_1$:
on eight distinct positive square parameters $\nu_i = p_i^2$ satisfying
$\kappa_1^2 \kappa_2^2 = q \nu_1 \cdots \nu_8$, `e6P7UEval` equals `qHeunE6Eval` with
$h_1 = q^{1/2} \nu_2$ for all `u`, whereas $h_1 = q^{1/2} \nu_1$ gives a nonzero discrepancy on
`u = fun _ ↦ 1`. -/
theorem erratum_e6_P7_h1_counterexample :
    let ν : Fin 8 → ℚ := ![4, 9, 25, 49, 121, 169, 289, 361]
    let E : ℚ := e6P7E (2 / 3) 20 323323 (ν 0) (ν 1) (ν 2) (ν 3) (ν 4) (ν 5) (ν 6) (ν 7) 41
    Function.Injective ν ∧ (∀ i, 0 < ν i) ∧ (11 / 13 : ℚ) ^ 2 = ν 4 / ν 5 ∧
      (20 : ℚ) ^ 2 * 323323 ^ 2 = (2 / 3) ^ 2 * (ν 0 * ν 1 * ν 2 * ν 3 * ν 4 * ν 5 * ν 6 * ν 7) ∧
      (5600 / 969 : ℚ) ^ 2 = (2 / 3 * ν 0) * (20 / (2 / 3 * ν 6)) * (2 / 3 * 20 / ν 7) *
        (2 / 3 * ν 1) * (2 / 3 * ν 2) * (2 / 3 * ν 3) ∧
      (11200 / 2907 : ℚ) ^ 2 = (2 / 3 * ν 0) * (20 / (2 / 3 * ν 6)) * (2 / 3 * 20 / ν 7) *
        (2 / 3 * ν 0) * (2 / 3 * ν 2) * (2 / 3 * ν 3) ∧
      (∀ u : ℚ → ℚ, e6P7UEval (2 / 3) 20 323323 (ν 0) (ν 1) (ν 2) (ν 3) (ν 4) (ν 5) (ν 6) (ν 7)
          41 (11 / 13) (5600 / 969) u 29 =
        qHeunE6Eval (2 / 3) (2 / 3 * ν 1) (2 / 3 * ν 2) (2 / 3 * ν 3) (11 / 13)
          (2 / 3 * ν 0) (20 / (2 / 3 * ν 6)) (2 / 3 * 20 / ν 7) E (5600 / 969) u 29) ∧
      e6P7UEval (2 / 3) 20 323323 (ν 0) (ν 1) (ν 2) (ν 3) (ν 4) (ν 5) (ν 6) (ν 7) 41
          (11 / 13) (5600 / 969) (fun _ ↦ 1) 29 -
        qHeunE6Eval (2 / 3) (2 / 3 * ν 0) (2 / 3 * ν 2) (2 / 3 * ν 3) (11 / 13) (2 / 3 * ν 0)
          (20 / (2 / 3 * ν 6)) (2 / 3 * 20 / ν 7) E (11200 / 2907) (fun _ ↦ 1) 29 ≠ 0 := by
  dsimp only
  refine ⟨(Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num).injective,
    fun i ↦ by fin_cases i <;> norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun u ↦ by rw [e6P7UEval, qHeunE6Eval_def]; ring,
    by rw [e6P7UEval, qHeunE6Eval_def, e6P7E]; norm_num⟩

/-- Blown-up $q$-difference operator at $P_1 = (\nu_1, 1 / \nu_1)$ before setting `g₁ = 0`. -/
def e6P1BlowupEval (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ : K) (y : K → K) (z : K) : K :=
  qDiffEval q (l1CoeffMinus q ν₁ ν₂ ν₃ ν₄ (f₁ * g₁ + ν₁))
    (fun t ↦ t * ν₁ * ((g₁ + 1 / ν₁) * ν₂ - 1) * ((g₁ + 1 / ν₁) * ν₃ - 1) *
        ((g₁ + 1 / ν₁) * ν₄ - 1) /
        ((g₁ + 1 / ν₁) * (f₁ * g₁ + f₁ / ν₁ + ν₁) * ((g₁ + 1 / ν₁) * t - q)) -
      ((g₁ + 1 / ν₁) * κ₂ / ν₅ - 1) * ((g₁ + 1 / ν₁) * κ₂ / ν₆ - 1) * κ₁ ^ 2 /
        (q * (f₁ * g₁ + ν₁) * (g₁ + 1 / ν₁) * ν₇ * ν₈) +
      (ν₁ - t / q) * (ν₂ - t / q) * (ν₃ - t / q) * (ν₄ - t / q) /
        (f₁ * g₁ + ν₁ - t / q) * ((g₁ + 1 / ν₁) / (1 - (g₁ + 1 / ν₁) * t / q)) +
      (κ₁ / ν₇ - t) * (κ₁ / ν₈ - t) / (q * (f₁ * g₁ + ν₁ - t)) * (1 / (g₁ + 1 / ν₁) - t))
    (l1CoeffPlus q κ₁ ν₇ ν₈ (f₁ * g₁ + ν₁)) y z

/-- Evaluates the $P_1$ blow-up limit operator at `g₁ = 0` on `y` at `z`. -/
def e6P1YEval (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ : K) (y : K → K) (z : K) : K :=
  qDiffEval q (fun t ↦ (t - q * ν₂) * (t - q * ν₃) * (t - q * ν₄) / q ^ 3)
    (fun t ↦ -κ₁ ^ 2 * (1 - κ₂ / (ν₁ * ν₅)) * (1 - κ₂ / (ν₁ * ν₆)) / (q * ν₇ * ν₈) +
      (t - κ₁ / ν₇) * (t - κ₁ / ν₈) / q +
      ν₁ * (ν₂ - ν₁) * (ν₃ - ν₁) * (ν₄ - ν₁) * t / ((f₁ + ν₁ ^ 2) * (t - q * ν₁)) -
      q * (ν₂ - t / q) * (ν₃ - t / q) * (ν₄ - t / q) / (t - q * ν₁))
    (fun t ↦ (t - κ₁ / ν₇) * (t - κ₁ / ν₈) / (q * (t - ν₁))) y z

/-- Accessory parameter `E` of the $P_1$ $q$-Heun equation. -/
def e6P1E (qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ : K) : K :=
  qHalf ^ 3 * (ν₁ * (ν₂ - ν₁) * (ν₃ - ν₁) * (ν₄ - ν₁) / (f₁ + ν₁ ^ 2) + ν₁ * (κ₁ / ν₇ + κ₁ / ν₈) +
    ν₂ * ν₃ * ν₄ * (-1 / ν₁ + 1 / ν₂ + 1 / ν₃ + 1 / ν₄ + ν₅ / κ₂ + ν₆ / κ₂))

/-- Substituting `(f, g) = (f₁ * g₁ + ν₁, g₁ + 1 / ν₁)` for `g₁ ≠ 0` cancels `g₁` in `l1Eval`. -/
theorem e6_P1_blowup_eq {q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ z : K}
    (hν₁ : ν₁ ≠ 0) (hg₁ : g₁ ≠ 0) (y : K → K) :
    l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ (f₁ * g₁ + ν₁) (g₁ + 1 / ν₁) y z =
      e6P1BlowupEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ g₁ y z := by
  rw [l1Eval_eq_qDiffEval, e6P1BlowupEval]; refine qDiffEval_congr_coeffs rfl ?_ rfl y
  rw [l1CoeffZero_def]; congr 3; exact cancel_g1 hg₁ (by field_simp; ring) (by field_simp; ring)

/-- Evaluating `e6P1BlowupEval` at `g₁ = 0` yields `e6P1YEval`. -/
theorem e6_P1_blowup_at_zero {q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ z : K}
    (hq : q ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hf₁ : f₁ + ν₁ ^ 2 ≠ 0) (hz₁ : z - ν₁ ≠ 0) (hz₂ : z - q * ν₁ ≠ 0) (y : K → K) :
    e6P1BlowupEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ 0 y z =
      e6P1YEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ y z := by
  rw [e6P1BlowupEval, e6P1YEval]; refine qDiffEval_congr_coeffs ?_ ?_ ?_ y
  · simp only [l1CoeffMinus_def, mul_zero, zero_add]; field_simp (disch := grind); ring
  · simp only [mul_zero, zero_add]; field_simp (disch := grind); ring
  · simp only [l1CoeffPlus_def, mul_zero, zero_add]; field_simp (disch := grind); ring

/-- Algebraic reduction of `e6P1YEval` to `qHeunE6Eval` over any field `K`. -/
theorem e6_P1_eq_qHeun {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ h₄Half prodHalf z : K}
    (hqHalf : qHalf ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0)
    (hν₃ : ν₃ ≠ 0) (hν₄ : ν₄ ≠ 0) (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hf₁ : f₁ + ν₁ ^ 2 ≠ 0) (hz₁ : z - ν₁ ≠ 0) (hz₂ : z - qHalf ^ 2 * ν₁ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₄ : h₄Half ^ 2 = ν₅ / ν₆)
    (hprod : prodHalf * h₄Half = qHalf ^ 5 * ν₁ * ν₂ * ν₃ * ν₄ * ν₅ / κ₂) {m P y : K → K}
    (hm_mul : m (qHalf ^ 2 * z) = (qHalf / ν₁) * m z)
    (hm_div : m (z / qHalf ^ 2) = (qHalf / ν₁)⁻¹ * m z)
    (hP_mul : (1 - z / ν₁) * P (qHalf ^ 2 * z) = P z)
    (hP_div : P (z / qHalf ^ 2) = (1 - z / (qHalf ^ 2 * ν₁)) * P z)
    (hy : e6P1YEval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ y z = 0) :
    qHeunE6Eval qHalf (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄) h₄Half
      (qHalf ^ 3 * ν₁) (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
      (e6P1E qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁) prodHalf (fun t ↦ m t * P t * y t) z = 0 := by
  refine field_qHeun_div_of_qDiff (s := -qHalf ^ 3 * (z - qHalf ^ 2 * ν₁))
    hm_mul hm_div hP_mul hP_div hy
    (fun t ↦ -ν₁ * (t - qHalf ^ 2 * ν₁) * (t - κ₁ / ν₇) * (t - κ₁ / ν₈) / (t - ν₁))
    (by field_simp; ring) ?_ (by field_simp) ?_
  · rw [e6P1E, prodHalf_mul_inv_add (div_ne_zero hν₅ hν₆) hh₄ hprod,
      nu8_of_rel (pow_ne_zero 2 hqHalf) hν₁ hν₂ hν₃ hν₄ hν₅ hν₆ hν₇ hrel]
    field_simp (disch := grind); ring
  · rw [show 1 - (1 / ν₁) * z = -(z - ν₁) / ν₁ by field_simp; ring]; field_simp
/-- Reduction of `e6P1YEval` on `ℂ` via `w ↦ w ^ lam * (w / ν₁; q)_∞ * y w` for arbitrary nonzero
complex parameters and `0 < qHalf < 1`. -/
theorem e6_P1_eq_qHeun_cpow {qHalf : ℝ} (hqHalf : 0 < qHalf) (hq_lt : qHalf < 1)
    {κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ h₄Half prodHalf lam z : ℂ}
    (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (hν₃ : ν₃ ≠ 0) (hν₄ : ν₄ ≠ 0)
    (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hf₁ : f₁ + ν₁ ^ 2 ≠ 0) (hz₁ : z - ν₁ ≠ 0) (hz₂ : z - (qHalf : ℂ) ^ 2 * ν₁ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = (qHalf : ℂ) ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₄ : h₄Half ^ 2 = ν₅ / ν₆)
    (hprod : prodHalf * h₄Half = (qHalf : ℂ) ^ 5 * ν₁ * ν₂ * ν₃ * ν₄ * ν₅ / κ₂)
    (hlam : ((qHalf : ℂ) ^ 2) ^ lam = (qHalf : ℂ) / ν₁) {y : ℂ → ℂ}
    (hy : e6P1YEval ((qHalf : ℂ) ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ y z = 0) :
    qHeunE6Eval (qHalf : ℂ) (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄) h₄Half
      ((qHalf : ℂ) ^ 3 * ν₁) (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
      (e6P1E (qHalf : ℂ) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁) prodHalf
      (fun w ↦ w ^ lam * TauCeti.qPochhammerInf (w / ν₁) ((qHalf : ℂ) ^ 2) * y w) z = 0 := by
  obtain ⟨hm_mul, hm_div⟩ := complex_cpow_shifts hqHalf z hlam
  obtain ⟨hP_mul, hP_div⟩ := complex_poch_shifts_div hqHalf hq_lt ν₁ z
  exact e6_P1_eq_qHeun (ne0 hqHalf) hκ₁ hκ₂ hν₁ hν₂ hν₃ hν₄ hν₅ hν₆ hν₇ hν₈ hf₁ hz₁ hz₂ hrel
    hh₄ hprod hm_mul hm_div hP_mul hP_div hy

/-- Complex specialization of `e6_P1_eq_qHeun` for `0 < qHalf < 1` and positive real parameters. -/
theorem e6_P1_eq_qHeun_complex {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ : ℝ}
    (hqHalf : 0 < qHalf) (hq_lt : qHalf < 1) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hν₁ : 0 < ν₁)
    (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃) (hν₄ : 0 < ν₄) (hν₅ : 0 < ν₅) (hν₆ : 0 < ν₆)
    (hν₇ : 0 < ν₇) (hν₈ : 0 < ν₈) {f₁ lam z : ℂ}
    (hf₁ : f₁ + (ν₁ : ℂ) ^ 2 ≠ 0) (hz₁ : z - ν₁ ≠ 0)
    (hz₂ : z - (qHalf : ℂ) ^ 2 * ν₁ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hlam : ((qHalf : ℂ) ^ 2) ^ lam = (qHalf : ℂ) / ν₁) {y : ℂ → ℂ}
    (hy : e6P1YEval ((qHalf : ℂ) ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁ y z = 0) :
    qHeunE6Eval (qHalf : ℂ) (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄)
      (((ν₅ / ν₆ : ℝ) : ℂ) ^ (1 / 2 : ℂ)) ((qHalf : ℂ) ^ 3 * ν₁)
      (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
      (e6P1E (qHalf : ℂ) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ f₁)
      ((((qHalf ^ 2) ^ 4 * ν₁ * ν₂ * ν₃ * ν₄ * κ₁ ^ 2 / (ν₇ * ν₈) : ℝ) : ℂ) ^ (1 / 2 : ℂ))
      (fun w ↦ w ^ lam * TauCeti.qPochhammerInf (w / ν₁) ((qHalf : ℂ) ^ 2) * y w) z = 0 := by
  have hr := complex_prodHalf_eq 4 hqHalf hκ₁ hκ₂ hν₁ hν₂ hν₃ hν₄ hν₅ hν₆ hν₇ hν₈ hrel
  exact e6_P1_eq_qHeun_cpow hqHalf hq_lt (ne0 hκ₁) (ne0 hκ₂) (ne0 hν₁) (ne0 hν₂) (ne0 hν₃)
    (ne0 hν₄) (ne0 hν₅) (ne0 hν₆) (ne0 hν₇) (ne0 hν₈) hf₁ hz₁ hz₂ (by exact_mod_cast hrel)
    (by exact_mod_cast cpow_half_sq (by positivity : 0 < ν₅ / ν₆)) hr hlam hy

/-- Blow-up identity at $P_i = (\nu_i, 1 / \nu_i)$ for any `i : Fin 4` via `l1Eval_swap_nu1`. -/
theorem e6_Pi_blowup_eq {q κ₁ κ₂ : K} {ν : Fin 4 → K} {ν₅ ν₆ ν₇ ν₈ f₁ g₁ z : K}
    (i : Fin 4) (hνi : ν i ≠ 0) (hg₁ : g₁ ≠ 0) (y : K → K) :
    l1Eval q κ₁ κ₂ (ν 0) (ν 1) (ν 2) (ν 3) ν₅ ν₆ ν₇ ν₈ (f₁ * g₁ + ν i) (g₁ + 1 / ν i) y z =
      e6P1BlowupEval q κ₁ κ₂ (ν i) (ν (Equiv.swap 0 i 1))
        (ν (Equiv.swap 0 i 2)) (ν (Equiv.swap 0 i 3)) ν₅ ν₆ ν₇ ν₈ f₁ g₁ y z := by
  rw [l1Eval_swap_nu1 (i := i), Equiv.swap_apply_left]; exact e6_P1_blowup_eq hνi hg₁ y

/-- Algebraic reduction of the $P_i$ blow-up limit equation (`i : Fin 4`) to `qHeunE6Eval`. -/
theorem e6_Pi_eq_qHeun {qHalf κ₁ κ₂ : K} {ν : Fin 4 → K}
    {ν₅ ν₆ ν₇ ν₈ f₁ h₄Half prodHalf z : K} (i : Fin 4)
    (hqHalf : qHalf ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν : ∀ j, ν j ≠ 0)
    (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hf₁ : f₁ + ν i ^ 2 ≠ 0) (hz₁ : z - ν i ≠ 0) (hz₂ : z - qHalf ^ 2 * ν i ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν 0 * ν 1 * ν 2 * ν 3 * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₄ : h₄Half ^ 2 = ν₅ / ν₆)
    (hprod : prodHalf * h₄Half = qHalf ^ 5 * (ν 0 * ν 1 * ν 2 * ν 3) * ν₅ / κ₂) {m P y : K → K}
    (hm_mul : m (qHalf ^ 2 * z) = (qHalf / ν i) * m z)
    (hm_div : m (z / qHalf ^ 2) = (qHalf / ν i)⁻¹ * m z)
    (hP_mul : (1 - z / ν i) * P (qHalf ^ 2 * z) = P z)
    (hP_div : P (z / qHalf ^ 2) = (1 - z / (qHalf ^ 2 * ν i)) * P z)
    (hy : e6P1YEval (qHalf ^ 2) κ₁ κ₂ (ν i) (ν (Equiv.swap 0 i 1))
      (ν (Equiv.swap 0 i 2)) (ν (Equiv.swap 0 i 3)) ν₅ ν₆ ν₇ ν₈ f₁ y z = 0) :
    qHeunE6Eval qHalf (qHalf * ν (Equiv.swap 0 i 1)) (qHalf * ν (Equiv.swap 0 i 2))
      (qHalf * ν (Equiv.swap 0 i 3)) h₄Half (qHalf ^ 3 * ν i) (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
      (e6P1E qHalf κ₁ κ₂ (ν i) (ν (Equiv.swap 0 i 1)) (ν (Equiv.swap 0 i 2))
        (ν (Equiv.swap 0 i 3)) ν₅ ν₆ ν₇ ν₈ f₁) prodHalf (fun t ↦ m t * P t * y t) z = 0 := by
  have hp := prod_swap_fin4 ν i
  exact e6_P1_eq_qHeun hqHalf hκ₁ hκ₂ (hν i) (hν _) (hν _) (hν _) hν₅ hν₆ hν₇ hν₈ hf₁ hz₁ hz₂
    (by rw [hrel]; linear_combination -qHalf ^ 2 * ν₅ * ν₆ * ν₇ * ν₈ * hp) hh₄
    (by rw [hprod]; linear_combination -(qHalf ^ 5 * ν₅ / κ₂) * hp) hm_mul hm_div hP_mul hP_div hy

/-- Reduction of the $P_i$ blow-up limit equation (`i : Fin 4`) on `ℂ` via
`w ↦ w ^ lam * (w / ν i; q)_∞ * y w` for arbitrary nonzero complex parameters and
`0 < qHalf < 1`. -/
theorem e6_Pi_eq_qHeun_cpow {qHalf : ℝ} (hqHalf : 0 < qHalf) (hq_lt : qHalf < 1)
    {ν : Fin 4 → ℂ} {κ₁ κ₂ ν₅ ν₆ ν₇ ν₈ f₁ h₄Half prodHalf lam z : ℂ} (i : Fin 4)
    (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν : ∀ j, ν j ≠ 0)
    (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hf₁ : f₁ + ν i ^ 2 ≠ 0) (hz₁ : z - ν i ≠ 0) (hz₂ : z - (qHalf : ℂ) ^ 2 * ν i ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = (qHalf : ℂ) ^ 2 * (ν 0 * ν 1 * ν 2 * ν 3 * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₄ : h₄Half ^ 2 = ν₅ / ν₆)
    (hprod : prodHalf * h₄Half = (qHalf : ℂ) ^ 5 * (ν 0 * ν 1 * ν 2 * ν 3) * ν₅ / κ₂)
    (hlam : ((qHalf : ℂ) ^ 2) ^ lam = (qHalf : ℂ) / ν i) {y : ℂ → ℂ}
    (hy : e6P1YEval ((qHalf : ℂ) ^ 2) κ₁ κ₂ (ν i) (ν (Equiv.swap 0 i 1))
      (ν (Equiv.swap 0 i 2)) (ν (Equiv.swap 0 i 3)) ν₅ ν₆ ν₇ ν₈ f₁ y z = 0) :
    qHeunE6Eval (qHalf : ℂ) (qHalf * ν (Equiv.swap 0 i 1)) (qHalf * ν (Equiv.swap 0 i 2))
      (qHalf * ν (Equiv.swap 0 i 3)) h₄Half ((qHalf : ℂ) ^ 3 * ν i)
      (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
      (e6P1E (qHalf : ℂ) κ₁ κ₂ (ν i) (ν (Equiv.swap 0 i 1)) (ν (Equiv.swap 0 i 2))
        (ν (Equiv.swap 0 i 3)) ν₅ ν₆ ν₇ ν₈ f₁) prodHalf
      (fun w ↦ w ^ lam * TauCeti.qPochhammerInf (w / ν i) ((qHalf : ℂ) ^ 2) * y w) z = 0 := by
  obtain ⟨hm_mul, hm_div⟩ := complex_cpow_shifts hqHalf z hlam
  obtain ⟨hP_mul, hP_div⟩ := complex_poch_shifts_div hqHalf hq_lt (ν i) z
  exact e6_Pi_eq_qHeun i (ne0 hqHalf) hκ₁ hκ₂ hν hν₅ hν₆ hν₇ hν₈ hf₁ hz₁ hz₂ hrel hh₄ hprod
    hm_mul hm_div hP_mul hP_div hy

/-- Evaluates the $f = \kappa_1 / \nu_7$ restricted $q$-difference operator on `y` at `z`. -/
def e6Restr7YEval (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g : K) (y : K → K) (z : K) : K :=
  qDiffEval q (fun t ↦ (q * ν₁ - t) * (q * ν₂ - t) * (q * ν₃ - t) * (q * ν₄ - t) / q ^ 2)
    (fun t ↦ (1 + 1 / q) * t ^ 3 - (ν₁ + ν₂ + ν₃ + ν₄ + q * κ₁ / ν₇ + κ₁ / ν₈) * t ^ 2 +
      q * ((1 - ν₁ * ν₇ / κ₁) * (1 - ν₂ * ν₇ / κ₁) * (1 - ν₃ * ν₇ / κ₁) *
          (1 - ν₄ * ν₇ / κ₁) / ((g - ν₇ / κ₁) * (ν₇ / κ₁)) + κ₁ ^ 2 / (ν₇ * ν₈) +
        ν₁ * ν₂ * ν₃ * ν₄ * ν₇ / κ₁ *
          (-1 / ν₁ - 1 / ν₂ - 1 / ν₃ - 1 / ν₄ + ν₅ / κ₂ + ν₆ / κ₂ + ν₇ / κ₁) +
        (ν₁ * ν₂ + ν₁ * ν₃ + ν₁ * ν₄ + ν₂ * ν₃ + ν₂ * ν₄ + ν₃ * ν₄)) * t -
      q * κ₁ ^ 2 * κ₂ * (ν₅ + ν₆) / (ν₅ * ν₆ * ν₇ * ν₈))
    (fun t ↦ (t - q * κ₁ / ν₇) * (t - κ₁ / ν₈)) y z
/-- Accessory parameter `E` of the $f = \kappa_1 / \nu_7$ $q$-Heun equation. -/
def e6Restr7E (qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g : K) : K :=
  qHalf ^ 3 * ((1 - ν₁ * ν₇ / κ₁) * (1 - ν₂ * ν₇ / κ₁) * (1 - ν₃ * ν₇ / κ₁) *
      (1 - ν₄ * ν₇ / κ₁) / ((g - ν₇ / κ₁) * (ν₇ / κ₁)) + κ₁ ^ 2 / (ν₇ * ν₈) +
    ν₁ * ν₂ * ν₃ * ν₄ * ν₇ / κ₁ *
      (-1 / ν₁ - 1 / ν₂ - 1 / ν₃ - 1 / ν₄ + ν₅ / κ₂ + ν₆ / κ₂ + ν₇ / κ₁) +
    (ν₁ * ν₂ + ν₁ * ν₃ + ν₁ * ν₄ + ν₂ * ν₃ + ν₂ * ν₄ + ν₃ * ν₄))
/-- Substituting `f = κ₁ / ν₇` into `q * (z - q * κ₁ / ν₇) * l1Eval` yields `e6Restr7YEval`. -/
theorem e6_restr7_y_eq {q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g z : K}
    (hq : q ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0)
    (hν₃ : ν₃ ≠ 0) (hν₄ : ν₄ ≠ 0) (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hg : g ≠ 0) (hg₇ : g - ν₇ / κ₁ ≠ 0) (hgz : g * z - q ≠ 0)
    (hz₁ : z - κ₁ / ν₇ ≠ 0) (hz₂ : z - q * κ₁ / ν₇ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = q * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈)) (y : K → K) :
    q * (z - q * κ₁ / ν₇) * l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ (κ₁ / ν₇) g y z =
      e6Restr7YEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g y z := by
  rw [l1Eval_eq_qDiffEval, e6Restr7YEval]; refine qDiffEval_scale_congr ?_ ?_ ?_ y
  · rw [l1CoeffMinus_def]; field_simp (disch := grind); ring
  · rw [l1CoeffZero_def, nu8_of_rel hq hν₁ hν₂ hν₃ hν₄ hν₅ hν₆ hν₇ hrel]
    field_simp (disch := grind); ring
  · rw [l1CoeffPlus_def]; field_simp (disch := grind); ring

/-- Algebraic reduction of `e6Restr7YEval` to `qHeunE6Eval` over any field `K`. -/
theorem e6_restr7_eq_qHeun {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g h₄Half prodHalf z : K}
    (hqHalf : qHalf ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0)
    (hν₃ : ν₃ ≠ 0) (hν₄ : ν₄ ≠ 0) (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hg₇ : g - ν₇ / κ₁ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₄ : h₄Half ^ 2 = ν₅ / ν₆)
    (hprod : prodHalf * h₄Half = qHalf ^ 5 * ν₁ * ν₂ * ν₃ * ν₄ * ν₅ / κ₂) {m P y : K → K}
    (hm_mul : m (qHalf ^ 2 * z) = (qHalf / ν₁) * m z)
    (hm_div : m (z / qHalf ^ 2) = (qHalf / ν₁)⁻¹ * m z)
    (hP_mul : (1 - z / ν₁) * P (qHalf ^ 2 * z) = P z)
    (hP_div : P (z / qHalf ^ 2) = (1 - z / (qHalf ^ 2 * ν₁)) * P z)
    (hy : e6Restr7YEval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g y z = 0) :
    qHeunE6Eval qHalf (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄) h₄Half
      (qHalf * ν₁) (qHalf ^ 3 * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
      (e6Restr7E qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g) prodHalf
      (fun t ↦ m t * P t * y t) z = 0 := by
  refine field_qHeun_div_of_qDiff (s := -qHalf) hm_mul hm_div hP_mul hP_div hy
    (fun t ↦ -ν₁ * ((t - qHalf ^ 2 * κ₁ / ν₇) * (t - κ₁ / ν₈)))
    (by field_simp; ring) ?_ (by field_simp) (by field_simp; ring)
  rw [e6Restr7E, prodHalf_mul_inv_add (div_ne_zero hν₅ hν₆) hh₄ hprod,
    nu8_of_rel (pow_ne_zero 2 hqHalf) hν₁ hν₂ hν₃ hν₄ hν₅ hν₆ hν₇ hrel]
  field_simp (disch := grind); ring

/-- Reduction of `e6Restr7YEval` on `ℂ` via `w ↦ w ^ lam * (w / ν₁; q)_∞ * y w` for arbitrary
nonzero complex parameters and `0 < qHalf < 1`. -/
theorem e6_restr7_eq_qHeun_cpow {qHalf : ℝ} (hqHalf : 0 < qHalf) (hq_lt : qHalf < 1)
    {κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g h₄Half prodHalf lam z : ℂ}
    (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (hν₃ : ν₃ ≠ 0) (hν₄ : ν₄ ≠ 0)
    (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0) (hg₇ : g - ν₇ / κ₁ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = (qHalf : ℂ) ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₄ : h₄Half ^ 2 = ν₅ / ν₆)
    (hprod : prodHalf * h₄Half = (qHalf : ℂ) ^ 5 * ν₁ * ν₂ * ν₃ * ν₄ * ν₅ / κ₂)
    (hlam : ((qHalf : ℂ) ^ 2) ^ lam = (qHalf : ℂ) / ν₁) {y : ℂ → ℂ}
    (hy : e6Restr7YEval ((qHalf : ℂ) ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g y z = 0) :
    qHeunE6Eval (qHalf : ℂ) (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄) h₄Half
      (qHalf * ν₁) ((qHalf : ℂ) ^ 3 * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
      (e6Restr7E (qHalf : ℂ) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g) prodHalf
      (fun w ↦ w ^ lam * TauCeti.qPochhammerInf (w / ν₁) ((qHalf : ℂ) ^ 2) * y w) z = 0 := by
  obtain ⟨hm_mul, hm_div⟩ := complex_cpow_shifts hqHalf z hlam
  obtain ⟨hP_mul, hP_div⟩ := complex_poch_shifts_div hqHalf hq_lt ν₁ z
  exact e6_restr7_eq_qHeun (ne0 hqHalf) hκ₁ hκ₂ hν₁ hν₂ hν₃ hν₄ hν₅ hν₆ hν₇ hν₈ hg₇ hrel
    hh₄ hprod hm_mul hm_div hP_mul hP_div hy

/-- Complex specialization of `e6_restr7_eq_qHeun` for `0 < qHalf < 1` and positive reals. -/
theorem e6_restr7_eq_qHeun_complex {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ : ℝ}
    (hqHalf : 0 < qHalf) (hq_lt : qHalf < 1) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hν₁ : 0 < ν₁)
    (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃) (hν₄ : 0 < ν₄) (hν₅ : 0 < ν₅) (hν₆ : 0 < ν₆)
    (hν₇ : 0 < ν₇) (hν₈ : 0 < ν₈) {g lam z : ℂ} (hg₇ : g - (ν₇ : ℂ) / κ₁ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hlam : ((qHalf : ℂ) ^ 2) ^ lam = (qHalf : ℂ) / ν₁) {y : ℂ → ℂ}
    (hy : e6Restr7YEval ((qHalf : ℂ) ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g y z = 0) :
    qHeunE6Eval (qHalf : ℂ) (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄)
      (((ν₅ / ν₆ : ℝ) : ℂ) ^ (1 / 2 : ℂ))
      (qHalf * ν₁) ((qHalf : ℂ) ^ 3 * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
      (e6Restr7E (qHalf : ℂ) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g)
      ((((qHalf ^ 2) ^ 4 * ν₁ * ν₂ * ν₃ * ν₄ * κ₁ ^ 2 / (ν₇ * ν₈) : ℝ) : ℂ) ^ (1 / 2 : ℂ))
      (fun w ↦ w ^ lam * TauCeti.qPochhammerInf (w / ν₁) ((qHalf : ℂ) ^ 2) * y w) z = 0 := by
  have hr := complex_prodHalf_eq 4 hqHalf hκ₁ hκ₂ hν₁ hν₂ hν₃ hν₄ hν₅ hν₆ hν₇ hν₈ hrel
  exact e6_restr7_eq_qHeun_cpow hqHalf hq_lt (ne0 hκ₁) (ne0 hκ₂) (ne0 hν₁) (ne0 hν₂) (ne0 hν₃)
    (ne0 hν₄) (ne0 hν₅) (ne0 hν₆) (ne0 hν₇) (ne0 hν₈) hg₇ (by exact_mod_cast hrel)
    (by exact_mod_cast cpow_half_sq (by positivity : 0 < ν₅ / ν₆)) hr hlam hy

/-- Parameter restriction `f = κ₁ / ν₈` via $\nu_7 \leftrightarrow \nu_8$ symmetry. -/
theorem e6_restr8_y_eq {q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g z : K}
    (hq : q ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0)
    (hν₃ : ν₃ ≠ 0) (hν₄ : ν₄ ≠ 0) (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hg : g ≠ 0) (hg₈ : g - ν₈ / κ₁ ≠ 0) (hgz : g * z - q ≠ 0)
    (hz₁ : z - κ₁ / ν₈ ≠ 0) (hz₂ : z - q * κ₁ / ν₈ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = q * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈)) (y : K → K) :
    q * (z - q * κ₁ / ν₈) * l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ (κ₁ / ν₈) g y z =
      e6Restr7YEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₈ ν₇ g y z := by
  rw [l1Eval_swap_nu7_nu8]
  exact e6_restr7_y_eq hq hκ₁ hκ₂ hν₁ hν₂ hν₃ hν₄ hν₅ hν₆ hν₈ hν₇ hg hg₈ hgz hz₁ hz₂
    (by linear_combination hrel) y

/-- Algebraic reduction of the `f = κ₁ / ν₈` restricted equation to `qHeunE6Eval`. -/
theorem e6_restr8_eq_qHeun {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g h₄Half prodHalf z : K}
    (hqHalf : qHalf ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0)
    (hν₃ : ν₃ ≠ 0) (hν₄ : ν₄ ≠ 0) (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hg₈ : g - ν₈ / κ₁ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₄ : h₄Half ^ 2 = ν₅ / ν₆)
    (hprod : prodHalf * h₄Half = qHalf ^ 5 * ν₁ * ν₂ * ν₃ * ν₄ * ν₅ / κ₂) {m P y : K → K}
    (hm_mul : m (qHalf ^ 2 * z) = (qHalf / ν₁) * m z)
    (hm_div : m (z / qHalf ^ 2) = (qHalf / ν₁)⁻¹ * m z)
    (hP_mul : (1 - z / ν₁) * P (qHalf ^ 2 * z) = P z)
    (hP_div : P (z / qHalf ^ 2) = (1 - z / (qHalf ^ 2 * ν₁)) * P z)
    (hy : e6Restr7YEval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₈ ν₇ g y z = 0) :
    qHeunE6Eval qHalf (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄) h₄Half
      (qHalf * ν₁) (qHalf ^ 3 * κ₁ / ν₈) (qHalf * κ₁ / ν₇)
      (e6Restr7E qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₈ ν₇ g) prodHalf
      (fun t ↦ m t * P t * y t) z = 0 :=
  e6_restr7_eq_qHeun hqHalf hκ₁ hκ₂ hν₁ hν₂ hν₃ hν₄ hν₅ hν₆ hν₈ hν₇ hg₈
    (by linear_combination hrel) hh₄ hprod hm_mul hm_div hP_mul hP_div hy

/-- Reduction of the `f = κ₁ / ν₈` restricted equation on `ℂ` via
`w ↦ w ^ lam * (w / ν₁; q)_∞ * y w` for arbitrary nonzero complex parameters and `0 < qHalf < 1`. -/
theorem e6_restr8_eq_qHeun_cpow {qHalf : ℝ} (hqHalf : 0 < qHalf) (hq_lt : qHalf < 1)
    {κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g h₄Half prodHalf lam z : ℂ}
    (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (hν₃ : ν₃ ≠ 0) (hν₄ : ν₄ ≠ 0)
    (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0) (hg₈ : g - ν₈ / κ₁ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = (qHalf : ℂ) ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hh₄ : h₄Half ^ 2 = ν₅ / ν₆)
    (hprod : prodHalf * h₄Half = (qHalf : ℂ) ^ 5 * ν₁ * ν₂ * ν₃ * ν₄ * ν₅ / κ₂)
    (hlam : ((qHalf : ℂ) ^ 2) ^ lam = (qHalf : ℂ) / ν₁) {y : ℂ → ℂ}
    (hy : e6Restr7YEval ((qHalf : ℂ) ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₈ ν₇ g y z = 0) :
    qHeunE6Eval (qHalf : ℂ) (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄) h₄Half
      (qHalf * ν₁) ((qHalf : ℂ) ^ 3 * κ₁ / ν₈) (qHalf * κ₁ / ν₇)
      (e6Restr7E (qHalf : ℂ) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₈ ν₇ g) prodHalf
      (fun w ↦ w ^ lam * TauCeti.qPochhammerInf (w / ν₁) ((qHalf : ℂ) ^ 2) * y w) z = 0 :=
  e6_restr7_eq_qHeun_cpow hqHalf hq_lt hκ₁ hκ₂ hν₁ hν₂ hν₃ hν₄ hν₅ hν₆ hν₈ hν₇ hg₈
    (by linear_combination hrel) hh₄ hprod hlam hy

/-- Evaluates the $f = \nu_1$ restricted $q$-difference operator on `y` at `z`. -/
def e6Restr1YEval (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g : K) (y : K → K) (z : K) : K :=
  qDiffEval q (fun t ↦ (t - ν₁) * (t - q * ν₂) * (t - q * ν₃) * (t - q * ν₄) / q)
    (fun t ↦ (q + 1) * t ^ 3 - (ν₁ + q * ν₂ + q * ν₃ + q * ν₄ + q * κ₁ / ν₇ + q * κ₁ / ν₈) * t ^ 2 +
      q * (-(ν₁ - κ₁ / ν₇) * (ν₁ - κ₁ / ν₈) / (g * ν₁) + ν₁ * (ν₂ + ν₃ + ν₄) +
        κ₁ ^ 2 / (ν₇ * ν₈) + κ₁ ^ 2 / (ν₁ * ν₇ * ν₈) * (κ₂ / ν₅ + κ₂ / ν₆)) * t -
      q ^ 2 * ν₁ * ν₂ * ν₃ * ν₄ * (ν₅ + ν₆) / κ₂) (fun t ↦ q * (t - κ₁ / ν₇) * (t - κ₁ / ν₈)) y z

/-- Accessory parameter `E` of the $f = \nu_1$ $q$-Heun equation. -/
def e6Restr1E (qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g : K) : K :=
  qHalf * (-(ν₁ - κ₁ / ν₇) * (ν₁ - κ₁ / ν₈) / (g * ν₁) + ν₁ * (ν₂ + ν₃ + ν₄) +
    κ₁ ^ 2 / (ν₇ * ν₈) + κ₁ ^ 2 / (ν₁ * ν₇ * ν₈) * (κ₂ / ν₅ + κ₂ / ν₆))

/-- Substituting `f = ν₁` into `q ^ 2 * (z - ν₁) * l1Eval` yields `e6Restr1YEval`. -/
theorem e6_restr1_y_eq {q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g z : K}
    (hq : q ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0)
    (hν₃ : ν₃ ≠ 0) (hν₄ : ν₄ ≠ 0) (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hg : g ≠ 0) (hgν₁ : g * ν₁ - 1 ≠ 0) (hgz : g * z - q ≠ 0)
    (hz₁ : z - ν₁ ≠ 0) (hz₂ : z - q * ν₁ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = q * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈)) (y : K → K) :
    q ^ 2 * (z - ν₁) * l1Eval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ ν₁ g y z =
      e6Restr1YEval q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g y z := by
  rw [l1Eval_eq_qDiffEval, e6Restr1YEval]; refine qDiffEval_scale_congr ?_ ?_ ?_ y
  · rw [l1CoeffMinus_def]; field_simp (disch := grind); ring
  · rw [l1CoeffZero_def, nu8_of_rel hq hν₁ hν₂ hν₃ hν₄ hν₅ hν₆ hν₇ hrel]
    field_simp (disch := grind); ring
  · rw [l1CoeffPlus_def]; field_simp (disch := grind); ring

/-- Algebraic reduction of `e6Restr1YEval` to `qHeunE6Eval` over any field `K` using
$\alpha = 1 / \nu_1$ and $\beta = q / \nu_1$. -/
theorem e6_restr1_eq_qHeun {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g h₄Half prodHalf z : K}
    (hqHalf : qHalf ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0)
    (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0) (hg : g ≠ 0) (hh₄ : h₄Half ^ 2 = ν₅ / ν₆)
    (hprod : prodHalf * h₄Half = qHalf ^ 3 * ν₁ * ν₂ * ν₃ * ν₄ * ν₅ / κ₂) {m P y : K → K}
    (hm_mul : m (qHalf ^ 2 * z) = (qHalf ^ 3 / ν₁) * m z)
    (hm_div : m (z / qHalf ^ 2) = (qHalf ^ 3 / ν₁)⁻¹ * m z)
    (hP_mul : (1 - qHalf ^ 2 * z / ν₁) * P (qHalf ^ 2 * z) = P z)
    (hP_div : P (z / qHalf ^ 2) = (1 - z / ν₁) * P z)
    (hy : e6Restr1YEval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g y z = 0) :
    qHeunE6Eval qHalf (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄) h₄Half
      (ν₁ / qHalf) (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
      (e6Restr1E qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g) prodHalf
      (fun t ↦ m t * P t * y t) z = 0 := by
  have h1 : 1 - (qHalf ^ 2 / ν₁) * z = 1 - qHalf ^ 2 * z / ν₁ := by ring
  have h2 : 1 - (1 / ν₁) * z = 1 - z / ν₁ := by ring
  refine field_qHeun_of_qDiff (s := -qHalf⁻¹) hm_mul hm_div (h1.symm ▸ hP_mul) (h2.symm ▸ hP_div)
    (fun t ↦ -(ν₁ / qHalf ^ 2) * (t - κ₁ / ν₇) * (t - κ₁ / ν₈))
    (by field_simp; ring) ?_ (by field_simp) (by field_simp; ring) hy
  rw [e6Restr1E, prodHalf_mul_inv_add (div_ne_zero hν₅ hν₆) hh₄ hprod]; field_simp; ring

/-- Reduction of `e6Restr1YEval` on `ℂ` via `w ↦ w ^ lam * (q * w / ν₁; q)_∞ * y w` for arbitrary
nonzero complex parameters and `0 < qHalf < 1`. -/
theorem e6_restr1_eq_qHeun_cpow {qHalf : ℝ} (hqHalf : 0 < qHalf) (hq_lt : qHalf < 1)
    {κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g h₄Half prodHalf lam z : ℂ}
    (hκ₂ : κ₂ ≠ 0) (hν₁ : ν₁ ≠ 0) (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0)
    (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0) (hg : g ≠ 0) (hh₄ : h₄Half ^ 2 = ν₅ / ν₆)
    (hprod : prodHalf * h₄Half = (qHalf : ℂ) ^ 3 * ν₁ * ν₂ * ν₃ * ν₄ * ν₅ / κ₂)
    (hlam : ((qHalf : ℂ) ^ 2) ^ lam = (qHalf : ℂ) ^ 3 / ν₁) {y : ℂ → ℂ}
    (hy : e6Restr1YEval ((qHalf : ℂ) ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g y z = 0) :
    qHeunE6Eval (qHalf : ℂ) (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄) h₄Half
      (ν₁ / qHalf) (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
      (e6Restr1E (qHalf : ℂ) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g) prodHalf
      (fun w ↦ w ^ lam * TauCeti.qPochhammerInf ((qHalf : ℂ) ^ 2 * w / ν₁) ((qHalf : ℂ) ^ 2) *
        y w) z = 0 := by
  obtain ⟨hm_mul, hm_div⟩ := complex_cpow_shifts hqHalf z hlam
  obtain ⟨hP_mul, hP_div⟩ := complex_poch_shifts_mul hqHalf hq_lt ν₁ z
  exact e6_restr1_eq_qHeun (ne0 hqHalf) hκ₂ hν₁ hν₅ hν₆ hν₇ hν₈ hg hh₄ hprod
    hm_mul hm_div hP_mul hP_div hy

/-- Complex specialization of `e6_restr1_eq_qHeun` for `0 < qHalf < 1` and positive reals. -/
theorem e6_restr1_eq_qHeun_complex {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ : ℝ}
    (hqHalf : 0 < qHalf) (hq_lt : qHalf < 1) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hν₁ : 0 < ν₁)
    (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃) (hν₄ : 0 < ν₄) (hν₅ : 0 < ν₅) (hν₆ : 0 < ν₆)
    (hν₇ : 0 < ν₇) (hν₈ : 0 < ν₈) {g lam z : ℂ} (hg : g ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hlam : ((qHalf : ℂ) ^ 2) ^ lam = (qHalf : ℂ) ^ 3 / ν₁) {y : ℂ → ℂ}
    (hy : e6Restr1YEval ((qHalf : ℂ) ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g y z = 0) :
    qHeunE6Eval (qHalf : ℂ) (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄)
      (((ν₅ / ν₆ : ℝ) : ℂ) ^ (1 / 2 : ℂ)) (ν₁ / qHalf) (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
      (e6Restr1E (qHalf : ℂ) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g)
      ((((qHalf ^ 2) ^ 2 * ν₁ * ν₂ * ν₃ * ν₄ * κ₁ ^ 2 / (ν₇ * ν₈) : ℝ) : ℂ) ^ (1 / 2 : ℂ))
      (fun w ↦ w ^ lam * TauCeti.qPochhammerInf ((qHalf : ℂ) ^ 2 * w / ν₁) ((qHalf : ℂ) ^ 2) *
        y w) z = 0 := by
  have hr := complex_prodHalf_eq 2 hqHalf hκ₁ hκ₂ hν₁ hν₂ hν₃ hν₄ hν₅ hν₆ hν₇ hν₈ hrel
  exact e6_restr1_eq_qHeun_cpow hqHalf hq_lt (ne0 hκ₂) (ne0 hν₁) (ne0 hν₅) (ne0 hν₆) (ne0 hν₇)
    (ne0 hν₈) hg (by exact_mod_cast cpow_half_sq (by positivity : 0 < ν₅ / ν₆)) hr hlam hy

/-- Parameter restriction `f = ν i` (`i : Fin 4`) via `l1Eval_swap_nu1`. -/
theorem e6_restri_y_eq {q κ₁ κ₂ : K} {ν : Fin 4 → K} {ν₅ ν₆ ν₇ ν₈ g z : K} (i : Fin 4)
    (hq : q ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hν : ∀ j, ν j ≠ 0)
    (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hg : g ≠ 0) (hgνi : g * ν i - 1 ≠ 0) (hgz : g * z - q ≠ 0)
    (hz₁ : z - ν i ≠ 0) (hz₂ : z - q * ν i ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = q * (ν 0 * ν 1 * ν 2 * ν 3 * ν₅ * ν₆ * ν₇ * ν₈)) (y : K → K) :
    q ^ 2 * (z - ν i) * l1Eval q κ₁ κ₂ (ν 0) (ν 1) (ν 2) (ν 3) ν₅ ν₆ ν₇ ν₈ (ν i) g y z =
      e6Restr1YEval q κ₁ κ₂ (ν i) (ν (Equiv.swap 0 i 1))
        (ν (Equiv.swap 0 i 2)) (ν (Equiv.swap 0 i 3)) ν₅ ν₆ ν₇ ν₈ g y z := by
  have hp := prod_swap_fin4 ν i
  rw [l1Eval_swap_nu1 (i := i), Equiv.swap_apply_left]
  exact e6_restr1_y_eq hq hκ₁ hκ₂ (hν i) (hν _) (hν _) (hν _) hν₅ hν₆ hν₇ hν₈ hg hgνi hgz hz₁ hz₂
    (by rw [hrel]; linear_combination -q * ν₅ * ν₆ * ν₇ * ν₈ * hp) y

/-- Algebraic reduction of the `f = ν i` (`i : Fin 4`) restricted equation to `qHeunE6Eval`. -/
theorem e6_restri_eq_qHeun {qHalf κ₁ κ₂ : K} {ν : Fin 4 → K}
    {ν₅ ν₆ ν₇ ν₈ g h₄Half prodHalf z : K} (i : Fin 4)
    (hqHalf : qHalf ≠ 0) (hκ₂ : κ₂ ≠ 0) (hνi : ν i ≠ 0)
    (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0) (hg : g ≠ 0)
    (hh₄ : h₄Half ^ 2 = ν₅ / ν₆)
    (hprod : prodHalf * h₄Half = qHalf ^ 3 * (ν 0 * ν 1 * ν 2 * ν 3) * ν₅ / κ₂) {m P y : K → K}
    (hm_mul : m (qHalf ^ 2 * z) = (qHalf ^ 3 / ν i) * m z)
    (hm_div : m (z / qHalf ^ 2) = (qHalf ^ 3 / ν i)⁻¹ * m z)
    (hP_mul : (1 - qHalf ^ 2 * z / ν i) * P (qHalf ^ 2 * z) = P z)
    (hP_div : P (z / qHalf ^ 2) = (1 - z / ν i) * P z)
    (hy : e6Restr1YEval (qHalf ^ 2) κ₁ κ₂ (ν i) (ν (Equiv.swap 0 i 1))
      (ν (Equiv.swap 0 i 2)) (ν (Equiv.swap 0 i 3)) ν₅ ν₆ ν₇ ν₈ g y z = 0) :
    qHeunE6Eval qHalf (qHalf * ν (Equiv.swap 0 i 1)) (qHalf * ν (Equiv.swap 0 i 2))
      (qHalf * ν (Equiv.swap 0 i 3)) h₄Half (ν i / qHalf) (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
      (e6Restr1E qHalf κ₁ κ₂ (ν i) (ν (Equiv.swap 0 i 1)) (ν (Equiv.swap 0 i 2))
        (ν (Equiv.swap 0 i 3)) ν₅ ν₆ ν₇ ν₈ g) prodHalf (fun t ↦ m t * P t * y t) z = 0 := by
  have hp := prod_swap_fin4 ν i
  exact e6_restr1_eq_qHeun hqHalf hκ₂ hνi hν₅ hν₆ hν₇ hν₈ hg hh₄
    (by rw [hprod]; linear_combination -(qHalf ^ 3 * ν₅ / κ₂) * hp) hm_mul hm_div hP_mul hP_div hy

/-- Reduction of the `f = ν i` (`i : Fin 4`) restricted equation on `ℂ` via
`w ↦ w ^ lam * (q * w / ν i; q)_∞ * y w` for arbitrary nonzero complex parameters and
`0 < qHalf < 1`. -/
theorem e6_restri_eq_qHeun_cpow {qHalf : ℝ} (hqHalf : 0 < qHalf) (hq_lt : qHalf < 1)
    {ν : Fin 4 → ℂ} {κ₁ κ₂ ν₅ ν₆ ν₇ ν₈ g h₄Half prodHalf lam z : ℂ} (i : Fin 4)
    (hκ₂ : κ₂ ≠ 0) (hνi : ν i ≠ 0) (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0)
    (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0) (hg : g ≠ 0) (hh₄ : h₄Half ^ 2 = ν₅ / ν₆)
    (hprod : prodHalf * h₄Half = (qHalf : ℂ) ^ 3 * (ν 0 * ν 1 * ν 2 * ν 3) * ν₅ / κ₂)
    (hlam : ((qHalf : ℂ) ^ 2) ^ lam = (qHalf : ℂ) ^ 3 / ν i) {y : ℂ → ℂ}
    (hy : e6Restr1YEval ((qHalf : ℂ) ^ 2) κ₁ κ₂ (ν i) (ν (Equiv.swap 0 i 1))
      (ν (Equiv.swap 0 i 2)) (ν (Equiv.swap 0 i 3)) ν₅ ν₆ ν₇ ν₈ g y z = 0) :
    qHeunE6Eval (qHalf : ℂ) (qHalf * ν (Equiv.swap 0 i 1)) (qHalf * ν (Equiv.swap 0 i 2))
      (qHalf * ν (Equiv.swap 0 i 3)) h₄Half (ν i / qHalf) (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
      (e6Restr1E (qHalf : ℂ) κ₁ κ₂ (ν i) (ν (Equiv.swap 0 i 1)) (ν (Equiv.swap 0 i 2))
        (ν (Equiv.swap 0 i 3)) ν₅ ν₆ ν₇ ν₈ g) prodHalf
      (fun w ↦ w ^ lam * TauCeti.qPochhammerInf ((qHalf : ℂ) ^ 2 * w / ν i) ((qHalf : ℂ) ^ 2) *
        y w) z = 0 := by
  obtain ⟨hm_mul, hm_div⟩ := complex_cpow_shifts hqHalf z hlam
  obtain ⟨hP_mul, hP_div⟩ := complex_poch_shifts_mul hqHalf hq_lt (ν i) z
  exact e6_restri_eq_qHeun i (ne0 hqHalf) hκ₂ hνi hν₅ hν₆ hν₇ hν₈ hg hh₄ hprod
    hm_mul hm_div hP_mul hP_div hy

end Field

section ComplexWitness

private lemma cpow_log_div_log {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≠ 1) {w : ℂ} (hw : w ≠ 0) :
    (q : ℂ) ^ (Complex.log w / Complex.log (q : ℂ)) = w := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₀.ne'
  have hlog : Complex.log (q : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_log hq₀.le]
    exact Complex.ofReal_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hq₀ hq₁)
  rw [Complex.cpow_def_of_ne_zero hqC, mul_div_cancel₀ _ hlog, Complex.exp_log hw]
private lemma qPochhammerInf_29_div_4_ne_zero :
    TauCeti.qPochhammerInf ((29 : ℂ) / 4) ((2 / 3 : ℂ) ^ 2) ≠ 0 ∧
      TauCeti.qPochhammerInf ((2 / 3 : ℂ) ^ 2 * 29 / 4) ((2 / 3 : ℂ) ^ 2) ≠ 0 := by
  have hq : ‖(2 / 3 : ℂ) ^ 2‖ < 1 := by norm_num
  have h1 : TauCeti.qPochhammerInf ((29 : ℂ) / 4) ((2 / 3 : ℂ) ^ 2) ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ ?_
    match k with
    | 0 | 1 | 2 => norm_num at hk
    | m + 3 =>
      have hle : ‖(29 : ℂ) / 4 * ((2 / 3 : ℂ) ^ 2) ^ (m + 3)‖ < 1 := by
        rw [Nat.add_comm m 3, pow_add, ← mul_assoc, norm_mul, norm_pow]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) hq.le)).trans_lt (by norm_num)
      rw [hk, norm_one] at hle; exact lt_irrefl 1 hle
  refine ⟨h1, fun h2 ↦ h1 ?_⟩
  rw [TauCeti.qPochhammerInf_eq_mul_shift hq ((29 : ℂ) / 4)]
  convert mul_zero (1 - (29 : ℂ) / 4) using 2; convert h2 using 2; ring

/-- Joint complex non-vacuity witness on `ℂ` (`qHalf = 2 / 3`, `νᵢ = pᵢ^2`, `κ₁ = 20`,
`κ₂ = 323323`, `x = 29`, `f₁ = 41`, `g = 43`) establishing simultaneous satisfiability of all
hypotheses of the complex reduction theorems and nonvanishing of the gauge multipliers. -/
theorem e6_complex_nonvacuity_witness :
    let qHalf : ℝ := 2 / 3
    let ν : Fin 8 → ℝ := ![4, 9, 25, 49, 121, 169, 289, 361]
    let lam₁ : ℂ := Complex.log ((qHalf : ℂ) / ν 0) / Complex.log ((qHalf : ℂ) ^ 2)
    let lam₃ : ℂ := Complex.log ((qHalf : ℂ) ^ 3 / ν 0) / Complex.log ((qHalf : ℂ) ^ 2)
    0 < qHalf ∧ qHalf < 1 ∧ Function.Injective ν ∧ (∀ i, 0 < ν i) ∧
      (20 : ℝ) ^ 2 * 323323 ^ 2 = qHalf ^ 2 * (ν 0 * ν 1 * ν 2 * ν 3 * ν 4 * ν 5 * ν 6 * ν 7) ∧
      (ν 4 : ℂ) * (29 : ℝ) - (qHalf : ℂ) ^ 2 * (323323 : ℝ) ≠ 0 ∧
      (41 : ℂ) + (ν 0 : ℂ) ^ 2 ≠ 0 ∧ ((29 : ℝ) : ℂ) - ν 0 ≠ 0 ∧
      ((29 : ℝ) : ℂ) - (qHalf : ℂ) ^ 2 * ν 0 ≠ 0 ∧ (43 : ℂ) - (ν 6 : ℂ) / (20 : ℝ) ≠ 0 ∧
      ((qHalf : ℂ) ^ 2) ^ lam₁ = (qHalf : ℂ) / ν 0 ∧
      ((qHalf : ℂ) ^ 2) ^ lam₃ = (qHalf : ℂ) ^ 3 / ν 0 ∧
      ((29 : ℝ) : ℂ) ^ lam₁ * TauCeti.qPochhammerInf (((29 : ℝ) : ℂ) / ν 0) ((qHalf : ℂ) ^ 2) ≠ 0 ∧
      ((29 : ℝ) : ℂ) ^ lam₃ * TauCeti.qPochhammerInf (((29 : ℝ) : ℂ) / ν 0) ((qHalf : ℂ) ^ 2) ≠ 0 ∧
      ((29 : ℝ) : ℂ) ^ lam₃ *
        TauCeti.qPochhammerInf ((qHalf : ℂ) ^ 2 * (29 : ℝ) / ν 0) ((qHalf : ℂ) ^ 2) ≠ 0 := by
  dsimp only
  obtain ⟨hp1, hp2⟩ := qPochhammerInf_29_div_4_ne_zero
  have hx (z : ℂ) : ((29 : ℝ) : ℂ) ^ z ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num)]; exact Complex.exp_ne_zero _
  have hl1 := cpow_log_div_log (q := (2 / 3 : ℝ) ^ 2) (by norm_num) (by norm_num)
    (w := ((2 / 3 : ℝ) : ℂ) / ((4 : ℝ) : ℂ)) (by norm_num)
  have hl3 := cpow_log_div_log (q := (2 / 3 : ℝ) ^ 2) (by norm_num) (by norm_num)
    (w := ((2 / 3 : ℝ) : ℂ) ^ 3 / ((4 : ℝ) : ℂ)) (by norm_num)
  refine ⟨by norm_num, by norm_num,
    (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num).injective,
    fun i ↦ by fin_cases i <;> norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, mul_ne_zero (hx _) (by convert hp1 using 2 <;> norm_num),
    mul_ne_zero (hx _) (by convert hp1 using 2 <;> norm_num),
    mul_ne_zero (hx _) (by convert hp2 using 2 <;> norm_num)⟩
  · simpa only [Matrix.cons_val_zero, Complex.ofReal_pow] using hl1
  · simpa only [Matrix.cons_val_zero, Complex.ofReal_pow] using hl3
end ComplexWitness
end Papers.arxiv_2110_13860.E6
