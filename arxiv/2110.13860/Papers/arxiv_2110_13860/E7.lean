module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shoko Sasaki, Shun Takagi, Kouichi Takemura, "q-Heun equation and initial-value space of
q-Painlevé equation", arXiv:2110.13860 (v1), https://arxiv.org/abs/2110.13860. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2110_13860.E7Blowups

/-!
# Parameter Restrictions of $q$-$P(E_7^{(1)})$, Degree-Four $q$-Heun Reductions, and Source Erratum

Formalization of the third subsection of Section 2.3 of `arXiv:2110.13860v1`: parameter
restrictions $f = \nu_i$ ($i = 1, 2, 3, 4$) and $f = \kappa_1 / \nu_i$ ($i = 5, 6, 7, 8$) of the
$q$-Painlev\'e $E_7^{(1)}$ Lax equation $L_1 y(z) = 0$, their gauge reductions to the degree-four
$q$-Heun operator `qHeunE7Eval` with explicit $(z, g)$-independent constants $K_2$, a formal
rational counterexample to the misprinted numerator in the $f = \kappa_1 / \nu_5$ accessory
parameter, and a joint complex non-vacuity witness covering all blow-up and restriction theorems
of Section 2.3, under standard Lean axioms.

## Main declarations

- **Parameter restrictions $f = \nu_i$ ($i = 1, 2, 3, 4$)**: `e7Restr1K2`, `e7Restr1E`,
  `e7_restr1_prodHalf_sq`, `e7_restr1_qHeun_eval_eq`, `e7_restr1_eq_qHeun`,
  `e7_restr1_eq_qHeun_cpow`, `e7_restri_eq_qHeun`, `e7_restri_eq_qHeun_cpow`.
- **Parameter restrictions $f = \kappa_1 / \nu_i$ ($i = 5, 6, 7, 8$)**: `e7Restr5K2`, `e7Restr5E`,
  `e7Restr5EPaper`, `e7Restr5RescaledUEval`, `e7_restr5_prodHalf_sq`,
  `e7_restr5_rescaled_u_eq`, `e7_restr5_rescaled_u_eq_qHeun`, `e7_restr5_qHeun_eval_eq`,
  `e7_restr5_eq_qHeun`, `e7_restr5_eq_qHeun_cpow`, `e7_restr5i_eq_qHeun`,
  `e7_restr5i_eq_qHeun_cpow`.
- **Source erratum & joint complex witness**: `erratum_e7_restr5_no_const_K2`,
  `e7_complex_nonvacuity_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.13860v1`, Section 2.3.3):
- Lines 622–635: `e7Restr1K2`, `e7Restr1E`, `e7_restr1_prodHalf_sq`, `e7_restr1_qHeun_eval_eq`,
  `e7_restr1_eq_qHeun`, `e7_restr1_eq_qHeun_cpow`, `e7_restri_eq_qHeun`, `e7_restri_eq_qHeun_cpow`.
- Lines 637–650: `e7Restr5K2`, `e7Restr5E`, `e7Restr5EPaper`, `e7Restr5RescaledUEval`,
  `e7_restr5_prodHalf_sq`, `e7_restr5_rescaled_u_eq`, `e7_restr5_rescaled_u_eq_qHeun`,
  `e7_restr5_qHeun_eval_eq`, `e7_restr5_eq_qHeun`, `e7_restr5_eq_qHeun_cpow`,
  `e7_restr5i_eq_qHeun`, `e7_restr5i_eq_qHeun_cpow`.

## Formalization Notes

- Line 644 ($f = \kappa_1 / \nu_5$ accessory parameter): the source prints the numerator
  $(\kappa_1 - \kappa_2)(\kappa_1 - \nu_1 \nu_5)(\kappa_1 - \nu_1 \nu_6)(\kappa_1 - \nu_1 \nu_7)
  (\kappa_1 - \nu_1 \nu_8)$ in the $z^2$-coefficient (`e7Restr5EPaper`), repeating $\nu_1$ across
  $\nu_5, \dots, \nu_8$. From the second term of $L_1$ at $f = \kappa_1 / \nu_5$, the true
  $g$-dependent residue numerator is
  $(\kappa_1 - \kappa_2)(\kappa_1 - \nu_1 \nu_5)(\kappa_1 - \nu_2 \nu_5)(\kappa_1 - \nu_3 \nu_5)
  (\kappa_1 - \nu_4 \nu_5)$ (`e7Restr5E`). Theorem `erratum_e7_restr5_no_const_K2` proves over `ℚ`
  on eight distinct positive parameters satisfying $\kappa_1^2 \kappa_2^2 = q \prod_i \nu_i$ that
  no $g$-independent constant $K_2$ can make the printed formula match the rescaled $L_1$ operator
  at both $g = 43$ and $g = 47$.
-/

public section

namespace Papers.arxiv_2110_13860.E7

section Field

variable {K : Type*} [Field K]

private lemma nu8_of_rel' {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ : K}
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

private lemma prod_swap_fin4' (v : Fin 4 → K) (i : Fin 4) :
    v i * v (Equiv.swap 0 i 1) * v (Equiv.swap 0 i 2) * v (Equiv.swap 0 i 3) =
      v 0 * v 1 * v 2 * v 3 := by
  fin_cases i <;> dsimp [Equiv.swap_apply_def] <;> ring

private lemma qHeunE7Eval_mul_gauge {qHalf qLam s z : K}
    {h₁ h₂ h₃ h₄ l₁ l₂ l₃ l₄ E prodHalf : K} {m a b c y : K → K}
    (hm_mul : m (qHalf ^ 2 * z) = qLam * m z) (hm_div : m (z / qHalf ^ 2) = qLam⁻¹ * m z)
    (ha : (z - h₁ * qHalf) * (z - h₂ * qHalf) * (z - h₃ * qHalf) * (z - h₄ * qHalf) * qLam⁻¹ =
        s * a z)
    (hb : -(qHalf + qHalf⁻¹) * z ^ 4 + (h₁ + h₂ + h₃ + h₄ + l₁ + l₂ + l₃ + l₄) * z ^ 3 +
        E * z ^ 2 + prodHalf * ((h₁⁻¹ + h₂⁻¹ + h₃⁻¹ + h₄⁻¹ + l₁⁻¹ + l₂⁻¹ + l₃⁻¹ + l₄⁻¹) * z -
          (qHalf + qHalf⁻¹)) = s * b z)
    (hc : (z - l₁ * qHalf⁻¹) * (z - l₂ * qHalf⁻¹) * (z - l₃ * qHalf⁻¹) * (z - l₄ * qHalf⁻¹) *
        qLam = s * c z) :
    qHeunE7Eval qHalf h₁ h₂ h₃ h₄ l₁ l₂ l₃ l₄ E prodHalf (fun w ↦ m w * y w) z =
      m z * s * qDiffEval (qHalf ^ 2) a b c y z := by
  rw [qHeunE7Eval_eq_qDiffEval, qDiffEval_gauge_mul hm_mul hm_div, qDiffEval_def, qDiffEval_def]
  have h1 : qLam⁻¹ * ((z - h₁ * qHalf) * (z - h₂ * qHalf) * (z - h₃ * qHalf) * (z - h₄ * qHalf)) =
      (z - h₁ * qHalf) * (z - h₂ * qHalf) * (z - h₃ * qHalf) * (z - h₄ * qHalf) * qLam⁻¹ := by ring
  have h3 : qLam * ((z - l₁ * qHalf⁻¹) * (z - l₂ * qHalf⁻¹) * (z - l₃ * qHalf⁻¹) *
        (z - l₄ * qHalf⁻¹)) =
      (z - l₁ * qHalf⁻¹) * (z - l₂ * qHalf⁻¹) * (z - l₃ * qHalf⁻¹) * (z - l₄ * qHalf⁻¹) *
        qLam := by ring
  rw [h1, h3, ha, hb, hc]; ring

private lemma complex_cpow_shifts' {qHalf : ℝ} (hqHalf : 0 < qHalf) (z : ℂ) {lam qLam : ℂ}
    (hlam : ((qHalf : ℂ) ^ 2) ^ lam = qLam) :
    ((qHalf : ℂ) ^ 2 * z) ^ lam = qLam * z ^ lam ∧
      (z / (qHalf : ℂ) ^ 2) ^ lam = qLam⁻¹ * z ^ lam := by
  have hq : 0 < qHalf ^ 2 := sq_pos_of_pos hqHalf
  have hm := cpow_shift_mul hq z lam
  have hd := cpow_shift_div hq z lam
  rw [Complex.ofReal_pow, hlam] at hm hd
  exact ⟨hm, hd⟩

/-! ### Parameter restrictions $f = \nu_i$ ($i = 1, 2, 3, 4$) -/

/-- Explicit `(z, g)`-independent constant $K_2$ in the $f = \nu_1$ restricted $q$-Heun
equation. -/
def e7Restr1K2 (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ : K) : K :=
  κ₁ ^ 2 * (1 / (ν₅ * ν₆) + 1 / (ν₅ * ν₇) + 1 / (ν₅ * ν₈) +
      1 / (ν₆ * ν₇) + 1 / (ν₆ * ν₈) + 1 / (ν₇ * ν₈)) +
    ν₁ * (ν₂ + ν₃ + ν₄) +
    q * ν₂ * ν₃ * ν₄ * (κ₁ / κ₂ * (1 / ν₂ + 1 / ν₃ + 1 / ν₄ - 1 / ν₁) +
      κ₁ ^ 2 / (κ₂ ^ 2 * ν₁) + (1 - κ₁ / κ₂) * (ν₅ + ν₆ + ν₇ + ν₈) / κ₂)

/-- Definitional expansion of `e7Restr1K2`. -/
theorem e7Restr1K2_def (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ : K) :
    e7Restr1K2 q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ =
      κ₁ ^ 2 * (1 / (ν₅ * ν₆) + 1 / (ν₅ * ν₇) + 1 / (ν₅ * ν₈) +
          1 / (ν₆ * ν₇) + 1 / (ν₆ * ν₈) + 1 / (ν₇ * ν₈)) +
        ν₁ * (ν₂ + ν₃ + ν₄) +
        q * ν₂ * ν₃ * ν₄ * (κ₁ / κ₂ * (1 / ν₂ + 1 / ν₃ + 1 / ν₄ - 1 / ν₁) +
          κ₁ ^ 2 / (κ₂ ^ 2 * ν₁) + (1 - κ₁ / κ₂) * (ν₅ + ν₆ + ν₇ + ν₈) / κ₂) := (rfl)

/-- Accessory parameter `E` of the $f = \nu_1$ degree-four $q$-Heun equation, with `g` acting as
accessory parameter. -/
def e7Restr1E (qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g : K) : K :=
  -qHalf * ((ν₁ - κ₁ / ν₅) * (ν₁ - κ₁ / ν₆) * (ν₁ - κ₁ / ν₇) * (ν₁ - κ₁ / ν₈) * (κ₁ - κ₂) /
      (ν₁ ^ 2 * (g * ν₁ * κ₂ - κ₁)) +
    e7Restr1K2 (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈)

/-- Definitional expansion of `e7Restr1E`. -/
theorem e7Restr1E_def (qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g : K) :
    e7Restr1E qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g =
      -qHalf * ((ν₁ - κ₁ / ν₅) * (ν₁ - κ₁ / ν₆) * (ν₁ - κ₁ / ν₇) * (ν₁ - κ₁ / ν₈) * (κ₁ - κ₂) /
          (ν₁ ^ 2 * (g * ν₁ * κ₂ - κ₁)) +
        e7Restr1K2 (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈) := (rfl)

/-- Verification that `prodHalf = qHalf ^ 4 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ / κ₂` squares to
`h₁ * h₂ * h₃ * h₄ * l₁ * l₂ * l₃ * l₄` under the parameter constraint for $f = \nu_1$. -/
theorem e7_restr1_prodHalf_sq {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ : K}
    (hqHalf : qHalf ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈)) :
    (qHalf ^ 4 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ / κ₂) ^ 2 =
      (ν₁ / qHalf) * (qHalf * ν₂) * (qHalf * ν₃) * (qHalf * ν₄) *
        (qHalf * κ₁ / ν₅) * (qHalf * κ₁ / ν₆) * (qHalf * κ₁ / ν₇) * (qHalf * κ₁ / ν₈) := by
  field_simp
  linear_combination -κ₁ ^ 2 * ν₁ * ν₂ * ν₃ * ν₄ * hrel

/-- Exact operator-scaling identity relating `qHeunE7Eval` on `w ↦ m w * y w` to `l1Eval` at
`f = ν₁`. -/
theorem e7_restr1_qHeun_eval_eq {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g z : K}
    (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (hg : g ≠ 0) (hgν₁ : ν₁ * g - 1 ≠ 0) (hgκ : ν₁ * g * κ₂ - κ₁ ≠ 0)
    (hgz : g * z - qHalf ^ 2 ≠ 0) (hgkz : g * κ₂ * z - κ₁ ≠ 0)
    (hz : z ≠ 0) (hz₁ : ν₁ - z ≠ 0) (hz₂ : ν₁ * qHalf ^ 2 - z ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    {m y : K → K}
    (hm_mul : m (qHalf ^ 2 * z) = (qHalf * κ₂ / κ₁) * m z)
    (hm_div : m (z / qHalf ^ 2) = (qHalf * κ₂ / κ₁)⁻¹ * m z) :
    qHeunE7Eval qHalf (ν₁ / qHalf) (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄)
        (qHalf * κ₁ / ν₅) (qHalf * κ₁ / ν₆) (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
        (e7Restr1E qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g)
        (qHalf ^ 4 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ / κ₂) (fun w ↦ m w * y w) z =
      m z * (-(z - ν₁) * (qHalf ^ 2 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * z ^ 2) / (qHalf * κ₂)) *
        l1Eval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ ν₁ g y z := by
  obtain ⟨hqHalf, hν₁, hν₂, hν₃, hν₄, hν₅, hν₆, hν₇, hν₈_eq⟩ := nu8_of_rel' hκ₁ hκ₂ hrel
  rw [l1Eval_eq_qDiffEval]; refine qHeunE7Eval_mul_gauge hm_mul hm_div ?_ ?_ ?_
  · rw [l1CoeffMinus_def]; field_simp (disch := grind); ring
  · rw [l1CoeffZero_def, e7Restr1E_def, e7Restr1K2_def, hν₈_eq]
    field_simp (disch := grind); ring
  · rw [l1CoeffPlus_def, hν₈_eq]; field_simp (disch := grind); ring

/-- Algebraic reduction of `l1Eval` at `f = ν₁` to `qHeunE7Eval` over any field `K`. -/
theorem e7_restr1_eq_qHeun {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g z : K}
    (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (hg : g ≠ 0) (hgν₁ : ν₁ * g - 1 ≠ 0) (hgκ : ν₁ * g * κ₂ - κ₁ ≠ 0)
    (hgz : g * z - qHalf ^ 2 ≠ 0) (hgkz : g * κ₂ * z - κ₁ ≠ 0)
    (hz : z ≠ 0) (hz₁ : ν₁ - z ≠ 0) (hz₂ : ν₁ * qHalf ^ 2 - z ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    {m y : K → K}
    (hm_mul : m (qHalf ^ 2 * z) = (qHalf * κ₂ / κ₁) * m z)
    (hm_div : m (z / qHalf ^ 2) = (qHalf * κ₂ / κ₁)⁻¹ * m z)
    (hy : l1Eval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ ν₁ g y z = 0) :
    qHeunE7Eval qHalf (ν₁ / qHalf) (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄)
      (qHalf * κ₁ / ν₅) (qHalf * κ₁ / ν₆) (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
      (e7Restr1E qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g)
      (qHalf ^ 4 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ / κ₂) (fun w ↦ m w * y w) z = 0 := by
  rw [e7_restr1_qHeun_eval_eq hκ₁ hκ₂ hg hgν₁ hgκ hgz hgkz hz hz₁ hz₂ hrel hm_mul hm_div,
    hy, mul_zero]

/-- Reduction of `l1Eval` at `f = ν₁` on `ℂ` via `w ↦ w ^ lam * y w` for `0 < qHalf` and
arbitrary nonzero complex parameters. -/
theorem e7_restr1_eq_qHeun_cpow {qHalf : ℝ} (hqHalf : 0 < qHalf)
    {κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g lam z : ℂ}
    (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (hg : g ≠ 0) (hgν₁ : ν₁ * g - 1 ≠ 0) (hgκ : ν₁ * g * κ₂ - κ₁ ≠ 0)
    (hgz : g * z - (qHalf : ℂ) ^ 2 ≠ 0) (hgkz : g * κ₂ * z - κ₁ ≠ 0)
    (hz : z ≠ 0) (hz₁ : ν₁ - z ≠ 0) (hz₂ : ν₁ * (qHalf : ℂ) ^ 2 - z ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = (qHalf : ℂ) ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hlam : ((qHalf : ℂ) ^ 2) ^ lam = (qHalf : ℂ) * κ₂ / κ₁) {y : ℂ → ℂ}
    (hy : l1Eval ((qHalf : ℂ) ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ ν₁ g y z = 0) :
    qHeunE7Eval (qHalf : ℂ) (ν₁ / qHalf) (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄)
      (qHalf * κ₁ / ν₅) (qHalf * κ₁ / ν₆) (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
      (e7Restr1E (qHalf : ℂ) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g)
      ((qHalf : ℂ) ^ 4 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ / κ₂) (fun w ↦ w ^ lam * y w) z = 0 := by
  obtain ⟨hm_mul, hm_div⟩ := complex_cpow_shifts' hqHalf z hlam
  exact e7_restr1_eq_qHeun hκ₁ hκ₂ hg hgν₁ hgκ hgz hgkz hz hz₁ hz₂ hrel hm_mul hm_div hy

/-- Algebraic reduction of `l1Eval` at `f = ν i` (`i : Fin 4`) to `qHeunE7Eval` via
`l1Eval_swap_nu1`. -/
theorem e7_restri_eq_qHeun {qHalf κ₁ κ₂ : K} {ν : Fin 4 → K} {ν₅ ν₆ ν₇ ν₈ g z : K}
    (i : Fin 4) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (hg : g ≠ 0) (hgνi : ν i * g - 1 ≠ 0) (hgκ : ν i * g * κ₂ - κ₁ ≠ 0)
    (hgz : g * z - qHalf ^ 2 ≠ 0) (hgkz : g * κ₂ * z - κ₁ ≠ 0)
    (hz : z ≠ 0) (hz₁ : ν i - z ≠ 0) (hz₂ : ν i * qHalf ^ 2 - z ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν 0 * ν 1 * ν 2 * ν 3 * ν₅ * ν₆ * ν₇ * ν₈))
    {m y : K → K}
    (hm_mul : m (qHalf ^ 2 * z) = (qHalf * κ₂ / κ₁) * m z)
    (hm_div : m (z / qHalf ^ 2) = (qHalf * κ₂ / κ₁)⁻¹ * m z)
    (hy : l1Eval (qHalf ^ 2) κ₁ κ₂ (ν 0) (ν 1) (ν 2) (ν 3) ν₅ ν₆ ν₇ ν₈ (ν i) g y z = 0) :
    qHeunE7Eval qHalf (ν i / qHalf) (qHalf * ν (Equiv.swap 0 i 1))
      (qHalf * ν (Equiv.swap 0 i 2)) (qHalf * ν (Equiv.swap 0 i 3))
      (qHalf * κ₁ / ν₅) (qHalf * κ₁ / ν₆) (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
      (e7Restr1E qHalf κ₁ κ₂ (ν i) (ν (Equiv.swap 0 i 1)) (ν (Equiv.swap 0 i 2))
        (ν (Equiv.swap 0 i 3)) ν₅ ν₆ ν₇ ν₈ g)
      (qHalf ^ 4 * κ₁ * (ν 0 * ν 1 * ν 2 * ν 3) / κ₂) (fun w ↦ m w * y w) z = 0 := by
  have hp := prod_swap_fin4' ν i
  have hprod : qHalf ^ 4 * κ₁ * (ν 0 * ν 1 * ν 2 * ν 3) / κ₂ =
      qHalf ^ 4 * κ₁ * ν i * ν (Equiv.swap 0 i 1) * ν (Equiv.swap 0 i 2) *
        ν (Equiv.swap 0 i 3) / κ₂ := by rw [← hp]; ring
  rw [l1Eval_swap_nu1 (i := i), Equiv.swap_apply_left] at hy
  rw [hprod]
  exact e7_restr1_eq_qHeun hκ₁ hκ₂ hg hgνi hgκ hgz hgkz hz hz₁ hz₂
    (by rw [hrel]; linear_combination -qHalf ^ 2 * ν₅ * ν₆ * ν₇ * ν₈ * hp) hm_mul hm_div hy

/-- Reduction of `l1Eval` at `f = ν i` (`i : Fin 4`) on `ℂ` via `w ↦ w ^ lam * y w`. -/
theorem e7_restri_eq_qHeun_cpow {qHalf : ℝ} (hqHalf : 0 < qHalf)
    {ν : Fin 4 → ℂ} {κ₁ κ₂ ν₅ ν₆ ν₇ ν₈ g lam z : ℂ} (i : Fin 4)
    (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (hg : g ≠ 0) (hgνi : ν i * g - 1 ≠ 0) (hgκ : ν i * g * κ₂ - κ₁ ≠ 0)
    (hgz : g * z - (qHalf : ℂ) ^ 2 ≠ 0) (hgkz : g * κ₂ * z - κ₁ ≠ 0)
    (hz : z ≠ 0) (hz₁ : ν i - z ≠ 0) (hz₂ : ν i * (qHalf : ℂ) ^ 2 - z ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = (qHalf : ℂ) ^ 2 * (ν 0 * ν 1 * ν 2 * ν 3 * ν₅ * ν₆ * ν₇ * ν₈))
    (hlam : ((qHalf : ℂ) ^ 2) ^ lam = (qHalf : ℂ) * κ₂ / κ₁) {y : ℂ → ℂ}
    (hy : l1Eval ((qHalf : ℂ) ^ 2) κ₁ κ₂ (ν 0) (ν 1) (ν 2) (ν 3) ν₅ ν₆ ν₇ ν₈ (ν i) g y z = 0) :
    qHeunE7Eval (qHalf : ℂ) (ν i / qHalf) (qHalf * ν (Equiv.swap 0 i 1))
      (qHalf * ν (Equiv.swap 0 i 2)) (qHalf * ν (Equiv.swap 0 i 3))
      (qHalf * κ₁ / ν₅) (qHalf * κ₁ / ν₆) (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
      (e7Restr1E (qHalf : ℂ) κ₁ κ₂ (ν i) (ν (Equiv.swap 0 i 1)) (ν (Equiv.swap 0 i 2))
        (ν (Equiv.swap 0 i 3)) ν₅ ν₆ ν₇ ν₈ g)
      ((qHalf : ℂ) ^ 4 * κ₁ * (ν 0 * ν 1 * ν 2 * ν 3) / κ₂) (fun w ↦ w ^ lam * y w) z = 0 := by
  obtain ⟨hm_mul, hm_div⟩ := complex_cpow_shifts' hqHalf z hlam
  exact e7_restri_eq_qHeun i hκ₁ hκ₂ hg hgνi hgκ hgz hgkz hz hz₁ hz₂ hrel hm_mul hm_div hy

/-! ### Parameter restrictions $f = \kappa_1 / \nu_i$ ($i = 5, 6, 7, 8$) and Erratum -/

/-- Explicit `(z, g)`-independent constant $K_2$ in the $f = \kappa_1 / \nu_5$ restricted $q$-Heun
equation. -/
def e7Restr5K2 (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ : K) : K :=
  κ₁ ^ 2 / q * (1 / (ν₆ * ν₇) + 1 / (ν₆ * ν₈) + 1 / (ν₇ * ν₈)) +
    κ₁ ^ 2 * (1 / (ν₅ * ν₆) + 1 / (ν₅ * ν₇) + 1 / (ν₅ * ν₈)) +
    (ν₁ * ν₂ + ν₁ * ν₃ + ν₁ * ν₄ + ν₂ * ν₃ + ν₂ * ν₄ + ν₃ * ν₄) +
    ν₅ * (1 / κ₂ - 1 / κ₁) *
      (ν₁ * ν₂ * ν₃ + ν₁ * ν₂ * ν₄ + ν₁ * ν₃ * ν₄ + ν₂ * ν₃ * ν₄) +
    ν₁ * ν₂ * ν₃ * ν₄ * ν₅ *
      ((1 / (κ₁ * κ₂) - 1 / κ₂ ^ 2) * (ν₆ + ν₇ + ν₈) +
        ν₅ * (1 / κ₁ ^ 2 - 1 / (κ₁ * κ₂)))

/-- Definitional expansion of `e7Restr5K2`. -/
theorem e7Restr5K2_def (q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ : K) :
    e7Restr5K2 q κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ =
      κ₁ ^ 2 / q * (1 / (ν₆ * ν₇) + 1 / (ν₆ * ν₈) + 1 / (ν₇ * ν₈)) +
        κ₁ ^ 2 * (1 / (ν₅ * ν₆) + 1 / (ν₅ * ν₇) + 1 / (ν₅ * ν₈)) +
        (ν₁ * ν₂ + ν₁ * ν₃ + ν₁ * ν₄ + ν₂ * ν₃ + ν₂ * ν₄ + ν₃ * ν₄) +
        ν₅ * (1 / κ₂ - 1 / κ₁) *
          (ν₁ * ν₂ * ν₃ + ν₁ * ν₂ * ν₄ + ν₁ * ν₃ * ν₄ + ν₂ * ν₃ * ν₄) +
        ν₁ * ν₂ * ν₃ * ν₄ * ν₅ *
          ((1 / (κ₁ * κ₂) - 1 / κ₂ ^ 2) * (ν₆ + ν₇ + ν₈) +
            ν₅ * (1 / κ₁ ^ 2 - 1 / (κ₁ * κ₂))) := (rfl)

/-- Repaired accessory parameter `E` of the $f = \kappa_1 / \nu_5$ degree-four $q$-Heun equation,
with residue numerator
`(κ₁ - κ₂) * (κ₁ - ν₁ * ν₅) * (κ₁ - ν₂ * ν₅) * (κ₁ - ν₃ * ν₅) * (κ₁ - ν₄ * ν₅)`. -/
def e7Restr5E (qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g : K) : K :=
  -qHalf ^ 3 * ((κ₁ - κ₂) * (κ₁ - ν₁ * ν₅) * (κ₁ - ν₂ * ν₅) * (κ₁ - ν₃ * ν₅) * (κ₁ - ν₄ * ν₅) /
      (κ₁ ^ 2 * κ₂ * ν₅ * (ν₅ - κ₁ * g)) +
    e7Restr5K2 (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈)

/-- Definitional expansion of `e7Restr5E`. -/
theorem e7Restr5E_def (qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g : K) :
    e7Restr5E qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g =
      -qHalf ^ 3 * ((κ₁ - κ₂) * (κ₁ - ν₁ * ν₅) * (κ₁ - ν₂ * ν₅) *
          (κ₁ - ν₃ * ν₅) * (κ₁ - ν₄ * ν₅) / (κ₁ ^ 2 * κ₂ * ν₅ * (ν₅ - κ₁ * g)) +
        e7Restr5K2 (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈) := (rfl)

/-- Unedited source formula for the $f = \kappa_1 / \nu_5$ accessory parameter `E`, which prints
`(κ₁ - ν₁ * ν₅) * (κ₁ - ν₁ * ν₆) * (κ₁ - ν₁ * ν₇) * (κ₁ - ν₁ * ν₈)` in the numerator. -/
def e7Restr5EPaper (qHalf κ₁ κ₂ ν₁ ν₅ ν₆ ν₇ ν₈ g K₂ : K) : K :=
  -qHalf ^ 3 * ((κ₁ - κ₂) * (κ₁ - ν₁ * ν₅) * (κ₁ - ν₁ * ν₆) * (κ₁ - ν₁ * ν₇) * (κ₁ - ν₁ * ν₈) /
      (κ₁ ^ 2 * κ₂ * ν₅ * (ν₅ - κ₁ * g)) + K₂)

/-- Definitional expansion of `e7Restr5EPaper`. -/
theorem e7Restr5EPaper_def (qHalf κ₁ κ₂ ν₁ ν₅ ν₆ ν₇ ν₈ g K₂ : K) :
    e7Restr5EPaper qHalf κ₁ κ₂ ν₁ ν₅ ν₆ ν₇ ν₈ g K₂ =
      -qHalf ^ 3 * ((κ₁ - κ₂) * (κ₁ - ν₁ * ν₅) * (κ₁ - ν₁ * ν₆) *
          (κ₁ - ν₁ * ν₇) * (κ₁ - ν₁ * ν₈) / (κ₁ ^ 2 * κ₂ * ν₅ * (ν₅ - κ₁ * g)) + K₂) := (rfl)

/-- Verification that `prodHalf = qHalf ^ 6 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ / κ₂` squares to
`h₁ * h₂ * h₃ * h₄ * l₁ * l₂ * l₃ * l₄` under the parameter constraint for
$f = \kappa_1 / \nu_5$. -/
theorem e7_restr5_prodHalf_sq {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ : K}
    (hκ₂ : κ₂ ≠ 0) (hν₅ : ν₅ ≠ 0) (hν₆ : ν₆ ≠ 0) (hν₇ : ν₇ ≠ 0) (hν₈ : ν₈ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈)) :
    (qHalf ^ 6 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ / κ₂) ^ 2 =
      (qHalf * ν₁) * (qHalf * ν₂) * (qHalf * ν₃) * (qHalf * ν₄) *
        (qHalf ^ 3 * κ₁ / ν₅) * (qHalf * κ₁ / ν₆) * (qHalf * κ₁ / ν₇) * (qHalf * κ₁ / ν₈) := by
  field_simp
  linear_combination -qHalf ^ 10 * κ₁ ^ 2 * ν₁ * ν₂ * ν₃ * ν₄ * hrel

/-- Gauge-transformed and rescaled `f = κ₁ / ν₅` Lax operator evaluated directly on `u`, obtained
by substituting $y(w) = m(w)^{-1} u(w)$ with $q^{\lambda} = q^{1/2} \kappa_2 / \kappa_1$ into
`-(z - q * κ₁ / ν₅) * (q * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * z ^ 2) / (qHalf * κ₂) * l1Eval`. -/
def e7Restr5RescaledUEval (qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g : K)
    (u : K → K) (z : K) : K :=
  (-(z - qHalf ^ 2 * κ₁ / ν₅) * (qHalf ^ 2 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * z ^ 2) / (qHalf * κ₂)) *
    qDiffEval (qHalf ^ 2)
      (fun t ↦ (qHalf * κ₂ / κ₁) * l1CoeffMinus (qHalf ^ 2) ν₁ ν₂ ν₃ ν₄ (κ₁ / ν₅) t)
      (l1CoeffZero (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ (κ₁ / ν₅) g)
      (fun t ↦ (qHalf * κ₂ / κ₁)⁻¹ * l1CoeffPlus (qHalf ^ 2) κ₁ ν₅ ν₆ ν₇ ν₈ (κ₁ / ν₅) t) u z

/-- Definitional expansion of `e7Restr5RescaledUEval`. -/
theorem e7Restr5RescaledUEval_def (qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g : K)
    (u : K → K) (z : K) :
    e7Restr5RescaledUEval qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g u z =
      (-(z - qHalf ^ 2 * κ₁ / ν₅) * (qHalf ^ 2 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * z ^ 2) /
          (qHalf * κ₂)) *
        qDiffEval (qHalf ^ 2)
          (fun t ↦ (qHalf * κ₂ / κ₁) * l1CoeffMinus (qHalf ^ 2) ν₁ ν₂ ν₃ ν₄ (κ₁ / ν₅) t)
          (l1CoeffZero (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ (κ₁ / ν₅) g)
          (fun t ↦ (qHalf * κ₂ / κ₁)⁻¹ * l1CoeffPlus (qHalf ^ 2) κ₁ ν₅ ν₆ ν₇ ν₈ (κ₁ / ν₅) t)
          u z := (rfl)

/-- Equivalence between `e7Restr5RescaledUEval` on `w ↦ m w * y w` and the rescaled `f = κ₁ / ν₅`
`l1Eval` operator on `y` for any $q$-character `m`. -/
theorem e7_restr5_rescaled_u_eq {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g z : K}
    (hqHalf : qHalf ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) {m y : K → K}
    (hm_mul : m (qHalf ^ 2 * z) = (qHalf * κ₂ / κ₁) * m z)
    (hm_div : m (z / qHalf ^ 2) = (qHalf * κ₂ / κ₁)⁻¹ * m z) :
    e7Restr5RescaledUEval qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g (fun w ↦ m w * y w) z =
      m z * (-(z - qHalf ^ 2 * κ₁ / ν₅) * (qHalf ^ 2 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * z ^ 2) /
          (qHalf * κ₂)) *
        l1Eval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ (κ₁ / ν₅) g y z := by
  have hqLam : qHalf * κ₂ / κ₁ ≠ 0 := div_ne_zero (mul_ne_zero hqHalf hκ₂) hκ₁
  rw [e7Restr5RescaledUEval_def, qDiffEval_gauge_mul hm_mul hm_div, l1Eval_eq_qDiffEval,
    qDiffEval_def, qDiffEval_def]
  field_simp

/-- `e7Restr5RescaledUEval` agrees identically with `qHeunE7Eval` for the repaired accessory
parameter `e7Restr5E` on every test function `u`. -/
theorem e7_restr5_rescaled_u_eq_qHeun {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g z : K}
    (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (hg : g ≠ 0) (hg₅ : ν₅ - κ₁ * g ≠ 0) (hgκ : g * κ₂ - ν₅ ≠ 0)
    (hgz : g * z - qHalf ^ 2 ≠ 0) (hgkz : g * κ₂ * z - κ₁ ≠ 0)
    (hz : z ≠ 0) (hz₁ : κ₁ - ν₅ * z ≠ 0) (hz₂ : z - qHalf ^ 2 * κ₁ / ν₅ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (u : K → K) :
    e7Restr5RescaledUEval qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g u z =
      qHeunE7Eval qHalf (qHalf * ν₁) (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄)
        (qHalf ^ 3 * κ₁ / ν₅) (qHalf * κ₁ / ν₆) (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
        (e7Restr5E qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g)
        (qHalf ^ 6 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ / κ₂) u z := by
  obtain ⟨hqHalf, hν₁, hν₂, hν₃, hν₄, hν₅, hν₆, hν₇, hν₈_eq⟩ := nu8_of_rel' hκ₁ hκ₂ hrel
  have hz₂' : κ₁ / ν₅ * qHalf ^ 2 - z ≠ 0 := by intro h; exact hz₂ (by linear_combination -h)
  have hz₁' : κ₁ / ν₅ - z ≠ 0 := by
    intro h; apply hz₁; field_simp at h; linear_combination h
  have hg₅' : κ₁ / ν₅ * g - 1 ≠ 0 := by
    intro h; apply hg₅; field_simp at h; linear_combination -h
  have hgκ' : κ₁ / ν₅ * g * κ₂ - κ₁ ≠ 0 := by
    intro h; field_simp at h
    exact hgκ ((mul_eq_zero.mp (by linear_combination h)).resolve_left hκ₁)
  have ha : (-(z - qHalf ^ 2 * κ₁ / ν₅) * (qHalf ^ 2 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * z ^ 2) /
        (qHalf * κ₂)) * ((qHalf * κ₂ / κ₁) * l1CoeffMinus (qHalf ^ 2) ν₁ ν₂ ν₃ ν₄ (κ₁ / ν₅) z) =
      (z - qHalf * ν₁ * qHalf) * (z - qHalf * ν₂ * qHalf) *
        (z - qHalf * ν₃ * qHalf) * (z - qHalf * ν₄ * qHalf) := by
    rw [l1CoeffMinus_def]; field_simp (disch := grind); ring
  have hb : (-(z - qHalf ^ 2 * κ₁ / ν₅) * (qHalf ^ 2 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * z ^ 2) /
        (qHalf * κ₂)) * l1CoeffZero (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ (κ₁ / ν₅) g z =
      -(qHalf + qHalf⁻¹) * z ^ 4 +
        (qHalf * ν₁ + qHalf * ν₂ + qHalf * ν₃ + qHalf * ν₄ +
          qHalf ^ 3 * κ₁ / ν₅ + qHalf * κ₁ / ν₆ + qHalf * κ₁ / ν₇ + qHalf * κ₁ / ν₈) * z ^ 3 +
        e7Restr5E qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g * z ^ 2 +
        (qHalf ^ 6 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ / κ₂) *
          (((qHalf * ν₁)⁻¹ + (qHalf * ν₂)⁻¹ + (qHalf * ν₃)⁻¹ + (qHalf * ν₄)⁻¹ +
            (qHalf ^ 3 * κ₁ / ν₅)⁻¹ + (qHalf * κ₁ / ν₆)⁻¹ + (qHalf * κ₁ / ν₇)⁻¹ +
            (qHalf * κ₁ / ν₈)⁻¹) * z - (qHalf + qHalf⁻¹)) := by
    rw [l1CoeffZero_def, e7Restr5E_def, e7Restr5K2_def, hν₈_eq]
    field_simp (disch := grind); ring
  have hc : (-(z - qHalf ^ 2 * κ₁ / ν₅) * (qHalf ^ 2 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * z ^ 2) /
        (qHalf * κ₂)) *
        ((qHalf * κ₂ / κ₁)⁻¹ * l1CoeffPlus (qHalf ^ 2) κ₁ ν₅ ν₆ ν₇ ν₈ (κ₁ / ν₅) z) =
      (z - qHalf ^ 3 * κ₁ / ν₅ * qHalf⁻¹) * (z - qHalf * κ₁ / ν₆ * qHalf⁻¹) *
        (z - qHalf * κ₁ / ν₇ * qHalf⁻¹) * (z - qHalf * κ₁ / ν₈ * qHalf⁻¹) := by
    rw [l1CoeffPlus_def, hν₈_eq]; field_simp (disch := grind); ring
  rw [e7Restr5RescaledUEval_def, qHeunE7Eval_eq_qDiffEval, qDiffEval_def, qDiffEval_def]
  linear_combination u (z / qHalf ^ 2) * ha + u z * hb + u (qHalf ^ 2 * z) * hc

/-- Exact operator-scaling identity relating `qHeunE7Eval` (with repaired `e7Restr5E`) on
`w ↦ m w * y w` to `l1Eval` at `f = κ₁ / ν₅`. -/
theorem e7_restr5_qHeun_eval_eq {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g z : K}
    (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (hg : g ≠ 0) (hg₅ : ν₅ - κ₁ * g ≠ 0) (hgκ : g * κ₂ - ν₅ ≠ 0)
    (hgz : g * z - qHalf ^ 2 ≠ 0) (hgkz : g * κ₂ * z - κ₁ ≠ 0)
    (hz : z ≠ 0) (hz₁ : κ₁ - ν₅ * z ≠ 0) (hz₂ : z - qHalf ^ 2 * κ₁ / ν₅ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    {m y : K → K}
    (hm_mul : m (qHalf ^ 2 * z) = (qHalf * κ₂ / κ₁) * m z)
    (hm_div : m (z / qHalf ^ 2) = (qHalf * κ₂ / κ₁)⁻¹ * m z) :
    qHeunE7Eval qHalf (qHalf * ν₁) (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄)
        (qHalf ^ 3 * κ₁ / ν₅) (qHalf * κ₁ / ν₆) (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
        (e7Restr5E qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g)
        (qHalf ^ 6 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ / κ₂) (fun w ↦ m w * y w) z =
      m z * (-(z - qHalf ^ 2 * κ₁ / ν₅) * (qHalf ^ 2 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ * z ^ 2) /
          (qHalf * κ₂)) *
        l1Eval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ (κ₁ / ν₅) g y z := by
  obtain ⟨hqHalf, _, _, _, _, _, _, _, _⟩ := nu8_of_rel' hκ₁ hκ₂ hrel
  rw [← e7_restr5_rescaled_u_eq_qHeun hκ₁ hκ₂ hg hg₅ hgκ hgz hgkz hz hz₁ hz₂ hrel,
    e7_restr5_rescaled_u_eq hqHalf hκ₁ hκ₂ hm_mul hm_div]

/-- Algebraic reduction of `l1Eval` at `f = κ₁ / ν₅` to `qHeunE7Eval` over any field `K`. -/
theorem e7_restr5_eq_qHeun {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g z : K}
    (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (hg : g ≠ 0) (hg₅ : ν₅ - κ₁ * g ≠ 0) (hgκ : g * κ₂ - ν₅ ≠ 0)
    (hgz : g * z - qHalf ^ 2 ≠ 0) (hgkz : g * κ₂ * z - κ₁ ≠ 0)
    (hz : z ≠ 0) (hz₁ : κ₁ - ν₅ * z ≠ 0) (hz₂ : z - qHalf ^ 2 * κ₁ / ν₅ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    {m y : K → K}
    (hm_mul : m (qHalf ^ 2 * z) = (qHalf * κ₂ / κ₁) * m z)
    (hm_div : m (z / qHalf ^ 2) = (qHalf * κ₂ / κ₁)⁻¹ * m z)
    (hy : l1Eval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ (κ₁ / ν₅) g y z = 0) :
    qHeunE7Eval qHalf (qHalf * ν₁) (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄)
      (qHalf ^ 3 * κ₁ / ν₅) (qHalf * κ₁ / ν₆) (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
      (e7Restr5E qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g)
      (qHalf ^ 6 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ / κ₂) (fun w ↦ m w * y w) z = 0 := by
  rw [e7_restr5_qHeun_eval_eq hκ₁ hκ₂ hg hg₅ hgκ hgz hgkz hz hz₁ hz₂ hrel hm_mul hm_div,
    hy, mul_zero]

/-- Reduction of `l1Eval` at `f = κ₁ / ν₅` on `ℂ` via `w ↦ w ^ lam * y w` for `0 < qHalf` and
arbitrary nonzero complex parameters. -/
theorem e7_restr5_eq_qHeun_cpow {qHalf : ℝ} (hqHalf : 0 < qHalf)
    {κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g lam z : ℂ}
    (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (hg : g ≠ 0) (hg₅ : ν₅ - κ₁ * g ≠ 0) (hgκ : g * κ₂ - ν₅ ≠ 0)
    (hgz : g * z - (qHalf : ℂ) ^ 2 ≠ 0) (hgkz : g * κ₂ * z - κ₁ ≠ 0)
    (hz : z ≠ 0) (hz₁ : κ₁ - ν₅ * z ≠ 0) (hz₂ : z - (qHalf : ℂ) ^ 2 * κ₁ / ν₅ ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = (qHalf : ℂ) ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * ν₅ * ν₆ * ν₇ * ν₈))
    (hlam : ((qHalf : ℂ) ^ 2) ^ lam = (qHalf : ℂ) * κ₂ / κ₁) {y : ℂ → ℂ}
    (hy : l1Eval ((qHalf : ℂ) ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ (κ₁ / ν₅) g y z = 0) :
    qHeunE7Eval (qHalf : ℂ) (qHalf * ν₁) (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄)
      ((qHalf : ℂ) ^ 3 * κ₁ / ν₅) (qHalf * κ₁ / ν₆) (qHalf * κ₁ / ν₇) (qHalf * κ₁ / ν₈)
      (e7Restr5E (qHalf : ℂ) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ ν₅ ν₆ ν₇ ν₈ g)
      ((qHalf : ℂ) ^ 6 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ / κ₂) (fun w ↦ w ^ lam * y w) z = 0 := by
  obtain ⟨hm_mul, hm_div⟩ := complex_cpow_shifts' hqHalf z hlam
  exact e7_restr5_eq_qHeun hκ₁ hκ₂ hg hg₅ hgκ hgz hgkz hz hz₁ hz₂ hrel hm_mul hm_div hy

/-- Algebraic reduction of `l1Eval` at `f = κ₁ / μ i` (`i : Fin 4`) to `qHeunE7Eval` via
`l1Eval_swap_nu5`. -/
theorem e7_restr5i_eq_qHeun {qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ : K} {μ : Fin 4 → K} {g z : K}
    (i : Fin 4) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (hg : g ≠ 0) (hgμ : μ i - κ₁ * g ≠ 0) (hgκ : g * κ₂ - μ i ≠ 0)
    (hgz : g * z - qHalf ^ 2 ≠ 0) (hgkz : g * κ₂ * z - κ₁ ≠ 0)
    (hz : z ≠ 0) (hz₁ : κ₁ - μ i * z ≠ 0) (hz₂ : z - qHalf ^ 2 * κ₁ / μ i ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * μ 0 * μ 1 * μ 2 * μ 3))
    {m y : K → K}
    (hm_mul : m (qHalf ^ 2 * z) = (qHalf * κ₂ / κ₁) * m z)
    (hm_div : m (z / qHalf ^ 2) = (qHalf * κ₂ / κ₁)⁻¹ * m z)
    (hy : l1Eval (qHalf ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ (μ 0) (μ 1) (μ 2) (μ 3) (κ₁ / μ i) g y z = 0) :
    qHeunE7Eval qHalf (qHalf * ν₁) (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄)
      (qHalf ^ 3 * κ₁ / μ i) (qHalf * κ₁ / μ (Equiv.swap 0 i 1))
      (qHalf * κ₁ / μ (Equiv.swap 0 i 2)) (qHalf * κ₁ / μ (Equiv.swap 0 i 3))
      (e7Restr5E qHalf κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ (μ i) (μ (Equiv.swap 0 i 1))
        (μ (Equiv.swap 0 i 2)) (μ (Equiv.swap 0 i 3)) g)
      (qHalf ^ 6 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ / κ₂) (fun w ↦ m w * y w) z = 0 := by
  have hp := prod_swap_fin4' μ i
  rw [l1Eval_swap_nu5 (i := i), Equiv.swap_apply_left] at hy
  exact e7_restr5_eq_qHeun hκ₁ hκ₂ hg hgμ hgκ hgz hgkz hz hz₁ hz₂
    (by rw [hrel]; linear_combination -qHalf ^ 2 * ν₁ * ν₂ * ν₃ * ν₄ * hp) hm_mul hm_div hy

/-- Reduction of `l1Eval` at `f = κ₁ / μ i` (`i : Fin 4`) on `ℂ` via `w ↦ w ^ lam * y w`. -/
theorem e7_restr5i_eq_qHeun_cpow {qHalf : ℝ} (hqHalf : 0 < qHalf)
    {μ : Fin 4 → ℂ} {κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ g lam z : ℂ} (i : Fin 4)
    (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (hg : g ≠ 0) (hgμ : μ i - κ₁ * g ≠ 0) (hgκ : g * κ₂ - μ i ≠ 0)
    (hgz : g * z - (qHalf : ℂ) ^ 2 ≠ 0) (hgkz : g * κ₂ * z - κ₁ ≠ 0)
    (hz : z ≠ 0) (hz₁ : κ₁ - μ i * z ≠ 0) (hz₂ : z - (qHalf : ℂ) ^ 2 * κ₁ / μ i ≠ 0)
    (hrel : κ₁ ^ 2 * κ₂ ^ 2 = (qHalf : ℂ) ^ 2 * (ν₁ * ν₂ * ν₃ * ν₄ * μ 0 * μ 1 * μ 2 * μ 3))
    (hlam : ((qHalf : ℂ) ^ 2) ^ lam = (qHalf : ℂ) * κ₂ / κ₁) {y : ℂ → ℂ}
    (hy : l1Eval ((qHalf : ℂ) ^ 2) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ (μ 0) (μ 1) (μ 2) (μ 3)
      (κ₁ / μ i) g y z = 0) :
    qHeunE7Eval (qHalf : ℂ) (qHalf * ν₁) (qHalf * ν₂) (qHalf * ν₃) (qHalf * ν₄)
      ((qHalf : ℂ) ^ 3 * κ₁ / μ i) (qHalf * κ₁ / μ (Equiv.swap 0 i 1))
      (qHalf * κ₁ / μ (Equiv.swap 0 i 2)) (qHalf * κ₁ / μ (Equiv.swap 0 i 3))
      (e7Restr5E (qHalf : ℂ) κ₁ κ₂ ν₁ ν₂ ν₃ ν₄ (μ i) (μ (Equiv.swap 0 i 1))
        (μ (Equiv.swap 0 i 2)) (μ (Equiv.swap 0 i 3)) g)
      ((qHalf : ℂ) ^ 6 * κ₁ * ν₁ * ν₂ * ν₃ * ν₄ / κ₂) (fun w ↦ w ^ lam * y w) z = 0 := by
  obtain ⟨hm_mul, hm_div⟩ := complex_cpow_shifts' hqHalf z hlam
  exact e7_restr5i_eq_qHeun i hκ₁ hκ₂ hg hgμ hgκ hgz hgkz hz hz₁ hz₂ hrel hm_mul hm_div hy

end Field

/-! ### Source Erratum Counterexample and Joint Complex Non-Vacuity Witness -/

section ErratumAndWitness

private lemma qHeunE7Eval_sub_const {K : Type*} [Field K]
    (qHalf h₁ h₂ h₃ h₄ l₁ l₂ l₃ l₄ E₁ E₂ prodHalf x : K) :
    qHeunE7Eval qHalf h₁ h₂ h₃ h₄ l₁ l₂ l₃ l₄ E₁ prodHalf (fun _ ↦ 1) x -
      qHeunE7Eval qHalf h₁ h₂ h₃ h₄ l₁ l₂ l₃ l₄ E₂ prodHalf (fun _ ↦ 1) x =
      (E₁ - E₂) * x ^ 2 := by
  rw [qHeunE7Eval_def, qHeunE7Eval_def]; ring

/-- Rational counterexample to the printed $f = \kappa_1 / \nu_5$ accessory-parameter numerator
`e7Restr5EPaper`: on eight distinct positive parameters `ν = ![4, 9, 25, 49, 121, 169, 289, 361]`
with `qHalf = 2 / 3`, `κ₁ = 20`, `κ₂ = 323323` satisfying `κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * ∏ i, ν i`,
the repaired parameter `e7Restr5E` makes `e7Restr5RescaledUEval` agree identically with
`qHeunE7Eval` at both `g = 43` and `g = 47`, whereas there is no `g`-independent `K₂ : ℚ` for which
the operator difference with `e7Restr5EPaper` vanishes on `u = fun _ ↦ 1` at `z = 29` for both
`g = 43` and `g = 47`. -/
theorem erratum_e7_restr5_no_const_K2 :
    let ν : Fin 8 → ℚ := ![4, 9, 25, 49, 121, 169, 289, 361]
    let qHalf : ℚ := 2 / 3
    let κ₁ : ℚ := 20
    let κ₂ : ℚ := 323323
    let prodHalf : ℚ := qHalf ^ 6 * κ₁ * ν 0 * ν 1 * ν 2 * ν 3 / κ₂
    Function.Injective ν ∧ (∀ i, 0 < ν i) ∧
      κ₁ ^ 2 * κ₂ ^ 2 = qHalf ^ 2 * ∏ i, ν i ∧
      (∀ u : ℚ → ℚ,
        e7Restr5RescaledUEval qHalf κ₁ κ₂ (ν 0) (ν 1) (ν 2) (ν 3) (ν 4) (ν 5) (ν 6) (ν 7)
            43 u 29 =
          qHeunE7Eval qHalf (qHalf * ν 0) (qHalf * ν 1) (qHalf * ν 2) (qHalf * ν 3)
            (qHalf ^ 3 * κ₁ / ν 4) (qHalf * κ₁ / ν 5) (qHalf * κ₁ / ν 6) (qHalf * κ₁ / ν 7)
            (e7Restr5E qHalf κ₁ κ₂ (ν 0) (ν 1) (ν 2) (ν 3) (ν 4) (ν 5) (ν 6) (ν 7) 43)
            prodHalf u 29) ∧
      (∀ u : ℚ → ℚ,
        e7Restr5RescaledUEval qHalf κ₁ κ₂ (ν 0) (ν 1) (ν 2) (ν 3) (ν 4) (ν 5) (ν 6) (ν 7)
            47 u 29 =
          qHeunE7Eval qHalf (qHalf * ν 0) (qHalf * ν 1) (qHalf * ν 2) (qHalf * ν 3)
            (qHalf ^ 3 * κ₁ / ν 4) (qHalf * κ₁ / ν 5) (qHalf * κ₁ / ν 6) (qHalf * κ₁ / ν 7)
            (e7Restr5E qHalf κ₁ κ₂ (ν 0) (ν 1) (ν 2) (ν 3) (ν 4) (ν 5) (ν 6) (ν 7) 47)
            prodHalf u 29) ∧
      ¬ ∃ K₂ : ℚ,
        e7Restr5RescaledUEval qHalf κ₁ κ₂ (ν 0) (ν 1) (ν 2) (ν 3) (ν 4) (ν 5) (ν 6) (ν 7)
            43 (fun _ ↦ 1) 29 -
          qHeunE7Eval qHalf (qHalf * ν 0) (qHalf * ν 1) (qHalf * ν 2) (qHalf * ν 3)
            (qHalf ^ 3 * κ₁ / ν 4) (qHalf * κ₁ / ν 5) (qHalf * κ₁ / ν 6) (qHalf * κ₁ / ν 7)
            (e7Restr5EPaper qHalf κ₁ κ₂ (ν 0) (ν 4) (ν 5) (ν 6) (ν 7) 43 K₂)
            prodHalf (fun _ ↦ 1) 29 = 0 ∧
        e7Restr5RescaledUEval qHalf κ₁ κ₂ (ν 0) (ν 1) (ν 2) (ν 3) (ν 4) (ν 5) (ν 6) (ν 7)
            47 (fun _ ↦ 1) 29 -
          qHeunE7Eval qHalf (qHalf * ν 0) (qHalf * ν 1) (qHalf * ν 2) (qHalf * ν 3)
            (qHalf ^ 3 * κ₁ / ν 4) (qHalf * κ₁ / ν 5) (qHalf * κ₁ / ν 6) (qHalf * κ₁ / ν 7)
            (e7Restr5EPaper qHalf κ₁ κ₂ (ν 0) (ν 4) (ν 5) (ν 6) (ν 7) 47 K₂)
            prodHalf (fun _ ↦ 1) 29 = 0 := by
  dsimp only
  have hrel8 : (20 : ℚ) ^ 2 * 323323 ^ 2 =
      (2 / 3) ^ 2 * ((4 : ℚ) * 9 * 25 * 49 * 121 * 169 * 289 * 361) := by norm_num
  have heq43 : ∀ u : ℚ → ℚ,
      e7Restr5RescaledUEval (2 / 3) 20 323323 4 9 25 49 121 169 289 361 43 u 29 =
        qHeunE7Eval (2 / 3) (2 / 3 * 4) (2 / 3 * 9) (2 / 3 * 25) (2 / 3 * 49)
          ((2 / 3) ^ 3 * 20 / 121) (2 / 3 * 20 / 169) (2 / 3 * 20 / 289) (2 / 3 * 20 / 361)
          (e7Restr5E (2 / 3) 20 323323 4 9 25 49 121 169 289 361 43)
          ((2 / 3) ^ 6 * 20 * 4 * 9 * 25 * 49 / 323323) u 29 :=
    e7_restr5_rescaled_u_eq_qHeun (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hrel8
  have heq47 : ∀ u : ℚ → ℚ,
      e7Restr5RescaledUEval (2 / 3) 20 323323 4 9 25 49 121 169 289 361 47 u 29 =
        qHeunE7Eval (2 / 3) (2 / 3 * 4) (2 / 3 * 9) (2 / 3 * 25) (2 / 3 * 49)
          ((2 / 3) ^ 3 * 20 / 121) (2 / 3 * 20 / 169) (2 / 3 * 20 / 289) (2 / 3 * 20 / 361)
          (e7Restr5E (2 / 3) 20 323323 4 9 25 49 121 169 289 361 47)
          ((2 / 3) ^ 6 * 20 * 4 * 9 * 25 * 49 / 323323) u 29 :=
    e7_restr5_rescaled_u_eq_qHeun (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hrel8
  refine ⟨(Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num).injective,
    fun i ↦ by fin_cases i <;> norm_num, ?_, ?_, ?_, ?_⟩
  · rw [Fin.prod_univ_eight]; norm_num
  · intro u; exact heq43 u
  · intro u; exact heq47 u
  · rintro ⟨K₂, h43, h47⟩
    have hd43 : (e7Restr5E (2 / 3 : ℚ) 20 323323 4 9 25 49 121 169 289 361 43 -
          e7Restr5EPaper (2 / 3 : ℚ) 20 323323 4 121 169 289 361 43 K₂) * 29 ^ 2 = 0 := by
      rw [← qHeunE7Eval_sub_const (2 / 3 : ℚ) (2 / 3 * 4) (2 / 3 * 9) (2 / 3 * 25) (2 / 3 * 49)
        ((2 / 3) ^ 3 * 20 / 121) (2 / 3 * 20 / 169) (2 / 3 * 20 / 289) (2 / 3 * 20 / 361)
        _ _ ((2 / 3) ^ 6 * 20 * 4 * 9 * 25 * 49 / 323323) 29, ← heq43 (fun _ ↦ 1)]
      exact h43
    have hd47 : (e7Restr5E (2 / 3 : ℚ) 20 323323 4 9 25 49 121 169 289 361 47 -
          e7Restr5EPaper (2 / 3 : ℚ) 20 323323 4 121 169 289 361 47 K₂) * 29 ^ 2 = 0 := by
      rw [← qHeunE7Eval_sub_const (2 / 3 : ℚ) (2 / 3 * 4) (2 / 3 * 9) (2 / 3 * 25) (2 / 3 * 49)
        ((2 / 3) ^ 3 * 20 / 121) (2 / 3 * 20 / 169) (2 / 3 * 20 / 289) (2 / 3 * 20 / 361)
        _ _ ((2 / 3) ^ 6 * 20 * 4 * 9 * 25 * 49 / 323323) 29, ← heq47 (fun _ ↦ 1)]
      exact h47
    have hdiff : ((e7Restr5E (2 / 3 : ℚ) 20 323323 4 9 25 49 121 169 289 361 43 -
          e7Restr5EPaper (2 / 3 : ℚ) 20 323323 4 121 169 289 361 43 K₂) -
        (e7Restr5E (2 / 3 : ℚ) 20 323323 4 9 25 49 121 169 289 361 47 -
          e7Restr5EPaper (2 / 3 : ℚ) 20 323323 4 121 169 289 361 47 K₂)) * 29 ^ 2 = 0 := by
      linear_combination hd43 - hd47
    have hconst : ((e7Restr5E (2 / 3 : ℚ) 20 323323 4 9 25 49 121 169 289 361 43 -
          e7Restr5EPaper (2 / 3 : ℚ) 20 323323 4 121 169 289 361 43 K₂) -
        (e7Restr5E (2 / 3 : ℚ) 20 323323 4 9 25 49 121 169 289 361 47 -
          e7Restr5EPaper (2 / 3 : ℚ) 20 323323 4 121 169 289 361 47 K₂)) * 29 ^ 2 =
        (-(2 / 3 : ℚ) ^ 3 * (((20 - 323323) * (20 - 4 * 121) * (20 - 9 * 121) *
            (20 - 25 * 121) * (20 - 49 * 121) -
            (20 - 323323) * (20 - 4 * 121) * (20 - 4 * 169) *
            (20 - 4 * 289) * (20 - 4 * 361)) / (20 ^ 2 * 323323 * 121 * (121 - 20 * 43)) -
          ((20 - 323323) * (20 - 4 * 121) * (20 - 9 * 121) *
            (20 - 25 * 121) * (20 - 49 * 121) -
            (20 - 323323) * (20 - 4 * 121) * (20 - 4 * 169) *
            (20 - 4 * 289) * (20 - 4 * 361)) / (20 ^ 2 * 323323 * 121 * (121 - 20 * 47)))) *
          29 ^ 2 := by
      rw [e7Restr5E_def, e7Restr5E_def, e7Restr5EPaper_def, e7Restr5EPaper_def]; ring
    rw [hconst] at hdiff
    norm_num at hdiff

private lemma cpow_log_div_log {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≠ 1) {w : ℂ} (hw : w ≠ 0) :
    (q : ℂ) ^ (Complex.log w / Complex.log (q : ℂ)) = w := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₀.ne'
  have hlog : Complex.log (q : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_log hq₀.le]
    exact Complex.ofReal_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hq₀ hq₁)
  rw [Complex.cpow_def_of_ne_zero hqC, mul_div_cancel₀ _ hlog, Complex.exp_log hw]

/-- Joint complex non-vacuity witness on `ℂ` (`qHalf = 2 / 3`,
`ν = ![4, 9, 25, 49, 121, 169, 289, 361]`, `κ₁ = 20`, `κ₂ = 323323`, `z = 29`, `f₁ = 41`,
`g = 43`) verifying simultaneous satisfiability of all parameter, pole-avoidance, and
exponent-matching hypotheses across all $E_7^{(1)}$ blow-ups and parameter restrictions, together
with nonvanishing of the concrete gauge multipliers. -/
theorem e7_complex_nonvacuity_witness :
    let qHalf : ℝ := 2 / 3
    let ν : Fin 8 → ℝ := ![4, 9, 25, 49, 121, 169, 289, 361]
    let κ₁ : ℂ := 20
    let κ₂ : ℂ := 323323
    let z : ℂ := 29
    let f₁ : ℂ := 41
    let g : ℂ := 43
    let lam₁ : ℂ := Complex.log ((qHalf : ℂ) * κ₂ / κ₁) / Complex.log ((qHalf : ℂ) ^ 2)
    let lam₃ : ℂ := Complex.log ((qHalf : ℂ) ^ 3 * κ₂ / κ₁) / Complex.log ((qHalf : ℂ) ^ 2)
    0 < qHalf ∧ qHalf < 1 ∧ Function.Injective ν ∧ (∀ i, 0 < ν i) ∧
      κ₁ ≠ 0 ∧ κ₂ ≠ 0 ∧ κ₁ - κ₂ ≠ 0 ∧ z ≠ 0 ∧ g ≠ 0 ∧
      κ₁ ^ 2 * κ₂ ^ 2 = (qHalf : ℂ) ^ 2 *
        ((ν 0 : ℂ) * (ν 1 : ℂ) * (ν 2 : ℂ) * (ν 3 : ℂ) *
          (ν 4 : ℂ) * (ν 5 : ℂ) * (ν 6 : ℂ) * (ν 7 : ℂ)) ∧
      g * z - (qHalf : ℂ) ^ 2 ≠ 0 ∧ g * κ₂ * z - κ₁ ≠ 0 ∧
      (∀ i : Fin 4,
        f₁ + (ν (i.castAdd 4) : ℂ) ^ 2 ≠ 0 ∧ (ν (i.castAdd 4) : ℂ) - z ≠ 0 ∧
          (qHalf : ℂ) ^ 2 * (ν (i.castAdd 4) : ℂ) - z ≠ 0 ∧
          (qHalf : ℂ) ^ 4 * (ν (i.castAdd 4) : ℂ) - z ≠ 0 ∧
          κ₁ * (ν (i.castAdd 4) : ℂ) - κ₂ * z ≠ 0 ∧
          (ν (i.castAdd 4) : ℂ) * g - 1 ≠ 0 ∧ (ν (i.castAdd 4) : ℂ) * g * κ₂ - κ₁ ≠ 0) ∧
      (∀ i : Fin 4,
        f₁ * (ν (i.natAdd 4) : ℂ) ^ 2 + κ₁ * κ₂ ≠ 0 ∧
          κ₁ - (ν (i.natAdd 4) : ℂ) * z ≠ 0 ∧
          κ₁ * (qHalf : ℂ) ^ 2 - (ν (i.natAdd 4) : ℂ) * z ≠ 0 ∧
          κ₁ - (ν (i.natAdd 4) : ℂ) * ((qHalf : ℂ) ^ 2 * z) ≠ 0 ∧
          κ₂ * (qHalf : ℂ) ^ 2 - (ν (i.natAdd 4) : ℂ) * z ≠ 0 ∧
          (ν (i.natAdd 4) : ℂ) - κ₁ * g ≠ 0 ∧ g * κ₂ - (ν (i.natAdd 4) : ℂ) ≠ 0 ∧
          z - (qHalf : ℂ) ^ 2 * κ₁ / (ν (i.natAdd 4) : ℂ) ≠ 0) ∧
      ((qHalf : ℂ) ^ 2) ^ lam₁ = (qHalf : ℂ) * κ₂ / κ₁ ∧
      ((qHalf : ℂ) ^ 2) ^ lam₃ = (qHalf : ℂ) ^ 3 * κ₂ / κ₁ ∧
      z ^ lam₁ / ((qHalf : ℂ) ^ 2 * (ν 0 : ℂ) - z) ≠ 0 ∧
      z ^ lam₃ / ((qHalf : ℂ) ^ 2 * (ν 0 : ℂ) - z) ≠ 0 ∧
      z ^ lam₃ / (κ₁ - (ν 4 : ℂ) * z) ≠ 0 ∧
      z ^ lam₁ ≠ 0 := by
  dsimp only
  have hz_pow (w : ℂ) : (29 : ℂ) ^ w ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num)]; exact Complex.exp_ne_zero _
  have hl1 := cpow_log_div_log (q := (2 / 3 : ℝ) ^ 2) (by norm_num) (by norm_num)
    (w := ((2 / 3 : ℝ) : ℂ) * 323323 / 20) (by norm_num)
  have hl3 := cpow_log_div_log (q := (2 / 3 : ℝ) ^ 2) (by norm_num) (by norm_num)
    (w := ((2 / 3 : ℝ) : ℂ) ^ 3 * 323323 / 20) (by norm_num)
  refine ⟨by norm_num, by norm_num,
    (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num).injective,
    fun i ↦ by fin_cases i <;> norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num,
    fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num,
    ?_, ?_,
    div_ne_zero (hz_pow _) (by norm_num),
    div_ne_zero (hz_pow _) (by norm_num),
    div_ne_zero (hz_pow _) (by norm_num),
    hz_pow _⟩
  · simpa only [Complex.ofReal_pow] using hl1
  · simpa only [Complex.ofReal_pow] using hl3

end ErratumAndWitness

end Papers.arxiv_2110_13860.E7
